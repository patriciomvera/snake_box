import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1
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
private def s41961 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359067) (lf 108863999754272) (lf 57349)) (node (lf 97318390243469) (lf 1026920777309929500) (lf 97318390243469) (lf 97318390243469)) (node (lf 14832672909) (lf 8486466149786613104704) (lf 14832672909) (lf 14832672909)) (node (lf 57731139051561) (lf 6051162634893771505672) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 647179) (lf 3539327) (lf 828759099868315690) (lf 647179)) (node (lf 105015777091735) (lf 11543085096) (lf 105015777091735) (lf 105015777091735)) (node (lf 48934106587207) (lf 8634085150467459645526) (lf 48934106587207) (lf 48934106587207)) (node (lf 2023635) (lf 104465953783816) (lf 2023635) (lf 2023635))) (node (node (lf 50031738740763) (lf 900819990092513334) (lf 999910180299456586) (lf 50031738740763)) (node (lf 141300197695665) (lf 8633913990591875072044) (lf 141300197695665) (lf 141300197695665)) (node (lf 9224371956933029675210) (lf 1130512367516958732) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 17248821441) (lf 7305793435686459179020) (lf 17248821441) (lf 17248821441))) (node (node (lf 30239724216359) (lf 1035947770391609434) (lf 8781650096957661364312) (lf 30239724216359)) (node (lf 57730333745223) (lf 8412679167994082541622) (lf 57730333745223) (lf 57730333745223)) (node (lf 15772459235) (lf 1130517866820010022) (lf 15772459235) (lf 15772459235)) (node (lf 3408169) (lf 7674737329858134196246) (lf 3408169) (lf 3408169)))) (node (node (node (lf 1335435) (lf 3424613) (lf 972886377069330464) (lf 1335435)) (node (lf 12819243183) (lf 981890277923356700) (lf 12819243183) (lf 12819243183)) (node (lf 6375989319) (lf 1008916274136907848) (lf 6375989319) (lf 6375989319)) (node (lf 59930565173323) (lf 7305586267904576503816) (lf 59930565173323) (lf 59930565173323))) (node (node (lf 1433759) (lf 9328820252) (lf 7674755355251759988778) (lf 1433759)) (node (lf 12953526455) (lf 12885426216) (lf 12953526455) (lf 12953526455)) (node (lf 122609976631495) (lf 125358956118106) (lf 122609976631495) (lf 122609976631495)) (node (lf 8121147447) (lf 7674728314962298044424) (lf 8121147447) (lf 8121147447))) (node (node (lf 1302559) (lf 12482723851) (lf 1044943977952641094) (lf 1302559)) (node (lf 13624729795) (lf 1008900880974118956) (lf 13624729795) (lf 13624729795)) (node (lf 53332690034775) (lf 1130517865746268182) (lf 53332690034775) (lf 53332690034775)) (node (lf 3178761) (lf 104463671230486) (lf 3178761) (lf 3178761))) (node (node (lf 26940786663461) (lf 15301640199) (lf 26940786663461) (lf 26940786663461)) (node (lf 110514274869385) (lf 7379562422871689527354) (lf 110514274869385) (lf 110514274869385)) (node (lf 130307766132933) (lf 1130511270421233712) (lf 130307766132933) (lf 130307766132933)) (node (lf 3359031) (lf 104463939665946) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1237127) (lf 3309935) (lf 936849888569327652) (lf 1237127)) (node (lf 11215908654132681310224) (lf 123151745450012) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 53331750363153) (lf 8486529204579442917448) (lf 53331750363153) (lf 53331750363153)) (node (lf 7315742765) (lf 936823494652723208) (lf 7315742765) (lf 7315742765))) (node (node (lf 11879456909) (lf 100059182333963) (lf 7453376415266868084784) (lf 11879456909)) (node (lf 102816351084699) (lf 1026938369496236072) (lf 102816351084699) (lf 102816351084699)) (node (lf 53332287348809) (lf 136354743648356) (lf 53332287348809) (lf 53332287348809)) (node (lf 1693419988264583256) (lf 8560262102494514708488) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 53330676293661) (lf 1008916276754251848) (lf 7969930296323065118788) (lf 53330676293661)) (node (lf 15369543875) (lf 9150611975841031946284) (lf 15369543875) (lf 15369543875)) (node (lf 1008928926708973726) (lf 1130534358689366042) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 3293455) (lf 855780696290361366) (lf 3293455) (lf 3293455))) (node (node (lf 58827831861283) (lf 16643981323) (lf 58827831861283) (lf 58827831861283)) (node (lf 128107668906121) (lf 1053944574500307002) (lf 128107668906121) (lf 128107668906121)) (node (lf 108203214755541699262988326) (lf 138004280049768) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3547567) (lf 882806692369694746) (lf 3547567) (lf 3547567)))) (node (node (node (lf 614411) (lf 3539321) (lf 936849888703545382) (lf 614411)) (node (lf 12550856883) (lf 14630469660) (lf 12550856883) (lf 12550856883)) (node (lf 6107603027) (lf 1053965465221333076) (lf 6107603027) (lf 6107603027)) (node (lf 131407411994799) (lf 7674593206973476683784) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 1237129) (lf 136348770959400) (lf 127556101013608) (lf 1237129)) (node (lf 105015911309487) (lf 15704342568) (lf 105015911309487) (lf 105015911309487)) (node (lf 16711950553) (lf 1130512367248523272) (lf 16711950553) (lf 16711950553)) (node (lf 892989) (lf 855774098549407756) (lf 892989) (lf 892989))) (node (node (lf 12013887651) (lf 128652189450324) (lf 8781623065464292442182) (lf 12013887651)) (node (lf 127008023060679) (lf 8265006136212335362102) (lf 127008023060679) (lf 127008023060679)) (node (lf 123710025179345) (lf 1130500274499485732) (lf 123710025179345) (lf 123710025179345)) (node (lf 3490077) (lf 1044936278686892054) (lf 3490077) (lf 3490077))) (node (node (lf 8633913990596238000266) (lf 900814488306286620) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 14698504387) (lf 9150611983537613340730) (lf 14698504387) (lf 14698504387)) (node (lf 135805189808295) (lf 972886379015635014) (lf 135805189808295) (lf 135805189808295)) (node (lf 3178833) (lf 7674755346455666966554) (lf 3178833) (lf 3178833))))) (node (node (node (node (lf 548869) (lf 3490139) (lf 122058139484192) (lf 548869)) (node (lf 1062946280693907596) (lf 864793387331960860) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1062963874826322060) (lf 8486484164185122619456) (lf 1062963874826322060) (lf 1062963874826322060)) (node (lf 136904835916005) (lf 855760904141242376) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 81605370723245044590002182) (lf 123154362793995) (lf 104465954062378) (lf 81605370723245044590002182)) (node (lf 105015642742935) (lf 12214255656) (lf 105015642742935) (lf 105015642742935)) (node (lf 48934106488855) (lf 125358687682646) (lf 48934106488855) (lf 48934106488855)) (node (lf 2056371) (lf 936849886690279432) (lf 2056371) (lf 2056371))) (node (node (lf 120409073901723) (lf 1026920777309929479) (lf 1044949475108126800) (lf 120409073901723)) (node (lf 140750441922736) (lf 7896071249239915102252) (lf 140750441922736) (lf 140750441922736)) (node (lf 9224371956382669815962) (lf 1130534357749841932) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3195139) (lf 8781541968785162420236) (lf 3195139) (lf 3195139))) (node (node (lf 88859811084653856798556166) (lf 14630871130) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 57729796874309) (lf 8634058111277509328950) (lf 57729796874309) (lf 57729796874309)) (node (lf 15504007363) (lf 1130500274902138922) (lf 15504007363) (lf 15504007363)) (node (lf 3195179) (lf 8781541974282720559126) (lf 3195179) (lf 3195179)))) (node (node (node (lf 872488965) (lf 3359079) (lf 999913472794427424) (lf 872488965)) (node (lf 16040452267) (lf 1053947873035026460) (lf 16040452267) (lf 16040452267)) (node (lf 14027448519) (lf 1117002666804412488) (lf 14027448519) (lf 14027448519)) (node (lf 13355938164705535475754) (lf 6125012661583527231496) (lf 13355938164705535475754) (lf 13355938164705535475754))) (node (node (lf 1187857) (lf 125351036682251) (lf 882806693846089776) (lf 1187857)) (node (lf 16711688377) (lf 1008916274136809512) (lf 16711688377) (lf 16711688377)) (node (lf 122609976533143) (lf 9150639022727563657306) (lf 122609976533143) (lf 122609976533143)) (node (lf 7986798679) (lf 7453376393276635529224) (lf 7986798679) (lf 7986798679))) (node (node (lf 2080595991) (lf 981890277923356683) (lf 1044949475510779984) (lf 2080595991)) (node (lf 15235375299) (lf 8043744281021662281772) (lf 15235375299) (lf 15235375299)) (node (lf 6376087639) (lf 137999044313114) (lf 6376087639) (lf 6376087639)) (node (lf 3293449) (lf 972859988789952534) (lf 3293449) (lf 3293449))) (node (node (lf 57727649128487) (lf 1117018061242564708) (lf 57727649128487) (lf 57727649128487)) (node (lf 128107668906183) (lf 8265006138411358617658) (lf 128107668906183) (lf 128107668906183)) (node (lf 1062977070778040484) (lf 1130522265537675312) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 3359035) (lf 1071941381091754010) (lf 3359035) (lf 3359035)))) (node (node (node (lf 40134925950981) (lf 3391859) (lf 7674737337554715590692) (lf 40134925950981)) (node (lf 105564995961004) (lf 688156) (lf 105564995961004) (lf 105564995961004)) (node (lf 12396644407632502259728) (lf 128656283091016) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 1941739) (lf 855774098280972296) (lf 1941739) (lf 1941739))) (node (node (lf 14027202705) (lf 5637472267) (lf 8781541988576371720240) (lf 14027202705)) (node (lf 1126002723126591642) (lf 1008926169741606952) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 66526963769429) (lf 1130480481410842632) (lf 66526963769429) (lf 66526963769429)) (node (lf 141303956185305) (lf 675616912067182604) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 10625756967207516225552) (lf 1053952273296474184) (lf 8191327254005001420868) (lf 10625756967207516225552)) (node (lf 56630151028807) (lf 136350985551916) (lf 56630151028807) (lf 56630151028807)) (node (lf 1843297) (lf 138000520839200) (lf 1843297) (lf 1843297)) (node (lf 3227927) (lf 7674638250666331865110) (lf 3227927) (lf 3227927))) (node (node (lf 90068884532267569981440010) (lf 105557411561500) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 8560262138234951729288) (lf 8412679170193105797178) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 135805726957799) (lf 138002266832970) (lf 135805726957799) (lf 135805726957799)) (node (lf 3342661) (lf 972878684917268506) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1663115) (lf 3391869) (lf 1071957877524906022) (lf 1663115)) (node (lf 1466533) (lf 1053965465221333020) (lf 1466533) (lf 1466533)) (node (lf 14698602707) (lf 1117018059967332436) (lf 14698602707) (lf 14698602707)) (node (lf 131407344681134) (lf 8781397851398063046664) (lf 131407344681134) (lf 131407344681134))) (node (node (lf 14563860617) (lf 94563637493771) (lf 936856486981271620) (lf 14563860617)) (node (lf 864796144299327646) (lf 7084369473998944649260) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 52232909905947) (lf 1130525561388253192) (lf 52232909905947) (lf 52232909905947)) (node (lf 2056429) (lf 855777397084340236) (lf 2056429) (lf 2056429))) (node (node (lf 55528088969251) (lf 136348502523988) (lf 7969930299621600002122) (lf 55528088969251)) (node (lf 8486430125394151096454) (lf 900819986669961270) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 141302345441489) (lf 1130512369127571492) (lf 141302345441489) (lf 141302345441489)) (node (lf 3244321) (lf 936853186164686870) (lf 3244321) (lf 3244321))) (node (node (lf 26941055131661) (lf 1008900880973791260) (lf 26941055131661) (lf 26941055131661)) (node (lf 8634058124478159274122) (lf 136351925076026) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 9076843046387410583718) (lf 1130534361642156102) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3342673) (lf 8191327230915257237530) (lf 3342673) (lf 3342673))))) (node (node (node (node (lf 548875) (lf 3375457) (lf 114361960628256) (lf 548875)) (node (lf 3288719403) (lf 981886979388424220) (lf 3288719403) (lf 3288719403)) (node (lf 1695823) (lf 9150593972437638709312) (lf 1695823) (lf 1695823)) (node (lf 136355080093924) (lf 7969624018563054534664) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 1433745) (lf 94567328481308) (lf 999900283755282474) (lf 1433745)) (node (lf 9076653869361651925158) (lf 981886979388424232) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 103367511432038939215151174) (lf 128657222615126) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1126035161941164210) (lf 1071957875511640072) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 981886983952621706) (lf 12214255627) (lf 1071975470918910040) (lf 981886983952621706)) (node (lf 5033730115) (lf 8486367059599694495788) (lf 5033730115) (lf 5033730115)) (node (lf 6241869853) (lf 1130494776001740822) (lf 6241869853) (lf 6241869853)) (node (lf 3260675) (lf 8781623033578455236620) (lf 3260675) (lf 3260675))) (node (node (lf 100617059360931) (lf 1053965467436007520) (lf 100617059360931) (lf 100617059360931)) (node (lf 57729259970569) (lf 8634085132875273601078) (lf 57729259970569) (lf 57729259970569)) (node (lf 1876069) (lf 1130512369530224682) (lf 1876069) (lf 1876069)) (node (lf 3326251) (lf 8191291199919214952470) (lf 3326251) (lf 3326251)))) (node (node (node (lf 4630618117) (lf 3391851) (lf 1071978764487606304) (lf 4630618117)) (node (lf 1450033) (lf 963880277192015900) (lf 1450033) (lf 1450033)) (node (lf 14966972619) (lf 117661166649416) (lf 14966972619) (lf 14966972619)) (node (lf 131407411765419) (lf 7231817306008113594376) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 5435957261) (lf 1105948) (lf 972878686393663536) (lf 5435957261)) (node (lf 1414163272303001642) (lf 1117002666804314152) (lf 1414163272303001642) (lf 1414163272303001642)) (node (lf 9076798002144061571222) (lf 8634112177562782056544) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16712130775) (lf 8560181037701221892104) (lf 16712130775) (lf 16712130775))) (node (node (lf 12819095707) (lf 12886007872) (lf 1071984267414585448) (lf 12819095707)) (node (lf 55531042054213) (lf 8486484153190006341676) (lf 55531042054213) (lf 55531042054213)) (node (lf 123710025195735) (lf 1130500273828397082) (lf 123710025195735) (lf 123710025195735)) (node (lf 3244301) (lf 7305649325995941199894) (lf 3244301) (lf 3244301))) (node (node (lf 57727112224777) (lf 15436177510) (lf 57727112224777) (lf 57727112224777)) (node (lf 128107132035269) (lf 8043681238323460374586) (lf 128107132035269) (lf 128107132035269)) (node (lf 1892455) (lf 1130534360165761072) (lf 1892455) (lf 1892455)) (node (lf 3522875) (lf 7674611231267590848538) (lf 3522875) (lf 3522875)))) (node (node (node (lf 9740205152082650513412) (lf 3539315) (lf 828755801064947750) (lf 9740205152082650513412)) (node (lf 1466419) (lf 1026938369496236060) (lf 1466419) (lf 1466419)) (node (lf 123709085573321) (lf 1053959967663112276) (lf 123709085573321) (lf 123709085573321)) (node (lf 1941677) (lf 7674584199774221926408) (lf 1941677) (lf 1941677))) (node (node (lf 10256632915856606773254) (lf 125351036780555) (lf 8560262124484747264048) (lf 10256632915856606773254)) (node (lf 4362575917) (lf 14630469672) (lf 4362575917) (lf 4362575917)) (node (lf 123709622509769) (lf 1130493675550572552) (lf 123709622509769) (lf 123709622509769)) (node (lf 1153058410315055288) (lf 7969669056758351577100) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 2886000675) (lf 13422911560) (lf 7674755370644922777670) (lf 2886000675)) (node (lf 98531217785703672605851654) (lf 8043618185729653817398) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 53332287299617) (lf 138001997414432) (lf 53332287299617) (lf 53332287299617)) (node (lf 3162395) (lf 8781442895090918227990) (lf 3162395) (lf 3162395))) (node (node (lf 129204227498147) (lf 123151745089564) (lf 129204227498147) (lf 129204227498147)) (node (lf 58829979639883) (lf 8412697184591615311930) (lf 58829979639883) (lf 58829979639883)) (node (lf 135805324288167) (lf 138004280098920) (lf 135805324288167) (lf 135805324288167)) (node (lf 3260743) (lf 7305793443383040573466) (lf 3260743) (lf 3260743)))) (node (node (node (lf 9887652990688889487364) (lf 3506557) (lf 7305793449980110340134) (lf 9887652990688889487364)) (node (lf 30239992635415) (lf 15301640220) (lf 30239992635415) (lf 30239992635415)) (node (lf 51132995625029) (lf 1117021358502264916) (lf 51132995625029) (lf 51132995625029)) (node (lf 974931) (lf 7453250292487068925960) (lf 974931) (lf 974931))) (node (node (lf 14564139145) (lf 981879286095626284) (lf 1071964475802632260) (lf 14564139145)) (node (lf 1581121) (lf 8264961094718503436332) (lf 1581121) (lf 1581121)) (node (lf 12765570287955624935450) (lf 137998104789004) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 1941725) (lf 104465953816588) (lf 1941725) (lf 1941725))) (node (node (lf 10773348921001831055364) (lf 1035945571368353878) (lf 8560262138778398425162) (lf 10773348921001831055364)) (node (lf 1646665) (lf 981884780365381686) (lf 1646665) (lf 1646665)) (node (lf 1153045214564942032) (lf 1130496976098770982) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3195173) (lf 1071961174986047510) (lf 3195173) (lf 3195173))) (node (node (lf 90673421238059478307651620) (lf 11543085084) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 14027415693) (lf 109964048269376) (lf 14027415693) (lf 14027415693)) (node (lf 66527500755045) (lf 1130534361910591562) (lf 66527500755045) (lf 66527500755045)) (node (lf 3473749) (lf 101166881308704) (lf 3473749) (lf 3473749))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3514795) (lf 936856480001851424) (lf 77978150488493595035746308)) (node (lf 7449468971) (lf 12482723868) (lf 7449468971) (lf 7449468971)) (node (lf 7449747535) (lf 128655746220096) (lf 7449747535) (lf 7449747535)) (node (lf 136355080077512) (lf 6272568599774962565128) (lf 136355080077512) (lf 136355080077512))) (node (node (lf 1695883) (lf 102258473926667) (lf 7969876238833885413418) (lf 1695883)) (node (lf 9076653868811560468630) (lf 12482723880) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 122610110881991) (lf 8486511200076538052698) (lf 122610110881991) (lf 122610110881991)) (node (lf 2023543) (lf 999903580008464392) (lf 2023543) (lf 2023543))) (node (node (lf 51129505521677) (lf 981886979388424203) (lf 891820491110137924) (lf 51129505521677)) (node (lf 13356277955) (lf 7896107278036934131756) (lf 13356277955) (lf 13356277955)) (node (lf 15101305051) (lf 138001461198870) (lf 15101305051) (lf 15101305051)) (node (lf 3449251) (lf 8559982887014198624278) (lf 3449251) (lf 3449251))) (node (node (lf 1035923583015338118) (lf 1117015861950873696) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 57730333745161) (lf 8634112154473037873206) (lf 57730333745161) (lf 57730333745161)) (node (lf 107598678076773038304280612) (lf 1130534359763107882) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3178801) (lf 8781623039076013375510) (lf 3178801) (lf 3178801)))) (node (node (node (lf 188423) (lf 3539307) (lf 828759099465662500) (lf 188423)) (node (lf 35737416605737) (lf 13422362652) (lf 35737416605737) (lf 35737416605737)) (node (lf 16040845519) (lf 119860189937736) (lf 16040845519) (lf 16040845519)) (node (lf 9224435015574619766954) (lf 747672307484590088) (lf 9224435015574619766954) (lf 9224435015574619766954))) (node (node (lf 3288604689) (lf 136348770959388) (lf 972881984928546864) (lf 3288604689)) (node (lf 1414162721943142426) (lf 128649974677544) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1777753) (lf 136354475212896) (lf 1777753) (lf 1777753)) (node (lf 16577650871) (lf 7969930263337716285448) (lf 16577650871) (lf 16577650871))) (node (node (lf 14966841503) (lf 109960223162440) (lf 8191246189211708604484) (lf 14966841503)) (node (lf 11953940559313576148996) (lf 8412724198492798189612) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 122610245099727) (lf 1130514567479771162) (lf 122610245099727) (lf 122610245099727)) (node (lf 3162383) (lf 7969741119849947774998) (lf 3162383) (lf 3162383))) (node (node (lf 1400875) (lf 15704612970) (lf 1400875) (lf 1400875)) (node (lf 128106595131529) (lf 963872580610719802) (lf 128106595131529) (lf 128106595131529)) (node (lf 57731273252903) (lf 138002669437008) (lf 57731273252903) (lf 57731273252903)) (node (lf 3440961) (lf 7305703371390492999706) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1138699) (lf 3424633) (lf 104465954029606) (lf 1138699)) (node (lf 3959840803) (lf 1008926169741606940) (lf 3959840803) (lf 3959840803)) (node (lf 123709085524113) (lf 1026940568519524436) (lf 123709085524113) (lf 123709085524113)) (node (lf 7449960495) (lf 855775197792616456) (lf 7449960495) (lf 7449960495))) (node (node (lf 12282224791) (lf 1105960) (lf 111063426596938) (lf 12282224791)) (node (lf 106115691405487) (lf 15033172008) (lf 106115691405487) (lf 106115691405487)) (node (lf 14564384969) (lf 101164197519368) (lf 14564384969) (lf 14564384969)) (node (lf 2056411) (lf 8781343810401557757964) (lf 2056411) (lf 2056411))) (node (node (lf 15235063971) (lf 119856096297044) (lf 8560226107782356140102) (lf 15235063971)) (node (lf 113812943986883) (lf 7379562420672666271798) (lf 113812943986883) (lf 113812943986883)) (node (lf 12986944728738332016672) (lf 138004279394336) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3326235) (lf 909828289865531414) (lf 3326235) (lf 3326235))) (node (node (lf 129205167022243) (lf 136347495235612) (lf 129205167022243) (lf 129205167022243)) (node (lf 99740291233317385788735498) (lf 9150566947541339553850) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 127008828350631) (lf 1130525565414785092) (lf 127008828350631) (lf 127008828350631)) (node (lf 3195211) (lf 7674737332057157451802) (lf 3195211) (lf 3195211)))) (node (node (node (lf 139275) (lf 3408255) (lf 8191246172719034187814) (lf 139275)) (node (lf 1396180759362289686) (lf 16643981340) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 12544308436063486623812) (lf 8634058128869695373398) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 679987) (lf 7231916385199915925512) (lf 679987) (lf 679987))) (node (node (lf 32437539397651) (lf 11543830572) (lf 999907981276201030) (lf 32437539397651)) (node (lf 1441187618913386528) (lf 7896044227642150830124) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 122610245066955) (lf 1130500272888872972) (lf 122610245066955) (lf 122610245066955)) (node (lf 25636552798) (lf 972878683977744396) (lf 25636552798) (lf 25636552798))) (node (node (lf 15369347237) (lf 1008926172358901850) (lf 8781623070961850581072) (lf 15369347237)) (node (lf 40136939708425) (lf 1053942375477051446) (lf 40136939708425) (lf 40136939708425)) (node (lf 6913040483) (lf 138001461329958) (lf 6913040483) (lf 6913040483)) (node (lf 3227943) (lf 8191237156723686408214) (lf 3227943) (lf 3227943))) (node (node (lf 97318390292645) (lf 100061195714588) (lf 97318390292645) (lf 97318390292645)) (node (lf 15906513093) (lf 1053947873035190336) (lf 15906513093) (lf 15906513093)) (node (lf 66527500754985) (lf 1130534362313244752) (lf 66527500754985) (lf 66527500754985)) (node (lf 3408215) (lf 999895880608120864) (lf 3408215) (lf 3408215)))))) (node (node (node (node (node (lf 90117) (lf 3391835) (lf 111063023042592) (lf 90117)) (node (lf 130304007577765) (lf 1035927976698888220) (lf 130304007577765) (lf 130304007577765)) (node (lf 15906414733) (lf 117660629778496) (lf 15906414733) (lf 15906414733)) (node (lf 66527500509225) (lf 6124949611188743929864) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 385055) (lf 94567060045835) (lf 855780697632538666) (lf 385055)) (node (lf 101717107859607) (lf 981884780365135912) (lf 101717107859607) (lf 101717107859607)) (node (lf 52232775721031) (lf 123159664394326) (lf 52232775721031) (lf 52232775721031)) (node (lf 2023603) (lf 882806691161735176) (lf 2023603) (lf 2023603))) (node (node (lf 50031738707987) (lf 100064886947894) (lf 1044946176573243466) (lf 50031738707987)) (node (lf 106115624272048) (lf 102266124582956) (lf 106115624272048) (lf 106115624272048)) (node (lf 9224371956933029675162) (lf 1130514566540247052) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 141303889002688) (lf 7969876222341210996748) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 56628540153895) (lf 1053962166686400523) (lf 8781695132953935151192) (lf 56628540153895)) (node (lf 48933166964745) (lf 117659958689846) (lf 48933166964745) (lf 48933166964745)) (node (lf 15369789635) (lf 1130522264866586662) (lf 15369789635) (lf 15369789635)) (node (lf 3424553) (lf 7969885235038023893014) (lf 3424553) (lf 3424553)))) (node (node (node (lf 1597579) (lf 3457381) (lf 1071965570347876384) (lf 1597579)) (node (lf 16040468655) (lf 1008911876090232860) (lf 16040468655) (lf 16040468655)) (node (lf 7449731143) (lf 1026930672914825288) (lf 7449731143) (lf 7449731143)) (node (lf 59930565173291) (lf 7453160220494521352200) (lf 59930565173291) (lf 59930565173291))) (node (node (lf 1695903) (lf 117656804573212) (lf 7969930282029413957674) (lf 1695903)) (node (lf 136902151184567) (lf 1116998268757737512) (lf 136902151184567) (lf 136902151184567)) (node (lf 122609976631447) (lf 8634112174264247173210) (lf 122609976631447) (lf 122609976631447)) (node (lf 974951) (lf 7969876220142187741192) (lf 974951) (lf 974951))) (node (node (lf 2214846491) (lf 12483387450) (lf 1071965575716913222) (lf 2214846491)) (node (lf 14161600707) (lf 1035922479140995116) (lf 14161600707) (lf 14161600707)) (node (lf 6510338139) (lf 1130525562327777302) (lf 6510338139) (lf 6510338139)) (node (lf 3211529) (lf 882787994900365334) (lf 3211529) (lf 3211529))) (node (node (lf 22542605918217) (lf 15301927012) (lf 22542605918217) (lf 22542605918217)) (node (lf 119311039013063) (lf 864793388674187322) (lf 119311039013063) (lf 119311039013063)) (node (lf 130307766132901) (lf 1130512369932877872) (lf 130307766132901) (lf 130307766132901)) (node (lf 3408183) (lf 891797393312579610) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1368199) (lf 3342703) (lf 999900283352629284) (lf 1368199)) (node (lf 106114751783085) (lf 125351037141020) (lf 106114751783085) (lf 106114751783085)) (node (lf 12396644407632502259728) (lf 125357748158536) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 7315693613) (lf 972852292208558088) (lf 7315693613) (lf 7315693613))) (node (node (lf 14026940557) (lf 105557411561479) (lf 7674737344151785357360) (lf 14026940557)) (node (lf 1126004372998078634) (lf 1035945568885194792) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 66526963769431) (lf 128658296356966) (lf 66526963769431) (lf 66526963769431)) (node (lf 1693419988130267224) (lf 8560289124092278980616) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 10625612834976808796176) (lf 1026930675263766600) (lf 8191291225207982391364) (lf 10625612834976808796176)) (node (lf 15369576645) (lf 126455380754476) (lf 15369576645) (lf 15369576645)) (node (lf 1008928926708908190) (lf 137999715434528) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3326223) (lf 7231916392896497319958) (lf 3326223) (lf 3326223))) (node (node (lf 90067113590792198824411146) (lf 16644137080) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 8560262142083443769540) (lf 12482936890) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 131407277777123) (lf 138004682702958) (lf 131407277777123) (lf 131407277777123)) (node (lf 3178821) (lf 891813891624452122) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1155211) (lf 3187075) (lf 972878685722574886) (lf 1155211)) (node (lf 12282388643) (lf 1117012562409111580) (lf 12282388643) (lf 12282388643)) (node (lf 5704933443) (lf 15033172052) (lf 5704933443) (lf 5704933443)) (node (lf 131407344877774) (lf 7969741112153366380552) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 1515671) (lf 819749693805658123) (lf 130854635896942) (lf 1515671)) (node (lf 105015911309471) (lf 1117021358502264872) (lf 105015911309471) (lf 105015911309471)) (node (lf 16711885001) (lf 1130514566271811592) (lf 16711885001) (lf 16711885001)) (node (lf 761917) (lf 6272640659568023879692) (lf 761917) (lf 761917))) (node (node (lf 15235113123) (lf 1106004) (lf 8560289158177139441734) (lf 15235113123)) (node (lf 118211393151171) (lf 8412580088802280210486) (lf 118211393151171) (lf 118211393151171)) (node (lf 141302345490649) (lf 138001058660388) (lf 141302345490649) (lf 141302345490649)) (node (lf 3522845) (lf 1071957876451164182) (lf 3522845) (lf 3522845))) (node (node (lf 8633913991695749628042) (lf 94563637493788) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 15772246211) (lf 8634112156672061128762) (lf 15772246211) (lf 15772246211)) (node (lf 9076870068535266394310) (lf 1130522267014070342) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3211601) (lf 7969930273233320935450) (lf 3211601) (lf 3211601))))) (node (node (node (node (lf 548871) (lf 3539291) (lf 127555697704992) (lf 548871)) (node (lf 1062944631225090188) (lf 900822184887795740) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1062970472298791052) (lf 8634058116775067467840) (lf 1062970472298791052) (lf 1062970472298791052)) (node (lf 128108608659657) (lf 7231754255613330292744) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 1187979) (lf 128652189450247) (lf 891813892698193962) (lf 1187979)) (node (lf 135802505322663) (lf 900822184887795752) (lf 135802505322663) (lf 135802505322663)) (node (lf 47834326425623) (lf 9150611998930776129622) (lf 47834326425623) (lf 47834326425623)) (node (lf 1859795) (lf 972878683709308936) (lf 1859795) (lf 1859795))) (node (node (lf 102265185853578) (lf 1026920779927552054) (lf 1071971072872398928) (lf 102265185853578)) (node (lf 140750441873584) (lf 8043645201829859950636) (lf 140750441873584) (lf 140750441873584)) (node (lf 1810525) (lf 1130488178931875862) (lf 1810525) (lf 1810525)) (node (lf 3219847) (lf 8191291194421656813580) (lf 3219847) (lf 3219847))) (node (node (lf 88859811120682653817520134) (lf 1117012563684425818) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 44535120437257) (lf 119858981978166) (lf 44535120437257) (lf 44535120437257)) (node (lf 15504007331) (lf 138001058709546) (lf 15504007331) (lf 15504007331)) (node (lf 3244331) (lf 8191264178321450680342) (lf 3244331) (lf 3244331)))) (node (node (node (lf 2483101701) (lf 3457383) (lf 1071971067906097184) (lf 2483101701)) (node (lf 12819226791) (lf 12885426204) (lf 12819226791) (lf 12819226791)) (node (lf 14966989007) (lf 8043744296414825070664) (lf 14966989007) (lf 14966989007)) (node (lf 13355929156955920744490) (lf 6272586614173472079880) (lf 13355929156955920744490) (lf 13355929156955920744490))) (node (node (lf 1140957193) (lf 125353654517788) (lf 891813893100847152) (lf 1140957193)) (node (lf 2039993) (lf 1026930672914726952) (lf 2039993) (lf 2039993)) (node (lf 135804653068439) (lf 136354072559706) (lf 135804653068439) (lf 135804653068439)) (node (lf 7986798647) (lf 7674737322161552801800) (lf 7986798647) (lf 7986798647))) (node (node (lf 6375596059) (lf 1008911876090232843) (lf 999917877283504216) (lf 6375596059)) (node (lf 8338874188302428700867) (lf 8265105209906579554348) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 6376087631) (lf 1130493676758532122) (lf 6376087631) (lf 6376087631)) (node (lf 3326217) (lf 999881586956828694) (lf 3326217) (lf 3326217))) (node (node (lf 57727112241161) (lf 1053968765970890854) (lf 57727112241161) (lf 57727112241161)) (node (lf 119310502125705) (lf 8412580091001303466042) (lf 119310502125705) (lf 119310502125705)) (node (lf 1044961022799544484) (lf 1130525564072607792) (lf 1044961022799544484) (lf 1044961022799544484)) (node (lf 3391803) (lf 828753601236353050) (lf 3391803) (lf 3391803)))) (node (node (node (lf 9740061023700435124228) (lf 3424627) (lf 7969885242734605287460) (lf 9740061023700435124228)) (node (lf 97318457409680) (lf 136347495596060) (lf 97318457409680) (lf 97318457409680)) (node (lf 1513262256791027728) (lf 136352864600136) (lf 1513262256791027728) (lf 1513262256791027728)) (node (lf 15906726061) (lf 7231862342004387381256) (lf 15906726061) (lf 15906726061))) (node (node (lf 936845489248239752) (lf 117656804573224) (lf 7969930285327948841008) (lf 936845489248239752)) (node (lf 4362575931) (lf 1026940568519524392) (lf 4362575931) (lf 4362575931)) (node (lf 66526426865737) (lf 1130485978969063432) (lf 66526426865737) (lf 66526426865737)) (node (lf 136904835801273) (lf 7231799293808627335180) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 1335331) (lf 13422362631) (lf 8560262135479863541828) (lf 1335331)) (node (lf 56630687899719) (lf 7084387493895012302902) (lf 56630687899719) (lf 56630687899719)) (node (lf 53332690018385) (lf 16845832224) (lf 53332690018385) (lf 53332690018385)) (node (lf 3277079) (lf 7969786155846221561878) (lf 3277079) (lf 3277079))) (node (node (lf 102816082665643) (lf 5637472284) (lf 102816082665643) (lf 102816082665643)) (node (lf 8560262142083443769480) (lf 8634040099078023069754) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 131407277777095) (lf 138002669486160) (lf 131407277777095) (lf 131407277777095)) (node (lf 3162439) (lf 999900282681540634) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1155085) (lf 3416479) (lf 891817190964641830) (lf 1155085)) (node (lf 1515685) (lf 15033171996) (lf 1515685) (lf 1515685)) (node (lf 14430134467) (lf 1053968763756265556) (lf 14430134467) (lf 14430134467)) (node (lf 131407076245678) (lf 828755799051681800) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1515657) (lf 94567328809004) (lf 972885284000301124) (lf 1515657)) (node (lf 864796144299262110) (lf 7379517379178834346028) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 52232909840411) (lf 1130531058946473992) (lf 52232909840411) (lf 52232909840411)) (node (lf 2056413) (lf 7305676342096147333132) (lf 2056413) (lf 2056413))) (node (node (lf 55528357437477) (lf 981902375571374166) (lf 8191291228506517274698) (lf 55528357437477)) (node (lf 8486466154191170060422) (lf 8265042165009354391606) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 9445746397716005191888) (lf 1130514568150859812) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3277089) (lf 972881983183716374) (lf 3277089) (lf 3277089))) (node (node (lf 24741897609229) (lf 1026915279751708700) (lf 24741897609229) (lf 24741897609229)) (node (lf 14027415749) (lf 900825484228100160) (lf 14027415749) (lf 14027415749)) (node (lf 9076870068535266164902) (lf 1130517869235929162) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3375445) (lf 8560262112390119358490) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 286739) (lf 3408225) (lf 118760007204896) (lf 286739)) (node (lf 3288719399) (lf 1008908577555300380) (lf 3288719399) (lf 3288719399)) (node (lf 5436465227) (lf 8634103152771341254720) (lf 5436465227) (lf 5436465227)) (node (lf 128108541542600) (lf 5682272789415183171592) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 1695889) (lf 100064618266652) (lf 1044936280029069354) (lf 1695889)) (node (lf 9076653869361651925142) (lf 1008908577555300392) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 103367511432038939215151126) (lf 9150639020528540401750) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 991349) (lf 891817188951375880) (lf 991349) (lf 991349))) (node (node (lf 18143888236557) (lf 12214951990) (lf 1044957171689521246) (lf 18143888236557)) (node (lf 5033746499) (lf 8633941012189639344172) (lf 5033746499) (lf 5033746499)) (node (lf 6510321749) (lf 1130496975025029142) (lf 6510321749) (lf 6510321749)) (node (lf 3285391) (lf 828747003898052630) (lf 3285391) (lf 3285391))) (node (node (lf 127005875298467) (lf 15033491552) (lf 127005875298467) (lf 127005875298467)) (node (lf 57730333810761) (lf 123157516910646) (lf 57730333810761) (lf 57730333810761)) (node (lf 59930162520133) (lf 1130514568553513002) (lf 59930162520133) (lf 59930162520133)) (node (lf 3391789) (lf 8781587010278994346006) (lf 3391789) (lf 3391789)))) (node (node (node (lf 4630814725) (lf 3441003) (lf 828753601907441700) (lf 4630814725)) (node (lf 26941189365801) (lf 981894675969933340) (lf 26941189365801) (lf 26941189365801)) (node (lf 16040714443) (lf 9150548940839411433544) (lf 16040714443) (lf 16040714443)) (node (lf 9224444023324234498250) (lf 7305604282303086018568) (lf 9224444023324234498250) (lf 9224444023324234498250))) (node (node (lf 2214731785) (lf 229387) (lf 999900284157935664) (lf 2214731785)) (node (lf 1414163272303001626) (lf 119852807913512) (lf 1414163272303001626) (lf 1414163272303001626)) (node (lf 9076770979996205891734) (lf 126458870415456) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16712130743) (lf 8781541966586139164680) (lf 16712130743) (lf 16712130743))) (node (node (lf 14966579355) (lf 12885426187) (lf 7453376426261984362564) (lf 14966579355)) (node (lf 46734143692805) (lf 8634058105779951190060) (lf 46734143692805) (lf 46734143692805)) (node (lf 123710025195679) (lf 138001058578458) (lf 123710025195679) (lf 123710025195679)) (node (lf 3260685) (lf 7969732112650693017622) (lf 3260685) (lf 3260685))) (node (node (lf 57727649128457) (lf 1117019160754192486) (lf 57727649128457) (lf 57727649128457)) (node (lf 114912455598217) (lf 8265042167208377647162) (lf 114912455598217) (lf 114912455598217)) (node (lf 57731273482311) (lf 16845881528) (lf 57731273482311) (lf 57731273482311)) (node (lf 3350935) (lf 7969759136447480545306) (lf 3350935) (lf 3350935)))) (node (node (node (lf 9740205152083120300038) (lf 3252619) (lf 855777398829170726) (lf 9740205152083120300038)) (node (lf 3959873587) (lf 1035945568885194780) (lf 3959873587) (lf 3959873587)) (node (lf 15101206729) (lf 14362001492) (lf 15101206729) (lf 15101206729)) (node (lf 1957999) (lf 7969732104954111623176) (lf 1957999) (lf 1957999))) (node (node (lf 10256777031044682629126) (lf 125353654517800) (lf 8781623053369664536624) (lf 10256777031044682629126)) (node (lf 4362575901) (lf 1026943867054456872) (lf 4362575901) (lf 4362575901)) (node (lf 136904298930391) (lf 1130494775062216712) (lf 136904298930391) (lf 136904298930391)) (node (lf 1121531562716496056) (lf 8191029985643268849676) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 11208532131) (lf 1117002667811340360) (lf 8781560015069509140550) (lf 11208532131)) (node (lf 98531217821732469624815622) (lf 8412553067204515938358) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 12986944728738600517712) (lf 138002265882656) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3195163) (lf 104465953898518) (lf 3195163) (lf 3195163))) (node (node (lf 129205167038635) (lf 126450682626076) (lf 129205167038635) (lf 129205167038635)) (node (lf 12175256455500754599946) (lf 8486484160886587736122) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 128108608413863) (lf 138004682752110) (lf 128108608413863) (lf 128108608413863)) (node (lf 3293511) (lf 7674728324857902694426) (lf 3293511) (lf 3293511)))) (node (node (node (lf 9887652997286160605194) (lf 3539325) (lf 7969876236634862157862) (lf 9887652997286160605194)) (node (lf 65424633159703) (lf 15435874332) (lf 65424633159703) (lf 65424633159703)) (node (lf 51133264076869) (lf 16643981396) (lf 51133264076869) (lf 51133264076869)) (node (lf 974899) (lf 8191120055436793167880) (lf 974899) (lf 974899))) (node (node (lf 118759605059720) (lf 1008900883859898412) (lf 909835988728627270) (lf 118759605059720)) (node (lf 175926223011888) (lf 100067101294636) (lf 175926223011888) (lf 175926223011888)) (node (lf 12765561280206010400794) (lf 1130493675819008012) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 140754267504860) (lf 882806691430170636) (lf 140754267504860) (lf 140754267504860))) (node (node (lf 11611185315) (lf 14362402902) (lf 8781623067663315697738) (lf 11611185315)) (node (lf 44535120453701) (lf 1008906378532257846) (lf 44535120453701) (lf 44535120453701)) (node (lf 1153045214564909264) (lf 1130500274633703462) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3309861) (lf 7305793441184017317910) (lf 3309861) (lf 3309861))) (node (node (lf 90673421238059478307651596) (lf 1116987273641295900) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 14832722117) (lf 9150485886046581620800) (lf 14832722117) (lf 14832722117)) (node (lf 57731273498697) (lf 1130522267685158992) (lf 57731273498697) (lf 57731273498697)) (node (lf 3490133) (lf 882802288551657504) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 1138823) (lf 3539297) (lf 972885277557686304) (lf 1138823)) (node (lf 7449468967) (lf 900825483422728220) (lf 7449468967) (lf 7449468967)) (node (lf 5302214727) (lf 136352327729216) (lf 5302214727) (lf 5302214727)) (node (lf 1925227) (lf 828744803935240200) (lf 1925227) (lf 1925227))) (node (node (lf 1302663) (lf 105557411463179) (lf 7674737340853250474026) (lf 1302663)) (node (lf 12953526455) (lf 963875879145439272) (lf 12953526455) (lf 12953526455)) (node (lf 122610110881943) (lf 8634085152666482901082) (lf 122610110881943) (lf 122610110881943)) (node (lf 991351) (lf 1071961174046523400) (lf 991351) (lf 991351))) (node (node (lf 10478164998020239958042) (lf 981886982677020730) (lf 936857586895552582) (lf 10478164998020239958042)) (node (lf 13624713411) (lf 109962706092076) (lf 13624713411) (lf 13624713411)) (node (lf 1810651) (lf 1130511268676403222) (lf 1810651) (lf 1810651)) (node (lf 3514795) (lf 8781343815899115896854) (lf 3514795) (lf 3514795))) (node (node (lf 1035927981061849222) (lf 1117015862219309152) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 114912455614661) (lf 126456051843126) (lf 114912455614661) (lf 114912455614661)) (node (lf 107598678076771388835266596) (lf 101166881873968) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3244337) (lf 8781695096670051434518) (lf 3244337) (lf 3244337)))) (node (node (node (lf 319495) (lf 3195245) (lf 855780697229885476) (lf 319495)) (node (lf 35737416572945) (lf 1117002666804314140) (lf 35737416572945) (lf 35737416572945)) (node (lf 8781650092566125297862) (lf 8634085142770878251080) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 9224444022773874507946) (lf 101164196823048) (lf 9224444022773874507946) (lf 9224444022773874507946))) (node (node (lf 5436088337) (lf 94567060045864) (lf 7305793455477668479024) (lf 5436088337)) (node (lf 105015911276715) (lf 688168) (lf 105015911276715) (lf 105015911276715)) (node (lf 53332287348821) (lf 126459138850916) (lf 53332287348821) (lf 53332287348821)) (node (lf 2039929) (lf 8191291192222633558024) (lf 2039929) (lf 2039929))) (node (node (lf 999903581552459926) (lf 963880277192015879) (lf 8560181070686570725444) (lf 999903581552459926)) (node (lf 11953940565910847266820) (lf 8634085127377715462188) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 122610245099679) (lf 1130517866014703642) (lf 122610245099679) (lf 122610245099679)) (node (lf 3211535) (lf 6494019608349008805910) (lf 3211535) (lf 3211535))) (node (node (lf 58827831877675) (lf 1117021359777448042) (lf 58827831877675) (lf 58827831877675)) (node (lf 128107668971721) (lf 981886979388637242) (lf 128107668971721) (lf 128107668971721)) (node (lf 61029808136231) (lf 118759604789336) (lf 61029808136231) (lf 61029808136231)) (node (lf 3473729) (lf 7674638252865355120666) (lf 3473729) (lf 3473729)))) (node (node (node (lf 106507) (lf 3449251) (lf 882806693175001126) (lf 106507)) (node (lf 1499315) (lf 1026940568519524380) (lf 1499315) (lf 1499315)) (node (lf 1008921229322158224) (lf 1035947767908483156) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 7449927759) (lf 7231871349203642138632) (lf 7449927759) (lf 7449927759))) (node (node (lf 14429708439) (lf 327691) (lf 114361961480272) (lf 14429708439)) (node (lf 106115691405471) (lf 15301640232) (lf 106115691405471) (lf 106115691405471)) (node (lf 16711885015) (lf 138001058430984) (lf 16711885015) (lf 16711885015)) (node (lf 2056379) (lf 891789696731185164) (lf 2056379) (lf 2056379))) (node (node (lf 11476983971) (lf 123154362794068) (lf 8781587036667273412678) (lf 11476983971)) (node (lf 118210990497987) (lf 864791189650931766) (lf 118210990497987) (lf 118210990497987)) (node (lf 12986944727638820388896) (lf 138004682096672) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3375389) (lf 936849887629803542) (lf 3375389) (lf 3375389))) (node (node (lf 6862972516324592599178) (lf 819749693805658140) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 13893198019) (lf 8412724206189379584058) (lf 13893198019) (lf 13893198019)) (node (lf 135805726941383) (lf 1130534361507938372) (lf 135805726941383) (lf 135805726941383)) (node (lf 3244363) (lf 7969885237237047148570) (lf 3244363) (lf 3244363)))) (node (node (node (lf 385041) (lf 3441023) (lf 7969930279830390702118) (lf 385041)) (node (lf 11437512780695877238806) (lf 94563637493800) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 12544308438262509879364) (lf 119861129461846) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 13651122103079349665842) (lf 7305703361494888349704) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 50029725442067) (lf 11543085067) (lf 1044943977549987910) (lf 50029725442067)) (node (lf 106115691389105) (lf 8043618180232095678508) (lf 106115691389105) (lf 106115691389105)) (node (lf 122610245066907) (lf 138001058463756) (lf 122610245066907) (lf 122610245066907)) (node (lf 210014640652382) (lf 999900281742016524) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 125355869642914) (lf 1008926169741606923) (lf 8781650092559614853200) (lf 125355869642914)) (node (lf 48933703852103) (lf 12214501430) (lf 48933703852103) (lf 48933703852103)) (node (lf 7181475939) (lf 1130511269750145062) (lf 7181475939) (lf 7181475939)) (node (lf 3260711) (lf 8560172038198548529174) (lf 3260711) (lf 3260711))) (node (node (lf 97318390292621) (lf 963870381587218460) (lf 97318390292621) (lf 97318390292621)) (node (lf 14027366541) (lf 12885590080) (lf 14027366541) (lf 14027366541)) (node (lf 57731273269289) (lf 1130534363252768862) (lf 57731273269289) (lf 57731273269289)) (node (lf 3490135) (lf 1071953475719790624) (lf 3490135) (lf 3490135)))))) (node (node (node (node (node (lf 155653) (lf 3440987) (lf 114361557975072) (lf 155653)) (node (lf 792728653582860428) (lf 12214255644) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1062970472298791108) (lf 8265123235300205346880) (lf 1062970472298791108) (lf 1062970472298791108)) (node (lf 13282128667113555558440) (lf 6272523563778688778248) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 647199) (lf 109960223064075) (lf 7305703380186586021930) (lf 647199)) (node (lf 105015642841255) (lf 1026920777309929512) (lf 105015642841255) (lf 105015642841255)) (node (lf 52232775720983) (lf 9150593984532266614870) (lf 52232775720983) (lf 52232775720983)) (node (lf 2056419) (lf 891813890416492552) (lf 2056419) (lf 2056419))) (node (node (lf 85231410240267290920763402) (lf 963870384875814966) (lf 972891881070067792) (lf 85231410240267290920763402)) (node (lf 1153027620231119024) (lf 7379562415175108132908) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 9224371956933029609626) (lf 1130517865075179532) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3162371) (lf 7674737324360576057356) (lf 3162371) (lf 3162371))) (node (node (lf 56628540203047) (lf 1053962168901124186) (lf 56628540203047) (lf 56628540203047)) (node (lf 57729259986953) (lf 8412697182392592056374) (lf 57729259986953) (lf 57729259986953)) (node (lf 15369789603) (lf 1130525563401519142) (lf 15369789603) (lf 15369789603)) (node (lf 3457321) (lf 8191246163922941165590) (lf 3457321) (lf 3457321)))) (node (node (node (lf 1597603) (lf 3506533) (lf 1071967769371164704) (lf 1597603)) (node (lf 11745452199) (lf 1026926274868150300) (lf 11745452199) (lf 11745452199)) (node (lf 7449862223) (lf 1053952271081701448) (lf 7449862223) (lf 7449862223)) (node (lf 61030076604459) (lf 7969669054559328321544) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1695919) (lf 119852807454731) (lf 8781623050071129653290) (lf 1695919)) (node (lf 16711622839) (lf 109956800512040) (lf 16711622839) (lf 16711622839)) (node (lf 118211661586583) (lf 126458467762266) (lf 118211661586583) (lf 118211661586583)) (node (lf 974935) (lf 8191237149027105013768) (lf 974935) (lf 974935))) (node (node (lf 2214846487) (lf 1116994971498381370) (lf 972891881472720976) (lf 2214846487)) (node (lf 15235342531) (lf 1053936877918912556) (lf 15235342531) (lf 15235342531)) (node (lf 6510338135) (lf 1130531059885998102) (lf 6510338135) (lf 6510338135)) (node (lf 3227913) (lf 891795194289324054) (lf 3227913) (lf 3227913))) (node (node (lf 57727112241189) (lf 15301640203) (lf 57727112241189) (lf 57727112241189)) (node (lf 128107132035271) (lf 7896071256936496496698) (lf 128107132035271) (lf 128107132035271)) (node (lf 128108474179749) (lf 1130514568956166192) (lf 128108474179749) (lf 128108474179749)) (node (lf 3424567) (lf 936833390257373210) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1630343) (lf 3482023) (lf 1044936279626416164) (lf 1630343)) (node (lf 106114751766673) (lf 126450682986524) (lf 106114751766673) (lf 106114751766673)) (node (lf 1513254010252492816) (lf 9150611991234194735176) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 1639370194860933164) (lf 6272631650169745866760) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 11879456905) (lf 105562176487464) (lf 7969885249331675054128) (lf 11879456905)) (node (lf 1126004372998078618) (lf 1053959967663112232) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 66526426882121) (lf 136354877866086) (lf 66526426882121) (lf 66526426882121)) (node (lf 141303956300009) (lf 8781650052977196253192) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 10625756950164884652048) (lf 1035937874518523976) (lf 8560226106682844512324) (lf 10625756950164884652048)) (node (lf 125357748953282) (lf 128654404042796) (lf 125357748953282) (lf 125357748953282)) (node (lf 1008928926440472734) (lf 137999849668640) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3162391) (lf 7305703369191469744150) (lf 3162391) (lf 3162391))) (node (node (lf 90068884478223274941366282) (lf 100059182333980) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 7969930299079227113608) (lf 8043744288718243676218) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 128108608643271) (lf 138001864179780) (lf 128108608643271) (lf 128108608643271)) (node (lf 3195205) (lf 909828290133966874) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1269899) (lf 3219847) (lf 999900283486847014) (lf 1269899)) (node (lf 12550824099) (lf 1026943867054456860) (lf 12550824099) (lf 12550824099)) (node (lf 5704933395) (lf 1117015860944044116) (lf 5704933395) (lf 5704933395)) (node (lf 131407344877742) (lf 8191102041038283653128) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 1777815) (lf 819749699509993516) (lf 891820490707484740) (lf 1777815)) (node (lf 7084410014100092207262) (lf 16643981352) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 1117015867454570696) (lf 1130517864806744072) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 1711431637323710524) (lf 828753600296828940) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 8338730055520019054755) (lf 688139) (lf 8781650087062056714310) (lf 8338730055520019054755)) (node (lf 127008023044291) (lf 8486367065097252634678) (lf 127008023044291) (lf 127008023044291)) (node (lf 141302345490641) (lf 138001461313572) (lf 141302345490641) (lf 141302345490641)) (node (lf 3178785) (lf 882809990636142614) (lf 3178785) (lf 3178785))) (node (node (lf 1417261) (lf 963864884028997660) (lf 1417261) (lf 1417261)) (node (lf 15772377291) (lf 126456320278586) (lf 15772377291) (lf 15772377291)) (node (lf 9076870068535266394278) (lf 1130525565549002822) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3244369) (lf 8191291202118238208026) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 155659) (lf 3277151) (lf 130854232637472) (lf 155659)) (node (lf 1062946280693858444) (lf 102260219002908) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1062970471896088716) (lf 119859653066816) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 136904835915977) (lf 7305541231908302716936) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1187975) (lf 1105931) (lf 909828291207708714) (lf 1187975)) (node (lf 135802505322647) (lf 102260219002920) (lf 135802505322647) (lf 135802505322647)) (node (lf 52232641372183) (lf 8634112172065223917654) (lf 52232641372183) (lf 52232641372183)) (node (lf 1859763) (lf 999900281473581064) (lf 1859763) (lf 1859763))) (node (node (lf 119857371897994) (lf 1053942377691824182) (lf 999917876880851032) (lf 119857371897994)) (node (lf 1597507) (lf 8265006130714777223212) (lf 1597507) (lf 1597507)) (node (lf 6510321755) (lf 137998775877654) (lf 6510321755) (lf 6510321755)) (node (lf 3227907) (lf 8191327223218675843084) (lf 3227907) (lf 3227907))) (node (node (lf 88859811120685952419553286) (lf 1035951068658057312) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 57730333745221) (lf 8412724203990356328502) (lf 57730333745221) (lf 57730333745221)) (node (lf 15772442819) (lf 138001461362730) (lf 15772442819) (lf 15772442819)) (node (lf 3260715) (lf 8560199059796312801302) (lf 3260715) (lf 3260715)))) (node (node (node (lf 4630585349) (lf 3309929) (lf 999917870841004064) (lf 4630585349)) (node (lf 16040452263) (lf 1116998268757737500) (lf 16040452263) (lf 16040452263)) (node (lf 16040730831) (lf 8265105225299742343240) (lf 16040730831) (lf 16040730831)) (node (lf 13355938164155175485482) (lf 828747002958528520) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 2214731789) (lf 128649974218763) (lf 909828291610361904) (lf 2214731789)) (node (lf 16711688377) (lf 1035937872303685672) (lf 16711688377) (lf 16711688377)) (node (lf 9076798002144061571270) (lf 125359358771296) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 7986667575) (lf 7969885227341442498568) (lf 7986667575) (lf 7986667575))) (node (node (lf 6375596055) (lf 1026926274868150283) (lf 1044953873557291096) (lf 6375596055)) (node (lf 1613893) (lf 8412679162496524402732) (lf 1613893) (lf 1613893)) (node (lf 6376087583) (lf 1130494776270176282) (lf 6376087583) (lf 6376087583)) (node (lf 3178765) (lf 1044917583901622294) (lf 3178765) (lf 3178765))) (node (node (lf 26940786647049) (lf 15436144742) (lf 26940786647049) (lf 26940786647049)) (node (lf 128106595147913) (lf 105565599039546) (lf 128106595147913) (lf 128106595147913)) (node (lf 1062975421309026468) (lf 1130531061630828592) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3440955) (lf 828755800259641370) (lf 3440955) (lf 3440955)))) (node (node (node (lf 9740205138888510980100) (lf 3473779) (lf 7969930278730879074340) (lf 9740205138888510980100)) (node (lf 105564995960976) (lf 981902372551442460) (lf 105564995960976) (lf 105564995960976)) (node (lf 14027448521) (lf 1008923970718318676) (lf 14027448521) (lf 14027448521)) (node (lf 1941733) (lf 7305649318299359805448) (lf 1941733) (lf 1941733))) (node (node (lf 1812127763) (lf 123154362794024) (lf 8781587024572645507120) (lf 1812127763)) (node (lf 4094124077) (lf 1035947767908483112) (lf 4094124077) (lf 4094124077)) (node (lf 66526963769417) (lf 1130488177992351752) (lf 66526963769417) (lf 66526963769417)) (node (lf 1153058410315186392) (lf 7305586270103599759372) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 2617548835) (lf 13422878792) (lf 8781623064364780814404) (lf 2617548835)) (node (lf 56630687948871) (lf 7379535399074901999670) (lf 56630687948871) (lf 56630687948871)) (node (lf 53332690018337) (lf 16845881376) (lf 53332690018337) (lf 53332690018337)) (node (lf 3293463) (lf 8191147084731138834454) (lf 3293463) (lf 3293463))) (node (node (lf 129204361732267) (lf 117653515862044) (lf 129204361732267) (lf 129204361732267)) (node (lf 8560262142083443753096) (lf 117660227125306) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 131407277777063) (lf 138003206357080) (lf 131407277777063) (lf 131407277777063)) (node (lf 3211591) (lf 1044936278955327514) (lf 3211591) (lf 3211591)))) (node (node (node (lf 80999653353768227677749252) (lf 3441021) (lf 1044939578295517222) (lf 80999653353768227677749252)) (node (lf 12349489316) (lf 1117015860944044060) (lf 12349489316) (lf 12349489316)) (node (lf 14698569923) (lf 15435874388) (lf 14698569923) (lf 14698569923)) (node (lf 1076488969238724782) (lf 855777396815904776) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 1777801) (lf 963864887586111532) (lf 999906881764573252) (lf 1777801)) (node (lf 864796144030826654) (lf 819749695819005996) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 12765570287955625001034) (lf 1130534357481406472) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 2105581) (lf 855780695619272716) (lf 2105581) (lf 2105581))) (node (node (lf 10773096719422698307588) (lf 1008923973335646294) (lf 8560226109981379395658) (lf 10773096719422698307588)) (node (lf 8486466157489772093574) (lf 109963377180726) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1013431976714764496) (lf 1130525563267301412) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3326241) (lf 999903580947988502) (lf 3326241) (lf 3326241))) (node (node (lf 26941055082509) (lf 1035922479140667420) (lf 26941055082509) (lf 26941055082509)) (node (lf 14832771275) (lf 8265042170506912530496) (lf 14832771275) (lf 14832771275)) (node (lf 9076870067985174806694) (lf 1130522267282505802) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3391829) (lf 101166210138144) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 548883) (lf 3440993) (lf 122058542137376) (lf 548883)) (node (lf 7449485359) (lf 1026922976333217820) (lf 7449485359) (lf 7449485359)) (node (lf 5436465223) (lf 125357211287616) (lf 5436465223) (lf 5436465223)) (node (lf 1117020816129425608) (lf 6051207670890045292552) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 1302667) (lf 100059182235659) (lf 1071961176328224810) (lf 1302667)) (node (lf 9076626847213796245654) (lf 1035930175722176552) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 103367511405016791359471638) (lf 136353804124246) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 958565) (lf 909831587460890632) (lf 958565) (lf 958565))) (node (node (lf 33537319477275) (lf 1116992772475125814) (lf 1071978769453793374) (lf 33537319477275)) (node (lf 5570617411) (lf 105564659515436) (lf 5570617411) (lf 5570617411)) (node (lf 6510321693) (lf 1130500273559961622) (lf 6510321693) (lf 6510321693)) (node (lf 3318163) (lf 855768601662275606) (lf 3318163) (lf 3318163))) (node (node (lf 127005875364007) (lf 15033171979) (lf 127005875364007) (lf 127005875364007)) (node (lf 48933703852041) (lf 9150593966940080570422) (lf 48933703852041) (lf 48933703852041)) (node (lf 57731139018789) (lf 1130517867088445482) (lf 57731139018789) (lf 57731139018789)) (node (lf 3457325) (lf 8191327228716233981974) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1105927) (lf 3457387) (lf 828755800930730020) (lf 1105927)) (node (lf 35737416622125) (lf 1026930672914726940) (lf 35737416622125) (lf 35737416622125)) (node (lf 14966972615) (lf 8265123239698251857992) (lf 14966972615) (lf 14966972615)) (node (lf 9224444023324234498218) (lf 8781343808202534502408) (lf 9224444023324234498218) (lf 9224444023324234498218))) (node (node (lf 3288473609) (lf 1138716) (lf 1044936280431722544) (lf 3288473609)) (node (lf 1414163272302936090) (lf 123151745450024) (lf 1414163272302936090) (lf 1414163272302936090)) (node (lf 9076798002144061472918) (lf 128657893703776) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16577781975) (lf 7969903241739952013320) (lf 16577781975) (lf 16577781975))) (node (node (lf 12819095703) (lf 1116998268757737479) (lf 7674737355146901635140) (lf 12819095703)) (node (lf 55531042021381) (lf 119858310889516) (lf 55531042021381) (lf 55531042021381)) (node (lf 123710025162959) (lf 138001461231642) (lf 123710025162959) (lf 123710025162959)) (node (lf 3293453) (lf 828753600967917590) (lf 3293453) (lf 3293453))) (node (node (lf 10920940892388331929636) (lf 15704342535) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 128107668906181) (lf 8633977048683239768122) (lf 128107668906181) (lf 128107668906181)) (node (lf 61029942616135) (lf 138001998348358) (lf 61029942616135) (lf 61029942616135)) (node (lf 3375425) (lf 8191120065332397817882) (lf 3375425) (lf 3375425)))) (node (node (node (lf 13490069641) (lf 3375481) (lf 8560054953404329705510) (lf 13490069641)) (node (lf 3691405347) (lf 14362001436) (lf 3691405347) (lf 3691405347)) (node (lf 14027399313) (lf 1117010363385823316) (lf 14027399313) (lf 14027399313)) (node (lf 7449960551) (lf 6272640657369000624136) (lf 7449960551) (lf 7449960551))) (node (node (lf 10256777044239291965446) (lf 126453166161960) (lf 107764891713604) (lf 10256777044239291965446)) (node (lf 4094009373) (lf 1035951066443415592) (lf 4094009373) (lf 4094009373)) (node (lf 15101272279) (lf 1130496974085505032) (lf 15101272279) (lf 15101272279)) (node (lf 1153058409375531192) (lf 8559964867118130970636) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 11476967587) (lf 117656804573268) (lf 7969930297422576746566) (lf 11476967587)) (node (lf 98531217821735768226848774) (lf 8633913996089433210934) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 12986944728738600517664) (lf 138002668584992) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3244315) (lf 882806692101259286) (lf 3244315) (lf 3244315))) (node (node (lf 102816082649251) (lf 128649974317084) (lf 102816082649251) (lf 102816082649251)) (node (lf 12175328513094792527882) (lf 8634058113476532584506) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 131407143526599) (lf 1130512371275055172) (lf 131407143526599) (lf 131407143526599)) (node (lf 3342663) (lf 8781532969282489057306) (lf 3342663) (lf 3342663)))) (node (node (node (lf 11611021453) (lf 3359103) (lf 7674737338654227218470) (lf 11611021453)) (node (lf 1396146124410372118) (lf 15704342556) (lf 1396146124410372118) (lf 1396146124410372118)) (node (lf 102762974726248130400632900) (lf 8265123247394833252438) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 811091) (lf 828759097586614280) (lf 811091) (lf 811091))) (node (node (lf 1269787) (lf 1053936880133685292) (lf 936857586492899398) (lf 1269787)) (node (lf 175926223011872) (lf 7084387488397454164012) (lf 175926223011872) (lf 175926223011872)) (node (lf 122610379350171) (lf 1130494775330652172) (lf 122610379350171) (lf 122610379350171)) (node (lf 210014640652382) (lf 891813890684928012) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 125905692565667) (lf 14362435670) (lf 8191327260602071187536) (lf 125905692565667)) (node (lf 48933166964805) (lf 1026920777310175286) (lf 48933166964805) (lf 48933166964805)) (node (lf 1153045214430691536) (lf 101166210785318) (lf 1153045214430691536) (lf 1153045214430691536)) (node (lf 3162407) (lf 7674728322658879438870) (lf 3162407) (lf 3162407))) (node (node (lf 90673421238057828838834188) (lf 837769590141796380) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 13624713357) (lf 981890277923520576) (lf 13624713357) (lf 13624713357)) (node (lf 57731273498665) (lf 1130525566220091472) (lf 57731273498665) (lf 57731273498665)) (node (lf 3539285) (lf 891809487940616224) (lf 3539285) (lf 3539285))))) (node (node (node (node (lf 1335431) (lf 3375461) (lf 999906875724562464) (lf 1335431)) (node (lf 11879702699) (lf 105558753935388) (lf 11879702699) (lf 11879702699)) (node (lf 6375989323) (lf 963880277192114248) (lf 6375989323) (lf 6375989323)) (node (lf 61030211084387) (lf 855766401699463176) (lf 61030211084387) (lf 61030211084387))) (node (node (lf 1433735) (lf 109960223064092) (lf 7969885246033140170794) (lf 1433735)) (node (lf 1515703) (lf 981890277923356712) (lf 1515703) (lf 1515703)) (node (lf 135804250415303) (lf 123159932829786) (lf 135804250415303) (lf 135804250415303)) (node (lf 8121147495) (lf 7305793433487435923464) (lf 8121147495) (lf 8121147495))) (node (node (lf 85837127663781805736280076) (lf 1053944576715079738) (lf 972886383914582086) (lf 85837127663781805736280076)) (node (lf 14161584323) (lf 963864884029325356) (lf 14161584323) (lf 14161584323)) (node (lf 1843421) (lf 1130512368188047382) (lf 1843421) (lf 1843421)) (node (lf 3547567) (lf 792716001010778134) (lf 3547567) (lf 3547567))) (node (node (lf 1035927981531652230) (lf 1035953267949748324) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 119310502125765) (lf 128655075131446) (lf 119310502125765) (lf 119310502125765)) (node (lf 107598678076773038304034852) (lf 138001058758704) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3260721) (lf 792718200034033690) (lf 3260721) (lf 3260721)))) (node (node (node (lf 581639) (lf 3244399) (lf 104465954013220) (lf 581639)) (node (lf 91880723694654925561987088) (lf 117653516222492) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 1712209) (lf 123158724870216) (lf 1712209) (lf 1712209)) (node (lf 1941613) (lf 882780298318970888) (lf 1941613) (lf 1941613))) (node (node (lf 5436219409) (lf 94560953106443) (lf 7674728336952530599984) (lf 5436219409)) (node (lf 105015911276699) (lf 136347495596072) (lf 105015911276699) (lf 105015911276699)) (node (lf 48934106603593) (lf 128658162139236) (lf 48934106603593) (lf 48934106603593)) (node (lf 13872496543863466164312) (lf 8560226073697495678984) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 35736342749213) (lf 963880280480464968) (lf 8781541999571487998020) (lf 35736342749213)) (node (lf 13490495683) (lf 123156845821996) (lf 13490495683) (lf 13490495683)) (node (lf 1008928926708973774) (lf 1130522264061280282) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3244303) (lf 8560054944608236683286) (lf 3244303) (lf 3244303))) (node (node (lf 32438747488291) (lf 16643981319) (lf 32438747488291) (lf 32438747488291)) (node (lf 119311039013001) (lf 1008908577555513402) (lf 119311039013001) (lf 119311039013001)) (node (lf 108203214782563847118798918) (lf 138003206307928) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3506497) (lf 7969786158045244817434) (lf 3506497) (lf 3506497)))) (node (node (node (lf 221195) (lf 3473785) (lf 891813892429758502) (lf 221195)) (node (lf 1532083) (lf 1035947767908483100) (lf 1532083) (lf 1532083)) (node (lf 1728595) (lf 14630469716) (lf 1728595) (lf 1728595)) (node (lf 13503516619794991923246) (lf 7305658325498614562824) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 14429905047) (lf 1138728) (lf 118760007991384) (lf 14429905047)) (node (lf 106115691372719) (lf 1117018059967332392) (lf 106115691372719) (lf 106115691372719)) (node (lf 136904298930377) (lf 138001461084168) (lf 136904298930377) (lf 136904298930377)) (node (lf 958573) (lf 936825693675978764) (lf 958573) (lf 958573))) (node (node (lf 12013854883) (lf 125353654517844) (lf 8191327255104513048646) (lf 12013854883)) (node (lf 127007083520195) (lf 7896071254737473241142) (lf 127007083520195) (lf 127007083520195)) (node (lf 123710025212121) (lf 1130494776941264932) (lf 123710025212121) (lf 123710025212121)) (node (lf 3391773) (lf 972878684648833046) (lf 3391773) (lf 3391773))) (node (node (lf 8633859947400709554314) (lf 837764092583575580) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14698537163) (lf 123157785346106) (lf 14698537163) (lf 14698537163)) (node (lf 135805726941351) (lf 1130514570432561222) (lf 135805726941351) (lf 135805726941351)) (node (lf 3293515) (lf 8560181047596826542106) (lf 3293515) (lf 3293515)))) (node (node (node (lf 253963) (lf 3473791) (lf 8191327237512327004198) (lf 253963)) (node (lf 1396180759362191382) (lf 963864884028997672) (lf 1396180759362191382) (lf 1396180759362191382)) (node (lf 12544308438262711230532) (lf 8412724221582542372950) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 2056439) (lf 7674638242969750470664) (lf 2056439) (lf 2056439))) (node (node (lf 50031738724379) (lf 11543863340) (lf 1071965575314260038) (lf 50031738724379)) (node (lf 141300197744825) (lf 8264979109117012951084) (lf 141300197744825) (lf 141300197744825)) (node (lf 122610245001371) (lf 138001461116940) (lf 122610245001371) (lf 122610245001371)) (node (lf 17249018081) (lf 1044936278015803404) (lf 17249018081) (lf 17249018081))) (node (node (lf 1368103) (lf 1008926172627337306) (lf 8781695128555888640080) (lf 1368103)) (node (lf 57729796874311) (lf 1116992771199762486) (lf 57729796874311) (lf 57729796874311)) (node (lf 7181492323) (lf 1130512369261789222) (lf 7181492323) (lf 7181492323)) (node (lf 3309863) (lf 8781532967083465801750) (lf 3309863) (lf 3309863))) (node (node (lf 95119232770189) (lf 981884780365135900) (lf 95119232770189) (lf 95119232770189)) (node (lf 14832771213) (lf 1116998268757901376) (lf 14832771213) (lf 14832771213)) (node (lf 66527500738633) (lf 5534653800828964536328) (lf 66527500738633) (lf 66527500738633)) (node (lf 3277145) (lf 12752191520) (lf 3277145) (lf 3277145)))))) (node (node (node (node (node (lf 286725) (lf 3473755) (lf 118759604551712) (lf 286725)) (node (lf 1062946280693907620) (lf 1116992771199516700) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 990906280788394124) (lf 8412697187890150195264) (lf 990906280788394124) (lf 990906280788394124)) (node (lf 13282196222757367775272) (lf 828739306377019400) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 647215) (lf 117656804573195) (lf 7969786166841337839658) (lf 647215)) (node (lf 105015642841239) (lf 1053942375476805672) (lf 105015642841239) (lf 105015642841239)) (node (lf 65426915254343) (lf 8486529212276024311894) (lf 65426915254343) (lf 65426915254343)) (node (lf 2056403) (lf 909828288926007304) (lf 2056403) (lf 2056403))) (node (node (lf 85232590831888008332066826) (lf 1008906378532012043) (lf 999913478834339920) (lf 85232590831888008332066826)) (node (lf 140750441922744) (lf 864785692092792876) (lf 140750441922744) (lf 140750441922744)) (node (lf 9224362949183415074970) (lf 1130525561656688652) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3187075) (lf 8560181039900245147660) (lf 3187075) (lf 3187075))) (node (node (lf 88858040197222780681601030) (lf 14630469643) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 48933703852101) (lf 8486484158687564480566) (lf 48933703852101) (lf 48933703852101)) (node (lf 15772475619) (lf 1130534359494672422) (lf 15772475619) (lf 15772475619)) (node (lf 3522857) (lf 8560181045397803286550) (lf 3522857) (lf 3522857)))) (node (node (node (lf 106663500660870) (lf 3539301) (lf 972891874627551264) (lf 106663500660870)) (node (lf 12819226795) (lf 1035933474257109020) (lf 12819226795) (lf 12819226795)) (node (lf 14027448523) (lf 13422461000) (lf 14027448523) (lf 14027448523)) (node (lf 13355938164705535475786) (lf 8191029983444245594120) (lf 13355938164705535475786) (lf 13355938164705535475786))) (node (node (lf 7600842271574581133446) (lf 119856096296988) (lf 104465954111536) (lf 7600842271574581133446)) (node (lf 1581241) (lf 963880277192015912) (lf 1581241) (lf 1581241)) (node (lf 135804653068487) (lf 128657491050586) (lf 135804653068487) (lf 135804653068487)) (node (lf 974903) (lf 8560172030501967134728) (lf 974903) (lf 974903))) (node (node (lf 6375612447) (lf 105558753935371) (lf 999913479236993104) (lf 6375612447)) (node (lf 14161633475) (lf 11543412780) (lf 14161633475) (lf 14161633475)) (node (lf 6510338127) (lf 1130534358420930582) (lf 6510338127) (lf 6510338127)) (node (lf 3260681) (lf 936831191234117654) (lf 3260681) (lf 3260681))) (node (node (lf 26940786663433) (lf 15301959780) (lf 26940786663433) (lf 26940786663433)) (node (lf 114912455614601) (lf 8043645209526441345082) (lf 114912455614601) (lf 114912455614601)) (node (lf 1062977070778040516) (lf 1130517867491098672) (lf 1062977070778040516) (lf 1062977070778040516)) (node (lf 3522871) (lf 999883785980084250) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1122313) (lf 3359091) (lf 1044939578161299492) (lf 1122313)) (node (lf 864788446912544912) (lf 128649974677532) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1513262256791076880) (lf 126457259802696) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 15906726117) (lf 828752500516749320) (lf 15906726117) (lf 15906726117))) (node (node (lf 14026940553) (lf 109960491499560) (lf 8191246178216592326704) (lf 14026940553)) (node (lf 1126004372998013082) (lf 14362001448) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 53332287332425) (lf 136355146301546) (lf 53332287332425) (lf 53332287332425)) (node (lf 136905775456473) (lf 8781695088973470040072) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 87046201075363972919820304) (lf 1035937874786959432) (lf 8781587035567761784900) (lf 87046201075363972919820304)) (node (lf 1630279) (lf 9150638997438796218412) (lf 1630279) (lf 1630279)) (node (lf 1004422578034032798) (lf 138000118136864) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3211543) (lf 7453277321781414592534) (lf 3211543) (lf 3211543))) (node (node (lf 90068884532267570048622602) (lf 102258474024988) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 8560226109437932765320) (lf 8265105217603160948794) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 128108608643239) (lf 138001998397510) (lf 128108608643239) (lf 128108608643239)) (node (lf 3227973) (lf 936849887898239002) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1400971) (lf 3375485) (lf 1044936279760633894) (lf 1400971)) (node (lf 1515699) (lf 1035951066443415580) (lf 1515699) (lf 1515699)) (node (lf 6107619411) (lf 15301640276) (lf 6107619411) (lf 6107619411)) (node (lf 1076488969238724782) (lf 8560036922513145774088) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 12416376969) (lf 900814492534374444) (lf 909834889216999492) (lf 12416376969)) (node (lf 864796144299327662) (lf 6863008545114027376684) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 1794139) (lf 1130522262853320712) (lf 1794139) (lf 1794139)) (node (lf 2105595) (lf 828755799320117260) (lf 2105595) (lf 2105595))) (node (node (lf 1351717) (lf 1138772) (lf 8781695123058330501190) (lf 1351717)) (node (lf 7896134315035445444742) (lf 9150449851752004452406) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 123709890961617) (lf 1130511269615927332) (lf 123709890961617) (lf 123709890961617)) (node (lf 3211553) (lf 891817189890899990) (lf 3211553) (lf 3211553))) (node (node (lf 26941055131685) (lf 981879282806915100) (lf 26941055131685) (lf 26941055131685)) (node (lf 129207314768067) (lf 128655343566906) (lf 129207314768067) (lf 129207314768067)) (node (lf 8781695141208057757862) (lf 1130531063107223622) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3260753) (lf 8781587012478017601562) (lf 3260753) (lf 3260753))))) (node (node (node (node (lf 286731) (lf 3318163) (lf 108864402407456) (lf 286731)) (node (lf 1433647) (lf 963872580610506780) (lf 1433647) (lf 1433647)) (node (lf 1062970472298741900) (lf 123158187999296) (lf 1062970472298741900) (lf 1062970472298741900)) (node (lf 136904835899593) (lf 7453115184498247565320) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 1302673) (lf 9060024348) (lf 972878685991010346) (lf 1302673)) (node (lf 7010591510958326464662) (lf 963872580610506792) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 65426780905495) (lf 126458199326806) (lf 65426780905495) (lf 65426780905495)) (node (lf 1728691) (lf 1044936277747367944) (lf 1728691) (lf 1728691))) (node (node (lf 119859250946186) (lf 12214919222) (lf 1044953873154637912) (lf 119859250946186)) (node (lf 4765294659) (lf 8412580083304722071596) (lf 4765294659) (lf 4765294659)) (node (lf 6241869909) (lf 1130493676490096662) (lf 6241869909) (lf 6241869909)) (node (lf 3252619) (lf 8560262104693537964044) (lf 3252619) (lf 3252619))) (node (node (lf 88859811120685952352403462) (lf 1035951068926492768) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 48933166948361) (lf 8486511180285328752694) (lf 48933166948361) (lf 48933166948361)) (node (lf 15772442787) (lf 1130511270018580522) (lf 15772442787) (lf 15772442787)) (node (lf 3309867) (lf 7969930271034297679894) (lf 3309867) (lf 3309867)))) (node (node (node (lf 2483134469) (lf 3359083) (lf 1044953867785797664) (lf 2483134469)) (node (lf 16040583343) (lf 109956800512028) (lf 16040583343) (lf 16040583343)) (node (lf 13893198023) (lf 8634040106774604464200) (lf 13893198023) (lf 13893198023)) (node (lf 131407411962027) (lf 855768600722751496) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 3288473613) (lf 128652189450268) (lf 936849889374634032) (lf 3288473613)) (node (lf 1531963) (lf 13422362664) (lf 1531963) (lf 1531963)) (node (lf 8191327264458147414166) (lf 9150612004428334268512) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16712130791) (lf 8191246156226359771144) (lf 16712130791) (lf 16712130791))) (node (node (lf 10671579287) (lf 1053947873035026443) (lf 1071975471321563224) (lf 10671579287)) (node (lf 55531042021443) (lf 117659287601196) (lf 55531042021443) (lf 55531042021443)) (node (lf 105784551419033653416149022) (lf 1130496975293464602) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3195149) (lf 1071939182068498454) (lf 3195149) (lf 3195149))) (node (node (lf 57727649128485) (lf 15435874315) (lf 57727649128485) (lf 57727649128485)) (node (lf 119311039013061) (lf 900822185693216826) (lf 119311039013061) (lf 119311039013061)) (node (lf 1062977070777794724) (lf 1071953476190060592) (lf 1062977070777794724) (lf 1062977070777794724)) (node (lf 3506491) (lf 7305676349792728727578) (lf 3506491) (lf 3506491)))) (node (node (node (lf 79791760605864921497911300) (lf 3506547) (lf 8191327236412815376420) (lf 79791760605864921497911300)) (node (lf 105564995944592) (lf 1008923970718318620) (lf 105564995944592) (lf 105564995944592)) (node (lf 15101206735) (lf 1026938369496236116) (lf 15101206735) (lf 15101206735)) (node (lf 15906676909) (lf 7453223270889304653832) (lf 15906676909) (lf 15906676909))) (node (node (lf 1237015) (lf 123151745089547) (lf 8191327243009885143088) (lf 1237015)) (node (lf 4094124061) (lf 1053962166686400552) (lf 4094124061) (lf 4094124061)) (node (lf 12691900407449987498056) (lf 137997836353544) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 1153058410315186360) (lf 7674521151578461880332) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 2885984291) (lf 13422362635) (lf 8560289157077627813956) (lf 2885984291)) (node (lf 98530627489893313900199942) (lf 837769591886659638) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 53332689952801) (lf 138001863180320) (lf 53332689952801) (lf 53332689952801)) (node (lf 3326231) (lf 8560081966206000955414) (lf 3326231) (lf 3326231))) (node (node (lf 102815948431523) (lf 119852807553052) (lf 102815948431523) (lf 102815948431523)) (node (lf 1663051) (lf 8265123232001670463546) (lf 1663051) (lf 1663051)) (node (lf 135805324288199) (lf 138003609010270) (lf 135805324288199) (lf 135805324288199)) (node (lf 3227975) (lf 999903581216423962) (lf 3227975) (lf 3227975)))) (node (node (node (lf 9887580933094851559428) (lf 3473789) (lf 1071961176059789350) (lf 9887580933094851559428)) (node (lf 1499191) (lf 1035953265466703900) (lf 1499191) (lf 1499191)) (node (lf 119861130453186) (lf 15704342612) (lf 119861130453186) (lf 119861130453186)) (node (lf 974947) (lf 7305676339897124077576) (lf 974947) (lf 974947))) (node (node (lf 1777849) (lf 981879282806915083) (lf 1044942878038360132) (lf 1777849)) (node (lf 860289795624386718) (lf 8043600165833586163756) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 12765570287955625000986) (lf 1130485979237498892) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 2105565) (lf 7305703363693911605260) (lf 2105565) (lf 2105565))) (node (node (lf 88255274378863047984037892) (lf 1008923970718318603) (lf 8781587038866296668234) (lf 88255274378863047984037892)) (node (lf 8486466157489704943750) (lf 9150485880549023481910) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1153045214564942040) (lf 1130534359360454692) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3178789) (lf 1044939577221775382) (lf 3178789) (lf 3178789))) (node (node (lf 90671650296583557193433100) (lf 1053936877918584860) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 15906513099) (lf 8633977051981774651456) (lf 15906513099) (lf 15906513099)) (node (lf 1908841) (lf 1130525565817438282) (lf 1908841) (lf 1908841)) (node (lf 3424597) (lf 936839987327189024) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 548899) (lf 3490145) (lf 891820483057057824) (lf 548899)) (node (lf 3154468903) (lf 1053944574500093980) (lf 3154468903) (lf 3154468903)) (node (lf 6376005711) (lf 126456722931776) (lf 6376005711) (lf 6376005711)) (node (lf 136355080093896) (lf 6124994647185017716744) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 1433739) (lf 100064886702108) (lf 7305793452179133595690) (lf 1433739)) (node (lf 9076653869361651826838) (lf 1053944574500093992) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 119311441748167) (lf 8412724223781565628506) (lf 119311441748167) (lf 119311441748167)) (node (lf 958549) (lf 972881982244192264) (lf 958549) (lf 958549))) (node (node (lf 51129505521691) (lf 864793387331960843) (lf 1071984267011932264) (lf 51129505521691)) (node (lf 6644359235) (lf 9150449846254446313516) (lf 6644359235) (lf 6644359235)) (node (lf 6241820701) (lf 138001058545686) (lf 6241820701) (lf 6241820701)) (node (lf 3350935) (lf 7674539171474529533974) (lf 3350935) (lf 3350935))) (node (node (lf 819750800901554310) (lf 15033524320) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 57729796874249) (lf 125356540198966) (lf 57729796874249) (lf 57729796874249)) (node (lf 107598678076773038304280644) (lf 1130525563669954602) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3506477) (lf 8560262110191096102934) (lf 3506477) (lf 3506477)))) (node (node (node (lf 73735) (lf 3506539) (lf 855777398694952996) (lf 73735)) (node (lf 35737416622121) (lf 1053952271081603100) (lf 35737416622121) (lf 35737416622121)) (node (lf 16040714439) (lf 8412697192288196706376) (lf 16040714439) (lf 16040714439)) (node (lf 9224444023324234301610) (lf 738665108095631368) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 5435957257) (lf 136348502523932) (lf 1071957878195994672) (lf 5435957257)) (node (lf 11584825526706189451290) (lf 126450682986536) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 9076798001593970114710) (lf 9150639026026098540640) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16577781943) (lf 8191264170624869285896) (lf 16577781943) (lf 16577781943))) (node (node (lf 14966579351) (lf 1116998269764829248) (lf 7969885260326791331908) (lf 14966579351)) (node (lf 11953868501719538221060) (lf 9150566939844758159404) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 123710025162911) (lf 1130512368456482842) (lf 123710025162911) (lf 123710025162911)) (node (lf 3326221) (lf 7305658333195195957270) (lf 3326221) (lf 3326221))) (node (node (lf 10920940892388331929608) (lf 15704342539) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 119310502109321) (lf 109963645616186) (lf 119310502109321) (lf 119310502109321)) (node (lf 61029942616103) (lf 138002266783818) (lf 61029942616103) (lf 61029942616103)) (node (lf 3408193) (lf 8781415875692177211418) (lf 3408193) (lf 3408193)))) (node (node (node (lf 109960827576454) (lf 3408249) (lf 828759099599880230) (lf 109960827576454)) (node (lf 3691405331) (lf 1117010363385823260) (lf 3691405331) (lf 3691405331)) (node (lf 15101206673) (lf 1008926169741606996) (lf 15101206673) (lf 15101206673)) (node (lf 7449960527) (lf 828753600028393480) (lf 7449960527) (lf 7449960527))) (node (node (lf 84023517546408279781031942) (lf 327687) (lf 108864403341382) (lf 84023517546408279781031942)) (node (lf 106115691405495) (lf 1053965465221333032) (lf 106115691405495) (lf 106115691405495)) (node (lf 136903762043081) (lf 1130500272620437512) (lf 136903762043081) (lf 136903762043081)) (node (lf 2056427) (lf 8781325796003048243212) (lf 2056427) (lf 2056427))) (node (node (lf 12013838499) (lf 117657073008724) (lf 8191291226307494019142) (lf 12013838499)) (node (lf 98531217821735768159698950) (lf 102266795671606) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 12986944728738600452128) (lf 138003608223776) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3277083) (lf 891813891356016662) (lf 3277083) (lf 3277083))) (node (node (lf 129205167055019) (lf 327708) (lf 129205167055019) (lf 129205167055019)) (node (lf 12175328519692063694858) (lf 119859250413626) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 131407143526567) (lf 1130522266879852612) (lf 131407143526567) (lf 131407143526567)) (node (lf 3162443) (lf 7453376403172240179226) (lf 3162443) (lf 3162443)))) (node (node (node (lf 94567664820362) (lf 3383707) (lf 7969885243834116915238) (lf 94567664820362)) (node (lf 1396180759362289702) (lf 1117021358502264860) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 12544308438262711230546) (lf 8412697199984778100822) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 811059) (lf 855780695350837256) (lf 811059) (lf 811059))) (node (node (lf 50029859676187) (lf 11543085063) (lf 972886383511928902) (lf 50029859676187)) (node (lf 1441187618913386528) (lf 837764094328520748) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 121510733373595) (lf 1130496974353940492) (lf 121510733373595) (lf 121510733373595)) (node (lf 25636552814) (lf 936849886958714892) (lf 25636552814) (lf 25636552814))) (node (node (lf 15369281699) (lf 1117010364392734806) (lf 8560262142076933308496) (lf 15369281699)) (node (lf 57729259987013) (lf 1035927976699134006) (lf 57729259987013) (lf 57729259987013)) (node (lf 1859683) (lf 138001058676774) (lf 1859683) (lf 1859683)) (node (lf 3211559) (lf 7969876227838769135638) (lf 3211559) (lf 3211559))) (node (node (lf 90673421238059478307602444) (lf 864791188308672540) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 14832771269) (lf 1008911876090396736) (lf 14832771269) (lf 14832771269)) (node (lf 66527500755017) (lf 1130531063778312272) (lf 66527500755017) (lf 66527500755017)) (node (lf 3359063) (lf 972874282441244704) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 1597575) (lf 3391845) (lf 936857579513495584) (lf 1597575)) (node (lf 11879702695) (lf 963875879145439260) (lf 11879702695) (lf 11879702695)) (node (lf 7449731147) (lf 981894675970031688) (lf 7449731147) (lf 7449731147)) (node (lf 61030211084331) (lf 7231799291609604079624) (lf 61030211084331) (lf 61030211084331))) (node (node (lf 1695879) (lf 9060384796) (lf 8781541985277836836906) (lf 1695879)) (node (lf 16711622839) (lf 1035933474257109032) (lf 16711622839) (lf 16711622839)) (node (lf 119311441649815) (lf 8486529214475047567450) (lf 119311441649815) (lf 119311441649815)) (node (lf 8121147479) (lf 7453367386077380771848) (lf 8121147479) (lf 8121147479))) (node (node (lf 10478164998020038606860) (lf 12482723847) (lf 999907981678854214) (lf 10478164998020038606860)) (node (lf 15235326147) (lf 981879282807242796) (lf 15235326147) (lf 15235326147)) (node (lf 1826911) (lf 1130514567211335702) (lf 1826911) (lf 1826911)) (node (lf 3383707) (lf 101165136347158) (lf 3383707) (lf 3383707))) (node (node (lf 8486322024707295297670) (lf 1053967666459263076) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 128106595147973) (lf 136351656640566) (lf 128106595147973) (lf 128106595147973)) (node (lf 128108474425509) (lf 138001461411888) (lf 128108474425509) (lf 128108474425509)) (node (lf 3309873) (lf 101165404782618) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1122439) (lf 3285391) (lf 891813892295540772) (lf 1122439)) (node (lf 11215841098488869093392) (lf 119852807913500) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 53331750412361) (lf 9150593976835685220424) (lf 53331750412361) (lf 53331750412361)) (node (lf 7315742821) (lf 891787497707929608) (lf 7315742821) (lf 7315742821))) (node (node (lf 9731940489) (lf 94567328481320) (lf 7969876242132420296752) (lf 9731940489)) (node (lf 105015911211163) (lf 1008923970718318632) (lf 105015911211163) (lf 105015911211163)) (node (lf 66526426882133) (lf 9150639028225121796196) (lf 66526426882133) (lf 66526426882133)) (node (lf 1693419988264583272) (lf 8191327221019652587528) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 35736342732817) (lf 1008916274136809479) (lf 7969903274725300846660) (lf 35736342732817)) (node (lf 125907571876035) (lf 125355869110316) (lf 125907571876035) (lf 125907571876035)) (node (lf 8265145767599913156766) (lf 1130525562596212762) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3260687) (lf 8781415873493153955862) (lf 3260687) (lf 3260687))) (node (node (lf 58827831894059) (lf 16644104312) (lf 58827831894059) (lf 58827831894059)) (node (lf 128107132035209) (lf 1026922976333430842) (lf 128107132035209) (lf 128107132035209)) (node (lf 108203214782563847118798886) (lf 138003608961118) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3522881) (lf 104465953931290) (lf 3522881) (lf 3522881)))) (node (node (node (lf 352267) (lf 3506553) (lf 909828290939273254) (lf 352267)) (node (lf 1466531) (lf 1053962166686400540) (lf 1466531) (lf 1466531)) (node (lf 5839167571) (lf 1026943867054456916) (lf 5839167571) (lf 5839167571)) (node (lf 131407411994831) (lf 7453232278088559411208) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 963870386419851398) (lf 136348502523944) (lf 122058542874718) (lf 963870386419851398)) (node (lf 106115691372703) (lf 15435874344) (lf 106115691372703) (lf 106115691372703)) (node (lf 15101272265) (lf 1130511267736879112) (lf 15101272265) (lf 15101272265)) (node (lf 893021) (lf 999876089398689804) (lf 893021) (lf 893021))) (node (node (lf 15235080355) (lf 128649974677515) (lf 8560262136579375169606) (lf 15235080355)) (node (lf 118211393167559) (lf 8043645207327418089526) (lf 118211393167559) (lf 118211393167559)) (node (lf 123710025212113) (lf 1130496975964553252) (lf 123710025212113) (lf 123710025212113)) (node (lf 3473693) (lf 999900282413105174) (lf 3473693) (lf 3473693))) (node (node (lf 8633913991695816810634) (lf 864785690750451740) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 15772278987) (lf 125356808634426) (lf 15772278987) (lf 15772278987)) (node (lf 131407143297191) (lf 1130517868967493702) (lf 131407143297191) (lf 131407143297191)) (node (lf 3342667) (lf 8781541976481743814682) (lf 3342667) (lf 3342667)))) (node (node (node (lf 385035) (lf 3506559) (lf 8560262118987189125158) (lf 385035)) (node (lf 105015777091751) (lf 981879282806915112) (lf 105015777091751) (lf 105015777091751)) (node (lf 1761367) (lf 8486511197877514797142) (lf 1761367) (lf 1761367)) (node (lf 2023651) (lf 7969786148149640167432) (lf 2023651) (lf 2023651))) (node (node (lf 50029859659795) (lf 1116987274916986924) (lf 936859785516154954) (lf 50029859659795)) (node (lf 141300197744817) (lf 8486340038001930223660) (lf 141300197744817) (lf 141300197744817)) (node (lf 120410684874907) (lf 1130511268005314572) (lf 120410684874907) (lf 120410684874907)) (node (lf 17249018049) (lf 1071957875780075532) (lf 17249018049) (lf 17249018049))) (node (node (lf 30239321546787) (lf 1026940568519524363) (lf 8560289168072744091736) (lf 30239321546787)) (node (lf 44535120453641) (lf 8265105215404137693238) (lf 44535120453641) (lf 44535120453641)) (node (lf 15504023779) (lf 1130514568285077542) (lf 15504023779) (lf 15504023779)) (node (lf 3326247) (lf 7453376400973216923670) (lf 3326247) (lf 3326247))) (node (node (lf 130303739125925) (lf 1008906378532012060) (lf 130303739125925) (lf 130303739125925)) (node (lf 15906513037) (lf 8412679173491640680512) (lf 15906513037) (lf 15906513037)) (node (lf 66527500738601) (lf 630578716770140168) (lf 66527500738601) (lf 66527500738601)) (node (lf 3342681) (lf 107764488110112) (lf 3342681) (lf 3342681)))))))
set_option maxRecDepth 524288 in
private def p41961 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x342966cdc3258e357c6ce52c980d2109c0534d5fa5764a3411580430db61b6436b827f05de065c04a80a3024204e409880250296054c1f492c91abe35246988cf91ac236246d58da5022613ac0f589e69abf00e49728d5f259a4b3c0f381e919e54b3610a8d531a0634e46f780b9022610949524d5f8db233dc6af8d2f1a8e364c6cb81ed022613ac4f352c9826a025494692cd1a254b1e11580432592054c968822b1b861b9c36d92ef024204e409a813106160b9c13792c6a5f34bcc04447138e26022297bc8530e914b1e03192c725ca4b546ce52f5891a345a96ac2151a2e352c6998039019a02e406892d525e71d24978c8530e791c4e389873ea5df08ac37386db24d54bb638a879ea5d704a40958d22a5d300241a852e78c4a347a972c05d00be34ba971c0bd016a3392970cd310252345296fcd2f0252344a96ec8630e894a9601c92a4a5b700e401580b325b3012c942c089250a1c8296bc48d01ad4b5668b8dbf0072109404452d38456010c968c27f032d1d5e41f8756a59f086402f86d90dae107c3128b33038a1e24385873b011202e469484eb1aad4b3695080250db21b5c0518139026a0fa468a8d0f1a16347c69181e70c4a13ac59952c98d124b2413f826ca5971b9c36d808f24d5359e6b38cd106f235a2964c6e90456018c963820724f601da963c6db0dae056c0f14ddb829e017c1fd83f11bb637c4019831100314b1636d82fb04fe0b9a389c7130e960342961c21300761b6c04492890e7a0bc438782e70ef209bc0c352c185e209bc1735299a5321dd295fc12901a1483611e920d030d4af64318774a5771ba436d86d7041208340338227257305540f152b790c61f2a95ac415007a04ac04487390e7a1c1c38787e10f9e110c290834ea567219439d52b18eca0512951c0cd00724a8a936c6e70db649b2957c089255b4a143b25283a506044c0318d08a5571b9c36d82e705de088418552a98d1219f40208043052a49f2953c7070e42012a952c0cd01124a8e39c873b0e7a1c1c385870f0eca1d4c3a48145020e148406952a1826246a294fc74b107e1dea94ec0d100964a6e3a2929990c61c8294bc2a705cd370e94b82a71b854a5e36d82e7053a370a94ac877108d4a3636d86d700ce4a328f7c06923dd4a4e38a877ca52321e4418c86b10614a3e3be80890e2a1d02946c22703bd4a2e0a88186a51308f4943c0890f324a164318738a507044c03b8d08a5031b6436b8421083a49fe6f492171be149f636d809b013a0bba93dc6db24f3023c93bc09105dd49d6021822b24e7054c0cb5271853e1b3a937c0430456054c0cc526d81220314935c30b05d549a634d86f7234a1af28d4c6db0db20446032811085d31a6c8d442e785d2028417347a781460baa38ec71d0f4d499e0ae815f0d21499630686cc8e371c6c42f526381ba0a5208dc0fd0235498634d86f8a46748cc3d4471990b21c643dc82f2a4bf08c4179525d8d520d2c24852438dca155c9218868a4b71acc14f86d0a4b31acc37f82a30da1495e40b871b24ab1ef417a5253a3ea009a928c71f0f69493e2aa869708be20543f78476a49b05540bd524b8d4e1be2924c7b50f4321dc3d05247814a1512922c13905d9490e4358812a483029417646c18d261b0291fc51b0de548f635884db24771bfc91cc2a90da1212e425867a8fdf216c3f75237901220643d7480190ee200291ac801246721dc42a52318e321e9413c522f892248b63f587f790ee1fda915c16304520772914c22703b5489e11281dca44b192428d83e50809488e2a9922190b2216c40a521f8d4e09da90ec697097a117c23a415782ae0554164521b858a0b2490cc06702aa089c0ee521780d210bc19083e8a427484c75c837d1d59485637e86d4a427482475e83811d55484637e8618a41f08fc906c77510c61e62164c6db0591482e04780930a8548261c9837b1d61481e02283690d6a0d9a902c7d1240720fc3a55201808a10bc8ffc36923fb17142e78690a3f7097413651f98132027c01351f78dca208442d886ca3eb055c0ac8690895f1ad42578045085e0da28f9c045085e0d9a8f8c0690dae33a48f7c43107d147b621c80a6a3d7147420551e98dfe1b528f3c6af0da547962098446a3c70c7418f82690d21478628e840ea3bf00fc1df8056a3bb194437951db8856116a8ecc6190c261abc36886e70d21475e01f80c500ad475601f83b900ad474e1a791d188861f2c8e7c8630fc147360b98026a397088c33544b5896a1a0425751c98dce1bac2ba51c78aca157c37951c599c613ac6744541885201141cd831906d114f62a080a30a79470e01f80c70766015a8e0c46b0d1e46f413651bf8dca0bcc434886b0f6d46f60bb8026a37721dc43351b982b6076a8dbc6930d7e16648dac857103f21ac40f51b38ca246c628e86f2a35f1a3c340812f02620a4a8d6c50d09dd11462288459014d46ae349869b0bd217b42f7865323531afc8d3c6f7234b21548d1c87710e9468637e82a5233f1384368519d8d161a042f485e3045a065a8cdd19b18c612fc641519b8986132462951998d261a843605197a32e0b2c1698a18a32f28ac1678baca32b0b4c16a8b14a32728ac16889f0a31f463c8c8c64115c1463e0bc8a80a31b094c8c5c2cb056146262868521230f119c2765185830606d235ec6930d79) (q (ReplayFast.packedGroup 6 0xe4402653458db21b5c9a253ef8cd2356a6b3c0a3012a00dc02386d90dae35ac90b83e91ad20c3418d848d1ace0d3a9f6c6251b1949ce050809b24e54fae1bc8350a7d316c40cc530f8a9e1122978c0a301421b5c2e6866ca59f028404a86d70db64a2c0c3930f1a8d4a7601b92cf101e1df40c38013000e4a72967c0370e521d349675281884a4a020c6d2f103194f9e6a992171aa1350e6a393cb1a854f962a792ad81124ab40a453e3811e028412653e1a7aa33ba9efc6d90dae10742108d1f242e34729b9c09526e54ae636d822126fd1e3e407878e9ac31b5c36d8d611b12019c95c53cb82aa4f2a9eec3e91b491f1e42987c6a7b71d0c1aa87d58f661f529ecc20f018235e49ebc2fb04994f5603186d70db607ec0ef5323a64602229e9c73b01114f4604491cf8892473c39c53cf80ce4e9a17cd3a905f14f3608993ab19f54f2e36b86db00ce07e40f053c9a69e050a969c15325a54f1e9a68730a78b033406853c38db64f0a9ccc04327314f0e09893c184420baa9dfc05f03854e5e3499396a77b0b4411c82f8a7770b2c17953b9843a078a9d3c6d70db64e9a9dbc3fb1be94ed643c87ab90d61eaa9d9c037016604940a180d125ee1da29d8c7e90f661cda9d7cd2b275b03041008246a757018c060820100ed4ea642c87b88e2f1c5c3f453a782b608940f153a5843e065a9d1c6bf27431b9442b886b10d11e164228784a73f1b9c375856f0cfa1a1c25886d71a2235146c28d83090a1534640539d81c60c1a38dc71b0fe54e6610f9272a44348842aa5389a7324e229cdc6db05f60b9a9ccd29726ea34d29cbc69b0d7d4e569a48d72a7270a9c136539190f2200e4358802a7134e246d9538f8d421afc13b81a905e5216642d8858a71b1d04044538b8ff6206443f47ed90d61fb29c4d2a11a654e1e1f48dc8a4a3078c6c647a985e649443d453858d4a149437c5383a67237229c0cdc9083e374a9bec0650dae1b6c9be537f82620bba9bec1df014246a29bdc14b03c14de62f891b6a6ef04bc8d4537580ca4dce36c86db021d4dc612982b2a6df1b5c97dc22f24d710b43344a7d950208c453e8d5f1b864a5c9548d77034e06a466d8dc124d649b6047926ca4d71a1433e8057075a17b497d4a7da52e08c437386db045e29f493551c5a38a3332296c1010a5a34fa9b6c6d70cd14dae36b8b09887219a253ec22f252e4a3411886d90cfa1b9c36b86db0d0e028c0908131026a04e433692e506164c2c2ef82e7096e09bc5848db51b7e4dac53f852914f94dae21082370476345c699848d26d303349a14b098db22c2c58485291b7d4d9e21680a6a5af08441098d70a5ab00e46cb8d9125aa04b496b5345884210749a253658db604d414082eea6c702fc9905361811e025403b535b8db64d6a9afc6d70cc94d6e9ad82eea66b4cd468581231a194d760908d47024646a469752b3838a02249598788a52f1b6c14e9296a6b70a6c175470f8db21b5c6c992171b211c1e01d821501121cf438787790e721c1c3cc86db251609bc9ad82e6a587019c11386db0dae077c0f181e502964b0a9adc2f104814d6699c9357805201ba9aac08926a74bc4945535190a61de29a7c769269b214c392534b8db21b5c671921719c14d260718d5f267a4d2c6889349024a351299ec05d26794d2e05c8d44a693357c68880391b864d1c10a80890e721cf4383870f0eca1d246a2934100721b6c36c80d101a609bc23f82e705e205242a4853d0a4a36129a3c6d90dae107c21193459afe485c6be53438072022497980d6a683033499e533f90ee1ea299ed2a11a594cee05182eea6731b6436b92171a020fc46ef5337817202d46675335824a04a469453339afe16ec6ee533190ca1cba943d287047d4cbe43a86f8a3771a4c93088758dca46ec43a471f8e3e21d437c532d9bbe4c1c6fa52958b3219ec94a881ca6570184996803b026a4c1c6cb86db02564cac04492890e7a0bc438782e70ef209bc0c6532d8172351a995c135260e365c275812b00c200ec0f2870b011202a4057932119ed1c2e030803b0e761cf4385870f0fb21de40c48017802e0f4a994c8650f114bc69788778a64f00ec9865307886a4c1a907cd7f19c64c3405a920ea64b048c089808900de4c8e39c88630e594c860318076a63f1b6c36c8ca517ca03f453952e9883e108c6ee47758faa1c5e04487170e851c563ba877d0e0e1c5439087d325d14c76387931b8e7a0222971d2e3042a1b6c36c92e51a5e364466a8423194a2f94080931981121ce439e87070e1e1c843e792e9a5d2013a98bc08906a21cf498ac8530f9d4c4e01d803d1af94c4602f82150db61b6436b93110832330c6528be5037608fc3cc87070e721dd4044930d020234b2988c6d91b02377c98684230efa1c543e9835106aa0c4c23f8deb0862151a987c14b03c54c360a88188a6171b9c36d86890cfa0a5418582e6a6130c4c2468356a60f1b6498053058b760d42981c03b0db61b5c0c3928b0296362411381e2a60312a42a352ff8db21b5c20f84231b4a485c6d152fd8c4a0c4c27583d8a5f71b5c966cb430caa2d12963d2171bc9357e96392bb251a370c6af92cd1b154b5606692a11a5d4b366e192c71abe08ac37386db00be4b3418582e705d609bc1448121027204c496a52ef819a1c4a968cae103762a62967c04b000a) (ReplayFast.packedGroup 6 0x4f8468a4d258146026c33e86870b6216ec2db8d1d1a4a0dbc1b483a90961361e94781889a5701dc05180a10dae34ac3348d269a5701dc68882171a52348c9ef93731a16017409080371a56347c27586251a1a02cc044873b10ca1f641eb4d2ba6e6342c02e81210146025401b86d90dae485c1f48d1d061a0c6c2dd8d1b06f20d443e788530e7a02240598d0c9a5301dc09c8cfb826e3462424c0a1012a1b5c36d814b02a2078c689418b8db21b5c20f842327cd01de03b818b1a991d3605180a126d9062e03b879f1aae062c9b98d2910921d349b98d2900ba048405180a10dae352c17d8d49016a4fbc6a4842525861c1c6a34849811e02840d38d4b27ae35223cfc1391a991e761b48371009d1e6e43588490cf51d360c580770146028436b86db05ce09bc3a6821b27dd1d3601b8121259e1df4407874d278909060f281c28317351403bd3af00ee062c120879b04de4e6c6bb479b84824ebc03b818b027236149a29341267a4dcc69680b30242028c05080370dae4f149d9874b022620fc67a873f27aa02246b882190cd2361a120c077275e062c06780a301421b5c6b9930b0cd24d220c5c13901664dcc09080a3012a00dc36c86d7031633ec9ec879b0ed21dac429883f0e1a1c943a487790e7e1e74120804b034e06040bf8d311b56017406680890032107418693dc848302cc09080370006001401480d30482069c0c08dab0112123420b841d26723692120c47f0166028c050809b006e014c1b882411ac236ac10b930d091a16c41b68da2848302cc120479b99f6062c09c80b3024200dc0a4879b0e8a1d2c431883f0e421e6439f879f009600a401682411b56153c695424184260902695ccf91b420fec6d3479f827202cc9b98121006e069c0c08d311b5601742a780891b4e4bfc9b78db08f37048405981490dce1b6c0c5826f05ce33ec18581390f36069c6d5854d01de36a23cdc1210166050c0a493d90dce1b6c0c5826f05ce33ec185813926e600dc695805d019a044c95180d30f361e7c2928853101e36ac68387250e82084c0258053011200b421f93b71bb134ae1358d2aa7b31b6c67d80b326e604840508095006e1b5c0d192510e421c9443188530e8a1da43cd814902864a8c6988213047a07940f381df1a5d4a8e09c8121019a044c06985251b56341c109823d03ca4d8267dc18b04de04e405993730242028c04d8037273634cc6df805d019a33ec6b1802b029a4944390872510c6214c38287450ed200640698149061a11fc24684850a9e36d46de8db907460d9a67dd3731a6601740598121006e4f2c9e68d8b02864a8c10b876b011220fc20b841d08421ccc9ac8db683174dcc090940119f634c469982fb031533ee0909401016600dc02e80cd278a4ecc3a2874b0226218c41f818b0e421cfc3bd925127fa0bec67d5251806e068c015804a99f733ec9d58d6280ef4ebc03b8d788eab033402e8755020901de9b98d3500ba49440598121011e025401b9407280a372ca048029005600b467e8d651b8a01dc9d581e507ea367c6e481a70426104c94453af81664dcc09080370db60bc49d7826f05ce4f6469a805d280e4944a028dcb281200a4015802d19fa35946e293ab07ea367c6e481a70426104ca05d28500a550269b98d35019a0174067813b01660484051809b012a00dc37586d90dce1b5c026872110c61c143a2801901a60c3423f83e90a7a37242ba8311062637146e3839d06cd5016a0393731a6a033402e80cf027602cc09080a3012a00dc36c86d7280a013439088630e0a1d1400c80d3061a11fc1f4853d1b921524a045405805200b4a028cfca8134dcc69a805d0166048401b804d0e421c9443188530e0a1da400c81450622502c6e252518142025436b86db029605449285407819e4dcc09d86d906e250246e594071b8a0de41c78dc71b9a12642b0853ca8130dfc1ca94091b8e12646e65407a6e634d4066805d019e04ec0598121006e501c069874510c61cb4a0583fb26ae33f2a05c11307f633f2a03c0a301361b6423f853d0ac2373424494071b8d50261b880a301360dfc1c58dc71b8a501e18c8366a80b0fec6e247558db21d543a9885310ca1d243b380d327f7051423f85490a794f6617886db275e09bc1738d78a75f0bc405993730242023c0508037031634b402e93c50e8a1d2c431883f0e5a1c8439f93fb011250146ae802b009606b46b98d77048e4f640f293af19e95016059808f012a00dca02804b005233d49d580771ae607f496b5405a6e634b402e82f10166023c05082371ae64eac1238cf503ca500e01493aea7f74d149fd418ba6e6048404780a12802062c1268d3083170484a00818b016600dc02e93c50e8a1d2c431883f0e421cfc3bd93e319f24ff401481a30095500605981a704264a729ffc5b10cd94ebe089806c831702cc090808f014200dc9d7805d278a1d143a58863107e1c8439f877b0316069c0d1824d27fb048405180a10dae35840a882170112063c97f85b10cda36c20c5c0b30242028c05080370dae4a740258213042e086c003802b1ac2062c9ea85b10cda36629d7c0b326e6048405093af253a084c10b8d3127aa34ba9d7d3730142069c0d193af1a614fee6c281391af14fe61088d9ea7ef0a7414953f58146028436b841b083e37946fd93f38bbe19b29f8c037005a))) (q (ReplayFast.packedGroup 6 0x4dcc02493cf25ca048401b86db1a5249cc978813b25fa370c10c80890e721cf443188530eca1d246b392a51a464b046ab52a59ace01249e787551a524dcc978813b25fa370c10c927325ca048436c86d709d64ba490b8d53254a347a974c75526e601249e792e5024235449528d1c9acf4dcc02493cf25ca1d549398121006e34a4978813b25fa370c10c80890e7621943c486d90dae03f46b392e91bc9359e07e937300924f3c97283090eaa49cc09080371a524bc409d92fd1b860864044873d10a61d243e7873b10ca1e2436c86d709d64cf490b8d531a3e044c68193ab26c207946b3533d81f6048468e852926494bf6184804926e604ec9628755014602849538db4a5e31d5409a8daca4e7028c05086d90dae4db49408de527ea49ca974cd57242e044c6f78d070c4a4d840f281c6a4ff1b6436b927e9b5b1b6436b8dc71b9e485c2758dc89a531c3c2758d968eab1d549c44d1b8c4a37223aac6d91b5a1b6c5eb8dad25fa048401b8d291a3604e43cf87551a31346e97e92e90e9a4dcc02493cf25ca048401b813b1b86346c044821926b203346894d1b9a3634a697e92e90e9a03ec694813926b24cf26d6d34525fa4ba43a6937300924f3c9728121006e4bc46d68089270e0d1c36c867d0dae1a1c25b813b2682370a6d6d2fd06124dcc02493cf25ca048439d88650ea6041c0668dad1a314bc69a292fd25d21d349b98049279e4b94090803702064bc40449359270f04e49c1cd8d0432374a9acc049279e4dcc09080a3012a00dc36c86d70276370c10c8d131b2e123427593251b261d2c1f4883f061a0c6c3e8834f06f2363a978c1210db21ce439e886310a61d943a48d1b0a3e04e467dc79f19f64fec9924d1b8e7a214c3a4873910c61d9497e830900924dcc09080370db604ec9628d4b1a364b060a192c12789346e97e92e90092028c050809b012a1b6436b8d2309d6347c1f492f10636346a97ed2e90e9a4dcc02493cf25ca048401b80cf026a33ec6c68dd30432022439d88650fb24d6497e8dc8a6b34dcc02493cf25ca4ba409080370e9a374c6c682190112028c050809b012a1b6436b934987d24bc418d8dc4a68b03f407c8d2902721d346948dc3026a0d1c02493cf0db219f436b8687096e4cf49a0c2191a26365c246865918f14cf669481350612012496292e926e64f3c9728121006e022439e88530e92345c992848d1b7d34a6974874d06124dcc02493cf25ca048401b8d8d1ba6353410c8113011233f439d93ab26c221946b281e50e121e246944d67a6e601249e792e50386071c0a78d6f1ada18946b34d0f9a2633bc68793610483053c1205325806e034a98cc48d1a3d4c1631283d8a5e31cf442987cf061a009401b837927d20d42974c74d08464b466e18dd2a59f153c9e852c7a58a36fa6d6d2c51a2d34c69a687e4861301249b981210146028401b86d7061234c46cf81350272357c68a8dab0cda4bc495380cd0b6236b46d1838508421234069920506a94a9e36b93f29ab306cc1c28d0d806e4c62184d2a70092028c05086d70cda177c2d892f106124dcc9e792e5024200dc3cf8d471a9a35646a88d57042204d41c284211a1a022424693daa54f0c240248d5f1a9949ce90b8dee9a6b12349a14d2980924f3c6c6937325ca028c04a80370db21b5c015814f003207141868625270d0c26373804901461b5c05086691abe0c249e786db1a5234d45d68c190376363269ad3cf0dae1b6c11c92d11b1934a602493cf01461b5c05086691abe34949b986e91a5234d40358113041227c2694cdd31a52106420f8423270534a69b98d3500924f3c9728121006e4a1c04481ad0e7a3594694885324e634643a4826f27894a8e9748de9083637c267dccfb1b9d4a3e0248dd9a79e36326a7c7390111350e1f88dc89a5335946d9828324e534969fc8d8c9a234a9c39c4d0b9b5a172c6d14cff8db21b5c20e84211b9201de90b8dc68093028c36b80a10cd201dc09a80490f33374c10d8d78809301dc09a8dd300ee04d469480491b9d08fe9638dee8093342c03b813519fe01246888d79014208fc0d381a31ac108fe2128121006e0174044873910c61e6409a80a1012a1b5c36d8d8d1b3e077c0f2823e9a2301dc09a93731a69012603b813526e6012469a4cff99fe4e223cec7210f3933fe2128d0b024200dc02e80890e72218c390804919fe35149288d4299ff10946858121006e017404480490e72218c3968077026a017405080950dae1b6c6c681df27aa0794a018cfc809310946858121006e0174044873d10a61de43e7873b10ca1f6439c88630e5a01dc09a80a3012a1b6436b8d11242e0fa41868d25063610f41f88d4f19fe0124680811326b133fe02e8d7b19ea00b4089806e8093017401b85bb261a0d440248379264a33fa6a7c0371a8a35446a78d2b8b764faa692c09501461b6436b8077026a1094090803700ba022439d88650fb234441f4830d242e1cf442987cf1a4a35146aa8d5106fe4c12692c0770dae1b6409a8425024200dc02e80890e7621943ec8d11242e1ce443187e11b96371c2a7837f0885344602e84251b9213ac1ebc62507ad342e03b8135109302cc6a640779a5201dc9b981210142025401b86d70db6342c6888d2300ba21249ef8d2b1a26078c01281551a1e068c3a68d27043634946c380b50156) (q (ReplayFast.packedGroup 6 0x3694973c1a70e0d49ce1138dc88f3b00dc36b86db00ce4e9c0f18d7f003a00940a58155043635ac04481a300561ce46c388630b621e749994d11806e4a2c0d38db705f636920dec09901fe13ac6f892810256017401b86d70db64e9c0f18d7f02aa086c6b58089034600ac68840ff837a03fc2199272a54b10cc9b65273a4e64db207fc1bd24e64a940de92730dae03fc3344dd3882600dc1898dd2a50700dc6e9c37f06a103fe0de8def1bea026421b8de506260dfc6e780ff1b2e374c94192ea8e2b4a2c96587149ba71b6c02482ef06fe06f46f78313082600dc36b8dd306a24b2e2d88664a5830bec6df4d6f811235bc39c4dd384de37bc20980b700ba00dc3e787d110a620fc39e874b0112085c6c281c385124f140e140ff80921b6c177826f1bea02dc02e80370dae4e9c0f18d85029605546b681a30056013c39088630e0a006407f8dd2837b017436c86d7025613ac0de8097014a083c111822d045e08a49608d8d1b5a37246cf83eb07d202d41868da1256b16c43314da1806e108498e8d7a99f302d40558cf89af700dc3e7877906a20de46bd8da102a2069c0c44d8f89d604ac02e8037027636243878d711b1e02ac0148421034e4ad2960c1bd045e083c052809709d61b6436b8dad1b92372c1f4830d0ea94ad61bc874d8e9a02226b7c8630fc21112686c3791a1935a60d38d86837b1b5c93586d70cd206f427586eb0cfa1b9c36d8687086e10cc6ee8d6f096e070c24685230ae22f1a691c6d70db6019c0f1801d0dd21b5c36d806703be078c05381551ad11d4e2918442837b03f408181bd0ea6348c939c22f1b9d348e69180490db6373c17782eb04de0bc49d98d568ea703f4080805d006e1d4c21e9273041e088c11782290482363467f8d9f015600a40f4932300d94a96216936ca51f007c053475380ba1bac36c86e90dae4a3c034843307d20c3418d840f00d649cc107822f04821d4c6d652738dae49cc947c4eb037a040c07e80490db6070c6e4822f05de0bac13782f12766354a0dec1bd1b9e08bc941d3651b7d374e6fa805d0826374c6cb821726a9374e6fa8413079e017437586e9258636ac9ea840a837b06f46d6822f250506f6275810301fa040402e80370db21b5c2108dd3251e10f4216936f04823724055802900d20fa4186806f0e621cbc42988650e1a1cec00c81bd01114a3e27586eb0db21ba436b8d6f00d210cc1f4830d0636103c0359283041e08bc3aa8240a5071b5c2758d6f24e710cc3344d6f9b9208bc6b74dd38dae374c2168d071b1a376e11786689ba7010402486eb0db21ba436b8dd300d210cc6a183e91b1a0c6c1179365081e029c06092ca9ba7364c6e482271adf4d946db4d69818608326a1c6db00ce1b5c11481e3004a1b6421983e89a0f10b43c4c6d7045219a23aac05d0ea702dc1bf92b48e9b1cf49a6804e8613341c1f88df48483373c6e58cfd09d6350a09dcd9719ee365427583f11b25012609d80b5016601246a48241258a352a120c84902774e2409d875526e601249e792e50242028c05080370db21b5c1848139026e1c943a682410f12485c6b4875310ca1cec9c080889ad3041c0668d1884831d3418481390eaa1b6436b82411a1e359e90b93809a1f37a46a892a30832044c99c424184821d3405080a300921d5418481390e4a04dc09d9373279e4b9409080370db21b5c04487390e76218c43287210fb2374c6e392171a3235346e49407260a0024026424184820c223a6c0a10146012418492a70f110c2602493cf1a1e1d3405080a30eaa1c946e182190612349e9628d8a9a1f1d3402483090eaa49cc09d9373279e4b9409080370112343c96281351b864dcc02493cf25ca048401b80890e7621943ec813b0db21b5c6938d67242e35a400a80cd260a347a6b4cd671a4e1b5c36c921726e601249e792e5024200dc044873d10a61d2439d88650fb21ce443187210276345c992847f1ad24c146db4d698146026c01b830d00120d9c1b8804c9acf1d546da4d278092346e9e78d8a9a1f1cec43287d925ca1b6436b8d099b1a33ee6e98dc7242e0f5c6e447438e8602220e1cd2309d6347a09dc7550092028c05086d90dae04ec09c872503861e2490b92a7270133be693841f1a3d1e2609c87551b8d1c966ec82191b8e4a9c6e941c3838604ec09b81390eaa4dcc02493cf25ca048405180a1006e1b6436b80890e7621943a987891b8e485c95382410e4a041400980cd03924b9c69347258276070c39e88530e921ce443187650272147c09086d9020633ea120c139251d070e09d813704821d340e1818b1ab5070e02493cf0eaa1e7c04380fb01fa0c249b992e50242028c047809b006e044c6778419083e4ce468f8d031bba4eac9b08d6b03ca00ac0a781c30f16214c38687250e9200640269325061a0dc423f836699df044c04380fb01fa49fc9418d0908260f440f282011bf2071c6b78ddb0f16214c386479f8e1e107c6cc4241827604e402493cf1ace4e0c09d81391ace03f43aa830926e601249e792e5024200dc36c86d701121ce439d886310ca1c843c4928f0482485c3cf80fd026e04e4184937300924f3c972811319de374c68d937300924f3c97280370392001ca03804c99df33bc9d58d0e848335440898d0127564d841208d689acf1d5402480a301424a9c6e3413b8eaa) (ReplayFast.packedGroup 6 0x1b6c08080890e7a214c3e787791b3205442dd8dd3031e34a46e440fb81fe10e407d813b279e357c6c6413b81fe10e421580fb06fe4b4421884350822029404c80f50d0a19f436b86db0bda04ec0ef81e5037a04046d686db17c906f6397805d006e06f46d28d7f034e4a1a397c215043635ca09dc037008e36246b881a70b764b8a07dc0fb279e349c6c640fb81fe10e49688431086a10ac208805d006e1a1433e85ed0e5e33d46ab80fb1ada35c410d813b26ba1dd207dc0fb024633c26abc6eb0dd201ac2054cf58db64ccc5f2472f81fe1044052805d00921b6c08080fd1aae1cbc07d8d6d1b1a0bac17d8d8a81f703fc21c92d10862104467b80fb19e9355e07f843925a210c42088d931afe03ee10d80fa8e5f00a4189806f0e621cbc42988650f9e1f8c6ab4d5b868e1a1433e86d70db635a42f68d531ab635143128da0a5e3351c6b68cf09ad31b5c6b452e98dae106493f92e7845a19a26ebc38306f2375a963c38b08854b0603486d90dae0fa418d801f0dd2087c68280a701824782953c22d254d37ee9a781489bdb4cb46904d0b806e16c46c381a70356342a6c1c38306fe37b42b08dea9ad721e437a4d69844619a26abc0370db20dfc679c34f08fe14f42a48448837b017401b80890e7a214c3e780490db20c4c0de8d730a5a02942a3854308fe0d3c1c1837f0edf360c2b08d808a5b019c39c88630ede1b5c36d81df03c607940a581551aba00ac0d6816c837b0c4c033803701121cf442987cf00921b6436b86db0b76374c1ab847f0a8e029421581e31b4e052c6b440fb80ce017401b808901fe012436b86db043a4f2c6b681df03c6079400e814b01f606f4184c6eb0db21b9c21a85470a86029c24c80c90ae906f639c88630e5a01740e18d0081f7017401b80890e762194384873910c61cb40de802b061235fc67a831301f50c2601b85bb0346361a0dec73b10ca1c2439c88630e5a017401b8d6b19e60c4c01480fb81f601b209dc049006e1b6418985bb06ae374c23f8d950856151a07fc6d90dae03fc0de852d242e379409d83091b9e09043cecdfb0f3a0864211805d006e05443aa85bb1aae361a184c0ab016e0c226d6c6d70db619545f3413b81fe06f46fd86d70db214b490b8de50846365c09d87531b9d04ee0de8d970a5a02d409d821d1b55355e0d38daa8a5b06f429680b31aad36862dd8be29adb08749ea452d81fe06f46fd8def083e373c3a98d970c4a14b43cecd85258e357a296c0ff037a37ec3a98d9700ba03d436b86db0eaa36ac0d387070a5a2a5a3aac0490db6088496082ea8ea7017402480370dae1b6c03393a7044e36140f182ef0436052c0aa826f1ada068c0c3877d101e1d0404482418246355a07dc0fb003106f607f8049037a1e743a980b3015602dc120822b24e6357a3a9c75501fe1e749688219250204ac02e803701121ce4431872d0fc236846af8d9f1b5a1d4c69582409b4303fc940805d02561d540de879d25a2086401b80890e72218c3f08049043e34149748dcb258a36e2695c1e903853436049824c8f3b06f46868d2b016a02ac05b824104421e72695c0ff037a1d5468692d100d21b6436b80a507d20c6c186820f242e4a04095805d006e022439e88530f9e34ac11092e71b4216ec6bd4d2b81fe4b4401b8dad1af234ac6e24d0d837a012468680b3016a02dc3ce92739a0a3552686c75501fe4b4410c86d70db206f490b92810256017401b80890e721cf443188530fc249cc68692e69af74e546bb4d0d8ef2086403480490db21b5c29187531a1a0fac21383e9003e0c340538d7b08ae195465a52e7a5a2371c6be92e71b4549ce07f928100ba04ac3aa92d1043200dc044873d10a61de439c88630fc21b5c36c81bd242e0124682927325d31b5c36c921700921b6c3a9928f9b8e0bac17d8db4a4e734346ef4d9980921b6c6c7cd791b1e0baa694c26f05dd341603486d90dae3412686c219009200dc36d8d811b9605442dd82ef04de063a682c42701922f2e94783e88ea70dfc3a947558dae1b640de921701fe4a04095805d009219f436d868725a21d549e78d291b1a08ac17782eb027609bc14482f11a2612dc6a380cd091a4ecc9a180fd0cb22f2a3aac0ff25a206f403492810256017436c86d70eaa3414052820f044e08741f48dad1af2367c18d85bb016a069c6868dc49a0b1d5407f92d1037a012436d813b1a0a1e6410a821b05d635cc6c7c2fb1aed341636c86d700d21b6c0f1802507d2109c33e92170d0a17b4940812b00ba00dc044873910c61f84291931f088e36042dd8dde8eab1b5c36c81bd242e03fc940812b00ba00dc6cc8d711b1a086c3aa813b263a33e23aac0ff1b3235c410d8d8d1a5206f403486d90dae029411083e9061a0c6c3aa8d8e99f31d2402486db05de09bc96a8d1326ca362a3ceccf907e2369a09dc06900921b5c36d80a9016a02ac05b813b03c6007405384271b4e4f5468241c3805201c20dec4eb01fe4a04095805d1be206f40e18d931b9208ac110879d25d1070e0de84eb24e506f607f84eb1be206f46c98219250204ac02e8037038602243cec0b31aa5070e07f84eb1be206f46c982190256012401b86db0e7a214c3a487791b920bbc175826f1a22070c6bf41bd81fe13ac6f892810256017497881bd0f394bc605a80ab1b4a4f5468152e99afe)))) (q (q (ReplayFast.packedGroup 6 0x359c2b08da7242e4c1c99a930b272a1c1c0c592ff19de0334a00932504de1d14173886305e21d940a4470780ba00dc04487390e7a218c42987210e9237b411392e3034e1c1c0258d13000a034a971cd1523a703349924ded80924d6a6d3c67d0d0e12cc0718db49acf017402486d90dae36046d38ddf1bda069c90b81291bd6107c38392c31b291e361e886d901fe012407d85470d1219f436d822105d60bbc17d926287a3072432980f70db21b5c6e38d6723a5072607d92d119e603fc07d86d90092151c2a18d6901ee152423f805d0dae35e46e38d9f1a9a485c983878925ae048c6e48d191b1a36b41e880cd02a24c943a2874b10c620fc3b2878d028a03f40e4476f81f61dbc6ab92d108324b8c6af8d9f042a36b2971c0fb01fe1b6402485470a8603dc3b78d5725a210649e7843d08fe017437586e70db6087c97182ef04de0a246d085750932364468e821926d14b8e07d80f70ede355c9688419251f1c946d6476f887a03dc36c80ff009203ec2a185470dd61b9c3b792d10832474c8e781bd24e712642ba41bd8d0a19f436b8d7d037a368a8e9c7991b59473e36c85430a8e1bac344867d0dce1b6c11082eb05de15d417d849b052936b607b80ff0db2012407d854708fe017401b8d839b8e4c1c68c80cd0252349e04492f301a51dbe07d86d7239e03ec6b480f70db21b5c6798dc70ede485c2098dc899e71b5c6ed476f81ee03fc36c804901f6151c02e80371af2371c6cf81a7260e126468c8dcd02520e54a0540f781fe1b6402480fb0a8e11fc2a1805d006e03dc679876f1aae4b446af84231b3e360c6a682150706048c04487390e7a218c42987210f9e2a560268009069d1dbe67980f7068e03ec07f805d006e1a1433e86db1a4e4b442f684230ede1cbc3e788530e7a022409181011a9235142dd81a71529349e67986d901fe012407d85430dae36b407d80f719e6474c693841b01fe1b6402485430dd24db411782291b96367c6e48d8d07e233f41048d4d08a6044c0f489e0a3a71b5c8e7c20f0cd1349e67980ff0db2012407d85430dae349c6d6c3831bb6360e6e585611b99349e07b80ff0db2012407d854708fe017401b8d2701121ce439e886310a61c843e7834f061a00241898d8f009e36940d38d7e9a4f048c9b6822f1a9933ce07b86d901fe012407d85430a92151c23f805d006e10541bf8d27279e355c9688d5f1b1a08646794d57845a4db2693c37f082a03dc36c80ff009203ec2a185490a8e11fc02e80370eea4b443978cf39a4e040467980889a4f36b4693477586fe105401b936d041e08bc1148d8d1af2367c0a881a70eea0d3c18683131b1e37223bac6d70fa6203c3be92b5031103de1a386d901fe012407d85430a8e017401b867d0db61a1c07b92c1043e1dd467a92d12546356c10c8da10112360c6e48d571bd5360e3128d829b4303d436d8123266a35346ccc28905dd360e189873b10ca1f641ea4d5ba79e1b642a185470cfa1b6c3438d951b1a355e2b082ef051212ca67ac21f26d91dd607b821f00921b6407f80fb0a864b049e7854708fe017436d841526da4b443ba8dc91b260bbc10c8d5304de0a2409193691a3d1dd601b80fb01fe1b64024854708fe150c2a4837f082a1dd25f1c5b119e903de07d80ff00ba012401b8d6925a2108c5f18d570ede1f3c429873d0112048c07b8d531a9a088493940f781f635a4968842300ba01245f18d57006e03fc3b787cf10a61cf404480f70202048c3e588630e5a0f3c6ad935725e11dbe21183470db201242a3847f0a8600dc3b7830d0626363c9998d8306a9363e36c86d707d301a41f44d578db6083c10c821b0f320bac6b88d8105f6019c0648d29a552029a3b7c4230db201242a3847f0a8600dc1a78357070616ec3b74be381f635a496884230db203fc02485430a92017401b837f17c633cc6ab85bb1a52086404481231a89355e01b80fb01fe1b64024854708fe150c2a48d6925a20dfc6934d29868e1b6436b86db266616ec03483e91ae200949dc4d27884633d68e8835499e7108c8e74be386fe03ec6b492d108461b6407f80490a8615242a3847f006e1dd618991d282071f8422440fb81fe1a1433e86d7086a10e496880fb1b8e040c6d18d5f1afa06f62f681a702772b7c32a8ae08207012405286db01fe10d494780fb81fe10e4968843508561a1433e80fb1b96040c6d38d5f1b0217b42dd81a715bd040e02480a50db603fc21580fb1b960bac17d8db881f703fc21c92d10862104402e80370dae1b6c1bf80fb0432040c09d8d5f1b9218945f381011add04ee07f84390856040c96880fb04320dfc21884350822017407a80370d0a19f436b86db0bda06f4312813b011204045f341bd809200dc6d28d7f2666069c988413b8e7a214c3e7873910c61f841bf80370379040e07f84310276040c6e492c51b6d040e08180ff08724b4407d86d70db618945f34103827603fc21880a500921b6c07e81030eea372417782eb04de0a241788d532766347a3bac41100ba03fc21c92d101f6086401b810101121cf442987cf0e72218c3f0837f037b1b641898cf2827703fc07d8431014a012436d813b037a372417582fb1b6d06f607f84390cfa10d434285ed25a2029402486d70db618945f185bb1b1d04ee07f843925a203ec10c84310822029402e8049006e) (q (ReplayFast.packedGroup 6 0xc4c9824d45869e005418980d71a3d346e03b92c51a351e763ce8d9698eb0dfc1a380f700ba00dc33e86870a3e31d425b821901121cf442987cf25ea1b6436b8d4499331d5403b92c5087236fc343875500ee012410f86db05de0a2433e8347087212dc21e86e70dd615c46d093cf01ee017401b86d90dae31d464c80891a9606fc64d852518f1352e36c86db179e14945e24c9988661d5403b8049043e1b6c17782891b4200dc39e88530e92326468f80cd091a034a64cc73b10ca1f6407b805d1ac531d6343867d068e12dc21e86e70dd615c436c8d471a26153c2468c748eab32643aa8981086a371a3aacc9900ee4f3c3aa938301ee017401b86d90dae022439d88650fb2342264cc07701ee0174024803706fe352c09489811a3210c46e4831307a61f6c42987cf1931352e03b93cf0eaa4e0c07b805d006e02246a5873b10ca1f646e784311b92358e18983d29a970dfc3aa807701ee0174024803701121cf442987cf25a2352c64ccc991b65352e28f83470db219f436b8687096e34642468d4598f219541aa4c99843e010c141819d0b62037c23f83548eab10e421b89810eaa371a4c0c12b1b9d1d5621984391a9a10f403b93cf01ee017401b86eb0dce15c43aa80891302153c6e749818db21b5c36d8bcf193606fc6c6475580ee087c36b8241a596062e39e88530f9e374c6e4407780921a2433e86db00ee088417582ef05f60a540c58411048235a41108dc32502108c20f932d1a0a4a8c9838dee8483104421e8415239e33c20c5c0770db6088402482eb05f64aa407b86d90dae062c12087551b0203246828d69014e35fc6e18067130a18946b8475580ee03dc0c582411ad2370c36d822100920bac17d92a90db21b5c3aa8db51b72485c0648db7014e019c4c286251b151d56120818b00ee1b6c110804905d60bec95480f70db21a1433e83471ad2370c2f685bb1b72260406480a68483062c03b804901ee1bac36c86e7087a473c2b882411a8a36142a78c9c8483090411086d70eaa2a5633492d0831b1a4c174418b831606340918241085635520c6c18b00ee1b6c110804905d60bec0c68db5085236e20c5c09900ee1b6c110804905d60bec9548a950316048c12083091aa1062e54a80770316370c04c86db0442012417582fb1aee1b6c110804905d60bec9548755061236d23aacd0f0092088436d82eb05e232643aa47538ea6365a687c04904421b6c17582fb1a95326602e803704364f9254ac0770092088436d82eb05f606340918d4a831b062c03b8dc30db6088402482eb05f606346bb43d19a8a10f437586d90dce1b5c2b88d850a9e326c32a8c98831b012403b82210db60bbc13782eb05f60bc402e8037043616ec044818d0e72068c4318d4b1ac61d949e681428317012403b82210db60bac17d842d031636e20c6c18d0111062e03b84370db6088402482eb05f6062c6da4241825609020c5c07708661b6c110804905d60bec1e88db70626374c07b805d03150f4636b92ca80ef03dc36c86d707a210446b493811ace01da1e8c3d11b9603dc02e8049006e1b6454a8dcf1a9a10ac0918d690a8e1e646b3847f0112371c39e930710a634643a491d2952b0f446e580c901ee017402480370db21b5c0958d0f1ad21e6496880890e7621943ec8d671b8e011490b8dc91b06029c10e8a949b071b6436b806727da26126b3d2d11af21b64342867d068e16ec2f68ca49a1f0f446e58d7901ee1b64342867d085210b46e385ed25a216ec65247078db21044024854301ee4a8c6ef83eb0ac2114c6ea8d0f1bc60e3c51943d187a2104420a8419082635a493f43d19af20f4402e8049006e1b646b385470a8635a423f85490f32360c1bf91d10e0d359e07b805d086a10e42188dc725a237242dd83130316374a694c7cd0f1b21943ec476f80ce08740534707806e0dfc38343d1887a03dc02e80370db21b5c1e8876f19e2373c6bc8dc70256011490b8dc91ad21e6404487390e761cf4431886510a61c843ec874907a60c3400a878d06e20e541b38dcd08fe127c0698d1899e31b6436b8417082608fa677c03701121ce44318721009e001c6c3476f87a203dc02e80370db21b5c04c80a50822373c6e3812b242e10dc6e4879925a2022439c873b10c6219439687d907a600243b78a9587ae36323b7c6d70db635b40ef876f19f91e3636b86d9242e00dc37586e90012013c0d18d652756102a3b7c1e500e10f4602e8037082a0dfc1e88d690f32373c09580890e721cf443188530fc21f3c22485250e0f0d1c1a78355061a0c4c6c793331be10f461bf841500ba00dc6e78d7902560f4496887990b76022439c873d10c6214c3f087cf089214941aa43d1814a105407b805d0dae10cc6e48313031607269658dd283171f3407fc8650fb20f4a07dc037152903de02486db01fe03dc05480b3016a02ac05b8d4d1a9233c411082eb00c6355417d842b1a5103de07f818b039203dc115936b1abd03de0e4818b279e03dc07d86d90dae371c90b92a71a4a4e046d641c983161dbc07b86d901fe012407d85430a8e011c36d821f03924b14177828907a2158407943d18dd61b9c9398dde839303ec07b818b043e4db402486d901fe150c9609381251d062e3b780f70db203fc02480fb0a8615242a3847f0a3e03d436b86db0392194c1e8878d0e5e) (ReplayFast.packedGroup 6 0x1e6438a818b01ee017401b86d70db64b446bc87490eaa069c03385b10f974a1c6c381e526f51c960e4818b01ee1c943c4d3cf0e931b6436b92d11b8e363490b87488e4b07240c580f7048210d44c086d70db203dc0c581c90e2a090490b8799014a026402e80370db64b446bc8dc9034e329c943862503ca077c6c642418d0a19f41208de88393062c02486db039208bc17787251aae09fc64c472580ee1c9467980490db608bc177826f00ba00dc21c84371afa37940d3821302564b0c04493531b211c966d1843719e507260c587250392355a392c18b00921b640e48725025226046e38775a6023462392c18b0e2a072403b805d0dae35e43c482131b1a05446858662839310dc6e3418b80ee03dc342867d068e062c0e48d5f1b8609062f687548393062c0e4837f01ee012401b86d90482260496885470a861d5423f854917c509060c58725279e0902392c18b068e03dc342867d0f95062e0e486d71bb601dc0e48d5700921b640c589810a8e11fc3ba418b86fe01dc02e803703164fe4044873910c61c8438a8d79034e014a0c5c7150316084c6bc418b8392017401b86d7011236346a1822927fe062a38ac0771b3d072603b80f70db21b5c38a93cf0392357c392898125a2363421887499b921894653472580ee1c549e781c91abe09069c1872483931c5405280490db610e40e489811b324baa0e4c43308721c549e780a506fe0d1c03b80f7009200dc36c867d0dae1b6c343824105de09bc13f8289096e2a540e4821118ea31e40df8bc483930dfc02e803701121cf442987cf0e9235146df81c9263131d66d5848d1a292a561a38d971b26344c18992d5091a1d3c3ea834e848310cc052807700ba00dc36b82411bb21c561a380f70d0a19f438a87cb8bda4b443aac6d90dae329c32a8ca48e5f1e643978dc28e4b017401b80890e72218c3f0837f08891c56052837f00ee012401b86d70db610e43928083025626046c28dab05d60bbc0d382f104de1d3438a8d968e9b029404c86d70db6078c0ef814b03ca4832392c439014a01dc02e8049006e1b6c39282ef04de1d346c28dab034e084c04493530ea91d3603b874d03721f2c96b82171ae51f2e3a68049014a1b6c39282ef04de0bac219805d006e022439e88530ef207246888d7e8393017401b80890e7a214c3e786d703911d3636d80a50e4a10cc04c837f00ee017401b86d70e9a078c0aa8755152a084c6bf8d5d005606b4027872110c61f2c0e44a95814a01dc01b8d731b4a3584189802b0346013c39088630f960d3c24684831a2a03946d447558dae029404c86db06fe012417582f10e9a077c0f28433006e022439e88530f9e1de43aa935f251216c40d38dd31afd1d5602480a50db60bbc13780991ae635840d193028e9b1b5c6c48d710426069c9658cee8e4b029404c837f00ee017401b86d70db61c946c681e302aa35e46cf8d650426069c015874c8e4b10cc052807700ba00dc36b8241a7f20904044407781ee012436c86d700ee010c10f872508221d549b6928125a2107c54a80c9014e195c4c24a958db237d46f592c10a851d5620886d9082a10642098cf124fe150c95392c11bb91c9603b821f009236843928077043e4f3c02180f700ba012401b86d90dae1b6c3aa8c7505d60bbc178826f05122a549b68dc319ee0864044873d10a61d2468b80c91a0a029c03189850c4a229c6a981131a0533de0248d951a8e344c06480cd014e4ecc031811319ed2a5602e8037152a342410c80890e7a214c3a48d170852346a68bc037278a348263ac7550e4a01dc10f804301ee012468b936d1b964b440648d0518ea029a68bcdcb0852371a684c79d1bf210a46f44a959b2a10a46c8479d885a10dc6ef47558e4a01dc10f93cf01ee017402486d90db60d1c3aa82ef04de0a2454a8d691b8634740668d090f3a151c6ad847f04324d0a54ac75500ee012410f86db05de0a241378725279e03dc02e8037152a370c68e8d090f3a10ac2188d951bd6086468b4d09868e19f4343851f096e342268ec75500ee012410f86db05de0a2439293cf01ee017401b8d211a26341410c8d1f1a2f02246b1878d0e75342602e86d90dae03342468c790cb24d0a54ac34700ba1bac36c867d0dce1b5c3438439085a33d42b884b71b2a34846a580cd091a31e40df93428eab1c9403b821f279e03dc02e8049006e1d546b48a9499eb10e42168df48eab1c9403b821f279e03dc02e8049006e1d5454ad38301121cec43287d91b1a372c9688d051ac637223aac42d1b9503fe04480ff0e751c9603b821f0092368439280770092087c36d82ef051209bc9628755279e1b5c68b8a9498eb360c6e4472580ba00dc3aa8077043e31d439280890e7621943ec93cf01ee1b6436b8d090eaa01dc9538dc698eb1d5403b821f279e010c07b805d006e1b6436b8c752706022439d88650fb236349688d631b9201a49a44c758eaa33d403b475580ee087c9e780490db61d5417792c51b4209bc1448c751932345c6e14d1ba78a347268bc05d006e362c10c80890e7a214c3a493c51a2d326621b8db498eb1d5403b8049043e1b6c177828904de0bac1788da1258a4f3c07b805d006e1b641bf8c991b8631d43ce84311a36086404487390e761cf4431886510a61d943ec87cf0e92351423f853d0a92358c0a48d529ac7))) (q (ReplayFast.packedGroup 6 0x10c0cc419d808606720f1c06703c5076e03381da83bb019c0ee41df80ce077a667c0672371078603381e0858b1b6c16245038db2140a31cc6d70c71141636c85048a0f1b6428345018db214021b4c04506d1037e02080de8c6f1b5c31b463b8dae18ea319c6d70c650b1e36d82c685871b6c161410d80ca0432085c0650215043e032810e8a131b64284436b808a0daa1b6c04506d90d9e022836680af0f3c02b4ccd802e4d2a665c32123e5332600b8cec9933005c6744c79802e339a63ac01719c92f8e00b8ce2978b005c6704acd802e337a54ac01719ad260600b8cd49093005c66947df802e33423ecc017199d1f3e00b8cca8f97005c664479f802e33323cec01719d51e5632686f28efb4f2402547558b1a009a3a9c8450f291d4638091b08e9b194410347078e0246ca1e8c65108090dbe022836e877b07b40b641bd8a861514234850681ef192c10440578e8a1a2433e805726ee03da02bc7450ea249ec93e82210db60bbc05186d700ae4a343348061024204d409c93cb1ada07941de87071b8606f43aa43bd802e1d3466541bd8e8a088436d875105de04e49cd875280af1d443be81bd0e8a4e6c11086db05de04d436c86d717121d0409c927d24f6015c567879d1b861c1c6518183273e0f441de8d808e0f1a1433e85e50e0e17b20ded3890e8a088436d875103791e763a282210db60bbc0518d688efb1d443a2939b04421b6c17780a30dae362c31286691b851dee2928b28837b0bbc09c939b03791d4e0de8d328ea31d4c33e86890ea21de607082948eeb1ecc3ef47538e821d463a286db04420bec175808f04991d3600b8ccd199e47146688cc9019a00bc08980ad00da041c396874b90c61d423a2c7451b651d2602d80af03da00bc0364745802e03ac66e4741802e336a39fc55108851cf610f86d70b9a199239dc15302f51ce6209841f1bf11cbe1b084b28e4b031c8ef4715807e015a387c4350bd9022639f80888533039c14c470b89be15d2383c3ad00ad14b60648429014d0f5e06482418856029a11fd32300e1072600b8ccf017633920dec4eb1b7d062e111824c81ef4f0c95c82fb0529005e00b938880ef4adc3904049885a35a200bc017016602d46a48049002e02cc68740499092005e07b804900ee005c2088087031608fc6e18d5f037a0f5c211934703921e7c0d3870a847f062c00b841119e5062e00b82412502062c36c86d7047d090600b841104824a9c11692a51b8e106c6e442418e4a1c541208017010a021c2088049006e1b642968cff1af2373c6e381a70a8e12a423f8d19019a4c943a2874b10c620fc390877b00964c3401685b10ee914b63928017082203dc02486d9083610846e78dc90a8635341f883eb0ac2114c67e8dd7022628ca120c01703161b6436b8749250208fe9688423083e08fc1208706847f1b6436b823e87af005c940818b0db21b5c6fc8df50846107c38392171bd506f697f8db0802f01dc07b83d7002e1cec6e18d5f0e5e14b40de870b806e011c36c86850cfa1b5c36d8a91159e19540dd8625159a483c90b85ec8a5b01dc00b873b1abe1cbc6e183d7031603dc02e80f5009200dc36c86850cfa1b5c39c852d039235c40d38acf0caa2b342f683470e1e4cac96f870b011114b60c583d7002e1ce403b873b1abe1cbc6e1805d006e10ac296808902561d4a296c049002e1b6c05282ef04de0bac178818b07ae1ce4214842b00ee1cec6af872f0e7a214c67c852d006e069c3a647399b2a089c39c473b8dae005c117818b00921b6c17783d70e7608443a0926b04de01746c082891aae34843ce8cf5019a04a469a474187ae1cec1088049002e1b6c11782ef04de062c02e80370dae069c945877d101e1d04044812b19ea19a239dc3d70316005c117936f0e73012436d82ef04de0bac17880370dae365403393a7251a078c6c081e50296069c109920c802f01dc07b805d006e1b6436b8789002e4f3c69280890e7621943ec87790f9633ec3e5877903161e2402e803707ae01dc00b93cf1a4a022439d88650fb21ce4431872d01ee372c9688d631b920fc46958cfc8f97376400b477983161e2402e83d700ee005c9e78d250dae08b46e5842d0cda4a9c2d885cd1b8e35646e847758a82371200bc77903161e2402e80370eea1e64044873b10ca1f641eb80f70db21b5c6e58dc71af2485c0d38dc9002e15046e2831107a5005e044873b10ca1f642d880171b0d1de63c4805d006e1dd43cc80890e7a214c3bc83d70f9635e496881a70b764c323e5c7750f321e241eb805d006e1b5c36d8d791b1a4b440d380670b761f2a296c0a50a591dd63ba8789824635323bac7490e4a01dc9fc83d700ba00dc0448d790e7a214c3bc842d006e1b5c0d392b526191d263928d071b191c960c58dca87af01dc38a92971b3907261138d2283171b6436b818b0822105420c841324fe33cc0e48241a42e37220e4c4151b8d062e03b80f70db207241208d5f03162b440dec1a71af5062e0c58077039209046af8dc3037a1cbc02e80f5009200dc6b983d7011204ac97093071b550f5e02480370dae1b6c39d873d10ca214c3ec877907ae3624033822703c60bbc6b0814b04de068c0c343d78dae1b6490b8da501ee01741eb42418392062c07b87890e4a07240c580f700921b64120874902521dd44c047498392) (q (ReplayFast.packedGroup 6 0x1b845dc8af702f22a345df85f50af2166440e92d5a3464e12953c6b305564b1416792a6a5970c1c185822105de4b1e047824aa54f1bfc183830b04420bbc09c8135254e2f72962c6ff05561acc3588307061608841778139026a4a9c52a8a6b25822922961c82910394b0637192b4a54f138490a92a70ae54ad622f92b4a52b15e494a52b18d5e4ac41678a72a57f155495cc81710fd4ad625d938508ee1fbc43d52b18d5e2f92954c2ab060d4a9e39280f2a54b1bfc37952a388d2140a94cc22705d94a5e16582b4a51f10e4335528b86420da2941d27f08f94a0634685aca4ff1fcc434527d8dfa1bca93dc6b1247149ce43f86f89bbb18fc6ee522b8ca61bda90dc51b0d3616041f28501243618ca914c0dd0d7212da913c6b90525486e329851f0de918ae42788350c55484e2299224a41f1ae406e8292a41b074c16452098b0218ca900c701060d47fe28d83e50a0147ce3f685251026154a8f8c585004d13c629184f0900b20148f6c7ef08ed477e26491d38d361b048e8c69b239f1c7c42a51c58d361b028dcc22705d5465628d8794902b204c40a87ed2327216423b86710d8142fe2c28583004d375e28a8dd69b9b143c6e64fcfa7520bd26fac859233137c631e86f29bdf074c31a4ded83a60b0a6f5c1d31bd309741614de582aa07726eec06100be37426ecc8591065375e02e805b05a637560a0811c9ba721643604dd18af618aa6e7c7010de50ae612982b89b9b11842794dcb844e0afc9bf4dc98a36141a692c319073a0d9a41dc5bf105620ea036c1431a4a01b26e3cdc90252371a6e4cf15025a3f3a6e3c12b1ed9371699887cc81af00e4246886b240a035a6dcc02d016a06cc1c8804e9b6f161c3194d87815e361a6dac0af006208fa6d9c02d06f20d446d8c077009936b66d590c5071e42ea6d5c379070642fa6d4c53908d214026d3c12f02153696328840c9b4713ec0864da18b0e19a26cfc4df0ae715cc377856c9b2f08841254d9380da34940a24d9184ba042a6c6c0c523a9362e23485190a62140268bc3190952345a6c4c0b11b0f00c40384d1b8c8e346a675d331265233aa1e0c3c10e2936162b486f29b0704e42a247558b1e1d526c0c5d50bb61a426bfc4e70a8d35f619283230d2135ee21483689af312140694d7388c213b26b8c14d24a24a640c34d6d84b609b26b4c0c90499359e21a836e9acb0e7c1b44d63882e1f5a6b0c0291abb044c0374d5b8c9218e26acc5810b4d354e111824a9a27344c0264d4f85da353613082c89a970b6c05343d7844204e41eb4d49827234726a3c66b0cd235162c386389a6b0c3c1a74d338f661dfa695c14500de349699887669a47338c1a24d218872340a68fc2130b6e197268ec22f23d9346e2c086389a3334c42214d17886a0d9a68ac59f0d21344e391933100dd3446014804a9a1f10a41b34d0b8aa2051200cc0d324060062684c091011e0baa683d1f502f534163eb92b09a0708bc3354cff86320dba67ec25d059133ee137934299f34d340274cf7861e0d4267ac22f05d533ce18c839f068933c632486f299df16941a24ced8ff6211a675c06d000e0712082c0cd02461cc4396873325ee1d2c3b580d1020a050c13782af05e20b92674c3190689339e3728ce58f7e0bd2671c31f063a1a42670c41908890a5e11782ec851f0a3c3418296847f016c11f4cdf8076361a66ec04523fd21de09292da895f12bc258487386424802438c0b7258d21be20b930e86130114184486d88264ba2435c41d2611219e2f7921290cb1b6c90d452d808a14b2431c1252649216e092940090a7105494141c380b6070a425c017238921161ca920890871b648f8404f806e013a025c0370095014601b8050809b00dc0264053806e014a2cdc6950b35041602e8104830f00ec0c3407180b601c20e2c05f0389041e02e810686a700f41a94351807a0d42036c05b00d90f5603083d4869f00f41a74357807a0d5a1aac03d06a9063e01d818e831300ec0c440d78072035a069c03901a5035601c80d481a300e406843d380c20f4a037c05b00dd01ce02d807288f31a5c23c447d8d2e11f223dc69708f511de34b847687b301841ec46bf8d261afa361c6930d8511d634b8474838f017c0e34841a32a464a2cec6950b39165e34a85968b331a542cc483f90b6212a3d2c85b0f491e0e42d87829043216c410481990d6219a3c9c86b0f251d76435875c8e1b214c38647d790c6353a382c8630e091f0643187d68f7f1f043df47b18f821ec23c3c7c10f0d1d8e3e08762902f206440b4809903220223fdc8190ff51fce40c87f28ec320643b04835908a20d2415c8451055208e42288228e2321dc388482f90ee20ba414c87710511ece3d988428fff1ecc3ff47e98f661fa23e4c7b30f91203e4078840905b203c4164773901e1dca406c83f10191ff641f87fc8ed720fc3b5464590ca1912384c8650e111f1643287c48ee321943b846e590e61b92434c8710dc9219e43486e490a3219c372484f90de1b92426c86d0dc919ee428867a908f213c33d483b909a19ea388c8470cf5191641d864480331c4400c470d8e1a0062384c70900311c1638280188efb02cc01b877c99b7033401c92be99af010c9d24cd580ce48aa669c067244d33460339228832f010c0cb46358dae18d20cfc043033d066e021819a8333) (ReplayFast.packedGroup 6 0x85c0c74da98a360f746d4540d817e1c523c8c1c50f221ecc32e53f9a7f21972a05cfcf0d8550263f787b8a80f1b6c37954058d721a42a01c3310b2f15ec2cb52b58a264ad2a00c3e50819267e2bf899ea773143429184eca1130cfc01341f78c860b440b5823903ed351603480671a89244e84489230c420a9c48993b8a7ff43c4748837921f94fd672b905b06f24172846c4e30c25244e37f806900ce244c46e89b104a6060c35593d9134e1a5484685790c9637c431b93830da2194c30984d7107625d422f8966a11b269c4d8806300ce4f149fa881d211a4b829fac9b1137215f435588dd030620a49f5c6550b7d4ee631093b927b218429e6d05120be189483453b9a112025c0108197054e244c46e89b10306419a844d0890bde0a9c46e89b10bf217ec4e1895109c647a2844c2a7012e02549dc86af05de025c04c806900ce270c46e90d90bfe269c8448d1b137219a431290e2a77317bc31082a72706270c46e85ff27b2269a9d2c6af27071bfc367508d82ce19441054ee7a1263bf40f490b48c4318844914df58c9a0d126f8c099012e01a4033867f0d5e23ca481c51d0e0233c2310c6211206270a4cfc60b0b4d23c6289869711e126462d4868d04d925760f68ee68b3b05ac2ce495989ae4dea481c2a70dfe240a4abc021032d225e269937a8c43244c31088b5112e259c129851727e9225e44b8099012e01a40338957132219249ea49578e020a9c481c097012a0bbc18348f5a3461bda476c06900ce346c03180230c924ffa472c68d02f609b2423c84711571fcc23a48a18fe6211a44bc62111ca225c45085130992094c166869300d2019c9b088af1a3622ac3218df491cb239448188e50a2a152431082cd0d2623b432186e510321ec442b91990986255c47a8959121b03f49b848f580d2019423493a50a1123ce335863a91e3094c9b048ed8d4214542a482cd0d2601a403388ed1032215c36088f12706346c4ae48f184a614549b048ed80d2019c320895d1a362582472c5150c420b34349806900ce132447288ed0d421b0442b88551032468c31e86410c86267c915863691db24348c948e580d2019c68d84c90a2a0b3434988e5122523ae40c88570d8523968cc885727962062310c2a727d61884472489189b212c2310c8eb1122145c16782530d421884479870111e6145c16786a10d2614746f893b9103203f442b93cd0d8212fc47646218d2601a403384c90d82215c40c863d11e21e6c2bb863911ea1884311908c91e301a4032845d08c2372447853b98d264ee29ffc40d0816114c1a253b9a7721b929fec8150aa94f6603180670c9e4f629fdc6f104114fe6407938ca7eb1a4c9b053f39ba62132776c1eb03ce3bb29f7c099012a01a4032939b0a8a1412770cee103d240ea9f6c57b0b314fae04b809505de1d128c9c51323254fa62f785a89beb37d442651938d261324434884d0fe6464a9f3c46108ed4f9691684768b87170c34853e188d237229efc51f24954f7642788230b2d4f6e1048097011609329ecc179041541560c19054a7af09e49d986bea7ab351c31b487590ea1bda9b0c2cd26c14f3603488f11b1623ca9e5c9b90c8223f29cec6ef27394f262ff88dca78b269c31f89b8a6df4dbc7df53b78d424eda9e1c7ab0f4548c6918887aa7731ec49b853b784f21b049d9c71d10c14ebe8eb830aa6db025404b82ef26d94e1e3f9885f2331243603480670c82190c9c3890ca74f116c20553a58a3e46ea9b6c0e326da22d29cfc52309dd4e6e0348065272b11a42835389805201349e381c2a70f346c485495992b213244be538392c213244c853818ca618da9bfc71b08ed4dee35886d0907f20fc43d5373812e022c12551eda3da213293fd27f08e94db6031936d26df3bc40898ffca6db01947df536b844a056c0cc5369843e4d629b2c655103221e49a053618c8206ec428933f05614d7e0b081630d214d76348816305914d6e02f821127194d660a981989acb0c646b25357819a349a9aac061083a1f5a9a9c1b320cd4d2e05780b91bfd3aee2a685511d754d260d1814d02d940769a4854b0aa240729a4d1490a9e406a9a3c131268b0afc08553418d461bda99ed0eb0716441299cc43706d94cd610e81f9266705540ed532d8bfa311a995c5f70be2310a992d1b50d7d4c8e16882f4a63f11ac25383250d2109f6020827c8b3715ec2cd5309a612029c03282c8a63b1a4c8cc82d1274136c66d8834ea6334e44277427d808a12d213ac2750ce609f2988c4eb07a53b8e10882131dc54c3e31283d4a61b0884123530b9a621112984c067044e029a983c6490c694c161158196a6070af417347098e121c8a693c0391a4d4c062c492ff8d6e1a4297ec093012219a297cc2450ca201d410452f58c9a16b2979c4230b6a0d42978c0930e294bae09780dea5d31264971c43506d94a2e217928a99a3049497c80d4849f0afc6684249849e024412452df85ae098416151cfa39e466296bc22105dd4b1621c91caa583138490a4a8f951e465a958c18320b14a9e50682d31745493e37184bb249d2a3e34182ab04da4ac435886e3258a0b5416792a725ae2a3c95a8af8951f1ac495882ab0d0609b496282d5059e4a9c96b816702f21b849608a8f179217d496f92e18af2166296fc6e3104a1fcc5e692db88be12ec23b52d782ce))))) (q (q (q (ReplayFast.packedGroup 6 0x41d401f855d0efb03bc746455da8b641d48248371007e15742b1877d06e603bc3a087951d054f9e04f8043007e007c6c7805780ae2f8a3bed075007e1df2824d0752091453e28793e6a0eb516c8a7837907160cb402290750ac251ca83ac04520e9453e00b945b06e201148a785610aba158c077879528f105c600f8371068a1644059804500860dfc1cb90fb20ba33bc0b85479a8ca43a26fac01f1be951d6802837f2001453e022914f28e703bc87c514f86e20dfc1c294730ace15a400b9475229e43b436594778de6193430c5475802e1e5600f8795068951ce0779106a8b705bc4c953438bda194c934507581de51aa824c045007e03bc742427384d609cc18b48cd808a010c83b945b20e90c5e825839520910c5618a8395072e457a18ad15507324562139c1a3119909c62dd821b26364c541ab8015062e0c549a1827304e251c635e871110a951be38d86bca8db1f4498a920326360034069416f8a9205baa2cc3771d4111062bd863f0b3105be2208371013e023422d816ea57b15fc2d449378d1619fc259488f916e050449b416f82de23e401f888f28da3ae2447c03f02de1df60778e888bd7186430b857f0b59156604e808d0c32193c1254441888203bc2f585ef088205bc1b8888f070651bc361885f102e15642a9851504d602cc04f809d011a010c020845b1f1e41ec82681250056068c0a6804b0efa1c8417892bd28b209348655459808641ec0208f8f0426216c0c4826f28b151be4478383088205bc1b888f9013e0234021845b20f609ac82681a311bd223e47c946d02de0dc404f808d008a223aa36c4cd098e25a2447c45b22a917ae220816f0bd651b40778399008a010c83b81ab054e223aa36c371013e0234022845b22b117ae1c18371088203bc1c2809f011a05bc22d91768bcf17ac33f85e6a8d743d4a34c37921d111060b783710086007c2208379070a50d4830900521d24424059834519de1644820802b28d550d61b894309d7f069c8544cef803e33ba338c01106ad1106022943121e905be1b88045008600fc00f84410ce205bc742905d072e519487d83450b2216940b8d435207e00ac928814d02e105be0b7809f013651a41ca80ef0a8a3afaa35c14d034649440b8c7230ee205c221fc69b0de9093e1f2863282df51a41c58397072a19c421f844106e211fc022801f01de457c89b9021068a01040228f83008641dc00e85910b4a412c0d1802b24a20534390872325ba1dc4431816f001a03340f288771fb6447410b824f213951a63388045007e51a42a88e3ea8d319c401f804501de3ab2a33c4fd0a8519c647c837b06fa0dcc4df86c310ae21543f691a312c6144c23a86710df1517e2d8861681ff0c4c07f544d9a520f4aa1fc31307a54d5e09493569d87026c086498d807e016c0308e0707ea3a1a47cc98d28be23e476186cb289a02740468045008650fc82e88d9049a50caa1fc371013a0234021803f003e0dfc1b98e571d060d1446c85a5049a50faa2bd4651d095146384804ca89b517c271894ca4bb011401f8e8506fa3a3a8b1c5130aa93b0e47c945f013e027404d82ab289a0bb426d854521bd23e615486ff28be263447c86cf0d5e515c761925d28a2010c8b19064a4bb138c4a2522d805a01344d1c3390f8a1c8a47cd45f09c623e44a0893909b64ad449e48f991f21824a2f84db12c6517c25c922c91f32634a2f86ff09c6264c00f83450bde12e404f809b008a00fc26d88d9129a258c4d189730a260cc422f8477159a1fc4411859d11f21944379851b0a7e3a941bf91388b3b190c2ce522d932626b44b9851308be497491692daa8cb0dfc1c590e4a2c716e488942a38d660a8c9c14ec3808a00fc7619163072e3aba761c37f06fa3b0a75fc045007e3afc1bf915ca8c7494439081850fad518622f8474a8bf010401f82ab01e55176359829f287136ce1878db2a8b70114021803f06f60e5472e48c5918a12ec263893c918b250425e896c911f2314022888f02824082a2cc09b008a45542dd9125052e45e2a2bc09f01361ac42a254559ad2433a7afc045008200fc75f8e2709123aba6d0c5e91b4217aa4c6c2ab131a5154886804521f201047af8489096a25caa2ac09f0136011402085450a861ac423484b2a8a700fc746544fa1f216ec88a498d931a1b2c04f809b09c6136c2a2809f011a116c883498d8556513404d809f09b6151404e898d05da437a4c6c09b013e136c2a2945109c612e49c186af28a626341a5944f12d92636a27898ca8a7513c4a05451808a43e2a27c6990df221fc40b85530a26145444f544d813a026c0218041051e1acc14a938304c20baaa25d24b28930bcca23c7bf110151161fb86f2a8870274046824ca88307e4123543f9c8e068473a543d834e068c81c543b8c9e05e4940d28104d950e6021804104b60a52a1bc57f0bd150d6022803f1d0a068c81f5433808a00fc74281a7215533b63548ced24b950c604f808d08b503ee39387d106fe03eaa17c21319bd50b6345868f02c950ae1878375069d50a62218cf999f21f92a13d1f906d1509621b8368a847161c31d54218cbe161c2f14d9984563662a0fc093012219b2a0ec215015e4c6aa0dc4fb0221506693381968fbb0f5432e880f0fb9505e01c812d27195056235941386521a42a08c08d0116503e18d8026831f) (q (ReplayFast.packedGroup 6 0x11401f851f04fa01047558ead1c42152c242856d12d90c5e180851f04fa011402088bb119a0c5c1ca8f81218612146ff4317808a233428f804122aa43147c18417034e084c13583170ada40842a7888910ed22ee28f827d008601041c1837f20f63e3c70290ca86930ba40b78041006a237c6f08cdf06f20e0c45d8dab1e963ddc05a81a704d63ccc794802b07f6049c1a48ed09b5705bc66f848d0a3e36aa45dc51f04fa010c02088bb1e71337e0b7851f04fa011402180411b5a41dc66f8f369b5b05bc17488df1bc2011402080351b5a3e0c7a2838f016a069c1098f7304d63cc479283eb0056049c7bf804b26aa1c826d6c16f05d2147c13e80451b5a337c8624dad8426237c0d380b502de04b4a1a851f04fa4a741378dad008a44742b78e0d813a026c38082ec9c1702d40d382130fae349c39080050095378646f804505d205bc28f827d008601046f090f71eba418c8588e05891a37fe0d388ca9bc301140b7851f04fa010c02083831eae4174a198dad890a232a46fc16f0a3e0114020803f11be3ab4712848d1b5709f44b9427184e249a246fc8df02dd35c61c0838d1d39237e28f827d008a010401f88df1c42337e242897291bf147c13e848312e522ee246897290b7153472042e9808200fc17480f28acb010401f80f28603011445d830107060dfc8824301a1ee0e5487a42e982de0ba418094428ab3156489b8399227515661c7839122bd0bee1bc83850706452a174d3e70a3e1bcc2b782e92885079e1c181e685d30dc4a18803f05f6159442d888d06f60ab42ac82e8911b147c13e8041007e390c75c8e250a9e12344b6485b86fe0e0c892456586e250c4022855d062a0ab42ac455d8a3e09f40228041007e38fc7568ebb1c4212144b642e987020e0c75e41e786fe0e148bb416fa8b615740f3851d02de14741748017013a02346f0416f83ce05bca2d855d0ac91e560a88cde8acb0ba42ba838306f2005c04e8043008200d400e86f307f23ddc8398dab07de02d4109901b227e0494328864907fe106c0ee8f030f2a42620b7d45b0aba079c174816f1bfd157e10b932682df079c2ae80450abe4084059804320ee43dc0b7856524a2237a2b2c041008a3e0c81081250166010c83b809d01361c9c3b5814905e235a4862885b04de0bb488e455f83ce0e3ca2d855d0aca157c174801702de02740468045111a405c6b88dad1bc347741254d71808a01047b981250166010c838801710b6069c13791191ae20bc40a486f30ed20ffc9a68d111e0135c6022804320e2084c00b809d013600d400e8297227a1bcc1f786510c920ffc89981dd1e02107c84b879580521e52446d45b0aba079c2b2855f05d20fe43bec0170de515961748017008a45741c783952272455c1fb877c85d30274022870105d222346b885651ad2431a6b8c0452886430c1ca90c4911b1c0404e837f070622342b2944321952236a2a917485d3010c0208035016a0ba41bf8379070622340d38d71221a45248ba8f9504d6413c81683fb005604941a48f0c9ae31c0404e809b008215948138f8f10b609bc1769124911b41f42b2907a85d30114021888d05d241e42b288cc911b43dc87c83950aca43d2174c2e9034e011444688df84d6412a446c3990dfa237a174c213034e378405a8701013a026c02282e9111a40841ca8d70911b084c0d3888d10ed378602280411f063e141ca85651f010ba610981a7016a0ba4380809d013601146b8cde105da09bc6b84de1a236159488f42e98dfa01141ca83970832378417489be83cf1574a2d8045007e079c45d8e05119a09ac7268dff0e02510c73d81a111b1381645d803f1c0a3ae420a851d04d6394c2ba8043007e398c0a680411c4a027404d80350e02510c7218e7f024a02ec10981a11d2e0bb4137818726a2223498d4e059176011401f886700860dec730826b1ca237fc38086fd288639f40d088df91be380e8e893969bff14742ba48bb808a00fc7428e8b06f63a220f3c55d008200fc0f380f291073ac41ba8ea683cf516c2ae8f5f03ce220a1a4c213029a07b411f807106921cc49a88188910709ac2b2855f110602740468045008200fc01a801d11763ab47128e431ca63a8c09280330de60fbc328864907fe3ad412581dd1c22106c73f8dff015a391411f48bb84d615942af88831c06471c01f80451c9a010c72e809d011a0074328864907fe092c0ee8e0d1cf639140d088ba9c070dc404e808d0086010401f83750702396c70f8e3d1c963a9c0a681250de60fbc326865107fe3a7c309824b1c16018420d85b11cf202b46fec1a1285d220e04f809b008a0104343867d0db212cc2a341e787f20fec1f5945b0aba3d7c2b2855f02de09ac824940703ce471c39ac03f27ce2a520f3c2f1046208340f3803f269602740228041006a00740ed88831bfa37fc39a8e4d1c2a38dc72781251c02106c95747358086010401f802f00e21ccc39a876b25da08f40d08e391c2e380609281489bff010c01f8213042239526fec03f269601140218041006a38346ff8e011c1e380c6fe8ee3024a068420d928883cf027401f801d03ca076c7228e0103ce3812824c3f928b615747af9049238d39160f481ed1c89412604e809b0db60bac3a24f5f84fa3d7c4b9477d87f21bca2aed45b007e41d42ae85610ef91e560f4823e8abb) (ReplayFast.packedGroup 6 0x30ba786d4090e693c0e7e791989ddb206442b939699a300e46684ee38d3646da44ec035113924e601a89388c571a543154ee189823142768c15b044a078a761c141183530ce26384c9097630ca75dc63f14e13ad631f8cac9d3f4dc474bd3b50ded39fe31f8c668c5718fc2bd862a9cfb1a6c9f94e7b816e50a23eec41f0fb939e635391ce9b2702b46c94e678c92486a24ac69f092903ee05b80fa9ca33bb47704dfd80b6507206bc12d01ad347621e8dfc8ad7018c68e411b859e046a223c02f088d15661c2856a85f70bec2ac4d998c7e500a6a1c51b2801350601593489a7317c49964d2f816201ba696c0c9049513c628684f090df02ec437486d882221b2435c03d10d533be2098cee92db04cc4b64cfb82662232476c51d11d9166e31f859a908704d46cc429782720a5a39ac51325b5157626d927a838702ac0e14017802e210a00fc05d0dae1b640308d39242e34dc02f8d2f279e34b46a18d410d0a19f4728401d8db6007436b809d03c6026c8d492e5008200fc3e7879f019a01145e2801f0db2027c1f48be308361cd402188490426157464c854708fe04a43a2933719f60bba731c64724113986099941a912f1bf444b4cd58266368a317c62f19a9333e1128cce9ca710e411480a69ca316ec2f689ae9c9f10d424c8d249c9b054c0cb4e4b8d4a1bd2722c4d90969390e2fa816b0c864b82720c21f033938fe0a9819a9c7b1a342f44e398b02191c2d44e378d1e0a52712c25d0589388618783529c2f10cc11486310ccd385621c81390a85063e0a8818e892b117c24a4e11a54e0b2c1678a1c943f0b2c1678a1e892b125425f93e49c1f440c88b86252125125625f845f0929383606485729bff1ae435b836a9bfb0dfc0c348678d6e15fc2f141e783ce219a6fac0c50499211616481f910c90c560f38ebd108a3b020f3c1e70629311635c84a905293106622932b1881347601f80bf1a393786099810a9b5b02c420c823e8237144408d4dab8b16009a6c2c3191a1d33be18883d299bf0b241774cd98b965092669c15b19a526362d2817b0c3207fc364944492f3165419c496d8862519a4adc6490b1a0f8c3194665826a0bb2331c663014a199246fc21f03312336466895b09862552466c4c9097e25b2465c50f08c211d238dc50f08c21c6a462c6f5234a1b0245dc14d1bf9223627e810c91130d2422d48878ac2151243bc1250172349a42dd3bf0f1e4d6a036c0ad00d9212e10a87d68efb139c1e9471b8fda11d238bc6fd0ae915a617a85678f720ffe42c939687e74454880862521210d262b485670de50c06096848d01a5061e0c3838b072245620c3d135072e44ea0b8c51b081505be0fe9320806b027c01a808d06e2116c1a48171008a00fc1808e851d060dcc7444035830e03bc01a8349007e38ea01ac3f3069205c40c3816f008a00fc09383010e823a14741842106e60c3c74485670e2e00d41ff8e06806b1cdc01f803500b602b40188743042e3a04735806f02264d1c7164717807e011474280411c361234210809f013a1f541ab85b10b7619ac74843ff8ad20ffc379456d808a010c35a85e88ad70df4a2c455d8a3e027c04d8045008200fc00f86870cfa1b643e78d8f235212dc246884b12d50fce1a48171030e0dc40228043007e397472b8e5b06e60ddc7308e670ace15a4365803f00862124a3b4349830e0114021834907e603bc82e43f3830e15741f9856b0ad2159c3be456b813e0fcc046837108b50fce1f9838b0692061c02280ef21e9157618083f3005a0e2c1a4817102de02740468045008200d400e946b1eae0fbc09690f32002194432483ff083a02cc0ee8ef52116085c11f81e9049642aa223c1ed00e10fce1a48171030e011407790e486930dfc1bc816f02e2061c1b8809f011a01141a4830128d6116c24684d512e50d2602080ef1ea905c61808170862f1c5c223430181de061a174c1bb231909c638d86c282e305c41b882e9007e1d040c3943107f236120b8c03f02de0dc40218041006a05c421082711d123d6c8308385025a12348848cef2082401401581a30166012c39092b725ba0354431800d002a518c1ab427182de05c4210837105d200fc0c3851f008601041bf837d24ba395c66c8e1b131a04b42468e3b0176153c18085710d9212e401a84d504e225da180c03f0e82010470d848d025a26342108df50de600fc0208e1b19b2010c72b84b9006a1b24138899882e3011487a803f008a3a140b8900085d305bc022851d07ee146c1f98ec306020ba487a90f31f8613ac4bc854f20010c0601f851b1d860fcc1fb851d1d123a1c71684eb12f2153c71d42e986e2146c76183f307ee05bc28f804500820dfc1c28f5b21fe3f1c884848d09d633bc136896b0d1e1a0c25b427384e63a141c790e484e70e0c1ba8e82830f061c28e827284fb1a7c360427386e250c40b7851f04fa0114180857305d21574466831722aa40842a78272862f0dc40228041118a0e547c0848512a90ba628f857304fa0dc417488c509062552174c51f04fa010c020888d06fe41ec7c7826b091a41340d188ca830f05bc28f827d0086010401f82e906920c0418b8877084215b473f8eb91c4a398c05e8213091a221c13594171ca64a4c0a681a1030e09bc74b888d1c1a15aa2b6c8770a3e09f401f837b090615b442d896c90ef))) (q (ReplayFast.packedGroup 6 0x1314628552587de1bcaa91c6b50bc954866f28de8aa3f024404782ecaa3b0c641b546278af6189aa8dc5f3198954662fe85ff155d545e22983c4aa2b0b8c98455138bfe2a8298cc51f0ae54996059841b1b65137635786fd09ba499237ac6a50a52119c98c86f4aa23024c2a3470b88a61c2a22bc457089e029aa87c2d128d554362618c4eaa171ad43488dab8b1236aaa84d48d004d541e2ff8ad8aa0b334c2f355038a524742a80c6a128a953fe012817a89274e2c24954fd8cf213baa2ac57b0c7e51526e9d3851ba621eaa5fc2d1297d4fb631f93eca8ab17fca2a54fb85da08bc11585e6a9f31e4c3db502d8a4640b2a7bc46b0b1251eaa7ac46b260153ce2898523273e4e4492554b3900252caa78c7c10e5953be9bf86c2a36b05ac8da86c290b7084442d54ed817a085494353ed8d7a46d68da93eca9d71fb423b48a1914211eaa74c089101a14baa73c29f0c1a479aa72c6a508ce14a498c86f8979701a45e554e38fb60f4a95fd2bf0df153860b3826ca9bf135c3695491a922190431f8b3ea9bb148c2928c7aa9b74f4c3c68cee8ef7148c3bd46298af618a2a6cc65516854d7636d935d290d16fe0c185bea9af10c429f5235889a48d2a6ac02508dd20962638824a9a735f41b753278d2a4c9aa68c4b908ed533e11694188c5f1b6c31754cd812615128d3d1a70d8141d6287846120ea16b2a65c46b23795326235835b0655531e8d1922aa98b11ac348521da3a21b0a38fc71f0fd5477e29191dea3e7131c8f9921c855b138c15691e88abb1bfc25d84c70aba30c2a61c32d1195530615286d2a5330b2494c82c4a97f08e4a2554bd82a617a26b5c8191ad552ee21e851f0aa552de2bf94b6a96b1ad4a5a54b986c20f2a3c5c14f0e1a1e2c9df54a782aa529a2d5c57f0b5552de1b0933ca0f71a7c83d54b586c217a2911d2230d8152ce23091aca5ff15fc97f539f88c24e7aa58cc6f0c822c9a9d3cb95098e2dba138c27108f12fae5f58bf6987f08e41794beb899a2faa619cb7309962daa614c06300d2022c04c93a6983b30fc6198c1d18513d7e2898f5e990b45dc817854f22fd3136a5582c2987f31346428c3e989b313463284c51841321625f84cb185931561b385e6987f30fc25e8c84985331542608c28a7e71a4c9f954af843a52b6060824aa24f019403382c6a24b024c29f5015a24a449c2a89014a24b15342a59010a027404c892854f225552ae1328026a9530294049824aa94f08740ee462f858618bc34852ef80724bbaa52c6552681528e65386411669528666386411691527e30486d2a93b19045795449a8921bda725c5291c95526e3208b3ca93317a42f29497886e0d9a84cc64d21314abe23392aea92b138c8f34caf897632ba1e3d363078d524e65e85fd1891524665e864316894a76291929ca91f148c925548d8d6e162c348548b81824c82a44c5290a463212a43c2c9058a089c0ee548594421434511438187260e341c09134a90714a463e548181ea0b22a3fc68d0585488691086c0a8fb46d435e547b8d6a1a42a21c63f288549563b09254a8f3098417082c2a8ef0bd4a23924aa8e7148c43d9260a8d708e48df52918caa4f94948934098af315c28685111481315e62b8515147d486e90d84aca64b18fc9928596a8cf190c40c4825866220942cb4d9988be22ae1988d99104b22ac4125463821a0b2252cc51714b14b9697286bc94b3143c2898a58a8b7065c2f454598caa1a8c37a527f88c249faa2ac16b236d51162648b8ca65b0984164932d0219510e3208b0ea86b1ac43484d4f821a353c163482190424b82a19c1b91ba150c629286f4a6f3144c4ff4829905221528f8c5790d3a4de22dec57d0caa16f23fdd1f10b510c5640b87fb0fe61a9418a542f8a4a4cba18ac45f0a4a0c52a14c6b7052913fe27f8690a4ff1a5c93f489188d21ae406e8890a83b132c8cc541b8d6a0d8425654138bfa366279bc69d1e6d502632991a8a807117c23b5401864e504a9f3c4bf099231f29f2c57d0caa189a9dac26105ae0b129adc45d08f54d2e0a08ce69bab08c410342f78ec61efc0a082d3059203d46ea82f700d608c41044f378be21afa657c5251e6d322e65784bb19154d2626c84aca67b1ad42f14d4f821a353a99bc4bf149d4cb613082e305854cae161813102194c9e2bd863f23ef47dc2cc52e590ae200c8c452db8d6a17b251ac0fd14694abe29484eca54f028c176529d8a4a31da6e9c69b1ba5254e01a8952a513264c2928972a4f704c4175525d818e1c5291ac455014d486e34585e2a41311ac01342f985f21b026e8c63f1ba1473e06e8e44a3531a9c37b51638d6a12b28a4c4330452078c01283e887ff0ffc43d51398bf22aea899c4c9099630ea88cc4c9099630f287fc68b0cfe12b284cc343133d424e149908b825e043283ec32d0b5941ee25f93f2a0f3215c35f5077a82a0fa283ac32d08f541ce304857f209941c635884d70959413e1718292a09b1abc2f14ff1a15e3fc42a790b2a097195462350498caa32ca80dc65518d9307626184cd183911d623093b90d36406a18ac47509220dcc2a941e783ce0c5265bccb70a4632a2816d1a3249535be05e8d6ea0434cf4745501ba46a1afa7afc4c908f93ce606f80f28b7b0d2c2de462d8afa19543164f37a70a4ae48b14f33868616b2798c4c70976) (q (ReplayFast.packedGroup 6 0x548ea9192db06c21862b14c64b2c4f161c31a46ab83a607640bd45bf8d5616fab12c2c119aa18ba92fd25f040d3756165918d05e606e46ea5623845649d40aec19702ba09b2b10c16b0881587e19384f907d137266e48de10a0107c616681f0ac3b1a442f692670456586e1428196ac33097c13656178c9e05e495e56138c9e16a29d9c6a10bf2584c9d99396aabb04ccaae56158a361402b09c1832b155846094812302563caab07c523087d124e35284930df1583628c810ca827504c265947ca45f518422f922eac17094c15844ff8db613fc16456098c96074c16382c30d1a33ec31c55b38872376a3bbc4192b6505b63bb877102d916be32685aeac0f0f841954bf38d022fcab02c15305124c124d1c02d0622268c055804eac0708a40f1560188520db23d4c7a9231957fe34b8517103157eeafe95fb15c957f6afe8adb0be22b7aafec5f90bfe32eaafdccc10bea3312afcc6011981255e4ab80a6abcb00acaf255f78366014aafac02b009957ce15380f2abe3033406955ef8bfe275aaf6d35f03b557ae75784eb1d5157a6273810cabcf1aec30c534fa69e012aaf2c1ad0095578e9ba879e9b0b0e6c6c255e18626106c1a855df80520132141c28905060c0aaeec41908463c1280ac64925f91f263e487369a1702ec6855013a02a404a533c9ff13a2060c53342258afe18242d4415b82b608940cb55db818a576610f824cabaf10bc190836eabab0e9c38a55d3844634348e5473f86f61cfaae8c4250832154aad3c6472b4d09ee01c803b04f5573e2f885c0ab9b0f946e455cb845a0672ae4c0dd01e5571e42a827cab8b104c22244d38dfa134aa6fc6b129bd374e2618dd2ab87097434854ef88be12fca77555f853a096caaf95b4907f20fc37c55c185a60bd2adfc68f0d0612c243ec82b10f956f61f38500ab771444adcc2cf103156de14d8d6ca47f1b6491f55b5853a554291bd23709dd562625f95892389498e023952f24c54efe2dd85b721f548c6353923124954ca6189841b007a0184094874327a61dd4994933107a64efc07e8072ab6702f422248bfa4ce066a102c06700c6081445f55b1884250aaad7c415091250aa120c0c7007e04e412055ad80ce089405355ab88360c4c1a755a98736345a0efc38f1a25058e0ef81db02c618caad3c5810c6956962c38deeab471f4490180d2ab43511caa6559fa1c616ec86b559d879e18caacdc0351279566622f8490ab2f194c462559586f245124b5c9930a4a148c4b552218a2613249105593808a010c82e848d20c9564602180410d1a19fc14a47098e12013aac7c51708be4dfe9bf86bcab1b12346d8558b84a609daac4c8572b0f1fb4a3055858ca60632ab2c6b728714aa66f781d328fd37be3258dee933311fc46689690976266262bc6ff255103ee20a80fa89a71ac426946278c7e189a314c63f0c51296652c8c56a29318c48a445978c7e165a2b5c1390ad5111e05784469a8719246a1486d882a21b281bc519206d51b63279564a3431acc8d0498d876226329c7c693271d1c4e01c8712881300e4a36440788121bc42035583871600b40264db181f60dfc9018863002a00146d8535780ba4d5aa33c69528cd56061b084d9079555fe34a8818aafb091412180a6aaf716241b344d389a61b327e7cfcf0d7d55e60a085150aa944ce8998c25099a3182abbc20d0416090c0f155758142028c33455738c6a333c2f6557180c601a4206556f80ca01a42834aa985f63a8c5548ec0a3e7144c8f9556d883a13aca1f556b8632169a93fc50f24fd55a6346867f0525559e230847a96fb1adc2f44b6996d22df2ab2c58502ea16a2ab1d05903463a02ab0c46b065533ae67593d2a98b1ae4a62555f82a62ff2847c25b2601250649c8035099225020f8c1bb03e140de29892a294fb2a5453e87ca8ce719cc37c503580ca019c164495da102257481a4ee9a11e42c40f48ef89ca339448418ee903da40daa07c069281d557609c82c4aab710ac2a255598bce548c665540588d2501262ad52318a94c3610e82230c694a36684930c94fb4a3453e81e9130134be0188d2eaaaf05540f04bb3826204425d7cbaf1766132c5de4baf89922eba619c22703c5071631281c496d330cc2668b68a997532caa4555585a230faaa9ce8b2162069c8315511811e5442274c7ab0f3613a4159555181ba2ff4913954f84560662475c69311d5553616582f4aa970b2c9b8554984b65012a3ac3e108092dbe1f38e6296d751d471d4aa986ee3ab2552caa5256a2aa25b4cb6916d613245b755478d6e550434855378632550aa1ed5371c8e50f48194baf899a2ebaaa2c37d072e3a12aa1c25f004d39f63498e7caa83098c013553d826e03caa9bd53d2a6d54fe1168198a34f1a6c8d348c58d362312705c03b1c15230e86d85511ff906de01d8037036e230aa9ec1ad0342395aa9dc2cb1e054e9e7479263a16a069c8334e978a3e0ffa5fec6b924c52fce347829097db0b2c74b82b496fb4e9c5be4beb97d62fcc5fe84c718212fae5f584cb09922fb2a9ccc63190612f461e5537a0ae50f473a55358f4a21eaa97d52f20ae06ac73a5533955e311c2fc8c4aaa63094c90fc183243d54be0d481b31cad0ffe1ff843e9a970b646a5552d8d2a4c942398eecaa57114c6cf55298bfe2a02a93d527099612fc6175527984a) (ReplayFast.packedGroup 6 0x17bc35982e50dde49c2172c64d18520d0cab8427f80ce01946a641bf81ae17bc26981bf04fe4f6406b427f812e022c12381c18c02244a0dfc1bf0382180404b809512260b920e0c1bf012e00842f78197012e0254033806510d6337a0dfc0d72c8201a4031806700ca09fc1e589bb224e4db44928e931c5e39b47048e951cee38740df81bb038202bc99443cb81ae09fc46389b1012e035cb2080990cda00840cf83cb11a9231eb208099012e19a483943cb8b720f2a13fc27f118d17ce03180671ca109fe2f7912704fe022c38a84e301d61b5213fd6410132025c03180670dda0824334907300ce17cc4d8827f1371231e3008925122a238400d80950132022c04b89572c8226ec03385ef09a626cc0c1905303764f6447f44d38116006c04a8099012e255cb2086690bcd035e06b84d3138521ae3418e3c89a7022c38a84e30556134a3e9c5450eff146428344d380d2018c2f792150daa1bb4377840b2ae20ecc614427f8caa42520c7c60105d5035e06b89b10c02063c06b827f0bde16e42da84d30bea23841518097012a0bac04c866b1d35134e04b8095004226a415182eb033239620c7c0d704fe0f2c2dc877f09a626ac3008097012a0bbc0c744d380d2019c269477f812e026433543cb812e00840cf8099012a019c03283cb0cda0b1c3468cdf1cb10f2e04b8021033e01a472f8067079639a42da89ab09a7192431b42c78132025c034806711e5063e04b809900ce186c33682c7031d0f2e72a86251cd10b1e73686251d35063e0348e9481af025c04a806700ca0b1c06b86830d6e337a06bc77f0796063c06782c70b6209fc04b809500d2019c03285ef09a6178c345868d0b0e12dc66f826f1372035c75b848d12e9035e03280d70c4a3b144358e3481af019c03280d71c55134e2f787d3058e025c010961b09a51f4e04c80971b411dfe04c809700d2019c03285ef0efe141428486f10d021a2c6a385e28eff0b1c3bf86d901320254034806511a51dfe03480650bde146428386810d161a3c2f185e909a7242c04c809700d2019c2f78d470dda1b3c4e1418f858e026404a806900ca17bc0c783cb09a6151428c85070d021a2c2f188ed2b651b36189841b06ee51341a844d380d201949f043cb8bde134c4e1428982260512140c4530795063e163806900ce01942f7818f1c5639c470c8e7309d60a220c7c6cd0bde0b1c1448097012a01a40338065031e3adc14094fb19be037c91e868f0d0612b429184d513350a0603482811d0d0a2604b809500d2019c032828929f6337c06f923d0d1e14244c542898132025c4a3418f84fe0c4c20d82c70b620254463877f07a61f6c98a935106ae0d4423f837701be09bc144818f1cb51dfe189841b0b62025403285ef0fa6037c472877f0faa0d441bb8e3109d63a923e9c313083616c404b809500ce0084032847f0d6a0d5c3e9929311ca337c346945a918f09fc189841b058e16c404b809500ce0194463897106e20d443e9929311ca337c06f868f0d064d224b8c0230689251e35b82891b4123961378289031e38a42758e64918f0c4c20d802307a61f6c98a835106e20d12366c5b104fe01a401180651c26389c71184eb08420c4c1e987db262a0d441b88377068a387a163c27f1386231c16386cc91a7146c0de44d3813202542a184d30a8d1b362d8806900ca3a5471786cd1c3a21ac74c42c780ce0194163936c8d9b01a403186af004617bc46986fd09ba1b341a28561080d234e03480990e8a0254032898e90d704a4066848d2b4621aa463c6af0132025c045806900c6019c01085ef05460a7c36786ed1a8e0934826820911c922e637682088c03019c0328cfc81af033406b8e728be723f44dc81bb124509fe2f785f30c023a1413f86f11a8a231c4dd427f91a609fcab7898b00ca38cc04c80950a8e1ad445c8097004240d4346826128b509fe04b809500ce0194340868b0d1e17a413f8e929217025c04a806700ca09fe13f8cde9173249407e88b891a7019471980691309231e0338e6f00d23aa43128eb30132025c6a3460180ca38cc0338e6f00d23aa45e28099012e02542f786af05561b3c37686ef0dfa35146a381bd1d6657ac28289708be717bc300899d128e234c2fa85f3012e025446382a51d260ab417648d3928e025c01088d3033239740c1829f121526764d485f511c1263e0de851b0a85261628295eb1315251e0328e3300ce39bc0348ea9178a026404b80950bde251c36786ed0dde1bf46a381bd0a0a3acc31b95eb12e318944c249478132025c0108df10d6619b40cf88d59d6616dc72e4601813202542f789b30c020aac36992150d62263c2a289710a4a3aba300c8d5133a180427189468ff719343fd564d8d0609b2b25c64d0b4d5926b248a130a262832b24c5150a2e2ef2a3ec46d1b914906a3e87030a8a1acc920547d8d621c0a5fbcbf70a2a28722cbd47d0b2d504e2fe9412ac8f292c2898a6ca90b14542898a4297772eec288850f14192eee508851717753016a4285150a223012b22c027039e3132b21c6db0db22f52b20c06700d2346ab1fc6ab23f558f616a8515103158ee2198d02a78f4f1c0e156398a3e47fab1bc4cd156958d60e582c280ef01dcad5563384260622028c07700a158c695b87c2ac5f0f241fd83caab0702dcac1562d8d423f3ab15c8cd12ed)))) (q (q (ReplayFast.packedGroup 6 0x331432a8cc6ad2310b422d416d834205340f6802f02d95a3e31f864316254fae2be93eaad1b049c90e4c238d2a1a5c611568b8c7218ccb44c2290cd54ace02f92b29187230c86e547b8afe51eab43c1d902c93cae149829504563caab42c15b1bd20b24115813105d95a0e14f8d6cad030aa4b3fc26d0d061b42b3ec6c90de549269248276a41f0b5c130920e9d67191c759567b84a61e6ab3cc167272559de23491feaceb059c6b65673aabe56dab38c73b1ad948ae20a84448f9300c419b87c900dd19be2bb866f245618d2b37d3490d165732b36c2a52cd7136c9bd4ec59d8a1792b34c4c304f9599e22f869f26fd36c620a8db0a65304940a2467b8af21aa433d4d438b024d243268eb31a8605540fe9328ab971734ae554fd868616ba504d26110f21eac40194fd0565277650489df05962772504c2d1059a2822586c2d505a62c32a9bc0452a6d4a0e34b9282a527107c949566580d607a44ae56639afa0d9ab30c0250ff60d12b2fc40f0a360fa4203565d884212341ab5311883a4c42b2dc037034e084c96c56598a6a15cc21484b4aa13096c8479508acaf42fc0bc93e0acab35f41b5565388da46f2a8dd5430e8a1a42397c4d90e5d0876111821d260d310631c83f5041517f6620951b0bfa17dc65d551baa363302127c649049d078601281db03c208a44ad56518b1e4d22b27ce75215e0e2c854564789c61acc369504f81b20984827561f8dde103ab0dc25b053a483aaf5c0dd09aa573c0c9802708d60d9425955e5853a35b2ae7c25b053a2ff2ac6c361286d55c6adb91fb1a1155be16982cb142128ce28b8a32aab3114c8f0552fa9ba3272a6bc6b70525516e09994d6a89b098408854418d021a3c1495073aa7e18d2756ccf907163ab23cac04320e5085e10b8794a84703248ed53e18c9e16b29e4c6192ab14e9e13c848524954e260dd8253059a0ac29b3d55515694d7e1689466a6ab192c0e98638a6930f946ad5329a6420244061922503b93196b2385170a2a3192987c6ef0dda4bc620292cf881a4a6e06193209d8b1a3433f82908eb302e47624757882e02c427581070eb21d5c3ba873307a600240374d638176358a949c311261d34e62038651242e146c2074c41988234e462552718cc619ac2198638a4cf02ccac6526387be48ce3248db6a12b02440cb507382a63872829c31906cd013e016838b009d13d627a810c935700b41c589aa9c670874719504d843a5102802c37f009d1dce3b987289e57499c0cc4ec5842a4c6a75bc415024a0dec2448eb70022262a75bc37b024a12247344cf7882a0dcc67b4eb38b0216b267ec31919f93abe28e845a9d53049c9aa4e71819239c2752c6312c053a6e178829681ff04ac27580fe8bc317642f086909d331cac3f488709a6334c47094e95824e388a749c3a51a1d39ce20984429ce3088c9b34e6f81660132736ce612c39071610c81c49cd310241a74e658e561fa44374e5f809a00241a84e5d86e634d272dc74f0fd2110a72cc70708b5395694d80528f530b2c3d441e3a6be078a728c0b52bc9391e3a787d506a938f690280d49c6b12341aa4e3383f2092a718c43706dd38be09a80de9c57104c18883d49c530c4c1a84e2785e2547a711c417259d1f4e09c86310fa6151a70fc3ad0ba64bc41b44887885a221a70ecce3004d386604880930cd5013e05b804e9c2702f4224479184321e42704c4312c3d1e5602f87949b43466c5724d4d88fe034a699cd330311170e2e485c299fb0e7c66c4cf999f23a8c1bf914099f30dcc1bc8eb89367132457648299e6e20a44d94ceb893a125c3484a0b8a9640124f0cf270a963caa4d9c5792b9d26c64b8810e935702dc67c95c49117016410c8625083e222c67549a9824a122406a473f882a1cfa4ced5c50c4a1f8c3c683d4933702dc1ca84491a6201324c7c1091c49262e6938409130b00541a741a5834a411483381a31d1d06964c281ab034a391a4c2d0330362395a4bad0611fda419479a905d1cae105cac64971859204c41614957aa5e4e9a402c461100a13b24a3c54327de029a48ac2d30596282a08cc11903ed242e359927091e70b4416989e091db0dfc1b98ea691cb0e248aa48e189c2136c29e48c7804a0d1245cc51d24f9006e45c801b2132238200dc8c70035238600d88dd0bf226c246ac45f097e11da469d19924664632463c9510c06237245cc9a72792006a07bc06300ce03da2f9c06900ce356a00dc9c30036026401180210bde17cca13836f0cdb0aaca6f45f38036026401185ef0d5e19b41b384db0be519b627186af0bde17ce15586d289a7146437942478c963512102c06900ce508a0c3c6830d1a178a06bc5ef070a061a00dc0d70bde270c269801b040a1acc04b808b00c6019c14f824d11721b3a102c20500361acc2698099012e022c0348067004217bc123825b053e09b436788c702f61bb40cc8d4710cd081600d84d3040a025c04a827f05d50816269801b0d66026404b808b00d2018c03380210bde0a7c36786ed0cda09346a38199040a0824839873a80370aac00d42058be6081200dc01b012a0264045809712ae134c33648c78bde498a336c5ef012e022c126926311b9134e2f782a30c020a9c9d289128797025c0c7c095031d0b9623384ee837f02ac9c440d7837e035c2f789c30d660b9437e927085cb) (q (ReplayFast.packedGroup 6 0x1f943f393150ed60d4469b8f731b0e3b32b88c0e102a6171c30680550ba20f041df803f032e49d404b80a1014a482413497112e2a5c64b8957158db25c52b8dc54f1e515c4628f8d9f2e215c662a38d9eae2f0d447ab5715ae1e1a42904d2090e5d5c4e29f8f95adfe3e52b88d6ff1ed55c3e2368026ae1b465c52c88c3196a4c9c656570b89922aeab84c327211d544e37493cf04113c963988737262a1fa41a884431f0615447924fa78ca25562777c0cf024a58440968fa69bc704940684d3f82a6553c9b58de8876f0edc0684d37a18a3fd47dc8eef0aa20a22680c74f25ee1f543b483511aa2378c6808d370226342a69eccdb01aa34f42428d3ea25b1adc0a985e30b12009a082c1530772041400d803f225945b61538302a2530b4c6734feb882a106420991529fbb3adc864477f9b3e1dfc2a34f6fa3ce591c71f4f078846391c06a4e299ed2122488d4df7982a544c60d4de7adfe443a5d9c41908910ede2448e46820b44a47b7826f2e160edc1d091c306e2054c01f940f020a1b6c36c8df71bce1d145d984152a9e16c47144105807e054ca0791291ede09bcb8583b70742470c1b8970d2e12019404b93590b6204148ac916d083638a2082c10500b2019407591291ede09bcb8583b7074202ecb8790fa820b025c9ac85b1012a018c03291291ede09bcb8583b707420dc40438e29020a0794b884e299c521f4490189a919b63faa714c3551c5212248b8410580f63c1c7ee8113224204140395711812e4d6484c873aae1f049420a8eb70e2603347f5570d9ede00fc0a986b70332025c896c33d004d44a6070826b1ec13dbeb8583b70742470c0a9819724ea038410780eb1ede43ec8948eb722595c2e075900aae1309a470e54d7a6d20384a6b57079ad20294b7156cf8c1e5b3ab82c5812e075b04b455701a6aa10cc6f756ffa33632e464a84bb18e53e86656852519113cbe325858f03a218d2790ceb71f79395672a80d29e2b3c5409481251f413c5678a81231e413c6eb7f8f2f02463c6ab7fc129024a3ea2b7ec60f29bd518ea318570adf7412465a53a38d264e8ab7cc60b10cd387e1d68e1f0ba6009438a809103315bde72e8dc59b8a3622729c0671ca55bd62428408ade7104c05d8ea90205354e09882bd0215062e0648d53085a39640c554bb811e028c22d5225a44a52ec8ff51a5a33246948d45095a12a1c52b78c03f004d5bbe23484b0a77f445c9df90669adf10646b752c781424b1a087c10b021e026c28d947d2a855bb619e9404add74814204405186f20142b74c25b1a455b9e0a9804300ce056c12d8e1cadcb017c108931aadc7032422d56e18dda15d2028cd35005a0142694d43f1a5256aab6fc1d32b4d3d9e24184851ecd5b76341868d0bc95b6e990840aadb307440b256d787ca48cab6ad6630bd95b4e71c83430c2d5b4629186f8a493492417a53c38662211a8d6d371278654c2159c7ab10060acc33c91acad9f0d0c6ac56cda4aa046ab65c4c9229d5b2634e85f90d7d1f7610c861f0fb95b1e2bf93e08b7f15f42df56c59446132450e4673901620243d8887f0ce55b0e31f8eecad7f1ae4b5f56c18cc236da91bc51701fa118491b56b9ad721da291bd23726e1282607e851114115afe25996bda88208ac71b4cf38b4a33cab5dc05d09d61074a7456b9a5ee1022688c0ab1a21222e0898123015a222a9a5c515269519ce339947490531a7441456b7815a01c2b5ac1412b8155360a0954ca683468c9a056b380ea476a257c469095d2fde5fb85170a26288ab58cc5f0c7e318211fc0af047d4ea69d491c4a5734ae492544af895e1402951c51f23a54a7e5cb863f17393b0e65c8ec314f112be23492a31b4e12ba2afc6830d121a3c0f142b1a6e20ac4204929f0abd5abe6f085728513048c14453eb8d464faa18ac4bd06291cbe35a872e910f04e44434e35884238d275bc0bb1d6d5ab609280d48e7f02ec39f54318d4a50c2402c50f100923b61be88eca8fb0f84a3e41f18c8207c2afbc0b52bed4d4e0d39352a87f106ca1f52398dfe48e222cc4591b3d591e15296469cbb105472e56ab8ca248faa57c1fb295d4aee0fe924c94fb4aec53e55df8156577aad8c4832b6156b602195acac871b5cb214d598c8e3562b2ec12f022126360aa898ca9db00fc929507b8d2e41ea423c697108d20962898824a91b1064a7654638a32518aa3ac2cb0565501628d9474a73f1b64a02470b8a3a1c2a61ac50f273d098e131948c985730ac2928c34abe3152c86d545b89fa516a144c0ad0511102609495f0830b066c0cc826f041e1c4a025c48d0076012cb2e8183030a4b62025c7d508121cac0c0804aa95b0804a5656a98a3a15d4376840489eb04cc27a51ef89fa47ba756c2290c62379271bc6811c6d33e67568cf907060dec1ba8ea09d5b3ab4b54838f070e3aaab54d135072a3a72756cead226d515ea2b90f4ad4f1474326845306861012b40c6ff2d015a96745872522095a8e3d28276ad431494a1b52b9a57255e2b4fc69f0992144c360969d90ae1fb446a569b8c1a4e9218ac5130629511e32983fea86f0504a234b098afe50dc2f1822d16115a660c98164a3db1a5c8f6521b8d6a0d8490d4eed8d263bb291cc6af24715a5e3289406a7534ea4aa65447a496511cae04ead9d5a4552a4ac60d29295a5630482a2ad27) (ReplayFast.packedGroup 6 0x5aa2152c30d04de16c421d97091a0234f2120c269019e0dc40a98777032e49d404b80a1014a37a490497150a8e3b541208eef05491dde20c85b10ca6033c1378f771abe1a44b8e899d0eee1f241aa95e119ee122489f47c993723f5c7e883110f91267603291af2e2a04323e4c4190f923ebc7eb80bd133926e620c803900ba04a40668d6f0e2626c605d8ff492cf054c0c7860b077e041401f93cf02b64aec491d71d080d1dde3e8931524061f9466d87770f9103460a9818f030a182c134873b03ca171c2e885b10ca6387c1df805501da0124067810506e200fc0688067279e38cc0ad81ff25765bc41378f772e3a18cc18693471da20b8cad684110d9a0d443e8920319b63f8c4d48fa48d9b3d6489a40d18b62194c0a9962901a20194b8a89b102190346366892302520342491cfe31f623f647e98d3b0912108c34883551c121f344918fe081a300e402e80cd12ce426c89a901f1bbe1a447049151083e4a4c3ed877525ee1d0c06880b904de4e648614967884622d42448df32282428c348830f1c120d448b487cd12471e3494948b59c8e034a366d15722ea450c7f28eef0912388406695a2854b00e46b786cc8483017c02e8fb4830b054c02480cf1c7e553c0c286b30549061607680eb1c7e0124067818f1c3e054c0cc96bf2d7a0294050809704de553c9b588df077e04141b886110bba09042b9854709fa3c540c290af116a3f8c7ec8fd31f4a1224211830f017239a245ac03900ba336c3a792f70faa446c211877f0eb2409a3bfc0390846122469a875920310616aa780cf1e2a4dac01c84190efe1f2402e80cd19b606143a780bb0faa3fdc7fa95af1fe51f267dc8f211f391dfe6b7805f00ba3eb2120c6532b4e0902366d0c7219e3adc7fc45dd81d6033cab4803f0656009a120c54520265bea102c54f2de5063e075818f1c7e0124067815303325af4082954f2ad2028469f810b04d256d407682410786575c052877f0a8a54fc9b5863b11be3dbc2ee86cd21c608147f896fa8d9b012407680eb1ede063c0a98199020a38fc06782692b6a028469f810b04820f0caeb96bd014a1dfc6f345dd82f257ec6f3424182a6063c0cc8097007e041471f80eb0092033caa79569004e5af49b588df074e0cacb2583ef07e2082439d4205ad260c0c7a68205097e43720c7d0990e76054c08280ed00aa01240678167007e177435b81951eee063c16b82df0482006c12388b5134e248c4b389b90a2e5c4a036cfcd21de402c77e812900d909060138f7f014e0d74a10418f8092033c0a981050bba3ddc0ca86b704de426439d81e504d216c407580ed1ede01541b8803f2bb6063c9048dab004e5c547bf830d06ba1b5ca10864b0786178cb8e80a70482351c090813125761f2477d8f85200640047ff8f9f0d9a402a7c2cf8519b6044c3a78ef31df23bd47c3c7d52b613e167e48fc31f8a578490289a89df7402477d81131f951f267c290b320123bec88690ed14f202e401887c90992364a7c2ca550a5229827c1c0fd29c93dfe6d5802706ba0f0c97d85e28bbb054c08280eb01da3dbc01f9399032e49d404b822d060636ac013835d0786178c8ce867d0656177422983c29ef754442b9406d8062044c0364f598072430c7829151203e085420f81251b693d3e8ad8e21228d3d36966813b0472300a7a3c4bf191d3d0e35c84b3126e1a1c34789e09e7b08e45a44f2d8d2a1a5c6344f199eee056a789c41308864ec40384ed5ae2a0442769c30f0bbd2786a62802691173f747fd4669adfe00e4445848d22ea3fa48c08669219d222e8aa8fdb22c24314334c05d1add0f661ec848d090a44721ecd11f091244aa1e0c4892ded012607081530092553c4f0420598da44e46394049807e054c08283c1040a3ddc0cb809727320124076916d07b20f0c8ce80eb1ede36ac2f180270cfa0cac22985dc8bbf00f421193168bbb1c0c1f6c3ed2a490f660a982051eee065c04b835d2de108160248153020a0f0401f9275040a0e9c1ae802700c601a42034205adf244b439d806500ce018c034801b040a07947cd8ed51e5a3e3479e888b1e31012607681050782015401f822d1c9a42642ee8f290bbe0f0c216822d02a61cec1ec8e330092080cb8e8d4687b3079414e83c3085a16c41b88f7b1a92009c053830d026219a430d86d70c965c746a392bb1da60f647894ed39da63dfc20e8f849da7108420d8f8a87b30f647a78f451e863d347a386cd89d61b321ecd7171eaa1f347ac93310f1a361c1ec84eb1da53dee0f2806500ce018c034801b048e3c647bd8f4f1daa3e1c7c68f3d2b66584401e841b042236d27bbc6b71e53096c9fb42a5854a096c14943c182a60f04aa780e113c303ac7a943c180aa0f0470f83bf020a0dc42d8860d01c23e5428f8e451b3e2784b7f8f8f1f063ddc20b8cf7262a1f9422180bb1e515b862418f5693c3147cb70854d13c15b86b8d8f8e9f2b5c4407081530c16174412d81950e76171c306805507820efc082803f2dc25c7c03192092e2a14f47ca4f1d9e923c742a88f4aae3f182c39d86512e3d5c76034971cae3f5c440a983bf020a00fc203840f00d21bacb8ed709004d5c667688208adc35b8410194ad23c15c4e1679326adc35c4c033806327f65b841045713a39200fc01397092d513dce7b980b101763b227b9cf250886))) (q (ReplayFast.packedGroup 6 0xfc0458153212a44b42e380d10e7601ec06a95a7009201e206ac03f02a6004484a871501224d6435b808b04b65c540478ccf01aa0434162407b807e054c008871501224d640459095225a171c068873b23ae033c7bb80d52b4e01ea06ac0110e2a054c84a829d24da096c39d809126b21adc66981851cc5034601f80110e2a02449ac808b02a642542d880e901a2035407580ed22210356043808304de122406a874f0faa0d5c186802681a303a401f80110e2a02449ac808b02a6425489680d1279e020c35b85b104de031c8eb821501e21224783837b06ea5b9c85e40f1807e004438a809126b2022c0a99095225a03449e785c70d6e031c8eb940d01e20a14b0e96f1030a0c7420340f1842a03b485c40e98022475c0788215020a07fcb0280e9217107fe00891d701da3d2a082c0f1042a00fc008871501224d640458153212a44b406881ff279e079404385c70d6e16c406391d7281a12e40708f411e923c74142961d06f65bc40c2830d063a090415f8f7281e300448eb80f11ea2039c85b40f1807e004438a809126b2022c0a99095225a03449e781e5010e03c4082960501ce438a082c10500221c540489359007e022c0a99095225a171c35b85b1018e02a4a068f931dae3dc41bd961d2de20c3418e8f251b0e3df2078c0e901e23d8a082cf992c0a44ba068c0110e2a02449ac91d72c5201ee02480d080f301e403d80e701d24442068c0d104320854076908681a3034410880ed2149034607690d280f700448eb807900f50126008871501224d642e38153212a1adc2d880c70126022c8eb803f009201e4070807b9e7e08447a840798022475c10c82151e7658148414049810e020c137848901aa1d3c3ea835706aa0c34189837b2a825c541f4916f04324282008c03f06e2041402480cf01da0154075818f077e387c008820f0106021c9ac8e4d0b62174430585c70b9a09bc39d82691eee034403c8063040207f48e68d5f061a5c2403d82a5091238f41a842a5854a432410c9084854b084410a909e80f7021c03d83c1054a4314108909c87834c543f2844480f300fc0a980eb031e387c008820f26b239342e885c70b9a182c1348049019e3ddc3bf837101da01541df80d10e76079413785b1010e020c08280790bba0edc8b0914d1e22371415243b78782033466d83b70e8e44f478493311b110f067ef8fd507823b622eec0870106086410a85dd10da222c2448f0691173ee47198fae90db033466d83b70e8e4bdc99887691a6e38cc7758d89212d17762ee8cdb0e9e4bdc3ea8769054a34dc719909c8eff4a843bbc99d2c3917767de8e331f650a9667b95e1227d034613785b1010e020c0a980d12c3a26743bb8219042a177471990c321960a947dd47779fce45e4152915a8bbb428c7d8909b054b03341db40d1a79e370c10c8d9480f3004410793591c9a054c0c783bf020a00fcb8e86e90dd6103a008c18f1c3e0efc02a80ed00920dc40a9803f01a2147c0968011045649d4aa7826f0b62182c2e6873b00f21774aed820125be0b7c08586690eee01a4b8e91cd014e377c43682a48eef00440a9954f031e182c2ee873b04020efc08284068cd304b42468e3d1c69177603c8153031e0044aa785cd0b8e03aca4a85b124ea09bc142828b077e034428f8d9f1c3e01240678e45025a03b40828371007e357cb0e8185133a19a406a87470e9e1e343ea8e350efe45443bb91352526426a21dc0cd091a22d203cc153031e0044aa7860b0e7617342e39275050a0a2c11580d10a3e387c1df8055007e4f3c95d8e3303fe0614120843b2a29004602480cf00223c649b54011831e0efc068851f1b3e012406785ef01d603b40a98167007e00442e8860b0b8e173439d962904d23ddc6f49399032e025cb8a83032e1900460c78e1f0092034409683bf01d603b4082837102a6237c71f81992a7e09bc05085dd00f2105c3bf848d0022035405e80bb0e9e3fdc7c38ff28eff1dfc05e89b08eff105c096803908623e8c7d7805f1c4501e688590af21ea1094096848d0022035403c80b90e9e4bdc81387d50efd00464c580111cd11f2609290108bbb37a4085443180ba4bba0c2c0690d220c9cb7840d1831e387c1df80eb01da01240828153007e03440c285dd08621ddca9f910a8eef0dc40a985cd1bf245e48ad902b219a451cb8e8489024a02e4187916f083639a22eec18f01d601240678153007e572c0cb8e3f012e028405285d10b8e482413497150a8e4452218c0d1030a063c70f80eb01da0124067810502a600fc218936b0332553ca9f809701425af43bb911104de03ac2ee87c9111613f48188eb722c9222ea2682c302211f2605e80cf1e2a1f24445841521f9222e01c87132636033497b8fdf13523ea23e4c05f00ba3eda218c26f019e0dc40a985b10ba2171c2e682691eee357c348971d133a3fac78d8777017a10c48b991531d6e40923bbc88b21a510c603080390e861c4c3ea80cd2bc23f7a120c6332e3106160c783bf00aa0124067810502a600fc9b49399043e173412582011eee370c49140d1831e387c1df80eb01da01240828153007e194c0c285d10c16171c39d826901a2259cb1482412732576c10094d704060b5c16f810b0862008c04c965e88630b7c10084190ca6033c1b89209004e5c54abe84311dde0a92218c53d0862) (q (ReplayFast.packedGroup 6 0x264c430814119c90be628b85de84fb0aac025c27d126210c4442899300962554466869f2cd2217c40b889f02820be4abc404b8f92012a218c27d0e2625a213ec04b008200fc2188713132624c413e804b116e223c16987c905ea3c344bb427d84fa264c442c04b0ab7010401f843189be03ca13ec9310096144c264843102821f2413e88a2886310c4264804b113a50e434c922105f3011480080411e3e123417c44318992012cb4f8885113a10c42ad82f9926201140218041007e228c78f90011fda38ec1698e0505f122762648513008a0104722851f27f92216b4f89310096050445187c9808200fc26c80f28ab710c49104479808a010401f8e1b091a3a12025c713126211e44a98035110a01140218041007e24e445a89931282144c40a889d028255e478f90011fda38ec3e4855b084204b4187802d120202dc02548b59272254c445c035008200fc07984b909aa227449e886d8a2e09f6b4e827c8f9300d4ac887c90dc20b4447395651ada05e44a2816723e2250a3e4c035008a010c17a940b0f7217bc42c8b7d0d821a744a244798e2611e44a989392b2201040218e37006a0074aa4889d127a1dfe28b958888f3010401f80f312721c4c4a9803512021a8425c86c110ae1fb423c8f5f08be264c26a893c8eef145c46a4713a8ba1c4c36647478d5e1b42389c7130c1a027404d82ed0086243c4d692b111b11c4e36694df013600fc2718f388d9b00d44a646ab8d5637a2338c45f28e119a6127868b23fd177e25f94608bbb0f647b545d787d615ca2b6c045008615b496d85ef288d1746347970f0b9b0764164455f8d220b04af644318d3e1a8448243e9a39618d21aac3551d7a56548ac41878d1a1a0c344868f0bd2533c0c343c18c3217a21dbc2270abd0dde05282ee86ab34744768eb086a30d0cb2542c58bea4612152d11321f6108487d900b22123d849338e8e850b13542b942418c4a42b2100d493198d07fe28c846e838b13940cfcc1d221d04160828185aa32310c3018ada820b312cafc8ae481e332e488c8c6281d354d492540d58832109420f916a809303ac07083a10632387c008803f009203541b48099014a59840cf40d58742387c008831901a30d1432692bc80930e8438a8319074237fc01f808b012655041b483670526064c2ec926d13c100460a980110e2a4254048935900921adc045803f04b60a740708f77004e49b46be408386ee2392024c0110e2a054c06380930092355c045909501224d642eb825b0d6e5034b7891e3030a101a03dd14b22be0dcc8bb4079a2ba45d41be917e8093054c00890950e2a02449ac86b70b62031c0548093011e022c8eb940d007e44b42e3804901d2034425c80e11e8601ec01e807906f6035407880831e463b2c02d8e951ef2151c7b282852e29020e1bd8cf701064c5476487e50aa22eca078ced701063df206ac41506f609bc75b84890cd20d5498a87e5088612e42a485451dbe020c80e4079811612e47a186b70b6209bc0548093011e035479390191dba40ac6aa8489061e0dd402d84230cd2177c9ab90290f923e942a2961d234201e473040d5811612e47a186b70b6209bc0548093011e03c406a85452342472403c8105091226a43a787d5038a108c3388cd0838b451c1ba8f4e820b16c47c98ecf1eea016c1ba8ed302463da47368f1681ab12e42b980d509061084616896f06ea33447ba40f184de15242a6854501ab3e448bd8f0b0912108c02d8cd080f7004438a80c701aa456c6ef803f01224d640458153212a44b42e380f1083e454403d911a81e300fc008871501224d640458153212a44b406880e1018e03547c0901f024a5034782805b0092171c35b826f015233442188fd91c5203ac142877e81ab00fc008871501224d640458153212a44b406880e1281a475c35b80e9009209bc06380a901aa3b3476d8f091e0200e409285512bba0e1c5d987e50fc24bdc3eb800d1bc5035606a80e101d63d5a06ac0d1002250340a9909523ae1c5404893590d6e00fc045912d0b8e03a4024826f01aa408c6a89017070e26e47d1900f25a60a143bb40d581aa03ac87e40d580221c540548153212a09bc0248125019e00e402d84190e2610c43eb938d00261cb43b2878f002250340a9909523ae1c5404893590d6e00fc045912d0b8e03a407580f101aa07946c490e481e3004407580d109721c540489359007e022c0a99095225a171c35b91d7281a096c7bb877f24da01ec7d78d371fae07a40e240d181a203ac07690f681a3004438a809126b200fc0458153212a44b4a0691d70d6e03a4068804701d603b4b5240e98b4a1ceca8996e881a30044a0680d101d603b477c40d180221c5404893590b62020c07680eb21d5020e67b80830f9a1644998873b03ca3622041c03106e60c3c67b96310671012600891d70092020c068821501da4582068c0ed2189020e00891d700920a9438a809126b200fc0458153212a44b42e380d5018e024c047940d01a2054c25c80cf1e860a940f293cf010e020c89685c70d6e16c413796e704b65c74b8a810d0a8e03a48ad913d070e0eda074c4b90ae608543668fb9218242ec863838709d630aa068c0490022475c0708f89042a3d1203dc1530022425438a809126b21adc142818480f312e404582612e2a27847bd8c1c8093004438a809126b2) (ReplayFast.packedGroup 6 0x414afe829d23f60a4c60a8a710a2a319c2648815112255e2149c6b704c20b5c9da92df05260554845898b1435334e4f0897299a332b45388cd319ee524466895b702e6006cafe86b70d7604142f78891004e319c1ae85890992565c2f14cf794e22f7c167919318cd224628f85231f4222446504ce58a4a130c4624cd3995a521463384c9238a215c42f87ed102e11dcb658f5f08ba3284196922499a32f7c60a8c67028213249d44c4da90a145c5324c3784b60a74616c90104d930ae16995fe838f04140e3490f88d625da0e3c90f18861a6c0e38b1b1892515455741c789d2071c324825d272e21548d1890f11b2310c34d9393054e059cb1f866f236d308e1f39354921f4e5c42b881f1886243c624844102ce13a40e38c1f84ba4e4a487c1c709d2074c97c864b04ba37a44b882d9121e254e0c683df27011e3e4a18952838f2fc40828b6d18864e5c0c68e0310ae218421287bf14720b4cae0813d027e0bcc613894b129e08549c6880f0f1e194c27482af0a2e57fca3388d911ca18fc94381c72b4a3cbc0e9865d0c32066c82a42b3859e523c29180fd056621e25d0c6d90a32373a51ac2d528cd243629896ee919b30ac2918529185913a66258105184e13a451a88cd097212fc88c8c310a3240dc2988d8b095e369c19084b4919b2edc6218c270d86215c3d58b6d26e2582c07a81b9147257fcb3788e4842f094c34d91a523323c0c42b885510c239e409387ab0f421efc212960b04ee4eec05c82168cd3194c28f866889d3312c0828a35119a13a45db8c27097230e451c911914121c04153806d0616147c96b8e0d0ade15cc0518eae89d3308c5b686a1176e094c36188570f564dc44868c2709d230e251acbb7059e28e2517c65303724c1a274d21d0d7a215c3f688cb0a1e13a42c98eec919b0414466490d946a30da466cc4b119a4e5c42b87ab16da2edc61c890d1471222e4458ba1145d236646c8c428f0f1e1c5174ba18a2e144460f4b058cbe19840534a3b8d2a4f72518cd7d19b924560868864905f20744178628919b24544668ba0840f081c10580c10499209e345868f2da91e1e51d84bf1461174634f93a2858b05ac7218239104e1e1c162401d803a1742519c01d1ca5267600e899c94370074b8a49e1803a5c3a4dfc01d13c126e600e971c9363007490449ad803a494a4ccc01d2bd5264e00e965293230074b2b498b803a36aa4bbc01d2a1525d600e951a92e70074a84496f803a4b224b5c01d1c3925a600e8e7092cf0074b224963803a551a4aac01d217d251e00e894692a70074626494d803a503a4a2c01d2995250e00e8d4a92830074aa14457803a115a49ec01d2a8124e600e923492630074a5547fb803a1fea491c01d21111dbe00e876e921f00749844905803a35221ebc01d07ad240600e91cc91f300748de48f3803a4702053c01d014d114600e8450804f007401348ed803a4672473c43b1bdd239631f8c4891bf23cc50d82d5160923663218b1a919b0b2c1678a1a916f08643eb48b582161412458c25b2cc5227635093f29127161cab9488b8a1e28ca08ac521229e493c3f5811529650ac6a68925a84f30b2c12986a12b1641ec15882788f93074ca3f93548eab15b415f95cc8adb19241f293490c6e161c6904565a3fe1a2c28d83e526924d1c282455b803a5c3cade802688f31a4421dc01d0ea90bfe324923e813f00b40599450813b19348f0409b857e0442025c48d2ded0076025801d0552012c00e923d0aca4a2447c408d82f2193c4c8406d854e4802022c64d0ea1007600e88d8808743dc83185bb22210106377830a806b1c04185401d803a254c01a801d127222744454035803a264c01a89992cd224e442b8513007f117ca754035803a566c00e804b008a010c0208035128200fc48082a11c6e4a8c914403f932625048cc88550f42215c3f689390a2611dc22e867925461a8401a8045008212dc35a8945030609da00ec8b109b212e400e855b00da00fc8e9406d9162156c2b68993256a25a201fc51b12d5007602582a708f2156c3e488cd003a156c45a88b10136156c04f85451326010c01f88df0356069c036895707763fc2036c09b0ab6027c025854513260dc404e808d008601049d582ff1c66092c1478de903ca05e40858f1500da0eec30885b1112610ec78f854f1eb5224e04d810b1df6224a21dc04521ae3efc210843a80db012c1788045008200fc1528f61075e01b200ec04b003a027404688b70de5237e0218fed0166011482e80411e6a00fc4ba959320ca0eec1d789770842419c82d85f91b65233604f809b008615148fd826d02161a3c281896b20ca068c82148b78616080c12548b5933258aa23cc7c90ab6027c04d85450f9222c4077945308f225ca458c04b008200fcaf947c980960a9c3e44893916e39e444948a3859e48da44fc64b0c690606129818104ed156e2ad889d854e012a447c2cf2bfd15962708564910b033427381068e3344c483785b922451b3632586f284fb18441e4404b80960a7413e86cc87b30f647b647138d424e8a13ec27d12c515b627184d912ed10c6169871884fb09f4487804b126222c416984310a2e09ac2b684bf270e23522b6c973008a010472289370a3e15b48dd8e032bfa18f49f4443192620b4c218427d84fa26fa2efc7b705e510c625c84df2332)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x39c76d85170c5f319c2ff8aba8503137c00d85ef054e01b401a8221050203cc13c80db08a2377a140c06d054e00d4110801b0bde3c149c98011050201541ae890104950a062f395b324d6367a13cce2f01e5039e78581851daa16c40c786bb0d2617bc6fb8b0916221b943df871d0f62039c1408eef0bfe18bc55d8279153118be1b0818715fe18bc48a4eef95b6555459f42818bde063c0c28361030e137c00d8eef04da05cc07089b081cf06141b086b509be17bc14080e7126e596499e92e70bd10a060c285ef05013bbe2f7818506c20a02588c3610d6a137c31e949108a6377c58880e10e5d2c2634d8eef16124fca777c1851dde114c7668eeb23a50ba65028a7513e228ac1748a189e17061484c8d549e0b006c2f78f049aab3b4c76a86a11e1235549f94f099e0e379c26485ff18cd3c1ea838cac9aab3b543508ed3030a063c2f7863d29223bbc6338cad1aaa132435a836109b22c448b1872f0a3e488c21e80e12b01355676a8eef195a319c8cd8c891aaa4662782c18706ba2502780c14105e93bbe2ff863f15c13bae28f8d9e9dbf1c042ba4edd88d214c4a0d43dd8a361944207840500ea0f744a189669db757bc5384ed993e22c54b5a8b3c9daf275c2fc8a729d97063c7658a889dab063c5cb85ff15112c2658485ff1d993b4e7698a490a2a318a769c5130a2e29aa767cb090bf23d1c6364ecd98ce12fc6444ecb8bf22e6a762d635014d3aae347868328325b7262fd1ef18bd3a766f4897105d9370e94e8dc29abf436c86c90df1f7e1d5c7784d0182123404282868f2ab93406084850698bf557494c4b7784ba30b2588c1870d1623b42f4817302b609b46af820a95ff036caae8e4493db4f9c68045ab93ba16ac51243c7abae0f1a0cac19513da0b3c57f4a27962227b41688a2696230b4c16a8b1094072d945bb8c2b14052e3e5c784c916ed24568fd825d12293136098810a96e742640c24acf959e2dcc28a89f898270b4c16889e91ba62792317c6b506c211a49ae810929f60b0c317950497435a3ca218c1290eb1a4c34d8874961f52f447648df85b637a244ec6b52b191566a428c4d18bd06160c285f681af035c2ac8e9d07123aaa2efd5451d120e1487a45ab85aa2c3a0c2c5ef030a585c2d58c270b56180c55d45ab913a16ac73688df17e22c6c51c8aaf2bfe08e42ef45ab830a16ac0bb857f003617bc72380268b57063c15385ab030922760c2818f0bde180c2658ec5113a2a845408a89263a145c4eb4b5795e60b345ab489d830a227428b85130a1e29ac530864d174122762f781850c063b1444e45ab8bde16ac00d826d2a6e061a764d57505dd3b1631e918f25792276301889d1d63275c16a8a809ce32bcc16a8a04913b132c301818f113a2a22736cc490c822c6a734c5170a26274256bc0a105b65482567c51726f12a5e56b8a9713aa0acc56745e59316179210bc2cb042d39860c383651281394e07783069c8f0d04b254e4380ea102a71ecabb0bf231b2702cdf90bf2381271ac193052138a655085f9182d388e1be922e9c43193c6e743c38686114cb538d59242e0f0a6f9c13b0ded2c2655d84bf158d0f5e183856f07ae15d2378c5ab16120ebc95e86f10dda16ac71c85751be615c2584d2bd0de21bb42d58e390aea15bc1cd8b089c3f17e45a14bb99772379eb858ad8977317e465984c918d9063e6f385f7031e0d0c5dc4e1d843e34b25dccde70bee063c2f78bb929f938168c88a80977317bc0c7964b0b062ee26fcccc30c822d0a2fbc5f7155e17e462345f78c0617dc56f4df39c9e2c22078c4cd01e1379e0c7857f003617bc326964b257a0d0447c4de3a5fa5a426efc4d1297137169b59072977b2c2c16a8a209773006c47c4af59772130c5de4ac3a66e29024f5d1f31585277616882d313d514d64ee8535059e0b5457a4dc3a906325a0b1c1630c6d36ae92e80f29b4f023ca664a0f85a6283a6cad58710f1357e075962e85330a641484d01aa1a317a67bc2e105c6029a5f2c5450266141a5bec51b13c21402436c5e70bca10d4abd453585a6277224ac68b0942178a249c68b094a2df2149c139014d063e35d818f2bf506561668be4831f06540c786bb0a6906560c786bb020a0d8435c85ef01ba136439791cf126e11a42f18e152c35063e35d95fb1abe1aec0828d470d760a4c6fb85ff158e04146af8abb0bfe275c14e825b09be1adc00d85ef0a2e124c54c86db23f6413c4c58495032a1e540c784510799125635b829516fa033c1a38494892717fc4eb829d04b6006c2f782af0a3a124c0c9886d15a214a468e486d8a3a51f4013449388be12fc35b8291052a21b406780d915a2124c28f8cf690db119c35b8d010a521a344364d5f852617fc56c8ac72d3e2aea6abc26105ae424c9da4d5590ae35463f6873490db1a6c35b8b7d0bca0d1c3298491271610fa149c6bb2bf61aec149886d0a6b041406e801b0bde1cbc1b0868b239e2df429b8535032a029c22880552b01352e19e840494130b3c504486d991229c463384bf10d9352611c93ba9a8f1c043854d3f85ae0c1a69ec5190aea15bc29984509a770b740ca8891060534de2888f829a3b0b4c5044d018a52119c14a80cf092533de6d382eb0a0608bc34585e499a3145c2878a5a91231adc11082231d89205632991a6852732b466886bb0036) (q (ReplayFast.packedGroup 6 0x9b492f80eb01de06e40ad81cb0c52374420f83cf080a114c22b8d6924220484868907f016a3b023c5cf5b01ce1e2c4f4863f29de32224f4c6a10d7e215c615803f14a91e2e3508e7f0de24e8a311c0e71eb6188c4f48a410f16144c28b86a10d7e21843df8f2d1cd11e2e31180e713d21a8435f88610f7e21548d188570d262ad43c58f0d26cd29060738f5b0c4627a43508a41274619044f88f7129352c76300847d12aa41f255acb21270a2c72520cc131eb527a632686a10d7e21843df88570fda1eac0bc8dd502ca59245e188d5179905960bc93d90c9a09744c889550682009c0e7874d0416059406095d88c47188c0738a410dc61b7c2ac8ab51cd2145c289950113d12ad659c8f23156a54045904b39939654044f14a418d42039c35f8855234629044ee8b392745290635086bf10ae18fc9af871305a63c4401f89e48c47039c3288a410c461a8435f88610f7e215c3d585592c924fb4507c1671ba9188e35080e70d7e21548d18857141e24549d18bbf0c462f245288f7318f9188e22f8bdb0d421a4c3114bbf977e5ac47b98a42941f1a8435f88570c7e1c4c708803f141d290632886a101ce1afc43087bf0c022904371850b0ab229642cb93ed065a059c92f81cb039e009c4f083e1280a36946808501018624e48ed4a4181ce29027bac6e116e1290635086bf10ae1fb452088d519121a8435f88570c7e30ac52a4a418d421afc42a91a31cfe1c4c169878a947b1a3412f85ad11a70d04013462391a6188cb3d478b94824e1451e46279bba189c6e882190f153dce0a0953a96731904596938516713dc60a0940a94cb325c2888a6497b74e145ed44c598a613146134f6f8c9a137c84c83432d4e114caac95d726c60f12735ce871d2218947354f6da81a36341064f5b81ce3d6a7b5c50f144128ae7b58a2a9eb71a8435f88570fda3d6c5154f6b9e322fec42095fe9eb72fec28b8f5b18053da60bc93d9287609b419f89409a7b116469e95109ecb15ec40f879b08820944a704f5f865a26427adc8d517f520a60c188289eb309940e78f57a6560b227a8c34112811fee72388f90ff516be32685eb0b5d3d3e16889e89e9b2b84aaa8b449e9719d49bf4f498c9a0d04a024f478c8246d27a2c94104d93d0e4ca8dd711653d0611c8b2e9e7f060c9f54f3b8c8230aa796d55513d13c9e93a815b1bd13c960d390a69e4714544754f2194b23c7638196aa9e37198c8884f198c822c525d6c6a1175938167028a729e2f0de47474f1588ba09c2788c2d305a2278a4fac2d3059627d24edc2d305a2276a786c6412c79077e05581de9123087c44841c78d76071a24ac6b509293c2e16591ac976702f45d94db1816636c23fdce470ff52276305889c92071b5c481409b8262026a142c53705093c2628d947c9c8f160c7234f078d263cb21dbc2bb076d3bbe1438e2e9dbb1a949d34edb857e58924ccc6b513313b5e01b92d88e1300dc38442f78a2a0bda05ac0b52cb51f4e21c87d29adf08546b741df8062077a33dc6950cf53b3e11896649ac7049c6b1475782561d5a765c13924813ac689380269c7b146c6e44e2984b656d2412c63f104926469ec899092cf449c4b34e1fa1de43ec1b9910895872b0c26484c314792e9616a8b24943f287c16a82cd142d287e58082cf13dd283e50f8a0f17492ba64fb82d515d135565868a2296972d2c16789f69753288c1678ba8974b287c5d24b07960e0b5450e4b139aaa2c4c16a8a289aab0b4416989ee96131ad43468b09128103c635d80f0975b1af443087bf10aa4c945b98335065e094c12a8257175a247c38691a51e060bcc32b968d0eb12dce349857b264a11c43884b71982a319c6158a7096130d942f648ed8db24e6c23489768a1b318428a8a468503143428a8a5a830b061428b850f13f906165b8851113f1039e140818501ce17bc153808c81cf039c4768b0905aa3b5a476cb730501061614080e7030a17bcb0b8e2905a63b5a0c2c28101ce061484c8e2905a22c22378ca4905a62fea140c6bb2bf61bc4476818f05020612476c8ed01cd2eae54c85ff17bd1bc676a86bb2bf61bc42ff80e7030a006c47682a71e0e3b6c758862f059e2a645bb91df0e3a2b4257fca7505aa2d12476c6bb1bee0b4c76d46f181ce2bfc5ef8a7104ba1b6c371818f003617bc16a82d3167e30541538f090c5e2ddc8cc88ed10ae25dc3f688d50de12bfe1678a70942b299416a8b38922b245450a82d3175528965128a19059a27c2512c2cf05aa2c0a48ac2cb059e289238ec58906ba0cf42369606845b134476e40e781ce3b54073818521323b2a073c0e7045a3554afe822d81ce3c2c349871d1dae039c57f85151032215c3508bb90d81039e0738ed501ce06140c78ecb045a387a073ceef1d9e11fc34d86bb01ce57ec073871d1c7a38a476b85170d26245440c88570dca1efc42887a1234644a417991a91be604fc09e81a9046e195432b938f04ea26bc12b8d269ddf351c0c24ecf9c3e1aec07395fa9c3f1a6c349871d01ce3b3c76b8e3d0d82145c9d04e058caa46926efc13925ad2c464db8ddd134923b6012832311d92c2670f8a8095ff2b642fc8cb2922b2b842fc8cc28e3b06142f790991c0a05e4a7e46f1958e17fc64440e7830a4264073422d8bde1ad4a5b889d045a065c0a986f081cf063c0c28f0b0502) (ReplayFast.packedGroup 6 0xba4328869b0c3d03ae04480eb08ae2e045ba929f20f5115e07396c281d70224075823b96c60b4c50040eb8dc200fc04480e70af609c4174825d0d364c948db9413065a059c0e3826d08a6137c07583c50ae65aa41908c5e807f0224567803e81df4f640bc943b1ea209b201fc08901ce1aec01f80ef039e115c5b49099171e1a749d186410475115e04480e7007e03bc0e7949d11d503be35d8991065a0d0c5b486c310ae1fb423e8b7a807f00fc04480e708ae5b0c0774457807e022407386c311d6218431f87bf16c62e347808a00807f022407381cf007e0ba42648b6105a627fa01fc6bb0d86215c1748855234600fc138845705a653ac2308f1d13f9115e12e86010db653ac22e8977294a2d9201fc6c310ae0ba422b82d3007e27ea22bc03f16b90cd6a4e93a285d32d6c16989f884e327d45a5423b93662bc20e7c9db15d103bea228b74816b1434289851714d1022604480b50d42039c07786bf10c21efc7a64089816a1a840738651011205e40b28991065a0d0c0e786bf10ae21843d587ed0f7e375450b8bc1176a145c265847c839f039c5148bf917de145c265946f0509022605a80ef14ea32f416986a101ce1afc43087bf10aa1e848d189b715c226d48d4924b2b820bcc212813f027a08dc04441b780ce018c9ed411781ce3bb2044c0890e86480c3d9865d243e20a40c18257060209d2077cc19016b02d40db80ef039e045c11d85490d42039c35f88610f7e21548d188570fda11fc42089e90a2e30ac32088fb11ee0bcc2b491a92496196405c813d29b2195c84c94e916361184265847684771a843c5411781de1a8407386bf10c21efc08b86411db1073e35081b701ce1afc42b80ef292208ec61581cf0f5621045b882e90e26279422b423b81de524407386a10d7e215c5b88b272a022aea0e7c6a101ce03bca4881179da6165a077c6a1036e039c35f88610f7e215c3f687ab016a1aec328811702ca4f640bc8dd512aa1fec4c8832d06820d0c4a0826d0c2e03bc07186b5039e24341738bc317764d6c4ba41cfac922ebc1428bc2822f02d435081b701ce1afc42a91a310ae1eac0e781170c7e09c45ef41178d421afc42a8651066a465c08b851d10ae30ac9d18b7116e6279412882531c0a23b45dd41178d421afc43087bf10ae1eac08b823a866b1a8435f88610f7e215c3d5881f066a08ec8cb87130c7e3ad475d8bdf09923dca11dce111cfe1c4a08bcbc31492552c08b95c0839f194405a86a1036e039c35f88610f7e21548d1885710621fb423f81cf0ab2152426a861f1eea2dc475d8b1113422b6c17985692352492c32c823b027a195c28f94e90ae6114c31181c68c3f147426a825d0db6039c35f8857103e4c942209413065a059c0e391fb08a6038c0758573080a59641e28531094e41da2acc6a10d7e21843df86bb0ab2187c79093a28c3f3ad47808eba8ab3180435086bf10ae207c35d86e10e062dc4b5593250882504c1968167038e47ec26c80e301d63d6401389b106b609f20e7c651016a1a840db80e70d7e21843df88571062207c73f8a4905a62dc412e86010db611040b3925f0372073c3148027121e406a138c27123190cd62ac9649141e1102138c61f235106de0db80e70d421afc5158856836f02d435080e70d7606dc9ec81650ff625544c8832d068225041a183350a3a185c17386bf0d6a23b442b89750fda11745fd827108f6132c44543358d421aec5fb8beb0d7a215c3f68bfb050b3d7c23e427b8a2e3daa0dbc0b511aa039c60a86a10d7e21543d0885d0f0a215c418881f0ca22fec28e81e50d2615eca0993250882071c1968335065e059c2298405050a0f3c6e881b90e9a08c413d879b2cf6095c0db862684f7079433c846108ca09ec6068627206e0abc08548d581ce2fec35086bb17ee1c0cb558c0d08c24dfc2648c0e8f0f063430f960a8c47132c8a7447392ee185a05ac6a101ce1aec7ad86bf10ae21843d587bf016a466c23986231ede131425f84cb0f0e3cec58c46238c9a05e46ea8165178612fc5e644739eb602d48cd86a101ce1afc42b84730c46235425f89e514a23cec59649e58c7e54b246ac0b5098a039c350919b0d7e21548d184530de34f7c6cf447388e618fc76644738d421afc42b86f12746235425f8c2b08e64c9452848d59d9a194425c86a10d7e21843df8857106215ec99291b7065a059c92f81b91ba20f3cb54845309891bc616986f1097e2952311c2d305a23c4425f89e4816b3d6c07380b50c46235428b86a10d7e21843df89e993e255544eb48d5816a1a847ad878b81ce1afc43087bf164e555455d4623816a1a8407386bf10ae1fb431186412962235459746238d42165e42093a288e302ec221445784ba039c35d86930b2e504c1968471038e3d9426f845301d65aa41e68573078a18441ae8c5e816b1a847ad80e70d7e21843df88570f5602d40bc864f1baa188c0b284570a2e286222bc6a10d7e215c3d5864f10c21efc0bc84568c471a8407386bf10ae1eac32788610f7e05e46ea87ed0c4605945e146238c9e05e446a8b1d179902d631186a11eb6039c35f885710621e2c37186df0a1627a45b88ddd016a2eb24f4c6510d421afc43087bf10ae1eac5b893ed016a059c22bcdd5178502d6b4b825d0c02194435f88610f7e215c418859727da377419681670066))) (q (ReplayFast.packedGroup 6 0x26e420346578c3205e469680a5044201b4b714629929a0c6c0bb83448bbf0884a5d80c925ae092c42296ab0219171e37f93ae8b7b08bc76444af8dfe12bc92d8278895f184c0bb81790442092c0458027011e34b49d5859f0b4a1bfc36384af255609a43488327080d15f65528aa686ab02cc0a440d781ae0d52182ca7d0609157617d888289ff1a2c3408b0e89ef522c20344c186fe45f2239c47309820e5c1c48e8289833a3c1c590ee86ef177c1bb4491a8ae276ca348e8887e7123487e43779d1e44241bf90fa854b537427f41f19cb2092a0f1c62921d505f60be82b1054a312c03682a7006a08841bb82b114f23254639845f097a145c3528dbd121a11dc3f887eb10461d4c99f87f703c607c46604377ab6649ac2b942a582fa12e4158806d054e00d43808c4b14f2270c64a8c7308be145c07684770e821fc43f588230ea620ac8d1933f0fee1a9415281e3198207c4329957512d256cc37d85710a52146465541f193861c04153803500da1a94639845f044208c41288b4903e22e7c1bb9389068e2fa4248825d23f6219456b851f2c1a14b42b841f1ab6e34fc0b381f117d10dde5a482a7173e4e245f4825d23f6219456b8f272c1a179c2d18dce84a30a9c07741e38662078c2cd82512cf10a9664a86a518965a4c3318cc51d2216f41a5839105490ac61538035234213848eb888a82fb0a9c0be84e5183a36ec6328c4b197229e464a8c730a4a1a9418a910d1b4e476c88282b119821e14077886905aa2d22158c45f104a0cc471141e38af64f0a0bec2a702fa48e433181e3209254e488842a5a1e2547487e41e382fa48e433182a70dfe5a049d7923923d2078c613904b0aba44420f1c2a703c6195c2d2861283c7131c2608c5282fb1bfc15384b903c656dc12d86b31216059c07680e50bde0c2c3a08295046205f49b485c72d2a1a4439d845d04064a9428582a5187a318c4558cac854b142c3898975036a1e0440f87ed08820ac463341e389720a9c0f182a5274a18242f789b314710a960f18a6b0dfe394c0f186ff054e0a9436d860104ba47ec16d80ed01ca13dc18542a589720a9216cd6e306150a9652a85250af9078e62b82a7054a4e9430486af0dfe0b6415281e3054e4e9435786ff189a0ddc4e58ddb01da0c2c3a092d7012a262c4f28ccb0ba6598c41383b70a120fcc27fcc830a5254ba0f1cc57054e4e9430486af0dfe078c16cc6db0c0209748fd82db05b2348c4c5830b0d224eac4228dcb021a13fc23689011a5a101a0f1c9cb1bb60ddc1538c4d0d5e1bfc076830b0e82088496b8095131627946658367064614240f189b493cb17b4b0e93990d1e09b24dad4dd07e50a9633182a5209227944da8c5693cb1bfc1539383222e1a0c9c980ed01ca0c2c8068e911ec64eac9cc80b3024a3bfc8348149005206ac9a749b5854a198c37f82a713ca180412e91fb05b60c2c42289b502192796153904913960db487e8cb319060d2c61e42a58dfe0a9c15286db0c0209748fd80ed01ca394c18582db09ef21146e5810d136a13dc389cc31256a309a27bd3830d021bfc185866313ca13dc665896d254a0fbc38949e59c1e585497494230bbd26d6363861302ee167c50d42a5936a1bfc15389e50d061b1c9c980ed01ca394c1858c4d13965b8c9d5836d054a3bec2ef85251861279637f82a70d9e184c37f82a701de4b2a4edd46506e63a0a4e5c0a5267526d662b837782720ddc6c1457d940a28e452a8a7314322924129845f0afa1a5c67649b394e229545248ed31b3125d655d8adb1b322b1a3c5c0ed0616062c5b543b998321e2c1dc8cc7097248f44ba8cb5192212ec6374975854e48ec341968124b20ab491e803500da222c1108055077e38cc38b8d9f09ea04e466f43b98772331a486d6931e352356638851723d9187e356942e87730a9c37f923d055a138ca4a925b2cfe198c71f911120c6086c01d861f006a01b4445900704424eac717805507721c941258ef91eba43ac88281e5006204946d6478b98321e2c66384b9054e1bfc91e9259275e222c414c829185e309425d8c3a91170a9c13c806c905320a479884bd190120a67708c608f17188c663478581de5282311d23d054e188c8f484e10ab11c4e2ef82a48cb330bc61292b51875188e91e86ff054e188c91c96810c2616949d78c490caf43ac81087252c0218a6745837921ed188e270861fa47a156665a850d99224ad463744af854e56dc12d817701ca394caa7829488e74424744839121d103c688c80f0866b1ae426a80dd121903c60788c2685d331742888a4884cf273c28789ca847728742888bf481d7334462c851114850226980898b12c500fe0448b9d0112039c01f80eb0476135413386df0a160ba40c286d90a62362c23483e1095e0f3c19a857f0d6a570a19ac69b20f220c49f28a0285f311ac2398e4685d303ac01f90990d36114c04480e71b3e147c35f8855234651645cd4267811208ec07580e7066a0be435d93d901de059413382e70ff6264430b832d0e8a25dc5bd82e91e290cd6075808901ce0d0c34d8991039e0cd2174cb7b09962db211dc089047603ac04480e705d20be60e7949d1dd90ba634d86bf1322215c19687ed140a2dec17c8b8281d70224075823b96f6145c50240eb8112039c075929f1dd903ae044823b011200fc07581cf04e2) (q (ReplayFast.packedGroup 6 0x4cd432581730486091419387f18c6a472c938858d23f10c9e325863504d21b5c12383270cbe36040448e5903ce13a23c2c6230546012c3c0c90309c918d631a863700d210ea35ec6b729310fa606b84e88547012c1549383274a0a8c33f86ff0552315c32b92cb13964cd432583e88caf0aa437f830a8c47012c36b82a70c460c2c8b686ff0c32185c3c0817702f20b744dc81db1a35188e153804b0dae4cd431186570c32185c68d817702f226e418d4657854e315c91c84ae8c474cd4153804b0dae188c30c861709ca346c0bb81790e0226e49654623a66a0a9c02586d70dfe315c36384af04d2161c3048691064e220c96543278b0e192c1238901064e18e22f3d14b22820e5c75145df855259349c145bd95aa27ac55b45a1a07e0dfc8204559ac021e14749440ba3ea1a444d6858302f510062d2865887af02b49564283a0663b940f5905084832a5c54341ff83fe069c73541ffa102090485b409da15642a41bc8e74809702740258283040607fc6634283854e02744ba809d04061864a0682a7275e1c942d185a52c3d080e15385c684030234181409d813a08041418202833f067c30c4283854e1c0401a806d1116088416f824b0116024c70683d70a32151a101c04b0ab10806153809d00960a0c10195b71116094430c820103890ee613c83068407080c04e8283009605e410086190f3a1c1c33182010c3202d441491832d261a6c35e88570fda3124413832d08fa31ba101c09d054e0a0c025817904021864079817303ca0ee444582791e721e049ce80952756080c9cc8901081622421dcc5b1013a012c100861904d21e7417886b713721fc469184012a4e0ee2200cec1205e457c8b8926522950a0e153968123d248e40bc8612813b12e402582a7013a56dc9c991fb04be195c14186212a6e10043419383030e066c0d28ae313aa2ae45438ac501ce1a84ac74401813a4e4c15391fb2b6e0a0c31086572a6e1a0c344862309ca185c38085bc8507195c04e8283013a4e4c34696130bcd0a0e9c9825f0d1a1a2415391fb0bbe10042d084e505064a9232bc2a7013a47ec32b95b70c461394433c7012595195e04e93930d1a4f842ef85e7813a4e4c34182a700964e0c2f345df8c46186204ec04b013a177c32b865902ee219c4a48e47004d219e04e82a70cae177c31184e5006a01b4110824b0126032469283768cb353fc1a246578bbe012c0bc86230bcf139410087010bcd188e25c804b0c45177e04e804b05e21694af383b8813b0a9c25c804b013a177c35d80e709ca00d403682210cae092c0648473146e30bc61285172ccd195e2ef86bb09ca1c0404e80e70bcd177e25c804b0cae177c53b8c9318e252845a3845f05aa23522efc09d054e012c37f84e112164e949c186831ca60c2c110824b0bbe1964049836d01ad195e0258cc7013a0a9c02586ff09c2242c9c186831ca60c2c9d585df0cb234e406b409d854e219c35d95e709ca00d49d586570139220e153825b0e76039414a45bd854e394c185822105de16f44f280951315219e02582f10771209e8a58ec115520e2cb00917688034f843278dcf05071004abb417d8b9e598a046c9cb297649dc22d404b82fa023402581ff854e039c35d91d7006a0712025c08d054e25d40be95e7011a0a9c35d91d70022169438a872502f205dc01a940d275e185c048808f0126379460e84e522da1b9c455854505de097406f88271dd23d748868ef921ee441402590ea811b02340be86bb033e05f4153808d1ada07fc0e382a71ada1aec1418781854e00d48b684e504f10a0e153826d0d1235b407386bb038a1c040368751236608846cb809301924054755836d06ed07fe046817d0d76579c0cfc2a7110502360be81ff011a0a0c073879d008a067a37dc6fb0ae5067e153819e850702340ff8179054e05f435d831b050600d4036865704423b7c2b9824b0df71464a88431b84f21e04181428383fe05dc0be86bb0c2e0a9c0468269183a31e441380f30b3e039c35b831b05064d0a18dc617183a31e42d286570df502360ff8179054e05f435d84e5006a01b4110824b243209a40648867011a039c04787012596337c97e9463021a13f4707408d83fe05e4153817d0d76139403680350442092c045886711f20324049921902ee039c046866306da26d418d8e0e936b198c06b904b222d219e0ff8179054e05f435d84e5006a4eac0368221049603242d185a523c1178e153910e83ff05f407395e70f3a0a9c2f180f3136a00d4036888b04420a34433817b049600948fa80c903fe3b7a4dac2a70bc605f4af3819f81ce1aec0cf4891983a3c3c76093c71369178e0be95e7054e039c35d84b909ca00d40368221112205ec125873b004a03244ed834506d6035c2f148918d761394433c70101ce579c2f3c79d2365178e825926882fb0bc40be408d8116009c4aa86b7011a4bf42f186e92ad5023604686b711221fc412592fd10cd102e18d83190816378c2f349e983f2529a4edc17b049600940ac809325fa31524dacc1d09ca452c7878ec12b06577c8bb82fb136710a4b7149759ada25a68fd8715121b024404780c505de45b2455c25b25fe038471b488384da097c8fd8d6d0b5e03bc1a08621004d209e2e788259afa47e4b3147f184b622c46be91f88f0b173c6be4781a58e3ce237dd3ab02ee) (ReplayFast.packedGroup 6 0x1b5c17887d9060e195c05681131bb6051c6648765084622da0ffc2a7033e1a24136804b0082225c0ff808d82f202320ffc2a7033e1a2413680410e020ac41828307258e4aaa0cfc19f00820a9c02584d52b91067e020870700820a9c01a81ff064e0104153804b04d2067c110824b011e032410088f309aa03cc70684ab08150806926870109aa171466f41ff80821c048d982a723f6219c020419f80da010615387410081023630c85e28083012c91e808d2b6e01040bc81730ca2012c35c825b1a46067c0ff955e833f018c0cf8c2883ff096ca7a8026834735143ab404180960234adb80412abd067e034808b01323abc2034041811a096cadb82a70096067c326874718524dcc020419f84b656dc025873b02f61864a14849304c5061e0ff93cc811b0234153819f030e068c94584290a8209020d1c2452516068c100831911f233a2100c2a70401091694581a3054e012c136825f2a6e009c1b1820104830b6422d86ed0dde030c2064201808213da0c3c19f030e068e03380630c0218849fd8772833f02344d98201030e4a2c0cf93ab0346101a100c06300d21804310840727b233a20d1c31919d20da40bc94a8833f185c94582a7009647ec13687810d1e1a3412f95371c7a1fec01381050bd60d8cb7184070c7652bc6ad8ae504821b0c31185b910ad061e04682a700960d940c38269131625dc67584a501e5061e1538f4481af169430a408d833e061c30b87fb0782067c0c38e3f0c2e0a9c082808d0d3208041a289010b42035c17d84b9048a255c18583030dda4c3cb1d81a315ca1b0c42a91a31be50916a5496e2840319fc0828e3f02ce185c15394ff048a255c2f5827304021aac57283290d86215c40f8ae108822b6a194c4cb2c6d09ce30b8e3f054e09144ab83770bd50916a7f8651009619fc34082a704d2185c0828243048a07e4413927104e652ecb71942312de36a41958a59021a0cb442283292226383c65b91330d86215c3f6847d17822de49d98c6a8653383c1204273a9fe07e412282432756194433f8269054e0ca4314817104e64cac42243298096558406b940507b62f2c46f84e8811b0a9c1e08269033e061c30b8e3f0096348c1948027135a240423483e912ae17ac06b94bb060604340ab808c87d34eaca5496e3080e41dc8e5864903450ca6691846b282a53fc25b83e906161bbc19496b31b490fa69d59423080d0f060cf81870c2e0a9c02591fb04da1a3c34188bf0ff612dc4a08f0907820c0c09c89cb0a850f0627481050c2e0694a1192c512b604ec8b384c11d8d067e011808b0132180431093d91cb218641a283e8830f012c35a82a7030e1e440bb815902a60f020c3c26d033e061a3c8c2690d7913de20286ed0ca213dc18547738c021dcc310478b84d235f2194d1f5081625ac34889ad0ca20ca420247738ca230a225bc773096d1e163008b768f0309b40d2825f19ad1dce07284ac8bdb1ad44c585ec8caf048c092879f26ee1f3a2f1c1050f3917162ba85730a6e58322aec5c519d50e3632b85e307320e341c98ea085f72aa417d8d710ab91d5e36b86bc8bd333ac2f4474782ee1af20a8c1510f211af648780268d5737bc35597011a05195e2f1863b8c760e3c1c38ebc8c773a9c1ca91448c4718fc56d45eb838e2ac22f3c42908b5178e2f385e307120e2c76045e39d720e448bb45b993ae1a4c56895bb153116860e38c4a8afb332c99c8e6287af056cae595a686370c6c72b43278c021882158d3ab061509ce1bb84e88407412c62441e38dfe1d1a0e2c27303c5025604a85b70b7243f204ad05d0b6a41a203cc2a7275d012e04a804b054e07144ba8203054e503417893af23ae004438a86ef0e02022c0638da709ca307415181051ab205dc01383190ab60c9c1528078854745fc6428f0f21a245dc83f902f024e105c02d821300760f5a0e2c09504060a9c02586190c2e191c0e295b70bd647ec48691d4838b012c2579641012a080c15393af0e2a1c940bb85a50dde1c046d384e5183a156c193910521ee0dcc87541a38c6a019c3fd924c8317493431a40958546012c1538095031638e408289030389062e151819f012b0a8c9c9825f0d060a9c8fd95b700964e0c04a86131226234c759409585465a0437f8e530cae088415393930d064e0c12f868d23f6012c04a8ccb0b9618cc31d864b03b5025615196810dfe394c32b82212726097cadb9305054e47ec62682b10d061a34347804b0dae17b40c5865f1b060bbc965809503ca192c01383e30c721424a5785a10afa23348218e8d034641922d0d39304be56dc729930501ca0a9c3c585a11c5a3a1c7038e8d1c36188c74445a181660c6c2d092510ee6350218dd05d06fe4182151c2a30c020c6c3fd85e28c47033408987568bc70a8c300804b054e10ec12e963f11be0b249a4810c86370a9c18d44af9996172c731431b80961b5c15185e302ee167c25786170c02009c35e81790c460c6a35ec25d211e1adc4ce93b48c47012c3c084af8bc6182462b84af0cad178e151825d00961b5c30c86130552161c357963f0d2237a446f82c919aa15940864327919a4432114c22903b50a8e15387850c460a8c0258327006a307435e81050bc50c9e3c286230546012c19386bdac821fea193d335064e0c6c39d817b004a163c35e8649261a209e9388634864f)))) (q (q (ReplayFast.packedGroup 6 0x18a43aa8a8ba692295c543c1d913c11d56345858d0b1e1d547584151a72e21543d088570f561a6c0c6960b04a64ecc0a8827695072cf428a89f094fb0acc54c4a77a72e21548d1869b17165b445c94a69a72e215ca338af294cb2bec52cca4511a5295e12791ff0ca63a5a517d39710ae1eac0c68a2f2c1529460e995a50cc23a72525cd55161a3d3a522c2a72c7d290e5d28a46948358fc469481da5c24d0440e4a37879e4ee2515c18f1dd927fe13289fe943b468c3d08edc942f05042b44a0f8ca61ec444091a888b3135425a845901b6029a2e8c5d11655280e0dc918a90eb1a4c89491bf027a04fc43a91bb042a10949fc49ff8b1e5a1a4fdc25b1e09278e32389e2821f097408741ff8b1a07fa4cec68f1339027e01b809e93eb0b3cb6649eb81162df22afd37d0abd279609596ba936b02ec74a455b936a156a3aac7550ac9278e0529704821f019408746718d2612fc33849dbaaba15124ead50318a1272e1538034938b54a459f49b580ca01a428249b381623c4a4bac6532b391e9e05287a692d34b7c9da936b12d125be9b98d3d049525a6845828e8323064441348b587ca093c28d93552d1610e405188b491bf074c62048cba78e34422e4c21b1b5916be81e90590342429a1ebc3e5049e5a2c70c842d2db5094615a93d904a225549f04251856a094415a95e5007e38e42c088cb07ae4f6435d85af0dae584c9ec96d9004e253467185c91cc5232e35d88de856b579415a431d83265a64a148bf301b246e215ac967056a09749c9825d0db61aec01f85811d6638e41eb9687129a009c4918e63063a170c30b42b58c9a0ad40208343054e4a0215ac03f1d660d0c19685810a6a25249cb885710aa21843d587ed23461efc15a896912de232c2658b59169a352457548cba72e21843df896f10ae1fb401f858111960634329824f16be2bbc6a48b5092df2d6c5768d49169d25a629a803f0b023acc196834312924e5c42b87ab0fda21548d182b50c9a25a44b784cb031a194c983824f0372582c83a8bb092df14d401f858112d24e5c43087bf10ae1fb43d588cb031a194c983824f0372582c57d9555174d25a69cb88610f7e215c3d5803f031a194c98381b92c162e8c61f8af6856b1a6c01f86f70ca64c1c12781b912de582c15a8969138925be5468a8b1522132c465496981fa2a0a4b3d641064e00fa4a4c5ef1c72039a492d563207911e636b84789227074462048f191e22b92487c14115a9188e3118ae08333057c4aa8097033103de0458097049a03da486d64111f23aca46fc64d11be16a2485c08f22491dce4b3833d0ee523fe169934a91e33cf460d48eba9f2555246fcf330c2d20be417844091ab521c2dc810c91a709747ab45afa13225041a085ae8bd723ac2f593a2918b1a8412993d6917f060c5e948b797ba0b3c53548ab978e0b3c52744af8c1612ba448c16b0545222e0cd8e3f2c31220e6458c6890cf24e42034829ada63aca133c2670a22145c55947f18b8a30149d1479f94da292c25d8a568f3b17bc6ac80e685030a0453247918ae232b23c0c1d31ead1dce32886011bd2259c4c781cb127250123a3ccc70c7e33020ddc1bb197d0c2e18580268d8700ac802430b93c20c2a0f0c43b03c2009a262c4c5097e132c61846b988725a2a174c2e90a2e143c53045e38bc6145c2888b1e8d5713b48c3869d88c2313a31dc5710c861324593462997be190c5814329aa960ca48c6462195ea12fc2648bc68bd71a743508b8e8bc7278c28789e68b8f13040a085708b8b2c543218c148a4f574429388c4865306e407a966e85f30be458b82f9065116e605081dd12e116d619692128b43379474e407980f22d222b8c643167913dea9e8f3889d3161cb6093330c7106ee5f081bb1681130632189f0896f35f48fc94d2856338ec1588ffe8927371c7a98fbf019a357a205c0a5254d0fa6235943487b7406c63743c18b6e16d483543818d0219fc19543638b1a07860f081fe86b31a9c37b96a310f50ca616989f2810755742b9407b80f60e04194914506f644ea03dc07b010645041be913686530e1c1ba915886170f9c195427b86420d64b45423b84f608ea114c6491ab608a4319430991fe06ec49243078dde1b42182cf11160d0bee32491e085f30b541688a2c85b31b5c67842b186f24002139c25d1282078413942a38d2a47da0b1c369284a4a2c052816284e71a340ff894084c72d2416a8a78848b3c2428d93ef004d090699a87f08403076c41341ff87c6356a0deca4505aa2c8a046c63d104e524203cc6431981012e5a48cc717d232e45cf88f118e50106020808d00961c0403c408d80821b9c03c404b854e0104025808d2b6e067e00895ce811b0104025819f0b8e023438a817701162434013825d05f1067e020804b05e2067c2e3940d020a186403c86ed0dde07fc8eb801102e61c5410483030116031c4868dcb004e097407080ed0b4206f498f8ce9054644241c390ee837b024c0478619020a12d40de94111c3d07fea0691d70419067e0209363011a1c549d780c70dda1bbc32c840e828f35f4259408d92d20106153804b0082225c0cf868904da02340ff82a7033e1a2413686eb0db21b5c36d80410e020ac4aab87cb060a2604a549373028e485c3a2805705be0b7470e83090ae1051e9ba801f2bc61c042a48bc5007a) (q (ReplayFast.packedGroup 6 0x125606e83610e5e473c23494411c2a12522f8c0112b91174636b86cc8b8f1b5c32597091b6d15c6937829481b30364079456d8d7218ca1eec3e3004d0cbe1f1833d0b1a532213dc35d04f50b664ad930703b2009a138c3df1285085e09c82ef044e08bc98341638c86224207bc0fd186900ce35d8591006600fc30d80f70be217fca8c8ed52bf637dc46b88db13ae0b4c0b18ad10a2221d432189c5042e2eac12e8a50842f085c68e82b30972147c56c81cf88a615ca0b1c2d30d761644afd85871daa0bf422a862f10f22eac28b856528ce271207bc6bb006600fc13880f704ba29442c38591272e215c42a91a3065e234c0ad81630e060b6428581cf07ba46a4925935f0ca6548c3bd8a4b0ae217421eed39710b21a6c3f88a4b28e62ef20b1c6bb006609c42c8803f01ee0974528832f11a6056c9cb88552346161c0b191a92496194c28f862724650cbe2c386491a8a2a2a138c033007e03dc2c38649272e215c42a880323460cbc2e38a770ada09c47088ba907ba0b3c5d3846112a515b69cb88570fda28bc552856c8b8f171c01986bb007e03dc2c38591031a380c329851f246658a40ad8627aa564f222e3c32f006600fc07b85870b2214d42e38a2f0c520ba477645c782c60cbe019803f01ee161cac2824e82bf09742b2878081ef00cc0af803f01ee0634329895b1e5e009a0afc033108200cc01f86bb02be1c0c16c850b039e0bfc34d85910fe217ac2e3962c839f00cc0e78a6882bf00cc197815f08a6189c12e84df0106043494c462782be114c34d86bf10aa468c378863a82bf0cbc019869b0d7e21548d1803f02be180446981d902c6165e8d4865312b6009a0b1c033039e189a0afc5910b2e1aec019869b0d7e21843df88552346184401f86490a6a0b9c1b181630c760bcc92591a921c258b489084210ca6049c05c815f20da066c4d788bb04d6411a31dc0330a6a0cbc313c18514d1165e19780330d3616442e2823b0b2d0cbe28e8033007e192419783d684e309c416982cb2ade523c509419ba24216ec836415f83364dac0af93068a4f468c17e44558652283c12743dd9442523c4fb432f9c061a2cb1c42fda35219a492540338d761644019801b0bfe039c481869b1daa275cafd8ad90b0e14546f386c110ae28d44e282c70eaa29f456842c78b0e15940b4cf092692074401340b5879e50ca019c63b016a4e5c42b881f0882059c0f282fd183e01049cb8857103e110434d9325006620c46ee863f10be205c34a8d471da62064adc88b7123e2a645e18aa9099205a419784e70a4e0b1c9bf42fd8c7602d4020869b264a0cb49cb885710ba19442bd882b0fda275c5028a491e7e29cc17e8a190db605443a88a612d9629aa17eca49272e215c34d869504a659ec462867108ba033c3978a54858f119438694e30c4d02d631d82c7064e0bf405a41518c020104328815107b90bf617e8cb518de477c65342fd80821944b5581512dda1dcc17e878482a3180412e8041089a11544a1898f1d8902d6163863b12ea0c9c38e81e5272e217c40b80b5196a31bc264852717ce0b3c0a88ae08e3b0c9c5c8871d1712477c5bc471d8b220c9c45582cf16aa4a7c12e8041054e4e4c3c281670e3a47c45cc4975858e29d2455cb91253e145477643ddadda0f7231dc2c7272e215c40f86950b22524431d88ab12ea11040b38327272e215c54195b9183e2c0a4cbc7c1020525d631d88ab058e1644a48939710ae25d41938b3b0a2a097434d8b2509924e4c0b38f4b236d25d650f95ff164922ae31d8591058e52449cb88570d360b54aff88ab28aa2aea455d39710ae164416394910c760b54aff86952c7a0c9c630463b93e20b1c53a869b28aa275a193cd4700810b1e9cb8857103e18ec3708975115618ec4f082cf12060c9c4cb8649058e351452b42c7915618ec4f082cf12060c9c4cb82c714af1d5455448ab8c7627841678903064e265c455868d0f022f72455c63b13c20b3c4818327132e1b8c324939710ae200c35d859114ae35143aa8bcf031a194c6db9629079e056ca9192af1155295e48182c717ba1d5612e875493c327844818327132e4e5c42a91a30d365b4453049e1920629aa4cbc3e50a364fbc2b289970d1637224cbd34914ae07444f04327920618ec9cb88590b220c9c4cb82d5059e2a9ca398a64954f240c52c8afc932f4e5c42c8a6b28e62982193c327120618ec370939710ae207c4cb82d5059e2cf44ba8a57049e11a43298ce515162be24cbc903272e215c40f8a6b12ea295c12784690ca6339452a49758aee1a34b3c859892a7583c4ba93b88eab074c6f6970125f2250a31dc9031da6240c324939710ae519c776863b14ee254c4cb8aa7155218043aa4aa9a72e215c3f68aa4954f4e5c42a87a123461a6c1298a2f291e09dc2c38ad103063292552cbd72d962f0a4cbc59109822cd41598a590c51254e3248b3d132e15b43aac1d31bd64be44a989428c7718ec3aa85650ada4e5c42b94670c362a9c552818d02a210947014aa5954a295c12784690ca633945e64aa795322a94517456d95b22a9c5ee456583a637ac2b68564954f28bc9d9858719651d565c98aa70eaa2a92553ca57049e11a43298ce517052a961f28a978d1638f231dc51b27de3bb49cb885728ce16445348571150218ec776861b272e217c40b852702a2) (ReplayFast.packedGroup 6 0xaa4b4d804083f3063c70141c991f209420d0c8f907c24c3a0a7c581269207642ad412b90aa468c930866912e90406359829f0d9e423492d40ff872a39ea02bd36f0925005e342801702f2584a00bc6eb0db21b5c36d864f03ca053c768801702ea07e42d281fd1866580c6d2840f0f320f3c90b8725199a4c4c56695e3152a1f2c664842300621e2411f40178db61b5c0a78ed126ea007c36c86890d0a19f4343864f03ca1ba41a183411eda578c3ef8849007603fc10687cb00ae00bc1f59149002e31d4664812b0b9103fe36d86d71da2212401d80670db207941fa807507f607ec3a28be318ea2a5420980bd0342084c0808cc919b224145e280ff19310406a468ad102022a620a7c6850db6193c0f2817904164bd43a683f507f636343a2805713022f8c3ef81c90cae210c39e814f0e724b443e78625043200e495946578cae1f62557c60f00812a1e34b91be93d30a6cadb815513d230cc18142d784f60b5c96f829b2b6e27a418143f3a22a0fcc7b146e98b5a1ba43484a77a1be435c24190dc9473097474e4a1984ba28622eed34d2bbd06c60d885dc943b120c1ba95b10fa21ff4267495186224c44a78806e929f442c748837f21f9252e4aa964a91cb11fc46cc4e70a7921d618c8d588ef7044c77e427ba5be098481a877b053609ecb1f477b8d6e1dec1508d568ef71dec1309035150e4b7a3bdc6b704c2161c36b86908e270b5c14d877a84f74b7c0ec86470b021b6c020829b2b6e2514491827a8df3136c53b45f98dfa467a293c6af293d0f7e71c864702ee39840d141c78ca625d2078ca3904ee312c0208bf105a6071c61e81410ad201045f881c7187a050413b8c4b05a6063c5b680f11e05071e13b8c4b155e01045f882d3129e252c0e3852701ce17e430d83df10e9149e0e38277189601045f882d31dda0f7e28b8c26838f09dc625895107be149c62181c711b223942c6c9750ca6256c61b452784ee312c557804117e24e5c43087bf159e555458d43df84ee312c34d8aaf00822fc416985ef031e039c08295330b022b3c58d82392892147472383df0ca631540ad95a684ef28e437c8c3d04ee310c34a895100822fc40a0852716da096c47f8c2711ca236465786d7186e30c42c683e88a4f1be461e81410a2a09dc6218695286e570489485230f6a23942938c388e1b0aac26d937b0dce5a0c12d870d29ea240237cc4e10dfa09dc15592150da21a8e35786128b5f0aac44b427784ee1acc15585af2cda136c91e949f17e22abc6238ad70d461be444087bf2aaa182c58d45af84ee46843898c3c84ef0aac5b685af176e094c02082e7158a30c413b87b5234628749c290dd09c230f213bcaaf00822fc42d782e7176e0aac9dd8d49046209da562caaf0b5e01041738b6d05561ac426d949f158a311a56bc51f0dde1bf461e85250a4630c461c86b109b611a4256928b0a0116be2d78b6c91231abc44848df8c9e160446f8eb28b5f1b6c35382ab12a2010412e91fb155e2fc451c8179184e0b4c28b88f912aa2c6c34b83e9047252fc6189449237e14a43298e6d16de30e213bcb1b02f2193c112888b0b5d03a635380e904ed2b56ad09384959f05e4128481d8caa18fc40e4ac58306222c82c4ac381ce3b8a55bc441156b059caf2430b86163052559cb3504722b42558c1d31a9d2aa60ba80268f3f2b0c3cf4aa78166014a552c03d00c2106c98d4a8b99c626b20b6c6ed2c3d05360a6816d034258ca541c4b3096a11a49054a7d8c12584a501cc1514e2050465649e39d0e22d674684eb1c59130e26192e487af146c32488b507ad19de906868d26a9129e33b8a030cdd113668d89e3266505be1a18eb30b024264326968b1a36024c226816f080d128625384a123e9254e42b88551006468c4a94a778d621b4a539c5cb267107c6051808f014235a41dd81f0815f02bcb724191a6d606446e24a6991f209a41f44a6582b6315252bc41310e12956087826c94a30dcc9154985a5ba4adc2468421130a0c02525c02d009a560c0598fee946b53548fa43d9964e08e45fd41b19ece0f620d7c1af1cee06c481d41b3958e3d0460141af835e06cc7244a2f814a343250fc6fd2365286616182211d39284e32691b0941f3bd470383791de528167168fc706fe3f0a4fbcef51c0e0dfc77b49e1806e00f474249c5884a108c87c49bb885a19aa387c4390e1d263e82e842120c925d60c7818c8be317c4ae74309861226ea4b4c17711a6251248fd1b927820822448c6090d9d0c2e56d8239167d09ee4aa85a702ee182c13d830b0fe2080444882dd22d9182e0bc8d6c84f7182caeb827b1c62398a46dd36b2a9e0b0a46bc2211ad1234e2c180268b0b193c2c281750b590f1e84c83c6918b19342c083d6878f114cb53864d06860f1c8f0486787c2219a45dc60f2c8d22dea618d5891573c6460c4891a61a0902433c46d280a146caad850090bf163461187808c77010431d9672892b17bcafd84950209205e29180f701fa19ca3f8c2d70ef725a435b8d568ee74964397c4e3008115c612d85711e511c7616982a28e1b59c4ae746f18c862a02227c6550dc220721efc64901260f7c22796da8d9b19546b546c19b2a50c235cc64923fe0f942b646718d2a4a5231dc0dd0e5e26c40c98e368c5f2c149834629867a07fc1f181fd039a219a313c6d919a5))) (q (ReplayFast.packedGroup 6 0x20ba10cc0d10026418405484428017004c8309065082e002c77280bf0182415c02a8e571fda004c83080d1015204b601b87e50fc24d346b180030099015606880131c264182005c01320c2419420b80d10152016c0058f35007204b49e8400b9fda016c009906120ca105c0688091043211fc17787c11ac600dc000800b1cae031482b805520be26cc1ea81e503da07a430d90331bca414202ac0371cae015466542ef81a2004c83080a902050866832812700b6004c830841701a202a49e880d1002600dc72b8055127624fc24f857281a3004c83080931aee0dc40689063072a0e1c1bd83931cae416c82e9067018a02fc18c8cfd20ae3b947f6836720d2154410a82ef20ca08640938cdd0732129401c8f3485df004c83080d120c60e5472b80c520ae0dec82e839320ce0e1c82d8cfd20d2085420c83711fda154405f8ee500b602a468b8f350072049418b423d8846417a10cc01320c20344831838720b60dec82e831905dd03461b8801320c2024c0458d7701a2086483383970712395c82d80c5017e0c646928e4f20ae3b947f68369093e125c832854f024e3cd401c8399042a084482c906920a217546c082bb12c608f21ccc01320c2105c02d80a9062d08f693c9058843303440098093047a172c0768218847b0344049808b1aee08f482d8d651a4a2c242ae42ef811e02440458931127a0bbc82c423d8026418411ac38b01da395a068c01301da0c6a057c631076e38242e1941e802702a46bb80c90186031c82b8ee51fda395c02d8029006e08f483480131ca20134688903306e20ef41cc93532aa602bc82e93f50c4a2634998905107d6084482f841b27a502be11e90690192415c0638e5701863b940098d1126a600a4054804d06e23944819808b1aee29cc2e58cd90c2e184c1928a68802708f483480c71cae3fb40618ee50192415c05480930122022c6bb87210e464d343e0933100260dc41de839920c608d483280af01a2416c1c890670b9633649458667061a417c30d841d07a903462a083191b0a33f42ed80d1092e26b2057ce57006e00a482e93f5131e0e14057906720a211342d285ed249908d672b80290b9241749fa838520ce111c038903303ca07a42d282348b930e6483183711c9e126482d8a730722419a1ccc38f07320e0c82d906719fa41721dec127024a17248328f3520c60e3c1c1905b2b524172009c723266208f483480c71cae030c77280c920ae0ef40094423822622347d543bd837e111c0f281e920663ab482840138e464cc40638e5701863b94064905720be004c82e80f1074a0e6c4ab905b1b0e268c22381e503d216448198235a49a4142009c01320c61c8495b823d20d256acaf084830b62416469090648287153483240138846004c82f81430cd1004e064905701863b947f680c71cae08f483485c908460e8c0728f350e461dc439092dd0052024c0458d770642332c66c920708fe125c4ab80d3002626b41de903282873fb411e90690b9202a4064905701863b940638e570e4e1dac3908037011e3aa4108905920a208d40a18113268a3eaa11ac0c920ae031c72b80c31dca08dc11a88ca8b93049c092906520b23cd424d88868847417439092dd047a41a4211841b131e417c2b0855b08fe126c79a840912da3eaa2adc88720b1108e39092b720b2108c23f888720ca12864c2849381ca3cd2211cd352b56128482d423d818e395c0618ee5005202a411e855b27ea01342ad905d0846032482b8215018e395c01b80c31dca016c7f680a90e42124c3eb81231f55156e2ad90630b9219a683285610932369a2e4cfed024e030c77280c71cae109405480c920ae08542ad9063047a416c01b8dfd269a36e483383bb0cae4fd42e4808b1aee19a424b849d23ea1e2c01346699aee3a4cb00832304d247f232bd5df1cad156e05480c701863b947f6823d20b6395c014838f1cde1c8c99884931aba3eaa249c7232662032482b80c71cae030c77280290152416403881e9268e4142226c447206508f60649057042a031c72b803701863b94014805b1fda02a46bb844d20ba108c2499063070639bc39087230e524adc3eb933125da41640938123024a41947d58f350ab640cc3a481ed027a50f411e455b8116156c23f84ab09460d3c18689ac8ab7023c04580df1dde0a344b591f509f65352249c44d20ba108c0649057042a031c72b803701863b94014805b01520ebc249855b27a64cc42e48ed70c4b00a49a985a5068a53fc2f6c1e500e1172602d8e57005250f476b455b9fda049c83285611b4d124e7f68493024e0494832849b1e69124e226905d0846032482b82150ca6031c72b80c31dca00a402d80a91dae0ebc0638e570192415c0459353287a16942f684db0c2911360649057042a031c72b80c31dca00a402d8fed0152024c0458d7707360c646c29207089a393c24b9065084a049c76b89ad287911366c2839b0192415c10a80c71cae030c772802900b63fb46bb844d1a2e3cd4249841f09430fac82f4493824a0c64054808b1dae50f42508026889b031c72b8fed20c611fc0649057042a00dc0618ee500b602a404790650a9a10940938d0529d2103e08984e7047f04347d542199cae418418d838b1aca416a106c415016e110c3f29315269a397a0fcc51f03f1082e1f2844c83c307840aa965083f7) (q (ReplayFast.packedGroup 6 0x1cc497b8409020736447d540fb80061a0c00990611a5e362408981e503d23eac8288edb1bc1032e00e905b017e3b94018801320c211fc72e87cd0f1a4cc40be401d803a416202ac55f20a100760099061003a105482e84a91e6a393c831841920d233f4833847f01a202a40658e5700163fb43a792f70aa21ffc3b484cf1c02063c74d401d8026418402a906301da395c00e8fec80ab416402a80cb8972000c341868f011603842598319126224f493c4055a0b211fc001801320c2395c7f680551e6a0a1c254905d01f61dac06581231f560af493c40cb8aa202a4713814880ab004c8308fed0aa203440548e5b00173fb4092847f00060344009906101525ab4431840904de00147d5930305e2002a00ec49902064172005c5511bf639ba001c01320c20afc772805520b6000c20980ae8007032c83182311cae3fb400990610aa2034405480031a3239ba001c01d08fe015482d8fed0462395c005801320c2022c6bb8005005640cc0019069051a41746d88f350956128c545428d803a11fc02a905b057e3b947f680c10462395c00580d1015212a467e8f3512ae049472a4003800a0024001801d08fe032c83182bf1dca3fb400990610aa2030482b800b01a208545d988770fca3cd498a84a9069e417200ec05520b6032c83182311cae0afc7728fed002641842a880c120ae00dc00580d10152023c0458d7705f6417420a801d20d208545d98eb713361f8479a800300561f5c06f903320b2048c1468fab19c6368c4d6401d80260afc77280cb0462395c7f680c120ae002c0688d77062e2a9c00e9352862f004c83082fb20ba105415f8ee50196418c7f685510182415c0688d30803b4164049808f011654446c18d032b6614642ba85c30e0233d427d801c85f7015482d82311cae0afc77280c120ae002c06880930632359c1b385b1073e419c4ab95f70e5220b43028607010b063c01940558196418c1188e57057e3b947f6801320c21544060905700160344196803d14961c9c395876b0fd22ecc52b906920be0c8402a808506aa0bc482c951f188a332c6b385cb07990afe7f682311cae00a406590630016034400990610aa239bc391872b26621fa4068801320c202a4047806f047b110c209823c8463032c831800b01a2004c83080a9011e02fc7728fed0aa208c482d82bf02263eac21182ef821a417c2738413132e33ba15fc0bf1dca004c830823120b6032c8318fed0aa203440548d2f0e661cdc3b587e90886021468542318462417406883a101e108c60099061082a3fb406590630016034439f87e50fc64c543c6933102fa00241a782058912038479a417d817e3b947f680a9011e01bc2078204819703b40be80cb20ba002c7f682199dca395c014801320c2105406880a90712040c39887db0fca110c2a4890b09ce0816054808f00de50fc11e417d8196417400580d10026418405f80c11cae415c01e905b02fa0e1cafb9067076a01d4200417d80264184065905d082a0344054930a820711fc24d8db11e6902be1fa905e807b02fc72b905d01a202a40168103009a1c84395934d0fd2004c83092b71cba11fc7f680c120ae105401e80d1015235dcae2844920be1524a2d8fab00ba048c3ac96e520b241a40579050820702fc72b905d0182415c00990610152419c6dc872b0fd22942065c4b90016147c068801320c2024c6bb8e4f0932416c081906701963b9405f80c11cae255c82b8db90e5226ac416905f2bae16c48e986068197024c0058e4f0932034400990610152032c82b80c51cae0e4c67090692396004c830806b001603440548d771b0205f482f8413088615246d3417d89f2382417d890a8197004c03580d1046203c41d580ca820712641d4817d25c5002e009906120ca002c2a78fec809f0ea424e84971461002e832800b20ba013c7728fed00b600f40099061082e034405482051ac6040a102c2050026418420b80d105de395c06290570422416482882190fca1f8c98a878d26620c5c82f83132b564c441e9848d1f56139c79a82bf2cb90c5e05480910c62111c81981551bca3a940f282bf062e01ca102d069040a415c0628e571fda0344009906110de0e4e3f2838981a21772102c05b007a004c83080d1042a26d47f6404f80164174832804f20be3fb40609057007a004c8309065082e03440548443040a1f8c108878d20b24144ab693471f550e1e72b943d0d8640ca027c01320c2105c06880a91a32004c830841701a202a4027844281370024737404f9fda02fc72b801320c20344054812d0182415c1089051042a41a405f8e570026013c830400b8026418483284170016026c82f83871dca02fc0608e5720ae0854108805520d241443f2934d009f01d41fa8ead20b650f40274387a0ca004c830841701a20e1c3988737269a1fa402a9057018a195a1c3d0650016026c82f832101160bbc72b80c520ae084482884472066055401342ef8026418420b80d101523464177431782263eaa177c0d12bbd026e0099061082e034410c87e50fc64d343e3878d2662026c82b80c1018a195c772409b8026418410a821120b241441778ee5088e40cc0aa809b062e416a04dccef09ce13ac04d8faa862f022c18c802685df034405f8e5705de57dc83342efa0d2034400990610bde33f482d802d009e0c447158339035a) (ReplayFast.packedGroup 6 0x4c03b8e570056418c2a88371010e11fc204801d0e9e41743ff83ad06c2133c5dc9066810f021c830802b20c615441448ee50176004c03b8e5706e2027c3f28443083241a42b59058813f41840159063262a56bc82e84351b064162043d061002600ac831855101760dc43b687e9089501de067802b005f011c079402ba0c2004c1b884d901da03947f68e571e6a00ac82e839d0752416c83395830e421f040439065005e01dc7d54087ab061cac3f4854f082e21c2017c43528b604cc82f802f0a7d01deac187210036417409280370176000402e80771ac61f5c8328419029101deac1872b0fd20004107808720b211c42a79065086a0a4a015cfed01ca3cd409280ed1cae00dc83080bb002613641b884151b6212348328077076a419c00d809f1f56017408787310386415c0158d611dc9070e0008759029341a4057c90520b100ae0768e57006e3fb40728f35024a418405d801309b236c4246906500ee0ed404f8fab00ba10541b8810f2636083c0669067065a122c24784e3097235d40a48aa70e424adc96e8cdb275640cc01580af1da60c4caf087090b66095442387112b8e2af20a4d4ad0349043e83383471cae4c549a695df009a014c772800912ae06944298095044652b204fd0671cae004c1b8945b0266417c04f934d2bbe014c065cee512ae4eac0d2409f803600043f28aa5041e029c21c8ce120d101de7f6906101da395c05d801306e2416cac1872b0fd248aa00ed6eb1cb9004e7f6807701da052403b80e51e6a032c26d8c310026416c23f809f061e007204fc07708fe03b472b801320b600b4059804d0e461f1439087c109723b4c19b845f08ee1fac3fb809f20ba332c82f81c31f56043c0ed88cd083a1df20edd05d08fe12e46bb90652b324ba466a86991b0247f443641c38f824b7466d93110d5a566204fc07701da395c009905b005a02cc02687210f82032c4c2906511c2139c28d943f27de417ca2d83e11f56009c02e80cd0296027a0bec23501e1032e009905b00ee03b472b802d1fda02cc0728f3509ca11fc0a4804d0e424b7443180150196041a0a4c0770026416c000823527ea179c83041078c3204148334077802601dc82d90631cae026e1c780f080270004068905d0136041c831814920ca120c0094149820e026c83180d120ba0cb4769851f029241841bd8c31090e12047f6855118421c7c23d4149aab604dc6d5410781a2417408383f907ee026c0728f3501da395c2728d77029241942468c31070a59f48334149820e00048ed4107813603b4068831b04ee139204dc09b01da026c23f80d120ba395c083906109b63fb40a2ce5707f63b941f5905f00060e14833841b06260514a2f8356828b395c05580290f9a4cc40e1806f03ca044c2008a551f55041e04d847f01a241747f68db10925026e23f80d120ba418c03b8e57020641847f6841507061cfc3f29315269a026c1a7410387f60fac772800b20bd03ee101866320d1004e61883830025034607d80d119d103ee18c8ce90042019c04c801b2c82509c828836720ce182402080ef0c02573c01f830881a30c64060c94111f209b203bc0010e2901562a88fec807b101c1e89362803b41741888ccb20bd004e38a8e5680170e0c001c0772bbd00060058ee5017e395c0609057000241947f6801320c2034400e9051000607f4a1e8e65154d007601b805f042226d2001c003012205840ed82bb20b1002e00090651fda049c00990610a9e105c06880a908861f9c3b58145003a3fb2003c80d0fce1122000c00301a2004c054800b1fda05f4000905b000e395c52587210e4e1d2c3b580551f5600f40a285491216139c0839059019a052201ec00b2a2203ec77280030002416c003803d01a2004c72b8a4b0e421f04830808b09ce33bc82f832112810156000905b01a2004c0038e5714961c843e09061011e043467d805481f7000482d80d10026001c72b8a4b0e421f047f69061011e044c2118fab20be0434017c4e719dd001e7f68003011e02fc77280070002416c0099061017e3b94001800b1fda05f4697872d0e9641647778d532a223cd44428faa800303ec72b800101da418a00ec003011e001e0898102800303ec72b80bf1dca031482b800300163fb40be80d100264184054808f0aa200bc08984231f56417c00e810b082626cc15782c10002001c42d9050805f03ec72b800300163fb40be801320c2342c3b687e9043200bc18c873f20b9086600990611fda000c005817d1a161d9c99880fb1cae02fc77280a900dd05f6092905902933bbc79a402f817e3b9400186830d1e022c6bb802f29da40ca07dc04701f603cc7f680fb1e6a049402380370006004c83080a91c9e417420a82190182415c0a4934d2dca41440b0817d00c2253482f417d8006011c7f68e4f20ba08640609057006e03ec79a81250026418420a80a902924d34b72905100161a3c04790590eb241a41db82bb02161f4a0a4c0470006004c8308269070d03ee001800b011e096c06f40cb8b2248b202ac4e701f50076001868d0d061a3c04881e503d20152005c01320c211fc00e905b0196395cac18721256e4b7472e905d093212a48318f350016416207dccef20bd032e00e905b08fe000c068801320c2023c06280bf0196415c7728fed20ba016c2548f35007204946b7906901f6))))) (q (q (q (ReplayFast.packedGroup 6 0x15401480d120b500a6000800301da395c0388ee5005202ac02d803700de35dc04f90610ac210a47f69065024e01dc82f841d0622032c7d58065010e1f6c3ba934d0e6e034c3a14087a0be0f4c273808681a74fc468896b7041e08cc83380a703e2415a065c11312a101de001806f00aa01da04fc05502f901de26a8cca80e300040018d7726421944038834920c101c600180010a3a4c840768e571aee01c482d8051082e41942b191dc80e301bc1ce80d080df000c0768e570a9235dc82e805500de418418d8415016e014482d820d088616c43f2934d021e577cafa8ee52066100c28e85a524fa1852037c05520ba000c07685611fda4194037905b01ca138479a848d028901be0018fed0ac241940768e57016641741bc802d009a1284390405589be000a028c0030a92027a025d1c31cad011e1fa8148805704949948489002a1d92009cfab000615241c795df0e4e1dac003c2891fd9000e001800707e2001c001802b20b6004c1b88ee5008e395c07683bf074e0384831906720ba3cd42448fed015a012c8198595061e3b9401883390f861f1c95b873125e60d4c03890690b62385c141404b808e395c7f68013000e0e9c82e80ed20c6038479a8489077e419c0018069005635dc025805123363254a4a91e90da619fcb25805500de31fc0a08a5280df17d45014055980217d45ff4051939a368455f91e902822a6a025d4df126e592c24a95fb10d613fc4bb40479dca001c015905b00260dc402385ef074a4174187804b00a2059c00983712bbe1c8c99880ab0056416c0188ed31aea06fc037922d03ca0b542c88643249a41440f481b50f062132028c0ab206606fc0b5922c8097004c003804706e23b94aef87232662000c213800100a200ac82d8013000e0e9482e830f06e2577c39092b70776418cad8906500260dc4aef872326621c8405580370056416c018805b0006001c21e8ed31aea06fc037922d03ca0b542c8864302f633ec0a581571f561c1408980f924862a4a023d06700260dc477280ab008e001c001842700d200ac82d800100aa255c0d2804b1c660fbc4a59051037e48b40f2830d02f6092c1248159261a0ab43c780e70375012e02381a512ae419c0098003000e00042c885ff0bea109c03483711c660fbc0df81e529fe05ec125824902b24c34156878f198a34ec0254055a0ce3b940038003084e00ac00983710002015403b8591037e0794926817b20a205640f490570496032c1f7930d01cd032e12482ad15c901de1b895df0e461f14055905b006201a41b8922d06760c3418788f920ba2b4c1d190630976132456094df15b901561b88ee52bbe1c8c998800100a340cc0df844703ca0a0c82b92c70edd000e001805101ca418a028c02b20b6000c0708e57005a004c1b88051000600ac82d905f06221c843e08055026e04bc83293111f55015639187c500ee3b9402a90670036000400180e1005612e400983c920b6395c016905f06220dc46bb80cb12f240ca065c0e126424eac480826912ae0d6c6be8da10d66037a03bc05520ce006c00180e1005612e400983c91cae416c82f8311000e0dc40ef95df01561c840df922d0f8207942c88595206649347f69051022607a49498fab20ae41a409782230a59015682f8013000e0e9482e841b0056416c00180e11cae00b418883711fda39bc39092b70f8256c4a1583d311ca4192001d05f0056416c003801306e23cd400183bb074a0efc831905d1cae122401695ab0faa1cac028ce6f1fd9000e79a905f0006015483140038056416c003801306e203b41d18e5720ba106c03b80030196014203bc00700260e8c82e841b01da395c833802b20b611fc24690651fda41740598db30ab6025202acf35000e004c25c8055091241741d380f280ab3cd482f805500260dc400383a720ba56ac3e8920308123eac7f681251352034c137800500260dc4ad587d10ffa1f343e2802b20b60c44694833909ce00cc08684cf0266050a02ac4b901e500ae0038013075e0ecc1cd802b1cae41748318f350912040a015c00707d6004c003839b20ba0ecc72b83af20c60dc482f802b025e0fec772800308fe120caad90648057417c009800707623fb41cd905d0766395c1d7906306e23eac1fd8ee50006044c23f84830f3e4194b2384f6800f4184015906300aa001c82d802b20c6418400983711fda02ec03b83a101c2417479a8489082a3adc092820f002a1d943f08e011c260bc46fa9056802b4adc96e834f002a034a03bd0611fda02ec03b9065000e416c015801306e2395c0578ee52bbe04b4079872b026e1fa411e41499ce6417a057c0bb0002018c99083f520be104c22187e50fc64d343c68e6f2bea002481983d503fa02bc9e6412d817600a468940779fda4184015800720b6004c03b8f3506e203cc1d0905d130a1f844374077a0c202ec20b802b20c6152c009837101c2395c221812701761f943f3812d269a1dacaef80532bea0d54772823720664eac82b40078056418c830801306e201dc832854b082e3fb40038f3501c2395c04fce992b05001e09380bb082e152c24280070a5e139c0438fab1cb65bd2043c10d02624162003c0bb000d01de7f6832d0056004c03b8f35026e03841e284350952151203bd0610056418c2a880bb00260dc403b8fab026633ec1774077a0c2) (q (ReplayFast.packedGroup 6 0x2b3c5408abb01a60bcca2587b90a52216456386bf09aa17bc1e180f881071bf40a489d7064e052c0a784e115a22a6428885af158e539407a825d1c4a0aac94c86d504f21c9404141f18c9a28f200ec6a70039018e81a806283d31a7c26141998afe06620efc50f1ae5076e2bf8a7c83ab143cab341c38542483a0dfd3d912cd06ee32f9262836b0c842178d8f10e50696347831c82fb1a3c46a414788d6051a0b5c5ff1e8d053e0a58ad113ae03f428882ab112e5394563414b829e2a640b5814b15c905ae1938aa102922a24019803f15b6160422a414f93ae2aec1938aa10a32052454482d302962b94019803f15b609440bc8a8101a6512c28f814e8297275c55d85170d2e0c9c55085190db20b4c37e84e1055649f4b3f86d1258218f42d181670d5e17bc4268adb10422b7a0a4c14923422b9408388570fda0cd456389d70eee2aea0a4c9d715a214440a48a9901fa539456384d5053a17c4af24149a3422b94083826115a2237414e8d6d2a063d5c0aa8ac7133255420a2c6fd112e050e96084e123421c5c2b7872509ed04be15594df12b21bbc44b8ad9025e50dc4eb412f8c1a2b7c056851f0a462b442348501079e47fc311929115c104b641f88790b26561a094c4db21b9043e155967e820f063c9cb410385a63f3a07dc0fd17b903e62f7801b031e039c2fb83df0209034e54488dd03ca23c401f80d30c860c2c2c080f90bde1e744a48351065a03c42fb941d0996034442b871b156503e60f288f1007e034c321830b15121a8446e86bf10aa468c15a81770b2d034e54481e511e20b4401f80d311ba079447882d10bde00fc019830b0b021e744a48351065a03c42fb84cb01a249fc55940d38d421afc42a91a31dda0bf42878ab281a35b5c36b82731326170c3fd40cba61e284a05bc2a7000102ce445804a81631824b0b40af8c261be2056c60f0cd902ae13d8032813f195479f887d235102567e6877b2015021e2c185ac80ef3c94740407183aa51e2037c095277d01962de8aac80c7250c16140558d4a117c45040538d4a149434b932e80a31aa41a69598809b10f47a4404b83060002023c6b3298100f68268a1880733a440d390b6806f07f46d2402f91160002015caaf0bbd00a612e82ab04d90076168823928910056a4d8cb4802705e4124400b806e0e3c05992850029001e5f2853c80070c842178ccb240e33ecb77810c80030004014800b20b6004c82e801d1e6a000c83080e11cae001c0288ee5082e104c031932120ca417c2548321186e13da001c003003a3cd4005905b0052418c0708e57071e00547f6400380264174214801d1e6a002c82d802920c6000c2a48d770e4e1ff4015802f06ce481c23f84a501c2395c1c784cf0072419c00d818f01ce26b40198d59034a2aaa01cc01d1e6a000c009905d06ce129444b8d7719ba09a41288106805f00ac39187c5002641741868325064600bc833800b20b6007479a80030052038472b802d20c60e3c19c859123b2041c34185f8805f000c014800b004617bc90a894b020d00ae2298002803b033c00e8fab025200ac72b8fed00264174005905b0052000c2a480010e2a0e9c1d6906120ce02ec0178ee50062044c695402f80361c541d69215074e4c844c8851d007a57ec19089fb185900ae014802e803b007401480cf0026417400180010ae65754079401d80ca033c01c801320ba002c82d8029000210d40998cfb021a029c82f84e7041e01847f680f3024a1c541d39061082602eca6d4015805a39ba009c347001600a400180011aee004c7729321002a3cd40708991143e545c08340158002004c77293210ca2000c28e802920c6002c82d837509120054618845320c2101400e8fab19f6367a00ac02920c61224067800100263b949908651068e002c82d80031aee12d42988537021a471c7d5801d20c1004e01490630016416c1ba83470006152400a906108a6004c79a8489186212d42988537021a3fb40158faa8027000c00a906108a6002c035851d0052418c82d837501c2004c72b905f081a02ac20d86491b6616c407d402bad720a22009c02920c6002c82d837501c2395caef8721256e56c48328cfb0025005601490630016416c1ba80030a92105405880510886395c3f280e1262a56bc79a400b8052418c00185490002011c82e801520c20fec772804d20be012c0158e572bbe002c393847f090612243b590651e6a10ac09b8fed09ee0a247d58065021633dc82c402b8096011c82e804d20be106c00a906107f63b940149063000615241d980e11e6a3fb424480ad005630c40898d8b096a14dc11f404b808e417400a90610052418c1c1804a809b00541f59060802b011c82e802920c610541bd80530fca1f849a6804d20be0fd477295df1cae038479a8fed0912049400a4053808e417401490630e7e3fb2026c02920c60dec0018549262a4d34ad58483040a419472b95df1fda02bc7724047808e015472b4047808e41841cd80d0808f011c77280078052418c1ca95df0e561fa4393876b0156000c2a48443082e104c832905f19f6001c7d540478052418c000932107f60fd4830905f0826015472b80b7072a011c3f287e3269a1e34afa804d00a640cc00493ab03fa0f544ab8cfd030d015600083a10e29011e1fd90610052418c0018549016e0e54023402980de) (ReplayFast.packedGroup 6 0x8e40f787970ec246847a1404d81de0134459823d18c625ec288815912560b4c02e806100b6076c6e6423d847e192c11e89c0847f270437e88b3009a0174030805f049620e441b87b1101209dc11f827f0a22373414182d30c562692141c159124d09fe026815900ba018402f892912fe0b4c94b862b1232142cb4b427780ba01844c18dcd12bd092e588823f93821bf400f8a12847b007c45c40ef809a0174030823f114a13c411e88071016225441a87b1049601344e080ef053e22a45208ddd115908fe026815900ba018411f82cf05a6245c494825d09e2201c41a82770f0224ba13bc9c102b2018402f8ddd0c5a24b405889ae847f1454026815900ba018402d823f125213c40edc80b0ec6047a026c1591266017402f81db1166375c3ad933f252e01342b2892083b7013432589c1003e076c269899484ab017402f8921252e24ca125c15900ba017c44c92971135076e37e8994809b056449989c10a36007c328927d009a11b40ed404d8496147c4e0851b003e194493e8ed300c2017c4598995136e3d0c0ed82d302821d8c315881b134a01342ab424b9382146c00f865124fa14041f081da847f050492a8dd683b7270402c806100be22cc4ca89b71e860b4c28a875f0c5620d44d2862d1552076a11ec05d00c213c49c8948e846b347c2db81a91a65083611c808283b7076c4d7401fa6ea007a0acc9c1011b1cbc01a40718246049c7e54037847a331411f807102021bbc37686b30db6096cb41817304fe009ca00896b006e5a0c0b9827f265a468412d86db0d660a7c46d8295004e25ac14881352abe219a038c23f047a3314b4181670d660a7c11a82d704b609240bd873b249a01c40ac8295011a289c8d08ed30202039437686d3104e17bc106830b264e330a11fc23d198a5a0c359829f04fe1b6c12d817712d2236c14a80e101ca25ac25b88bb038a03c211ec107047a08d411f8b430472011a11fc8610f7e0b5c11e8a2705e608d211ecacf031e041c11e8857103e09fc12d8c372bca217c0b3955f190e1104646423d820e08f411f9503193d08fe11e8107046a096c3c0823f0c7e092ca818a5c84970b4c08b8511194908fea818ca2847b159465d8cc3020e215c40f818f156d08d616b8c1684670a7485a422384ba5a120b5c16b006607942c895b702ce493496f818f04663b4c11186430d36041c77691b710ae0b3433a87ed0c4211dc506423383ca1644019816b04b656dc14d873b17f905ae35d80330446079411982d12d8a1c0c51189c9060a05ac8ef8b1305fe2882119c18f1da608c63218eec844700cc32182d50433063c08cced31dd901a608c93bc80cf019c034809701324f52108c74124da1c520f3c06907b9078e23980f08037006c87041638af217d40b141c19996343c2034035855200d20a4c4690219050e2d28d228273079ca8e838c8097194c44f40358096086437f86d50bde050cb4080350382059c7698149256a04e46374149ad02059c0e080350292050c10c86ff0daa17bc92c8cb517263cfc9618440828707040a186ff0da219fc34081e30b221ae45204143ad02050c0e0c1c10dfe1b5402080350c1e32b20e0c04b0dfe1b54020860f256a319a0a1c2190af2059c37f86d1151e012c36a85ef24b2050c10c85790d2a16440b386ff0da237c402586d50bde1a6492c8149006a2e4c6318bdd0306117c129867110761e44329895b1201050e2a48ed30546190c37f92b516f62f0c5248b2705665aac62e404b84321bfc0f1937b24b22e0c445804b029104e62279326806b1bfc36886832d024dec92c8211240200d40e0814302724b5c27a8844844312f4a0142198432078c63642198dfe078c9bd8c8f03c64ad41938cb283831bfc020925903c607049bd806d139608641088d2111ce377a108c6ff0daa4dec92c85730e4a0ee2107d19b064e0844766803f053a08c410784bf18dd083e64882230442083c01f42318af618fcb3a8ac2844708447664221864e466a10cc701139601b4110896e8423466c2628acf1edd083e0838857103e039c55b420d9b3646fa102c09913161c3a101c17904d9053e1658ce681c73e5c071910e82971834b23412fa09232c208dd2c10d4617e208cc2d10c861e4c08c957e81df05e4b41408382922a844eb82d301062b6428a80f901e2034c57282ab01de2a6412e8abb098e046c56d833125061bc4311885f0f09046e0418ad901a62b9415580ef15322aec12e86db02922a844eb814111ba255406083e9195e2b1a077c0d315ca0aac0418ad913ae14540238a8911ba0abc1298abb0d2e046c06080ef029604bc540414b81de0d8a08dc0f901e2020c56c84c702922a844eb814105a614540238a8915b60cc4941847d0c461fac3fa933f0ec60ca408d8ad0825f4d8457040f982922a840238a8901a62b940418ad9025e03e20a4c0d315ca020c56c923d01f32b1c95a8aba808f034c5728773154203e456380d315ca136c0698ae52d062a8407c8ac711ba011caaf86090e1903e60418ad913ae050416982f525aa1ed2069c0d3158e020c6e98ad881a7020c56c88dd01a62a8402082a70c762aec0198adb04a205dc47980270b060d6c19f832b0f3a0f3c23a83e115a1034e0418de701062b648e288610f7e5ad44eb4083864e052455089d715120b4c0418ae50d4200cc0a58adb15a2))) (q (ReplayFast.packedGroup 6 0x33c024825b00821d0402f801b19c61accaf280e501ae022404cd0fb1d1e0e0c071401b8082006a02fc25b0d6e338c00dc29d2bca23e42d283cb00350016024825b00820a74002867d0d661adc02f80c1079634243d3871504da035c1bb83fb0ff619641fc809911120362060c29d000a1adc359825b04da035c14e90e10113063c0cf8cc480bf001435b829d04b6017c04488db051d022600286b30d6e0a748fd80d7006e0124145806f0112386438a408985c20a7402489bb06ed017e01280c0800b0a7412d80411e520a541e580050db61e548fd40059e520a7412d8295045601041e580491a121e9c93d87150e82348c67181990c9a23e430580270ff61a440d2928d199e4c8430b85f924e2064422d894f140a2dac4fb8113000a53644f740498082017c18c8dff0112012479483cb004d0126044805f00920c646ff825b053a03743a088248113017c0448193063237fc12d8041053a0374829951d0f4e38d2024c193063237fc12d80410e2a0124684829881130c640448193063237fc02087a71e51064e18c80c18c020a74060834481130da41b381932b9d017e02f832504b6008c01281c90e8a26fc191808906da024c38a96011afa0a740e041c980be0c941918023004a096c14e82111afa26fc044836d2c02024c38a81c183d611ca02fc29d00bd067e2fd808281330104328891e80bf37fc12d80410132343c6bd925d0e82017c1e5819f2ae226b4252802702a60a520cfc19f1bfe35ec687925d0e82017c02083cb085233dc12d85d9108633ac6d5419f9bfe35ec687925d0e82017c02083cb04b650a425289ad04d902666ff80990e2a024c1b483670382017c0cf957080bf096c913805f052107069368744813311cc3a081c90382184c1b58369013225a4b4141c188e61d046ff825b008247f42e98bf328520f2c25288b103b6024c99081c0839311cc3a0825b0082185c30c92ff0ba6080c5f982490796593c0e488f083d71acc2e7861683c31624013415d9c9a05720edc9011e890746235835b20e106263d8960a82d3102c6c14163931652d2096c2530d2a1a9c22f8525270a12ec096861e82b30b9ca8f803c821f0f8c0b7410d8dde1b52077d2c10e4a138444b87150df60512062c5230a522dfa055c6db04ba47ec7ab81550d79025644886ed044902065598c0c80ff327c26e8c9680fb138c01a406182e6064c0e8942c80bb060c155802e80630a9c0174009855207ec017400592ba3b3c0f590388007503477e87150116024404780930152031c0629109216a017407680e1000607940f68ee7208a05546f2924d10ea009a001d00b1ec2443c2a88efd000a0254086800309ce440c20980090fc64792004c78d26620f4c00496b6800b04946c99329000a00c43b490ef25ee3534829405f894a178202ed0fb0e2a031c88480ed221e016e1bd80f080b30dcc078404f8852013c2ac404d8d4e3a7a022c2d102c5007e16a8162801f2514128400d809a016442b810700ba230402e805b00b221e442b87b7008a013400f86a123321afc25c91a92496194c28f800d00be1e7473196df117a4c8c2a685d700ba233a006c05910ae01348cc87a3008a186c007800d010201f403f865d107a4bdc9a881891af209d202fc04d00b2215c79b88d080bb013400f805910ae244402296c9135e161c02d88790f6e46a4aaa86531bde23ea02dc9211222017402f801f009a1a6c5f6805910ae1e8c022861b001e020403f958b0f5208d49cb405992ca016c055806100ba200c6e687ab008a007c026805f00b225fc94b8033123209843c04059808a01642b283e5152e05a2055c05b159e013202dc803008a016402e8061015603bc0b3810f1b9a016c477851b01a2231202dc1670f26007c02d805f05a208340f7410f8f26007c02d805f11d20b440f78239119102ae4d28793003e016c47d81f701050116022804d003e0bc401f810f136d01164db804d003e0bc401f8045106621640834045809a007c178803f008a26bc02e8061134a041c42b87ab1006095436d826125fe02ac026805908da0722022c06100be18b200fc159003e013402289a482b3013400f80830d361afc301879d068603c2022c1070065007e4998857103e1d744018831008a01740308b11003e02ae0ed8986803f01344d280332b6e02ac02c801f02e6078200fc04d134a00ccadb805d00b605ec00f86e10dbe047c459404590aa468c42b8803009a01640ac8acf04a207cc4c38993008a399c4ca88fb009a1a4c4db8f0d1165011636d804483e7017403081db9b9a25920acc921009a215c0ac88030f561e4c02e806100b6017c56795b702ce23ec16682b703ea19e436f864109e626dc105898682b3013456787ab1242076c0ac88e283b7017402f82cd056e094c488415980ba017c15c401f803e01340c7805900ba018414d825b2b6e05cc0b392e10b3226bc2bb86b70d2204744ce8fc4823b5c24013410f820e37646ee40ef84a2013602681591265013602688fb010622cc169805d00b6017c11c80ef047a07cc36f811d0ec21ef49de40ef83b6059c11c80ef1166270402f8141047e043c15591fb0f522f72087c9c103b6059c087423f920e043e37e84e1021d08f63a987bb2779076e459823905a6016c02f88eb03dd03be07781672d062702077c8b305a6270402d805f0106) (q (ReplayFast.packedGroup 6 0x31642648e79276e147c0678e4482fb2b3c0158693020e215c43087bf02fa2f4452d8281192e56e4aa68089180d05f60be818f00123b4c776863f0012073c0cd88a70b1a297a0e7c97d0b1a326a0cdc18f142d05f6004821901123032015c02b0b2200cc0be818d853a29020bec02b0012329c174845680573284015819f01ce4e5c42a91a3194e5294093d099194900ae01580050082049c02f8b84824f01040788009159e02de0418c0d1566180c2b382f2805700ac1288601021e23e2015ca4114b2017c14e8b84801300240158ca0801302dc6558a6105a60b5400482af005600cc0be91fb14821fc40938c0a82fb0a74019411d853e525400240b794c202341698c0c801355bc05b82cf15222e9c08e8bd90ee600240fd88bf16a1047605b82cf152200ac5e8956f174e246c0c6817d0dc21a6c01985ff2b6e059c0938173236e47c45ea96430aee2f4c325811d038e18ca05bc18d2ade00ac37186e1114e273c5108a5b016e298c01985ff020e096cadb885702ce05cc40f91f10882297452f8757149a53bc51f40b7939e1dcc00481fb13fa060c52e402b816e55bc0c68acf02f2066c1678a210056298a0cdcba700562f620c6c17d13ce0b3c57d417d859a0b5450840b794c2066c0c682d505a62ccc585827b0c8e010457781cf166e094479380b702fa267c44e8b1f065a1dfc59440b794fe060c05b41cf85aa0b4c58586bb03f6073c0be419b831a097456781790406237c52f8ca905a60aa4605418d8336063453082d31956097410182a91819066e0c6819b02fa29840e7c2d505a62cdc53f8b0b0ee600240c18aee8337066c16a82d3166e07ec585419b93ce298c16881fb1441063630d825d04a22b3c0bb88d482fb2cc416a8a5c824f041c42b881f0c36039c0b38441024e2f4452d82d30e26301a093c25b020e21548d1861b159e05dc57d86db294a05f497f8036813b18f40db8089ab6e05e404493c52b6e05e43b981730536096c0028027013a1a2c342867f13160c7c1928f2b01c2039413e409dab6e05cc013830d011205e414d8005013a16c431387f113d218ec6a38127054a14f46df9091023a1f7488041278ee61d1c0c7829b000a18ec6a382a507fd0276adb8173004e05e416b8f090ee60a6c31e825b2bf618446e08751137e14f41529112811318f404480672b6e05cc01382df0c520012044c27b00ce56dc0b9829b01120c0c1218240811309ec36b95b70b0e047431c933522d901ce2c781d904ca066c9a4932a80bf09bc0198c1504de00fc01986bb00e602240c6805f249650dc8e9887910f61eac3d295fb061632b4325809d2c4e073c14b960901061a840d4958b175502760dc81d3231a2f7a02fc1dd04de00fc019809d00e6063404481272b8202e4169861b0d421aecafd830b2b4a020c4d08bab035208dc129805e83bb09bc01980730112049cb5a851f0ca6469c65681cf8d76041425c81ce824f1a843da94c7024d0636137808905a61a84179944b2892194c093c7b910b2466413780330a3e12e42f786bb2bf6041490d8ecc811300cc5384073813a09bc019803f0d421afc0c68e0310aa218432987a10f7e01cc17989dd122a0b4cad28a6e80e729c410a84250c36570409380b90cba1ecc4078073011200ec13a409d83c209bc01985b1007e1a8435d95fb01060c2c4d08a710d7e063470193b30306192c169885d10aa196c5ef8fcf1056468c3d081d3024e027490f82750cde4bdc0ee41e184de00cc2d886a10d7657ec53884310d7d077612b83010b81017e1ac924901d2109432e8127101e017a018c1830061076e2c381bb12b6299498341c9a9ce00120e2c9ed110507060e9825d059203d4a7941b384f23892055c25d09b60aac9bd86ef11da02aa0d2c6950c86543a0cfc041000a00fa0cdc2650b99030e26580c281b30364581419983be461c6294193802a1324a5841538a222062089d46d02f2234c2d440e38362323c38c83c1033503663208be6802f147400b8e2081af14a40d940c3899a318a060cd090e890066150863a801b003400c400b801a002a04ec00d0eb102660068e0a81130034a0b407b801a349a039c00d0e8501c600693d280bf00349c640498872360a00dc2670bc6555411d40118dae096c0bb859f2c8226fa002c0f1053a01c400d8005009200440e284910e8235b412d804101ca0264158807b01120f2c06084e50d660a542b8815303c225cc313899d1eae017c0898a0f03fa4a6a038c01b000a012400881c509221d046b6825b00820394158809900f602241e582e301821394aad86b3052a15c46b4815303c225cc04e89b90c4e267405c8f5700e2035c22d80c3141e01cc39d930f112101ce006849113c20794558807324d61cb49ff89c51095035e006849113c210440dd842d03ba4ffc0f281fd042a283c3eb872d00e5030612d95cf2abe054c35e40998122029422d408981ca010403d94bb05d501ee1478f7726b1017e7e18fc106f238b200dd1a11ada00140248011038a03943a084910692010402f8f770796006c2d187fa80371864082801a80bf004400280490112185c00d40119ada0014024825b24ba004402f80e101da50a430b807a80bf096c3598778803743bc78b90fa800b006c14e8005019e012412d80e10e82039469186b30d6e18542fe8098803700140708005053a) (ReplayFast.packedGroup 6 0x3c7400d8a710a2a4e5c42b8693011256e45ef81c3024d046600d8c6681bb006c06e8009022f477c63340dd807e006c073939710ae1eac3498a71172e145406e8bdf059e1e1cadc40dd934e09740898116816b006c656409da13202c2019d6770011008e328834508090086adb86510a3a114c20280b50235006e010801b0066041c42b881f031e0a74af281670882008c61b8785115e258448e809d111d008e019818f020e215c40f801b2bca059c2208173004202c432886bb00460cf406e812b280a114c08c412b841e215c3f68009229e275206ece2901ba26c208cd6ab022e1c0a010c0b1003600cc01080b78ca2019caf28c3712b607fc31480a32d11021661b806d88a614741f18d4a80431b5c00d86510066096c03386b70b0e1a440308027038e171a00dc021003600cc47e829b031e27c459385170c7653bc59740698a020022010c16b003600cc08388552346164405895b700da05ec16f82dd004211440cd401b80d2006c0b5406983561a4c05b80690a9200cc083885710c21efc0428ed310325534260408580d2152404281ab0b22171408c40b7816e2c0a034c1db003702c4019810710ae207c0c7801b00d204ac4ef89c92c4216742da8a28825701a405b89f10066041c43087bf2aaa00cc0a989c680d300cc08388610f7e215c05b813f025601a49af8517151a054e08388610f7e3524023412b8066006c09f810710c21efc05b812b0a2e2bdc53d83d9277504ae0838857035616443498819292204ac083413f97f6145c58a818f035608c200dc033031e06ac2c88009003614440e7813f17423bb209fc511020e215c05b81ab0d264d7c0a9863f027e2c0200dc033020e21843df81ab0036130451541cf801200cc0d58591039e002428880b70066041c42b81ab26be002430d8b03027f041c43087bf10aa468c42b87ab031e03f44ba856924c24eeca3a9297084a085409e813f04b223dc95941db82d62cf20e7c5c503b62fea05bc1cf0066164430095e529fe02da0e7c033020e21843df8857103e063c0e795e502ce2fec2208a47164a01a455c41db8a1e28aa0e7c6010b2200ccaf2816729fe009c019818f020e215c40f84410b2206ac03994912bfe29d20d5c5910066063c0838857103e579429a816729fe1804220802700e62c4a0d2c03300be2d8a0cfc4bd01e102ce13780b3198906165228de882fb4aa40e9864b0c6e4be4138415188ce50c437a887901ea200c51b86768297194c0ed4127995a374c644411ba8f2081a08bc041004e091419e8150822705cc9c94103a1da439c2758fc081df33e41e280f08163001405840e385ce038a06bc1d700c50346257857c8197146c00440c396f227e47868aec816302c40788603010502c60588acf037e1a6c35f88570fda03bc020824901a2030c85a83d91575030e35d80b1159e067c0df80ef04a209cc02086d702ee03c42d286171a861af401383e30196030c06b40d18d762b3c0cf825101e2132c08980d10205035e004824909ca14f485880d72219044e2c083d70c2e22dc0044103a29e0022077c0b104d60942058c03300e3010435d80f1020a00fc30d805f140224245b18b75150a145c1699397099639f443087bf016204fc09e91d3234e0bccaaa8425042a191403840b180be1a6c500810316c5020687d81ab1d0901fe24880f080bb183c32385a680570cc407840098056044c03e80090056044c53080810162017434a84dd00fe03bc54e8a7f1592190c47f40ef80fe29840408113005602c426e800900ba303476981a51669017602e8b84816300246508a6100fe03bc0588c090476007c58540b181de0204530807f01622bbc5c38185003d02c60778a6100fe02c428b85e3058a316a058c0ef00fe06940588b3081df03e401540b1810201fc59a8b8b058a3032040c07f022600ac004829f049202046ce814b0d665a0caaf8a3502f501fe08982ab022600aca4a8113055601fc0418ca501662e2a03fc11300121dcc14f825b2d0605cc03f8c5d02021bf46068a61193a0504657955118f501fe089829f292a00aa02ec5b103f6183403f8c072d6a5a84a1b87b518ee147c8d184d72812486a015c02b195603c4004805d18ba131c155811b1939017662e8a6101e2017402080b1181a145c19895c10f6e1fb423e40b18082303415581410162225c64e40b1855602c42708c9c8163010400290dd2a3e1c5413c405d85560104002800914b6301c075805d0282325c27080ef112e09e486e405d8082301c15580f12b821edc3f6822118ee136c8034009805632ac08b8005001202c40418ca500ba2e2a08bc0091ed20aac089c02b1955033e9ec864f0c2e044a004c02b1956033c004860f015a5b3c84c83c729463b4c62e8c7b194e329415286970d4a1b32067c08305d201046068c5d166a001434b80092a1e5554a5187b713122e2c3d5801d0ca6256cad381b92c162f5c05bc073004d00ae067800905d200aca518116805702dc04182e9019e00ac0048bd702fa00cc5c58ca12766049a0becbd7166a19240838a2b10c2190c3df8ca11a9209440bb858121323034100829b05ba087418140b7819e00240788041016d033e0be810710aa468c00280cf08a6066e775926082fb2b3c0198ca0819f2b3c015817d00662e145e88acb192e017c12993b30082374c64f8c7706c2)))) (q (q (ReplayFast.packedGroup 6 0x139c23741a189ce150a088c4e70221002628180088337141400441958a0e00220c9c5090011063e1f2800882130424004418d87ce00220c2c3e1001105fe299800882e313f4004416b8a720022091c53b001104562988008822711b400440e98a32002206bc4690011030e36c8008816f12ec08a40ab8c0202aa05ac25f0225013e1d1804e813f12ec04f404b8122012a036c64900d901762c0805c814f15149ca854280a7144c029409f8a261b02043c5f305b101c6052970280c319cc277405f807e145c058400d808203c40068087018602d4169811728ed0036263805f001a027c16995790282495a006c4c71da61a9c92592b9257e21e443f80d700c2048c3f6831508ee05ac33c846508c60ccc074923102fe003202fc4c71da6017c03880b7249652fc43c80a70fda05ac142833102b505ae2638ed308f904e609c80f0816717d440e400f801e02ca0adc00f1981054e0078cc4827f003c50e412b801e3cf2093c00f05f101e600780788237003c1314119801e23c208bc00f1d85043e0079692820f003ca5040eb801e5222073c00f0e8d037600789c281b3003c4de40d7801e24d2069c00f1929030e0078c10817f003c60d40b7801e276205ac00f14d902c60078a78814f003c4f9409f801e2d9a04ec00f1971021e0078b94810b003c5f44073801e2e7a038c00f145901860078aa280bf003c503403f801e31ca00bc00f002e1d1a018c00f198d006e0078b48802b19341a08086801f02c4018803f002a02dc00a864900ce02c401886d7001e1d4400d858104a225147b7401b849200c40c7803f00361aec308830b0465003e00a8031007e003c1eb83e50a361a2c0fc8500801f002400a801b001e160402f400f801200543248067016200c436b801b001e0f3c0b7805f822e32b2007c009020e215c401801b001e318c65681df04a22514152400f831e006c8ef81e918ce003c6294031816200540188343021e2432025c0a501ad00c601f801b1976006c5cb803f01a600c402f403f813a006c00a86bb00e600fc0e291c510ae200c02588152465012e76983cf07ca00246e186aa807f027401f804b003602d2025c01500965b5c03981bb0a8e0284042404b813a006c01f807108a6005403081bb0c92161c2f9804b01a6194c330809f07ca4d240b884e9295e030c28f82170a66029c05f81af07fd030e04e801b007e02d6a958070813f00543308085802a027401f80610376161c2f98903010901ce030809d003600fc0388015037619242c385f300961ad41b088930cc201cc229822d0a3a134476f808480e7027400d807302321324656407380c20054324804b0d6a027400d803f00e20d8440a889280c3027400a825d013e030c0308a45059101862c385f303760184053801b0d76192436b875104ba03d406c89db038a471442b8803016a0f9403989ea81b3161c36b825d0d6a052434840c3813a005404f82db030902d60048ed31b8613bc172869c813f00fc04e801b00be2e5a030c5870be6024405081d70c5d012e01f80150b0e091c02595a50cc2074c3aa8a388097027400d803f00e2027c1b086b500c2005436b87070b0e32b463391ab0992056c02591a6813f018400a86d70e0e027400d86bb038a471442a91a324c2027400d801500c21b5c3838fa080c3018401f809d002a091c0dd809f010b002400d807100be06940758b5314022dd450488171f06147c5c68b8106c21162030c015048e0b1a01fc25b01620054324803f0b0e1adc36b869100c201b40e396d708dd018604e801b007e041c42a91a3002a161c030824f0ca63e8421f40619da60054030803f0b0e1adc36b869108ba041c42b8803013a006c00494d51b8613b41e7818d0451018600a8061048e192c04280b080c3005401f809d048e161c35b86d70d22117408388552346215c401801b00c2286c76980091b8613b41e792330ca610fa01fc0150b0e1b5ca6285f3186e00fa04fc5870be6024405081cd0c5d00fe00a86d70b0e4e7c04e86b70d22117404f869b031e02d4769803f0f224e8a05ac0b1020e1344229931923a1027e00a86490b0e00244a98106807f027400d8a14802b005404e80b4802b00fc06e8ed301ce005404f811b1bf206542f5409f802a00fc06e80b501a62b3c073939710ba215441587a1013e2d14061953115e5027e073809f17ce4ecc5ce409fa72e21744158ed30c82027c2f540c39e7e2b9a04fcf3f16ad005605a8acf018600fc06e80b501ce034c9cb8857002a2bfc0df80e71ce2027c06c8cb2802b3b4c3498819002a4f2c06cc6db016209448ef8343001206848ca40c3807e037476980e701a61a4c631939710ae2174415811b01860f6ca588819037a16fc521403f807e02d416b825102ee2b3c06e810710ae1fb47698693144a20640c994b1229e0914004403f816a193405a80dd01b2142c567803f020e215c349851b0012049c4208818824f00548ef94b081b302d4567803f020e21843df88570d76037406986931da61c0ca0385351032005445580d92a9a35244f840c18db6030208dcacf016b006c05a812b0236049c0588d470b5504ae08d80e702323bb400d851714e1049e00d8a711da6006c0738eed05aa2cfa08dd491016b02d400d8cbc816b02d406ec0b101ce4e5c2298eeb23a102d605a80dd01ce1aec08c91df0012) (q (ReplayFast.packedGroup 6 0x147c9258019803201ca00ac3270023003402f803f017e02c434b82d3002200840428c2b029e1edc43c81170d2e1b943d880dd0ca2014400a8031094e00ac229806d1b3e30dc28f924b00e500560ad869701ba15ec01584531b3e147c925932f28b201cc35281531332034a008c00d00be00fc05880bf05a61a5c041812b237d003600a8041002201e401f801502b618fc018863d017e008404280b10106001430c8073003603d407e81db0a3e00340c781db0dae14740a091c70045006e3708f0b009a052c0a94015802a00440ad803f00f2006c0398049010a007401980d280930b5c0104033802201e41578089010a027405f811715a90076008815b0c7e00c403c80dd00da30da00dc0d30d4a117c06e863f00621b5c36f863d0dc2006c065818f003a373c229802123d6021403a8253006636dc31b81530372062433d403384a61b7431e86e10ca646a4026887901ea1e6c0cd857702fe28cc31c401d831e032c069809d025a0214010817d26aa1f24345804900d1006e36b801b013a04b4042802102a2194c0be401b8a3a373c01080851a6e02c200ac01102b618fc01886d70c7a1b8400a80dd007e01e40398017003614746e7845309a2008404280b12632228a00dc01100f200fc0ad863f006202740e08085056602c200bc0cb01ae063c01985d1032a045438180f5002e073403886370d1a194c025804d0109005e01981150246032c49c818f0066390c03140158022056c31f8031065e037461b80788023005431e80dd007e004400e801b0186032c06b801702f21bcc0f88703020a0454067800908a61344b5740178c7a005c083401b803a021405f80b101fa205c04e8083017e02c436f86e1003a02144fa84d500350076010801c803704f423080d900c2147c295857308a6001403986a726e21eb43d787ab0f4a1fbc3b087b70302075408f93bb1a9236d2008c0b101ba005405a80410686426431e8045020e021400b89031052356404e8011056601ca00bc5810dae063c0198d1b045215b40b08104802b005401886410036005c04280210062190400d8179183d005e00a8017013a00c4320801b01a6037405a80592709005e00a80310c821b7c36e803f01a6006c00b8021010a1a9402c86f70c3a043c84c8179000a5b1c039832d04a6015202cc0bf0c7a21e444087ab0f7e01460bc8dd52bca01ca00ac6df0c7a005401f80d308be014428e8059013e14a403586531c9621e440184ed079e4bc2035c015007e034c02c85290d4a160436f863d0c660f3c0358198813f005401f80d300b21b7c1968343033e51843f58801013e0f3c957409f8dbe034c196803f0686067ca3087eb2346005402c8e630ca6392a02cc6df0c7a063c02c80bb1cc6067c19686a50ca6518447a87ea80a3034c01f80150c7a0274028818f1cc6194c05d832d013d02ee0c780cb259e046202cc18f02dd0146b7f809d007e034c22f861b0dbe148402c909902a603ac02880bb28c21fac40084ed079e05ba05dc5210176354440940bb8aaa154c05d81d70fc61e34715880481d735443fc4059813a034c29096ff007e160436f863d09ca051c196964b01a2185c0f088110aa601640754147813a034c29094610fd607840a340eb81d623648ae4015ac8218f40b28014816b02d400ac179002a009a0b2c5810b0a05d4489415fa1f23f0c27590f2824f14a464740f1824e06fc0788e88824f0774747410581ae51ea073cc1f0043057c010406b901249ca010c16501ce056c34a805f016202fc169884f0dca208c41a8763020a00c4002826101620b4c34a805f11fe0274093832d1f4e008403581fd2902047a093cab50b3504160b280e700be056c34a80bf01620b4c42891a3006215ec039924b0a3e23fc04e803f2a5600ae0ad8105005628ea08cc0cb031e1012022c187003a0b5c0418073054e003a00ec18702a60974300805f0db6049c08c8249031a020c00d80bf008a056c2c08647003a25140c889ff137d007605f801b00e600743298086831b054c0188107021e198c6d79364830f097436d81ab28f6035c0c381a3031a07aa0d1c25d0c8e07640d141eb8232049c02f8107007e2a1c05f41ab80be3c1c03c81eb024e06aa0f5c1eb0db60974a7b86b50c020634348858b004d063606b818d183d07ae36d825d29ee1ad42c3869101ae061c0ec8601004d061e12e81868357020c00d946b017d063612e8865031a16e4af4418d84ca055c0aa89712bd1061e4b895e90591016e02d90f5035e3a1202dc05b038e3a220b5c0a5283208120a3c1530d5206ac9174141822606340ca4063824605ac4a340078396029412e809100c651e450c874d02e605e40b386510412028421e83f107fa116cb4b87031bd2376c1118a1904ba0b2430086db2bd2009c08980690a3e001c76584d707d2051c2bb82ab0df203842f781410106061c60c41419da605040f5862313a21c7456941eb830e32d20a0c25d0106061c53a82f70282206c2ab41e9aaa6010c8038a9f121e274a0f0c8012346161c04e80d303c20f3c31986532861078604e918901a5077ea8f840b08b507760e7910883b7032c0c7819a83af0dc422240f186fa03c20e9c37901e1073e1bf80f0838f0e0c07841c5871603c20e1c39701e106fe1c280f0837b17ec07841bb872203c20d7c39501e106ae1a580f0834b) (ReplayFast.packedGroup 6 0x230a012c0070b620674000801d0022575c00c8c83004a010c2db8045221a444c2a883a5220d01162a6854f221e0e948824043a222153488a4025a01a001c2d8819d000216dc80583ad074a0354012803da1be57c486e4025801200d4003951f05da09340908ff11e3e026471d401989c60022008c009000e16c40ce8001003a513c64184e30002010c2a690010b764032003c009003a025c05080a500220094b11822f0002000c03e84e3292a0b9c12e9299000e003400c8f39007a01140378043289e00fc3928c830a9a282a022c00906de0c8caeb83ad021a01a201fc0010086513c24296e0807b0024012800300fa007417384e30142025c008822704ba4a640038f3900320034a4a822f014a323c01e86d50da20eb433f83f3010e00ce00e8032807b323c061801d0dda1bbc31a803f0d0201a4aeb803c807f323c00e94d3007b0fcc019c12f256a0f6a003c009000601f4173825d23f6030c00e86b101ae02b48fa89ad1a0e11e4a0080068007010400182e6805f073c86b402580123ff40128de923f6000c0aa81cb09c605ec86e96fd005d009600480a501220074019800f1d02009486e84db08b6436c0e281cf21aa349486b403380123ff400880c30142025c27190dd005e1ac4b3580d70dde042c0ca8185135a3d12017c0a1003a003486f854d1906121406f8f52804b0294048801d001e116c74081af21b5005e0e290da802300bc050803d004a029400e81a121be005c01981111ffa00447df402f802e00ba008c009003a006c26d90dd0a9a0042012c0a12bd2389200bc00900620294048801d292a000c007801708b60b9c74090db038a070c0e790d5004a438200dc01b0306049a019c009007e48f405080a5003a068401990df0012136c86e801d1ffa15345c9403f8142029400e81a1018a437c01ec03100670b9c12e95e9253100c6046800880571dcc0044023801222ec002401d80120c9c00e889709c217e4357802b0006003c17380228057002437e870a80530004aa980291d7e3a0a014c029034e3a3409f8e84805342ac09f90b2804b33cc86b40239d0243740e3809b21ae547486a4021827e437a00ed1a10011005e0048003000a005c35884db2cd61bb4136868f0d1a097c00e84b1095a4db4a9b80270b5a0d94057401d8012005c26d800f008203cc06d801d145e068200ec009002e09b434784db0d62003c0208741000a12a406d81a1014a10e40b5842b2832016c0f440178006003c0208741000a0b9c46c801721be006e2948523157d005e0048925002a335c720821f004a1abc0d29418802b3a0481e81ad214d003e00a925d0e2a0024007940d0082022c06080170d62225c26d966b0dde006c07095bf150612c46be88f3068a05b200dc0090006023c08588970d62024c04580a70342035c00d80e11505006e19089410369005e0048093011e005c6d38d7f01d2051200bc0ed011e5034002804100060b9c2b980e10216006c00b8ccb00ad006e002804100060b9c8094017800a010400182e703624dbc527400f80121be496080030082001407080ed0e2a479c0498da71c32222c1b680e28007020c004800f000a007435886af055600bc00b80030e2a475c0de81a92582031c6d38ff11965005e0048005003a0aac357802f0036005c0078041044602044ab80f1019200f200ec01b0012005c0078041000a088c13586d30d9e1bf407680010102255cb8380f0803700a4004401780120aac004800f0df2002412e800f008200141118601002e1abc1b6951d2c02024c38a81e2802f1b6c6be9655292e1792007c00904ba1b6c0208005001e1b2c363826d09b6005cb318825014a055474e40178012006c00786cb01da0014020825d01ca1b6c13686c70286088c00086c90c0201fc00b929902ae5574013801d07da044c4f181d302bd005e004800f0db60974365826d0d8e050c076807f0036001402080e50446000466a801d0042005c74040218012003c2708041000a077a00ec041000a3d547418fff21da4394092848d08420264854815921a9006e004800f0d96097436d826d0d8e1804348898b0b3e184a00bc1d321ad003e004825d0db60104002800f0556006c136400f8012097430086db00820014155826d003a05e4293817711f216942d1859f07d2005c2d080d100421bcc36294012d164b3c0498715001d008600486ef0da2079c1c0401d80120974155826d0082001430086db002e3a740aa924d2576009c00e86d1028650043778da4803b002412e82ab0d0219fc8ec401b80321ac405580db0c264a640a48d148033038497581b2802f024438a80f2802b0aac004401181f6299a007c1390b4a03ba006c0a1248d001e06586010212009c19e83d1000e24e2004c011054e002408d80b1059e02143c280090236004402080b1059e0214041804900e6003c12e86db007e53dc1ae858901a6005419e809d016e044c0c2832a8013005404e8ed3007e1a5c00688690fe6002439a80d2801300fc34b80151da6003404e8851001201140248073205a0374004804501ce059c02480730ca20054769803f0d2e00344278823002201047938179002e056c01884410bde058cafd4009802a0274769803f0d2e0374008800d010a02c4372881910a21ec443c880101ee032c02980d3001203d49b880188013037400880d70012))) (q (ReplayFast.packedGroup 5 0x44001800f1d02010400380010026005486a808300ee35a451790db20a600ba00ac003001e3a043a0809b03a607140dd90dd21ae436c8708269009d004e0078925010500460048003001e3a0400b8009000e0044001801321aa006400086af001e1d04020800b003a35a41fc83f707f630a400a801b004a1824293857f1ea217a2012c3fb1de2003c740865903ca232a00dcef1214e053481e4019801239340cb8095118d0056001800f000e01dc00a8e4d0001004e0048003001e006c74040118012000c0078e810026435c008801921aa006e04d812880330024001800f1d02004c86b80110a82005e86d81af0251004e0048007033a0004001800f1d020104005801d038e074c0e790dd21b635a403b84db00c90046a8e9601002e4352005c00b0006003c02080070b620674000801121c6567c2db928b21c2184c731813b124a004c03b40118b62004421b866a8023003c74085b121ae073c4dd90da8017002400385b1033a000400e800b08fe48f44ac94df0dde00449228019251e438cacf821b06be0eb46b283a5095206844a38e8121aa436c7a980a92b0610649ab87211f7e1f040b88cef21b100662d880a3024204cc09b93e30cd63efc7a98ffd214e438cacf80cd0172084c1d2807b0832436a008c009001648f400381d100220f2c17682e7026247ec0ab8026802300242d8800b0022135ca6f8959247a001c0ce800121c64374acf90df06be0eb46b283a5084a3a0486a90db005a152c07f892500ee4eb40b640118012256437684d7015a48f4358847f000e0674000803b2ba619ac33189bb0146102c1af843321b6437486c90df214e43fc25686390a9602f410980d72c7e27940888fbe801700242d880070022006401a800b0cd6102c21c843714ed002e0048019006a004400385b1033a000400e80252bae006c0b484350a8a438c86e90d919fe04847fe821b0b6e107c86a800b21c20eb4740401b801216c40088019004a575c01a800700364bac3328fbf21b2437c275819303361a04183401b8022006401280070b620674000803d0b6e006c86e8f53090a437a00dc009000e0674000821b2bae00d400e840b05da0dbc67f812102620c8c0c9810300364434889910120120eb420f800b1169006e00d80c4807b3d8c88a8485222100960048035000e16c40ce8001003a567c3328169007d004600485b10022138c0048007003a00d43358c831376102c21c803c8023002400385b1033a000400e8025003200d402186651906004487190df21ba16dc2a590e1074a436a012c009004a138c021c009000e16c40ce8001003a00d40b48c8321c6567c2db90e1074a) (q (ReplayFast.packedGroup 4 0x5c08086ed0dce138c0008173036e12dc4b5800724de4d6486e90d721aa003401040078012000c359801104b600040b9801702021b9c00786ed005606dc4b584b7000a138c0058007003a0a54148813501c203bcaad88d70051000600880170016007476980070e7600045358cad003e2cf2008cd6d0005002e0048013001e000c00280010016323c937801480030024001825b0d660a5400080e503910006004800304b61acc1488295026a008c000800f000e00ac6478037020233d49e086ed01c20044019803880270024001802b04b61acc2d8801702025a0c376801300ce10ec0c88295052204d4008822f19ea58fc41340118006019c01580050c6a062c79780112371005e011800280270024001800f000e001400e88bb001200acb418167002602cc28640139912319c5018cae801f0024001800529be1834aaf96828017002408e8002800f011c001c009001e000c00580070062138ca4a86650796102c17682e7248a19ac09891fb04ba25c40ab802703a2323c01e803300230024b1f892300b9003e004800f0016004464780030026005627190dd097631b2009c00f0016007465940118022001c007819d0002000c005801d1966002426b94df247a004c03b87251185004e6b488c2802303e4001400f80125254001c00702ba) (ReplayFast.packedGroup 0 0x24155800900060014a4a80090022002c00780030056001412d86b3003a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41961 : (runProg 6 (evenMask 217) (s41961,get4 s41961 0) p41961).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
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
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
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
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2560 := (m.sepC 49 (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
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
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2720 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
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
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3907 := (m.poolC true [21] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3958 := (m.poolC true [52] [2, 4] 0 1 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4137 := (m.poolC true [19, 31] [2] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4241 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4345 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4409 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4501 := (m.poolC true [35, 55] [2] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 27] [57] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6529 := (m.poolC false [23, 54] [57] 0 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6553 := (m.poolC false [27, 43] [57] 0 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6637 := (m.poolC false [34, 43] [57] 0 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h31 h56 h63 h64 h74 h76 h80 h84 h90 h94 h102 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u73 := (R u90 (R u76 (R u74 Z469 74) 76) 90)
  have u78 := (R u90 (R u76 (R u74 Z478 74) 76) 90)
  have u66 := (R u90 (R u76 (R u74 Z480 74) 76) 90)
  have u106 := (R u90 (R u76 (R u74 Z482 74) 76) 90)
  have u12 := (R u76 Z546 76)
  have u26 := (R u90 Z1288 90)
  have u38 := (R u102 Z1924 102)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s41961 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3733,(R (R Z7446 u28 28) u80 80),(R u1 Z3 1)⟩,⟨Z1114,(R Z4960 u78 78),Z1114,Z1114⟩,⟨(R u102 Z1968 102),Z5620,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨Z2682,Z6717,Z2682,Z2682⟩⟩,⟨⟨(R u7 Z310 7),Z3886,(R Z7633 u28 28),(R u7 Z310 7)⟩,⟨Z1373,(R (R (R Z5070 u56 56) u84 84) u120 120),Z1373,Z1373⟩,⟨Z2191,Z5798,Z2191,Z2191⟩,⟨(R u121 Z2956 121),(R (R Z6839 u28 28) u31 31),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z615,Z4322,(R Z7756 u28 28),Z615⟩,⟨Z1650,Z5231,Z1650,Z1650⟩,⟨Z2342,Z6076,Z2342,Z2342⟩,⟨(R u126 Z3306 126),Z7009,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z922,Z4632,Z7850,Z922⟩,⟨Z1826,Z5475,Z1826,Z1826⟩,⟨(R u121 Z2538 121),Z6432,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3509,Z7273,Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3778,(R Z7470 u80 80),(R u65 Z29 65)⟩,⟨(R u71 Z1163 71),(R Z4983 u78 78),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u7 Z1995 7),(R Z5665 u106 106),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2725,Z6757,Z2725,Z2725⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4084 u78 78) u106 106),Z7673,(R u71 Z330 71)⟩,⟨(R u76 Z1426 76),(R (R (R Z5124 u56 56) u84 84) u120 120),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2226,(R (R Z5825 u56 56) u120 120),Z2226,Z2226⟩,⟨(R u57 Z3022 57),Z6858,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z705,(R (R Z4411 u56 56) u120 120),(R Z7780 u31 31),Z705⟩,⟨(R u65 Z1698 65),(R Z5270 u106 106),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2402,Z6216,Z2402,Z2402⟩,⟨Z3351,(R (R Z7193 u31 31) u80 80),Z3351,Z3351⟩⟩,⟨⟨Z971,(R (R Z4681 u56 56) u120 120),Z971,Z971⟩,⟨Z1848,Z5509,Z1848,Z1848⟩,⟨Z2598,Z6504,Z2598,Z2598⟩,⟨Z3572,(R (R Z7298 u31 31) u80 80),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3824,(R Z7526 u28 28),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1207 u56 56),(R (R Z5014 u78 78) u106 106),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2048,Z5693,Z2048,Z2048⟩,⟨(R u62 Z2781 62),(R Z6788 u80 80),(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4131 u84 84),Z7712,(R u71 Z363 71)⟩,⟨Z1490,(R Z5159 u84 84),Z1490,Z1490⟩,⟨Z2247,(R (R Z5860 u56 56) u120 120),Z2247,Z2247⟩,⟨(R (R Z3094 u28 28) u64 64),Z6879,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨Z774,Z4486,Z7808,Z774⟩,⟨(R u102 Z1744 102),Z5301,(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨(R Z2450 u127 127),Z6292,(R Z2450 u127 127),(R Z2450 u127 127)⟩,⟨Z3388,(R Z7239 u31 31),Z3388,Z3388⟩⟩,⟨⟨Z1041,(R (R Z4723 u56 56) u120 120),Z1041,Z1041⟩,⟨Z1864,(R Z5547 u106 106),Z1864,Z1864⟩,⟨Z2637,(R Z6564 u28 28),Z2637,Z2637⟩,⟨Z3620,(R Z7354 u28 28),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3864,(R Z7592 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u121 Z1274 121),(R (R (R Z5033 u56 56) u78 78) u120 120),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u57 Z2089 57),(R Z5770 u106 106),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2864,Z6813,Z2864,Z2864⟩⟩,⟨⟨(R u76 (R u74 Z574 74) 76),(R Z4184 u84 84),(R (R Z7739 u28 28) u31 31),(R u76 (R u74 Z574 74) 76)⟩,⟨Z1590,(R (R (R Z5187 u56 56) u84 84) u120 120),Z1590,Z1590⟩,⟨(R u76 Z2287 76),Z6004,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨(R u62 Z3192 62),(R Z6950 u31 31),(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨(R u65 Z854 65),(R Z4576 u106 106),Z7829,(R u65 Z854 65)⟩,⟨Z1799,Z5436,Z1799,Z1799⟩,⟨Z2485,Z6360,Z2485,Z2485⟩,⟨Z3456,(R Z7255 u28 28),Z3456,Z3456⟩⟩,⟨⟨Z1074,(R Z4925 u78 78),Z1074,Z1074⟩,⟨(R u102 Z1902 102),Z5575,(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨Z2659,Z6637,Z2659,Z2659⟩,⟨Z3689,Z7383,Z3689,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3739,(R (R Z7450 u28 28) u80 80),(R u1 Z7 1)⟩,⟨(R Z1126 u94 94),(R Z4966 u78 78),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u102 Z1973 102),Z5627,(R u102 Z1973 102),(R u102 Z1973 102)⟩,⟨Z2694,(R Z6722 u31 31),Z2694,Z2694⟩⟩,⟨⟨(R u7 Z317 7),Z3947,(R (R Z7643 u28 28) u31 31),(R u7 Z317 7)⟩,⟨Z1384,(R (R (R Z5099 u56 56) u84 84) u120 120),Z1384,Z1384⟩,⟨Z2198,(R (R Z5804 u56 56) u120 120),Z2198,Z2198⟩,⟨(R u121 Z2960 121),(R Z6843 u28 28),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z641,Z4345,(R Z7761 u28 28),Z641⟩,⟨(R (R Z1656 u80 80) u94 94),Z5238,(R (R Z1656 u80 80) u94 94),(R (R Z1656 u80 80) u94 94)⟩,⟨Z2347,Z6100,Z2347,Z2347⟩,⟨Z3319,Z7021,Z3319,Z3319⟩⟩,⟨⟨Z940,(R (R Z4640 u56 56) u120 120),Z940,Z940⟩,⟨Z1830,Z5484,Z1830,Z1830⟩,⟨(R u121 Z2547 121),Z6452,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3519,Z7277,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3784,(R Z7480 u80 80),(R u1 Z36 1)⟩,⟨(R u71 Z1171 71),(R Z4987 u78 78),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u71 Z2010 71),(R Z5670 u106 106),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R Z2741 u61 61),Z6766,(R Z2741 u61 61),(R Z2741 u61 61)⟩⟩,⟨⟨Z334,(R Z4099 u78 78),(R Z7689 u28 28),Z334⟩,⟨(R u90 Z1433 90),(R Z5131 u84 84),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2233,Z5833,Z2233,Z2233⟩,⟨(R u57 Z3032 57),Z6863,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u7 Z716 7),Z4439,(R Z7789 u31 31),(R u7 Z716 7)⟩,⟨(R u65 Z1704 65),Z5277,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u63 Z2413 63),(R Z6236 u80 80),(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3357,(R Z7198 u80 80),Z3357,Z3357⟩⟩,⟨⟨Z977,Z4688,Z977,Z977⟩,⟨Z1852,Z5514,Z1852,Z1852⟩,⟨(R Z2608 u122 122),Z6520,(R Z2608 u122 122),(R Z2608 u122 122)⟩,⟨Z3589,(R Z7306 u80 80),Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z157,Z3835,Z7547,Z157⟩,⟨(R (R Z1230 u84 84) u120 120),(R (R (R (R Z5018 u56 56) u78 78) u106 106) u120 120),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R Z2055 u56 56),(R (R Z5702 u56 56) u120 120),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u126 (R u102 Z2806 102) 126),(R Z6797 u31 31),(R u126 (R u102 Z2806 102) 126),(R u126 (R u102 Z2806 102) 126)⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4151 u84 84) u106 106),Z7717,(R u71 Z370 71)⟩,⟨(R Z1498 u94 94),(R Z5165 u84 84),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2254,Z5956,Z2254,Z2254⟩,⟨Z3114,(R Z6902 u80 80),Z3114,Z3114⟩⟩,⟨⟨(R Z783 u12 12),Z4500,Z7812,(R Z783 u12 12)⟩,⟨Z1771,(R (R Z5310 u56 56) u120 120),Z1771,Z1771⟩,⟨Z2454,(R Z6308 u80 80),Z2454,Z2454⟩,⟨Z3425,Z7243,Z3425,Z3425⟩⟩,⟨⟨Z1049,(R (R Z4908 u78 78) u84 84),Z1049,Z1049⟩,⟨Z1868,Z5553,Z1868,Z1868⟩,⟨Z2644,(R Z6580 u31 31),Z2644,Z2644⟩,⟨Z3641,(R Z7358 u28 28),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z3874,(R Z7596 u28 28),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u90 (R u74 Z1322 74) 90),(R Z5038 u78 78),(R u90 (R u74 Z1322 74) 90),(R u90 (R u74 Z1322 74) 90)⟩,⟨(R u121 Z2121 121),(R Z5777 u106 106),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R (R Z2875 u120 120) u127 127),Z6817,(R (R Z2875 u120 120) u127 127),(R (R Z2875 u120 120) u127 127)⟩⟩,⟨⟨(R u76 Z581 76),(R Z4215 u106 106),(R Z7743 u28 28),(R u76 Z581 76)⟩,⟨(R Z1602 u127 127),Z5209,(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨Z2308,Z6020,Z2308,Z2308⟩,⟨(R u126 Z3197 126),(R Z6973 u31 31),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z868,(R Z4582 u106 106),Z7833,Z868⟩,⟨Z1814,(R Z5444 u106 106),Z1814,Z1814⟩,⟨Z2497,Z6376,Z2497,Z2497⟩,⟨Z3471,(R Z7260 u31 31),Z3471,Z3471⟩⟩,⟨⟨Z1079,(R Z4930 u78 78),Z1079,Z1079⟩,⟨Z1923,(R (R Z5584 u56 56) u120 120),Z1923,Z1923⟩,⟨Z2663,Z6652,Z2663,Z2663⟩,⟨Z3696,Z7392,Z3696,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3758,(R (R Z7456 u31 31) u80 80),(R u1 Z14 1)⟩,⟨(R u7 Z1132 7),(R Z4971 u78 78),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1977,Z5636,Z1977,Z1977⟩,⟨(R (R Z2714 u84 84) u120 120),Z6727,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4056 u78 78),(R Z7649 u28 28),(R u71 Z321 71)⟩,⟨Z1389,(R Z5107 u84 84),Z1389,Z1389⟩,⟨Z2210,(R (R Z5811 u56 56) u120 120),Z2210,Z2210⟩,⟨(R (R u121 Z2964 121) u122 122),(R Z6847 u28 28),(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨(R Z651 u73 73),(R (R Z4359 u56 56) u120 120),(R Z7765 u28 28),(R Z651 u73 73)⟩,⟨(R u1 Z1666 1),Z5242,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u62 Z2358 62),Z6184,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3323,Z7033,Z3323,Z3323⟩⟩,⟨⟨Z954,Z4660,Z954,Z954⟩,⟨Z1834,Z5490,Z1834,Z1834⟩,⟨Z2560,Z6468,Z2560,Z2560⟩,⟨Z3525,Z7284,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3803,(R Z7487 u80 80),(R u1 Z42 1)⟩,⟨Z1182,(R Z4993 u78 78),Z1182,Z1182⟩,⟨(R u71 Z2018 71),(R (R Z5677 u56 56) u120 120),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2761,Z6771,Z2761,Z2761⟩⟩,⟨⟨(R u7 Z338 7),(R (R (R Z4110 u56 56) u78 78) u120 120),(R Z7693 u28 28),(R u7 Z338 7)⟩,⟨(R (R Z1469 u31 31) u61 61),(R Z5136 u84 84),(R (R Z1469 u31 31) u61 61),(R (R Z1469 u31 31) u61 61)⟩,⟨Z2238,Z5843,Z2238,Z2238⟩,⟨(R u121 Z3047 121),Z6867,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z4458 u56 56) u120 120),(R Z7796 u31 31),(R u71 Z745 71)⟩,⟨Z1726,Z5287,Z1726,Z1726⟩,⟨Z2428,Z6252,Z2428,Z2428⟩,⟨Z3375,Z7208,Z3375,Z3375⟩⟩,⟨⟨Z986,(R (R Z4700 u56 56) u120 120),Z986,Z986⟩,⟨Z1856,Z5524,Z1856,Z1856⟩,⟨Z2613,Z6532,Z2613,Z2613⟩,⟨Z3596,Z7338,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3841,(R Z7568 u28 28),(R Z165 u12 12)⟩,⟨Z1235,(R Z5023 u78 78),Z1235,Z1235⟩,⟨Z2061,(R Z5757 u106 106),Z2061,Z2061⟩,⟨(R u126 (R u102 Z2818 102) 126),Z6801,(R u126 (R u102 Z2818 102) 126),(R u126 (R u102 Z2818 102) 126)⟩⟩,⟨⟨(R Z514 u12 12),(R Z4167 u84 84),Z7728,(R Z514 u12 12)⟩,⟨(R u62 Z1515 62),(R (R (R Z5169 u56 56) u84 84) u120 120),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨Z2273,Z5976,Z2273,Z2273⟩,⟨(R Z3120 u122 122),Z6913,(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z4504 u56 56) u120 120),Z7818,(R u1 Z823 1)⟩,⟨Z1788,Z5423,Z1788,Z1788⟩,⟨Z2472,(R Z6324 u80 80),Z2472,Z2472⟩,⟨Z3441,Z7247,Z3441,Z3441⟩⟩,⟨⟨Z1056,(R (R Z4914 u78 78) u84 84),Z1056,Z1056⟩,⟨Z1885,Z5560,Z1885,Z1885⟩,⟨Z2648,(R Z6596 u31 31),Z2648,Z2648⟩,⟨Z3647,Z7370,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R Z270 u38 38),Z3878,Z7605,(R Z270 u38 38)⟩,⟨Z1355,(R (R (R Z5044 u56 56) u78 78) u120 120),Z1355,Z1355⟩,⟨Z2141,(R Z5784 u106 106),Z2141,Z2141⟩,⟨(R u57 Z2940 57),Z6823,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u76 Z592 76),Z4224,(R Z7747 u28 28),(R u76 Z592 76)⟩,⟨Z1606,Z5215,Z1606,Z1606⟩,⟨(R Z2319 u61 61),(R Z6044 u80 80),(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨(R u126 Z3207 126),(R (R Z6992 u28 28) u31 31),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R Z888 u26 26),Z4604,Z7838,(R Z888 u26 26)⟩,⟨Z1818,(R Z5465 u106 106),Z1818,Z1818⟩,⟨(R Z2504 u80 80),Z6404,(R Z2504 u80 80),(R Z2504 u80 80)⟩,⟨Z3489,(R Z7264 u31 31),Z3489,Z3489⟩⟩,⟨⟨Z1098,(R (R (R Z4934 u56 56) u78 78) u120 120),Z1098,Z1098⟩,⟨(R u102 Z1954 102),(R (R Z5595 u56 56) u120 120),(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨Z2668,Z6672,Z2668,Z2668⟩,⟨Z3712,(R (R Z7434 u28 28) u80 80),Z3712,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3763,(R Z7463 u80 80),(R u1 Z18 1)⟩,⟨(R u7 Z1145 7),(R (R (R Z4976 u56 56) u78 78) u120 120),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u7 Z1987 7),(R (R Z5647 u56 56) u120 120),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R Z2718 u84 84) u120 120),Z6752,(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4067 u78 78),Z7663,(R u71 Z326 71)⟩,⟨Z1393,(R (R (R Z5112 u56 56) u84 84) u120 120),Z1393,Z1393⟩,⟨Z2220,Z5818,Z2220,Z2220⟩,⟨Z3018,(R Z6853 u31 31),Z3018,Z3018⟩⟩,⟨⟨Z667,Z4391,(R Z7769 u31 31),Z667⟩,⟨(R u65 Z1689 65),Z5249,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u126 Z2377 126),(R Z6200 u31 31),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3333,Z7186,Z3333,Z3333⟩⟩,⟨⟨(R Z966 u84 84),Z4666,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1838,Z5499,Z1838,Z1838⟩,⟨Z2582,Z6492,Z2582,Z2582⟩,⟨Z3545,Z7289,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3809,(R Z7512 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1193,(R (R (R Z4999 u56 56) u78 78) u120 120),Z1193,Z1193⟩,⟨(R u71 Z2023 71),(R (R Z5684 u56 56) u120 120),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2770,(R Z6780 u80 80),Z2770,Z2770⟩⟩,⟨⟨(R u7 Z342 7),(R Z4116 u78 78),(R Z7701 u31 31),(R u7 Z342 7)⟩,⟨(R (R Z1473 u31 31) u61 61),(R (R Z5153 u84 84) u106 106),(R (R Z1473 u31 31) u61 61),(R (R Z1473 u31 31) u61 61)⟩,⟨Z2242,(R (R Z5850 u56 56) u120 120),Z2242,Z2242⟩,⟨(R u121 Z3060 121),Z6874,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u71 Z751 71),(R Z4474 u106 106),Z7800,(R u71 Z751 71)⟩,⟨(R Z1735 u38 38),Z5292,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2438,Z6272,Z2438,Z2438⟩,⟨Z3382,Z7223,Z3382,Z3382⟩⟩,⟨⟨Z1023,(R (R Z4712 u56 56) u120 120),Z1023,Z1023⟩,⟨Z1860,(R Z5542 u106 106),Z1860,Z1860⟩,⟨Z2623,(R Z6552 u28 28),Z2623,Z2623⟩,⟨Z3616,Z7346,Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z194,Z3860,(R (R Z7588 u28 28) u31 31),Z194⟩,⟨(R u57 Z1253 57),(R Z5029 u78 78),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2074,(R Z5762 u106 106),Z2074,Z2074⟩,⟨(R u63 Z2840 63),(R Z6809 u31 31),(R u63 Z2840 63),(R u63 Z2840 63)⟩⟩,⟨⟨(R u76 Z525 76),(R (R (R Z4178 u56 56) u84 84) u120 120),(R (R Z7735 u28 28) u31 31),(R u76 Z525 76)⟩,⟨Z1581,(R (R (R Z5175 u56 56) u84 84) u120 120),Z1581,Z1581⟩,⟨(R u76 Z2277 76),(R Z5989 u28 28),(R u76 Z2277 76),(R u76 Z2277 76)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6931,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u65 Z847 65),(R Z4560 u106 106),Z7825,(R u65 Z847 65)⟩,⟨Z1792,Z5431,Z1792,Z1792⟩,⟨(R Z2479 u64 64),(R Z6344 u80 80),(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3449,(R Z7251 u28 28),Z3449,Z3449⟩⟩,⟨⟨Z1067,(R (R Z4919 u78 78) u84 84),Z1067,Z1067⟩,⟨Z1897,Z5564,Z1897,Z1897⟩,⟨Z2655,Z6620,Z2655,Z2655⟩,⟨Z3663,Z7378,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u7 Z302 7),Z3882,Z7615,(R u7 Z302 7)⟩,⟨(R (R Z1364 u28 28) u31 31),(R (R (R Z5054 u56 56) u78 78) u120 120),(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,⟨(R Z2160 u10 10),Z5792,(R Z2160 u10 10),(R Z2160 u10 10)⟩,⟨(R u57 Z2947 57),Z6831,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z605,(R (R Z4242 u56 56) u120 120),(R Z7751 u28 28),Z605⟩,⟨(R (R Z1632 u28 28) u64 64),Z5226,(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨Z2332,Z6060,Z2332,Z2332⟩,⟨(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64),(R Z6997 u28 28),(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u90 Z908 90),Z4622,Z7845,(R u90 Z908 90)⟩,⟨Z1822,(R Z5469 u106 106),Z1822,Z1822⟩,⟨(R u57 Z2509 57),(R Z6416 u31 31),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3501,Z7269,Z3501,Z3501⟩⟩,⟨⟨Z1103,(R (R Z4956 u78 78) u106 106),Z1103,Z1103⟩,⟨(R u102 Z1962 102),(R Z5613 u106 106),(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨Z2675,Z6688,Z2675,Z2675⟩,⟨Z3718,(R Z7441 u80 80),Z3718,Z3718⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3735,(R (R Z7447 u28 28) u80 80),(R u1 Z4 1)⟩,⟨Z1115,(R Z4961 u78 78),Z1115,Z1115⟩,⟨(R u102 Z1969 102),(R (R Z5622 u56 56) u120 120),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨Z2686,Z6718,Z2686,Z2686⟩⟩,⟨⟨(R u7 Z314 7),Z3907,(R Z7634 u31 31),(R u7 Z314 7)⟩,⟨Z1375,(R Z5094 u84 84),Z1375,Z1375⟩,⟨Z2194,(R (R Z5799 u56 56) u120 120),Z2194,Z2194⟩,⟨(R u121 Z2957 121),(R Z6840 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z618,(R Z4332 u106 106),(R Z7757 u28 28),Z618⟩,⟨(R (R Z1653 u80 80) u94 94),(R (R Z5232 u56 56) u120 120),(R (R Z1653 u80 80) u94 94),(R (R Z1653 u80 80) u94 94)⟩,⟨Z2344,Z6080,Z2344,Z2344⟩,⟨(R (R Z3315 u120 120) u127 127),Z7012,(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨Z926,Z4635,Z7851,Z926⟩,⟨Z1827,(R (R Z5478 u56 56) u120 120),Z1827,Z1827⟩,⟨(R u121 Z2541 121),Z6436,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3510,Z7274,Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3780,(R Z7473 u80 80),(R u65 Z30 65)⟩,⟨(R u71 Z1165 71),(R Z4984 u78 78),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u7 Z1996 7),(R Z5666 u106 106),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2726,Z6758,Z2726,Z2726⟩⟩,⟨⟨(R u71 Z331 71),(R Z4086 u78 78),Z7678,(R u71 Z331 71)⟩,⟨Z1427,(R Z5125 u84 84),Z1427,Z1427⟩,⟨Z2228,Z5828,Z2228,Z2228⟩,⟨(R u63 (R u57 Z3029 57) 63),Z6859,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4412 u56 56) u120 120),(R Z7781 u31 31),(R u7 Z707 7)⟩,⟨(R u65 Z1700 65),(R Z5272 u106 106),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u63 Z2404 63),Z6224,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3352,(R Z7194 u80 80),Z3352,Z3352⟩⟩,⟨⟨Z973,(R (R Z4682 u56 56) u120 120),Z973,Z973⟩,⟨Z1849,(R Z5511 u106 106),Z1849,Z1849⟩,⟨Z2599,Z6508,Z2599,Z2599⟩,⟨Z3574,(R Z7300 u80 80),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3825,(R Z7528 u28 28),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1210,(R (R Z5015 u78 78) u106 106),Z1210,Z1210⟩,⟨(R Z2052 u38 38),(R (R Z5695 u56 56) u120 120),(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R u62 Z2790 62),(R Z6789 u80 80),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4137 u84 84),Z7713,(R u71 Z364 71)⟩,⟨(R Z1495 u94 94),(R Z5160 u84 84),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2248,(R (R Z5863 u56 56) u120 120),Z2248,Z2248⟩,⟨(R (R Z3097 u28 28) u64 64),Z6881,(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R Z779 u12 12),Z4490,Z7809,(R Z779 u12 12)⟩,⟨(R u102 Z1750 102),(R (R Z5304 u56 56) u120 120),(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R Z2451 u127 127),(R Z6296 u80 80),(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3390,Z7240,Z3390,Z3390⟩⟩,⟨⟨Z1044,(R (R Z4724 u56 56) u120 120),Z1044,Z1044⟩,⟨Z1865,(R (R (R Z5548 u56 56) u106 106) u120 120),Z1865,Z1865⟩,⟨Z2640,(R Z6568 u28 28),Z2640,Z2640⟩,⟨Z3632,(R Z7355 u28 28),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3866,(R Z7593 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u121 Z1276 121),(R Z5034 u78 78),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u57 Z2091 57),(R (R (R Z5771 u56 56) u106 106) u120 120),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R (R Z2872 u120 120) u127 127),Z6814,(R (R Z2872 u120 120) u127 127),(R (R Z2872 u120 120) u127 127)⟩⟩,⟨⟨(R u76 (R u74 Z575 74) 76),Z4195,(R (R Z7740 u28 28) u31 31),(R u76 (R u74 Z575 74) 76)⟩,⟨Z1591,(R Z5188 u84 84),Z1591,Z1591⟩,⟨(R u76 Z2288 76),Z6008,(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨(R u62 Z3193 62),Z6959,(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨(R u65 Z856 65),(R (R (R Z4578 u56 56) u106 106) u120 120),Z7830,(R u65 Z856 65)⟩,⟨Z1802,Z5437,Z1802,Z1802⟩,⟨Z2486,(R Z6364 u28 28),Z2486,Z2486⟩,⟨Z3458,(R Z7256 u28 28),Z3458,Z3458⟩⟩,⟨⟨Z1075,(R (R Z4927 u78 78) u106 106),Z1075,Z1075⟩,⟨(R u102 Z1903 102),Z5577,(R u102 Z1903 102),(R u102 Z1903 102)⟩,⟨Z2660,Z6640,Z2660,Z2660⟩,⟨Z3690,Z7388,Z3690,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3741,(R (R Z7451 u28 28) u80 80),(R u1 Z11 1)⟩,⟨(R Z1127 u94 94),(R Z4967 u78 78),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u102 Z1974 102),Z5628,(R u102 Z1974 102),(R u102 Z1974 102)⟩,⟨Z2695,Z6723,Z2695,Z2695⟩⟩,⟨⟨(R u71 Z318 71),Z3958,(R Z7645 u28 28),(R u71 Z318 71)⟩,⟨Z1385,(R Z5103 u84 84),Z1385,Z1385⟩,⟨Z2204,Z5805,Z2204,Z2204⟩,⟨(R u121 Z2961 121),(R Z6844 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R (R Z646 u73 73) u78 78),Z4348,(R Z7762 u28 28),(R (R Z646 u73 73) u78 78)⟩,⟨(R (R Z1658 u80 80) u94 94),Z5239,(R (R Z1658 u80 80) u94 94),(R (R Z1658 u80 80) u94 94)⟩,⟨Z2348,Z6172,Z2348,Z2348⟩,⟨Z3320,Z7028,Z3320,Z3320⟩⟩,⟨⟨Z941,Z4644,Z941,Z941⟩,⟨Z1831,(R (R Z5485 u56 56) u120 120),Z1831,Z1831⟩,⟨(R u121 Z2548 121),(R Z6456 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3521,Z7280,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3789,(R Z7482 u80 80),(R u1 Z38 1)⟩,⟨(R u71 Z1172 71),(R (R (R Z4988 u56 56) u78 78) u120 120),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u71 Z2012 71),Z5672,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R Z2744 u61 61),Z6767,(R Z2744 u61 61),(R Z2744 u61 61)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4100 u78 78),(R Z7690 u28 28),(R u7 Z335 7)⟩,⟨(R u90 (R u76 Z1436 76) 90),(R Z5132 u84 84),(R u90 (R u76 Z1436 76) 90),(R u90 (R u76 Z1436 76) 90)⟩,⟨Z2234,(R (R Z5835 u56 56) u120 120),Z2234,Z2234⟩,⟨(R u57 Z3033 57),Z6864,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z720 7),Z4443,(R Z7791 u31 31),(R u7 Z720 7)⟩,⟨Z1706,Z5278,Z1706,Z1706⟩,⟨(R u63 Z2415 63),Z6240,(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3359,(R Z7199 u80 80),Z3359,Z3359⟩⟩,⟨⟨Z980,Z4696,Z980,Z980⟩,⟨Z1853,Z5515,Z1853,Z1853⟩,⟨(R Z2610 u122 122),Z6524,(R Z2610 u122 122),(R Z2610 u122 122)⟩,⟨Z3591,(R Z7322 u28 28),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3837,Z7548,(R Z162 u12 12)⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R Z5019 u78 78) u106 106),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R (R Z2056 u38 38) u56 56),(R (R Z5705 u56 56) u120 120),(R (R Z2056 u38 38) u56 56),(R (R Z2056 u38 38) u56 56)⟩,⟨(R u126 Z2807 126),Z6798,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R Z386 u80 80),(R Z4154 u84 84),Z7723,(R Z386 u80 80)⟩,⟨(R u62 Z1504 62),(R Z5166 u84 84),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨Z2256,Z5964,Z2256,Z2256⟩,⟨Z3117,Z6909,Z3117,Z3117⟩⟩,⟨⟨Z811,(R (R Z4501 u56 56) u120 120),Z7813,Z811⟩,⟨Z1773,Z5418,Z1773,Z1773⟩,⟨Z2459,(R (R Z6312 u28 28) u80 80),Z2459,Z2459⟩,⟨Z3427,Z7244,Z3427,Z3427⟩⟩,⟨⟨Z1051,(R (R (R Z4911 u78 78) u84 84) u106 106),Z1051,Z1051⟩,⟨Z1869,Z5555,Z1869,Z1869⟩,⟨Z2645,(R Z6584 u31 31),Z2645,Z2645⟩,⟨Z3642,(R Z7359 u28 28),Z3642,Z3642⟩⟩⟩,⟨⟨⟨Z247,Z3875,(R Z7598 u31 31),Z247⟩,⟨(R u90 (R u74 Z1328 74) 90),(R (R (R Z5039 u56 56) u78 78) u120 120),(R u90 (R u74 Z1328 74) 90),(R u90 (R u74 Z1328 74) 90)⟩,⟨(R u121 Z2123 121),(R Z5779 u106 106),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R (R Z2876 u120 120) u127 127),(R Z6819 u28 28),(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨(R u76 (R u74 Z586 74) 76),(R Z4216 u106 106),(R Z7744 u28 28),(R u76 (R u74 Z586 74) 76)⟩,⟨(R Z1603 u127 127),Z5210,(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨Z2310,Z6024,Z2310,Z2310⟩,⟨(R u126 Z3198 126),Z6975,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z877,Z4590,Z7834,Z877⟩,⟨Z1815,Z5447,Z1815,Z1815⟩,⟨Z2501,Z6380,Z2501,Z2501⟩,⟨Z3472,(R Z7261 u31 31),Z3472,Z3472⟩⟩,⟨⟨Z1082,(R Z4931 u78 78),Z1082,Z1082⟩,⟨(R u102 Z1951 102),(R Z5588 u106 106),(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨Z2664,Z6656,Z2664,Z2664⟩,⟨Z3707,Z7393,Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3759,(R (R Z7457 u31 31) u80 80),(R u1 Z15 1)⟩,⟨(R u7 Z1135 7),(R Z4972 u78 78),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1981 7),Z5639,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R Z2715 u84 84) u120 120),Z6748,(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4062 u78 78),(R Z7650 u28 28),(R u71 Z322 71)⟩,⟨Z1390,(R Z5108 u84 84),Z1390,Z1390⟩,⟨Z2212,Z5812,Z2212,Z2212⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z6849 u31 31),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z654,(R (R Z4360 u56 56) u120 120),(R Z7766 u28 28),Z654⟩,⟨(R u1 Z1672 1),Z5243,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u62 Z2360 62),Z6188,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3324,(R Z7178 u28 28),Z3324,Z3324⟩⟩,⟨⟨Z958,(R (R Z4662 u56 56) u120 120),Z958,Z958⟩,⟨Z1835,(R (R Z5491 u56 56) u120 120),Z1835,Z1835⟩,⟨Z2566,Z6472,Z2566,Z2566⟩,⟨Z3528,Z7286,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3805,(R Z7491 u28 28),(R u1 Z45 1)⟩,⟨Z1183,(R Z4994 u78 78),Z1183,Z1183⟩,⟨(R u71 Z2019 71),Z5678,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2766,Z6772,Z2766,Z2766⟩⟩,⟨⟨(R u7 Z339 7),(R (R (R Z4111 u56 56) u78 78) u120 120),(R Z7694 u28 28),(R u7 Z339 7)⟩,⟨(R (R Z1470 u31 31) u61 61),(R (R Z5149 u84 84) u106 106),(R (R Z1470 u31 31) u61 61),(R (R Z1470 u31 31) u61 61)⟩,⟨Z2239,(R (R Z5844 u56 56) u120 120),Z2239,Z2239⟩,⟨(R u121 Z3048 121),Z6868,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z4459 u56 56) u120 120),Z7797,(R u71 Z746 71)⟩,⟨Z1727,Z5288,Z1727,Z1727⟩,⟨Z2431,(R Z6256 u28 28),Z2431,Z2431⟩,⟨Z3376,Z7211,Z3376,Z3376⟩⟩,⟨⟨Z989,Z4704,Z989,Z989⟩,⟨Z1857,Z5525,Z1857,Z1857⟩,⟨Z2616,(R (R Z6536 u28 28) u31 31),Z2616,Z2616⟩,⟨Z3613,Z7339,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),Z3854,(R Z7569 u31 31),(R Z166 u12 12)⟩,⟨(R u57 Z1248 57),(R Z5024 u78 78),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u102 Z2067 102),(R (R (R Z5758 u56 56) u106 106) u120 120),(R u102 Z2067 102),(R u102 Z2067 102)⟩,⟨Z2825,Z6802,Z2825,Z2825⟩⟩,⟨⟨(R Z515 u12 12),(R Z4168 u84 84),Z7729,(R Z515 u12 12)⟩,⟨(R u62 Z1516 62),(R Z5172 u84 84),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨Z2274,Z5980,Z2274,Z2274⟩,⟨(R Z3121 u122 122),Z6914,(R Z3121 u122 122),(R Z3121 u122 122)⟩⟩,⟨⟨(R u65 Z840 65),Z4506,Z7822,(R u65 Z840 65)⟩,⟨Z1789,Z5425,Z1789,Z1789⟩,⟨(R Z2475 u64 64),(R Z6328 u80 80),(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3443,(R (R Z7248 u28 28) u31 31),Z3443,Z3443⟩⟩,⟨⟨Z1058,(R (R Z4916 u78 78) u84 84),Z1058,Z1058⟩,⟨(R Z1893 u38 38),Z5561,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2649,(R Z6600 u31 31),Z2649,Z2649⟩,⟨Z3649,Z7372,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R Z271 u38 38),Z3879,Z7608,(R Z271 u38 38)⟩,⟨Z1361,(R (R (R Z5048 u56 56) u78 78) u120 120),Z1361,Z1361⟩,⟨Z2147,(R (R (R Z5786 u56 56) u106 106) u120 120),Z2147,Z2147⟩,⟨(R u57 Z2941 57),Z6826,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R (R u76 Z597 76) u80 80),Z4228,(R Z7748 u28 28),(R (R u76 Z597 76) u80 80)⟩,⟨(R (R (R Z1628 u28 28) u31 31) u64 64),(R (R Z5219 u56 56) u120 120),(R (R (R Z1628 u28 28) u31 31) u64 64),(R (R (R Z1628 u28 28) u31 31) u64 64)⟩,⟨(R Z2320 u61 61),Z6048,(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨(R u126 (R (R Z3210 u94 94) u122 122) 126),(R Z6993 u28 28),(R u126 (R (R Z3210 u94 94) u122 122) 126),(R u126 (R (R Z3210 u94 94) u122 122) 126)⟩⟩,⟨⟨(R u90 Z895 90),(R (R Z4610 u56 56) u120 120),Z7839,(R u90 Z895 90)⟩,⟨Z1819,(R Z5466 u106 106),Z1819,Z1819⟩,⟨(R Z2505 u80 80),Z6408,(R Z2505 u80 80),(R Z2505 u80 80)⟩,⟨Z3495,Z7265,Z3495,Z3495⟩⟩,⟨⟨Z1100,(R Z4935 u78 78),Z1100,Z1100⟩,⟨(R u102 Z1955 102),Z5596,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨Z2669,Z6676,Z2669,Z2669⟩,⟨Z3713,(R Z7436 u80 80),Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3764,(R Z7464 u80 80),(R u65 Z24 65)⟩,⟨(R u7 Z1148 7),(R Z4979 u78 78),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u7 Z1990 7),(R (R Z5650 u56 56) u120 120),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2719,(R Z6754 u28 28),Z2719,Z2719⟩⟩,⟨⟨(R u71 Z327 71),(R Z4071 u78 78),Z7668,(R u71 Z327 71)⟩,⟨(R u90 Z1421 90),(R Z5118 u84 84),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2222,Z5819,Z2222,Z2222⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z6855 u31 31),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R Z675 u10 10),Z4392,(R Z7777 u31 31),(R Z675 u10 10)⟩,⟨(R u65 Z1692 65),(R (R Z5255 u56 56) u120 120),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u126 (R u102 Z2382 102) 126),Z6204,(R u126 (R u102 Z2382 102) 126),(R u126 (R u102 Z2382 102) 126)⟩,⟨Z3337,Z7187,Z3337,Z3337⟩⟩,⟨⟨(R Z967 u84 84),Z4668,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1845,(R (R Z5500 u56 56) u120 120),Z1845,Z1845⟩,⟨Z2585,(R Z6493 u28 28),Z2585,Z2585⟩,⟨Z3547,Z7292,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3811,(R Z7513 u31 31),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1199,(R Z5000 u78 78),Z1199,Z1199⟩,⟨Z2024,Z5689,Z2024,Z2024⟩,⟨Z2771,(R (R Z6783 u28 28) u80 80),Z2771,Z2771⟩⟩,⟨⟨(R u7 Z343 7),(R Z4122 u84 84),Z7705,(R u7 Z343 7)⟩,⟨Z1484,(R (R (R (R Z5154 u56 56) u84 84) u106 106) u120 120),Z1484,Z1484⟩,⟨Z2243,(R (R Z5854 u56 56) u120 120),Z2243,Z2243⟩,⟨Z3071,Z6875,Z3071,Z3071⟩⟩,⟨⟨(R Z754 u80 80),Z4477,Z7801,(R Z754 u80 80)⟩,⟨(R Z1738 u38 38),Z5294,(R Z1738 u38 38),(R Z1738 u38 38)⟩,⟨Z2440,Z6276,Z2440,Z2440⟩,⟨Z3384,Z7227,Z3384,Z3384⟩⟩,⟨⟨Z1032,Z4716,Z1032,Z1032⟩,⟨Z1861,(R Z5543 u106 106),Z1861,Z1861⟩,⟨Z2632,(R Z6553 u28 28),Z2632,Z2632⟩,⟨Z3617,Z7348,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3861,(R Z7589 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R Z5030 u78 78),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨(R Z2081 u120 120),(R Z5763 u106 106),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u63 Z2842 63),Z6810,(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨(R u76 Z526 76),(R (R (R Z4179 u56 56) u84 84) u120 120),(R (R Z7736 u28 28) u31 31),(R u76 Z526 76)⟩,⟨Z1582,(R (R (R Z5180 u56 56) u84 84) u120 120),Z1582,Z1582⟩,⟨(R u76 Z2278 76),(R Z5992 u28 28),(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z6939 u80 80),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u65 Z849 65),(R Z4562 u106 106),Z7826,(R u65 Z849 65)⟩,⟨Z1793,(R Z5433 u106 106),Z1793,Z1793⟩,⟨(R Z2480 u64 64),(R Z6348 u80 80),(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3451,(R Z7252 u28 28),Z3451,Z3451⟩⟩,⟨⟨Z1070,(R Z4922 u78 78),Z1070,Z1070⟩,⟨(R u102 Z1898 102),Z5566,(R u102 Z1898 102),(R u102 Z1898 102)⟩,⟨Z2656,Z6628,Z2656,Z2656⟩,⟨Z3665,Z7379,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u7 Z305 7),Z3883,Z7623,(R u7 Z305 7)⟩,⟨(R Z1365 u28 28),(R (R Z5063 u84 84) u106 106),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R Z2161 u10 10),(R (R Z5793 u56 56) u120 120),(R Z2161 u10 10),(R Z2161 u10 10)⟩,⟨(R (R u57 Z2948 57) u61 61),Z6832,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨Z606,(R (R Z4243 u56 56) u120 120),(R Z7752 u28 28),Z606⟩,⟨Z1637,Z5227,Z1637,Z1637⟩,⟨Z2334,(R Z6064 u28 28),Z2334,Z2334⟩,⟨(R u63 (R (R Z3237 u31 31) u61 61) 63),(R Z6998 u28 28),(R u63 (R (R Z3237 u31 31) u61 61) 63),(R u63 (R (R Z3237 u31 31) u61 61) 63)⟩⟩,⟨⟨(R (R Z913 u66 66) u84 84),Z4623,Z7847,(R (R Z913 u66 66) u84 84)⟩,⟨Z1823,(R (R (R Z5470 u56 56) u106 106) u120 120),Z1823,Z1823⟩,⟨(R u57 Z2512 57),Z6420,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3503,Z7270,Z3503,Z3503⟩⟩,⟨⟨Z1105,(R Z4957 u78 78),Z1105,Z1105⟩,⟨(R u102 Z1963 102),(R (R (R Z5614 u56 56) u106 106) u120 120),(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨Z2676,Z6708,Z2676,Z2676⟩,⟨Z3722,(R Z7443 u80 80),Z3722,Z3722⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3737,(R (R Z7448 u28 28) u80 80),(R u1 Z5 1)⟩,⟨(R Z1123 u94 94),(R (R (R Z4963 u56 56) u78 78) u120 120),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u102 Z1971 102),Z5625,(R u102 Z1971 102),(R u102 Z1971 102)⟩,⟨(R Z2689 u56 56),Z6719,(R Z2689 u56 56),(R Z2689 u56 56)⟩⟩,⟨⟨(R u7 Z315 7),Z3927,Z7636,(R u7 Z315 7)⟩,⟨Z1378,(R Z5096 u84 84),Z1378,Z1378⟩,⟨Z2196,Z5800,Z2196,Z2196⟩,⟨(R u121 Z2958 121),(R Z6841 u28 28),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z620,Z4334,(R Z7759 u28 28),Z620⟩,⟨(R Z1654 u94 94),Z5235,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨Z2345,Z6084,Z2345,Z2345⟩,⟨Z3317,Z7017,Z3317,Z3317⟩⟩,⟨⟨Z935,Z4636,Z935,Z935⟩,⟨Z1828,Z5482,Z1828,Z1828⟩,⟨(R u121 Z2542 121),Z6440,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3512,Z7275,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3782,(R Z7478 u80 80),(R u65 Z33 65)⟩,⟨(R u71 Z1167 71),(R Z4985 u78 78),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u7 Z1997 7),(R Z5668 u106 106),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2735,Z6760,Z2735,Z2735⟩⟩,⟨⟨(R u71 Z332 71),(R Z4091 u78 78),Z7684,(R u71 Z332 71)⟩,⟨(R u76 Z1430 76),(R (R Z5128 u84 84) u106 106),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2230,(R (R Z5829 u56 56) u120 120),Z2230,Z2230⟩,⟨(R u63 (R u57 Z3030 57) 63),Z6860,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R u7 Z710 7),Z4416,(R Z7787 u31 31),(R u7 Z710 7)⟩,⟨(R u65 Z1701 65),(R Z5273 u106 106),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u63 Z2407 63),Z6228,(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3353,(R Z7195 u80 80),Z3353,Z3353⟩⟩,⟨⟨Z974,(R (R Z4683 u56 56) u120 120),Z974,Z974⟩,⟨Z1850,Z5512,Z1850,Z1850⟩,⟨Z2602,Z6512,Z2602,Z2602⟩,⟨Z3575,(R Z7302 u80 80),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3830,(R Z7529 u28 28),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1222,(R (R Z5016 u78 78) u106 106),Z1222,Z1222⟩,⟨(R (R Z2053 u38 38) u56 56),Z5696,(R (R Z2053 u38 38) u56 56),(R (R Z2053 u38 38) u56 56)⟩,⟨(R (R Z2795 u38 38) u56 56),Z6794,(R (R Z2795 u38 38) u56 56),(R (R Z2795 u38 38) u56 56)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4138 u84 84),Z7714,(R u71 Z366 71)⟩,⟨(R Z1496 u94 94),(R Z5161 u84 84),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2250,(R (R Z5866 u56 56) u120 120),Z2250,Z2250⟩,⟨Z3102,Z6882,Z3102,Z3102⟩⟩,⟨⟨(R Z780 u12 12),Z4494,Z7810,(R Z780 u12 12)⟩,⟨(R (R Z1762 u66 66) u106 106),(R (R Z5307 u56 56) u120 120),(R (R Z1762 u66 66) u106 106),(R (R Z1762 u66 66) u106 106)⟩,⟨(R Z2452 u127 127),(R Z6300 u80 80),(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3422,Z7241,Z3422,Z3422⟩⟩,⟨⟨Z1046,(R (R Z4906 u78 78) u84 84),Z1046,Z1046⟩,⟨Z1866,Z5551,Z1866,Z1866⟩,⟨Z2642,(R Z6572 u31 31),Z2642,Z2642⟩,⟨Z3633,(R Z7356 u28 28),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z3868,(R Z7594 u28 28),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u121 Z1279 121),(R Z5036 u78 78),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u57 Z2093 57),(R Z5772 u106 106),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R (R Z2873 u120 120) u127 127),Z6815,(R (R Z2873 u120 120) u127 127),(R (R Z2873 u120 120) u127 127)⟩⟩,⟨⟨(R u76 (R u74 Z576 74) 76),Z4196,(R Z7741 u28 28),(R u76 (R u74 Z576 74) 76)⟩,⟨Z1600,(R (R (R Z5190 u56 56) u84 84) u120 120),Z1600,Z1600⟩,⟨(R Z2289 u106 106),Z6012,(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R (R u62 (R Z3194 u61 61) 62) u64 64),(R Z6961 u28 28),(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩⟩,⟨⟨Z859,(R (R (R Z4579 u56 56) u106 106) u120 120),Z7831,Z859⟩,⟨Z1805,Z5438,Z1805,Z1805⟩,⟨Z2488,(R Z6368 u31 31),Z2488,Z2488⟩,⟨Z3469,(R Z7257 u31 31),Z3469,Z3469⟩⟩,⟨⟨Z1076,(R Z4928 u78 78),Z1076,Z1076⟩,⟨(R u102 Z1905 102),(R (R Z5578 u56 56) u120 120),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨Z2661,Z6644,Z2661,Z2661⟩,⟨Z3691,Z7389,Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3754,(R (R Z7452 u28 28) u80 80),(R u1 Z12 1)⟩,⟨(R Z1128 u94 94),(R (R Z4969 u78 78) u106 106),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u102 Z1975 102),(R (R Z5629 u56 56) u120 120),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨Z2700,Z6724,Z2700,Z2700⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z3963 u56 56) u120 120),(R Z7646 u28 28),(R u71 Z319 71)⟩,⟨Z1386,(R (R Z5105 u84 84) u106 106),Z1386,Z1386⟩,⟨Z2207,Z5807,Z2207,Z2207⟩,⟨(R u121 Z2962 121),(R Z6845 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R (R Z647 u73 73) u78 78),Z4356,(R Z7763 u28 28),(R (R Z647 u73 73) u78 78)⟩,⟨Z1659,Z5240,Z1659,Z1659⟩,⟨(R u62 Z2351 62),(R Z6176 u80 80),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3321,Z7031,Z3321,Z3321⟩⟩,⟨⟨Z942,Z4654,Z942,Z942⟩,⟨Z1832,Z5488,Z1832,Z1832⟩,⟨(R u121 Z2550 121),(R Z6460 u31 31),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3522,Z7281,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3799,(R Z7483 u80 80),(R u1 Z39 1)⟩,⟨(R u71 Z1174 71),(R Z4989 u78 78),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u71 Z2013 71),Z5673,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R Z2745 u61 61),(R Z6769 u28 28),(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4107 u78 78),(R Z7691 u28 28),(R u7 Z336 7)⟩,⟨(R u76 Z1439 76),(R Z5133 u84 84),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2236,(R (R Z5840 u56 56) u120 120),Z2236,Z2236⟩,⟨(R u57 Z3034 57),Z6865,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u7 Z723 7),Z4447,(R Z7792 u31 31),(R u7 Z723 7)⟩,⟨Z1712,Z5279,Z1712,Z1712⟩,⟨(R u63 Z2417 63),Z6244,(R u63 Z2417 63),(R u63 Z2417 63)⟩,⟨Z3372,(R Z7200 u80 80),Z3372,Z3372⟩⟩,⟨⟨Z982,(R (R Z4698 u56 56) u120 120),Z982,Z982⟩,⟨Z1854,(R (R Z5518 u56 56) u120 120),Z1854,Z1854⟩,⟨(R Z2611 u122 122),Z6528,(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3593,(R Z7333 u28 28),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3839,Z7557,(R Z163 u12 12)⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z5021 u78 78),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R u102 Z2057 102),(R Z5754 u106 106),(R u102 Z2057 102),(R u102 Z2057 102)⟩,⟨(R u126 (R u102 Z2815 102) 126),Z6799,(R u126 (R u102 Z2815 102) 126),(R u126 (R u102 Z2815 102) 126)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4162 u84 84),Z7726,(R u1 Z398 1)⟩,⟨(R u62 Z1509 62),(R Z5167 u84 84),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2259,Z5968,Z2259,Z2259⟩,⟨(R Z3118 u122 122),Z6910,(R Z3118 u122 122),(R Z3118 u122 122)⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4502 u56 56) u120 120),Z7814,(R u1 Z814 1)⟩,⟨Z1782,Z5419,Z1782,Z1782⟩,⟨Z2461,(R (R Z6316 u31 31) u80 80),Z2461,Z2461⟩,⟨Z3428,Z7245,Z3428,Z3428⟩⟩,⟨⟨Z1053,(R (R Z4912 u78 78) u84 84),Z1053,Z1053⟩,⟨Z1870,(R (R Z5556 u56 56) u120 120),Z1870,Z1870⟩,⟨Z2646,(R Z6588 u31 31),Z2646,Z2646⟩,⟨Z3644,(R Z7360 u28 28),Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z268,Z3876,(R Z7603 u31 31),Z268⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),(R Z5040 u78 78),(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨(R u121 Z2126 121),(R (R (R Z5780 u56 56) u106 106) u120 120),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R Z2877 u127 127),(R Z6820 u31 31),(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨(R u76 (R u74 Z587 74) 76),Z4220,(R Z7745 u28 28),(R u76 (R u74 Z587 74) 76)⟩,⟨(R Z1604 u127 127),(R Z5212 u106 106),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R Z2316 u61 61),Z6028,(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨(R u126 Z3201 126),(R Z6983 u31 31),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R Z885 u26 26),Z4594,Z7835,(R Z885 u26 26)⟩,⟨Z1816,(R (R Z5451 u56 56) u120 120),Z1816,Z1816⟩,⟨(R Z2502 u80 80),Z6392,(R Z2502 u80 80),(R Z2502 u80 80)⟩,⟨Z3475,(R Z7262 u31 31),Z3475,Z3475⟩⟩,⟨⟨Z1088,(R Z4932 u78 78),Z1088,Z1088⟩,⟨(R u102 Z1952 102),Z5591,(R u102 Z1952 102),(R u102 Z1952 102)⟩,⟨Z2665,Z6660,Z2665,Z2665⟩,⟨Z3708,(R (R Z7413 u28 28) u80 80),Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3760,(R (R Z7458 u31 31) u80 80),(R u1 Z16 1)⟩,⟨(R u7 Z1139 7),(R Z4973 u78 78),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1984 7),(R (R Z5640 u56 56) u120 120),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R Z2716 u84 84),Z6750,(R Z2716 u84 84),(R Z2716 u84 84)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4063 u78 78),(R Z7659 u31 31),(R u71 Z324 71)⟩,⟨Z1391,(R Z5110 u84 84),Z1391,Z1391⟩,⟨Z2213,(R (R Z5814 u56 56) u120 120),Z2213,Z2213⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z6850 u31 31),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z655,Z4364,(R Z7767 u28 28),Z655⟩,⟨(R u1 Z1674 1),(R (R Z5244 u56 56) u120 120),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u62 Z2364 62),Z6192,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3326,(R Z7179 u31 31),Z3326,Z3326⟩⟩,⟨⟨Z961,(R (R Z4663 u56 56) u120 120),Z961,Z961⟩,⟨Z1836,Z5492,Z1836,Z1836⟩,⟨Z2576,Z6476,Z2576,Z2576⟩,⟨Z3531,Z7287,Z3531,Z3531⟩⟩⟩,⟨⟨⟨Z88,Z3806,(R Z7502 u28 28),Z88⟩,⟨Z1184,(R Z4996 u78 78),Z1184,Z1184⟩,⟨(R u71 Z2021 71),Z5680,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2767,Z6778,Z2767,Z2767⟩⟩,⟨⟨(R u7 Z340 7),(R (R (R Z4112 u56 56) u78 78) u120 120),(R Z7695 u28 28),(R u7 Z340 7)⟩,⟨(R (R Z1471 u31 31) u61 61),(R (R Z5150 u84 84) u106 106),(R (R Z1471 u31 31) u61 61),(R (R Z1471 u31 31) u61 61)⟩,⟨Z2240,(R (R Z5847 u56 56) u120 120),Z2240,Z2240⟩,⟨(R u121 Z3058 121),Z6870,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u71 Z748 71),Z4461,Z7798,(R u71 Z748 71)⟩,⟨Z1732,(R (R Z5289 u56 56) u120 120),Z1732,Z1732⟩,⟨Z2432,(R Z6260 u31 31),Z2432,Z2432⟩,⟨Z3378,(R Z7217 u28 28),Z3378,Z3378⟩⟩,⟨⟨(R Z992 u28 28),(R (R Z4709 u56 56) u120 120),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨Z1858,Z5528,Z1858,Z1858⟩,⟨Z2619,(R Z6544 u28 28),Z2619,Z2619⟩,⟨Z3614,Z7340,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u76 Z185 76),Z3858,Z7576,(R u76 Z185 76)⟩,⟨(R u57 Z1250 57),(R (R (R Z5026 u56 56) u78 78) u120 120),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u102 Z2069 102),(R Z5759 u106 106),(R u102 Z2069 102),(R u102 Z2069 102)⟩,⟨(R u63 Z2836 63),Z6806,(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨(R Z518 u12 12),(R Z4172 u84 84),(R (R Z7733 u28 28) u31 31),(R Z518 u12 12)⟩,⟨(R u62 Z1520 62),(R Z5173 u84 84),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u76 Z2275 76),Z5984,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨(R Z3123 u122 122),Z6915,(R Z3123 u122 122),(R Z3123 u122 122)⟩⟩,⟨⟨(R u65 Z843 65),(R Z4554 u106 106),Z7823,(R u65 Z843 65)⟩,⟨Z1790,Z5427,Z1790,Z1790⟩,⟨(R Z2477 u64 64),(R Z6332 u80 80),(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3445,(R Z7249 u28 28),Z3445,Z3445⟩⟩,⟨⟨Z1060,(R (R Z4917 u78 78) u84 84),Z1060,Z1060⟩,⟨(R Z1894 u38 38),Z5562,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2651,Z6604,Z2651,Z2651⟩,⟨Z3651,Z7376,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u102 Z289 102),Z3880,Z7613,(R u102 Z289 102)⟩,⟨(R (R Z1362 u28 28) u31 31),(R (R (R Z5051 u56 56) u78 78) u120 120),(R (R Z1362 u28 28) u31 31),(R (R Z1362 u28 28) u31 31)⟩,⟨Z2157,Z5789,Z2157,Z2157⟩,⟨(R u57 Z2945 57),(R Z6829 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z599,Z4240,(R Z7749 u28 28),Z599⟩,⟨(R (R (R Z1629 u28 28) u31 31) u64 64),Z5222,(R (R (R Z1629 u28 28) u31 31) u64 64),(R (R (R Z1629 u28 28) u31 31) u64 64)⟩,⟨Z2325,Z6052,Z2325,Z2325⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z6994 u28 28),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨Z897,(R (R Z4612 u56 56) u120 120),Z7843,Z897⟩,⟨Z1820,(R Z5467 u106 106),Z1820,Z1820⟩,⟨(R Z2506 u80 80),(R Z6409 u28 28),(R Z2506 u80 80),(R Z2506 u80 80)⟩,⟨Z3498,Z7267,Z3498,Z3498⟩⟩,⟨⟨Z1101,(R Z4952 u78 78),Z1101,Z1101⟩,⟨(R u102 Z1957 102),(R Z5609 u106 106),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨Z2670,Z6680,Z2670,Z2670⟩,⟨Z3715,(R Z7437 u80 80),Z3715,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3775,(R Z7465 u80 80),(R u65 Z26 65)⟩,⟨(R u71 Z1158 71),(R (R Z4981 u78 78) u106 106),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u7 Z1992 7),(R Z5663 u106 106),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2720,(R Z6755 u31 31),Z2720,Z2720⟩⟩,⟨⟨(R u71 Z328 71),(R Z4074 u78 78),Z7669,(R u71 Z328 71)⟩,⟨(R u90 (R u76 Z1423 76) 90),(R Z5119 u84 84),(R u90 (R u76 Z1423 76) 90),(R u90 (R u76 Z1423 76) 90)⟩,⟨Z2223,(R (R Z5820 u56 56) u120 120),Z2223,Z2223⟩,⟨(R u57 Z3020 57),Z6856,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z676,Z4408,(R Z7778 u31 31),Z676⟩,⟨(R u65 Z1694 65),(R Z5268 u106 106),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u126 (R u102 Z2388 102) 126),Z6208,(R u126 (R u102 Z2388 102) 126),(R u126 (R u102 Z2388 102) 126)⟩,⟨Z3339,(R Z7191 u80 80),Z3339,Z3339⟩⟩,⟨⟨(R Z968 u84 84),Z4676,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1846,(R (R Z5503 u56 56) u120 120),Z1846,Z1846⟩,⟨Z2586,(R Z6496 u28 28),Z2586,Z2586⟩,⟨Z3548,(R Z7296 u80 80),Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3821,(R (R Z7522 u28 28) u31 31),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1203,(R (R Z5012 u78 78) u106 106),Z1203,Z1203⟩,⟨Z2030,(R (R Z5690 u56 56) u120 120),Z2030,Z2030⟩,⟨Z2772,(R Z6785 u80 80),Z2772,Z2772⟩⟩,⟨⟨(R u7 Z344 7),(R Z4123 u84 84),Z7707,(R u7 Z344 7)⟩,⟨Z1485,(R (R Z5155 u84 84) u106 106),Z1485,Z1485⟩,⟨Z2244,(R (R Z5857 u56 56) u120 120),Z2244,Z2244⟩,⟨(R Z3092 u64 64),Z6876,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨Z761,Z4478,Z7802,Z761⟩,⟨(R u102 Z1739 102),(R (R Z5295 u56 56) u120 120),(R u102 Z1739 102),(R u102 Z1739 102)⟩,⟨(R Z2448 u127 127),Z6280,(R Z2448 u127 127),(R Z2448 u127 127)⟩,⟨Z3385,Z7236,Z3385,Z3385⟩⟩,⟨⟨Z1034,(R (R Z4721 u56 56) u120 120),Z1034,Z1034⟩,⟨Z1862,(R Z5544 u106 106),Z1862,Z1862⟩,⟨Z2634,(R Z6556 u28 28),Z2634,Z2634⟩,⟨Z3618,Z7349,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3862,(R Z7590 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u121 (R u90 Z1268 90) 121),(R Z5031 u78 78),(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨Z2083,(R (R (R Z5765 u56 56) u106 106) u120 120),Z2083,Z2083⟩,⟨(R Z2848 u56 56),Z6811,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u76 Z529 76),(R (R (R Z4180 u56 56) u84 84) u120 120),(R (R Z7737 u28 28) u31 31),(R u76 Z529 76)⟩,⟨Z1584,(R Z5181 u84 84),Z1584,Z1584⟩,⟨Z2285,(R Z5996 u31 31),Z2285,Z2285⟩,⟨(R u62 Z3188 62),(R Z6941 u80 80),(R u62 Z3188 62),(R u62 Z3188 62)⟩⟩,⟨⟨(R u65 Z851 65),(R Z4568 u106 106),Z7827,(R u65 Z851 65)⟩,⟨Z1794,Z5434,Z1794,Z1794⟩,⟨Z2481,Z6352,Z2481,Z2481⟩,⟨Z3452,(R Z7253 u28 28),Z3452,Z3452⟩⟩,⟨⟨Z1072,(R Z4923 u78 78),Z1072,Z1072⟩,⟨(R u102 Z1899 102),(R (R Z5569 u56 56) u120 120),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z2657,Z6632,Z2657,Z2657⟩,⟨Z3668,Z7381,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u7 Z308 7),Z3884,Z7627,(R u7 Z308 7)⟩,⟨(R (R Z1366 u28 28) u31 31),(R Z5064 u84 84),(R (R Z1366 u28 28) u31 31),(R (R Z1366 u28 28) u31 31)⟩,⟨(R Z2162 u10 10),Z5796,(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨(R u121 Z2954 121),Z6834,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z609,(R (R Z4244 u56 56) u120 120),(R Z7753 u28 28),Z609⟩,⟨Z1639,Z5228,Z1639,Z1639⟩,⟨Z2336,(R Z6068 u31 31),Z2336,Z2336⟩,⟨(R u126 Z3302 126),(R Z6999 u28 28),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z917,Z4624,Z7848,Z917⟩,⟨Z1824,(R Z5471 u106 106),Z1824,Z1824⟩,⟨(R u57 Z2518 57),Z6424,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3505,Z7271,Z3505,Z3505⟩⟩,⟨⟨Z1108,(R Z4958 u78 78),Z1108,Z1108⟩,⟨(R u102 Z1965 102),(R Z5615 u106 106),(R u102 Z1965 102),(R u102 Z1965 102)⟩,⟨Z2680,Z6714,Z2680,Z2680⟩,⟨Z3729,(R (R (R Z7444 u28 28) u31 31) u80 80),Z3729,Z3729⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3738,(R (R Z7449 u28 28) u80 80),(R u1 Z6 1)⟩,⟨(R Z1124 u94 94),(R Z4964 u78 78),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u102 Z1972 102),Z5626,(R u102 Z1972 102),(R u102 Z1972 102)⟩,⟨(R Z2691 u56 56),(R Z6721 u28 28),(R Z2691 u56 56),(R Z2691 u56 56)⟩⟩,⟨⟨(R u7 Z316 7),Z3939,Z7639,(R u7 Z316 7)⟩,⟨Z1379,(R Z5098 u84 84),Z1379,Z1379⟩,⟨Z2197,Z5802,Z2197,Z2197⟩,⟨(R u121 Z2959 121),(R Z6842 u28 28),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z621,Z4343,(R Z7760 u28 28),Z621⟩,⟨(R (R Z1655 u80 80) u94 94),(R Z5237 u106 106),(R (R Z1655 u80 80) u94 94),(R (R Z1655 u80 80) u94 94)⟩,⟨Z2346,Z6092,Z2346,Z2346⟩,⟨Z3318,Z7020,Z3318,Z3318⟩⟩,⟨⟨Z938,(R (R Z4639 u56 56) u120 120),Z938,Z938⟩,⟨Z1829,Z5483,Z1829,Z1829⟩,⟨(R u121 Z2544 121),Z6448,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3515,Z7276,Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u73 73),Z3783,(R Z7479 u80 80),(R (R (R u65 Z34 65) u66 66) u73 73)⟩,⟨(R u71 Z1169 71),(R Z4986 u78 78),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u71 Z2007 71),(R (R (R Z5669 u56 56) u106 106) u120 120),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R Z2740 u61 61),Z6761,(R Z2740 u61 61),(R Z2740 u61 61)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4092 u78 78),(R (R Z7688 u28 28) u31 31),(R u71 Z333 71)⟩,⟨(R u90 (R u76 Z1432 76) 90),(R Z5129 u84 84),(R u90 (R u76 Z1432 76) 90),(R u90 (R u76 Z1432 76) 90)⟩,⟨Z2232,(R (R Z5832 u56 56) u120 120),Z2232,Z2232⟩,⟨(R u63 (R u57 Z3031 57) 63),Z6861,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u7 Z714 7),(R Z4431 u106 106),(R Z7788 u31 31),(R u7 Z714 7)⟩,⟨(R u65 Z1703 65),(R (R (R Z5274 u56 56) u106 106) u120 120),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u63 Z2409 63),Z6232,(R u63 Z2409 63),(R u63 Z2409 63)⟩,⟨Z3355,(R Z7197 u80 80),Z3355,Z3355⟩⟩,⟨⟨Z976,(R (R Z4684 u56 56) u120 120),Z976,Z976⟩,⟨Z1851,Z5513,Z1851,Z1851⟩,⟨(R Z2607 u122 122),Z6516,(R Z2607 u122 122),(R Z2607 u122 122)⟩,⟨Z3579,(R Z7304 u80 80),Z3579,Z3579⟩⟩⟩,⟨⟨⟨Z141,Z3833,(R Z7537 u31 31),Z141⟩,⟨(R Z1229 u84 84),(R (R Z5017 u78 78) u106 106),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R (R Z2054 u38 38) u56 56),(R (R Z5699 u56 56) u120 120),(R (R Z2054 u38 38) u56 56),(R (R Z2054 u38 38) u56 56)⟩,⟨(R u126 Z2803 126),(R Z6796 u28 28),(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4144 u84 84),Z7715,(R u71 Z367 71)⟩,⟨(R Z1497 u94 94),(R (R (R Z5162 u56 56) u84 84) u120 120),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2253,(R (R Z5869 u56 56) u120 120),Z2253,Z2253⟩,⟨Z3105,Z6883,Z3105,Z3105⟩⟩,⟨⟨Z782,Z4496,Z7811,Z782⟩,⟨Z1765,Z5308,Z1765,Z1765⟩,⟨(R Z2453 u127 127),(R Z6304 u80 80),(R Z2453 u127 127),(R Z2453 u127 127)⟩,⟨Z3424,Z7242,Z3424,Z3424⟩⟩,⟨⟨Z1047,(R (R Z4907 u78 78) u84 84),Z1047,Z1047⟩,⟨Z1867,Z5552,Z1867,Z1867⟩,⟨Z2643,(R Z6576 u31 31),Z2643,Z2643⟩,⟨Z3635,(R Z7357 u28 28),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z3873,(R Z7595 u28 28),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u90 (R u74 Z1317 74) 90),(R Z5037 u78 78),(R u90 (R u74 Z1317 74) 90),(R u90 (R u74 Z1317 74) 90)⟩,⟨(R u57 Z2095 57),(R (R (R Z5776 u56 56) u106 106) u120 120),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R Z2874 u120 120),Z6816,(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩,⟨⟨(R u76 Z580 76),Z4206,(R Z7742 u28 28),(R u76 Z580 76)⟩,⟨(R Z1601 u127 127),Z5208,(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨Z2295,Z6016,Z2295,Z2295⟩,⟨(R u126 Z3195 126),(R Z6972 u28 28),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z864,(R (R (R Z4580 u56 56) u106 106) u120 120),Z7832,Z864⟩,⟨Z1813,Z5441,Z1813,Z1813⟩,⟨Z2491,Z6372,Z2491,Z2491⟩,⟨Z3470,(R Z7258 u31 31),Z3470,Z3470⟩⟩,⟨⟨Z1077,(R Z4929 u78 78),Z1077,Z1077⟩,⟨Z1914,(R (R Z5581 u56 56) u120 120),Z1914,Z1914⟩,⟨Z2662,Z6648,Z2662,Z2662⟩,⟨Z3692,Z7391,Z3692,Z3692⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3756,(R (R Z7454 u31 31) u80 80),(R u1 Z13 1)⟩,⟨Z1129,(R Z4970 u78 78),Z1129,Z1129⟩,⟨(R u102 Z1976 102),(R (R Z5635 u56 56) u120 120),(R u102 Z1976 102),(R u102 Z1976 102)⟩,⟨Z2706,Z6725,Z2706,Z2706⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4050 u78 78) u84 84),(R Z7648 u28 28),(R u71 Z320 71)⟩,⟨Z1388,(R Z5106 u84 84),Z1388,Z1388⟩,⟨Z2209,(R (R Z5808 u56 56) u120 120),Z2209,Z2209⟩,⟨(R u121 Z2963 121),(R Z6846 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R (R Z650 u73 73) u78 78),(R (R Z4358 u56 56) u120 120),(R Z7764 u28 28),(R (R Z650 u73 73) u78 78)⟩,⟨(R u1 Z1663 1),Z5241,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u62 Z2354 62),Z6180,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3322,Z7032,Z3322,Z3322⟩⟩,⟨⟨Z943,Z4656,Z943,Z943⟩,⟨Z1833,Z5489,Z1833,Z1833⟩,⟨(R u121 Z2551 121),Z6464,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3524,Z7283,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3801,(R Z7484 u80 80),(R u1 Z41 1)⟩,⟨(R u71 Z1175 71),(R (R Z4992 u78 78) u106 106),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u71 Z2016 71),Z5676,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2758,(R Z6770 u31 31),Z2758,Z2758⟩⟩,⟨⟨(R u7 Z337 7),(R Z4108 u78 78),(R Z7692 u28 28),(R u7 Z337 7)⟩,⟨Z1447,(R (R (R Z5135 u56 56) u84 84) u120 120),Z1447,Z1447⟩,⟨Z2237,Z5841,Z2237,Z2237⟩,⟨(R u121 Z3046 121),Z6866,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z742 71),Z4455,(R Z7793 u31 31),(R u71 Z742 71)⟩,⟨Z1720,(R (R Z5282 u56 56) u120 120),Z1720,Z1720⟩,⟨Z2423,Z6248,Z2423,Z2423⟩,⟨Z3373,(R Z7201 u80 80),Z3373,Z3373⟩⟩,⟨⟨Z983,(R (R Z4699 u56 56) u120 120),Z983,Z983⟩,⟨Z1855,(R Z5522 u106 106),Z1855,Z1855⟩,⟨(R Z2612 u122 122),Z6529,(R Z2612 u122 122),(R Z2612 u122 122)⟩,⟨Z3595,Z7336,Z3595,Z3595⟩⟩⟩,⟨⟨⟨Z164,Z3840,Z7561,Z164⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z5022 u78 78),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R u102 Z2058 102),(R Z5755 u106 106),(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨(R u126 Z2816 126),Z6800,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z493,(R Z4163 u84 84),Z7727,Z493⟩,⟨(R u62 Z1510 62),(R Z5168 u84 84),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R Z2267 u12 12),(R Z5972 u80 80),(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨(R Z3119 u122 122),Z6912,(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z4503 u56 56) u120 120),Z7815,(R u1 Z817 1)⟩,⟨Z1787,(R Z5421 u106 106),Z1787,Z1787⟩,⟨Z2463,(R Z6320 u80 80),Z2463,Z2463⟩,⟨Z3430,Z7246,Z3430,Z3430⟩⟩,⟨⟨Z1054,(R (R Z4913 u78 78) u84 84),Z1054,Z1054⟩,⟨Z1871,Z5559,Z1871,Z1871⟩,⟨Z2647,(R Z6592 u31 31),Z2647,Z2647⟩,⟨Z3645,(R Z7367 u31 31),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R Z269 u38 38),Z3877,(R Z7604 u31 31),(R Z269 u38 38)⟩,⟨Z1341,(R Z5042 u78 78),Z1341,Z1341⟩,⟨(R (R Z2131 u73 73) u106 106),(R (R (R Z5783 u56 56) u106 106) u120 120),(R (R Z2131 u73 73) u106 106),(R (R Z2131 u73 73) u106 106)⟩,⟨(R u57 Z2939 57),Z6822,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u76 (R u74 Z588 74) 76),Z4223,(R Z7746 u28 28),(R u76 (R u74 Z588 74) 76)⟩,⟨(R Z1605 u127 127),Z5214,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R Z2318 u61 61),Z6036,(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨(R u126 Z3202 126),Z6985,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z887,Z4595,Z7836,Z887⟩,⟨Z1817,Z5452,Z1817,Z1817⟩,⟨(R Z2503 u80 80),Z6400,(R Z2503 u80 80),(R Z2503 u80 80)⟩,⟨Z3488,(R Z7263 u31 31),Z3488,Z3488⟩⟩,⟨⟨Z1097,(R Z4933 u78 78),Z1097,Z1097⟩,⟨(R u102 Z1953 102),Z5594,(R u102 Z1953 102),(R u102 Z1953 102)⟩,⟨Z2666,Z6664,Z2666,Z2666⟩,⟨Z3710,(R Z7418 u80 80),Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3762,(R Z7461 u80 80),(R u1 Z17 1)⟩,⟨(R u7 Z1141 7),(R Z4975 u78 78),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1986 7),(R (R Z5644 u56 56) u120 120),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R Z2717 u84 84) u120 120),Z6751,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4064 u78 78),Z7660,(R u71 Z325 71)⟩,⟨Z1392,(R Z5111 u84 84),Z1392,Z1392⟩,⟨Z2217,Z5817,Z2217,Z2217⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z6852 u31 31),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z656,Z4371,(R Z7768 u28 28),Z656⟩,⟨(R u1 Z1675 1),Z5245,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u62 Z2367 62),(R Z6196 u28 28),(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3328,Z7183,Z3328,Z3328⟩⟩,⟨⟨(R Z964 u84 84),(R (R Z4664 u56 56) u120 120),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1837,(R (R Z5496 u56 56) u120 120),Z1837,Z1837⟩,⟨Z2581,Z6484,Z2581,Z2581⟩,⟨Z3533,Z7288,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3808,(R Z7503 u31 31),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1187,(R Z4998 u78 78),Z1187,Z1187⟩,⟨(R u71 Z2022 71),Z5681,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2769,(R Z6779 u80 80),Z2769,Z2769⟩⟩,⟨⟨(R u7 Z341 7),(R Z4114 u78 78),(R Z7696 u28 28),(R u7 Z341 7)⟩,⟨(R Z1472 u61 61),(R (R Z5152 u84 84) u106 106),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨Z2241,Z5848,Z2241,Z2241⟩,⟨(R u121 Z3059 121),Z6871,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u71 Z749 71),Z4462,Z7799,(R u71 Z749 71)⟩,⟨(R Z1734 u38 38),Z5290,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2434,Z6268,Z2434,Z2434⟩,⟨Z3380,Z7220,Z3380,Z3380⟩⟩,⟨⟨(R Z995 u28 28),(R (R Z4711 u56 56) u120 120),(R Z995 u28 28),(R Z995 u28 28)⟩,⟨Z1859,(R (R Z5529 u56 56) u120 120),Z1859,Z1859⟩,⟨Z2620,(R Z6548 u28 28),Z2620,Z2620⟩,⟨Z3615,Z7342,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u84 84),Z3859,(R Z7578 u28 28),(R (R Z190 u66 66) u84 84)⟩,⟨(R u57 Z1251 57),(R Z5027 u78 78),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u102 Z2071 102),(R Z5761 u106 106),(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨(R u63 Z2839 63),(R Z6808 u28 28),(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨Z519,(R (R (R Z4177 u56 56) u84 84) u120 120),(R (R Z7734 u28 28) u31 31),Z519⟩,⟨Z1580,(R Z5174 u84 84),Z1580,Z1580⟩,⟨Z2276,Z5988,Z2276,Z2276⟩,⟨(R u126 (R u121 Z3155 121) 126),Z6916,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R u65 Z845 65),(R Z4556 u106 106),Z7824,(R u65 Z845 65)⟩,⟨Z1791,(R (R Z5428 u56 56) u120 120),Z1791,Z1791⟩,⟨(R Z2478 u64 64),(R Z6340 u80 80),(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3446,(R Z7250 u28 28),Z3446,Z3446⟩⟩,⟨⟨Z1064,(R (R (R (R Z4918 u56 56) u78 78) u84 84) u120 120),Z1064,Z1064⟩,⟨(R Z1895 u38 38),(R (R Z5563 u56 56) u120 120),(R Z1895 u38 38),(R Z1895 u38 38)⟩,⟨Z2652,Z6616,Z2652,Z2652⟩,⟨Z3661,Z7377,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u78 78),Z3881,Z7614,(R (R Z294 u66 66) u78 78)⟩,⟨(R (R Z1363 u28 28) u31 31),(R Z5052 u78 78),(R (R Z1363 u28 28) u31 31),(R (R Z1363 u28 28) u31 31)⟩,⟨(R Z2159 u10 10),Z5790,(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨(R u57 Z2946 57),(R Z6830 u31 31),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z603,(R (R Z4241 u56 56) u120 120),(R Z7750 u28 28),Z603⟩,⟨(R (R Z1630 u31 31) u64 64),(R Z5225 u106 106),(R (R Z1630 u31 31) u64 64),(R (R Z1630 u31 31) u64 64)⟩,⟨Z2330,Z6056,Z2330,Z2330⟩,⟨(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),(R Z6996 u28 28),(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u90 Z899 90),Z4614,Z7844,(R u90 Z899 90)⟩,⟨Z1821,(R Z5468 u106 106),Z1821,Z1821⟩,⟨Z2507,(R Z6412 u28 28),Z2507,Z2507⟩,⟨Z3500,Z7268,Z3500,Z3500⟩⟩,⟨⟨Z1102,(R Z4953 u78 78),Z1102,Z1102⟩,⟨(R u102 Z1961 102),(R Z5610 u106 106),(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨Z2674,Z6684,Z2674,Z2674⟩,⟨Z3716,(R Z7440 u80 80),Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3776,(R Z7469 u80 80),(R u65 Z27 65)⟩,⟨(R u71 Z1161 71),(R Z4982 u78 78),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u7 Z1993 7),(R Z5664 u106 106),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2723,Z6756,Z2723,Z2723⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4082 u78 78) u106 106),Z7672,(R u71 Z329 71)⟩,⟨(R u90 Z1424 90),(R Z5122 u84 84),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2224,Z5823,Z2224,Z2224⟩,⟨(R u57 Z3021 57),Z6857,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R Z677 u10 10),(R (R Z4409 u56 56) u120 120),(R Z7779 u31 31),(R Z677 u10 10)⟩,⟨(R u65 Z1695 65),(R Z5269 u106 106),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2401,Z6212,Z2401,Z2401⟩,⟨Z3341,(R (R Z7192 u28 28) u80 80),Z3341,Z3341⟩⟩,⟨⟨Z969,Z4680,Z969,Z969⟩,⟨Z1847,(R (R Z5506 u56 56) u120 120),Z1847,Z1847⟩,⟨Z2590,(R Z6500 u31 31),Z2590,Z2590⟩,⟨Z3550,(R (R Z7297 u28 28) u80 80),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3823,(R Z7524 u28 28),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1205 u56 56),(R (R Z5013 u78 78) u106 106),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2035,Z5691,Z2035,Z2035⟩,⟨(R u62 Z2777 62),(R Z6786 u80 80),(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4124 u84 84),Z7708,(R u71 Z361 71)⟩,⟨Z1487,(R Z5158 u84 84),Z1487,Z1487⟩,⟨Z2245,Z5858,Z2245,Z2245⟩,⟨(R (R Z3093 u28 28) u64 64),Z6878,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨Z772,Z4485,Z7804,Z772⟩,⟨Z1741,(R (R Z5300 u56 56) u120 120),Z1741,Z1741⟩,⟨Z2449,Z6284,Z2449,Z2449⟩,⟨Z3386,Z7237,Z3386,Z3386⟩⟩,⟨⟨Z1038,(R (R Z4722 u56 56) u120 120),Z1038,Z1038⟩,⟨Z1863,(R Z5545 u106 106),Z1863,Z1863⟩,⟨Z2635,(R Z6560 u28 28),Z2635,Z2635⟩,⟨Z3619,(R (R Z7353 u28 28) u31 31),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3863,(R Z7591 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R Z5032 u78 78),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R u57 Z2086 57),(R Z5768 u106 106),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2863,Z6812,Z2863,Z2863⟩⟩,⟨⟨(R Z545 u73 73),(R Z4182 u84 84),(R (R Z7738 u28 28) u31 31),(R Z545 u73 73)⟩,⟨Z1585,(R (R (R Z5184 u56 56) u84 84) u120 120),Z1585,Z1585⟩,⟨(R u76 Z2286 76),Z6000,(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨(R u62 Z3191 62),(R Z6943 u80 80),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u65 Z853 65),(R Z4575 u106 106),Z7828,(R u65 Z853 65)⟩,⟨Z1796,Z5435,Z1796,Z1796⟩,⟨Z2482,Z6356,Z2482,Z2482⟩,⟨Z3455,(R Z7254 u28 28),Z3455,Z3455⟩⟩,⟨⟨Z1073,(R Z4924 u78 78),Z1073,Z1073⟩,⟨(R u102 Z1900 102),(R (R Z5574 u56 56) u120 120),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨Z2658,Z6636,Z2658,Z2658⟩,⟨Z3670,Z7382,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u7 Z309 7),Z3885,Z7628,(R u7 Z309 7)⟩,⟨Z1372,(R Z5065 u84 84),Z1372,Z1372⟩,⟨Z2189,Z5797,Z2189,Z2189⟩,⟨(R u121 Z2955 121),Z6835,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z612,Z4248,(R Z7754 u28 28),Z612⟩,⟨Z1641,Z5230,Z1641,Z1641⟩,⟨Z2339,Z6072,Z2339,Z2339⟩,⟨(R u126 Z3303 126),(R Z7000 u28 28),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z919,Z4627,Z7849,Z919⟩,⟨Z1825,Z5474,Z1825,Z1825⟩,⟨(R u121 Z2535 121),Z6428,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3506,Z7272,Z3506,Z3506⟩⟩,⟨⟨Z1109,(R Z4959 u78 78),Z1109,Z1109⟩,⟨(R u102 Z1966 102),Z5619,(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨Z2681,(R Z6716 u80 80),Z2681,Z2681⟩,⟨Z3732,(R (R Z7445 u28 28) u80 80),Z3732,Z3732⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41961 ok41961)
