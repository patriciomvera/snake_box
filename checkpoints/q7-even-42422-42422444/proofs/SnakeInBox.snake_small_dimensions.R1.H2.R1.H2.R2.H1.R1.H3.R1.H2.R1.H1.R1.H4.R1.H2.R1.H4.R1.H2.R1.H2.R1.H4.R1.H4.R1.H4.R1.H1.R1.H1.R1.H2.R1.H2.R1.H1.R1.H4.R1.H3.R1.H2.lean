import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1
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
private def s37410 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3309935) (lf 1071984268622544976) (lf 90117)) (node (lf 87971467526284) (lf 7822257242551085383708) (lf 87971467526284) (lf 87971467526284)) (node (lf 127007486189767) (lf 963872580610555962) (lf 127007486189767) (lf 127007486189767)) (node (lf 135805726941383) (lf 7231799293808627335180) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 110511187435657) (lf 9060614184) (lf 110511187435657) (lf 110511187435657)) (node (lf 1035923583015338118) (lf 100059853537320) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 114912724082829) (lf 1035944469373550656) (lf 114912724082829) (lf 114912724082829)) (node (lf 974947) (lf 1044942875622146068) (lf 974947) (lf 974947))) (node (node (lf 3288604689) (lf 126452897874022) (lf 3288604689) (lf 3288604689)) (node (lf 91880723694654925561987088) (lf 8053981224) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 14295908500) (lf 981896876469731404) (lf 14295908500) (lf 14295908500)) (node (lf 3195149) (lf 7305676349792728727578) (lf 3195149) (lf 3195149))) (node (node (lf 7896026202252887867526) (lf 8412634115505134338072) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12819325087) (lf 1035922479812231212) (lf 12819325087) (lf 12819325087)) (node (lf 6241820749) (lf 792721503602212896) (lf 6241820749) (lf 6241820749)) (node (lf 3522875) (lf 7674737340853250474026) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1597573) (lf 3449251) (lf 1597573) (lf 1597573)) (node (lf 10671579287) (lf 85769960554524) (lf 10671579287) (lf 10671579287)) (node (lf 5436416069) (lf 7896125300132025040954) (lf 5436416069) (lf 5436416069)) (node (lf 15638233288) (lf 7231844329804901122060) (lf 15638233288) (lf 15638233288))) (node (node (lf 42334217805837) (lf 102263910039610) (lf 42334217805837) (lf 42334217805837)) (node (lf 129205167038635) (lf 1035930175722176552) (lf 129205167038635) (lf 129205167038635)) (node (lf 6375989319) (lf 125351842578496) (lf 6375989319) (lf 6375989319)) (node (lf 8121147495) (lf 7674566193072293806102) (lf 8121147495) (lf 8121147495))) (node (node (lf 1812127763) (lf 8486204919017992585240) (lf 1812127763) (lf 1812127763)) (node (lf 11437260579116744491030) (lf 8043618180232095678508) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 135804653068487) (lf 8412697198885266473044) (lf 135804653068487) (lf 135804653068487)) (node (lf 3293463) (lf 8781541976481743814682) (lf 3293463) (lf 3293463))) (node (node (lf 88520954929289) (lf 8634058094784834912280) (lf 88520954929289) (lf 88520954929289)) (node (lf 13356277955) (lf 1026920777310011446) (lf 13356277955) (lf 13356277955)) (node (lf 778321) (lf 127555160989744) (lf 778321) (lf 778321)) (node (lf 3211591) (lf 8191246178216592326704) (lf 3211591) (lf 3211591)))) (node (node (node (lf 4630618117) (lf 702645114081869848) (lf 4630618117) (lf 4630618117)) (node (lf 88521290514576) (lf 8043735265026314502172) (lf 88521290514576) (lf 88521290514576)) (node (lf 8560226109437932765320) (lf 8412697184591615311930) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 129207784521898) (lf 1044939576550342668) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 253969) (lf 109960491827272) (lf 253969) (lf 253969)) (node (lf 11068532865974057410572) (lf 1053952271081603112) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 62127843418185) (lf 954873079682203720) (lf 62127843418185) (lf 62127843418185)) (node (lf 1007725) (lf 891813891356016662) (lf 1007725) (lf 1007725))) (node (node (lf 117108525670547) (lf 7822239225953552613400) (lf 117108525670547) (lf 117108525670547)) (node (lf 1107986675685179542) (lf 8043681230626878980140) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 8120885273) (lf 981902374564741206) (lf 8120885273) (lf 8120885273)) (node (lf 3227943) (lf 1044939577892519968) (lf 3227943) (lf 3227943))) (node (node (lf 85232590957989897410068490) (lf 1026906483658653724) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 117111478853827) (lf 8412634131997808754742) (lf 117111478853827) (lf 117111478853827)) (node (lf 15772475619) (lf 6493947543058389352456) (lf 15772475619) (lf 15772475619)) (node (lf 3342673) (lf 1071978769453793374) (lf 3342673) (lf 3342673)))) (node (node (node (lf 581639) (lf 83571944325144) (lf 581639) (lf 581639)) (node (lf 1417349) (lf 1035913684256079900) (lf 1417349) (lf 1417349)) (node (lf 129207314800843) (lf 981894675969933376) (lf 129207314800843) (lf 129207314800843)) (node (lf 13503521126143666798638) (lf 6272613642368306118676) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 1695883) (lf 116557293158484) (lf 1695883) (lf 1695883)) (node (lf 11879702699) (lf 1026938369496236072) (lf 11879702699) (lf 11879702699)) (node (lf 6107619411) (lf 1026930674257133640) (lf 6107619411) (lf 6107619411)) (node (lf 135255903944894) (lf 8781587010278994346006) (lf 135255903944894) (lf 135255903944894))) (node (node (lf 84022336846697872777953286) (lf 963853888912883736) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 104466155389082) (lf 8634031084182186917932) (lf 104466155389082) (lf 104466155389082)) (node (lf 122610245066955) (lf 1035953266674679908) (lf 122610245066955) (lf 122610245066955)) (node (lf 3391789) (lf 1044957170078826528) (lf 3391789) (lf 3391789))) (node (node (lf 18143888236565) (lf 774704905868115996) (lf 18143888236565) (lf 18143888236565)) (node (lf 7822338331541218279556) (lf 963870383869182006) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 56631493189671) (lf 5534689831825006821388) (lf 56631493189671) (lf 56631493189671)) (node (lf 3424613) (lf 1071984267817238596) (lf 3424613) (lf 3424613))))) (node (node (node (node (lf 286727) (lf 3457393) (lf 286727) (lf 286727)) (node (lf 4228128799) (lf 8633913981795782049820) (lf 4228128799) (lf 4228128799)) (node (lf 7896134315035445444742) (lf 1053944574500143162) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 9076870068535266394310) (lf 8781325796003048243212) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 900803497552822404) (lf 900814492534374444) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 26940786663433) (lf 963870381587218472) (lf 26940786663433) (lf 26940786663433)) (node (lf 936861435992506508) (lf 981902372551442496) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 1007699) (lf 8191291198819703324692) (lf 1007699) (lf 1007699))) (node (node (lf 10805715085) (lf 128652189565034) (lf 10805715085) (lf 10805715085)) (node (lf 97318457409680) (lf 7527091331768779194412) (lf 97318457409680) (lf 97318457409680)) (node (lf 1761367) (lf 1026932872743518284) (lf 1761367) (lf 1761367)) (node (lf 3244303) (lf 7305703371390492999706) (lf 3244303) (lf 3244303))) (node (node (lf 18143619768341) (lf 7896161310237346398232) (lf 18143619768341) (lf 18143619768341)) (node (lf 35738356260913) (lf 94566053969964) (lf 35738356260913) (lf 35738356260913)) (node (lf 6376087639) (lf 792724801734443046) (lf 6376087639) (lf 6376087639)) (node (lf 3309887) (lf 1044949474168406058) (lf 3309887) (lf 3309887)))) (node (node (node (lf 1204363) (lf 3219847) (lf 1204363) (lf 1204363)) (node (lf 14966579351) (lf 8412616103305648078876) (lf 14966579351) (lf 14966579351)) (node (lf 114912455614661) (lf 918836586081779770) (lf 114912455614661) (lf 114912455614661)) (node (lf 61030076604459) (lf 8191075021639542636556) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 81000834017453136398098442) (lf 112159514787904) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 6862972516324592599178) (lf 109955995140136) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14027448519) (lf 128650377510976) (lf 14027448519) (lf 14027448519)) (node (lf 7986798647) (lf 6494001593950499291158) (lf 7986798647) (lf 7986798647))) (node (node (lf 10403111059) (lf 963853888912687128) (lf 10403111059) (lf 10403111059)) (node (lf 11437512784544503480342) (lf 837764096207568940) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1108007568553951430) (lf 8486529211176512684116) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 3244315) (lf 8781587012478017601562) (lf 3244315) (lf 3244315))) (node (node (lf 101715094446217) (lf 1026904285978066968) (lf 101715094446217) (lf 101715094446217)) (node (lf 13624729795) (lf 100063611715638) (lf 13624729795) (lf 13624729795)) (node (lf 761889) (lf 5460866824533992112136) (lf 761889) (lf 761889)) (node (lf 3342663) (lf 1044949474571059248) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1122437) (lf 837753102903230488) (lf 1122437) (lf 1122437)) (node (lf 2886000675) (lf 954848890426392604) (lf 2886000675) (lf 2886000675)) (node (lf 1663051) (lf 981886981401952314) (lf 1663051) (lf 1663051)) (node (lf 7315742797) (lf 8191291194421656813580) (lf 7315742797) (lf 7315742797))) (node (node (lf 385035) (lf 112159246647372) (lf 385035) (lf 385035)) (node (lf 96768634470540) (lf 981896874993221672) (lf 96768634470540) (lf 96768634470540)) (node (lf 101553901283135817486237712) (lf 8486466154184659615816) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 761917) (lf 8781505945485701529622) (lf 761917) (lf 761917))) (node (node (lf 10268876933) (lf 8486322012608304431128) (lf 10268876933) (lf 10268876933)) (node (lf 1531963) (lf 900814490990870572) (lf 1531963) (lf 1531963)) (node (lf 991305) (lf 1035945569556414550) (lf 991305) (lf 991305)) (node (lf 3375401) (lf 8191237162221244547104) (lf 3375401) (lf 3375401))) (node (node (lf 102814874558611) (lf 6715389547731715719196) (lf 102814874558611) (lf 102814874558611)) (node (lf 125908377182403) (lf 7896161326730020814902) (lf 125908377182403) (lf 125908377182403)) (node (lf 15772442787) (lf 6494001586253917896712) (lf 15772442787) (lf 15772442787)) (node (lf 3391835) (lf 1044943977952362558) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1630343) (lf 918820095219302428) (lf 1630343) (lf 1630343)) (node (lf 1368103) (lf 819749693805658152) (lf 1368103) (lf 1368103)) (node (lf 8634058123378647646346) (lf 109958679560256) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16040943823) (lf 8191075026037589147668) (lf 16040943823) (lf 16040943823))) (node (node (lf 1433759) (lf 1035945571099918422) (lf 1433759) (lf 1433759)) (node (lf 11745452199) (lf 1035947767908483112) (lf 11745452199) (lf 11745452199)) (node (lf 14295916691) (lf 109959216758856) (lf 14295916691) (lf 14295916691)) (node (lf 3350935) (lf 6125039693076896153626) (lf 3350935) (lf 3350935))) (node (node (lf 84023517546408279781031942) (lf 83570937298968) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 4362575917) (lf 8634040091381441675308) (lf 4362575917) (lf 4362575917)) (node (lf 122060489244874) (lf 1053968764695822438) (lf 122060489244874) (lf 122060489244874)) (node (lf 3178801) (lf 7305703377987562766374) (lf 3178801) (lf 3178801))) (node (node (lf 18143888187405) (lf 7527091322972686172188) (lf 18143888187405) (lf 18143888187405)) (node (lf 8412670172896167501956) (lf 981884782378696758) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 131407277777123) (lf 6272559594774731063308) (lf 131407277777123) (lf 131407277777123)) (node (lf 3359079) (lf 8781560015069509140550) (lf 3359079) (lf 3359079))))) (node (node (node (node (lf 286739) (lf 3391859) (lf 286739) (lf 286739)) (node (lf 6375596059) (lf 918820090991345692) (lf 6375596059) (lf 6375596059)) (node (lf 8486466157489704943750) (lf 7822320309438543102010) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 9076870068535266164902) (lf 7305604284502109274124) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 221195) (lf 94567329038380) (lf 221195) (lf 221195)) (node (lf 1400875) (lf 100063611633704) (lf 1400875) (lf 1400875)) (node (lf 1695823) (lf 117655261069376) (lf 1695823) (lf 1695823)) (node (lf 2023651) (lf 7010456384819777716246) (lf 2023651) (lf 2023651))) (node (node (lf 14026940553) (lf 6715317487938654404632) (lf 14026940553) (lf 14026940553)) (node (lf 11879678096) (lf 8412535047308448284716) (lf 11879678096) (lf 11879678096)) (node (lf 5839052823) (lf 1053954470507790412) (lf 5839052823) (lf 5839052823)) (node (lf 3178773) (lf 127555698114586) (lf 3178773) (lf 3178773))) (node (node (lf 2214797335) (lf 8634031073187070640152) (lf 2214797335) (lf 2214797335)) (node (lf 11806208975238779502624) (lf 8043618185729653817398) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 122610245099727) (lf 127554489901094) (lf 122610245099727) (lf 122610245099727)) (node (lf 3440961) (lf 1071957878195994672) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1597587) (lf 3441021) (lf 1597587) (lf 1597587)) (node (lf 2214830105) (lf 7822338307344378200092) (lf 2214830105) (lf 2214830105)) (node (lf 114912455614601) (lf 8412670162993851039802) (lf 114912455614601) (lf 114912455614601)) (node (lf 109412288167125515646877738) (lf 1044926382410612748) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 112711552868493) (lf 128652189450304) (lf 112711552868493) (lf 112711552868493)) (node (lf 8633913991695749628042) (lf 119852807749672) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 14966972619) (lf 7896125307828606435400) (lf 14966972619) (lf 14966972619)) (node (lf 2023607) (lf 8781415873493153955862) (lf 2023607) (lf 2023607))) (node (node (lf 1220629) (lf 7822194189957278826520) (lf 1220629) (lf 1220629)) (node (lf 135802102669479) (lf 954857684640202796) (lf 135802102669479) (lf 135802102669479)) (node (lf 1108007568553853078) (lf 8634112170965712289876) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 3391773) (lf 7010555469509138186272) (lf 3391773) (lf 3391773))) (node (node (lf 828746454143238280) (lf 774704900767809564) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 15235375299) (lf 8043681236124437119030) (lf 15235375299) (lf 15235375299)) (node (lf 1859683) (lf 1044912088490803208) (lf 1859683) (lf 1859683)) (node (lf 3342667) (lf 1071961177267748926) (lf 3342667) (lf 3342667)))) (node (node (node (lf 13221601413) (lf 954846692946640920) (lf 13221601413) (lf 13221601413)) (node (lf 1400995) (lf 963856090218020892) (lf 1400995) (lf 1400995)) (node (lf 99740291233317385855918090) (lf 8634112156672061128762) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 7584194605) (lf 5903633724897170210836) (lf 7584194605) (lf 7584194605))) (node (node (lf 81605370723245044590002182) (lf 963886877550231636) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 4228259887) (lf 112158239719464) (lf 4228259887) (lf 4228259887)) (node (lf 941365585509941392) (lf 8412697192288196706376) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 2023615) (lf 8781532967083465801750) (lf 2023615) (lf 2023615))) (node (node (lf 117108525670533) (lf 7822257240352062128152) (lf 117108525670533) (lf 117108525670533)) (node (lf 94905178124558541550665770) (lf 8412634126500250615852) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1794139) (lf 8634103167064992415834) (lf 1794139) (lf 1794139)) (node (lf 3522857) (lf 1044943975939096608) (lf 3522857) (lf 3522857))) (node (node (lf 120409073901723) (lf 7527046286976412385308) (lf 120409073901723) (lf 120409073901723)) (node (lf 125908377215173) (lf 8634031089679745056822) (lf 125908377215173) (lf 125908377215173)) (node (lf 1603345246266892386) (lf 7453367386077380771848) (lf 1603345246266892386) (lf 1603345246266892386)) (node (lf 3539291) (lf 1044957172092092478) (lf 3539291) (lf 3539291)))) (node (node (node (lf 22541666230281) (lf 94567060045864) (lf 22541666230281) (lf 22541666230281)) (node (lf 88858040197222780681601030) (lf 918828887084204072) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 44535388921869) (lf 981896874993221696) (lf 44535388921869) (lf 44535388921869)) (node (lf 62129856716849) (lf 1044928581970771988) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1187857) (lf 117657073287254) (lf 1187857) (lf 1187857)) (node (lf 16040452263) (lf 1035953265466703912) (lf 16040452263) (lf 16040452263)) (node (lf 14698569923) (lf 954875278705459276) (lf 14698569923) (lf 14698569923)) (node (lf 3383707) (lf 7231844337501482516506) (lf 3383707) (lf 3383707))) (node (node (lf 100615985504407) (lf 8043681219631762702360) (lf 100615985504407) (lf 100615985504407)) (node (lf 35738356244535) (lf 8486484153190006341676) (lf 35738356244535) (lf 35738356244535)) (node (lf 999919527894007962) (lf 666609718516678668) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3424567) (lf 1044942876830105638) (lf 3424567) (lf 3424567))) (node (node (lf 85837127663781805736280076) (lf 8412535038512355262492) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 98530627489893313900199942) (lf 1026920778652483638) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 131407277777095) (lf 7231790286609372577804) (lf 131407277777095) (lf 131407277777095)) (node (lf 3539303) (lf 8781650087062056714310) (lf 3539303) (lf 3539303))))) (node (node (node (node (lf 1106053) (lf 3252619) (lf 1106053) (lf 1106053)) (node (lf 10805829787) (lf 1026906483658850332) (lf 10805829787) (lf 10805829787)) (node (lf 40136939708425) (lf 8486403096093294919738) (lf 40136939708425) (lf 40136939708425)) (node (lf 15638249700) (lf 8781343810401557757964) (lf 15638249700) (lf 15638249700))) (node (node (lf 1269899) (lf 954863185621057590) (lf 1269899) (lf 1269899)) (node (lf 90068884532267569981440010) (lf 954865381221548072) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 7449747535) (lf 119854284357696) (lf 7449747535) (lf 7449747535)) (node (lf 991349) (lf 828750302432985110) (lf 991349) (lf 991349))) (node (node (lf 7674638256168252833928) (lf 7822122132363240767512) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1499191) (lf 7379535393577343860780) (lf 1499191) (lf 1499191)) (node (lf 65426780905495) (lf 8412679184486756958292) (lf 65426780905495) (lf 65426780905495)) (node (lf 3162391) (lf 8781532969282489057306) (lf 3162391) (lf 3162391))) (node (node (lf 1677893641) (lf 8412679151501408124952) (lf 1677893641) (lf 1677893641)) (node (lf 4765294659) (lf 918834384642506806) (lf 4765294659) (lf 4765294659)) (node (lf 14967038159) (lf 882802292242808880) (lf 14967038159) (lf 14967038159)) (node (lf 3178821) (lf 7674728336952530599984) (lf 3178821) (lf 3178821)))) (node (node (node (lf 872488965) (lf 3383707) (lf 872488965) (lf 872488965)) (node (lf 88521357631641) (lf 8633995046589074866204) (lf 88521357631641) (lf 88521357631641)) (node (lf 128106595131529) (lf 8043744288718243676218) (lf 128106595131529) (lf 128106595131529)) (node (lf 129207851638955) (lf 7010555458514021908492) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 7526974222789667537028) (lf 981894675969933323) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 59926672416811) (lf 8053588008) (lf 59926672416811) (lf 59926672416811)) (node (lf 16040845519) (lf 8043735289215570313288) (lf 16040845519) (lf 16040845519)) (node (lf 206716307161204) (lf 7674638250666331865110) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 86321931657363) (lf 774702706844860440) (lf 86321931657363) (lf 86321931657363)) (node (lf 135802505322647) (lf 1035922479140831276) (lf 135802505322647) (lf 135802505322647)) (node (lf 712777) (lf 116556286525524) (lf 712777) (lf 712777)) (node (lf 3244321) (lf 1044931881311010848) (lf 3244321) (lf 3244321))) (node (node (lf 50031738724379) (lf 918820090991149084) (lf 50031738724379) (lf 50031738724379)) (node (lf 55531042054213) (lf 900819989085880374) (lf 55531042054213) (lf 55531042054213)) (node (lf 15504023779) (lf 5903633718300100444168) (lf 15504023779) (lf 15504023779)) (node (lf 3490125) (lf 1071965575314260038) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1105927) (lf 1026904286984699928) (lf 1105927) (lf 1105927)) (node (lf 15235113123) (lf 8634103132980131954716) (lf 15235113123) (lf 15235113123)) (node (lf 120410282221763) (lf 1053944575440011322) (lf 120410282221763) (lf 120410282221763)) (node (lf 1957999) (lf 6272586620770541846548) (lf 1957999) (lf 1957999))) (node (node (lf 1433745) (lf 1026937272333533268) (lf 1433745) (lf 1433745)) (node (lf 7449468971) (lf 1035944469373550632) (lf 7449468971) (lf 7449468971)) (node (lf 114912656949392) (lf 981894677983346760) (lf 114912656949392) (lf 114912656949392)) (node (lf 16577847519) (lf 1044946174291296278) (lf 16577847519) (lf 16577847519))) (node (node (lf 1237015) (lf 837753101628162072) (lf 1237015) (lf 1237015)) (node (lf 12752216234) (lf 918828890037256236) (lf 12752216234) (lf 12752216234)) (node (lf 104576584825608357357961290) (lf 1053962167089184858) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3260715) (lf 8781559994178788212768) (lf 3260715) (lf 3260715))) (node (node (lf 8043618172539944263818) (lf 8412490002516081475612) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 117111747289221) (lf 8412679167994082541622) (lf 117111747289221) (lf 117111747289221)) (node (lf 15369789637) (lf 7674755336560062316552) (lf 15369789637) (lf 15369789637)) (node (lf 3490145) (lf 1044946177378304068) (lf 3490145) (lf 3490145)))) (node (node (node (lf 79791760533807327459983364) (lf 117656804573224) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 127005338427555) (lf 1026915279751708712) (lf 127005338427555) (lf 127005338427555)) (node (lf 100344827939109294114947084) (lf 112158239719488) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1657386792527724592) (lf 7674701299961603538964) (lf 1657386792527724592) (lf 1657386792527724592))) (node (node (lf 5435957261) (lf 1053967666190827620) (lf 5435957261) (lf 5435957261)) (node (lf 35737416605737) (lf 126451354222632) (lf 35737416605737) (lf 35737416605737)) (node (lf 5704818709) (lf 963882478497087564) (lf 5704818709) (lf 5704818709)) (node (lf 3260681) (lf 1044923084815204378) (lf 3260681) (lf 3260681))) (node (node (lf 118209782145171) (lf 900803496411463704) (lf 118209782145171) (lf 118209782145171)) (node (lf 11732412989545260630046) (lf 8486529189186280128556) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 6241869853) (lf 127552745070604) (lf 6241869853) (lf 6241869853)) (node (lf 3391803) (lf 7674638261661448142890) (lf 3391803) (lf 3391803))) (node (node (lf 720662262378037388) (lf 819740902141902876) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 98531217821735768159698950) (lf 100063612108854) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 128108608413863) (lf 8191020978444014092300) (lf 128108608413863) (lf 128108608413863)) (node (lf 3457387) (lf 8781587038866296668234) (lf 3457387) (lf 3457387)))))) (node (node (node (node (node (lf 155653) (lf 3342703) (lf 155653) (lf 155653)) (node (lf 1302559) (lf 7896044218846057807900) (lf 1302559) (lf 1302559)) (node (lf 127008023060679) (lf 981886979388473402) (lf 127008023060679) (lf 127008023060679)) (node (lf 135805726941351) (lf 7453160222693544607756) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 684626317392527492) (lf 9060679720) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 1035927981061849222) (lf 900819985864507432) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 112713566560397) (lf 1053958868151468096) (lf 112713566560397) (lf 112713566560397)) (node (lf 974931) (lf 7674737328758622568468) (lf 974931) (lf 974931))) (node (node (lf 5436088337) (lf 128651921064042) (lf 5436088337) (lf 5436088337)) (node (lf 91882494582086001678942224) (lf 6863008545114027376684) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 117112082825364) (lf 981896877006602316) (lf 117112082825364) (lf 117112082825364)) (node (lf 3244301) (lf 7674611231267590848538) (lf 3244301) (lf 3244301))) (node (node (lf 7896026205551489900678) (lf 8633995044390051610648) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 12819292335) (lf 1035922480349102124) (lf 12819292335) (lf 12819292335)) (node (lf 6241820701) (lf 936836691678330912) (lf 6241820701) (lf 6241820701)) (node (lf 3162431) (lf 1044943976610185258) (lf 3162431) (lf 3162431)))) (node (node (node (lf 1204359) (lf 3473785) (lf 1204359) (lf 1204359)) (node (lf 12819095707) (lf 7822320292945868685340) (lf 12819095707) (lf 12819095707)) (node (lf 44535120437257) (lf 8043699252721969889338) (lf 44535120437257) (lf 44535120437257)) (node (lf 1925227) (lf 7305631306099873546252) (lf 1925227) (lf 1925227))) (node (node (lf 80999653353768227677749252) (lf 1053944576715079738) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 129204361715875) (lf 1053944574500093992) (lf 129204361715875) (lf 129204361715875)) (node (lf 7449731143) (lf 125352379449408) (lf 7449731143) (lf 7449731143)) (node (lf 8121147479) (lf 8191075027137100775446) (lf 8121147479) (lf 8121147479))) (node (node (lf 10134659219) (lf 8633778871607937433624) (lf 10134659219) (lf 10134659219)) (node (lf 11437512784544503578662) (lf 8412553061706957799468) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 122609976533143) (lf 8634058127770183745620) (lf 122609976533143) (lf 122609976533143)) (node (lf 3326231) (lf 7674755346455666966554) (lf 3326231) (lf 3326231))) (node (node (lf 101715631349911) (lf 981868289704280088) (lf 101715631349911) (lf 101715631349911)) (node (lf 13624713411) (lf 1035927976698970166) (lf 13624713411) (lf 13624713411)) (node (lf 778273) (lf 15570763893) (lf 778273) (lf 778273)) (node (lf 3227975) (lf 1044943977012838448) (lf 3227975) (lf 3227975)))) (node (node (node (lf 4630683653) (lf 83571943735320) (lf 4630683653) (lf 4630683653)) (node (lf 88521290481808) (lf 8412670146501176623132) (lf 88521290481808) (lf 88521290481808)) (node (lf 1044945627757707400) (lf 8486484160886587736122) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1071985919098699946) (lf 7674737324360576057356) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 385041) (lf 109960223457352) (lf 385041) (lf 385041)) (node (lf 11879686315) (lf 109958679560232) (lf 11879686315) (lf 11879686315)) (node (lf 7583965261) (lf 954873080219074632) (lf 7583965261) (lf 7583965261)) (node (lf 1007677) (lf 127555698081814) (lf 1007677) (lf 1007677))) (node (node (lf 14295408787) (lf 7896026202248525037592) (lf 14295408787) (lf 14295408787)) (node (lf 1107989974220062870) (lf 8412616112101741101100) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 696393) (lf 8486529212276024311894) (lf 696393) (lf 696393)) (node (lf 3260711) (lf 7305793446681575456800) (lf 3260711) (lf 3260711))) (node (node (lf 87421711769747) (lf 1053928081825529884) (lf 87421711769747) (lf 87421711769747)) (node (lf 125907571876035) (lf 8633995060882726027318) (lf 125907571876035) (lf 125907571876035)) (node (lf 15504007363) (lf 6493974564656153624584) (lf 15504007363) (lf 15504007363)) (node (lf 3473749) (lf 130857454469230) (lf 3473749) (lf 3473749)))) (node (node (node (lf 1122439) (lf 83571944390680) (lf 1122439) (lf 1122439)) (node (lf 1876141) (lf 1053928082228723740) (lf 1876141) (lf 1876141)) (node (lf 129207314768067) (lf 1026930672914726976) (lf 129207314768067) (lf 129207314768067)) (node (lf 13503521126143398363182) (lf 6493974571253223391252) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 1302663) (lf 116557293224020) (lf 1302663) (lf 1302663)) (node (lf 11879702695) (lf 117655261069352) (lf 11879702695) (lf 11879702695)) (node (lf 14430150867) (lf 1035937873511891016) (lf 14430150867) (lf 14430150867)) (node (lf 3187075) (lf 1044957169407737878) (lf 3187075) (lf 3187075))) (node (node (lf 84023517438318590189256710) (lf 981868287690801176) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 4362575931) (lf 954857686519414828) (lf 4362575931) (lf 4362575931)) (node (lf 122610245066907) (lf 1053967664647323748) (lf 122610245066907) (lf 122610245066907)) (node (lf 3440941) (lf 8781650066171335786528) (lf 3440941) (lf 3440941))) (node (node (lf 18143888236557) (lf 6863008536317934354460) (lf 18143888236557) (lf 18143888236557)) (node (lf 8412634141899923931268) (lf 8412697182392592056374) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 61029808136231) (lf 5682263784414951669772) (lf 61029808136231) (lf 61029808136231)) (node (lf 3457381) (lf 7674755370644922777670) (lf 3457381) (lf 3457381))))) (node (node (node (node (lf 155659) (lf 3482023) (lf 155659) (lf 155659)) (node (lf 6375612447) (lf 837755300114546716) (lf 6375612447) (lf 6375612447)) (node (lf 8486430125394151096454) (lf 102262098100282) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 9076870068535266394278) (lf 6125012663782550487052) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 900803498022609030) (lf 918828891312324652) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 162730942472230) (lf 1026920777309929512) (lf 162730942472230) (lf 162730942472230)) (node (lf 114362968260748) (lf 1026938369496236096) (lf 114362968260748) (lf 114362968260748)) (node (lf 811091) (lf 1044949472692011028) (lf 811091) (lf 811091))) (node (node (lf 14026940557) (lf 9060679792) (lf 14026940557) (lf 14026940557)) (node (lf 11879694508) (lf 7822239236948668891180) (lf 11879694508) (lf 11879694508)) (node (lf 5839151127) (lf 1026932873280389196) (lf 5839151127) (lf 5839151127)) (node (lf 3260687) (lf 7674638252865355120666) (lf 3260687) (lf 3260687))) (node (node (lf 13745439023113) (lf 8043735262827291246616) (lf 13745439023113) (lf 13745439023113)) (node (lf 35738356162593) (lf 837769590544482358) (lf 35738356162593) (lf 35738356162593)) (node (lf 6376054815) (lf 792724802137096230) (lf 6376054815) (lf 6376054815)) (node (lf 3350935) (lf 882806693846089776) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1335435) (lf 3375485) (lf 1335435) (lf 1335435)) (node (lf 14966841503) (lf 8486403079600620503068) (lf 14966841503) (lf 14966841503)) (node (lf 128106595147973) (lf 918836586618650682) (lf 128106595147973) (lf 128106595147973)) (node (lf 58830516477995) (lf 1044923083875680268) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 112709673787525) (lf 116557292929088) (lf 112709673787525) (lf 112709673787525)) (node (lf 8633859947400709554314) (lf 112155286831144) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14966989007) (lf 128650914381888) (lf 14966989007) (lf 14966989007)) (node (lf 7986667575) (lf 6494019608349008805910) (lf 7986667575) (lf 7986667575))) (node (node (lf 14161207443) (lf 83570937102360) (lf 14161207443) (lf 14161207443)) (node (lf 105015777091751) (lf 837764096744439852) (lf 105015777091751) (lf 105015777091751)) (node (lf 999917328870719638) (lf 8634103163766457532500) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3277083) (lf 1044926383752790048) (lf 3277083) (lf 3277083))) (node (node (lf 101715631349897) (lf 1035911485232824344) (lf 101715631349897) (lf 101715631349897)) (node (lf 14161600707) (lf 7527172402059630149686) (lf 14161600707) (lf 14161600707)) (node (lf 6241787937) (lf 7231754255613330292744) (lf 6241787937) (lf 6241787937)) (node (lf 3162443) (lf 8781587024572645507120) (lf 3162443) (lf 3162443)))) (node (node (node (lf 13221568645) (lf 900803497418096664) (lf 13221568645) (lf 13221568645)) (node (lf 3422871587) (lf 954848890963263516) (lf 3422871587) (lf 3422871587)) (node (lf 58829979623499) (lf 8634103149472806371386) (lf 58829979623499) (lf 58829979623499)) (node (lf 7315742765) (lf 1044949472155140108) (lf 7315742765) (lf 7315742765))) (node (node (lf 385055) (lf 112159246712908) (lf 385055) (lf 385055)) (node (lf 1433647) (lf 1026932871938015272) (lf 1433647) (lf 1433647)) (node (lf 114912858317001) (lf 8634040106774604464200) (lf 114912858317001) (lf 114912858317001)) (node (lf 14020074998952721350716) (lf 7453367393773962166294) (lf 14020074998952721350716) (lf 14020074998952721350716))) (node (node (lf 117108257235077) (lf 8633895965198249279512) (lf 117108257235077) (lf 117108257235077)) (node (lf 33539064422427) (lf 900814491527741484) (lf 33539064422427) (lf 33539064422427)) (node (lf 598041) (lf 1035945570093285462) (lf 598041) (lf 598041)) (node (lf 3408169) (lf 1044942876427452448) (lf 3408169) (lf 3408169))) (node (node (lf 120407060603027) (lf 6862963500321660567580) (lf 120407060603027) (lf 120407060603027)) (node (lf 117111747322053) (lf 8043735279319965663286) (lf 117111747322053) (lf 117111747322053)) (node (lf 8634112179769926238370) (lf 1044928581165465608) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3440987) (lf 8781541996272953114686) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1122313) (lf 1053928084040663068) (lf 1122313) (lf 1122313)) (node (lf 56628003282983) (lf 837764092583575592) (lf 56628003282983) (lf 56628003282983)) (node (lf 8634058124478159274122) (lf 109959216431168) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16040943791) (lf 1044923084412551188) (lf 16040943791) (lf 16040943791))) (node (node (lf 1695903) (lf 1053959969609433174) (lf 1695903) (lf 1695903)) (node (lf 12819226795) (lf 1053962166686400552) (lf 12819226795) (lf 12819226795)) (node (lf 14698602707) (lf 8043735291414593568844) (lf 14698602707) (lf 14698602707)) (node (lf 3449251) (lf 6272613645666841002010) (lf 3449251) (lf 3449251))) (node (node (lf 87421443301523) (lf 7527172385566955733016) (lf 87421443301523) (lf 87421443301523)) (node (lf 4362575901) (lf 963864885774172204) (lf 4362575901) (lf 4362575901)) (node (lf 122060489244826) (lf 126451891175526) (lf 122060489244826) (lf 122060489244826)) (node (lf 3309873) (lf 7674638259462424887334) (lf 3309873) (lf 3309873))) (node (node (lf 51129505521677) (lf 7822239228152575868956) (lf 51129505521677) (lf 51129505521677)) (node (lf 1630279) (lf 8486529194683838267446) (lf 1630279) (lf 1630279)) (node (lf 128108608643271) (lf 6493920523659648335884) (lf 128108608643271) (lf 128108608643271)) (node (lf 3408231) (lf 8191291226307494019142) (lf 3408231) (lf 3408231))))) (node (node (node (node (lf 548883) (lf 3424627) (lf 548883) (lf 548883)) (node (lf 4228112407) (lf 954848888547180572) (lf 4228112407) (lf 4228112407)) (node (lf 1646665) (lf 7896107285733515526202) (lf 1646665) (lf 1646665)) (node (lf 9076870067985174806694) (lf 7453178237092054122508) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 352267) (lf 94567060668460) (lf 352267) (lf 352267)) (node (lf 58827831877675) (lf 102258876825640) (lf 58827831877675) (lf 58827831877675)) (node (lf 5436465227) (lf 117655797940288) (lf 5436465227) (lf 5436465227)) (node (lf 2023635) (lf 1044919786011836438) (lf 2023635) (lf 2023635))) (node (node (lf 11879587985) (lf 702645109048705048) (lf 11879587985) (lf 11879587985)) (node (lf 3959873587) (lf 819749697698054188) (lf 3959873587) (lf 3959873587)) (node (lf 52232641470535) (lf 1053954471044661324) (lf 52232641470535) (lf 52232641470535)) (node (lf 3195157) (lf 7674701303260138422298) (lf 3195157) (lf 3195157))) (node (node (lf 1677910025) (lf 954846691403137048) (lf 1677910025) (lf 1677910025)) (node (lf 1441187619047604256) (lf 8486340043499488362550) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 14967070935) (lf 101166881873968) (lf 14967070935) (lf 14967070935)) (node (lf 3473729) (lf 7674701315354766327856) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1597603) (lf 3473789) (lf 1597603) (lf 1597603)) (node (lf 4362346525) (lf 7896125283639350624284) (lf 4362346525) (lf 4362346525)) (node (lf 128106595147913) (lf 8634031091878768312378) (lf 128106595147913) (lf 128106595147913)) (node (lf 131407411962059) (lf 7305676342096147333132) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 112710479093893) (lf 9060679744) (lf 112710479093893) (lf 112710479093893)) (node (lf 1417261) (lf 125351036977192) (lf 1417261) (lf 1417261)) (node (lf 16040714443) (lf 8043699260418551283784) (lf 16040714443) (lf 16040714443)) (node (lf 16577781975) (lf 828759098526138390) (lf 16577781975) (lf 16577781975))) (node (node (lf 10182728842672787832836) (lf 7895981166252251250712) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 135802102669463) (lf 963864884029161516) (lf 135802102669463) (lf 135802102669463)) (node (lf 9076798001593970114710) (lf 1035944470581657684) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3490077) (lf 7231916398394055458848) (lf 3490077) (lf 3490077))) (node (node (lf 828750302635278472) (lf 837755296490520604) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 8338874188302428700867) (lf 8412616117599299239990) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 6913040483) (lf 5903624711100845686792) (lf 6913040483) (lf 6913040483)) (node (lf 3375437) (lf 127556503666756) (lf 3375437) (lf 3375437)))) (node (node (node (lf 1220741) (lf 954846693215076376) (lf 1220741) (lf 1220741)) (node (lf 1859747) (lf 8634058096983858167836) (lf 1859747) (lf 1859747)) (node (lf 99740291233317385788735498) (lf 1035930176393625658) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7315693645) (lf 6493929535256949604372) (lf 7315693645) (lf 7315693645))) (node (node (lf 1187979) (lf 963886874261880843) (lf 1187979) (lf 1187979)) (node (lf 7449485359) (lf 963886874261880872) (lf 7449485359) (lf 7449485359)) (node (lf 941365585509941392) (lf 8486484168583169130568) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 1958111) (lf 1044943975268007958) (lf 1958111) (lf 1958111))) (node (node (lf 14295474325) (lf 7896044216647034552344) (lf 14295474325) (lf 14295474325)) (node (lf 94905178124558541550665754) (lf 8486421102795223040044) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 51133398212635) (lf 1026940569861783642) (lf 51133398212635) (lf 51133398212635)) (node (lf 3162411) (lf 8781541979780278698016) (lf 3162411) (lf 3162411))) (node (node (lf 120409073868947) (lf 7822194192156302082076) (lf 120409073868947) (lf 120409073868947)) (node (lf 117111478853765) (lf 954863184077553718) (lf 117111478853765) (lf 117111478853765)) (node (lf 1603345245797105732) (lf 7674728314962298044424) (lf 1603345245797105732) (lf 1603345245797105732)) (node (lf 3277151) (lf 7674737355146901635140) (lf 3277151) (lf 3277151)))) (node (node (node (lf 40134926016521) (lf 94567328481320) (lf 40134926016521) (lf 40134926016521)) (node (lf 88859811084653856798556166) (lf 954857684640038952) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 42336231399437) (lf 1026932871938015296) (lf 42336231399437) (lf 42336231399437)) (node (lf 1657386792662171728) (lf 7305703368091958116372) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 1140957193) (lf 1026940570868416602) (lf 1140957193) (lf 1140957193)) (node (lf 16040583343) (lf 1053967664244621352) (lf 16040583343) (lf 16040583343)) (node (lf 14698569875) (lf 954875279242330188) (lf 14698569875) (lf 14698569875)) (node (lf 3178761) (lf 7305631313796454940698) (lf 3178761) (lf 3178761))) (node (node (lf 118208171548823) (lf 8412616101106624823320) (lf 118208171548823) (lf 118208171548823)) (node (lf 35738356211743) (lf 8634058105779951190060) (lf 35738356211743) (lf 35738356211743)) (node (lf 761947) (lf 666609718919331852) (lf 761947) (lf 761947)) (node (lf 3473719) (lf 828759099868315690) (lf 3473719) (lf 3473719))) (node (node (lf 85837127663781805736230924) (lf 8486322014807327686684) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 98531217785703672605851654) (lf 1035927977370370102) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 131407277777063) (lf 7305577262904345001996) (lf 131407277777063) (lf 131407277777063)) (node (lf 3359083) (lf 1071984267951456326) (lf 3359083) (lf 3359083))))) (node (node (node (node (lf 1138821) (lf 3375481) (lf 1138821) (lf 1138821)) (node (lf 10805829783) (lf 1035913683047809052) (lf 10805829783) (lf 10805829783)) (node (lf 5436416071) (lf 900822187572265018) (lf 5436416071) (lf 5436416071)) (node (lf 128108541542600) (lf 6125039685380314759180) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 1400971) (lf 954863185889493046) (lf 1400971) (lf 1400971)) (node (lf 102816082665643) (lf 963872580610506792) (lf 102816082665643) (lf 102816082665643)) (node (lf 5302214727) (lf 119854821228608) (lf 5302214727) (lf 5302214727)) (node (lf 958565) (lf 7010483406417541988374) (lf 958565) (lf 958565))) (node (node (lf 1204243) (lf 7895909108658213191704) (lf 1204243) (lf 1204243)) (node (lf 34638307680295) (lf 7527109346167288709164) (lf 34638307680295) (lf 34638307680295)) (node (lf 122609976631495) (lf 8634040113371674230868) (lf 122609976631495) (lf 122609976631495)) (node (lf 3211543) (lf 7453376403172240179226) (lf 3211543) (lf 3211543))) (node (node (lf 2214797321) (lf 8634040080386325397528) (lf 2214797321) (lf 2214797321)) (node (lf 5033730115) (lf 954863182198341686) (lf 5033730115) (lf 5033730115)) (node (lf 14967038111) (lf 936845487368699952) (lf 14967038111) (lf 14967038111)) (node (lf 3195205) (lf 1044942877501194288) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1409359877) (lf 9060024331) (lf 1409359877) (lf 1409359877)) (node (lf 88521223381137) (lf 918820093407363100) (lf 88521223381137) (lf 88521223381137)) (node (lf 128107132035209) (lf 8412679170193105797178) (lf 128107132035209) (lf 128107132035209)) (node (lf 130857656139978) (lf 7453277316283856453644) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 7527046280383705464964) (lf 1026930675263766600) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11068532865974057410602) (lf 954873077803057192) (lf 11068532865974057410602) (lf 11068532865974057410602)) (node (lf 8781650092566125297862) (lf 8412670170690432434248) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1007723) (lf 8191147084731138834454) (lf 1007723) (lf 1007723))) (node (node (lf 10268876947) (lf 819738699360550936) (lf 10268876947) (lf 10268876947)) (node (lf 135801968320663) (lf 1053936877918748716) (lf 135801968320663) (lf 135801968320663)) (node (lf 991319) (lf 8412697199984778100822) (lf 991319) (lf 991319)) (node (lf 3277089) (lf 8781442900588476366880) (lf 3277089) (lf 3277089))) (node (node (lf 50031738740763) (lf 954848888546983964) (lf 50031738740763) (lf 50031738740763)) (node (lf 55531042086981) (lf 7822338321638029361206) (lf 55531042086981) (lf 55531042086981)) (node (lf 15772459235) (lf 6493929528659879837704) (lf 15772459235) (lf 15772459235)) (node (lf 3178833) (lf 127556906319946) (lf 3178833) (lf 3178833)))) (node (node (node (lf 73735) (lf 1035911486239457304) (lf 73735) (lf 73735)) (node (lf 1417379) (lf 1026906485001322524) (lf 1417379) (lf 1417379)) (node (lf 129206375243971) (lf 102262635364410) (lf 129206375243971) (lf 129206375243971)) (node (lf 62129856929895) (lf 7231817312605183361044) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 1695889) (lf 1026937272601968724) (lf 1695889) (lf 1695889)) (node (lf 4228243495) (lf 1053958868151468072) (lf 4228243495) (lf 4228243495)) (node (lf 1728595) (lf 8486529204579442917448) (lf 1728595) (lf 1728595)) (node (lf 16577847487) (lf 8781559988681230073878) (lf 16577847487) (lf 16577847487))) (node (node (lf 30238650343447) (lf 900803493190172696) (lf 30238650343447) (lf 30238650343447)) (node (lf 12752216218) (lf 7896161321232462676012) (lf 12752216218) (lf 12752216218)) (node (lf 104576584825608357357961242) (lf 1053962167626055770) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3309867) (lf 8191291205416773091360) (lf 3309867) (lf 3309867))) (node (node (lf 8043618171440365453450) (lf 8486276978811053899804) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 125907840311429) (lf 8486466144289054965814) (lf 125907840311429) (lf 125907840311429)) (node (lf 15638241477) (lf 1044946173351772168) (lf 15638241477) (lf 15638241477)) (node (lf 3514795) (lf 8191291225207982391364) (lf 3514795) (lf 3514795)))) (node (node (node (lf 79791760605864921497911300) (lf 125353386082344) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 127005875298467) (lf 1053936877918584872) (lf 127005875298467) (lf 127005875298467)) (node (lf 100344827939107644646129676) (lf 963886874261880896) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 958563) (lf 1044939577087213588) (lf 958563) (lf 958563))) (node (node (lf 2214731785) (lf 125353386180708) (lf 2214731785) (lf 2214731785)) (node (lf 62125695672361) (lf 126451891093544) (lf 62125695672361) (lf 62125695672361)) (node (lf 102762974726246480931749908) (lf 8412697194487219961932) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 3293449) (lf 8781370839695903424538) (lf 3293449) (lf 3293449))) (node (node (lf 118209782210711) (lf 7822338305145354944536) (lf 118209782210711) (lf 118209782210711)) (node (lf 105015911309471) (lf 8634103141776224976940) (lf 105015911309471) (lf 105015911309471)) (node (lf 761941) (lf 792714906532446228) (lf 761941) (lf 761941)) (node (lf 3440955) (lf 127555698245674) (lf 3440955) (lf 3440955))) (node (node (lf 87971467575444) (lf 837755296893321244) (lf 87971467575444) (lf 87971467575444)) (node (lf 118210990497987) (lf 900822184887844922) (lf 118210990497987) (lf 118210990497987)) (node (lf 131407143526599) (lf 1044916486805815308) (lf 131407143526599) (lf 131407143526599)) (node (lf 3162479) (lf 1044957172897398858) (lf 3162479) (lf 3162479)))))) (node (node (node (node (node (lf 286725) (lf 3408241) (lf 286725) (lf 286725)) (node (lf 2214846491) (lf 8043618171436002656284) (lf 2214846491) (lf 2214846491)) (node (lf 127008023044291) (lf 1026922976333267002) (lf 127008023044291) (lf 127008023044291)) (node (lf 131407143297191) (lf 7674521151578461880332) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 7379382255801213173892) (lf 9329115176) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1035927981531652230) (lf 918834384642424872) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 114362968260804) (lf 116555749425216) (lf 114362968260804) (lf 114362968260804)) (node (lf 974899) (lf 1044943975133790228) (lf 974899) (lf 974899))) (node (node (lf 5436219409) (lf 128652189499498) (lf 5436219409) (lf 5436219409)) (node (lf 91882494649641645491191824) (lf 819749694476828716) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 117112082825364) (lf 8486529206778466173004) (lf 117112082825364) (lf 117112082825364)) (node (lf 3162383) (lf 8191120065332397817882) (lf 3162383) (lf 3162383))) (node (node (lf 7896026205551422750854) (lf 918817894384107544) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12819292319) (lf 1053936878321745964) (lf 12819292319) (lf 12819292319)) (node (lf 6241755165) (lf 127554087198752) (lf 6241755165) (lf 6241755165)) (node (lf 3244351) (lf 8781541985277836836906) (lf 3244351) (lf 3244351)))) (node (node (node (lf 1335431) (lf 3539321) (lf 1335431) (lf 1335431)) (node (lf 14966579355) (lf 7896107269240841109532) (lf 14966579355) (lf 14966579355)) (node (lf 4899512329) (lf 8412634134196832010298) (lf 4899512329) (lf 4899512329)) (node (lf 59930564976683) (lf 7453205258689818394636) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 81000833945388945089052676) (lf 102263910432826) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 129205167055019) (lf 102262098051112) (lf 129205167055019) (lf 129205167055019)) (node (lf 7449862223) (lf 126451354222656) (lf 7449862223) (lf 7449862223)) (node (lf 8121147447) (lf 1044923084546768918) (lf 8121147447) (lf 8121147447))) (node (node (lf 10403094675) (lf 702645112806801432) (lf 10403094675) (lf 10403094675)) (node (lf 11437512784544503578646) (lf 8486340038001930223660) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 135804653068439) (lf 981901274516242516) (lf 135804653068439) (lf 135804653068439)) (node (lf 3162395) (lf 8191291202118238208026) (lf 3162395) (lf 3162395))) (node (node (lf 101715094462601) (lf 8634103130781108699160) (lf 101715094462601) (lf 101715094462601)) (node (lf 14161584323) (lf 1053942375476887606) (lf 14161584323) (lf 14161584323)) (node (lf 6376005665) (lf 15570763899) (lf 6376005665) (lf 6376005665)) (node (lf 3260743) (lf 8781541988576371720240) (lf 3260743) (lf 3260743)))) (node (node (node (lf 9463472261) (lf 774702708119928856) (lf 9463472261) (lf 9463472261)) (node (lf 88521156264080) (lf 8486457122796149047324) (lf 88521156264080) (lf 88521156264080)) (node (lf 1044949476249747592) (lf 8634058113476532584506) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 7584194667) (lf 1044943974596919308) (lf 7584194667) (lf 7584194667))) (node (node (lf 647185) (lf 981896878281670732) (lf 647185) (lf 647185)) (node (lf 11611234445) (lf 109959216431144) (lf 11611234445) (lf 11611234445)) (node (lf 62127843418129) (lf 8043744296414825070664) (lf 62127843418129) (lf 62127843418129)) (node (lf 893021) (lf 1071957876451164182) (lf 893021) (lf 893021))) (node (node (lf 10537345173) (lf 8043600154838469885976) (lf 10537345173) (lf 10537345173)) (node (lf 12416639129) (lf 8486403088396713525292) (lf 12416639129) (lf 12416639129)) (node (lf 991317) (lf 8634103164865969160278) (lf 991317) (lf 991317)) (node (lf 3309863) (lf 7453367399271520305184) (lf 3309863) (lf 3309863))) (node (node (lf 102815008792731) (lf 85769423487004) (lf 102815008792731) (lf 102815008792731)) (node (lf 117111747289283) (lf 918834387058524214) (lf 117111747289283) (lf 117111747289283)) (node (lf 15504007331) (lf 828750301493461000) (lf 15504007331) (lf 15504007331)) (node (lf 3490133) (lf 7674728344649111994430) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1237127) (lf 774704907143184412) (lf 1237127) (lf 1237127)) (node (lf 1876101) (lf 1053928082765594652) (lf 1876101) (lf 1876101)) (node (lf 8043708269824413548682) (lf 1035937872303685696) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 13503516619794991923246) (lf 7231844334202947633172) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1433735) (lf 116557561659476) (lf 1433735) (lf 1433735)) (node (lf 12819243183) (lf 117655797940264) (lf 12819243183) (lf 12819243183)) (node (lf 14698586323) (lf 1053952271484534856) (lf 14698586323) (lf 14698586323)) (node (lf 3195139) (lf 8781650060673777647638) (lf 3195139) (lf 3195139))) (node (node (lf 84023517546404981246148614) (lf 1026904284635594776) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 4094124077) (lf 954857687056285740) (lf 4094124077) (lf 4094124077)) (node (lf 122610245001371) (lf 1053967665184194660) (lf 122610245001371) (lf 122610245001371)) (node (lf 3457325) (lf 1071984265401319456) (lf 3457325) (lf 3457325))) (node (node (lf 51129505521691) (lf 819740898383806492) (lf 51129505521691) (lf 51129505521691)) (node (lf 8412670170696942895236) (lf 8634058111277509328950) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 65427854647335) (lf 5903624713299868942348) (lf 65427854647335) (lf 65427854647335)) (node (lf 3506533) (lf 8191264204709729747014) (lf 3506533) (lf 3506533))))) (node (node (node (node (lf 286731) (lf 3539313) (lf 286731) (lf 286731)) (node (lf 2080595991) (lf 837755300651417628) (lf 2080595991) (lf 2080595991)) (node (lf 8486466154191170060422) (lf 102262634971194) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 8781695141208057757862) (lf 6272586616372495335436) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 1138699) (lf 954857688062918700) (lf 1138699) (lf 1138699)) (node (lf 162730472685576) (lf 1035927976698888232) (lf 162730472685576) (lf 162730472685576)) (node (lf 112713499443340) (lf 1035945568885194816) (lf 112713499443340) (lf 112713499443340)) (node (lf 811059) (lf 1071984264596013076) (lf 811059) (lf 811059))) (node (node (lf 10805715081) (lf 702645107438092312) (lf 10805715081) (lf 10805715081)) (node (lf 97318457409680) (lf 7896026213243641315372) (lf 97318457409680) (lf 97318457409680)) (node (lf 6376054855) (lf 1035940071998275660) (lf 6376054855) (lf 6376054855)) (node (lf 3293455) (lf 1044931880908357658) (lf 3293455) (lf 3293455))) (node (node (lf 1677910037) (lf 8412670144302153367576) (lf 1677910037) (lf 1677910037)) (node (lf 1441187619047702576) (lf 7822257256844736544822) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 52232909938767) (lf 936839989810561062) (lf 52232909938767) (lf 52232909938767)) (node (lf 3375425) (lf 936849889374634032) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1597579) (lf 3391869) (lf 1597579) (lf 1597579)) (node (lf 1318945) (lf 900805694897848348) (lf 1318945) (lf 1318945)) (node (lf 110514274869385) (lf 7896161328929044070458) (lf 110514274869385) (lf 110514274869385)) (node (lf 109412288176133265261609034) (lf 8781370831999322030092) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 95118293082253) (lf 117656804573248) (lf 95118293082253) (lf 95118293082253)) (node (lf 8633913991695816810634) (lf 116553870213160) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 16040730831) (lf 8053981248) (lf 16040730831) (lf 16040730831)) (node (lf 2023655) (lf 828755799991205910) (lf 2023655) (lf 2023655))) (node (node (lf 14161240211) (lf 774702703086764056) (lf 14161240211) (lf 14161240211)) (node (lf 105015777091735) (lf 900814488306450476) (lf 105015777091735) (lf 105015777091735)) (node (lf 1108007568553951382) (lf 1026937270790029396) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3293467) (lf 1044928582776078368) (lf 3293467) (lf 3293467))) (node (node (lf 720660063086346376) (lf 1053925883742339096) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 15235342531) (lf 7822320307239519846454) (lf 15235342531) (lf 15235342531)) (node (lf 663585) (lf 7453115184498247565320) (lf 663585) (lf 663585)) (node (lf 3195211) (lf 1044957171152568368) (lf 3195211) (lf 3195211)))) (node (node (node (lf 10000375941) (lf 900803497686532120) (lf 10000375941) (lf 10000375941)) (node (lf 6644097059) (lf 8412679153700431380508) (lf 6644097059) (lf 6644097059)) (node (lf 99739700883462732043010058) (lf 1026922977138868282) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7584194661) (lf 8781587004781436207116) (lf 7584194661) (lf 7584194661))) (node (node (lf 647199) (lf 112159515148364) (lf 647199) (lf 647199)) (node (lf 3288719403) (lf 1053954470104891432) (lf 3288719403) (lf 3288719403)) (node (lf 114912724066449) (lf 963880278936961096) (lf 114912724066449) (lf 114912724066449)) (node (lf 2023663) (lf 7674728322658879438870) (lf 2023663) (lf 2023663))) (node (node (lf 14295441557) (lf 819738703118647320) (lf 14295441557) (lf 14295441557)) (node (lf 34638576050203) (lf 7822338316140471222316) (lf 34638576050203) (lf 34638576050203)) (node (lf 991257) (lf 1053959968602800214) (lf 991257) (lf 991257)) (node (lf 3424553) (lf 8781532972581023940640) (lf 3424553) (lf 3424553))) (node (node (lf 120409073885339) (lf 774704902110019612) (lf 120409073885339) (lf 120409073885339)) (node (lf 125907840344261) (lf 8412670160794827784246) (lf 125907840344261) (lf 125907840344261)) (node (lf 1876069) (lf 1044931879700398088) (lf 1876069) (lf 1876069)) (node (lf 3473755) (lf 1044946176975650878) (lf 3473755) (lf 3473755)))) (node (node (node (lf 22541129293829) (lf 85771236016156) (lf 22541129293829) (lf 22541129293829)) (node (lf 56628540153895) (lf 94562295316520) (lf 56628540153895) (lf 56628540153895)) (node (lf 1679437) (lf 954875276826345536) (lf 1679437) (lf 1679437)) (node (lf 16040911055) (lf 6494001592850987663380) (lf 16040911055) (lf 16040911055))) (node (node (lf 1695919) (lf 117656804786262) (lf 1695919) (lf 1695919)) (node (lf 16040452267) (lf 119854284357672) (lf 16040452267) (lf 16040452267)) (node (lf 14430134467) (lf 8412670172889455689804) (lf 14430134467) (lf 14430134467)) (node (lf 3482023) (lf 6493974574551758274586) (lf 3482023) (lf 3482023))) (node (node (lf 100615582834835) (lf 7822320290746845429784) (lf 100615582834835) (lf 100615582834835)) (node (lf 4094009373) (lf 963864886311043116) (lf 4094009373) (lf 4094009373)) (node (lf 122060489179290) (lf 128650914431082) (lf 122060489179290) (lf 122060489179290)) (node (lf 3359031) (lf 1044931881713664038) (lf 3359031) (lf 3359031))) (node (node (lf 33537050976269) (lf 7896026204447548293148) (lf 33537050976269) (lf 33537050976269)) (node (lf 56630151028807) (lf 8634103147273783115830) (lf 56630151028807) (lf 56630151028807)) (node (lf 128108608643239) (lf 828743704692031500) (lf 128108608643239) (lf 128108608643239)) (node (lf 3424615) (lf 1044949476047454278) (lf 3424615) (lf 3424615))))) (node (node (node (node (lf 548899) (lf 3506547) (lf 548899) (lf 548899)) (node (lf 6375596055) (lf 963856087936139292) (lf 6375596055) (lf 6375596055)) (node (lf 44535120453701) (lf 8043681238323460374586) (lf 44535120453701) (lf 44535120453701)) (node (lf 128108608659657) (lf 7674539165976971395084) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 614411) (lf 94567329103916) (lf 614411) (lf 614411)) (node (lf 90067113590792198824411146) (lf 900822184887795752) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 5436465223) (lf 1026940568519524416) (lf 5436465223) (lf 5436465223)) (node (lf 1859795) (lf 8781343815899115896854) (lf 1859795) (lf 1859795))) (node (node (lf 14027071633) (lf 7379400274593406222360) (lf 14027071633) (lf 14027071633)) (node (lf 1515669) (lf 819749698234925100) (lf 1515669) (lf 1515669)) (node (lf 65427317907527) (lf 112158240014412) (lf 65427317907527) (lf 65427317907527)) (node (lf 3227925) (lf 7305793443383040573466) (lf 3227925) (lf 3227925))) (node (node (lf 18143619751945) (lf 954846691940007960) (lf 18143619751945) (lf 18143619751945)) (node (lf 1441187618913386528) (lf 837769594302578742) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 122610245099679) (lf 101166881923120) (lf 122610245099679) (lf 122610245099679)) (node (lf 3522881) (lf 1044939578966261808) (lf 3522881) (lf 3522881)))) (node (node (node (lf 7158066364012550996100) (lf 3506557) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 4362346521) (lf 8043699236229295472668) (lf 4362346521) (lf 4362346521)) (node (lf 128107132035269) (lf 954865383100809274) (lf 128107132035269) (lf 128107132035269)) (node (lf 131407411962027) (lf 7453250294686092181516) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 112711552966797) (lf 963880280480464968) (lf 112711552966797) (lf 112711552966797)) (node (lf 33538393350187) (lf 126450682822696) (lf 33538393350187) (lf 33538393350187)) (node (lf 14966972615) (lf 918844283200045128) (lf 14966972615) (lf 14966972615)) (node (lf 16577781943) (lf 7305703369191469744150) (lf 16577781943) (lf 16577781943))) (node (node (lf 10182981044251920580612) (lf 8412490000317058220056) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 105015642742935) (lf 981879282807078956) (lf 105015642742935) (lf 105015642742935)) (node (lf 712789) (lf 1053958868554301524) (lf 712789) (lf 712789)) (node (lf 3522845) (lf 7305703374689027883040) (lf 3522845) (lf 3522845))) (node (node (lf 828750302635262088) (lf 85766202261532) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 1613893) (lf 8633977046484216512566) (lf 1613893) (lf 1613893)) (node (lf 7181475939) (lf 6493920521460625080328) (lf 7181475939) (lf 7181475939)) (node (lf 3391821) (lf 936857586492899398) (lf 3391821) (lf 3391821)))) (node (node (node (lf 13221666949) (lf 963853892201398296) (lf 13221666949) (lf 13221666949)) (node (lf 11476983971) (lf 981870488190664732) (lf 11476983971) (lf 11476983971)) (node (lf 120410416455883) (lf 1035930176930496570) (lf 120410416455883) (lf 120410416455883)) (node (lf 7315693613) (lf 1044917586854330388) (lf 7315693613) (lf 7315693613))) (node (node (lf 1187975) (lf 963886877818667092) (lf 1187975) (lf 1187975)) (node (lf 3154468903) (lf 981901273039798312) (lf 3154468903) (lf 3154468903)) (node (lf 114912791199888) (lf 8634058121173113978952) (lf 114912791199888) (lf 114912791199888)) (node (lf 1958079) (lf 8781541974282720559126) (lf 1958079) (lf 1958079))) (node (node (lf 14295408773) (lf 8043618169236979400728) (lf 14295408773) (lf 14295408773)) (node (lf 94905178115550791936065562) (lf 8633995055385167888428) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 52232909840411) (lf 1035947768579670106) (lf 52232909840411) (lf 52232909840411)) (node (lf 3195179) (lf 7674755349754201849888) (lf 3195179) (lf 3195179))) (node (node (lf 6862900449933387776138) (lf 7895981168451274506268) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 125907571875973) (lf 954863184614424630) (lf 125907571875973) (lf 125907571875973)) (node (lf 1603345246266892356) (lf 1044942874816839688) (lf 1603345246266892356) (lf 1603345246266892356)) (node (lf 3318163) (lf 1044943978355015748) (lf 3318163) (lf 3318163)))) (node (node (node (lf 40134926082057) (lf 109960223064104) (lf 40134926082057) (lf 40134926082057)) (node (lf 88859811120685952419553286) (lf 963864884028997672) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 44535388872717) (lf 1053954470104891456) (lf 44535388872717) (lf 44535388872717)) (node (lf 1657386792662171696) (lf 7674638249566820237332) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 2214731789) (lf 119855828107354) (lf 2214731789) (lf 2214731789)) (node (lf 8781505959783715651750) (lf 125351842578472) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 8043744303020015894674) (lf 8412679180088710447180) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 3211529) (lf 7674566195271317061658) (lf 3211529) (lf 3211529))) (node (node (lf 118209782161559) (lf 8633977029991542095896) (lf 118209782161559) (lf 118209782161559)) (node (lf 96111964126363120197550110) (lf 981879284283686956) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 6241869909) (lf 720652914045222924) (lf 6241869909) (lf 6241869909)) (node (lf 3522871) (lf 7010555475006696325162) (lf 3522871) (lf 3522871))) (node (node (lf 88521223397517) (lf 8633895967397272535068) (lf 88521223397517) (lf 88521223397517)) (node (lf 98531217821732469624815622) (lf 1035927977907241014) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 135805324288199) (lf 7453151215494289850380) (lf 135805324288199) (lf 135805324288199)) (node (lf 3391851) (lf 8191291228506517274698) (lf 3391851) (lf 3391851))))) (node (node (node (node (lf 1204357) (lf 3408249) (lf 1204357) (lf 1204357)) (node (lf 12819112095) (lf 1053928081825726492) (lf 12819112095) (lf 12819112095)) (node (lf 44535120453641) (lf 900822188109135930) (lf 44535120453641) (lf 44535120453641)) (node (lf 128108541542600) (lf 6272613637970259607564) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 1663115) (lf 963870384875814966) (lf 1663115) (lf 1663115)) (node (lf 102815948431523) (lf 981886979388424232) (lf 102815948431523) (lf 102815948431523)) (node (lf 6375989323) (lf 1035953265466703936) (lf 6375989323) (lf 6375989323)) (node (lf 958549) (lf 7231844335302459260950) (lf 958549) (lf 958549))) (node (node (lf 1543675923) (lf 8043483061248158040088) (lf 1543675923) (lf 1543675923)) (node (lf 34638307581975) (lf 7822257251347178405932) (lf 34638307581975) (lf 34638307581975)) (node (lf 122609976631447) (lf 963886876006727764) (lf 122609976631447) (lf 122609976631447)) (node (lf 3227927) (lf 7674737332057157451802) (lf 3227927) (lf 3227927))) (node (node (lf 84122774184073) (lf 963853890657894424) (lf 84122774184073) (lf 84122774184073)) (node (lf 5033746499) (lf 963870381587300406) (lf 5033746499) (lf 5033746499)) (node (lf 1004422578034032798) (lf 999895882152001584) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3227973) (lf 7453376415266868084784) (lf 3227973) (lf 3227973)))) (node (node (node (lf 4630585349) (lf 109960223064075) (lf 4630585349) (lf 4630585349)) (node (lf 725166411895472272) (lf 918820093944234012) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 1044949476249747652) (lf 8486466146488078221370) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 130857656139946) (lf 1044931879968833548) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 7527046286980775231620) (lf 1026930675532202056) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 90673421238059478307651596) (lf 981894675969933352) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1712209) (lf 8486457146985404858440) (lf 1712209) (lf 1712209)) (node (lf 1007707) (lf 1044931880639922198) (lf 1007707) (lf 1007707))) (node (node (lf 117108257235091) (lf 7379517368183718068248) (lf 117108257235091) (lf 117108257235091)) (node (lf 1107989974287311014) (lf 94565516705836) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 712729) (lf 8486484176279750525014) (lf 712729) (lf 712729)) (node (lf 3162407) (lf 127555698163744) (lf 3162407) (lf 3162407))) (node (node (lf 85231410240267290920763402) (lf 963856087935942684) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 97926681079912863791333380) (lf 7896125297933001785398) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15369789635) (lf 828744803935240200) (lf 15369789635) (lf 15369789635)) (node (lf 3211601) (lf 127557308973136) (lf 3211601) (lf 3211601)))) (node (node (node (lf 188423) (lf 1053925884748972056) (lf 188423) (lf 188423)) (node (lf 15369347235) (lf 8634112140179386712092) (lf 15369347235) (lf 15369347235)) (node (lf 129207314784459) (lf 954873077803057216) (lf 129207314784459) (lf 129207314784459)) (node (lf 62129856929839) (lf 7674539170375017906196) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 1302667) (lf 1035944471588290644) (lf 1302667) (lf 1302667)) (node (lf 7449468967) (lf 116555749425192) (lf 7449468967) (lf 7449468967)) (node (lf 5839167571) (lf 8634103157169387765832) (lf 5839167571) (lf 5839167571)) (node (lf 16577716415) (lf 8191291199919214952470) (lf 16577716415) (lf 16577716415))) (node (node (lf 47832447000599) (lf 918817891968090136) (lf 47832447000599) (lf 47832447000599)) (node (lf 104466155389082) (lf 8043735273822407524396) (lf 104466155389082) (lf 104466155389082)) (node (lf 104576584825608357357895706) (lf 119854821408858) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3326251) (lf 1044949473497317408) (lf 3326251) (lf 3326251))) (node (node (lf 8043618172539877081226) (lf 8633850931400998748188) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 125908377182341) (lf 8634040096878999814198) (lf 125908377182341) (lf 125908377182341)) (node (lf 127558718603460) (lf 1044949471886704648) (lf 127558718603460) (lf 127558718603460)) (node (lf 3375461) (lf 1044949475913236548) (lf 3375461) (lf 3375461)))) (node (node (node (lf 79791760605869320014209030) (lf 126452897726504) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 127005875364007) (lf 94565516541992) (lf 127005875364007) (lf 127005875364007)) (node (lf 100344827939109294114897932) (lf 981901273039798336) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 958547) (lf 7453367392674450538516) (lf 958547) (lf 958547))) (node (node (lf 3288473609) (lf 125353386246244) (lf 3288473609) (lf 3288473609)) (node (lf 62126769446957) (lf 128650377510952) (lf 62126769446957) (lf 62126769446957)) (node (lf 117112149942421) (lf 8486484170782192386124) (lf 117112149942421) (lf 117112149942421)) (node (lf 3326217) (lf 6494019610548032061466) (lf 3326217) (lf 3326217))) (node (node (lf 6715326495144419672198) (lf 7896125281440327368728) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12819325111) (lf 1026915280557473836) (lf 12819325111) (lf 12819325111)) (node (lf 761933) (lf 127553281941524) (lf 761933) (lf 761933)) (node (lf 3473723) (lf 7305793452179133595690) (lf 3473723) (lf 3473723))) (node (node (lf 87971467575436) (lf 7379535384781250838556) (lf 87971467575436) (lf 87971467575436)) (node (lf 127007083520195) (lf 918836583665762362) (lf 127007083520195) (lf 127007083520195)) (node (lf 131407143526567) (lf 8781316788803793485836) (lf 131407143526567) (lf 131407143526567)) (node (lf 3244399) (lf 1044957173300052048) (lf 3244399) (lf 3244399)))))) (node (node (node (node (node (lf 548869) (lf 3441009) (lf 548869) (lf 548869)) (node (lf 2214846487) (lf 8412553052910864777244) (lf 2214846487) (lf 2214846487)) (node (lf 127008023109831) (lf 1035930175722225722) (lf 127008023109831) (lf 127008023109831)) (node (lf 135805189808295) (lf 1044917586317459468) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 900799099506311300) (lf 94567328645164) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 8486322024707295297670) (lf 954863182198259752) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 936861435992506508) (lf 116556286296128) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 1007715) (lf 7674755343157132083220) (lf 1007715) (lf 1007715))) (node (node (lf 9731940489) (lf 128651921129578) (lf 9731940489) (lf 9731940489)) (node (lf 91882494649641645491159056) (lf 7379517379178834346028) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 14295793812) (lf 8634103159368411021388) (lf 14295793812) (lf 14295793812)) (node (lf 3211535) (lf 8781415875692177211418) (lf 3211535) (lf 3211535))) (node (node (lf 1253401) (lf 918817894920978456) (lf 1253401) (lf 1253401)) (node (lf 860289795624386718) (lf 1053936878858616876) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 1826911) (lf 1071944680499691552) (lf 1826911) (lf 1826911)) (node (lf 3277119) (lf 7674755355251759988778) (lf 3277119) (lf 3277119)))) (node (node (node (lf 1597575) (lf 3187075) (lf 1597575) (lf 1597575)) (node (lf 12819095703) (lf 8043681221830785957916) (lf 12819095703) (lf 12819095703)) (node (lf 5436416009) (lf 8633995063081749282874) (lf 5436416009) (lf 5436416009)) (node (lf 61030076801099) (lf 7674566187574735667212) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 81000834017446539126980612) (lf 102263910498362) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 129205167022243) (lf 102262634922024) (lf 129205167022243) (lf 129205167022243)) (node (lf 14027448523) (lf 126451891093568) (lf 14027448523) (lf 14027448523)) (node (lf 7986798679) (lf 8781370837496880168982) (lf 7986798679) (lf 7986798679))) (node (node (lf 14161191059) (lf 83567179005976) (lf 14161191059) (lf 14161191059)) (node (lf 11437512780695877238806) (lf 8633913990591875072044) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 135804116066455) (lf 981901275053113428) (lf 135804116066455) (lf 135804116066455)) (node (lf 3195163) (lf 1044949473094664218) (lf 3195163) (lf 3195163))) (node (node (lf 88520954912905) (lf 1026904285441196056) (lf 88520954912905) (lf 88520954912905)) (node (lf 15235326147) (lf 100063074844726) (lf 15235326147) (lf 15235326147)) (node (lf 761937) (lf 127556503167044) (lf 761937) (lf 761937)) (node (lf 3293511) (lf 1044946176036126768) (lf 3293511) (lf 3293511)))) (node (node (node (lf 10000343173) (lf 837753102634795032) (lf 10000343173) (lf 10000343173)) (node (lf 1335331) (lf 8634031075386093895708) (lf 1335331) (lf 1335331)) (node (lf 1044949476249731208) (lf 981886980865081402) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 7315742821) (lf 8781541968785162420236) (lf 7315742821) (lf 7315742821))) (node (node (lf 253963) (lf 1026932874287022156) (lf 253963) (lf 253963)) (node (lf 11879686285) (lf 954875276826345512) (lf 11879686285) (lf 11879686285)) (node (lf 7583965257) (lf 8412679177889687191624) (lf 7583965257) (lf 7583965257)) (node (lf 892989) (lf 1044939577221431318) (lf 892989) (lf 892989))) (node (node (lf 117108525703317) (lf 8412535036313332006936) (lf 117108525703317) (lf 117108525703317)) (node (lf 12416630936) (lf 8633977040986658373676) (lf 12416630936) (lf 12416630936)) (node (lf 696345) (lf 1026938370838528086) (lf 696345) (lf 696345)) (node (lf 3326247) (lf 7674728328156437577760) (lf 3326247) (lf 3326247))) (node (node (lf 120407194837147) (lf 85769960357916) (lf 120407194837147) (lf 120407194837147)) (node (lf 125907840311491) (lf 918834387595395126) (lf 125907840311491) (lf 125907840311491)) (node (lf 15772442819) (lf 1044923083607244808) (lf 15772442819) (lf 15772442819)) (node (lf 3359067) (lf 7674737351848366751806) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1368199) (lf 85771235622940) (lf 1368199) (lf 1368199)) (node (lf 125355869618308) (lf 85769960947740) (lf 125355869618308) (lf 125355869618308)) (node (lf 8634004080183119200394) (lf 1053952271081603136) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16040943847) (lf 7674566191972782178324) (lf 16040943847) (lf 16040943847))) (node (node (lf 1695879) (lf 1026938371845161046) (lf 1695879) (lf 1695879)) (node (lf 16040468655) (lf 1026940568519524392) (lf 16040468655) (lf 16040468655)) (node (lf 14295916739) (lf 1053952272021405768) (lf 14295916739) (lf 14295916739)) (node (lf 3318163) (lf 1071984264730230806) (lf 3318163) (lf 3318163))) (node (node (lf 84023517546408279848181766) (lf 1053925882802470936) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 4094124061) (lf 8412679162496524402732) (lf 4094124061) (lf 4094124061)) (node (lf 120410684874907) (lf 125352379547748) (lf 120410684874907) (lf 120410684874907)) (node (lf 3522861) (lf 7231916401692590342182) (lf 3522861) (lf 3522861))) (node (node (lf 15944730714125) (lf 7379517370382741323804) (lf 15944730714125) (lf 15944730714125)) (node (lf 8412670172895966150788) (lf 981884781841825846) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 13208400242012121219110) (lf 6124985642184786214924) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3539301) (lf 1044946177512521798) (lf 3539301) (lf 3539301))))) (node (node (node (node (lf 548875) (lf 3359091) (lf 548875) (lf 548875)) (node (lf 4228112411) (lf 900805692213428252) (lf 4228112411) (lf 4228112411)) (node (lf 8486466157489772093574) (lf 7527172404258653405242) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 9076843046387410583718) (lf 7231817308207136849932) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 106507) (lf 1053936880133685292) (lf 106507) (lf 106507)) (node (lf 162730942472200) (lf 100063074762792) (lf 162730942472200) (lf 162730942472200)) (node (lf 114362968211596) (lf 1053959967663112256) (lf 114362968211596) (lf 114362968211596)) (node (lf 111830139851395718072385586) (lf 5903651740395191353366) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 11879456905) (lf 6346382606463792283672) (lf 11879456905) (lf 11879456905)) (node (lf 11879694480) (lf 8043600165833586163756) (lf 11879694480) (lf 11879694480)) (node (lf 6376054807) (lf 1035940072535146572) (lf 6376054807) (lf 6376054807)) (node (lf 3326223) (lf 936849887898239002) (lf 3326223) (lf 3326223))) (node (node (lf 18143619768329) (lf 8486457120597125791768) (lf 18143619768329) (lf 18143619768329)) (node (lf 1441187619047702560) (lf 7896044233139708969014) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 12913148743045081579550) (lf 127554489851942) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3408193) (lf 127555698294832) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1335443) (lf 3416479) (lf 1335443) (lf 1335443)) (node (lf 35736342732825) (lf 900805695434719260) (lf 35736342732825) (lf 35736342732825)) (node (lf 128107132035271) (lf 8043735281518988918842) (lf 128107132035271) (lf 128107132035271)) (node (lf 109412288176133265261609002) (lf 6494001588452941152268) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 112710479126669) (lf 119856096297024) (lf 112710479126669) (lf 112710479126669)) (node (lf 8633913990596238000266) (lf 117653516058664) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 13893198023) (lf 7822338331533634011208) (lf 13893198023) (lf 13893198023)) (node (lf 2023639) (lf 1044928582104989718) (lf 2023639) (lf 2023639))) (node (node (lf 945840594210685075) (lf 7527046284777389129752) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 101717107859607) (lf 918828887084367916) (lf 101717107859607) (lf 101717107859607)) (node (lf 1108003719927611542) (lf 1026937271326900308) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3375389) (lf 828759099197227040) (lf 3375389) (lf 3375389))) (node (node (lf 828750302635278484) (lf 83570937692184) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 14161633475) (lf 7896107283534492270646) (lf 14161633475) (lf 14161633475)) (node (lf 1585318752055590944) (lf 7674476113383164837896) (lf 1585318752055590944) (lf 1585318752055590944)) (node (lf 3244363) (lf 127556101013566) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1155205) (lf 918817896196046872) (lf 1155205) (lf 1155205)) (node (lf 1368227) (lf 8486466129995403804700) (lf 1368227) (lf 1368227)) (node (lf 99740291179273090748661770) (lf 1026922977675739194) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7584194637) (lf 1071984264059142156) (lf 7584194637) (lf 7584194637))) (node (node (lf 647215) (lf 963886874261880839) (lf 647215) (lf 647215)) (node (lf 3288719399) (lf 112157702848552) (lf 3288719399) (lf 3288719399)) (node (lf 114912791199944) (lf 963880279473832008) (lf 114912791199944) (lf 114912791199944)) (node (lf 2023647) (lf 1044942875756363798) (lf 2023647) (lf 2023647))) (node (node (lf 10537312389) (lf 7379535382582227583000) (lf 10537312389) (lf 10537312389)) (node (lf 32439015923739) (lf 8043699245025388494892) (lf 32439015923739) (lf 32439015923739)) (node (lf 8120770585) (lf 117655798153302) (lf 8120770585) (lf 8120770585)) (node (lf 3457321) (lf 7674737335355692335136) (lf 3457321) (lf 3457321))) (node (node (lf 102815008776339) (lf 7379472334386467536924) (lf 102815008776339) (lf 102815008776339)) (node (lf 112713432342661) (lf 8486457137089800208438) (lf 112713432342661) (lf 112713432342661)) (node (lf 13134604257418382426180) (lf 127555697967112) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3490139) (lf 1044949475510583358) (lf 3490139) (lf 3490139)))) (node (node (node (lf 40133852209157) (lf 85771236081692) (lf 40133852209157) (lf 40133852209157)) (node (lf 56628540203047) (lf 900814488306286632) (lf 56628540203047) (lf 56628540203047)) (node (lf 44535388921925) (lf 963882476215304256) (lf 44535388921925) (lf 44535388921925)) (node (lf 1076488969238724782) (lf 1044926382947483668) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 7600842271574581133446) (lf 117656804851798) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 12819226791) (lf 119854821228584) (lf 12819226791) (lf 12819226791)) (node (lf 14430134419) (lf 8634031101774372962380) (lf 14430134419) (lf 14430134419)) (node (lf 3547567) (lf 7010483408616565243930) (lf 3547567) (lf 3547567))) (node (node (lf 118207768879251) (lf 7896107267041817853976) (lf 118207768879251) (lf 118207768879251)) (node (lf 1564735) (lf 8412697176895033917484) (lf 1564735) (lf 1564735)) (node (lf 120410617757850) (lf 127552476635144) (lf 120410617757850) (lf 120410617757850)) (node (lf 3408183) (lf 127555698212902) (lf 3408183) (lf 3408183))) (node (node (lf 85837127663781805736280084) (lf 8043600157037493141532) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 56630687899719) (lf 1026920778115612726) (lf 56630687899719) (lf 56630687899719)) (node (lf 135805726957799) (lf 7010429357724455305228) (lf 135805726957799) (lf 135805726957799)) (node (lf 3457383) (lf 8781587036667273412678) (lf 3457383) (lf 3457383))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539315) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 6375858207) (lf 981870486714056732) (lf 6375858207) (lf 6375858207)) (node (lf 4899528773) (lf 8412616119798322495546) (lf 4899528773) (lf 4899528773)) (node (lf 128108541542600) (lf 1044919785340747788) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 1155211) (lf 900819990092513334) (lf 1155211) (lf 1155211)) (node (lf 90068884478223274941366282) (lf 918836583665713192) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 6376005711) (lf 1053962166686400576) (lf 6376005711) (lf 6376005711)) (node (lf 16510632146) (lf 6493974572352735019030) (lf 16510632146) (lf 16510632146))) (node (node (lf 14027202705) (lf 7526974227183351070744) (lf 14027202705) (lf 14027202705)) (node (lf 1507476) (lf 837764092986343468) (lf 1507476) (lf 1507476)) (node (lf 52232641372183) (lf 8043744303011894837332) (lf 52232641372183) (lf 52232641372183)) (node (lf 3277077) (lf 7674728324857902694426) (lf 3277077) (lf 3277077))) (node (node (lf 2214797333) (lf 8043744270026546003992) (lf 2214797333) (lf 2214797333)) (node (lf 1597507) (lf 900819985864589366) (lf 1597507) (lf 1597507)) (node (lf 14967070879) (lf 855780694075883568) (lf 14967070879) (lf 14967070879)) (node (lf 3547567) (lf 7305793455477668479024) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1089541) (lf 3539325) (lf 1089541) (lf 1089541)) (node (lf 87045020344130017658339344) (lf 8412634117704157593628) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 114912455598217) (lf 954865383637680186) (lf 114912455598217) (lf 114912455598217)) (node (lf 131407411765419) (lf 828759097855049740) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 6346382602072256233604) (lf 981894675969933319) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 26941055131661) (lf 7516717096) (lf 26941055131661) (lf 26941055131661)) (node (lf 16040714439) (lf 7896161336625625464904) (lf 16040714439) (lf 16040714439)) (node (lf 16577650871) (lf 7453277321781414592534) (lf 16577650871) (lf 16577650871))) (node (node (lf 10182981046451145187332) (lf 774702706307989528) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 135802505322663) (lf 1026915279751872556) (lf 135802505322663) (lf 135802505322663)) (node (lf 8120885333) (lf 1053958869091172436) (lf 8120885333) (lf 8120885333)) (node (lf 3178785) (lf 8191147090228696973344) (lf 3178785) (lf 3178785))) (node (node (lf 1269787) (lf 900805692213231644) (lf 1269787) (lf 1269787)) (node (lf 55530505183301) (lf 900819988549009462) (lf 55530505183301) (lf 55530505183301)) (node (lf 7181492323) (lf 1044916486537379848) (lf 7181492323) (lf 7181492323)) (node (lf 3457357) (lf 127556637884486) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1613957) (lf 981868290979348504) (lf 1613957) (lf 1613957)) (node (lf 15235080355) (lf 981870488727535644) (lf 15235080355) (lf 15235080355)) (node (lf 129206509478091) (lf 1053944574903140410) (lf 129206509478091) (lf 129206509478091)) (node (lf 7315497005) (lf 6125012668180596998164) (lf 7315497005) (lf 7315497005))) (node (node (lf 1302673) (lf 981901276059746388) (lf 1302673) (lf 1302673)) (node (lf 4228243499) (lf 1026937269984591912) (lf 4228243499) (lf 4228243499)) (node (lf 114912791167120) (lf 981894677446475848) (lf 114912791167120) (lf 114912791167120)) (node (lf 1827007) (lf 7674755344256643710998) (lf 1827007) (lf 1827007))) (node (node (lf 7822122132367603810436) (lf 8486340027006813945880) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 105015911211163) (lf 918828889500385324) (lf 105015911211163) (lf 105015911211163)) (node (lf 50033349713947) (lf 1035947769116541018) (lf 50033349713947) (lf 50033349713947)) (node (lf 3244331) (lf 1044946174962384928) (lf 3244331) (lf 3244331))) (node (node (lf 8043492070650799079562) (lf 8043555121041219354652) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 125908377247941) (lf 8043744286519220420662) (lf 125908377247941) (lf 125908377247941)) (node (lf 15638241507) (lf 1044943974328483848) (lf 15638241507) (lf 15638241507)) (node (lf 3408225) (lf 8781541999571487998020) (lf 3408225) (lf 3408225)))) (node (node (node (lf 79790579942186610048679940) (lf 116557292929064) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 88859811120685952352403462) (lf 981879282806915112) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 100344827939109294114947140) (lf 112157702848576) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 13577312605488510795824) (lf 1044931880505704468) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 3288473613) (lf 119856096542810) (lf 3288473613) (lf 3288473613)) (node (lf 1450033) (lf 125352379449384) (lf 1450033) (lf 1450033)) (node (lf 1744981) (lf 963882477960216652) (lf 1744981) (lf 1744981)) (node (lf 3227913) (lf 8191075029336124031002) (lf 3227913) (lf 3227913))) (node (node (lf 100615985488019) (lf 900803495874592792) (lf 100615985488019) (lf 100615985488019)) (node (lf 11732417495893935505438) (lf 981879284820557868) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 6241869901) (lf 720652914447876108) (lf 6241869901) (lf 6241869901)) (node (lf 3359035) (lf 7305703380186586021930) (lf 3359035) (lf 3359035))) (node (node (lf 86322065875085) (lf 819740901605031964) (lf 86322065875085) (lf 86322065875085)) (node (lf 98531217821735768226848774) (lf 1053942376416755766) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 135805324288167) (lf 7674512144379207122956) (lf 135805324288167) (lf 135805324288167)) (node (lf 3441003) (lf 1044949476315889738) (lf 3441003) (lf 3441003))))) (node (node (node (node (lf 1335429) (lf 3424633) (lf 1335429) (lf 1335429)) (node (lf 14966595743) (lf 85769423683612) (lf 14966595743) (lf 14966595743)) (node (lf 4899528713) (lf 7822338323837052616762) (lf 4899528713) (lf 4899528713)) (node (lf 15638249672) (lf 6493974566855176880140) (lf 15638249672) (lf 15638249672))) (node (node (lf 1155085) (lf 100064618807350) (lf 1155085) (lf 1155085)) (node (lf 129204227498147) (lf 1026922976333217832) (lf 129204227498147) (lf 129204227498147)) (node (lf 7449731147) (lf 1053967664244621376) (lf 7449731147) (lf 7449731147)) (node (lf 2023543) (lf 7305631311597431685142) (lf 2023543) (lf 2023543))) (node (node (lf 1812111379) (lf 8412417942723020161048) (lf 1812111379) (lf 1812111379)) (node (lf 65425170161703) (lf 7896044227642150830124) (lf 65425170161703) (lf 65425170161703)) (node (lf 118211661586583) (lf 963886876543598676) (lf 118211661586583) (lf 118211661586583)) (node (lf 3277079) (lf 1044943975536443418) (lf 3277079) (lf 3277079))) (node (node (lf 101715094462613) (lf 963853891194765336) (lf 101715094462613) (lf 101715094462613)) (node (lf 6644359235) (lf 981884780365217846) (lf 6644359235) (lf 6644359235)) (node (lf 6376103969) (lf 127555160940592) (lf 6376103969) (lf 6376103969)) (node (lf 3162439) (lf 7674737344151785357360) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1409392645) (lf 128652189450247) (lf 1409392645) (lf 1409392645)) (node (lf 88521290514584) (lf 7896161312436369653788) (lf 88521290514584) (lf 88521290514584)) (node (lf 936859236700815496) (lf 963872582892437562) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 130857655943338) (lf 127555697999884) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 139275) (lf 109960223391816) (lf 139275) (lf 139275)) (node (lf 11068532865973856059404) (lf 1035937872303685672) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 5436448841) (lf 8634031099575349706824) (lf 5436448841) (lf 5436448841)) (node (lf 1007675) (lf 8781442895090918227990) (lf 1007675) (lf 1007675))) (node (node (lf 10537312403) (lf 7527091320773662916632) (lf 10537312403) (lf 10537312403)) (node (lf 1107989974287310998) (lf 94566053576748) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 8120885321) (lf 8634058128869695373398) (lf 8120885321) (lf 8120885321)) (node (lf 3211559) (lf 7305766425083811184672) (lf 3211559) (lf 3211559))) (node (node (lf 85232590831888008332066826) (lf 981870486713860124) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 112713432342723) (lf 8043699250522946633782) (lf 112713432342723) (lf 112713432342723)) (node (lf 15369789603) (lf 1044917586049024008) (lf 15369789603) (lf 15369789603)) (node (lf 3244369) (lf 1071971072872398928) (lf 3244369) (lf 3244369)))) (node (node (node (lf 319495) (lf 1053925885017407512) (lf 319495) (lf 319495)) (node (lf 1876131) (lf 1035913683719208988) (lf 1876131) (lf 1876131)) (node (lf 129206509461699) (lf 963880277192015936) (lf 129206509461699) (lf 129206509461699)) (node (lf 110620845065368920025317422) (lf 6125039689778361270292) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1433739) (lf 1053958870366240852) (lf 1433739) (lf 1433739)) (node (lf 7449600047) (lf 116556286296104) (lf 7449600047) (lf 7449600047)) (node (lf 6107603027) (lf 1026930673720262728) (lf 6107603027) (lf 6107603027)) (node (lf 16040845503) (lf 1044949472826228758) (lf 16040845503) (lf 16040845503))) (node (node (lf 47832447049751) (lf 954846689523925016) (lf 47832447049751) (lf 47832447049751)) (node (lf 12550750362) (lf 8412670155297269645356) (lf 12550750362) (lf 12550750362)) (node (lf 104576584816600607743361050) (lf 1035953266137808996) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3375405) (lf 8781587015776552484896) (lf 3375405) (lf 3375405))) (node (node (lf 1286173) (lf 774704905331245084) (lf 1286173) (lf 1286173)) (node (lf 8412670172896167502018) (lf 963870383332311094) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1892455) (lf 1071984263790706696) (lf 1892455) (lf 1892455)) (node (lf 3391845) (lf 8781587035567761784900) (lf 3391845) (lf 3391845)))) (node (node (node (lf 84122371432581) (lf 128651921014824) (lf 84122371432581) (lf 84122371432581)) (node (lf 819750800901554310) (lf 94566053412904) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 114912724082885) (lf 1026937269984591936) (lf 114912724082885) (lf 114912724082885)) (node (lf 1007735) (lf 7674728321559367811092) (lf 1007735) (lf 1007735))) (node (node (lf 5435957257) (lf 125353654681700) (lf 5435957257) (lf 5435957257)) (node (lf 62126769446953) (lf 128650914381864) (lf 62126769446953) (lf 62126769446953)) (node (lf 14295908548) (lf 8634058123372137234508) (lf 14295908548) (lf 14295908548)) (node (lf 3178765) (lf 828755800259641370) (lf 3178765) (lf 3178765))) (node (node (lf 7895918115861830975622) (lf 8043699234030272217112) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12819325103) (lf 1026915281094344748) (lf 12819325103) (lf 12819325103)) (node (lf 761885) (lf 792721503199559712) (lf 761885) (lf 761885)) (node (lf 3506491) (lf 1044942877098541098) (lf 3506491) (lf 3506491))) (node (node (lf 86321998758028) (lf 7527109337371195686940) (lf 86321998758028) (lf 86321998758028)) (node (lf 118211393167559) (lf 954865381221597242) (lf 118211393167559) (lf 118211393167559)) (node (lf 127008828350631) (lf 5903633720499123699724) (lf 127008828350631) (lf 127008828350631)) (node (lf 3285391) (lf 8781650092559614853200) (lf 3285391) (lf 3285391)))))))
set_option maxRecDepth 524288 in
private def p37410 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x5f400e910c8107067404147178ffe1c5a384c05b01a2016c38488190e3a44d40b051638ce213228b0c0932201145628a85132075457e3cf86f28dcf016c04a86e72281457640687970f2a0e528adc7270f414566033842f0bf2103a8abc39d226d437686e80d0a1770b5485d51558b0a40ea8a9c117229d45463d087ad90521eb28a7c09b05c203ba382c05b01a21c1441386f300f6001485e50e381a2438c0b1446b813a11aa8a6c06705c603ba8a4c20f012245228a5c31d0e8945260909147863a44028a2c039014d4506249805b073a45028a1c05b228310741f9513da27a034289fc7bb099144f638486f700f51c3e38780d0a2770c5419f513980b6063c0b151378c52114a89ac31904fd1ce60c78738a2671c1406850bda17a09ca896d12d01a1204641788110d1d44c60c780fb05120b3c3a2512f868a0cfa878c38b060d42d607480e32169432e06b80e9061d1d1602d90f10faa1d141388011000a432a878c05b0df61c8487850dda1ba09d2896c70b0f0f1ffc3c3512b85660c223adc7d50eb51e7640c879c8f531e2c3d446e98dd20342383c70701a1433e1a680d1219e06f2882d105046d436e12790daa253016c07980a300f2449e37b8702a24b04840b04295869a0a52891c57309c216242ad511380ce444a890c0930529447e145911d8e9e208a88dc36905f20e523bcc82f0ef11ce602d80fb040e08dc0b090e50e7144663ff8758a22f207c3c851158d721b2c40e882f10591d3e405874ea1db035c07190eca2270b8c85a47c9905e1f223c6c2ff07191dde3bb88390f19207e410881e8e1b1c340685111828a0c5a887c38d0de31bc43bb47138e2620a437a510d821a0684041510b895a03ba884c065044e0cb40be50cd852e1d5606890cd0ea91d4e4138752a20f09242f182768e8320643a051058e721bde40c86f6a207063c11b510180ba03448718168a1ff20e43bb507b808e41ea380c8290e011da63b48302a0771a3c365903b101d430e34790c30fb943de39f90e190521d5286ed0e10e811cf602f90f68dd31c1441386fe8dcf1ea406886e90e1d1b8e39e87450dc61b9c37987a721b943f638480d0a1bb437403d50fb81a20fcc38487a390321e8a87cc7450faa1e9a87bc24904e543d61ce851707f143ce09090dea1e301dc0018160a1df012482d4305860a0342876c047010543ae04e90e9894e03ba873d0e301a1437e86f80d0a1cb206438e50e38e3a438640c8708a1bf1c2c83b8160860b1c34182876b8dce1daa86ec00707e51c664138718a17301dc06890b90de5436e1778067065609fa86cc7ff0e55431e863873ca1af08340b050d5904e1cf2869c06301051c9e41487268f3f209c3cf50d181a2433e39390cd90521c1a0ecc09903b11c7e38f87ff0e85432e0b0807721931c64863c8270de543164148712a18720e440750c183c62192834c09d20d142fe37387448feb20bc3fa50bd8e8a0344373870c83bb02640ee50bb849209c20eec12903b91da606887692173209c38250b780ce0bbc85ac24f04fd02260318088a167019c177824f0501202633a86ed8dda202221bc04b086d42c604c81dc8eeb0f2c27f46ef8dde1dd2857c2570d2d1e363c6838ea15b05d41a050ab815e123a0f7c1b903dd42a611d82008dd7207c37587910719429e12980348de31bc43c650a584a2013c13350a389c642860a98500a13f1e343b6c8390ed94276271909b828e140284cc14d062d0c960ae83248f8f1f1c41c872e8eff1f3c3ed877ea12f20e43e348138ab61a3c3e588211025425601780310b95424e12c82ed0555424617582a889b30ba415544cf899e036c26c508f803a00c41f0508d84a20d7a845c35b06be422604d825105d60aaa843c5230a3604ba842c063021e020a298c3a90a61420e04e84af075211aa840c4b50452148c2ce4783904e1e0a83fc41b1bad41f6034840b0d66102283dc063021a069c04250798f4a41de3ff871ea0eb102c839c5eb0bea1a5a073c0e101ce00d2838c64d20df1a6c2ea906d8d961f84410883084a7094c34b506b80d212bc2045069896211aa833c4b901dd419609384f4a0c71a4434a852ca0c3087c2ce505f821a018c0d58082a0bb048c0ab424581aa038c120423f848a035c11f505b80c610ec04350598956135a82bc30f20ab03a4120505380c6043c043505180c610e4043504f82260c3a826c13b04b600d2298c09d095e1192295c5310d2614aa825c09d0746412a214c4a900d210a41d0840a886f018c0888437010d412e23f84a708c9412625484310811411e27684ef20854116365838d105a20bc3c7504384ca097c01a50418aee1af42258649207f156481ec6cb0f8e40ee41c882aa073095415450378d321ae42e89035903a1f7e41787dea0671af42bb865720630aec817c6cb0eca202c419502d8d260884111833ea05719b430450298d7a15dc225855ea04f15cc2ad5025825a075a811c6950d26183c30482f104fd408629d85451a39407e80f836306d6282a80fca1f06ce302a80ecc8506d22d8a80dc36b06da2cf280cca1f06d2277a80bc4e709d200d280ac65105fa19e2809c6bf06260dc41b18350a02309541748286a01f15cc35e858909c21562806c64f0afa11da805c53b0a92317a804c53b0a922eba803cc930a7231aa802c2fd0ca20aea801c26d0515) (ReplayFast.packedGroup 6 0x401c83c81688dff00fc02e80f523de20d438c86fea3df07a4051437585a20e2c1ba51ed8b8218ea07bc2d107161c343c48374814f03dc2398041014d47ae07b847300821ba28f4c03d08320fcc7a2d15f00f1389671284751e89479e02280b88b2316448f2c4eb0ad1478e110812903a947862b19024a3bf043c828c04b20a144161c58209220947762ed850107cd476e07c804108ea029a8bdc1d503b204b42b447258e0243843924ff58b9245ea7f2cfe5092e12847f14fe59fea12547f251d98bf6180434b51d78b961a5a8eac3ad07561a5a8e9c7a907e1433e04982d7219d1c2e04982d7069a1c2a8e8d0c704e5473e17291c8a39b12a420551cb8436090a8e4c117061d471e25a8410a38b10ac20551c380ca089c07751c1845205f28dfc1a52212007486951bd8b7617728ddc22705ca46e61968386a317011c8c5516f80ca45ba8dbc551038146d6172904ea3670b9418751b185ca08ac8b250678456419a8d7c5c10c8146b62718774a3570e641f8517f844e01948bf51a9874e0f928d3c3390d2d419e1799066a34b16ec32051a388da134a8d0c5d70d2d416e088905aa33f12a4204519d885610228cdc1a3048546661d083e0a32f1e2c330519580660f8a8c7c7db0e1e1bcc3d4918ea327094c1335191884e01f28c7c07b000e0fc28c6c51702d144fe3ed913ea31706a486951898742104289bc24921aa1d4c13891370531461e28485df082145d637b807aa2d70124869516987320fca8abc4a9082145261139145824605f28a1c7950d9544e62d990368e4b028c0028296837b048410287030dfe43943928161037a44de18c913386920e1a38ac0a30e061c54099513187420f8a894c6cb0f2a0e3a1d3c3a7074a1a5a0d3c10d034e011c86951078f7220c287ac18f21ad43c687c83f28e13019c384458d842e1632374c08f0dd142f602f90bca1bb017c86e507580d241d2373c49b0dcd1b8e03086e2a09b0524826429581260a5283fc2d121e1415e04a9136a04f02548ab501b894a163a80cc2db229140360309106a00f127487a5005811e44a241cc11320ad20de8059006906b081c8ba483380d245aa417c06922d120b610391389053081c8984827892a450a410c08f22892066213907e80f7016c03d407780b601da03cc05b00f101f602d807c8c631aec318462f8d7618ba316c6bb0c59157635e855c8ab31af42ac45d38d36174a0dec091037909c602f8270814f023c053429781260a5a0dfc091037d070604881c087eb01841fa43f380c20fca051c08f0145113e04a844e87e301841f843f980c20fe21fbc06107ed09de02f827684e7017c139427580be09d20b4c05d02d1058e02e816282cb01740b2416780ba059a0b0c05d02c1113604a844c88a3025422840a5811e0292054c08f0151202e261900c89f71a7427d429981260a62229c09508a51ae634c86b886a31afc1a8455f8d7a157a2adc6bd0ab5200e35e902686ab1afc1aa43538d7e0d4a400d01b20311ffe1b490048bab1a6c2ea45cf8d36173a2e8c69b0ba1020e03280828fdb20843f6477190421dc23a6c8210e991f8641087e08ff720bc41647b5905e1ed23b0c82f0ec11cc641787308e2b206438a47db904e44ca3d5c8270ff51e5e41387aa8f2b1e5c3ca47818f2e1e023b3c7970ecd1d463cb87508e6b1e5c39a47d98fb61f623e7c7db0f9d1f163ed87c48f731f6c3dc47338fb61cca3fcc80b0ff11fbe40587ee8f6f202c3db47e390161f8a372c8390dc91fce41c87f28fd320e43f4478b8f16200a3e0c78b0f811f563ea88008fa71ffc3e9473b8ffe1cea00bc829002d1e6e414879a8d9720dc3654831906a1b2a416c82d0d9520ae41586ca902f20cc365481590621b2a347c8170d1d203e40a868e8dcb203c34740178dca005a882c0fb00b644128c2c34d041e0b5c1ba50bb80be42ea86bc12100ba435a8c1c107008a434a8acc4a922b1448e35e9122a21b018c88650938136424a26cc09b09b1424604d9090a09301a48245181822a4162232c09d08c902f604b80bc8177025c05d427f80ce09fa233c09d08cd11a604e8468850f019c143428380ce0a0a140c06705010a1603382848563026c15842a981360aa2155c09b05550ab604d82aca073026c81c42af81360aba205c069081505f6032817c830701940c1418580ca0612042c0630109022e031808a8173025c05c40b7812e02da0c0c065030105fe032817e810f018c0435025813240920ebc09903ad075604c81d483b702640ed440d80d21032207c069081d10260348408a0d70ea483550538092414a877c11121dd40460339010a2ff0bcc885517d80ca086c0d1817ca20b441403b517b8b8e00d28bcc66b05e91d964058764a2ef0424121512d85a204041c583008e3b019410d81a10e394496107805f063a449281ec57320791cae048872a8b1b16340b487210f120de22c6c58d223344b41bc441180d210423c2d0e50f091cae0e0829922321caa3c4c7d50f111ec63c587b0a10b01248424083808e020a392c8270e4945d608e818902c145ce01883e6a2e302641129164a2df086c077516d849e099a3aac4030a5d1c2e3aa82988aaf018c02480868aa7155c2a9903a81a31c2c068505f8092417a8b5c433010d45a608b84a901dd459e26e903aa2cb045c89ac4ab01dd1ba637480a68e3b)) (q (ReplayFast.packedGroup 6 0x4e2683c83f8a70f13d434b5385842a145c0b1538385fa0da41ca53819faa108c7f6537f80ca06b442140a38e02028a00bc0930492005a9bec06900ce1acc307537b863a20a29bcc29320254dde07e8289059e1f6c87186f3000601da9bac4251fa94dce12490bc8e7b0b5439e537191560bf4470536f9bae105c6ea4dd981ca03541874daf9bb211cc6d7536d839a0d6a9a2c6b1268909362138fec8497093412586e4a6d71e943d1907721fa002c0b153698faa198a9b3c5b50c8e17429b2c6950d2214ba9b1c5b30b9d184616d914a8c1b1844348860ca6c315242a1853911c64d5c477535f88ba18ea9aec31d05b6439a9adc0b5091d4d661ce844ca543083495053578d5e4d3a9aac015000a47ca9a9c03d00f20ef43cd86f4a6a319542ea534da69a21da8f4c39923d14d3e034806509c614ba9a6c8dd04da22626dec1911b794d2e13b871f02d14d260c781951ca94d1e18e8f40a6574cac6e3534580ce01941be8342a68701a403393418b72183a99fc6f90f4a10741f8800700f14cf631b86390c110dd610483748dc71b8c139533ba13e0e3a99cc35b05614cde1cc841707e1293629d8a4ca66b0b741395175a2ea1efa3cec79d0f5d4cce073840aa66312dc205532f8b82190a996c5f925554cae79c82891e554ca61d184648ac7158c8585327a15e09fa992c55503814c8e106812102d14c86276931f87621a5a98ec5650a614c6e16a8276a63304ac28f8184a62f084c0b4445588aa164298ac107010d4c4e25986330762119a988c7f90f994c3e0338281005603ba409c81d0fbe173a3e3c5790d7a0c4c0dc881283e31f1c0f8530d89c64c2e35b8696a2af110c8ab8446a613011c0445307868a0c5a982c4eb0ad21fdc299447d86da11f2981c45d09194bb62dc92eca6031ee43f2447d8cae028440b87b708f94bfe35b8528a20f15f4883880aa5fb196c2db862ca5f702d416443d587860f5401a5173803a45ca97cc65506d20be416052f7813a026c8d752f58fc2201a979c3b50a054bc61e88442a3a3474403d45af8b0e16ba977cf7b1c7e0adc7c752ed8c2a177296cc64925b13b362d9869b2075381604e80990ad938067668e0508de3802766c47108e63b32975c44b201d4ba62bc8e58a5cf16d4972c6a5206d4b8e04b809902a607fa970c6a50d711d563598754a5bf198c3ea870c8ef71dec1a952dd8b0a3962730c6a51cb31a6488a4e1d8136396470e81e303ce398270ece59012e026c6f481e11c391dee3bd881f0d7115662258558a5b7027404c92d6864b1aac19252d98b6a0a4c2258630a5af13942b752d58bd21a5a969c8170dda19ca3bec7f90ef9202640488169dd7205c3f185ce9cb3025c04d80991c1a3bac0f48e58a5a31fe431752cf81364b3604b82c901a60c3a965c81d0d71485690a862ea5671afc1b292b28cef205c3768676911f4b2c4828651111d4b2e322864b11214b262da85d0a58f1afc95952c58ef21dba961c6ef10494af626b848aa24f027404c92bc904300e403c912710414b0604b809903fd4afe3ef87fb0d0e174295ec4eb0b2615c295dc0dd01a6090295cc2e904aa0a0295bd0c902c14ad617192aaa567192c149882b21fe0d42958c2590d2d4abe34b825906bd4ab604982cd0e194aae1278280a553126c1ce83f922a2114a953c11709a947161d091c4a54b127c1ce85e307f14a8e2f183f6a5430484871529fa48e11aa94ec2db042e43f294dc51f0756104294cc19302cd3d262d085ad1e914a5e111835703a94a56089821d01dd4a4e089821f01dd4a4625b840ea51f12a4269528d85c20b0c945c25105514a26018925b202e055a8b5c10d22d54a1e3269248a50b16d481b52838baa40d681a86b8a5030da41c7527f87f600d2342c0650d094876275921ca4fb16d42e7527ba4c603bc93cc09906bd49de238846f1be149d61b482fd2089480e901862ea4e719d4938c6ed104549be7a283f0a4db064c6f0468580d214aa194c115021237da190c3210d0a0ca2935c471014949a63028286a4cf18a42275265884e01e2931c09b05d603ba930c2ef04fd497e08e81211bc5438e02e90e2a4bb015c01a525b8b86496635a8696a4af03b406d8281003e021a92ac671060d494e110812903091fde25787f6a1cf081c8738166a4a3088c1ab82eb070d493e1ab909086230dbc148835886170c4406c830aa49b02d4100524b94020dac5ff52498b661742923c4eb0ad5491609281d4a487139427f5241821613523fbc3a908150fa63f087f687bf0f7c01083e8a47f205c91ec6ed0cf10f86028848307460f8291dc4e50a0148e62728504a46f1adc29952358d6e0cfa919c3d12463138c281522f87a2141a916c8170ff218c2915c4e30a0148a635b8175067d489e150835ea44b16ec31d522388ba15a2910c7331061487e35b81750a5948760e6856aa4371a042e7521982a2141290bc5bf0b7a00d290ac7f31055484e2728568a3fb15d48fe5211a22e0e3a907c2fd0579483687f872ea4170a8431e5209905643fc1aa52078f6e1f32902c2510555480e40f87f6a4030dac8ffc23303e147f626f855ea3f71abc37051f980be1e9c3d190bf21fa00341394379869a0de28fbc115048147d638087a0a3e70fcc8af807a9c730b4c16f8e38a3e312d410c851b0ac616728f7c21f022a44d241ac05d0a2e) (q (ReplayFast.packedGroup 6 0x41c0d654d58d4a1a8c5ce54d3848607f2a68c0ed01b60c328bbc1fb22ee07faa67d029224633e2a66cd6d05fa2e1aa65c6bd0d76356aa64c6bd0d76325a5f2c6bd0d762f92a63c57d0ae62efaa1bd4370919531617f8ba8a9330df435894990685530e1ac90930d2d53061d1846696ab2d54324864b0c8a2d5a879c05d21e53566a608d590c962dd2a60c6450ca22dcaa54d4a90c9619145c454bfa97e19243258b58a97f2e1c32b8d12a97b051c28354bb89c613faa5cc60f0c1612dc20454b7836e157a15ec7630f220e341ca836f045a0d641008291013e0af2a5ac2fd0ec61e443ff82c10522027c1ac820106de08b41c854b3845a07eaa58c37d06b552be1be8358a95b1feca55c78f072911e626180a108f152a66b68651170d34462bd85731a452d565aa8d110cae2e12a53c57f0afa28e25aac64f0ca22d526b1cd630ca219345bd4d639ac619545c24cff8afa15cc67f54a58afe15cc5294ccb8a7615246654cfb8afa15cc67d54a38ae615f468154a18d6a527e2e28696a93b15cc2bf8a56a937207ca2d549989b20d62a20d441024a0d7aa4bc35f06b60bac1555495966a403c59954938ae615f463854918ae6285aa47c4ff291b0ed481a548b814247faa44c57f1441521e3598696a8d3191ca3454858afe15f451e4a378afa15fc51b54838afa15fc50854818d6a4e9aa3fc4e500ae014c282547d85f24112676c6490c8e33b2a3dc573179551e62b98b5ca8ef13845ad54758ae615fc52046eb8dd61ae281ac647206a49f2a39c4dd1a8151c63f08790a8df015c1f2546d836e0a441af546b86d220c2a20c35f2882075aa34c64b166d1b9626e86e4a8cf16cc3509036a8cb1ad41a054638f2a446aa30c5670d2d517e275921ea8bb1aa434d9114a8b71a8435c5459809e02f298fc3af263d51563239454a8af515c32a865316a9515e5bd86571a0d5156325864916a10afe81782bea8a715ec2bf857d146102e602780b8a8a308cc89447358e6a1e54119836b06be0d640db836f23fe0e4404f82f70591513e32486471a150ec61d885caa89b13cc0e9856aa8970eec40954498a6a351aa23c6b30c1151161d484af08cd510e21e804b088951061bd8358a87f1aec2da8647287b41b42e8543b8d5e1a5aa1cc6b30c2534fe29d8d3ea86f11ac253848ea7eb4fd450c49738a9215344b9521987b24862a1ac77f06a950ce0178031056203b423554318222021aa17c02f216150b63529114a8571334077542989da00d2a13c23901dd50961d8846aa8470df435886e0a7b71ab42dc86128f8b13ec3e287e4a45b48b433d867d0c624c442af522d905648b484b93daa8431ab4309541f89de00d2a0ec3cd25d9506e19f9419844204a40eb5417822a135aa0ad32108d507ce91081f2a82716cc3268eea8dd30184374541185fe270a65bc53b0a9232daa07c23314c9503601a940b89de1a5aa04c4ef02f248daa03c105227d501620193c0a807450c1c85401899a0f3c24750e780ba439a916c6bb24594ffe1f485d0a7fb19146b353fb8a864fe62a28ce0a7ef0b8418753f5846225929f9c25505d20ac29f8c42f0c2618629f7c23319594fb62a185450a6a333a9f5c53b13114fa610c8240a7cf19143238d2c9d131aec32385b52459240e6b6864d1ac923e647c86450c8e23ea47cc8f90c9a240a734ce890b4216b47a484f91cd13a267448fdb0b463d1a744c4f91d12168c733447d8b0a11f28eec05723b9433e10790ce8e17083c38553cd80864f3299fc0ff267d49560829254a53b017c94e4835842a20d21bcc2d706f11b9e07f86e6a77b191c9de5381897a4e020f7c36703dd472e08991ca802f017c00b5375883e4dd2992c21126494a8e25192a2a51f045c947529585ca4a529f2c11706190a5616b8294a0ff040483f5057893e415a813c49b204d406e10b901aa01b0b64806500780c2401a802c03920094ebe02b93aea743124c9d053e38c8e49f297ec64525f949a61789268a3ef087c8fb51bf821e46fa9f0c10f1065158e1128562a7bf05149835315808a4c528f0c22523c1424e31a9092a0730ba481c53dd8bc61b8a9edc68b0abd4f660e6856ca7af093c13f53d5a05e0af29e9c7e10ba14f4632a9248a79f0b8c14253cd89f204d29e5c24f05054f2632685cea78f03f437153c5a19201e29e1c39907e94d5625982ed0c6e19ba371d3550dc54c6e124931aa7831abc27585930a51491e2c99246a497492c1b1836714254efe1b18367142928d62ba8a34a77b0eec93e53bba7764ef4327864d1a0d4ef69dd8d630ca634429ddc6450c92191c68453b996c2194469a4a358b06160451a5381883a4e029dbc6b50b7218229dac10f061d20661af82c32115093612688191bb9093620f824ca76734cc1dd8d0ea7634bd433a4563825a158a8f3c10723cd4ebe16185db275b094413353ab89ca15aa9d4c225248907be2bc81eea74f1a5c1d393a58b8a00d29d1c3a1233d4e861cd846f08994e7e2f89330a373044421d808489b3095426c471384460d5c17591b889ef171c22d863a826f0f8c1f3841309ee01e43898136a73b044c121539b8a6a14ec643539985c60a029cbc6530b9d204e35085b310261ae2468c5450a7623429cac54510c54cd62f19334a72707d405c5391840e0404871538fa2421d6c956538d863249429c5c78b0cc5) (ReplayFast.packedGroup 6 0x257c49889932aca262aab3cd2716ca321c69c95658ae649d2903d20708ed01d603a828ea763191c17f93b1259151b6a36855ea9c300bca70556381660802ab0c7e1250d121e2248486aabf014c8b6467785fa19dc2d28394a7ff16d433a82b527fe5562aa9c44905fa0da434d86cb0ece0b0404f87ff102e1f8c9f18629076a554c33b551b85fa0da4a8d555d8ff61e3ca8c4d639ac61914325864716f951ee2bd947aaab715eca3c55598b6a18ba957d2af292d49f635d906d24f9555e3b387e69a4b15ec2b98d24aaab15ec2b98d2096e71af435d8b72a2bb457433c523d86d20bf480a923d07194bd697a8678aaa712f424352d1aa7e205c2da92d091a33444a8388d0970b0bfc5c255518b6e1aa432d85e784da179aaa7d1230f9e0f72aa6c19f034607eaaa5c3cb297955261368d88aa8f16641ff852aaa8b12c42ce542b89664c7c23547c3899650aa27dc7c309f54b5e0e692d6aa83168423b553f8ae61af45af8ad728c62632a84c3a707c553be27094578d5640eaa2ad45528ad51ae4af853d18f51f0e3e187e324f935662da85d11a3b448c84b87dc9a2f47542084b5d8d3650fa46bc369287d23466958c8316c226444688ada91a734845ae8c7d15aa262c468c69b28c50f6e1ed874d839a422a33ec535133d19762a3853512c10f7635d864b28d50f6e1ee83db0cba541c9dc8c8316c234d469b8d1106d21a6436588170f2a1bb4aa28ada8cbb0f6caa085450d7a0f6c5c394a92a8e32aa1edc67d29ee0f6c1ee8d590cba349c46b95090a76553c68b465d9ab219f41ed85730cba1d32467c9950a96330a3a6c3dd11c653dca848c8716ca34e417e908b04be06dca718adf2a76347c65b853d224650744ca87cb1a664f7c3a6900317a9197633e94f707b60f7429d865d004a009c032806911a253bc29586d706b119766ac867d29ee0f6c1ee95092a7e097c32e94e32a762d6a32ed4f72a124ee435d834904be538ca9d8d1d15a6234c467865caa7f54fc63d523d8dda1e4a6acc67d2a9248f42bd8d590d3a1aecaa583690ff620142a28d5d05fa405433a84c70cb63364a0e8d56aa970f6caa55549aa921514a5455498cfa53dc1ed954d0a6a15145b688932a91553ea9d825f29c5553635d867d07b6551caa5d4f70a6a151464988b32a931abca84869704be13b4a7155478aea1a741b487fb10561e3c40290970a8a422c0db95130b42168c80a911b160155062a28d5aa47b15145bb501d85f2400a32ec69906d21fec402878f05fa396488d923f0cea411435282090932040c32e91188cfb19f434c8b5507ba543480e95410a8a541c5b08cef247a320aaa0c3dd2a5f151469a523d85fa130ca97501da03a1aec33e869916aa0f74a86923d2a822d3463683690ff61e3c4028ac72a8b446c2d69014aa830f742619541166229cc17f8679100e153440f89310d724f7c3528b0aaa83130caa095450a9a19e44af880727be207c9708b9aaa8b130c35d86992a5d407633e83dd203a1514692501d8d7619f434c826529ee2d541ee950d247a33c4470901d089654244159097201e3474a9fd047287554c62769042a99b15344c9523d8a8a19f633e8d5b0d7619f45aa83dd2a1a340c5bb8d271aba326c261869d2a7d19f61ee950d0cfa1af45aa83dd1a6e2e1c6898cab0d3a53341b49045062240ca33ec3dd247a2d9491e95310d7a2d541ee950d190e33cc17e83690896422c0db922d05220d641b7838d208a1e3c33e87c92051550617e82fb155948f6a988b552a822cfc5ac84c314fe422c17f923caa831a74a9886bd16aa0f74a86954118f20bf41b486cb0ece411418887feaa832d5426195411572422c17d923d836e543c91e87ccaa871ab41fe8608aa83130c34e86bd16aa54fe17e952eaa7b196433b553187ba5434a988d38aa7713b4a1d55318d7a2d5468a8b89195a2c0417c9530aa7315344c55271a4e219e233bc2fd06d219daa9bc2fd05f62ac2a98c69d06d220ac822909706de54c4a87546386d208d4a3186caaa6b0bec33a553389da1a5aa98c1b706b554be1b4923eaa5b0bf4404552ba12e156aa94c98b2a36549e69282fd16b9549602881feaa470bf433a55218962119aa8ec5b92a3952ce0db94b2a88f511ca8fc2f104fd52660ba9498aa3b100ca23551b846a0e52a86c57b2a19546617e8394aa2f06dc0fc5515aa2a195c3248b60aa2b33bc3258b4caa27137c401551183f607fc08480baaa1f137c814550d8afa15cc675550b8b724962657c57d195d54262df85bd29c548762c9921ca9e7151ca795203a4061ae29dcd3b90c8a192c5b155078d7a1aec69155058d4a1a845e743db804202cc1ed9436aa070bec91f550185f60aeaa7fc543177153f617c838ca9f7152462e54f392f2150c4ca53ed85fa48fa95ec097013a034c07092bc90974d844254cb7a7da32dca7954f98ae6349aa77d4ef29c553de04c802b292d53d608a90aaa9e7347c29c8cc293132624891898a87bb53ac1ee83d10792054c960825f29c64d84461922b0a7622d2a78c5b70cb618baa77c0e5055553b610e81faa9d7054c28354e9927214f45b6435d8132026c1ae54e7934614f46a0496f8a9a14ec2a4896ea9cb138ca1d54e3806a53860e49496a9bf52c40e494b1293207140bf54dd8b12353aa6dcb7722462db2a6ccd5b0b123532a6bc23b0402)))) (q (q (ReplayFast.packedGroup 6 0x137c2ba8d22a22b1acc305503da4a606b2814c52f238214a27bcc4452886434a444d36111113a262da862c9a8b0dec93d4d3f89be137464449938776264a69dc5b528ad348ea95882a9a43555c1604b67a1864a1a4ccc381038a0d6a4c9c3b919691f469438ca68f9b137ca3b46eb8d56459a1edc4df09c2347a188d31120510af637583db06220af46b2853b21463512372c53b0dc91d3617c8ae68dcb15344cc4311857a0c4437293df29bd0c463a682bd06221a6435d86eb07b6054c18b87d10f9a264c2b9853b19162d9c32587fb102e2b843c7876505f2446c68cc2c1045a027c100499382a60c5c3e8853b1a751f3629d87cc8fa342741a347cd99160da45b343118dd60f6c5bf864b0dd60f6c15e8153211607346a981b7062e2dfc57b8ca313260be41b4909d1a8e448c3e687d10eca1e5415d831107192f2e359869716d3170c9d24b5ba94200d246bc3c50a091b969a2930d09c6427435b94f7295e1b9412c815109fe0e9ca7148d38a7615145ad48d1876a141a375c2bd0dd6234c35e85730a7623449ef909d11ae2da458689978c8e4b9a46bc69b0caa235c6478bdd06d250b246bc5b5132e1a6c46b8b9c932f195497249938dca0d1a469c6eb2116073446893df213a34fc84e88d31317191c94248d38d461a945eb48d182a61b94449c15325951f2e29d854d132d1bae84581cd29960f3c0db869b0dd6356c6558b870ae60da44158aff212e518c89189ad213a3532375c5b5079e054c84581cd0dd61b242b98c9b16ee35749e994b48dd716d41e78153211607340db83170d360f6c2e8943f0fba425c37591230f96427427183470a0a1adc02b91928f97324c1b48b6c8dd7326c1b48b768dcb48aca6f468b830e0d1a33bc6e50fb9197627685c3290d189e276925a879f19543238b86857b0f3c1ed82bd0a8a197431395548cbb31fc5af8d2b0c96189c69086990cba2f349ef953e8cbb192c34c8c7f06d21aeca164627a43a0f7629d8d18879f0af41ed8d2f07b62dfc6b2864b0d7615ec34e8ca306d20f743fd87cf0f1e19746a984df0a6a351c357868b06b60d640db829123fa544c1e786270cee359a345c36906de411417c8af68cbb4874a24448785fa1baa1e7c36907ba20ac3e787f30ab651ac31742bd8cba0af42a2921d090e0d6c1ac83cf036e2ddc5c386470d1647ec2c395130f96200e3f092c88d170bb490243cf890e0d64148835b036e4874a6583cf1ada19542bd921d0d3632b41b483dd10561f3c3f995590cb247ec2c395131ab90f3e32a835b036e4874a65857b0d5e1a6c1e78cab1ab60da426f87fb10621e3c3e7855b2a32161c2d2953d0dc10f3e90e94cb0af61abc34583cf19351a2e32a8359052215ec34d8369102e1d943ff4487890e2e2490e848716ee2e1c3238b3f11260dfc1c0836f299653dc2bd854316960c2c53f908b05fe557496493b1036e0d5ca8791fd0fce2d6431487950f863de42d68392890f19541b7921d299615ec34d880311ae48742bd86af193632b41e7c3cf0caa1a6c345943e879f19542a18c6b11665384a7b86590cb6329c2018ab905f64b243ee87e70fbe425c3a88805051619e413484bd098650e463c86950b8a170c9578035036e02cc1e7848723f9200e6558369208a0be457f468ba7fe20143ef92c8857b264c4c5865d243a1a2c364857328f20af45e594992a710af663e95270d4a1ae4412881f0f2a0af40a295288d17264c32e921d2a0e262c1ed8d2306fa5264a5894af036e0a4446888d30d164e3c34d836907ba1fec96887cf103a19648fd858710061a0c35c4d239316348c9cd835905224874a83869b207a2e6c5e88bcb06d23a242258bbb2aa62f4a81ec6a5243a541c34d903d06d2445281ec6a5207951ae2c386590dc1348e4c58d2327372d849738b0aa71f15344984d59859a4e3a691c36f243a541c4c5869b1a462e6c1b4904505f22a1a691c69b243a262ca8386a5222a0da4352898b2079264e32e921d1a4e541c2b98b6513161a6c6438369102e1d944c9836f06b20a443ff8d389327321c1b4904505f22b7a4c5c6550c8e2d824c4d39b19251a2e2a6895e8cbb1d341ed8d631316543484581b70cba1a2c2a294cb2a9e557426f94cf29b2544a345c5451ab1197632e908b038a06dc9ef874d13160f6c6b1868b06de0d6412882ab04ce036407682ed0042015c02484d50b3a1b8435686190822110465b465d8e9a0f6c6b1869b0cba1514a838d23132606dc2a689889327541c4c9835a9a474e6c63d465d8d3655ac32e8d23036e51aa691c69b06b60dbc691498b87b6358c3a6898b211606dc2a2857b29963564aa7955d29b6544c8fe912329b2554c6a7555d8d361f2c3e787e110620da49648b86aa9f1a6c6ad88d716ed356664d8c931ab232aaa35d4cb0af651ac2a389ad133e553c49c546b93462ddc6ae823506d25572965c347062d348e2bd94cb1a46151c4d792751271348e2a3896893170f6c6b1874d13164f7c84581b70d160dbc1ac825104ce00840598057286d1a2ea83869b2ace559435292cb0fbe1f2481b92c90d16348c68d8589100540f69428c8293171d341ed956906b651ac34d8d632a0e06dc4c4854d2ad52626498898b13120da481e556b9a3e14f44ca55698e9a541c1ed8d630d36264e1b795670a9a264aab2d47b17a62e6c93a8b0a9327) (ReplayFast.packedGroup 6 0x58b62e0962b8cce18f2b14c3712c4f1afc1b19044aaaf0a4c9b395570ffd58961779326ac470ebc2b0846aac434c4401a53a98ade4ea42b4557186ca55c28cac01f2329587e3108fdc809b013405e561d87ae13fab0dcfad006958662ff958aa52712e494953d988ba4f62aaec2252ab956de35686670c15565e2759512a8c309b4adb4ee3841a08447714ea3841a08141088ea28f3b138c35b81750a5d041e1cd844f0f3a0ef2022c045020d487e271921e8ab313842ac5261a8c20d7a705c09b05da565a0f0c1e903c2382a19ac24f066a49829eec4a327b9585e28895a4ab670824081870ea21f0bb41584ef18d5209b4ad94e65a0260dc48874e5f8d3a160c3fd4e0f9c1e079c0f08e209c1f383c0f48ef09caf395c6f34e5b9cb6078c7324e579cae078c72f5615851238c26dec19b1b7936ee0cd81911b75584e14495a0ac230a141408331215d583e0908162ac1b4ac4154517b84460d5c8bd560b89624ca2b04d2b12121581e2f686969d2308247485605873a126c1f94039807201e2b01c6510c9a2d0a5d7c6a50d462ebaa60c4a729810d4e1898352ab0708940ea4db58452060a0cac1952b0636d2b00c4990946390a490c921046a286aaffc25505d209faafec12321da05f2afdd3d70092036486955f9821e57de171830eabeb45dc10d81faaa7f04a4a9f55f3821a090aaf8cd290a8a3582af7c4af07521042af6d1f907e657ae0078015217957a62528664abcf11742b7418182460602af2c2f10509578e0ba81b2abc3124c2645573806a04ec18b54f3868a55cca7955df829a140aaeec4b108c9576e0a9923a926315342a28930abb32d942a38938abaf3f247d18e4521220adc7c155d588ae1232ae9c4630ad157461b387faa3ff16d43f185d08e5f0c4c2bf836723fe0dc439790ff06a5573e02b952aa9e70d14a795241890249028f2c59323c91dfe3bf855a957f2afc560865b15855736032835b025200d29e3c2cf278d465e6b286531a25458e152829b057943a610c8099022a43a23aec10522c5002633881050c520b642498091232e1d743878009052d44f602d913cab9742bc14155c98bf2471299bc4a1266d571e24a8511266d44d60888063045644d2ae2c09b05d203ba156c49b073a0fc212cc2ad0552096431d518d842a46320cac195031e394aae1c5bb0c79570607e807aab7f1be403c55bd8b82482aaddc7a520ee058a883c64f220d56e60dc9122ab6f0c4c19155b588323f72836d06d272d371e0c581891b8d56ce1898371064556c632387df249156be17f9272ab5b0f4497655ab8c0a4dda99fc495267d4956169925486f3083c1bc55a5831256927f2c5871fc956a605a848c9d13191c74455598c8e5562a3ac57b28e94a3e217928ea51300cc9444137807604da2a9c6bd0aa5163602e858ca6bb017c9ae50df80ba437a07bc20901ed44de16a9136a6d701749b555a78bc643c499a55a5840e549aad1c423007a01e2ad0c7430df201dc0028272a4df063c99f841d20ee20b4009800324dd567e02490a6a57f1a6c95f559d8aee2052847c055211e055aacdc2ff24e349c435c559985fe4112acbc1152215484690886b8a5270b9c94955958a8a152465f5593ab2635b43278d12ab2719143248d14ab23012c044558f8c7a40e430954d38132025ca69558d812e0274246558b82f24d92ac4c16d0681561e1b8838caaeb00d409c81c909de55d2083c107017556162de83c90bb9559606b823b2ac9560e0ca81891b7521362a4854d10995606348833eaaff180c34b4caf8af632baa4cc6b50c1d4ffea4c93feaafb139427490b0aaf7049c0ff5579843242c2abbc03503920d6aabac16f025d1c963928706aa671adca995573849e42b2ab8c293057555be1e484e70a0955b632b864b184d55ae2b9857d184555a632b864b18e954a61289528a8171acca0555678af615f4679542fa85e0aa2a69c0d301ba534aab2d0b103f954ae04e952aa1530514854555d84560d6aaaac1c9027e07faaa9c14504850c2606f8308aa9f04fc0e581fea50b072c942530b89d64c2aa9fc22102fd54f612882aeaa730884094817caa63088c858552b874600d2a3bc54528ed54a607682a8aa4f04740b149518a8a25427f2c49d1fc9548617582b0aa3318a414b5513875e1192a87c065044e04aca148184a9ff0d0419e822702fd40ce17c869d206552662a49498a9fb4c2ca7dcfad2a6153de1b494fca9e705d4856923529c70bbc14054e1896a102aa6fc1c303f6086c09752a18a2e4a82a6dc423051d4ace2bd92b2a9b3116424254cf88c64892a39c4f3039651cca90856ea8e715a42b584670396039a1edc3db28e6349aa5ac1c70ad552665d68bb98a8a2ee2a3cd043027e0c5a317c7f30c5d51de2a48c10a8d70d04a31c12b0d2d515e09f8034a8932d2c2a18b64a8874d8443a537785e20a024b6c5450a9a25b2968c05f26ed3f469689176919f53cc4674239838e08e40fd4dcf9b9e3e3c1448f6e9f5b1adca054f619f5a3f441c58f60a87f405c01a81410a0150b610081ff047242c2856c6b72159509e05a848aa7ff53fc5ea539ba7364e966358543190d4e6e2a294faa71f31248098be8a46f05ec91b5311824e1a5a973c0db01d6090a972c23b284d4b4610f81faa59309243854d9b9b3648fa942c4f30ad54706173830ea2cf)) (q (ReplayFast.packedGroup 6 0x37bab52c1171bee044c6f280f101b6035c6f895a30de61e5c9d085510b4a16746fc515384120b443ed50c781260b5c87e417182e2431c19cc1a31bd9068616782d51bd6454c6f4417182ea0684b528df702e237bc19c96ab1be6128c8ef82f31bf95aae8ea9048ad4b06940ba8065092a124c24c8df31bea37f4af796a50d6a181419e50c782ea12440da8333065a37bc0b88df71bf6125424c8df31bfa17c468b41719bca05d40b88117022237ac6d481b507160cbc6f38289157214ec557417182ea05c40328187063259ec6d481b5065e0ccc6f390c71be64754b54d19f2d4f10bc6fd50c7818a033c248841f0936128c6fa8dfd013a03bc17682e71bd237ac124828904e2431c03e56a58922027424a8497093237cc6fc8dfd075210240409066ad4737b41978de6a4bb0e9c92e56a19bda0cbc6f0569f8ce201b2b4ec1851bc15a6e24c8dfca3bf12848ef8df88f571eac8b547fd81fe01ea3d5c1ab1bd90c16b128de7049e04143fe87a30faa128c03083050bbe4ae49558de905de4ab46f782131bc20a0c2c5c32f1bd90c1620e84a3104e45041fb83051bea162c3d58df8ad3312c4b11569782e20cfab4ad5ff2d270cac6f65691873a0e6c6f98df1085a012a9b9c09326e55a3e18c968d9bd25a2e9288de2ad13024c04a8de91bea129c931563b84ea437486a80012c755a1e8778dfaad0b0a246fd8da92c4a5a0e8778df6ac4b53046d48ded20be582e2d68de4ab4f178c25187a30e820fcc00a9334a983041416e8289083a4f72927c47f2981477e24d84951bea37dc04e9134a3a311fc6f851bf8aca420a3b4c2cf00be42f43868769048e09243ea82b31bd2197c92790910c46525a8dcc217041e37e42b28de2a297000400691d09ab317c46fd47b7825649623d9cde124da452a3d5c4950f6e1ff43d587a30f760fcc3ae8397073211b43d98df08f6f0b4c33884950cc51ece6fd960b0ac2477223dc0171bd90c1600782d30ce2041424a80610e1e44fc3c583050cc10e7e95c8de8860b15f41ce8399073e00540078105092a01846b88d730c9211ec3d987b70fe6205c31882b5060a0d8c6ac50f1844e3d140be801d0836107c6fb8da9237237ea7a2cded0e3b0694389c41f1b51005e00b8de503460d1a00bc205041608246f18df91bde494c28e8525002e58946f34017a4a6148c3898de91be654e40d28da9083e14240c3801700db1b7c6fe4017802e4a8c0038f44802f128c2f1824901260b74032805f2b4e0fcc14487a10f4e1e8c3d48deb217e1bf48068319002e43f438e8187034647a403c8de51be200dc102820b1bc637e404c812924a6149428e8253074e00d200bc0fb00da379400b811b22f91c76a9c8de3040a472c6f2408b9bf6022c20991df1be210cc21d8df32c02178c1cc90f10e39022e087967b01151c768ef8df1021e024c16e805f0bc64034251839906321c746f28ded237e06946f7808b082610ec1f990071bed5a06204967f8a4659f62d08df8acf706946f652d58bc60e6425183f88bdf17bc96a567988564e7a056c0ad0401311635d8c44919f233c4b6c54912d959de48c8545124959d60298156ace7151c61b5671994631fe2a28c7e9ca315145854dc58a36148485741939b8a064c74c4199832606640cd8e50a20703ec881566f9b62076aaecc9312bb159b62938696acd71adc2964c458d7a1afc62255e1a4ee39fa743d5e11d0e11cc6fb55e188ea11bc6fa517581fe45d4af0483f831e059a392c08d05b218a424f883f0e4959a625b95ab0c0a00cc2085667a7663582b32c2070a22059ab31c0210815598602b83e6904303cc410565f88de578431487bd0f5a113ab0ac3192019578623795e082d705ac097534783a20d6a963d0e326d6004c1f84db186be088c1ac49279c7a58546d8490d924e24327b9cea5268e3caa493c235046226d2486c92704662432737ce771b6e0a2473749fd86d60d8c4fe49cf86d20dac4e74e3b883a10546ea404b8096021a70ec23303dd38362719486910f028471d486790ce221a46ac145258122be1b1831306e24b1a454c2931ee522862a2853b11a922461b2829305fa3992436c097013207e443688911c39219e43388b1115e22a445088a38526027404b809b0132028471a8e0d089606e4451558d87ae5632b2ec3d1297523162be85731189500e1b19402acb7025c04d82c8acb3138caef5657829a48aa997c09d01364cba317d571052618bc3af52758ca249d2ad9d0ff2025387e7318e1f03ce3bb293cc57f06ce1afc11994aca2b74af41e6958c9c37079c70d50078f5256ca482c09b24f12296803915b26492246448890505262292b2ac6bb0c9216143fd549f8d5a527a500c57f0af62802b29c03109e2560e2b795830ad159462bf8a12ac9f15ec525564d8afe15ec521564b8ae615fc50254918afe5242b24d649053a0d62b24c03503a60d6ab23c09b013a4692404c69910115916029962eac870db42bf87faac83130c4c3563f8aca4182b1ec64d25051fc637787f0a22f445ca2d50c3a186173ab1dc6f300ed1e663cf8798aa4f084ca934eeb8b663baa93ec64724f948463529210a7f74fec6975639a7f632eab1bc1a30a59263e2a6898eac6b101c29556338d6a0d0a88ad1152872100c31056318b8218f2b17c2a1054e099a2f3c6a90bcd480e2db865b2405) (q (ReplayFast.packedGroup 6 0x1fdc01083a1075614246fa8489010a025493b818702e637849ae8def044608ac6f185711bf21554659426ba7ca01cc6f382db04de09ac6f796f121920c329f2c5df203237cc07593e52dff37c4b50d1c51bf54f96b7a82271bee01cc6f3805f040600f4ad196a10de609b438c87db0122002c6f18161044237829e2c079000e0fca9cfc03d1be14e1620a91aaa033089c6fb90191bc208a4b3e5019844e37dc24a80731bce14449c28de50f56086410e8da91bc637bc07f9018a70b5acc113c2271bf54496250939f1be5089e11390ef1b51089e0398de700be080c6fd91251bde0874113822304565bc46f28de11bc6497c6fc80fb01224e149e28df3273e4f9483b882d0a12473c9d18deb1be20b3c144803d21714f966fd91251bde08ac6fc96f1044e3784111925f043a379407d9385278a37cc9cf8de3012201cc6f3805f04064f94068539f894a12746fe939f1be94f960398de701d20b5416796fea78b44946f782231bc6024410e8de501f608ac6fc82271bc25bc40398de7040603a4250851725a24a846f582d527ca37a29c2c413086a10bc6f88df3007a4f149c2539f87524e7a892d1251bc2086c6f2822905094496b7a80731bce0c741019701224a059c6f182252e07143c6fc570180e6379c0748721217e5c041449704ae0301cc6f3831d040603a430890bb01fa5bfe6f48deb27cb0b0c9f250c9a19201f2b78c21d044e37940c78de09ccb0d8c73256a1adea01cc6f3805f040642e40488de30442088cb5056efa5620ac2b74c5c10c6e182ab50c7b31bdd46de158846b069246da89ac10101fa432e6f287ab1b510c3610e822704463794b748de080e701cc2c590b480e70c34b788072861b37843d58de51bf606441865051ad2637ba186d0b50632432c6fe8de101ae03a489a8df320a2177c140801f00660c34043513581d24cb2384c5f9050101ce6f08073040603a46d496f50e1203ecb50929920ee1be403e841f2269432e12796fe8e13379410e8def043e37e410c8de3049e5bfc6fe84a505be1c2407e90caad4303a428891359be64cb46fd42858b4637e2039c0d701d20a146f0913500e65a8413f801f2cf759ec86956a1850a5a8289ac2851bc2035c07481872dea36a4869801f0b1609fa142c285226a36a4b7a8072ad871c8c3d483f6850b035c074827f003e0a140c390d32dea36a2142c0e904fe00cc03982852d6e37ea142c0e9050a5b0c6f980e904fe007c06b8073010e57fc6f4809304ae0a141018dfd09460b64b7786ad0c115bbe20987ab1bca10ec6fb851102064b1a89ad7010bbe1eac6f28dfb0be617e46fe8df30322414625180d720a237c418c87ab1bca03a4b818df7087644d46f796ef02025c168e48deaae07128c1cc8103082a5bbc1f98def0f4a088c115907724be46346fc570181ae03a41408285003e00cc18c90d3010e061c1868dfaad2b128c6fe430d8f56379482896b7087637c46f98df72cca41e4ae3407381d24aac6fd8da900b6080c06b80e90bbe17cc2fc85f71bfa37cc25180731bc2089c110821b1bde378c6f282df012203ec8f487070e1a37c487087d50cc65a5413f95ff048e37a414a82b305f60c346f5569581c6037413d817724b901ce6fd85f31bfa17e46f984a31b5242d40398df90456087cb4a56eb861e37aab4ad6eb1bc901ce6f985171bfa177c101831902ce1c8c3d496f307f201cc007801321be0b7c16c96951bdd5bfe07496fdad860a02b7dd07902cd5be69e18df0adef1f4c3d256f5a4da066c10d8de4a197432c6f556f38a2e0fdab78c31921695bbe10182df09465bbc28b8df9044a378c92f809121bd5bbe9b590e701265bb60078de907f2177c95c56eb9bf636a407d8def01d2093c9eb932d255637cc35a85f31bfa0b7c25187091bc6089437056e9a1ea378a384c1210122080c0748708adcf0c6413f56e58bf237eab71c5111bc15b8625b8410adbf089c0c25695ad2a37a2b6ec2d105be37ac6fe8117095a4532b6dc213218d5ad6089916ea713019c34b83a70256405c27a513585de04443d58de5040e5ad421b8087226a37c400f8df907320a0428b85df2712059ab6cc39d07e547462ef92df1bee0ba46f482e31bd60bc46fe805d059603b406c92ad218e1f543d186650c5237ec6fa85f91be60fdc1fc84130732474426952df85d237a404982e31bd60bc46fe805d0596041424c867125bd5a061a681c0a6d337f43388499020a177c16580ed0a12100cb408de100ba084cb6b8de705d237a49b492acadaf084c02e831d269643f48808741002209da9a5c00b001a4d2ab6ac2ef2c4a379ab40c4052d014c8e16582e305ca379c6f78249063a09dc38f9322a80f19c4a0356d39bfa128c252849f1be637e46fa96310b26420ab68d0751bf55b3e28b96cd8dbe37e2b65d0c9107d5b2608b8df70226582ab63c187031e5b160be8de0a0235a4c80896c38be637eab60c5231bf15afeb538df6ad7b12646fb56bb886637ea268c623056111fe23f84d0ad73004413956b7886617e492b840aad6b006c0698dfb010e10ecb59c5ad1bed5ac6031810f01dd5abe6f2817100b601ac07881b5065e0cb46f38def05b608243ed80932d5b37a4161830aa53b37e4286929cad570d240ef81d4a53b37e47a2879f02e2061c07883f1001e001c6f68079065e0cb437b8de7253a) (ReplayFast.packedGroup 6 0x83c8288de700be024409581a1006203448e38df90e8612542498df31bea148c8ec95ee8e8700c4095840d0252378c1078091034241446f3805f0eb2034401480230096124407791c71bf21d0c1b7802f1bee45940888deb1b520a2480d8df3093637d495185df0e7a37a431b9338a54719bc946c6330db21a5a8e3c497094237cc80dd1d92d7e4cc23acc0230052012c078826f01de12b46fb440d8252378c8288de7004600a40258dfd081a03c413780ef1bee12a425584a71be637e46fa85550a1a1d626dac623267237a23acd2a52dee406a206cdfd0252378c10790511bce017c04881a12e1a5c3c06890fd0fa61e8c206850902de1d646f992d5254637c420995910e251d6628481291bc600c401180290096148c6fc901b0b4215442aa8df71bea47343e18530881b04a46f180910342083c8288de700be5c3c38787b10e1a1f5485f80311b6a37e43ac85e31be637ecaf7840d2dea37d42158df70aaa4e846f8475986de41446f38129034200bc02595e90c464ce46f4931b06321d640c14db5ae1e00c48e38df31bda41446f385e300be04a46f180910342083c87e86f70f464a346da8187034a1c749e28da8a51b41446f385e300be04a46f180910342083c38690bf06de04ac00e802f06320ccc98d90dd0d2e37a4b4293391bd616ecb17928cae1f04a425284a3093e37e46f98df5210e57bab86c6ad2e191d660948de3041e0dbc8288de700be02440d0811b006200bc99c8de904920d343ac8295053237b41598629034a37d46d4919f01a24dcc86c8289038237ac2a894d108d55c366fe81291bc6083c1b790511bce017c048812b0342046c018802f0d2e170499c8de904920d343ac82990c5237d48cf80d121b207042a890690dc1467e0948031004600a40258491094a126425184671bf237dc6f987c3210e467a3acc0910342046c3ac90e121b21c1c0e084a3093e15446f990831be941462c59050ae1717fc303869689a3114c1a484d0adfb17b46fd5269806200bc93486050c663eb4b705051805e09fa0d0c1a1059600bc13f81a12dfa37f416f9050ae1305a483c82acadfb0684165802f2df955fe2fe957eae0f17bc6fd41a19bce0b6c6f782dd1bfa5b346f382db1bde0b3c6f580292e0e008c94a8de5034216946fb57079bce0b746fe82d51bd20b3c6f582cb005e19a416182aa83430b746fe804b095a0682b82c6db0c6a1a5ab80c7d30b1d4a7e2598633253d528610b8017065a37ba9f0d3e11b8a59f29f0c03308224c6625a967c803f19641238033005e007c02585df0b8a4c6418c94a10d6a09ec28f860b1bce05fc9f082dd04ee061c6d490d50de65bd46fb826f2b4637c42ed842b232a41ac24556f5885e467a98cc02f00964c640c28df7080e100c08b84d6a63300bc02596f51bc2061498c86b304a55bd62ef82272dea5c0404982511bd15c0616e805d093209bc123804b21fa1c343a0875b04ee0c746f782e5070e0d2418582b3053a44846f456f58056009410a8207042637e46f28def096a4a52b78c6191bf55ace24c84a3093e37dc6f98df5013a20bab34c2f11bf620fe2f992aa873f084c02e826f031e5accb7886f30dee1e7c38c883f02c2142400580132c2a37f4b348df3092a209c86385df073d5bc61379264ad67084c02e826f0002001c00181610e46439495a87a90bbe209c6f986051bfa585624c82df21f9466e6f782091bca044c8cd55f780be37a404986f30fb637b48cdcdef042637841048de50096466aae0c2892b8132ce2ef8cb2aa330bcc9da510b85ce442a9f2c3990946105c2ef83f30f521bf401e925f1bca4f946f390f92d0a37aa9f2c03d0732128c20b85df07e61ea437e87a300c24d746f580fd00f249b486d832f1bde57fc00b936ba18e37a29aec2e32391497e07d819b00f143e62ef83eb0cb2045c0258de70c1a0b746f691cf209e0c2c1618def01da37a4124824309ae068c21a8de11be20c74288827721f24b528dad25f042e082c6f791b51bc9497e25182d90126497c9ae85e3256a379a9aec09305b2128c92f806104de1c3485f870f0f521f6c379841d0096209cb7983f7000e37842848079256a061c6f396150305497e030826f0e1a42fc38787a90fb61bcc20e804b0bbe209cb7983f7000e00546f0850900f2061c0c1831904ee5a8a865c6290cc9432616c9518a033406482dd5f71bcd40662ef849504de018402585e31bfa12e4173866f0dbe188c6f78dd9229e03bc6f4809904921c2c6f14cb38bc60c3695c8de684d74dac1f8422b8a224b1a10fc21f004237ec82d82298f565acc6f24227adca379a10fc4b50812146cb68421b8dbe37ba101d0bf263501ce3d581911bc9012e1018da900e6104c1138df701ae012c2108df0840701cc11384271bed0326ad18df080e7089c6fb8073092e37e410f960a80e7089c6fb80731bde08acb3e4073844e37dc137826b043637940398de1045216946fc407380e6379c02f82271bee09bc064820305b643f43a0831d04ee00440c890de8193089c6fb826f00e6379c04880c91bc6088411182251bc237bc6fc850f2dad086e1138df704de01cc6f382030f56086c10c821d1b5237846f1925f1bde024416d831d2dea437a137c0ff0206432a135c5df203237cc1358da92d761eac6f290191be6089c6fb80731bce03ac06b840b081e))))) (q (q (q (ReplayFast.packedGroup 6 0x8c01480c1042208141078df91bca37bc83387ab252a0bbc6fe8da91bd6379c14481bf1be6021620f93dc802f04a46f1812b0062005c18f8df3010a08446fc81bf8a460d3a042c0290046012c00b80ef0696379419481bf1bfa5ad46f5867109320214078831b1bde41446f381291bc60244206876886970c7c6f9834b1bea06fc6fe90510062113425284992e1e467c6fc8df70b82148cb7a95b6889b04a46f18205081a0d2c6fa81bf1bfa021401480230096005c07780f120a2379c02f80910342046c018802f01a21c3486c87d526e619946f48623236d103618f8df3069637d400b81290062177caf7840b1bf6421c2178df906f316846fb431f837e37f404280290046012c00b80ef01e20c6c6f790511bce04a46f181a10bc6128c18f434b837e37f404280290046012c00b80ef01e20c6c6f790511bce04a46f181a1093e0d2c6f985e3063f0de46f28205063d0de607887ab0652106c9ee8da88697005c095803106960d3e20886ad0d2e17ac6fd434b837e37f424f80290046012c00b80ef01e241446f3805f0252378c04881a10a12421c6fc82110aaa5c04068431f81224374af6831921e106fe04280290046012c00b80ef01e20c6c6f790511bce017c0948de3012204ac0d0811b006200bc36d86df0d2e37e410881bf1bea12742aa80d10e1e43643e987b1264a163c1a48509063e0ac46f493730bbe19ba18fc6230b82114cb70839d1be5021601480230096005c07780f1063637bc8288de700be04a46f18091025606840188dfb010a37cc83a8413085610bc2198df11bee36a401e82891bd64a546f2820524be16843798df90fb61b7cb4d40858052008c025801701de03c418d8def20a2379c02f81291bc602440d0811b006202146fe85e32d0a128c6f596b1252a045c6d48de51bee08146f680d10e1a1b9c8dd90d90faa37d41a481c10aa21994311846a810b005c6fd831b1bde02146f4812b0bde5c143374085806204a409580170052008c02580ef20a2379c6fd85ef238e03c418d8def00be378c04881a102361b6c34b86df1bf20844068870f21b21f4c3d880851bea06fe31993a081fb0cb46f64085842235c46b9839d0aaa4c94229844d037e0d2c1a7862b0c4a161428a858e802f0c6c6f790511bce017c0948de30122068408d80291ae235cc06d8491010a005c6f480fd063e37cc1bc8dfd22fe12e42598df71bf237d4108855508360e7406890fd0e1e43643d187b1264a06fc20682ad08a611341a5834f0bc217942604379ad0a37ac6f6835f23750c7e07e90511bce021400b8de90492124406d831b1bde017c0948de30122068408d84b5095e12dc6fc8df51bfa08442aa86290e1e1cac3d8834920ae5a446d482891bda46ec6f540fda0a2379c04280171bd204a46f1812b01fa37cc25a84af096e37e42b88df51bfa08442aa862906f22baa07ec0fd1bee41446f38085002e37a4124849100be04a46f180910342046c6b88d73063e37f425c84b31bf237d4108855508360e7406890fd0e1e42f486c87a30f6217842f29325037e0ab4229844d06960d3c260c5130c4a455218fc249092204a46f181a1266a178c3a393730f5208442068df9073a12c46fa40fd810a005c6f4849101b60c6c6f790511bce04a46f181a1005212a48bf84ab1be637f46fc85e304224dca042c31b1bde41446f381291bc604ac13787591bee37f425484ab094e37cc6fc85711bea178c2aa8085063e36a407e80fb1bd6379428690f91a7a05bc8e5431f9bc609bc6fb84a71bea12ac6fc8555095237f418f90ef0c190c7e6f3826f1bee12a46f985e315d10216b4291cf1bd5005e18d8def010a37b41968016810b124406d90511bce017c0948de301220684068870d21fa1c3c86c90bf0f461ec418f8dfd010a12bc2538df31bee178c2068015266a5a14b75440d8922106c1f940858252378c04881a1092241446f3805f01a2436438787b1063e37f487e87a301b60c6c6f7811b003a00bc6fa837905620d249928df9096a12ac6f98df70bc60e748a083f31b52104c878816d01090de66fa8dfd092202440d0805f0e1e1ec487e87a30e1a1f54311922506f215546fc84b5095637cc6fb85e3073a197c1f984c1089d0de62488031003a114c228839d073611b46f98df107c610ac6fd431f8922046c01784b7097212cc6f98df91bea1554992839d09a10c6e8288de700be04a46f180910342046c017836f041e10343ac874321b20c6c24884b7097212cc3878df31bf237d43d88555264a0e741a68db508a50c6e206812b2e0e1d0c86c840d0eb204a46f1820f06de41446f3812b023600c401791c70a4e0c6c6fa92c9267241a46f485512d010c6e018840d0a4e1d640948de30122068410790511bce017c09591c70e1a1d6c3a1878721b20dbc08d802f1ae218d499c8de90db209241a690cf06f20a5434b870b03820db418f831b0b62192c2a9463580be188c36c86970c6a4a8a293c40d0eb204a46f180910342083c8288de700be00c409591c70e1e1ec43a190d906de046c0178df9278a37d42aa9325069a37a499c86350c461a5c229839d1be6149cb7053c59bc64b249d0c56b08d54b2602f86230c6e4a8e9648de8a38f471c6fc84a1093a37cc6fa929fadc24a7cb3651c7a03637cc951849b1be9406e29196e08e8710343ac81291bc6) (ReplayFast.packedGroup 6 0x58c28496a708110c6e6f792631bd10a5600b8de1004600a4025831a830700c40c1840b052a5afa18dd1b1022e37bc8a6831d1bcd0a5601881830816104c00b8de1004600a425e826f063637e42298da924da0a540668207042608346f28def1bc64a546f58dfb085637c4ad186fd0f825a7c264846d263a3a1a260c03d04de45d42648df508da4c7214ac0310306104400b84531b5249b413785091bc2046c0b1829520ee126437c8dfd2b4637c4b3c8dfa88a700c40c184c0863709bc01881830816005c6f08215092e0a54b5d8da8852b00c40c1840b0826104428480171bc2068408d829502c6438c83b80012b7d0a5600b926c8307005c6f081a10236124425a84af095237e46fa8df7042a0254137818321c601ce0398de08307005c6f084b52e05032600b8de10342046c0648491096a12bc2548df91bea37dc10a809504de143c88040c9803a032414a8df7030650c46d44183830637ac89a80310192102c2ef8409002e0684936845320ee584c1134183852a37dc01880c90816102401180290096060c08b910b229e5b4a14ac0310192102c2ef8409002e0684137831b1bf2087c6d4851308a649b42138deb0e4241dc14a90bf0df2379c03c800504ed144e01880c90812005c0d084530e4241dc93690bf084e1be426883ed1bcd0c6e13780310192102c2ef840909de142400b8de10342046c10a849722024d2cb858de68193005c18d90770df25aec6d480c91bce0a546f596a71bee49b4268d1352b4637c4ae48dfa889b005c24c84971bfa37e493491bf2c4604ba14ac02f0096060c171829481935aec6d4831b20ee1be439090bf082606841f680c91bd603140c140c9802e37ec217842b24da03246fb436186c201ea1f6c2892b820d8600282708637005c6f083ed1bde0d840668207041a060c6f28de31bd61eac0968da90636379c1448453089a5afa229c0171bc2046c284926d02c911360c18deb034200c420885df23b209d46fe87470ce24e2a18dc2ef06350d8600b8de102360d821f6c0171bc2046c109836182c201ce039926d1b51060e00b8de100ba068408d803106c20b8c17282e11bce37bc6f482130126060c87e826f1bee5a9c204840b0a12177c98b83778e3e4c6a1b0c0171bc2068408d8031004600a402580ef2d6203c40898da91bca063c103816121be41dc04880010df2378c03c812d08190c6e00b8de1005e0854103820d1bf237946f191f12e160a0214ad6b31bfa181414041bf85c600bcb734183a1ca1d040b4918726350346880808b86320a0a038c72d0f121d6c394874104920c7414a827105f2461200bc1a1023600c4094812b1bc6024400b831b00e237f417382f305da0bc46f58def1bd2379c89a834d00be022c0688df3203637e494f8df5264a127486840d1803a005c06c80711bfa0b9c6f582f11bce0d840948de305e637bc1768de9069a44d418d81a11bda11346d480d1030e1c740d1807d1bca1bcc1c5878306ed034600b80711bfa0bc46f381bf05da37a400e80d905ce37ac1b090bb0632012c0c1801700e237f41788de705da37a412481a1003a0b9c6f58dfb00be04a46f182f31bde0d3489a831b012204ac08d802f07da070439690d90eb6034414a84a1056637e4133852523410fb600e801701b201c46fe82f11bce0b9c6f5836105da37a40df8ded04920684139844d1b52017c89a831b0252378c048855108a61bd4383849b092a0fb46fa8df72b82412c9cf44538aa2005c0388dfd05e604a41768de31bde37a41a6801d01b20bc46f38ded049206846fd844d1b5203b4018802f21c21e6c14a82990566188c133846b0b9a176c6fa8df1073a112c20c803d077911360d290d286c30a24b3d8da8837f005c0388dfd05e2379c02f81291bc60bcc6f782ed1bd20d3412482e71bd644d418d80ed0122068408d80310e7e1d04870872721fa0a640e0849b0c461132045c0711bfa04acb8340718636005c0948de3012204ac0d081bf1bd60b841718de91bce114c038808b1b5237ec1b090731be50d866f3805f09461c1c13780fb1bee43e46f2407188a61cfc00b81bf1bd60b8c6f3805f0252378c1728def05c237a41a6824906c20c6c04881a12e1e1c1c2688df30bc64cd40458ded1b5203ec0388de50346255a268c017037e37ac09482e50cb203b40188411210e47ea229c1291bc6005c0df8deb05ca37bc1708de9069a0b8c6f38249063603b40d0811b0062438439382990382188c314844d8aa211ac6fa41bf837e379c017812b1bf637b419782830bee581a0dfc01701b200740df82892d0a36a46f988331bf506fe89a8017037e37e4252844d08a636a2260d6bb0815114e1a78df301b25aec2ab434fac4a0d3a226c31b00be04a46f18091034243f43d1870d217e012c2268df30bc64cd486e8015000a0c641fc90b90a12061c0c1444d863604a46f180910342005c076812b00620d2c206c4132da10d2e382913d0bbe00f4b7f41bf806206fc24c84a31bee37cc29196a8837f017c89a831b002e04a46f1809102560684018870d0ed642fc0df8def069636a43d58de520fe19c41a7d6831bf50d2e18d805f0252378c04881a121fa005c0768031069637cc20f95a68697148c20884090bbe0c7e2098704837f03b41758de904924cd40df8df28637005c07680d90252378c09581a10062)) (q (ReplayFast.packedGroup 6 0xa0c8e8827e8117005c6f0808b063a0c7c6f7408b811637ac0628df3049637f42f18377002e378410a85170342046c10f934b22010c7e18f8de5011637ac0628df3049637f42f1837700e2378c00b8de10342046c18c8ded24a237a4049840d01f64ed46d4440d842a145c34590e2863f022c6f580c51be6092c6fe85e306ee005c6f082150a2e01c46f181a100960c7c04980bf269637a4b6b83191bde0d5c1c3431f811637ac0628df3049637f42f1831f06ef03146f980171bc2046c17082e51bd237bc18e837723190c7e00b8de1063e09bc10f8df7063a473c6f7431f818a37cc0458deb002e378410a85170342046c02590e3030e4e72125c08b1bd6005c6f08215018a37cc28b80711bc6068408d804b05ce1d6411390e32202092c0c38319063a37946f78113070e072411e422780e2378c018802f012602546f482271be9092e0458deb05ce1d6400b8de1042a03146f985170342046c8719101031e0c746d495191bdd022e00b8de1042a03146f985170342046c89a808b1b521eac6f2831f1bfa092c1a7c19121c5092e0178093012a37a46fa824b0c6e443a18fd135002e378410a80c51be6145c0d085e32d0a01d2125c0711bc603146f980171bc2046c1a483571bde0c748c6878506e9022e89a80171bc208540628df30a2e01c46f181a1006200bc14480750bc637f40458093012a37a46fa82ed044f12cc31b82b103a611aa045c0171bc2068410a80c51be6145c08d926d21c501d68fc95eb07f101c603880751bfa022c6f380171bc2083404880c51be6068408d80230052012c1738759044e03bcb588113022e36a46f28df7031e125495090df0a2637e2113c0751bfa005c6f0820d012203146f9805d0342124425984b9095a1c3c6fa8df91bee1ea41ce851708360fc2038c0171bc2022c6f38071063a37bc03a86d51bf901c66f580710116379c0628df3002e378401180290096089c6f7824b092212548ef80ef065236a44148de4849737ac1138def226a01d46fe80171bc2083404880c51be6068408d96cf2201089e03891350116379c18f80c51be6005c6f080230052012c248849501de37dc08883291b524dec6f24071a26a01d46fe808b1bce005c6f0820d018a37cc0d0811b006203b417982ed1bde37a418e834d00e20c7c0e0849b0aa237d4335846a80eb022c6f380171bc208340628df30342178c2518075049637ac89a834f044e36a418e844d1bdd092e03a80c51be6022c6f385e3002e37841708de90a224c8a03ac0c51be6022c6f385e3002e378408d80230052012c03a824b01e209bc10f80ef1bee0c7425584a71bde37e46fa91331149092e0628df30946022c6f385e3002e3784106809100ba0684386870f217e1ea4113824b1bd65a141a793351b52005400283f902ba42e2125c0171bc2022c6f38227063a37bc0628df3094608340d0809100ba1c3c3d4870d0faa1c1c39380750bc6046c018804b070e0d2433281c10c4615449da8da9061e472406d8df708d645046fa4227818a089c6f94075818a37cc251808b1bce178c00b81b71bc20834048805d0342046c6b88d73063204bc26d821f0e1a1c3c86f910121ba42fc3d485192d0a09dc00a824b07e61d2403a421f818a37cc00b8de10236008c014804b01e209bc0778df70956129c6fc88351be9022e017821f011644d49cc8dea8117087c206802f01160c7a206c0c51be6128cb348dfc843f00bc10f82ef2d2609fa10fc21f04de44d46fb935d1bd5087e2ef8def1bf617b42f9821f018a37cc6fe82278946089a18fc0c51be6089e00b8de10122083408d81a10a22440210fc0c51be637f425180171bc20834048805d0342046c018802f063206fc6f5913504fe57fc383870d01da37a439387d5069a07042a8863d08d6432c6fa4183895237da064c12d2e15031610f8da90306177c0648319002e37840d08031004600a41138de7063a37bc06280c1042a081c106815b1bf237946f184b5025a494494a8de91bd60924144827321aa1bcc206807c818b005c6f080c9044e379c18e8def043e36a406281830bbe0c6402e81a10052012c226831f1bd620bc6fb838704de1ab46fd85eb0be21a5c6fe812d1bc6024438687d50cca188c40c431f8306114c2fd8601096e068489a80c50bbe087c6d4828926e637a400b8de101920c746f78319006200740118029005e4944a068de30812024418f4453834244d406281830bbe087c6d4828926e637a400b8de101920c746f783191bfa37ec229876901225a2a229c1830bea17ac6fe8031003a008c014802f0ce237dca0696f4889b0b941758deb1bd244d41449372844f5b940c1421fad76005c018801d043e021c06d840920fa13bc29640c5818a089c6f740c5818a36a406681830bbe032418c80171bc200c4017831d1bce1814aff827f2da64b7c8248df6844f03146d48491030600c401180290096089c077926305e65b4c6fe90492d79089eb5d8111043e37dc24b8df8818b005c113926d0189089e0c180c9002e37846fd85f90be2379c6fe831d051212646f78deb239e37da062c44d018a033424881830bbe005c6f081a1023600c403e8413081214240b190772b42089a226c4910192005c6f084531bee124c24c84971bea37f46fc844d1bce144e18e821a88a700c4248811b019a005c6f086f30e32) (q (ReplayFast.packedGroup 6 0x12c10582151bca37843d5850d1b520ab43d387a9217e1bf403e8361030e089a15acdfb27c21c22143c04b096a0ad41718287261d0ad625a8deb056a104428485231b8a378493684d10de61c64141828106320bbc0b382131bdd0ad6213826f00660e5c1d083a91be237d424992b926ee37a46fe86712cbd0a561a48374850f4f3c0898de5022e37dc142cded06320cbc1958de1073e37ba125c017030e49b48848dec846f0a241679135002e012c37b874100fa0fb40c3926d044f0c640be42039be200f421382892d3e45d46fa8289059e44d4af785a11bf2148c0df86d71bdd06fe6f082130f6501c625182d3226a107c0388de9012606846f3968527b9068620f90db279637bc1978de124da144410992c680e30b4c89a807125725a146f340d1883e10946f98df109524712060cde90412431a038c41f27ba0c3202fc1a11bf617c46f985df00be04446d480c11bd612b46f680d12cd2379c14482cf1bca44d432c84bd1ae235cc0cd81bf00fa56849e386fb0e760334038876b046e37e41c5821a8343017c0888da9018237ac6fd84ad1bda0344b348de70512379489a8659097a35c46b981bf033601f437d876b0c3e10d46f8803d052a37bc36f828480bf12b46fd804b040637ec6f680c11bd60684b438da9059e017c0688de5226a12b432c84bd009635c46b9819b037e01f437d876b044e10d46f8803d050e0a546f7937f01de092c04c82051bc5092e256804b01de5a2400d90b8846f0c04183824b046d0a560cd912d20fe4414125c65106da092a143c6591ae235cc17982ed1bde37a4896907f05720ad4125c5a925a5089e25684d6834312b402581a11bce0a24b438da881a312b402587ab022a36a406882890407379c0d0c2f10be64c3a068d135095a03441018de90de606846f382f1107d080e3d58da9022a12b40df807b007a37c421a84d6837f109420f8df11be617c48e241a1802e012c86a873d2176177c18c917d1bc20c746f782f30cde188c89b40d18f5636a408a84ad0096026c1768e0b22de01a49b08de11be649b4288807d22be0ab46fa93550c6e177c92796f881830b9c8e4408b873a127c3cf83f30bc6379c2ef82ad0a1201843cb8753012a005c025808b1bd2409c3148551018237ac1718281048e0a641a4834d018b42c46f140c1809644d43ed8217255637e4076859c81170e7424f879f19660fca038c4a11be610bc89240239bca36a403880231bb237aa038c01b009601c417391648037005c015801b005a02746fa8dfb093637cc2f8842f2665008e03380231bcd01c66f28da91bd6008cb348de680474dec10d4017806203146f980711bc604b400b84910946128424d8dfd1bf237d42b2928d08d5005e0388de3002e37840d0811b004600a4025808b1bf2092c06082031bfa089c25c80ef01a237dc1949171022237946f58da9031e4e42068c0d1052a3792068c0c51be6106c1018dfd011637e406887ab1b52005c6f081a100ba092c06081bf044e0a1c8c740d1840637f40688de7011637e40118029052a37943d592931b520a246f542958182080c6fe8227011637e40df824b002e37840d0811b040e0d3a101c08b1bf203040df824b00e2378c0628df3002e37840d0811b003a008c014804b040637ac8b88df7052a3794103926f1b525ac408784b121a637d40c3809521c50a560608203209e37aa101c0c51be603446f385e3011637e406081bf0496005c6f081a1004600a4b428075040e37943d591ef1b5253046fb40c1849603446f380c51be6005c6f081a1063e03041bb8dfd0bc65b5c6f782e505d637ac6f496852daa1cf46fb87470f524a9496a8df5209637c2060c0ed049603446f3808b1bf203146f980171bc2046c060826f226a37dc6f5829505ce0b840b48dfd1bd21c842f1820286ef092c0688de7002e37840d0811b05e60bb46f78de904260c748b0431f849603446f3808b1bf201c46f180171bc2068408d85651bea025418f83771bfa0bcc6f78213228d0dde18f80711bc6022c6fc85651bea154412580d11bce03146f980171bc206842f196d7255237bc31482eb1bd10c7e076824b011637e400b8de10236030413791351bee37ac14a82e705c205a46fe8de90e361eb418f424b818a37cc00b96e281a303146f980171bc2144406880171bc2092c1718deb226a0bbc6f7821323a10c7e0388de3018a37cc2a88565204e37d2068c0171bc203146f9851104960b8c6f59135002e37841778def04260ba46f480930342046c01780d0850f084c10d424b80e2378c096802f04fe0a04b7e9258843f12c4b1f41bf804600a402580f104de03bc2558df6811700bc0458de7037e0bbcb73808b1bce06fc17780171bc208540628df30a2e01c46f1812d0342046c017918d0e461ea410f9101012602540078de91bea0fe41ab85df27e60a1c31c83370d2d087e017821e837f022c6f3802f1bde06fc12591351bd60b8c10fc21f0bbe0a02125cdef049603146f9811b002e37840df918d0e461ea4872808b1bce085428b805d034200bc88090c7001e37a41fc82e90bbe0a1c358833e849703146f9811b002e37840df918d0e461ea4872808b1bce085428b805d0342092c88090c72dd9092e0388de3025a44d46f582e32c22177c10f41bf8116379c0df8deb226a0c6400b8de1042a03146f98517005e) (ReplayFast.packedGroup 6 0x37bc0428df300d2006c833415b818201c46f382cf226a08a46d4828901f606fc6f780851be601a40258497094a12746fb8dfd1bea0bcc87540fb810a37cc00b804b02b603ec0bf415b810a37cc00b804b02e2061407dc5231bf2125c25280fb1bed041e18c80170096061c0ad96c48117178c07d4085811637dc04280fb80be37f2042c2291b5203040388de7059e0a2489a808481170fac06080711bce0b3c1148da9051244d402594c1044e107424a8dfd011637a404d82ed01de01946f080fb1076016c3ed90fd227a463c3798741000a01f40ae827081f7084c0838dee811701c46f382291b52030414494c11bfa0fac113808b1bde0bcc07d81071bc2470c04c8de304225b32083c2152d9903ee0388de70492024c24a82291b52107406082cf051244d402d801700961f6c87e918f0de61d04284807d04e2061c0ae80fa811701c46f38249012612541148da9083a03041678289226a016c00b804b01161f6c87e918f0de61d04284807d04e2061c18e80fb82fe3782045c495045236a420e80c100e2379c1678289226a005c02582131bc2022c138874721aa1bccae0807d000e061c0bf850923a5022e1098de1018244d418c847a80e303041148da901f60b2c1788dfd00e237dc24c8671011637cc18281070bbe198a083c2291b52030489a80fb05960bc46fe82e91bd201c46fb808b1be6126404981a11bd9022e04580711bee03ec1748de905e237f407682291b5237ecae485f91be21fdc0838df4811703ec12780711bee037c03380171bf6087c6f9808b04f217dc92e421f845236a42fc85a1050e37e2045c22900e20fac21f407181f60bc46fe80c1045236a4137808b1bf637b421784351be637c49f280708117104c1748de901260bbc6f782f11bfa0b2c89a82291b5237ec21784351be637c42518399007a01ec89e86f3042e083c104879f011637e46f18de507e237d4284821e856b5a9c6f9426f9bf609bc6f985f922b247341d69533279509e603380171bda093c9e5833124b909be1148da904de03ec1788dfd018201c46f6426f81f60bc46fe84a305d203b406f8067018244d41148da90bbe17dc2f68279056a37d423f8df1007a0e6420c826f23e50ad66fe8de9045236a422486290c8609bc56084191be2005c92e426f845236a400b8ded24ba4f946f840fb80ce030489a82291b52016c02580fb1bee43ac6fa809504de37cc24d839d00be37b46fe92ab21b64f5c19782d30bbe37bc6f0821321fa1e8c20f83f284df03ec6fb8067009612a4077802d1bf617e421791cc8307114c6f640fb9bf603041148da904de37cc24a92ab0bbe17cc6fe82d30ce20c1433140c19bd637ec06080fb1bee060c6f382e304df17e415a418381f637dc6f580c100d2012c20681830932124c6fe8df505ce027407741839bd6060c8e08dfc830737ac0c182e11bd20b5407d8df704de08a46d4805b096e024c87e874126360c6420680c100d2005c02585131bea027407782e51bde0c746f0967f0309144e6f5818305c237a416a80fb1bee09bc1148da900b612dc049870f0f16432a25bcded1bd646cc8cd440d85c237a412482d5045236a46f680fb1bee09bc6f580c100b603b424884b5095e12dc6fc8df51bfa1034229d4a1042a3782206c0930e1a1d6c89590c885c34fdc6f540fb9bd637ec06084a9085e135a060d05b1bf6114c2068df3045236a42898df508fe37c420c8df31bf6103422985131bea11fc6f8839900be37f42518183045236a402d83f30f46473c28a830f1bde379417080fb018111fe21a847e8a2b37cc229805f1bfa128c6fd840d030608a46d4804b239e37b46f784d7048610d40d18df11bc214441cc831d04260fe483c92988a2737cc229805f1bfa128c0c1839d09a20fcc3d090e1061e0c2c17082b31bd2092486444d184521c4a229c40d09a2114c6f444d189a237d46f98df720b6060c1148da922821e84870824905aa1b9c8e08ded1bfa466c86482e5225513466f98df7092a08a46d4841d04de10340c1805b002e012c04e914d1bce114c6f4830f238237b41728dfd1bde466c86387a30e820fdc806850906320c74b4e4453809637648a7444da18e1d0498d440d81da0c3a1bbc41d0ff90b7625e84231d0e45d41cd87fd0cb61bcc3cb844e8307060c6f385df1bf647046fe85e31be60b743fb83771bee4a3c214848c86ef4fdc1bb439fad8e37921bbcdfb238237f40c18de70bc637cc2ef82dd0fee37d41148da91bd2041c6f883a129c259f2083c629097a127c01e84231d0e041c2e6861a85bb104c0c18de71bf647046fe82dd085e10ac6fb8df1263259f40258069229e37a41148da9007a37dc13781831bce177c24c8377013a57bc077852305ca49b4afb807886ef37dc24c826f045236a40258df51d0e0e6c31485ad089e37943d782430dee061cad1418385c6060c8e48df68307177c95c8de9009647046fe82e3261e060c6f982291b5246d480c8df883070b8c15a818286eb061c0be4361a15e0a02114c2291bf50d3eb608de0863f021c92b9662861b0b4c87e4295852a0752183c495040e064420d8511060e003c96343078322106c1834229a1de08a2183c2070a2209aa180c495082a45a2113cdf31bce0b3c030826f092258946fe84b3097237d46fc8095073a106c11390fd0f4614341f84227802e)))) (q (q (ReplayFast.packedGroup 6 0x37c437c95a280e301cc00ac01b2d92005200fc427033601f200ac01f002a37cc2918df906f2007c00a8df30a4637e400d81150b46379200acdeb00e2379c16782291b520a2400f850900ea1bcc3cf90d509a201ec0458273002a0fd203dc01f0a1201d4379879f09a237ac0388de7059e08a46d4801b0512435400b8df7023212541f8801504e20c648be8dec80eb08a46d48deb00e2379c144801b01e2005c025807502fa061c7a2807c80eb08a46d48deb00e2379c144801f0a12006c07880d501a6005c18c86b700ea37e428e841f00f600f4129925d1be101d616782291b520a2400d84a100ea082c6f2832908360ddc1f6800723a61d1a03ac01b01e208a46d4805b00ea022c6fb841d010901c600b804b00e2162c0be4085a31e00041bb4071803e05d402fc01b01b24f5a00fc01700960614b51805f1bd6007c6f98017009606140bf8187003603c41148da904d20a2403885e3011637f46fb8119083a068c03e86f3253a1b7c358833c80e3017c6f582cf045236a4144801f1be6005c025818502fe05c400d80f11e8a1b8a02fc0170096061402f80fd1bdd017e00d81131bca045c6fb801f1be6005c025818502fe05c40c3831901e208a46d4805b0412017c6f380710bbe178c6fe8dfb010a37c4b5295a31bea1bdc9aa936a810b176cb784071803603c41148da902263794104805b23d237c46fd93af089a37a202fc0170096162c0c2401f802e012c0c2817f02e2061c18c801b01e2036c1148da9003e37dc19481171bca06d46f5832f065a0ccc6f38def1a2e0a2416782090bbe58ea00fc017009606140bf801b01b608a400f8dfd00be37ac08981b50666356468b40378a76151463d401f803e017c6f5401f845236a42138017009605fc0c38185003603c406d80d501a6044c0da83332d5e345c8ea86f3003e00d401b807880bf08a425e8017009605fc00d82f70672046200dc0c1226a02146f980d1003612d40c18df8803708a46d4801b24da02146f982291b5203040388de70512034400d8de1042637bc025820d1bc6026403482151bf2419c6fe805f1bee19c49318de9040e03ec1679135020e1bcc37d90d50ed642ec39e92550606057c2ef83692bde46249088df5091249dc67c401b81f6017c6fb801b010a37cc03480c100e2379c16782291b520a2400b804b030a05fc18c8187020e1bcc86a90bb04e209d46f480050bbe026caf7918901de37d46f882ed05ba37f2083c0fb00be37dc0428df3045236a406080711bce0a2489a80c500fa37c420983a1081103ee02f8df7010a37cc03482291b5203040388de7051244d402580fb1bde498c6f481070bbe1cf486a86f304964642083c0fb1bde034402f8df7010a37cc1148da9018201c46f381071bc208546fc8dfb238a080a083c05f1bee0214b3f8df281f703440428df30426085c1a740d180be37dc00d80851be601a406080711bce0b3c1148da9051244d400b804b01f637a40688df1007a108c062913d0de6025400690d51bea09c4257831924c637bc18e8ded1bc245f4b0540d181f637a404d805f1bee006c0428df300d203040388de7059e08a46d48289226a016c02583a101a243f404a8df5095e498c0778def05da041c2ef93692296104c8354107810a37cc04a8df5095e5a82068c0fb1bd2026c02f8df7010a37cc03480c100960344083840b24c603bc2048def05da4da2083c0851be6017c98c8df681f7017c6fb801b010a37cc06080711bce0b3c1148da9051244d402d809326e64ab487e85df0faa1bdc0628df1074203443fb93311bea37f431486710cc103461148da9018201c46f38413046d031601e84230ff9017e02f80851be612a403482291b5203040388de7051244d4025815b01a206849318de9018a177c2148df1007a03ec3d786f70e8201dc08390ba81f7056c0428df3095203142ef840b072e03ec6fa8dfd009601a406881a124c637a4314801b2346113a062c0fb1bea37f40428df30952012c034815b01a206849318de90c5201c46f382490036030416782291b520a2400b873d0e7e43843d682990692134c23684510aa206ec06240d181f637d404a80851be612a400d8069018201c46f382cf045236a41449135009603449b982110635034606080711bce0b3c89a80fb1bea02541148da9003602146f984a905120d2c6fd85df01a1084600d80c100e2379c16782291b520a2489a805b002e012c85e90dd000a0c6418e90b906ea37820d0cdef042e08246fc91811bc9056e04282b481f702146f9815b00e2012c0428df300d243ac06082f701f60bd46f784a90036379c16782291b520a2489a80170bbe06842098403085e452c0df818506961ad48dc96e92105068603880851be6030407d8def075212a400d8de7059e44d4835907d0a125b5c6f085230dc103ee0428df3095201a41148da9018201c46f382890096498c6f48dfb085e1fdc2ef847f0e7a37c486a803d0de61094ae0401b810a37cc07d8df7003606846fe849f1bea056eb5387f681f7056c6fc80c100e2379c1679135045236a414480fb037e37bc0428df300d212642498dfd1bea027483341a1809602146f98069003637f424f8df5092203040388de7059e44d41148da9051203ec0df8def24c65b4cb53906a8037056c6fc80c100e2379c1679135045236a414480fb037e) (q (ReplayFast.packedGroup 6 0x9560939428849751843f885e6848f17748de85bd286d08de92d8b5a84530d9c91081ee844f04940eb42259eaa11cc713421f89e613c4821421b974e202c5cc421786e2404c3788390842300cc15482af05da13da105c02f003a099a044c0490111080e69085d083f3130c33941f38d720bfc88f41bf8d72447414641bb87764e5a0dac3d90a0906863439036833748d413081790069064e1a29228831f138c91584ff029604f4a40418380a601240d84171868a42b20afc4032681056e2cd923682332e242618b588217153408541178a8a263a085c53d0a8e347a083c6b5067d03ee07d867d132903f6112954481f715149f540d192f615144c340cd8d260cfa063d3770c7903160748280818317042dd8616811735d46bb81f2810b15dc324844b240e156203ec06700f501e66de819280ef138cb0e407586da195c0508585057d01ce32294f080e30f2c283406f83920d7c16281f880db0a9c1ea91bc80b7007409f951080970a84320403d88ba1902011c57f2c9d007e01a901711ad006e06a94f5022a573c24540178af653e200ac485091a042c05b400d8d7a1a748b3400b8ca2196c2db862e800f040418640058736499a001c097016655da000c0010006379c16782d52d5a37aa001c0031bca000400d80d3045236a402580071bde0b44b6e8deb1bee0a1488940038002006c0898deb05a237bc1668de905a637f416790111bcd000600a801b01e208a46d48001000a000c19484970932007c6fc8dfd1bce06fc10d4005807a37ac1148da9051200146f34003800208a401e801b0232002c6fa8de5002e37cc00a8de11b5200146f380030de61c6486a96a720d61fdc28485df2d7220b2005c0151bc208a424f849d0015000e6f280051bce00546f082291b52063c01e801b023237ac0118001002e37cc0788077001a5a9c0018df108524e8c2ef85092c2641dc4164005800a000201ed6c90035008e00080171be6033400a8de1003603c406d82291b520c640028de7004612642498dfd1bea0ea401e81131bca063c6fd85f12cf210446f885092d96568a01ec001063200146f380cd002a378400d80f1045236a46f5828924da1d12011c0151bc2006c1148da91bee0ca408b8de5105237aa00fc0171be608a46d48497093237e46fe8605050d005e00a8de1003608a424a84a3094237dc194800b9bfa008c6fc4005849e006c06c82811bf64cb42f996951be500060028de70002001e86d8dec800b00541148da924da002c6f58007000200546f0801b045236a400f8005042a081c6fc8de5065200f437986fd21aa1f0400b8df3298201b200bc01b002a37841038de5065208546fc820d1bc6001c00080db01aa034c1148da9002e47c402d806f1be25a7c260406f80ae0e8401a824704a609cc29085df2311016e00d80151bc2081c6f283290452109c6d4403d803600546f082071bca0ca40788229232236a2002c00b1bd6001c00a8de1003603c406d82291b52016c3ed90fd21724b443798741000a142403e827308260fbc2ef840f1be5007e00a8de1003603c41148da9012602440638de91bc64e343a2400b800e000400a8de1003603c41148da90226379410387450632002c04980912d19002e00a8de10036044c6f28207022e37dc07882291b52016c3ed86f3003d001e00080151bc2006c07880db045236a402d82891bd637ec08b81131bee37940c78207007a1f6c87e86f30f46568c0058df1000e000c86f90e304da14244138df30742467201ec0151bc2006c0898de5040e08a46d4818f01260244b4780728017006c078822924ca36a2000c0151bc2006c07880db045236a402d8def042600046f58117022637dc6f2818f007a379c18e80751bf5000600582291b5200041448079049e379a000c01b01e208a46d4805b002a37846f78213000243f43a090e50fb61cdc379800b01b600346f8803d1bce0c7430890dd07da021404585df00de00441bb93171be614248c4405f81b209fa01ec00b00bd00361148da9007a01c2000c00b1bde00546f0801b01b2035400b8093012a00040068de91bea0944ae78df100f201c437990d5010a4f5c6f34085863a09c203cc01b01b208a46d4828904fe379a038c01b01e208a46d480170096031403b8329073d002e6f7801b01aa005c0388de7010a024c04a8de91bea095400595cf1be1002e042800b00020c6400a8de10426006c07882291b5203046f58117022637dc6f28423031e4adc03c40c1810a02446f180951bea024c6f4800b063200546f08213003608a46d48017009603041948de5031e0e2c0b087390e42077c3c48294818303443cf8dfb04aa006c06c92b90e120302068c2291b52108c00d80db0f7637ec95c85f30bda1ad46fe86970eba159c2369512810b0c6400a8de10426006c07880d9045236a402d87db21fa1cdc3d190e5011602146f88dfb265a4aac060cdf30bbe0c02045c0151bc2084c00d80f1045236a402d8017009637dc19481171bca37ac87a838b01ee378cb559102810b006c06a80d3002e37b4198807b849e4972038c319002a37846f78213003603c406d82291b52016c0388611051237ec6f581171bee01d603987db21fa437c379874100060044ad1807904ee37c420e85df238a37ca039c01b022e37dc00a8de101e208a46d48093001637a40b093af20ee) (ReplayFast.packedGroup 6 0xdbcb2d85f5283a041c19d83071ef60b347d38f0d0a220484b84433b812e575c7228fe708e2222a083c097013602641bc8e4b21823c9a004c38b0092434c8c58063049e573c087807b040e10b421b86b5066e041c95c828126ee037c07482cb07aa45b41598359028a49147de833b060e3fcc7c18fe700123c7a19dc79d1f45020e127806301a603643ad925c80f70e2c03187a70106048c19d80d300f51e9e18a8ec28eb71ad495545e5833a048c876817e8717043c2168437049e09a40358063222609fcafd90b72796179481182cb03521d543ad8fb707161e7428881be8f3b0c1c7d4438b860e3f3a0dfc38b155e324ca6a81be821f069c08781a91e79043e21681a71ea210dc7ae84950092093c03190852bf6434c8c18f390632034c06c80f11c564aac04786b524ba046c0918125024e3a9477c957f0a2208347b282d3220103de3ce842d021e1ad430485c30b821a5421b824f009245b4159841304fa0c64031879f260e0c5c84290d32306436c3cd80d301b60b2499c93a727e6074c08d834908d603dc7a08f511d4a3d5c10985112e1103de3d38edf1da63b1c75e8e070932018404780f68f4f1e9c37f8e4b1c8a38e418347a79cf63a2c7428e7705a20c1a087c04922da0acc18c810f1d1a1e7c98383171eca460c3cd8e4f0dfe3b9a3cfd30722d51e769db842d25d91e6e0d2832f2bf5043e18a8fc2820f043c95a8083020d1e5e35092028f17409434b4789a042353c29a8d388b9331a41198a2c852f092416a8296853f172414f863c8f0f1e1c106820704263bba3c3c787040a083c74d47879d223a3a3c2c7851d4e081474a4785841a081c77d478385420b223bfc57d0afe28ea3bbc067006a0a0413f84f32a1512ce2599377265213ccabf476b8c2a4eda3b4c1d30bf313cc097431f88665adc2fc8033063e036414046118c2247d48ed475d9fc23dfc3148fd88eb716b476f46e78dce418a3acc5a30b423d7202fc05f010d011e03180472c411c56275852c8e231264a0343799f12392c15b8fa8823f047c0f38714826b0efca6c4011812608248a983790e22004409a47538d2e13f48d447498a1225bc29e89788e8f2a442a28a868e8b185c8a882ac84070da432a82f904051d0e4b7899f0a96333a3a0c0b5286d0f3e1e78b7f0c96359219cc4e103720ce239fc64f10551cf614386128e774104225954086470c8c1c747398c9a3b3239bc2330e5b06e438c472b837219f2394c69b0c9a09e2392d33b1de11c8633e92c51de11c7e0d1823e8e3b1a6c93e422983721afc00685a304511c661b887770cf91c4e34d86d88e17138c27f879d0e16487a386cba10ca62e62385c3a129c1043608685568e1300d42e4930c8e0f34d43248cf0894f123c25394148e0b0dc490846fd938e0bfc53346fb8776313a37cc69502f204ba37acc290ca63132379c64d0c9e3092378cc531026313235bc11121a5145635b85148dcf53849b243538b0606e426f877f06a5145629780cd819a0bbc28a46e383c6081407a87248db315fca28468f825e2da2345c57f141919f61b883528ccb39ac6e38ea48cc715ecb2846618a8a307a32fccef0c8a33c231bcacb0c9a2b3a31ac4eb0b26491c35791e30a5918ce4c0864d1309052e9f78a66810b16242618084827b04f40a580348c5f1944a9144a189425bca183c103060d18b60c896648c571164b2946258c9655c2311c4990eb9155601785548c3715fc900461789364d62308c4952709180616290a48beb01248b645eb8b8256da01cc0f3007117960ce95fc8bc7129c920450d8a1a4cda2f0c0672b89077611081dc8b5f00b49444595a7e218822c7c0632b3d162e35e922c88f315fc23c455986d2522a07bc10101ed155600e94728aa71f2ca7340ab81565002293c109272503f62b280fc8a4b014c8534523841a583a141c28305020c6416590de8a4301441d1848307c514761ab80d701b254c4a1781250159146617686372409145634983408a270f3424244fb8d3649e2269c6bf280513462c993c1288a484a260c69b247d12de1b88324893b1a6c17f94ac88ff43fc1a9447b8d525182229c765058111469e89471223507e632781f8864b0c4c192444f878213fa226c6b129620df4a0d442f8af206e46914429a4e61ae2211c36d0ca2205220fc36b2b3110461b58814881f0d8c72c440d89ca51fc8c944098ca254021fac6b30a5d0fc6323865516750fbe1a2957302920c5a1f6c45d0c8218fc34a86d30ad10fae2ca94b487970db40508585205e0b021d6c66723d90e7e35894fe87231a6c34e8cba86f3024c86643778b72521a1bac52f024640a21b0c33f06820bbc1b041ef83720d9c117837103de48341a9434f85fe3e3a1a5c4e709d2410a19cc44b062218b2199c1b906a50c8e84f83228663046433c43298b26517a18dd23f0ff616b4a55430d8c4e00d2182c6bf06262042181c6590ce216bc37042f58b2613ac91142e7900e1fb42f342e5807a1a54af342e18956122a16ec5b30d4e1a3a15fc5f32bc90ad6b3592ff02f249fa157c2af139a0d8c4e542af86d20d944fd429986da0d9c5954005893e001214acdd308e23742146ce011d950a1e8ea8408850b053c09f8b6884f31afcae84277894e119213ac053009e07fa10ec21d048203641c34273852601ca138c8150d0e173a137c3bb09f5))) (q (ReplayFast.packedGroup 6 0x8cc75083791d4d185eb388ca9192e3024641869b0c9a08a61b3822889e713cc28ecead1d8a18a41bc8ed689e73aac75f86291d6d0cfe12780d107aa018c19f84b3813a0ab41f7433f87aa0e8c024861501a20d142fb833f04fa45b42f991ed06fa4ed4249d3f305910f562f990b70bee0f542c386e087ab018c024824f0012034413f80df07aa10e680b95de87ab018c024824f074609fc06f83f501da03a488985f30bda17dc21d83d5085b1a5c1e1c4f307850fd63aa84ed283d0f562ce8edd1d760de477243c389e200d21d1c0d1061b06743cd831685af2fe4656837118b5079e2a289ea81a30344afd879b0092434c06c92ab01a6093c031831702460c342f240d181a2012486980d9255604440698009049e018c0f380c908790ab61d7925a81930ff4064803483cf034402490d301b24aac0888009055a018c02490d301a6036495595fb03ce0c5406890db0d6a044406d80d70012093c16b438b8d2a1a3a16bc43d07fa100c01a85f9056f167437040d1abf6079c86d804921a60364955811101b6034c8c190850012093c03186150bda17cc8b6831501a21ad434b82c9267247b41d780350bf2123ca8940d18d6a0344146c12d0d2d034601a862724b6139c1d7848901a2083e700828d041e380a0f3c1e72bf6012486980d925561ad40698063067e0adc5b48125062d0ade02490d32bf6036495586b501ae034c8b5824f00c61a5c18b812d202e011c0ab84f10a3a52bc85841e78092434c06c92ab022200240f385f3055b181421e41e7837a57ec02490d301b24aac8c1916b0012018c3b5916d05660c5c0f381fd0b5d083e23a8ed681a3042c06842058e061e8c1f985ad1d3d079eafd804921a6036495586b5022203c406d80d3230642148b5824f008e17b42e08ecf1dbe3af47038ea51d263b9c76981e70082081424c82d30dd1079e2368e0108ce3b2c23a8e02837b57ec02490d301b24aac35a80d3049e17fc1fe8047062d002621c8008832f05641038ea3042a3bda0c4ca31147a14dc519416583120582087c5ad1e69041e35a824f0c12170c1f740f7a0be069c18b40a9892a12642498fe881470c1c7d2408d8a46549c789407b960229fc17e8ab8801310dc03d80091dbe10dc3cd8fbc801301ec0048049049e018c08780a926ee0bc430193d7011a45b498382b301ee0b148b590d301360c5c92e957f01e21e6c0968e551d26381c752803f032e047a046c0a905e24f5c12793770bfa177c301810f02ca104c216800900f6041c24a804900c60f0c1e6808d01360f547d68777037a4e2472a8ed91d7a3a4cb6c81050f421c040518e07058a0112051c03f03ce49aa046c3d10786093c05493770bbe043c0b28413085a002403d8107092a0ab404c8097011a395476c8ebd1d5e3a4c70396d9020a00fc15b81e701461e82046c04901a6434c01482f127ae093c9bb85df221a0cd43cd81752afe13d42a88f7b041e3ce47d38f9502060b5c046420f820a0b347dd808d812e023404c849500c25b643d087a30f5a43f430b84711c82083c70b42ad81520bc49eb824f26ee17f40878165085a01ec083806307aa1edc9bb85fd0bbe125403084131db23af475781bd012a5b6408282cd1d261e8c87e8ee3041e1b7c76340a98012012412780a9021e0594209842d001201ec08382ad062d0de63388788855b4f2c2ef824f04fe0b2c85b849500c2417c3cd8ea51db23b1c04a90072db10596004824f00920e8c0b283792bfe09fc9e580ed055a45b4b18846709060b22156c3a305590de6004824f009202a60548082855b0f34ae1846682cb0124031824f2a5610b49bb82f10c0617f49eb925909e612cca1583cd267a03dc8b6410fa226002408741079da61e6c7db407b801210b421b8413049e01ec0b295ff222609fcafd90b727960bc40c381071ea2417c7db41078bbe01741bc8495020e14441fb87a3071639c473b82ad1cf50e2ea938f4120be3eba1bcce8b1f9e400428895270613128cb61416580f6002421b81650f3e3d720b2c009049e01240b2808381060a02156c1052db5059620985df055a0594083c7230f52041a0b2c31900f600243cf8e6b023a06342888164855b01ec004842d0f3e3d420dec09907aa04b492c41898a225b0a087d3072109041e24a80c281ef4c1c8c182c88153002407b407b8b5a01ea041c0d9260e434a03dc207001210b421b824f1d163fb40c4811d0a2201ecaff911304fe3e247d482cb05e2024c08090e30946400203dc437082610b47f6851100123a2cb0b87230f520ab47fb804906324c1c84290d32306036472592ab0dfe1ad41598379267a1362004c42d086e043c03d8159001206440418fed0a2202a40d48fbc8153049479381270092434c8c180d91c964aac0f183f5027e246a041c5ad021d0026031824f2b9e01ec1c58319021e10b421b84130106002492e80df2556177c08380a91fda3fdc24d81bc815302a48c5807b021e10b41838fb68153037c95585df01ba025c04d80990092434c0c3807b07160c64087842d086e104c06781bd1fda02a41598308837b030c3d290770c59030e28883f68153030c7c18e451fce3c7c16b847103c63f240de80a88677078c434410780c60124127838b0106002492e80df2556026c04c90d32316573c087807b040e056418c842d086e104c0a28905067e) (q (ReplayFast.packedGroup 6 0x17b42f981450d2e12cc28680a90f0a028c08281971fd20c1c7ac4197812a017438790df0f520484b028f2082c318ec249411b83c60c7c00881bd0352069c06880090092018c0e085f70bda05840df95f902b2104c12780c304fe42dc06f80e901da0d641fa842d0b3a046c141819705e1030e24c81450bbe061c18c8697096614341a680c3041a3c6c78a839b093d143604c902d085a089a24fc4990a1a3c0478d8f150ce20414b2f420d89320174048820d02421c4486f837b82063cd20dfc24f03c606f42f6865901a2056403195ff07aa12cc31d81be869b1e943d190770f7e435c311850c82c30044127804903c6070430a81bd028a04ec8b682b30bda17dc2ef8659063e10ec0408187034e03440ac80090826018c0b0809b27ee57fc300804706320f54259863b072e4a5c9f9837b0bc2124404183f30f4a41dc86b862d1de9020e0418fd2867f3c5c7858e1523d63c8a0b0c5df0cb2093cb188161013210b4b3781d682c30cfc1a6820d02c10d367818f1d1e2e1444251869707ee5a643d0834d1e45058602e80910242143c7c08fd31e9e1a5cb4c8fe3093e00143d787b121ca1c3c0b081010632444c7cf450f894614440b1434d8f5a00120b1d6c302c50cfe7f58fdb1e4a065c28893c3024256ea178c05d0e220bc2141c09301223c120e0c24f01a205640de81e32796538c00881a92b02069c9cc831f0502145406680ed01d2037c18c92b90cb210ec0c3800908261ac437080470b3a0ecc2a88565050605643c38f8d1e1e024409090d70e361c8c87287270f5207040038f81069a3f1a003c05d094614448d580071e8d0a0ea7181590f0e4ae402e8499067e1434048812121ae0a0c39181030f523cd4ae38f328a1b3c241838eec867f1c4404980911dfd0bc67d083071e6d078e0de80d102b2093c19f81e305e112b63d4850c83c706f40688159049e00241ea827d0d6a01240088145027606a404081a700c60df41c284b303aa12b404b8fbb1e223ecc79e8e3f091a078c2398868895b2da401a80ef07fa40aa178c049037a0044127813b00c609fc06f82f116d2550c01a44899e7238f40f18f0c837b004418a95fb0092434c06c92ab0d6a034c0688159049e018c0de831f0bda010c29141bd8092434c0888009037a10f20dfc37d27e5020e02e8f9f1c863f8c7a782d3093e081c8f54043a6ca042a008c24f00224f2c024808280230c5c12780090912004425e90db01a2056402480630086002424481bf002212f421e443980f610c617c82ff17110a3634d869d1a5d06fe02480d102b20c5c86d824f07aa434c06d80d701a61ad403195ab080614720b4c093011e025471a411b885a0a32046c2ff05fa26c2035d0170a09010e13f90b501be03b417883f50c0610f2008c24f062e00242448169068a018c0468431009209fc06f843901a205641fa82f1059603b486d95ff216a444c040818720be104c134806b09aa11b4a0e916d056658c416485e30d5a1b84304859d16d2154408d8011008606fc04a8745095a127c9c88f50837f3d5c0df8fcc8087010c3a28fa680873e947cb8e731eee3e7427c86291a35004600885111f45004602e85111d0a3f547c18fc91ea23fcc7f384f90086040424f8629002103261cc8060811b018c024824f001205a42448317068a09fc06f80d102b20fd407690b52226061c86d905f04d201ac21e86070bfe0324216859d011a143c7fe41698c0a0124869811101a657ec18c8317049e0024244905f0bbe034420980630a12100c08585b916d245b47ae811b040e05a439187a90c2239fc9e18e828c230acc02490d3022257ec18c91830dfe392a302c04921a60444069824f00121224afd86b500c610f42ff85238d2e405c07d4489862e436c024824f00c617dc2f685f309124c1c86980d301ae036c21682b7021754ccb0d40fb821603ea244c317049e01242f985ed0bee436c068815900c609fc85a80df01da0fd424444ad9ea606fc7e540a381463cea046c08d0e364314256811d279a3e647a381bf1f8912b673a8e79037e399a046c08d0a463972146c28d21610c3628887890a1e3e847f586711fe103de288861081a3034418680d1049e03dc19fd3cb29c60cee358912e81ef03dc12780d100120cfc19d83d50c0a444c13f82cb2bfe12b42ef84131d4a185c75e8ee702023b3c7698eaf0732024c030461784123b1a030c061094643ea302c0d1049e0cec1ea8063009209fc06f83f501da03a425686038c0e14762ff8489885a0ada19dc4ad049e002419f80d10092018c86d90b7062e4f7c0d3851d08620ff4ab98099012e0274244820f1c0e3a9419d8e928a3b1dac083916d0132026c04b809d265e0acc7738e071d4a3b6475786e31d2512b6004833f01a20204024806305e24f5c1a28317034e4bb4301912f0c0a10f4178916d239210f4256851d070a03ba28ec2b30132026c04b809d1d263b3c75e8e071da63b6475786df1d46018424d82cd23d50f5635a912e867f0cfc9e586b107aa093c19f94e3279644bc06843d5867e4f2c06883a3833a4c1a1bcc4e118f90cfe1ea83a3049e012430a80d1068a17dc983814d034e04c49ef916d0be617b421d8063067e025c16382c507de0fd42169631055a51041bc84f30a3a285429d8a208a3b1474a088a6289e73ae42d68e9686f351d427986171d66) (ReplayFast.packedGroup 6 0x32da020c005262a043402085ad1c4501060208049000a093c02f8089260e0014044819d03523b02020c08f00920014127805f0112414c04380d925561ad403180d3020e17b40088009030e0c64078810d00ba05642d68f531e6a3d0c24c8671084211d402084c9227e08343de82131de61c0479f80a521b61a5c0ef850d035d00462ed8753260d003e180800f0f421734380916d0566476a007c475008210541cc83010f320ef2004c00520a600240078049010e036495580630112034c127805f020e17b403093150022093c0ac81070bda12cc02383d48023002402480050112093c02f9053260e067476a82d31d6900260248005010e036495580630112034c127805f020e17b400885f500c2570c0044061809200140438089049e017c1a285f501b24aac35a831709b2065c912401180c60124002808701b24aac04480d3049e017c2ef8011019e032c0c383190a22059c39187a907f20e5c1f7404786fa0582008c01105a6012400280870222414c08684f305a60b7c0028049010e0444829810d066a3e4c2d68f308023001482980111d7e1e6c7c840118566033c1688011066a1e6c7d840118092001404380d92556018c04480d3049e017c08385ed0d6a177c088810d262a3b847048ec90836436c34b81af008e065c1cb83a51db608140538ed080130124002808701b24aac2f6824f00be1ad42ef8089030e044406d80d320a6018c004801100263ac41668ebe80270124002824f00be0e8c0444011800a414c16f82d905a63aac19a8f748013033c06583190a22059c39187a907f20fdc1cb839d083610b42358ff905b23e1a002c04900c6104c0688011037a061c0f1831f000a0b2c06580cf25564f5c2ef86150be60c648b68009012e0b1c162904d072e003c28896fb07e5003e0078fa505b23dda007c2cd05a63e12004c0630092093c00881bd0352078c18f800505964aac9eb85f70bda17cc30a814501a201842098187010210ec007916d05660c642ef80cf0196069c00480130106048486b81650e363f5c723870123b5020e7908f1901ee3862009c0cf01960b6416980830122144400940919e124fdc78040838242435c0b2871b0e02043c9fb8e3323b63df2030c50d0d2d004e1848166801f0c642ef80cf0196093c34b850d00c20b64169801327ee3e7c0078f0a80c33ca40078fee80273c0c7c0800f82420592002d5f90009001e10a85172df61282002c00f037a0044127804903c6001ca718615028a04ec0a6916d0be617b40d485df216e0c6419b843b034e004c2c3831f01a205642958215030e002420980630d2e065c2868093209a0e5c03091e708da0c340b3871b0e461eb43d484a101223f8c0808fd3000a3e02030c24f029a17b42ef83190b0e05642958215030e104c0b48083015202440618061098a1e22041cfe50c2a45b415985df042a061c02e841302020cfc04181210a2e058a049c02d0ada13d2007c011049e01240f1800729c618548b685f30bda42dc19b82ef0026161c18f843b037a0204031860127ee065c0b084bb1a89001e0de80d102b2001c95c83d52bfd001e0f180130b0e001c2fb85f30dc1001e0de81e3063e03440098215087600440d48187034e0024209824f27324f2c1409377063203a40498007092e024428b800f02ce04140818723095a3cca048c091020a0dea048c497042a02442d28ef2800f061c7df8f8d1f6a129410a8517001e059c05f872321ca1ea40034013837a034412780132796538c04c4093828a024a007d2c7001e09aa04cc1590675024e1ac92448027078c00881bd0352012412780630bee17b409d81450d2e004c04c850d085a57fc85b835903b5004e051846d0126196402484130012034400881a7037a061c0f1843b063e177c2fb85ed049e18540a291e70192126408d8207037e040c8b68013063257fc889835f02c1004e02e809103821c3c86f87a900260fcc78d84711c21070604780951c25024604890f2837f004412781e30bda17dc0cb411b823638940cbc09d0d2e0ebc023411b88e211bc71040c988da03247a38f5b0d2e046c11240c9840e032472196011c9214440b186970242478470a40c9840e023c07a80c91fa6128c11540c9811e11b423980c91fd63f8c34b811b8ac212c4a894093814611b40f1831f087606f40c38011034e03440048413012617dc2f685f3028a479c08d8fff1fde3d7c7ef8e4d0d2e1444103839901ea11cc1358ff909221584a89411b82360c1c7eb84751c8d046e7a684751c59024e0f1831f087600440de81a9034e03440ac8009049e4e649e592b90502538c9bb80df01d203340498fbe8147078c18f843b002206f40d481a701a200241278063023657e40cb80a302024ddc7df4101830e104c12785f31fde3d7c7d58fdf09661444103810107323fe424d826a832f078c00881bd035203440ac8049049e018c15f827f2796037c07480ed0bee17b41fa842d0b3a3f02051c11b2bf2078c18f8011037a06a40d380d102b20024024824f00c602a495c828129c64ddc06f80e9019a024e05183190352061c0cb8093024a06fc2b28f63060e3fc20dfc3592161024e08281590f0e024c0df84951f7106fe02e90df21fa04848728f210c5a3bea049c09301223c1a0cbc1a902b256041d986b1008d02a618c818702b2104c12785df0bee)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1b0c07f8cd3157a0bfc1c683951b4202fc18c826d279e364207fc0f90d7a318435d8cd501e256f45a082fd0616368207cc6bd19b21af407c40e58466039207cc65901f2335a072c0e5270503e633f86bd18c21b0421482ff157903de3a4874281e31afc60e86bd182a03c4048947681e31afc60e854d129d03963c986ed0c5d038e2c9852c81ab0a7405a80d5074a0ebc24640d5803255dc01a83572af50346abc820081870dac2bc8d22817f0824214927105be1264081911881531af481f4099878a13fa04bc019029e515a049c12302fd019ea31817e80b30a546d540438b120d9c217403b8f2a53da00cc03b0032026407180d5048608d402c83150085019699581e9124d00ee021803b00320d1c431809900ce01949a286b1108e0d0c1b1836f0126215435186b9104a1e541c682ff10c1024e00c9357272a2142034c65b0c5d018e32a94668077010c9b0803b0152025c00c806900ce019443e8883068e024c03186b5017e21e434293650dbe165205fc88300321504421406380864d8401d80a9012e0064034806700ca018c05f88790d0a4d9435986130dbe024a05fc8e900324d5c08b409790fa185443a406380c602fc04b887e817f00ec00c854110b5018e351944300d2018c21f83b5206a21ea054c01926c201a4033806500c602a4356860f26ca02fc06184451096150445a40c3817e01a4032806701521ab43079365012e4d0c47c860d0cb24d8403184bd0186034445a88eb11ce110c33983b5100a1f7c9f140d1803201a403186a30a82212c42e8859291a110a061c01910c2150447640bf80d2019403380a90d5a183c9b2801910c614f447740a9807621f202cc06500c606646dc818d1b6500ee44180191086376435088810d7220943ca80590076098c438403b807621ea02cc09900ca018c17e8dbb270500ee440936110ea516c40e87df0b664f241da85cd0bbe01a40318619088500e6322903a804b1a8401c401980860d149b08019004a230a01cc6450cb610a2012c01926c222fc44b86a5030e026407280d500d2019c03180251176193443a8621061e0bfc7d18f6d1b9a49c424a826d01fe47a4b1e402580324d8401288be804f1af4ace4025a6c2006444b818710ea4b8440e8823104a1d843a786ed0f2a026417f9361107a0164131828f11120da432882c10c5e4054a7b80f900720dcc37b9614803302a401d8019004a1a94131802707a202fc0614027813201a4033887711c2223406881f30ca210a49a686590c2a1832012c03b11c60064054810d0c2a24049ab80f6803300ec0c380430132039406a802700320c54012888311c623f4061807124764d5c05f88cb11ea23bc1da86530d7a15dc187890b01e241c408085d506d61f9c3ef8751100a0a3c33c80ff026d009605486a500860c540c380e501aa0c3c01280c300e248ec9ab80bf076a041446488fb0ca64a0a082c3b50d4a02640138019020a58f446388e711e621ec35e857725c20bfc72c882324e204041b5874f098a04dc14740bfa97a0912012c0a90d4a026400c802504ce0acc01d806900ce236443b88e10c9a0bfc05f8429206e19642d89420821b01a403192f0820f0ed492141058c9a193c46340f781e203da068d371111900ee2a280f10a6a0264034806700ca15144779365121600ec480937d2872185432c888311fa4ec404b89068077151406881df0152061c07280d511060514136830f00d2019c03280631cda3aa47b48dc91eda047401d84f902663d9c38b8435267e3daa080c06900ca394c2888e7281ef23bc07280d500d2019c0328883061e09b475485111ed103c6485809905fe220a068c043062a0354071806500c609040d640cf9b02450a061c06300ca05340d640a9815222749ab88990a8a227a054c53b113d029e32985b320d9010e05480c3008621449ab80a681970d8c33e40a78152010c431853b10a9010e07180d50086029a064c6531cb1030e2a280a910c6019403180c3028a06c2061c5450152218c12280a6815302a40c380e301aa090a05fc8dd111a519c13188d8815301940318078814f019403181b2814b054c18b40438482051402140a3ac5e0d6204cc8b3013214ec456409991661abc9a785451155025e03480670b82199ca10409380ce0194b1983468123053491d408f80aa5492043c6d52415020e34d941280c30d941b389e080bb01746ee95b51fd9010e031804280bf18ec32082ed2c1901769c08e3b1bad011e0238c0f0986306a023c4bf098e30a2021c065036101061b894612586516a009d3e300230fa474440078a8a5122002c049049e0014043805f0112036495580070d6a034c03191d507dd003e8de962e801332642c48c90800f00140248087000e036495585fd049e017c35a80d300c6042c34b9017196d001e1278049000a017c04380d925561ad42ef8089030e044406d80d701a6043498a8063020e17b400480110026010c020805d000e003c2d68e9c801f003c2d68dfe800f106c18c8307000e011c714800f1e91017606980430bbe061c18c80db01ae01747508f47082e001c0238f5a80bb034c021818701e2036c06b83190b46011c76e8fff1c921444251808f21cd01060318049049e001402f808701a603649558089020e004c02186b50bda004408880db01ae04340208f4f0b463fac023c59d2486) (ReplayFast.packedGroup 6 0x2d2c6678cd906d215cc2708589102a02a43f08449075a4a1c6714391800e05040a392c12136141c34984e9232a0c321b9c007028e4f7c84e8baf11a258f200fc0b503fe0724960826104b6007a192c141000e051c960815184c2426c12d81928283001c0908325057a4b8c0a880f70d5e138c9159219028203e434b433788ba4b5a0a8c2bd000e03dc35784e324560dcc27f814102a20e9c19b438b91a217521b9c0f709c648ac27f815122620dd2192c121000e4b8c0a982611126096c358837d05a20e9c00c41af8d3606ba177c371046a4cec1924121800e4b8c090408f811e0f8a090c00702a604841c586930d2a139427185631fa207ec0ff827527be08b483086010326141c25c84b504b6093c1da863d0c26358c1b985d50fce1e541778c6b19d24e0c5a54373982e0dcc66e438ba142001a1c3c0b528590dce66f8c63176622445a142f385263992091c66f0dc1048600381530242048c35893df0a02138c274850700fa0d0c175d53f2be9048e003815302461a4c2804123800e0484449965702a61b8432c862102461a5427284e909ce50b4300804f006a096c12794b90a0e0ed429086411ac60bac2ea87e70ece0bbc60e8c6b08722d2c3128ce685df519c29d8cc885d7338466f8c631686336c35082fd0851088e1b98ce08247001c84d88928243001c090815304464f7c1c84121800e054c111836f070e03b417982ef05d60e64b2b86d121421a5427484e72afa0e2c31e81fb04ea08b401a850704b60ed46b18121024617543f38795071e31a463594d52c79048e6708c6324222eca090c6c90246305c0908c1a8733001c0a98223072345dcabe850080cf019c1a1438b8d2a1cf2111c22329d90dee10581d686e714ec66342038142080a035d1d52781006600c806a86a30064216434d80320f0a1a5c0190715042e00c810a867f0064259433b80320fd219bc0190e110cd600c8524827b006409e432980320d2a0c7c019031d01b600c806c843f006410f419b8032066a12ac01904a90c7e00c8b68863700645e5428580320a1215ac019056908de00c823680070064001430d80324972184c0192b9d007e00c801e86030064b2442f18032485a16fc01928190b6600c90e885a70064ab942d1803255da166c0192ae90b2e00c92e4858f0064a9542c1803253ea14ac01928f10a0e00c94fc84ff0064a1f426b80321f0a122c019274d08ae00c85ae844b006493d421580324132109c0192085083600c904681df00640774035803200d20c9c019202d05963f585e682031fd43f540078202001c6608cbb18ba0594511836b0afe02fc3268cc31cc22eb41be88cf017e19346618e61175a064c65b4165919e330465d8cc30c9a4f7c5d6862115761a94a33903703e632f42da82690bd632fa081c2332705021e2e3953a800f4e6c9fc80070af60e442a28a2f06d602fc674864d010d001e2bd939b27f2040408192bd196e0e442a28ce90c9a001c67480bf010f05945624007a43a1abc1b4800704c202d404391a9094e1232081c3df099e1514081420981f2482a043c0b504c20a84aaa835901f2021a103c6470c9a3392102c9cf141e0db459641e38caa19345a441dfa0d6184a0e0d445278106fe1b18367141d058e2fd8532826706dc923410f8b661a9c5b34101821e04cc1c8963902c607046748c6b02021934661857b037e0d8c05f882b21fe0c4c33e9013036e0a44923856b05ca333c26d8d3b19cd074614882f725f50706099810f273632dc0df8363248e0c4c3528371036e1dea081ccb519d2040c261961e82c758e40878133017e058c6608cc318ba19341b181c082c758e49cd8163021e0d8c6578133072202fc326882b21fe074465a8103220e14d42248ccf09d6164c2b881b70cfa06fa0e8c0bf0c9a07066578e61037f32dc467832927fd06f60579564836702d4ad481ff089252da0d8c5c12b1d06be1b8927483530dc436c4167837211fa099c1331972330462e857319760e4460883630c9a02fc55d816585fe0c6a099c13302ca043c9fc85450aea059c5ae8ce6833319348ff419785261ffa0b2c13327f205943268162831b15344bb41658aea137c1c893f9021e02fc0b286b102ce205c36587e30f0206342a28ce30b820eb4333863d08920a4405485870dc20dbc1a8868d0ba1063605f8575021e059c40b87e3249105a617f8ac482cf0d8c2a28c6a82cb15d405f816702ca1b2c3c093ff273602fc80982911cc258b467141678aea137c05f85b317720c4c354903b02cb0d8c9cd40138896004a0b1c54519d1058629883ac821f043c608413786ce3962099c54519b1048e1b283631659048658c8bfb06d202fc0418c1882371a8472c410f8a8a3072086c36301050416153835881e305bc3b4403da4464f6434a845d007a45ec2b640bf81e21aec05f959519cd040e661899319c104062c98cb6817f03c405f88cf196e13ac3578593248e0ca49e08569075212bc20586672c5a494437040ff80320f0cae9803481e302fc91d814d01e203da07cc0191fe903c60a680bf01e251fc00c924703a2164ca2692130d5e4b6c2728bcb26424c1401a9145256252ba060c6672b7902fe35e8cd701f21af463086bb19aa03c433f8cd90d7220743b080bf0182482c5a0863d05221ffa05fc67f0d7220943ca86bd18c222e445b86bf0d82)) (q (ReplayFast.packedGroup 6 0xca428247178af22f9a388cb6326f230d2387d1e10d2d1c2e22591068e1315142a689408e0f151429d8bc88a2f151428b47038a8a2f4a0c4ca35031216142bc8cea8b0315ec2bf8a4488fb11f45238581147111f62c1858519dd062651a847d03111c062bd857f14911bfe35186a517bd0976201825d0b72511c0af46f7923e16144c0444f87a6014c283413d8a02113c09e41c586b60d640e2916301dd1ba635286a117d51b8e3298cee8d6b085418b468f8d1e270a24bc49706d20d8c592468f81422b320f0ce5703c2386c77445878d7e1aec55144998b0e12621eec54507b917ee35085fa8bbf126c2ef8a188d1b151456d46858d0a276c1b48a1a8d0b0dac1b68b388cfb15145e744958a9a1252339c53b163d197e29d8b8e8c5f1554109462d8afa15ec5dd4627806213b48144625812e0c5a311c62306d20d8c581462397160d9458246058afe181230bc57b0afe27aa308c57d0afe26e21f8c3f128d2327a304c317041659d2303c23309a518162be89e882bf1acc0af46038466446a2fec6bf0d7631422fdc6a30d4a2f6a2fcc3b5246117de0a9956f0a0217d627482128bcf179c51d857714a9179e2c285791a01178e63b8585143d17862c28579177d05ae0e7816a8bbf0db459b45c98b920d8c1b48b288b932cf41b28c0a8b8b13bc10945af8b5e33943258b488b5f19143288b468b4b0db41b58a6c831f0c4c0c7458786c60da459145658d7e1aec5934561abe601141004551878e1772292c3852d2d148eae191a50a4319a423243e38d620df4a5792b907c5147698881568a2f197c32787068a2b013c02982008a230b2c100450f8d7e1aec604450d810206b2279c3d70bb9136e328864f16a504e609c83d4899331dc32b8b3c898b15ec2be8cf0897f1514a6644bb95ba14dc57144b9824a422a25ac179094112ce06c80ed09a911be2a2846e818f4ae406344af87a252f2256c44723ee06b2253c53b185912962a29514894708cc49040b981720b22250c2130b7a0a0a24fc5bd0dcd090606d80eb0481126e1b4836b13b1126659b83651809125e59c8365180d12562a2898c887314ec64642af855e10e41b3836d162d00ce019802104cd124e9d584b109210fae27583ea892313949d4447f83261a5a23ec577148111d61b58a0288e7139434b447187fa13d4b85446f8a762b4a115c02104550fce0aa83f287b3139c0c9813d07b2141a235c5c50d2a170c09e850088730dac1574435812e0802216c6950bfe14ca20ac6470db10fe68b683a887ef153429d899c87eb475422143cb8cae0f2a1f9c14300690fbe327802687c70f8c1ad43e9a9620df41f1d53f06850f7e1be936c87ab072c2fc4237869a08da1e1d1d529310ef635d86d8875f502418f43a9a8d653fa1d1c215260d0e761b58e5e873713b418d4399824a055a1b9c19301310c4622d801484d3130c23e420984c2489c0e4820881a3118c31d405180a202d4068420783f64c540ee81ac83bf077c8f6418f8526063a0f8c5890f8d078e119808b8142022a0dfc58909c21f1a05fc1b909c202fa0c7c44b09c206e4a1a855e831b0dac7304169868a4262090c1f10abd02fe18892d881531f743f99558800f02a40c680070afe283a003c18d18c631ac634864d024202a400380bf02d242641a28b9728ce1a9472c8c65206e081406085b518cd05a60b4818d831a04840548007017e053484c923b068a063c66f8ce9145a335c5db836b0af21a945ae8e610d7233940f181bf1049063e0c68007213218840a683450152063c103857f06d602fc4689070840f02a40038121031a42641a2814d0c42063c1b5923b017e33846688bb30af21a9435c8e61104a081cb0181bf85421cd20c7ca2f1452279c4db864d0d4a0bfca33903703e610a451585b104d21964356860a831b0634054839b0afe02a400383990c9a0e6c34d80bf082203dc3f084e3287616c407b84e327920ed427f4121831e04846348c6317f602a450781bf000e1a6c05f864d0afe20c43e7814d24763184adc965718bd063e090816992b61534635412181520e7434d8121183a33a41b98a2e82430e7405481bf02d2001c1d181210afe0ea460d85c9031e18d466b418f9182001c0dc8719031e2eda1d4c69b017e19342088e590fc21a049e483b52cb104860df81210afe193434d80bf1cb210443fd86810d061a7c35187e10fae4f2460983b524f208cc36c924306de3314181842f0b424b4a1d1ca2d07460ea42b98635144d0ea6326869b017e396440a868127a50e8e29d8a24873b02a40df8169182e28a467082330a76331c1ce8bb30e3206dc0dc924719a10e7645e8007031f063c385416982d206360c68ce882d302a40df800701ee138c1cc869b0c9a0e6c2bf839d02d230721cec64d0d3602fc20888311cb21f84399868127920ed42819243026215344a78e1d12e10e6e517854d12290e664b98ce087231ab418f869686e719340b4c16924f10cde28284e909ce098412d8034837f27f40df8bfa840f081c3228cdc864b036482a42238d5a199c37041418b3203ba068d23b0a0213a4047405980b236bc23784751b59023e06881fe80a348ec280850709d2139c1f1808f00a20342054c007028242740548ce9024314ec66640a9800e050484e8837064a580c090800702820e4415e8337213a02fc111869b06e6) (q (ReplayFast.packedGroup 6 0x262c352853f07820f7243cc459042521de0dc80ca831b1aec9f3818d148521d62bd88748e6b16e439a487580d25544539486586961ab4200866d0c251da6ac683d68e7b064c280471ba5b62312233c14d04c60dac1b482af10ca275484581b724a6448c4eb87690e3501460a68071003e01421e0d2e30d7220743ef86bb012252f484d83b50782015c274903508ce00d412d873c8ffb204491787fc90231aec32488108ffb152429d8cb08a7f14fc2a48cc68a7f14fc00347458a7633d239ed4550e891c9e6428c812aa22ab2384d5ef087d0de669f83788beb1aec2da90c28a0b1c2480543d787ae1f542fa85048e3755bc1094709806e1c24093814d245d1c263528127006e124e35c881d0f921f7c0a6809100e24d9c24946f7853a153e1af8db1044d13462a88212892731cc64592eb192909c61eb871a824f049c138854d129509c6093854d04e215144c842718926049c2a6889312ce248c1b586a50d7220743ef881f0d3215244ba91ad04e259744d24493824e15341bac53b133509c64c186531306124c0138271020e2682093c1270e12049c2a6893b0d7613442a78077127e1924449891106d6161472c86a11292152449e83d106e9153e093854d0a76250a268c1270a9a24ec4a3854f112624441b584d10d4225242a4893d0afe0dd41da871c8a9f049c2a689471276250c351889312220dac268c6470d7640d472c83b50af21ff2093c6bb0d321a9439e81270a9a153c268887f0d722074498864b1cb21bdc2c196768def192c35d96431231153e2a681270e7a134435286b9103a1de4aec82bd26f22542268c54d10e2049e39e86a50d761a642a686f710ea153c43f86b9103a207c09380770e4e398426888768e4f192c324892e824f1a9435c881d10fe1a6409388792caa21ecac6961d07ae1c9c28341278d4a1ae440e881f10fe1aec34c83d124861f0c3258e6109fe48bc09384e710ee563410947c38a7624ca2a7c8750dee153439e86a50d7624b448987c30c96153c03b92dd12b9153e2a7895b07a2490c974896290eb17dc37bc54d0e7a1a9443a86b9103a1f7c43e84e321461bdc8d684ff076a4f8c4b946f790fe1a9435d94550dee398243fc36b06d2243a43ec54d10ea224c35288888def1ae440f881d0d321bdc81a83b5248621de43b96550af225fa43bc91d004e245a43ac54d132e259239ec2630e79004e1dd80128e7b1cf42a688750d7659dc24a864710e20dac2bf8e608e7b098c2a688750d4a1aec43f888909c621dc43e836b0e7a398432389728e7b523c39e487d8a92245243bc6a50d7646b443b88830d4a21f448f48898d761b94323888111070dac2bf8e58910314ec48d487f92ca14ec4b086a510fb5234a5d487b92fa14fc4b54879923614fc48a48778c8e19244c048758d4a224c131898b092921c62a2895e90c321845b04869a9ee2e141c6486394f62bf455182fd2b0d2186a7b837118651b8e3718d2a90bb098c9b38ba090b716e47064721845e1c8242cc2fb1f1d21563598405205121462a28aac84bb185412e484b8986307a423c36306d229aa421d0b72bfe0d6241fc6bb19da30c41b18e60858f4d6c1639426907b15145cd483b80620e6a41bd095287520d628787b71cb120ce3258645167920be5ff829316611d163a28e58905b066438041418b360502414c64b0c922c22413c363163d20462be8e6090170dac1b489d28ffb490c4a247f186d60d8c4f1479786d60da44e441d18f2e074401247dbaada2c9a390c235143d127e2dc849e84132414104401f82a6007a216c69108590bbe1b182ee8cff0d8c39040418d4201020d0c67f03411e5e32287968e374b8c38d47d78c2a54720afc61502bd17de97185f68aab00c42aa45518b7a1542146c69905191f5627388d6885f1afc21747d38d764852138c69b04e1092e354824a803702bc00d426f8ca609ba160c695058101b604d806c842f0d8c10b42dd8d360b720d0c6c103410d761ae95cc88f3195c23c45598afe1562194d64706510c061ae83008f971f2c11993f48f97286411a891e8f77151429d8a3e88eb4efc23a87ba8f8f1f1c598836517fd1f1e1b4836316391ece3d987bf0a821f0e489836d12591f064f2836d16091efe599836d14291ef65c5836713c91eee9df8c008f6f1e8459d836518111e861b48363164d153e2a787a08f670da41b5890f0a8227523d8cb3106da284a3d7c7af14220db459747af86d20dac4e847ad8f5a2cec1b68a1c8f5b0da41b589dc8f5730cc1b18c828f4b1e945fe836714211ea661a836319091e9e1b5836314111e961b5836313fd183e1d986930c1d124e4c185851245119e67f93e319f50f9e248846701d649142494055874e01541f3447f8d5a11fa3d1c2612a111e8629f89608f3f15ec5e9447f863e11fa18dd12709d60c6a3cec57f148d1e6e18a92f30ba91e662bd8bcc8f0f40542d59382844b0e041bf822486f30de463d47859cb21a8c352854d12851dee34c88151cb21f8434086a30d4a173c5ec4777a486231427f87770a0d0dd620186b309c60dd4918477789ce0fca35bc4430d6e10f23b5ca4906d632123adcba306d627ca3a9c19321351d0e3a18a0706d630123a4c30510391d1615e84988e870d8c1b38a188e7b15fc48f47358d5a0d42399c15f2a3e5472393c1430e47139c109471b82a6) (ReplayFast.packedGroup 6 0x534a3f84e5247202f41e491dd1af109c606a818d004e1a9415e87b7071609c435c8823104a1bb43ca886310d20dc45938c57223616ac80a4505aade18ba138c57b0afa320c1388c748717009c06a82bd0f6e049c0c681450d4a0e2c35c8823104a1d3c3ca850510c6456c434837104ca097c5938c57203a194472c85fd0e6a3112282c6a50d7220943ca88230dda20743bc82bd0a0a39843ed850f86e2032ca59838e8a0b0af435f8565184e0ddc62b438b804e035415e87b70d4a2cec2878e590ca232a21bbc4c32029063635283770d7220943ca802701aa049c0c6838b14b22dec119911b15e511f6119870487171eb435286b9103a1f7c6b192bf294a0e2c1f8c57b0f390e2e84c84e50f35063635283770d7220943ca881d0ef2009c06a8127028a0af40c68c4b08fa2dea0c6c02701aa0ddc15e8127071606342bd83f088fb0dc406594b325010fc635286b9104a1e544308ada878315145b0418d81aa009c1bb82bd0f421a940c686c107810e2e0a286a50d7220743ef81a107821b141c543c1857a1e846b18e6086ef03540ac80d5193e009c1f88377024e0534b2b807119950dde06a8c75004e1a942be8835057a1eb40c6c1a11cb1009e1318027031a0354093847d0a0a1e9c2958377046648441b883c08a57053403885178a92001a282c47d01aa0634282837706d61a9435c88250f2a08cc1ca952f05fe1a32282c12704c224140a6825b0e7911f606a8027024e05640a6965700e2402a013c263004d0f062a28c3286ef15145234027a7760354093818d0782009c35286b9103a0ddc1b5847d1cc206842a28d2a8953067c071c4eb0d5e038a1bbc7df14722964523865307761752013c37704c64eec1b586a50d7220740138d070afe4afa013c36b029a1a9435c881d103e1a642c2802724764afc6a843778d4a1ae440e87df1472098c52c865310d60dda1e0c0d5024e1514641853b2cae323a1bbc26104b617540c98205876a577a0c6c0d50d4a049c0c686b9103a1de40a28377016a49340ff822d036e098c02880cb07821b1c908825b04c20dbc10284a91896193462b44a9a49a08ec05a81ff2582072418b81c5058e45f425484ab0a550f061318051103a1f7c1028545078108162a2820487834274695850518650dde131812706ee427406a83c10a8a33ba1e0c12706ee427406a83c10a8a1b8a1e0c57d024e0ddc84e80d50d4a1ae440e87df0a8a34ac1e08e590a0a1eaa1e0c6bf0782541a282d09d11be098412d9249059a20ec69843c1a43a30ca1bbc54501aa0544102c53b1a35074635f8e5882a34b8c0a88126831b0354093818d01aa14ec647418da13a05662a28c8281ab06341e0815903a2035410280770a8a1a9435c88230dda1fbc35d880b277214fc730887528ea16042758376831b05641e081d100ee035410286bb057a14140c68645064215ec7304505a2b60af435286b9103a1de435d93b90f8e398428b91e5248e072c43c418d857a06320e8c20501aa358c09383c103a2595c2a285048a7f1c044008e5883a3049c1e0820501aa0af484e8d630a8a1a9435c881d0ef21aec3e38e610a2e491c0db80cb132e30c20c6c6a50d7220743bc85450e210356131854501aa0f0410281272cae4f9c35286b910461aec0c68e61105a59320c6c6a50d7220743ef86c926ce063206ac1590782081409385450d4a1ae44128795103a02d44c5909d0ef234b49f388db03a20514694924d03fe2b5c357822d036e0bfc065839324e230c41b784bd2aaa09841ac935b01aa091228bd55b0ae64de461745058d76202c73089972c99131626f8748840b141426281270782595c33188330d761a941024505898a049c1e082bd2cae1a9442886b9103a1d842a28b31190a1f1c4178408840b081472c44c584c6049c1e096570a7d129630a873287f7543c29543898b0a15dc50b415987821aec093815907120fecb2b84a528a6398224dc26d1c610fee35282050d7220742a485450fbe273c405814d24664d9c24d42058a92151410287b109c60534aef9233076a40d42ef438982b20f0409382bd213a0c841c486a50d7220743bc854510222d349bc86608713056415e81270782427419086a50a090c862a287c682b30f0435d812702b20c84b2b94530a2e3982190c1590782049c19083890d4a1ae441187ef06d615242a28a231376265c521825d0e8a1daa1c4d657024d0c862a286a50d72208c3f796572736265c63f825d0e4d05661e08127213a16a40ac82630d761a942a2881119da2b1c73084c50b4e566a0acc2630d4a1ae440e87df024e0f0484e854902b24d9cb1c41598a8a16a436486a50d72206c3b688230e9e049c1e0909d131620fc46d8ad704c2096c166803109da0e6c1fd943b2be24d94136900302b20e2419045a9824e0f0484e82630a7f265c63f45058a8a1aec63686490afa39621e0c1270a0a0f0435286b9104a1e5435d853f04c61da446983690c9611bc73085a922351da60a687688a7f1a9429f898b07b914fe352814d00e2141ca46853e88cf0dac1b4880b0a6e27521e0c87b0d4a141435c881d0ef21aec1e088d3094a0da49bc8e610a8a514c15e84a687830f0435285050d7220743e48127029a17dc23387fc90f7098c1e04745aaa229121e0c6a50a0a1ae440e83c113161a64526836b2caa1d121e0c6a5024e)))) (q (q (ReplayFast.packedGroup 6 0x2284472853511e10ce65258d27186e33cc19c8d1e86a734e45fc8a671aba0d4c62d47a18a9a1514429479f88b619023cec7df250d1e6e4d485471a5d1e6608b946709291e5e94389a884ef09dc298843c8b2326ac2a38d3288c311842c8477b877634e23b9c4bf135d1dae216839a8ec7130c91f475d8eba1944327864d16a11d763ae8b7d0cae34223aec6530caa2d5a3adc73b126d1d2669c8547135d1d1632886551acd1cee3288655134d1cce32886550a8e34b2297d1d50a5d189612d86248e4f00c442a45a78b4e1092388d2f70d050a66271814304a616acac6826680c3018414c8a0c87af147425783d68b4f169c1f2470b8a6200c481446ff884a001a371c5a9000d1ace5a2826d160d14fe29f8afe8d1f120c1648639286519969a486648b8b50eca9d85c48d1b09348cc84248d0717041cd406580ca39ba330c25f0b720e6ea05839b0069109e74395e11cf91096213842508423772213cdd5084e3f72324c4850fee0172082c105057918be67484c3196918b66e38dbe8acb24ac2b28a908c5341ac9489224857f57fc15f95c28b03037c95540f78b0203da30dc3c5257a0fca2c0c96f0b01185e26385431a7118169d6809c8bff1a741e545fda0d617c491245f985da0aa204ec63d0c7e027407c41e184da07822f0c6672b8516ae02982530d2e0cd42de8266816f02dc24745a787420932010c0310042055a20cc5ab0eba10642d34287a3aa039c143401180224d9a2d5cddb1b9618a46ef45a9a6ea4dba2d3cff31fce18a47c145818a9614e44cf457d87e60c5a2b2c15d15c914fe568844b15dd14ae1498b648a0b160c2ba8a56849716dc32d824a895f0c5c029905c8927100c359852f062e13bcb3a43d78bfe0d021c5c26329510b9e3a7877283f30b9c0fc43898a8a152466043038afa15cc67e42b992c61504644427184e216142bb89d684e327442bc8b4e8437086c2c285771409086e611857913fd080e1c48c710af228420c6c9bf0aea26ea0a3d1e5248e11640e58034824f15344384027804e051c093818d0436080a0c6c027028e049c1388203029a06349198549176909c60a38027032e2e940938bed178615145e8814d0ca627d42bf836b0d320634271923b0a062f941da88151cb21f8490d4197804e051c0938197213a080e2a28bd0832f009c0a3818d8a762f720a8c5e113d215dc4f74147840606340a38027024e1da430b8263057a1e7c0cb8763103e054435c41978af62c2c5cd81971719080e0c68147004e049c10d879928f61c1c9ff898b0d42501433e418d828e009c35d812704061da4131818d27fe507433e86a11cb2192c728420384e2080c013852a84e3051c01381270437595c0a680712011080e0a38027024e0634101838b0e0e4ffc2a28b9b11360dac1b189eb171a02d40a2924d13160984aaa831722fa541412d833a831b06342494203824e051cb2b805107ad05469ff86a1283a19f20a3c027024e0544101862d0c0a531c38d81470a09080e0a886bb004e09c410d82030c92009c34c88170dda4ffc3838e590d4219f43eb87030cb207e2138c21b02a2009c35d812704e2053413188291cb21a0c91d82b929aa15249198b9685730ae49199231076a0c0c2a48baa86071aec34c864910621ee42a4873b176109c6257909d2011086e0a880270436098c249421b804e098c0c64151804e049c0a8862d0c0a051c91d94c6840715145dd41e78fe21ef20a8c02703ce14ac10d802703ce1aec1388e590d460544093814d0606595c3518681004e2c345ec8bbd13da080c544430397422e742fc871c84371aec013827103ce1a643fd878f043620f43a3870305fe0e542d6923e8437009c0f386bb04e21a6440b87e302a2049c0a6923b10ba0ae491883b50605079e0a8802703ce086c249c7970f81079e41e836b03cd086e0a8802704e2049c0a683d709c648ec91883b504361fc41b5890513e2096c81a88130d3e1d6c3d1830d02de1d5210dc3b517322e845cf93e308961f943dc821a87af009c1eb836b0a7627b21ebc12729aa124c805415182a2049c013814504e21aec1eb852b96ba0e2a1ebd09d0a0e0ed43bd4151804e05440c6c2bd0c4505460938027031a0d8c138815107822414130825b0e0e0b34018839b0716519c33e43c18a8a2e321c5c54517990c0e35d93e317822fbc3858be285731a6440a881f0d721a8c34f88170dda20c43ec86ff177a27b426181f904661b6491f836f060509c63238649178106362a28b9b213a14ec5ce415986e221a206ac26d1b15009e0c680d5024e09c401394a70ed20fc2013c02701aa09c40c68127057205643b486a50d7220943ca8545148e2d843018ada82b3063415c80d5024e22c40ac814d07ad0ae601380d504e21eb4352838b0d72207441287790f2a0f042958e610fb60dc4809838f071a08cc15c89dc8a571a9435c88250f2a1afc2b28a090466446c55143c18782009c5aa43c1831a03541c5802704e21eb4730852b07821af448286a50d7220943ca88230e9e2074398826504be422c29f81b70b0114ae35e8127031a241435280d50d7220943ca88230e9e20743988271004e099412f908b036e14ac29f85818466186c88d868e8a7f270c529901d0e6a2972295c09116e50e2e13880d5143a009c59d8c75014255a43d6818d0d4a049c72c94c902b2) (q (ReplayFast.packedGroup 6 0x242443788a7112a233445188f68d132324ad9882a8a431af435f86890f6e308c3e28c2e83c702742908640811708fc460808b03c509a63ae883f20de342c5bf8d6704d2296a47ec987135626544ac83bb021923ee46488fb0d3623a247dc8c911c21fec11a94aa91f308fc52d8b7f0f96359c17e8e1e8a8f25a42a38c868817001c20585a8882f001c267840b082d20de27788368f2f08d43cb48f586ca44a446182d68f2f26bc3cb89aa91e71a7436c40019c1e396c00048f1972a2fc458a8be925b22fda2e7c5cf27c616cc6b4464386ae1b6c32148ed83c625a244ec89d1629022e3fb9485047e23b411a808a91df1afc36c412181420482476c9f914a20bbc50644b786da2cfc5108ba918f2324c60682031936063c655422f845e12da0f1d4851272261c0f18924918308fca42836d118123ae0a5808a896f27e452884b71419179e6b68d1517f2353c5c48a670bce35740c78c5a91d3328c3e5872c907f08fc34d87cb1b0919c635d8d871b0636043388d6c8107020c41f48e591ca239e35f86bb18b123961b29567051a52fc11a88c2819f08d406748e39ada1c746b3472d9aa6296c627872d17e1238649288bd0db1237e149821691bb25644d78939129a25a444889ac9137226c65148db993608a464348d98d221b3431d48c986d60d8c50643c98792423a460c8c1167d22fe4648871a4ea21c48944553917e1af42a948bf86da22fc46bc9690a7a324a45fd4850d961fec3ca880529d222fc80a4119a5a621ec08c4563aa62158c37048d598b626bc6568bf905de353a154c2a9212203a4076866b056d232646488c291a30aa4848909301d2232e07682b6919308d445e48c78da618f2462c6cb0ece1e049078b2b20262c52461c6cb22521e549c18b2b06e22c52460ca2118f208c404541ef967e2cac49c8b1513c207bc5bb48bfaa3659021a9c2d706a522f64ac8371129921c643889389177195c3288d1491731c1c01b8e65094d165e2cb94b488bf117c334863a832b1934730418b832a398c6e1818b1d2d0f261e483f2916f0e9c9c3437382aa0dcc1f947c7988a5154a868321022e1ff424a47bf88861b8a068c09d013603e406880348f631f1c1f944218f62108429b87be8bf303e401a931f0bf1222e96d888a916b4c2c1d891e4828f449c0a344998b921264943849691671afc34247178e2e27da458c75d28a61fea456d0392c59121e1578027090e0bd445588ad0caa15145af86511a59195632686550a8a2d8a452c8a50c9a195459448ad8cfa51d472c48ab8d7a1afc08191171885121e15785fb006e1c1c81088d3090e129a172c0cb05ca404a452cb230ca23132450c6bf094f151425341038d7e1af43d68b211806040c502467d8d421a9433e47ef8d7a1afc2a28c2e8437086ca4147af9cb23984350854d12911e1e72c8e610d422e4a2a0c4e502a64ea2138c6bd0d7e25542a08c38843709c42f3821b090e054215cc6e50bf60fdc157864d0d72208c41286ed0f2a1e1ca4882b90d7a1e123c3c7870f0a1af435f87ad12aa546c59047878afe15cc4eb878714a9121e1b884868d0b151461a45df8d8e1a143d785df28961ec20e2c01b03891d6e48281550fde0fca39dc73b0eb5227e44f86510caa328244fcb3d0c9a2cda01ec6d700792276595893905de2db244dc9a917e2313c1778d4685cb0a440db82e4913308d41184829990e0da45b2409989c602641f9922a883720a4498436d86da106c59f48978d363baa446d4971112089a445c0f908e508c64b482311441222607482ab1b61220e0dc8d5490ff32746038a1b026f193409b47c587761f140dd487da8ce0c0a3cec6b91cb2207440085df0f3a1a12067d38305fa033a43dc3692a5921e6655836318b121d669b8b65186e2f549bc8c8690e308bc4f0485581424f52213c3f72c7a1b92107c7b30f09016621380590316083a3decd6724ea328a3dcc2fd1cc905760ae89ae8e8b32ac1b58a648ccb1d145c4864d16fd18b6332862d1b6d0d961b288548e671ccc3de87b88e771cec326893490d7313c1498b7e90a7214c6154869a3aa039c68b456b9c0a0d342b540d781ae023a0c8cf3d03223b0a06bc0bb01ae42c21b2c36506d23032431c96906c62562430cd390aea357242ec369206121565958363167d214e63c8bc716b24de4689483f8e3a35a2295cd370a5630da1d9c6930d220eca41dd0b1011e554c0fe482d995a0d8c62d479f902220b46b3460f91aa534a108c5c704221e7a2e1c5c30c1d20a6414811688cf58e42a493fa8843119c20dc36906d6278220bc4171fba106c7ea44178842105c7f648359a72130c679472f83721cba419d24b0a6e11d2417ce5924e2407a416c64d0ca63452282c5051a4e15e452545f98c8217e431d480b9cc21c1a1dbc3b7077233ca317c4c70c5d1ec640587b09053125432a913886db0db41b48a209023193c3268d0a8ffb16cc3f8415d97f205746a746338c66193c32989a68fef28f46158bc71a0607bc63c47f18d3650f23f7c3c50621118e01884632b051f96a9c914906b51f6e9b392871ad102fe4d68925133e268c4ac89a9130e02fc49c47d98baa49241dd8d0c8f8f118c24847c18d7a1afc62447bd8ca2193449a854716bd1cce399873a8f7324dc2a38b628f6f1af435f8c408f5b1af435f8c468f5735b45ae8d668f4f) (ReplayFast.packedGroup 6 0x48eca298279153214d454d43cba596040c15783cb004e52a4473895f0ed214ac011872a92bf009c47394a9055e5214048852b0e5711e434e87fb0fd625344a5872a929b009c5d48ca7195a5544655494b804e239ca54894c91872b9429c8ac48797040c2dd83cb0ddf117424843cba596040c157809128a60f2c45d84790dde2884395c6fd08a51bbe4c486558f1222ec17f823322ba20d4261863b8a6a33e223ccab912962c021e5d2cb020602441e587ba86ef26e44e289b106ee26d21e5d2cb020617ec04886b9103e1a64a2980370f12129c4a383ca88a32aac55b847914d90f2e35f841083e316cc0f843798a722b920c7caef138e15e40c742f3941a27e41798a64831f2bbc57f89c715ca2a44553818f15a107a657f8adf15222a9c149869d0d11040e157810303d21f04332949d0436043c1bc800700e20a342c8410f8f82326c6518ba9194e324c6068cad09c21a6c087437986f22c046b58b89029611446b343798cca0abc26383790d3623d491f82330df90de6418923d16fd086e3e0821b19462ae459f8a2118f21a6c1e582fb1959086ea4e86650f820abc31d869b0d9623d4377878104661cac4e38a0d1de227e20f4c103055e17ec45581e90a2e01c4a3a8e590caa0f720f2c371019648441c681e5011907a6157875d04363962081d2cb055e0de43b4810303d20d4e6ae94dd06a507a60f48b3f0ca2010a0f4d47512960bfc4ae865103d2114e5258a0d13f21a74b1441e98ca21f04a3a82af127a1a741148817118607a4229495d962a2e0c59589e112762dda4a5cadf138e29fc553807b0d3a194493c4103a8ea0abc01385fb0b76124422486b9103a20943e487951296040c72c94950ca232448078c98929717ec35c88250f2a208c3a7881d0f92252c499895112b608cc807911b16d5256e5f38b75203a35524a8cae3201e2bb24a5c5fb28ea0abc35c88250f2a040c4a38e5886f30c2c157894b06f21edc25b85e712ae2544132825f032625044ad83d12bbd256e267862f12a9255e57f8afb14fe2a9c03d800a92ab0bfc7d44379929622ec4a2895100871f0464d8c871442324c60683790d3a010a4a8c8bd117652743e0893d129f1a744a6c23311e9252e01385fb128a2526a2982af0d7220943ca81031cb21e244a3c65111a525162dd8491065225048de9585265254a429149418bb6577a49fc2fb04da0284717493d9a4e2f546998adf186e24ee0dc867e926f1a748184935990a14dc648493393ee297c4ef901d13891816105860492630bec214492f930e26bc49589ab129a24b632d85b703f1249652d8af716fe342c050892686730ce469b4923961e09b45b848bb91762d643278b889243195c328898483c703e40f1487da90a21f451b491f97d2355c0fc8d02923b1af435f8a9c923734048078cf6923319443278a7091d355bc01948c987024d1a435cc8706d6292a2a5c54b000d1ee66b38b7f10d6328c62787b917e1152e1b287c1293a23a434d854a842f296c6b38b7f10d6328c6278bf104660bf410b4891a2462f821d5c5c10cce469ca1083ab09e921864648a2106ce30320b3c74302cd17d634d8ba91926326c65586ab09c217d23fbc7f7130d1ef65bf88310f7915d629588610aea2fa462488911935245e272923b25b6527c1f94915915a17aa481c2331415225635e86bf12a91f6e482835906024d1c14d826b29b11f4e481864727f919166998d370b6e34cc5258d391a6e0dac322865b0fa51e5e1e788150f561f843ed88948c0f0d9433288150fc2181c1b286650f2d22566278d6116fe22546b249139aae31245bb8d5b112b0bf4005489196ee22446ad452b986e2f546438b651a7214ac3dc477d98b62e2416b92b31ad901ce65188950efa01ca485cc371216321a16ec6ef05b924463ed87aa8a4b1ac429248dba63e1232418c8cd194508a611488c911b63032114c7c1004608a441848db8046236c510490f986e150c60e45918f82205c36587e30f021642485cb651a5e34e4aab8d3685cb0a3433282af102e1f8c17286079946329c9438cac85cb0a3433282af102e1f8c48586cb0f020b9430392491ad5181e9438a6117ea2e0c1b882fd0c0d0b965f882e5114d242e62a8c4f250e316a114c7cf11ee08a445eca4b113b14d45284229913a08a429a8d40913b347cadc8d268fa314d461f4591866616443e88ca28667299c62d82d717f20ccc6ae45918e5616449248a5a8b231cac9248c4f17e221dc6a94505851a199415787c10a0a1d243cd85912ac22052438c89d167d08be15788f510e220ac45e876d045d152e33287210a9625a2390c2af11c223d445f872092134b042c980fe8f2f205c3f1879711e923ae1b68a671a2a23ac5c4490787762f1a290c6870a4124066028233140d23de61f8535186d23b66a385351a5d1cae62a8a611aae1cac5fa477b8ef63452087c313021d059e3e08d0b1946313c6b38a5b17e2354c46681670e7d2336627837117e122be14688e728aa20ac40b87f30fc601cc2e79667250e35b468a93bd1a7101ce6b28d671ac221ac03948a7994635946278bf1115e2dfa435c86b1ac922565f88d65189e4de45bf43399a6616dc19c486f8d7a1afc601472f9a9614d4699463b9a16313c52d8bf11aa62dfc050872e8923190431d866b25150f9e1f3931f09211f1611f88ec8f6f))) (q (ReplayFast.packedGroup 6 0x1f84488424b8496313a290c86104c622142118a91154e2b9455c83b505de0cdc0a6892a8a1709b418e8a61083e329a125cd651ace35845f8883104950c9e061802682cb16d4ad8816484f3153444041bb97aa2fd409bc0a7178d030e04581370186098c146827909f61a9c47681bb0cbe2f520ddc7890c9a0f2c35f8023062606ec1f6856d10c20a440db920883770c4c3c4864d0d7e008c19381bb06ce2272193c3130f12193435f80231a66292c68f85b304da0d9c394903b0ede142c19342e595ee14846b041bb902e1f8c39785b30e7206ec17246a7818623dc13cc0c30116098c14683dd0e0e129c3dd902125c2193440e857f04f115b622e95e70ada1a54369935e83e304ec07d41378186022c1318137051a1f0447b88ed03e222740f8865f06261e2427d83db28ea0d9c39c872e8cbf14d45f041f189f60f6c6998a4b17aa347c0f88d26826f022c061826328ea17ec32f86bf07ba1eec09b90208cbf030c253465398f22b4451e864b86e2107a23ac93d190d029e1dd80a688c7194c3268bc48647194c326854118ee010468640c38116030c27292db08c60b760df8091068d06fe12d857c8187022c13184750b221a6c3e0949d0c9606fc5f08be9175227e427085890372030c3268bf8837f218427d87c106260c8c32f81bf1442294453084e105ba3bc20dfc4fb10c20c8c34d81b90cfe329c0df8c928cff08cc38c465f8d362bec57289c7037f16cc0df43238626355c52b8c9b15de09b41b882330645192e4308c550b661fc43268c5a8b23354c57b8c4f14b635845f881b90a4319fc65144758116098c23a85208a77153429d89528a83194c31b44758bf61a6423a90090a9a14ec32f86b9128627b45eb881d029a15e413c80710ca62ef223ac5fb0a821ae440e87790a92153429d800708ea164435f864b0ae6396432986a712c231bc0a680708d4f010406581b9149d192e69e80411911164623a964b12a630e461e814d0d7a517403886531841150629d8aaf08ea26f423e8a9a8a43022c13185210a8214ec6458c3b0082350a2a0c53b17b1148629d8ae089f713ec5f086a717e913ee35486ab1a95121e6e783ca88f314f44954271871609c2172c4dd19f10ae66a685351a6d08a61468ca3181a321c35f8590811b0be493c408b81160234157864b05c9022e046808b0c9608a2138c027131108a61148271057252a40f2838b194e2cfc656827384e632aa1c5c0230a5607a434e894a857316ec37742718452262411482af08f2255c3c44229804e16ec37785fb055e514c107803706160f2c72c86bf1b2a22c4459420f8206136c3c441ef8cae31da081c91914fa195c567408d8116192c046810283d708fc48685651d31064629d8c8a811b053418581910c32023433288d510e2216427d408d829a0c2c11f8541055e009c22e804d0eba0234a418da5041d02366d287851f1e38fc79e877f03d602320c8c30b25b6050c0a68191004e239ca5488d510e207bc315821283df04c402688c1290a1c8417e8d9283234b6c12f87b08117040c098808b03220a340f784870cca08a20f7c28d28ea0abc3ae8521101608a20c8c08b020604c40c8813b03de0ae4013838b04e10ae6b238211042507be0458103026207bc45d82718452010c34e893c83df022c2fd8948832303ec045c64b020605340c0823f0116186441f8191112a1cec15c810f293a1c82045c1030116563412f83728117040c325895d07a205340a182af026201340f785bb2c8e1244109825f263e1ddc34f827110e222ec045427186160abc40387f7124209c43c249218a9a24824aec14d01ed24f649e8a4a9253257459f45ff95be2b4403d8a7f0bfe271a3fbc6b910361db42c184db1cb222c44374583967a2ca45c08ef1162508be539853714e907be185802711ce52fc15787f7096e179c0c781ef05fe38dc6c985830aee08ba3e1c54d0f85201e2a6853b125106a659586bf03511fd652d823319451fb61dd8cf88b07295c0508d02831b06342bc858315a91f6658a8b83125a2d62139c2fb0cb619d440288070fea1fb41399551172914f629e8ae48c970c54081418f80c2063a2c8c64b167d0b9614686190fb2121c33280230b22369417247d98c320a343ae945312ca262447b86bf102e1f8c17989571a721f646b34965a8a61d742fd8da50f39258e6c9894a92af22eca2982ff0caa114a458c2ff1b29136e26d86510c9e2c2458d8041165d1cae3358604831f063c53f467792ae2c02325cba9194e324c60683130d5216cc33b93d088472bfc57b89c70afe1c720d4c2af162a2cac4f081a9167d0f2e23782f395ca14d456f41e993c20be417941e5804e161c57f8ab914fe008c32581e88207040c1e5872b0c320c2c15781e50cca13ec91d80230846328c6438ba9194e324c6068cad09ba0c4c35486bf0e71108e011895f05c90796458923b0f7617ec35c88250f2a207440f8619006e1de434c830b055e257c3c4870711a6129c0f2842292bf1afc6d082ff11670be459448b1a47611ba395c2af0eba1caca4284fb24760a344c488f70d7e22c440a87bd0ede1f843978ef127a22c5227dcaf71572271c553807b09f51cae30c85fb0d72207439588b324761eea459c6990eba0c2c157923b28a622c413c88b31b420bfc17d8b168e5717ec35c88230dda207434c875d06ee) (q (ReplayFast.packedGroup 6 0x234b2b91ad0672152a1a7c08d020e018410d82f512520beca4e821d08de0d3c229446f811a041c030821b05ea24a417d87c1293a0874b2b833911f5086e030808d020e087418582af290a086c6068ca7167e2ea463c86bf06ab09b417d84c3247e4f2c6c4421b811a041c17f8061043a521410d84530c6a0d3e23a87c1129d086e04680610c6a0ce410d421d9176194417a8928820f0c2c53f8a91154e271c03d8ab90ca20dc42bf823309a635fc10e8d96811b0abc0308699020e0d3c23782f50f5a0d5404688150e2e17f4a48435580c211bc17a8107069e0abc28b8603194a227c6428ba71932287c605945b03720c4c40e87790f920d548fe829108924692301c7030bfb1a9435c881b104a1db43ca858329ee446c1b889028a2f018423791ad0672145a237c107069e1a64157877f08de02343c888150d7e2ca460586031415023634c881f0ee2516c2c18c5314be0234652446f820e0d3c030875d067215e423784c88af32c4c32b8bc488df1a9404883710d090d3e1578ab7154a2a3c23e89c4820f018431a810706160abc03088ab0af217f423794752922595c8d68339068e18741a745fd8af2041c03086510c9a17f472882af25c220943ca862f0a8a2cc2317c2ff072a0e341b88233139517f6b2b91ad067225ca2bcc10711560abc030815109bb136c237c46f06720c0e34c8815103e080e33e86b882a30c0c0a8964b0082080a237ce590d021fc4374410780c218d4083818d09ba1842083c2af020e19440f786bf08de137429ace610e8d13760309657235a0ce41a3823f121a187479e446f855e041c32881ef0d7e018426e833908de214226ec6990ca207bc35f88150fc211bc55a9249156511be34c86510ff6201480a8e6109862a1219cc4e30b7650ea0f7d64b153a079635e8786820f0abc53689b114d211f453540918d72206c412876d0f2a160ca7b81ee80c311bc04880610a6a23da045c7ed1a3d01862378091004607940458061051a041c47387d3085e0ccc3658795067232b416b814b071d0ce6473828d004618bc26e8c8719462ea419c8c9289bb0a3401182ff093b49e42294107851a008c2e086670c7a4d7c14883cb0f3e23dc35f89890d122fe435f82ff0d1248fc2618bc680c3098c030409188de2184237806104c6022c25b87d311ce0794048869b020e299c65682d70db1041e045846f03ca041c26e9484820f022c030846f03ca12dc13188e70fa60ccc048869b0c5e041c38e409184c6024444d4333954e28343458c5b189e3034119849c83cb11bc19988f703ca14d61b388bc86a7350429a8d2683cb0184237833311ee0f6c3e0949d06a6098c14688ed0c9a20ac02181e5212e0bfc22985fd0c9606e4448433388de21841994577952213ec4e3433388de022c03084b70aee098c2bc869b0fa61f04a4e86cb0f020ccc5ae862f8bce32aa2fecaef0c962fa22f3ca6515fe192c5fb457994b62fc46a981b90cfe328a2bbc46f0116018425b8263293a31645ae8c4e8a7b14f452b8577147914f62c285791a05138634d8cab193616d481d84e1192513ee55c887715dd11be013808b0b82199c31e829109f611bc810803705fe22e2239c66708e60afc9ed44fb80c2022c01384b78d5a170497b8667075a18f414f95ff0bd6077c309842b07fa490c1f980710a6110be14688e715fe2a445538ae515be2bdc19cc5b506261baa138c53516d9079657289c7085e2bba0d4d5c3244a1854aff96e880c301840458339035209c40f2442f8b1210ba0d4c06101160ce415786ad0b82199c45689150c2611cc30a83fd08560a34332837926be0f2c0d48c5b14ce0b5c4778cac83531994146830b03520bec25b86bf1b3230dc37d8c2a896f0a3433281a905f6008c15788170f7a48fc3f1883526a20eec6158653178d0de62e086ad2c560aa4151960d005e13d219cc2af0d5a009c2e08667115a245419c935f28a60de4450880a88e717f431043798b821d7430a81de867340841e5894728ea1a6438388d3094e00dc17d962885df19443268a7885272e2462d8a671ada32b46ae829303720be477e418f8b6a1fc2030c33909f60184048818e842f16e4239418f86160d1c11f88d510e223740c782fb11323cba0c7ca91154e2b941778ab880c30ce427d94a911ce0184a4e853d029a063c1bc82170d3620ac87f83330bce001c03884b710a60bfc3b145e791ce018434d88170e9e1f8c0d482fb26a2536c91f4379a95214f40c7814d0616239c0308769096e179c17f922f293a133c3178d9a831f05340c7876900e20de4003453da93a0c2ca5488e700c20d1c11f88d510e2237429e82fb1b263cbc45f82308c572cfc65582fb115116de1858a7f15fe2a9c4e3807b15de0a4c0dc8efc89f70ce401344dd8c56245a19cc08b0363199c35685c1115a184c48a81b10c4210ac921962b04a20aa20d8d225036256b4835401395a22bbc57b8aff00262b7a193c5b50b6e2bc2080d2fd0202554216ed5931a6634e432d8338818730ac51e8d0f18f224ec681408b8186009c43082dd0116008c01c82630496009c01188e710c21a9a01cc4fb11ce2bfc57d8a91154e2b9456f8b010b6e0c4c26e869d00710b76061832705ba022a290cd651ace35845f8892d1a150b7613185210496218447386a7290a527496d862b05b91a9e34d87d3102a) (ReplayFast.packedGroup 6 0x1c9a041c06100be065c622834703ce020ca698893002e03ec35781370c4a4c841d395a8826f0d1c30c8da30c0d020e1a381e700c2017c0cb86191b461f4c62294a3014a151c3cd81e90e9223f417f967306c6589c041923f06e24ecc09b883483cf018402f8197188a0d1c05282630aea14aca5488dd06ca1a743fd87eb0cee25340f2c23511e9017e0ca86af068e018402f85c10cce05440cc8613265e101414a405f80c20654449834703ce1f04a69801700be0a340f2860683d32bec5538ad115be0d8c0534041808209ca0f3c34700c20654449805f0c1e079433e841a83cb021c31241b98a8a2a620b3c54103d22bd202fc061032a1abc1a385bb2c8e0834131829502ce1c2c02f419580c2224c07d416784c6084414a4133804e34dc20a8c868193020421f40c38776430a046c69d0986540a03bc44b02010186030808d00ee407c0618199004e239c3e982d714ce059c65640c380ee407c03080c317f2316c53380c91959030e030808d0186216ca0e80770711030e03b808d00c204cc656802701860662099c077203e023403081330332009c47387d305ae299c0b3c7131acd04ce03b901f011a0184061802717f2316c53380c98cfe06dc0dc92471ab9030e2dc86af0cce054491280c30c2501de046806100ee2184064819911ce1f4c0998cab19461a6ca4481948267059c03b80c900c202340cc87d311ce218419981e5051a008c2f386cb0f0204cc17f84530c962d745f84133952215dc09980ca83cb2184b2b91ad068e08fc3108da31e7a08d4470416780c20234064819900ee21840b38a211956328c63c858516b9059e030808d00ee03240cc863510c2059c34d87f50e59059e43088e710220ccca4288150bce200c0b341998b82199c0a89114819301dc064808d00c206649d2825f09490666046885b00c1041e17d8b3e8193041c03b80c9011a0184131885b0715041e03b808d0b720184083825d158a53942a18ade819302342dc807700c21abc33381510fae570c30982910332098c083960909c64e6c9ff890f05fe399203bc08d00c21abc01385c10cce0544309911502be570c912829101860bd4064819906de01dc131960909c64e6a03bc1e500ee4ffa0f2c2ff0d4a4b8473288252c961e541c686c30d8e27f4263882e83331704111851b28750326013815102be03242a48aa882a3199caff96308193199c3eb95c3052203242a48a8281931a9435c881d0ef2404c2a48a948187101c2e09597287502360648861043a0324430808d00c2030c13181e502a2328c6068ca717521a6c32686bf0b661aa4189903b0d4e0bd40f38c9b09be321a0a8c061019202340f2826310c2054447387d306660664125869b032a179a0f2c635293906664e38aff15ee15fc34d81958332205a0a8c061011a030c064886105ea098ca4e87c10b221a6c32686cb06661e042bb82ff03ce1272061c08d04c603240618c790c9e28842c28ca7181a1afc43087fd1945030e064808d00c2054413182ff10c220440618b9513f22f1c5f886bf0b0a0652061c2ff0c6a521440888610f8216440618195898613020a8c0c9011a01845488ad104c6271c2c28aa70d7e218457b869b0e7e43fc31a84fa819302340308699004e05440ca80c905ea098c0f381e5194a2e9c6058ca119323214350945b0b6613120f2c7030d4a1ae440e881b0ef21db43428ef10196220c52f40c9832a054480f806103ca03246528ba7181632842f186a10d7e0c8c72c40c9a03e1dfc1a7821b17e62f145f786a10191086e3528e610d724b0c10d434f8c6a1eb210dc6f51de20c8c6af41ef88c62fba0cac151203e009c0308ab7154a2a3c4e2819505ea1cdc576419582a22a9435f89c5151e2be480f81e5159e2bd42c2854128b90546013808d00c205440ca82f504c621bca4881e703de20f4352821b1cb107be3268c7e83cf595c8d68347257a096c043857c832b054403081e504e6520c31a886f032a1d0c0f386a528ce21fa0cac2730d32205440f92e128b62e8a0a8c195004e023403082ff02a20bd41318619069e0d9ca3a81ef04360c0a0f7c6bd0d7e36845c893cf03dd0d9eb2b8347047e3cf43e5946709450d3e17f86c70c9a1ba435c88250f2a0e341ca890104660dc44f84151832a01840a8945303ca010410d83030c6a1fba10dc54524950796131808c82a3065404680610d5e138c31a95cb04c6054430c80410436079c0f286bf2cae1eba0f2c1e51721086e17f86a524e207bc73084c30f4907be35e86bf1b2209b462140418c9e19343798d0500822f020cac08d03de2a0454989b50afe1afc1b38263032a2aca0f7c027011a018410d834f05ea098c30c846f2cae51d423a864d03de1afc29a447584362a7c5458ae70e6e2702237c347047e243479e434f869e193c308821b0d32018431a81ef0d7e398440a949b15190d3e10d8a97137211f454242738c9e1934639421b86c60dac4d941e98c9e18da046c08d004e07a45c48bf918b62c04656814b1ada0be446f41e9811a009ca54810703d2329c1398b3e83d301840468027020e0c2c17f838b03d2595c31a8347293a258a046c2af011a086c10ec2d71ad62fe462d8b01195a052c392421b811a0abc0308107043a086c17a949d0f8224a417d834f181a288464d81b908de321c34e800d0b4248fa237c06105ea))))) (q (q (q (ReplayFast.packedGroup 6 0x48fc87f84c310a5029e02087c100c2017c0a280a7018603546568ca7193630345d48ca30b660c4c354869b0c9a15cc0868c8709be203c86187390f9e0ed40d9836481ab035400b810f051a316c5fc8b011aba35ac69c8d671de21aa426f85b3060a1dba087c0d5051a05143e0810f016a49340ff822d036e065c17f81bb0c9a06f462a962917e906f632682ff0b664a1c3f887e706c61d448018b948377313c1728bf0832f2a4455383630e31043e146866506ca1ef43fe816681ab18643e08051032e0d94039869b037a1e5c2b989128187018402f80a700821f04131876906ca005c0618cad194e2ea455c8b3f190e09b432882fb0d3a205c3a7828a81871da41318145061606f40b9816705fe030c06a869d1b3e2f5429582bf2a91035617f836511ea20ac40b822d0eda1bb41008675013e196432d88c50522570c09b40c385fe19445958b151de20b9c80140a780821f0402f806101aa1e7c0538ca7193630345d48c79194616cc35483130d36043464384df0185043684e810e814f0354020879f0f82017c03094a3021a0794053879f1a2a34e46b383bb03cd029e14682ff043a029c1b18c2b18aa313c1dd81f8814f0a3410e9045119a06ec1b88c2b014e31520f2c28d03d22bda086c1e5294618643cf87c1028a4b8c19b83b5021a079e4168d6b112e359a086d4a30f82043417f81ef03ce0d8c6158c55189e07e626192f526c5079ea5187c103cd07be34d8d9f17e235849e7826d1b1d079e822923f119a130c7758d0e821b2bec553810d15ed07961b2830b294618643cf87c1037a06bc17f8d9f247e16b447a41af95222a9c57b81af14fd074645d81190d3a19ec5ea8adf1a6607e467940d58082098c1b288bb06161f04a5180d5195a329c5d48ab918f20d5459f40d580c2017c0a2826300820354a5187c111760d940de817302ce06e40c8869d105604643b6865b026f04dc62c416798aa2fd46998167170506f662d8bf916020b5c6b58b8929ee427c23d41b98b760d9445d94a30f82064434e88f510560464116909721fe1964912863d08920a44462938f013e137ca8b855e832330dc5ea8b65106a0dc491e417395222a9c56f8a7f02cf0dc434e927481ab17dc030404180c2017c0a2802700824b0406a86ad0b82199c0a885eb0c2618f41288167033218842ca82a908564d6a0b3c5c1283a05862e2847281ab018402f80270082064406a8619032e059c63f864d02c10356030805f004e01040c88619032e06e406a87ad1a4a0c0c2a287a881ab06e4030805f004e01040c88619032e051406a924d045a05cc10182ff103a208c41287df0dda1e5433c8395097a0d8c9ad83b50a8a175461841738a8a2b5ca338ad881ab06e4030805f004e01040c88619032e0514960830b2796082c0de808f0166180439580f90c0a190446386590cd21b5422482cb01de03547b0817303a20794a3d859f1ee50746ad782028373018402f80270082064430c8197028a1b1c0dc81d1016a49340ff822d036e1c0c2a2871918690746030805f004e01040c88619028a4b04185820b011e02cc300872b01f2181432088c70cd21b5424082cb0eb23d820dcc6c70c9a1ba435c881b104a1db43ca81b9249a08b41ca82ff0a8a2b5a0dcc6510c9a22941778b111de22de20cbc1452582552c0288007041606f404785570166180407c86410902120c324419180c2017c0a280412582009c13185bb0ed212442e284490bf61ae440e88230ec21f243a780d5292a0584328885105f624c414586590c7a0a4415d849704da188a0b0c545190903562fd86b9104a1e5440e876101aa1b24362955b1a4a4e0c17e8d1881ab17ec01380d5079605843d685c91cb105862fd86b9103a1f243b082ff03e610a432c863d05221ffc49186bd201e209c72c40d58bf61ae440d876d10461d3c40e87c9128e25442c1895b05f2403c1458d4904da2f7a048ca75201e29da020c0270082011e35685c10cce05440b086128083017c0308091008e0354020816798fe1514a338c8081ab03543f7950d06060d8c34283c10d4a06e417f92710a8a212a023c145213a4b8c2fd804710de524c02086b9103a1f7c72c8499066e0ed40c88813087101060b380410e1a302c1918ca0808f186406a909d0bf6009c0a286b9103a20943bc8795008e1b24ab5850f298d011e971909d028a065c19b80470d7e103a023c3b50de2074417f92710852196414f804707a61d4a0e8ca9f10262a820cbc6b9103a1a6418581970ff61af435f895f1539065e1b183690ce5035636386c10d8a059c020821b03dd024602f802704c6065ca86809110de0354190830281ab040c26d84c88123017c01382630616065ca8693cb03a202440f2832106061af435f87ad164254dc62180d517210796423891d0605024601386c70d82040c26e85790d4a02441b88c290cae2ca20e8d50d0bf6083c253832103a1065e1318944826f2fdc7788d688107513c8cb405f80be31140308197068e020c44981e7026e0a34a69801701f6079432e862483cb1f4c46e8365114e079412ec18f195504de0308893068e507495e813683cf018404188930d5a017c0cb834703ce534c46780fb04e61894a9e830b0e920974606862b157109ce201862684bb239446e421d986e58a45ea41e780c2020c449834729a604de14a80fb041a) (ReplayFast.packedGroup 6 0x3e3c7618f6f0aca057428594c48073005c1a383170a9e094402993ad111a16ec01c851d06521a5a01cc017068e0c5c2a78053275a0944446803900e601b4092808480e7005c1a3831700a601cc1cc80858da20d6a039c23f002e0d1c18b854f00a64eb42ed869f04a20c2c05e8291030204c43bb8073117607ac1b688c111d61f142a982ff046a35fa039c8070d7220743b087c307ee1ecc204406195de1af42ff403984a2014c482861f0792003a00bc061010a051400b80730b264a1401c91e508aa13ac35780a704a6051c1849563016608ec247940509ad029e00b803900e60bd40308593250a479422c912709d61abc1098158811b0c2c6e7867680e7018400b80730d5a06540a292c1011a0544053408d811a005c03986ad027210341e5828d004e52a41b288e70a561ee42bd87fb16ba03543c7810f195504e6030801702720652039c0610072005c03980b52a9e183c0ca90a904b60984163834d006a1164ad48569077e4162039c061002e065404681612bb6009c039869b06ca239c48582290af61e5a0b0c061002e04e60a292c10072097c09c84d10aa2072c1ea954d052904e60308039002e175c888813924a6553209cc265028a4b0410f813906a2084c36784590ad1056612991d6826f054c07d408d8072018400b845d04220fb42b688d90c1e072c12882130c0201161869302807300e400b91e50382005c03080390b264a1404284eb0d5e051412989090a2a44440d180e280730184042801700720234022813702b21ab40a281512582029e130831f014d056601383cb2ace23dc473898904960d8c353413780c2005c0428039026e05460a292c10062072c312954d027104de03080850072005c0a292c100d3096c13080a4808b098c01cc045011a00e403440d1851a559c894898880d3009cab3828d114e0d9447394bf085e2624365879502b100e6022808d002e018404281452582097c06880272ace0d9401c80272ace52fc02f802706ca239c295869d02e620ac40b876d0fd21bb44a68069026d0346132873480d301a40b34045802e018404281450472016c0c292c1011a03443ae828d29ae030c02285c1122a0544a108621086606b411681612ace23dc35f88f51311058619084a7006e1c14383410d84ea544207fc567075901160a28619196e00ccb309157008a0c5c0d5820081a3018400b80d100b7072c02d40d180c2005c0428145258208e40c294d70186533c10940c38cd619a407740a784b609841a840a581fe1b4c068409f925e26b2046c0612bb6005a042c061068e029400b80fb0d5e164c1f5928502fa1c5203bcbd51a7234cc03b8d3680bf2e243ec8b86808f22ec41a8d391a66011c17d826d1b123634a6892a680a3528c6ae8d03011a349a023c8352a0634e2020c04119e2195c5b140418ca2193c5a6401780c2017c0a28041014e1ab40618047010a02d49268051070e07fc1168017006204b40db81dd0d2e17043e9874128de1d540b0809f1312005c14687c105fe0874a5683630fa1027e0cb8ab8810b011c030805f014e1ab406180410f8219941b28085051a043400b88a70ff620ac3c790ff013e056412e417398b62fe4189877c82b30d9406a818f021f05645fb40d5831e316204fca91154e2ae453f937915fd02160a292c12cae552c3ea86210416023c059916d063e52e2023c0a7018601043cf94a3010a027c02380d5195a326c63c8ca3190e32ac261844b077611dc98093bc81ab528c06a882d1ace1dec47140d58f3e0bfc06a836310f230ac61b8c4f09864bd49de40d585fe0a34a5187c1021e528c14687c10ff61e3c10e839502e603546154173851a0874b1388cd06e2241a04fc28d0f822c045538ab915a22b7c57b836307760f2c88381990a7d021604f804100c2017c05380c329461e7c0a2909d25c612dc19b83b5019605840428c0d1752328c18985f482c31f0462d8bf91aba20b46b38d6d1a9e0c4c34d85b529dd0216a5187c102c2043c34d8d531a16351c0428d6482c30d8c43c8c2b1892021461f410f85fe043c4189044821f1c7491f84c31a25032e5808ad115de2b940428afe813f010406194a30f3e1f041b2809f051a0434453825d0082030c3e080a729460d943cf809f051a205c3fc810d105643fc42988f110ea1fec3c780cb11ea035418983710f1a1df2086c0c3014e1ab42e0866702a217ac0cc86130c420ff41bc40cb95222a9c1e58a7f26f2066457f409f80820d94030805f014e030ca51879f0f82427404f8c0d1752328c649831303621aac270409f80c2017c84e804106ca029c06194a30f3e1f040a2810d03621ee434d8817105623d43b287f921fe08b4429820103f623c404f81b725f2032c595410d835e2c02061c0a700821f0403085f701865074131801706ca0434a54810f195a2ae46438c6b167e1a742639502821f018402f8041014e17dc061941d028a098c08694a9002e1f04295869d11ea08b41038200821b018402f814501864b04053941d0b7205440b085ea818701842fb80412946030c6568ab9190e1a741318c790986193c3e083652a062cfa061c26300820d9445d8061294617dc3e080c316020b5c69c8b890d3a51f2061c04100c2017ca5185f70f8205140b982ff0185035634e8c4918b2137c2d1904081870d9445d94a30f8206440dc869d1056)) (q (ReplayFast.packedGroup 6 0x19600b800900da0304013826304c2096c4218317068e1ab448280cb00ca03cc65b82b911da047c84183fd080200d409c860b0d2a05ac2ce853d06a62d740398fd91ff616240454139a3b204b436a835a823f009c30680d58cb20042032c26104b624140c9850304b60984482819304c61ab409e87a2807f0acc16282c306ae39bc493803f00ca047c51086fd200a3702065c017001201b4060802704c6020c18b83470a7a03541ed82b911da0d4c5ae93670b6a1f7484b87f300e651b43184011857214f4476835316ba0044039c0730896032a054c0a926cd03ce48291732cc20e9412240d584c61884130825b120a064c09e40a78e8a35b48388d6480db002400b88430072082c019809504a24eb402685eb00da1882026c04d292d01b635685c10d2e113c27a4039802e210c35685b904be1a5c08786670bd606a42394009807201b40a68009002e153c150802707b614f409882630026014429082b904de18ea03bc9c715720dac211406d802e0024131826100da062405380272b26532c03b898905e6599c02885210b660eec3f880cb86d628f2053c2630542489c0518db106fe075c36a80310c7e119406d830f0171004e57f80131602196c57d40a1adc218fa036c0170012098c12d803904c224140c9806d040a01de013853d2996564c06580850a42173c83787dd0e8a0dac3f48a6713f25544530406d84c2098c1509227014650641bf806d10724ed40d6406d8592479c29381ac809b22241bd400fa9ee0e3c11989e0801300e400b830b0012153c0a6804d052257fc007804100ea0c540364075944231e46538cad175224fc59f406d86da22ec29e84311b26365436590310ea22e0c8018b1480a3349c03b8cf280830db445d853d14fe2b7c4e38aef15a201ec34e86bd10a9003e2a795ff052201340a4813b029a0c2c4828027054e00d41cb8051062a4eb40208f6f1f1e003c6e7806d059e0e8483d84370bca3edc79e8fbd060e3b0a020c1890b9a17ec18581870c3e176c20980d50bf61a6435c881d1046207c3b0874f00ea20044ad86bd0ff601042bc853702722daa03ac69905fe22c43ff8f8b1c6e0a3c80280f326a6193c20840518bf60a4405340098616005c9e59459001201d412f80511112422c5aa80272832075c29e94cb006211a4050808508620db408e829102430d641b78d9f208902160138ca7010a32b2050c30b0a7e29fc4e38ad100f6221a03ac009002e51649e5830b041601d429e8091012a0a4408e92532dbe0d6a04ac35f1b620dea048c30b14fe271c568807b014238f203ac75d061617ec43e879d0d7a36840d08b6f0e9a3252030cd911b420a246b7405d80ba11040034051802e01d40048189012201842dd85dd04be0994a2c93cb0616241404a8697074e014429182910239025618580170d9a1b44ae1835b0522506408e40918bf602541b786d52b8648941488449012101d600485bb0bba005c12f826506520f44ac286970c52148c34f82910da251649e5830b06b60d740db80750a7a04744614075899e0c2c34c86b9103a208c3b0874f0dda01d480581210efe1ae4411874f103a1d84267830b024220044ad86bd1cb215e409c8b6b0a722d2209cc657203a3432090c2ff03e61ffc4aa8fa3051e107435940758c2201d208ec8bb023a288463c8ca717522cfc050849a823b04745c48bf91ad60be41368f6c823b0db417f8ebd1b423db46cf90310a162c5204ad45906920d6c1ac81b728320a44053809501ab24d434c86b9103a207c3b0842108122cd41f78b2e812b029c18586b910461d3c04a880112b61af472c80410a6e33dc32b8b6a812b1ae4411874f103a1f243b082ff03e603543ff8ebd1cee38f47ca828f124602543e6811d05b60c74079858d0ab5029e0538aaf0a6e2ab2053c6b9097620743b087ff045d002600b86190bae097c0048697014e043e44490252115029e00b89050c32099412f85d700121a5c0c9945927960c2c053836f07021b5481295c3244a0a4422495130482024403081031442329c0f08ba882070db40808b8914ce052c17c8e1e820322ec17f838d0f1e1e4c3b086ed0ffe0cc2048c5fb0d72024401b85fb0d7220943ca94f711a5029e00b89050c32099412f85d700121a5c0c9818906b60d640db91e105221b8432c80a711760db403081011926326c643800d8b120032080c1011a722e2468a90331ab904060e886bd0d0e247a053c037204217ec35c881d0ec21ffc46940758e62040c1bb85a50ff61af45588ac90ab229da028d2532a1e0d6a004c619002e176c18b80390d2625040c486d106b60d640db829100122d54013836d2996018415c805f00a2162c039844b05f224dc6794009852250640db86cf03121a7c30f88d9054a112429880a700120db41ed806100ea2e245338d151aba052c090407586da06b421d80751cd2321a03ac3db1176062417f865500ea10244f040758ebe1d9c84b880d0abe19e42618d0280131ae440e88230ec21f243a780910012035401b4009923601d464c80090ab901d634c893312b61af42af80750f9903560f987ff12461f342af409190461bb440e87c90f6a1d844a8837708a21ffc04840a783560b6421f408599562ea4080807398f232ac2258c9a8073005c1a383170302153c9e5803904c60a8416186192776009c29e94cb1b46) (q (ReplayFast.packedGroup 6 0xe600b8009120a087c2dd869704ca097c05286cf2899007e2188cad002710c408340098012005c045825b04c2004c05a9555058e007c1ac92fb06fe472200fc0b504b60984aaa82c7003e2664482916304d632da009c0090152002400b80390116012c12d8261108626644828317068e028c65b80130d5a01441af83590392494c1bf8035063e0ff4309866d009901468b1860100a201bc0e482cb03462192028c6ad006a0c7c1fe86130cda1442009c0270fa6004c02880850a4202ccb3383bb0ef6344c32d93b08167173c3ee87e90e5e1e2415c95510cbd01de14880768147096c13089050ea5012e12d801704c2241491382090146072436d803501f24c7c025408b8072005c004808b029e0392045c017062e0d1c00482bd0072210c482830b01de022c07295630166015caea82ca81cb0af413386050daa0412045c017001200e410582bd0066210c04584f52cc2035430c8cb701fa039400b835906be00cc105890504ce03e412982770c8503f601993ad01cb012403640d58b82199c2f59073284101b630c806c811700cc105890501164eb40f1408b80ae53aa01cc0170012098c12f8843133224141858039057a16ec04580ef01aa187c27980e481df0dfc152917881cb16ec13289050c3e13442a885dd2aaa0b441f086d5244903561e6826b090a42ac22b80ee8073002401c80a982a6051407d4039802e00241318843057a022c01c83592b86148c8d286db263d022e2dd86ad0cce06a40ef4039802e2414004825f04ca098c01c80a91312005c0048263120a097c1328317068e00e405483cb22c60a4415e85bb196e1e24045836f020220a41b48270808f0da421888bb10ba1a740238bd48153002400b8263120a097c13280390152005c0048263120a097c1328039006d02a62fd86b9103a1d84148826311a61ffc810408b933224141ad82d124a6117c026c2cb0a1a03ba01cc8e904fd003609d81490069002600b800d0a9e57fc00489050072022c356804d01821bdc14d807300a6180407d813b042a0c7c18691d5263e170c30980a90c4102de0588230811700e400b800d0a9e0a440048905009a1bdc150802706e601de39787890572196c03b404d8072005c006854f01160944026408bac8a005a01cc017001a0024131854f04a222343ad831500a6241407d82d3078e0c42006c00d0d5a005c18b83470012241401c80c104c6009c045835f1b62409434b846b13120d7c0db83cb051a0d641b780c10fa65274a6580b1208a1d141b58a5b14a2295c68e93668117098412d8263120a0a44162873d011502a636a942b06b61234245830d039e09aa045c989051a03043e9949d29961ab41e580b1011602a41ad86e101fa5574170859c81530dbc82280a790d60dac44e40398d5a005c4218039012a082c0198251009a1704333869703be01c427a40a1804e21ac0998a4a8117196403bc2b9015223b2032caff064e271c55c8af706d6191c3f8400d802e00341318065011601dc1af83591b62075c81280310da2056203bc28d004e527430c8291058602dc03b83cb014e329c65680a11955029ea4e80a7016213e473b40b185fe1bf41b587aa814f3e6c17f878880ef009ca4e94cb076a029c058807681432ea40508ca28197032440282ff0cea107c32d8a6081931f7c1ce936714b502de3228c8681631cbc3c488ed0cbe028632d81648117003400b826104b6241439e4065802e002400682630c32098418b8347030e24141509227014636c406581b728320dbc1bf90250b62171c045806501920f2c050828d293a11b41da946f016e104c3a5878f01620b2406a82f7194e400c5d440b18162120c061863e81ab0acc16482f705160a3c1c6839310421b0c363836b0296381c28589f88193005c00682a11b62489c8128500816f1f7c3e485d31a8e448c6a94065811618642808065076a028665b826b0879022eaf780a080cb17ec35c881d0fbe174c1ee400d802e019400680950c3200cc9d68057009201b68ab8cb6801b01941858017062e0d1c004825f28ea022c0139497299622241b694a9036e01b465b800d016e17741e5843102421a4490283572126232a05bc36d04be525c0db800d299652a40369419021e51d4132830b0bae03540648697016e0aac1ac836f0dba0392006c00d167d039621890450d3a367469385891a3d02de06c80b681932bfc5808afb0cb60322065cdb101961e2a06ac4cd08764fa40d6400d995a324c64d8c870ca20032064c0d514fd022e00485bb0116177430f8017062e03241a340d59602271c0728ab8819316ec13280d50d2e032481291e1070236c4370851900290326482835f06b60a941c0826b023e00c409e922508ae57bc0648224823f097c4348213027213da06ac5bb120a1a4c06582a501aa047c018816b04d604f491284572bde0324077413dadc204e606480c2823f50642dd85dd0426075c22d8219076610cc0d640d58b76032c1528317120a0d6c06a83810db60694135870924490356349890506b604bc36d84f70425032e1ac86db0c79022e004806500db0f3465b4065802e0c5c1a38009120a1da404a8251275a0f640da400980ca014c00b800900da1bdc03986ad04c6153caff80c1004e2414045813b042a0c7c8ea80d50c25022e00b806500da002437b80fb00e72414130814308fd) (ReplayFast.packedGroup 6 0x400486af002e241414e800f002a0984006825523aa14a4aae82270dae0d6a00ac017001e1f94000829d054200241a38027293a098c161801500e6124c4674015847e18647c78065016e3cf2007c01700020a849658027293a532c00080170542009c162826104c60a6c14e80090d5e2414007865d073600d434a816f0eaa04bc310800706ae595c8d480150b320504025811108ce123c30b83b71fb9012e0d68047a82e169a00ac6950d5e058c370400f802e000413182a1004e1f4c16182c504c20c5c14e95ff00121abc4828837006a0194276953b0b62003c0d2852e801f13b430c8e6f124e003c3fa932b0e3e14ba007c5d10fe21f9c0f68751144229844fc86fd2005000600486af002e2414000835f008e13ac0e985ab002e0024357804709d61a5c000835f03a60054013835906de48ec007890504ca0bc2023c01700de00041ac837f1b620d7c00486af120a153c04a9419204a09942e286610bae1764023803d83ae00c4a0c86af007a1b9c0408140808f127c256852c802b005c000835906fe0d7c03780090d5e2414043801509d6074c17a93270d2e035407c85b10b7651fc0a496610b1e516417a9453061618643ae804706da024449280610fe1011ea2985df0cfa0c0c81b80611afa369c27c8ad6802b24140208094800300243578017002a0d5c00084eb0b2615c434b8639255d000600a9089002a000436f95ff00de002400b8905054e021c0068041008e170488a4047802e002404382a7120a00541bf8001028201bc35780410416099c186807f00321864223844323ee42040d640198c3e0062020c5bb0b89000600a90892bfe002400b8905054e00042e086670d06099488a4001802e002404382a7002a01bc357890500021a5427782df0292099430c830d00920064223844307fe4a6c11281150359006600380190b51000600b8905001201bc3578047002a595c1ab836f061657fc14886970a5a16c42dd863902de067c8be81a50c3203e402b804f091a1d74025804102060002025d4750bbe19f418190370d7a01845734019a39a1bfa00ac0090d5e005c00a84eb0b26530c3704015802e0d6c18580090d5e57fc14889052832017caae859923c2089c0eb837b0d2e4ac400e86610b76175c2ec9425004e005400c804b293a516408e405f802e0d6ca0c806f00121abc37082ed2126530c8128219240a002400b953b0d5e2414153805f05bd01be00486af002e2414026835f068e0c5c029854f024a0e6427285aa809b00243578017068e011e482831700a6094412a93ad0d2e16ac2dd84b8807f0fec294403da04a50642964039900e11e2004c017001200e49b681cd211a09d436b856a8073002400b8905008e096c130834d00720e44018944d0dae0c0201cc017001200e401e8047007e01bc0268cb680df2414130825b069a2324037837f0da209ac09a815880df0c041df87da80cb2bfc35d8064807f005c01f8317007200f40268905008e0984004825b069a01bc0f8839080df009c1e580231312148415c80a716b9014652d87f5194635941b5808a807f0d1c18a8039007a013400b8905008e0984004825b069a32dc02886ad072203cc01881d3025e0c0438f81a5004e0c541af82c500020dbc40c8413068e061c1e58023108602c4037803f097a41cc21f4001944231e46438ca307760002037c0270796020c011828d016201bc35d88ed01420214064836b100a19e4533406f94ca503c70f4051862a0d1c01c803d004e01341e58023002e18644c480b100a20dbc1bf806f10724ed481e881880df009c29089890106008c1468da1057202840658788807f0b14161803f1c7a03d479c4051804e01dc1ac404d808e002400b890500a201340df83c524850146023825b007a009c01c801700a20c5c84c8073047e186479e8899013d0146004804d862a48ea023c03d004e00e4023805106de003e011828d079e0db4037800f0099014600b8009007a00e402380511192082c0c28359240a4eb4192805f80a6017a045c6bb2251011e01c8017008e0022042c28d208a262203acb5d057101be1e7836d14b6328c1de8d64801f0db45ae92bf19561e3c007405f809206b2028c3470c11011ea3f840d275a014201ec0390012005c01e922703a60984023403d8012005c482805f007a15b41ac81d3054e029402b804f2605017e00b80090072082c023804900de514c421807506da0f2c042829106b20dbc04585c100bd022e3ae830b051a18644c4806108624112042c009002e00e4037820b008e014c18b807507960db43ae830b068e0124019966111920614a2c8843010a035407f835b035a0dbc11680d10f12004c0808d7b1b3213e464340858616514c30c811d05e501d601c875d001201bca29842107ba06844054047802e2414b1780f9008d01bea3f840d0d9a181202fc6ad24c246ba023c3590c82027436d92608073002400b890504c6099401c908b03a6084c0238459078e0052026caff15be271c55c86bb11e5011e1318039004e002400b908b24a624140e98213297e0134025830b04ca097c39a80bd108601d410f82f10d2e011c028c6d106b1011e013804b00be0c2ca428291240a011c259832505da1aeca078670809b098c1858265017a0db4ab78131062a05343e288c1047e07ac21882351e5d012e57f86bb0bfd)))) (q (q (ReplayFast.packedGroup 6 0x24000801521664ddc8fd85930d6203a40ec805300c209840858695062e1be4197852f00690186031850480a71284141817922761be200ac02d25720024000930d04ae0a0406f80d905c6005404c80b8802b0004004930d04ae00548b6803182aa48aa00ac00100124c342de83f3002900b6030800900021ac418c806b0566014c18a825b04c60cf41a08619070605e4257930d00de54842e583b1005a47541d380712612001c12691c90daa373c20c803080e3138c15a8443087a04440a0406fa59e03e2035c06100120004358830b00a60c5419e8341070605e4257930d09c60a648c985ab0672175c2ec80d301c2434c26a866f1b9e10942238abf1f85019608d811680c30184000826104c60024358861900ca47541d386b701121b8a032c63504b6098401cc027006a00e40854063abb21254031811680c30abc01e80090616018430c86350e661414a3a95d9092a12fc08b812705fa16cc6d087f080c30004004806b00c2456c032406b81c6449c25a4065800200f400480612c8e1e8400087b700c3128401c828280bf1a6425f887b024d00f6915800880731ac437c817903b20e141a1402781a6037c187965a802b00242718001004e4c32004c0010d62002400a890507c608ac1be94b12a7e0d0c13d83f301f500661358444802b03ec00480010286005400c822b062a096c1cf857d04fa4b3a00cc009002a098c0a180010d62006418a839f06c24aac0748092802b00240aa80010d62005401c803d00be1a5418a83f880bf13fca4f87750c3500f60008009007208ac00a86b100be1a5427284fd00c200f413d8315075100f615783f30eee00f2030c6950cce58b481c82a928420a8c298825880bf00e400a8001055e00240aa81430d621a5c1c885c125b61c6c01ec0650f6d00e600a8001001205543589193003318640aa80010d62139c27e80172612006200bc01722ad0056000823f0012050c358803d007208aca8585b909ca005418a821307520374002817f00f2213c422885f1082215c4518848807b5874ac68722807300240aa814300021ac401c888b07cd00e6004814300021ac401c869709ce0c541098581075100e6000800902aa050c35885bb0b7e16f4178886901ce034c3db90d309aa21341e8843e802b591c109400980020024a5780fb002a01c407b4029805200b427a401581f600e41318009002a00f4b1693bb04b6098427284e908fe311438d8507076a017c430906f11fd017e37283f7084e14ec83886a3277d00e607d830b0012005401e962d00be515415784e509d2076c11f9459007201840359485017e0a4c46b80cf0d3623e2035c0650afe09e202fc0fb002a099405e84e509d2076c273823f001200f4b16830b0426219c3db80f70072018413c861505f2122201ec01500be098c07d825b04c2000435884e709d2064c43480e701a6098400086b10c3200f426a8f790f45017e02f80fa80cb1b942a68b5d06e9017e00a84e509ce017c00086b10c3203dc03383b500c9019e8ab802f809200ba032c75d10fa0abc03287c104d1019615786e5115641c41fb40618f8653a202fc0fb245e03da028c2dd1a6d013634a83a9019a0a02025d173116d011e1c2817706850106358817f04d60e0c1a1403f9066218201ec0010d6218640178443003100c611f890d1e563cb485d90f7052d00be0448017a1a6036c0888016804f176428140179a2e10f2004c00904a2098404d8015032603ea00ac50101f5002600086b100120f8c1be94b12a7e0d0c26c800f8b821c3c1114009aa7a40e400086b100121a54128928b212203a40334009a0721ac4b04869725620d0c468863923c615ba000c017120a00243578001001e0514888801506be0d640e4837f004e098412d82cd09da4754297803f22fa02b40a04027802e00541ac8001057a009c34a86d50c79009e00b890500120004007814522220af40208087002a0d641bf835f03921abc34b82530b1e03e41868027009e00ba00ac0090002003c00b9111028a1abc4828251002a098416282cd006213b4017852e802b000400b8009001e44448b18251028a1abc4828015057a1a5427684ef00820b7c18686010092009c017d17d0401009e0d6823b05960504aa396350031005688881450d5e241434b9163057a16ec300820104760504b1b400f8012005c00086af120a4b2c0a787e5068e003c12d862504aa14ba007c0170002003c965835f03ee0d1c0a9813f00121abc48285ab0d2a083415e830b2c56186497795d8801f01340008017120a002435792cb029e0a7412a809723aa04fc814400180121abc00b89050002003c2758593002a0d7c0e9802f004e12a429491d50d69009e130825b004d00be48283472a720c5c29991d50669005600b80090d5e003c2c984eb0002241414e801504c2009c29491d50019009e357890501e201ac01a40158d2e0d1c18b87e520c5003e00b80090d5e00040078db106be409434b85b10a9e0c5c1a381d700620074017835906fe4c9c131836f28320acc2848905069200540138837293a532c3e9833b0c42001cb2b83e5051a01443f8886b07723dc47bf8ecf1d02092416a91210eae4394ad28f4b035609040234015802e003c2a78317068e0d7c0008db100121abc812869706b20dfca0c8905018200f429681ad028220e40848782801f) (q (ReplayFast.packedGroup 6 0xcc9d682670056078a00fc0010012003c9ef86b1003e534c01283ed0ada094430081cb008900969ef86b1004a493405a808f03fe070c09682430d2e53d408981150d1e509a012d4d30d62082c04780af009e45b430286d501860d0c11095f4803f000400493df003e009c0128069039657d41ea4037800200249ef86b100ce32da012c0010012003c00f80292a1a096c130861927be534c00b86950b62171c07c966129be45dc01880250f3e1f0401b87f10f3500de0ee88630c5a4b9c12181f5022a119402c8c2b06c631e2012c1dd0c321e64319862d004a233a018d1832be6080200bc00100124f7c358810b009632dc00b802f07e900a612d826100124b8c39e401f80120004007861927be1ac4019820b003e4b04206810d2cc2071c2b0806d2616118407c84170a2a00961218023822a111a00fc0010012003c00ac20b00270434047804f01ad003e9ef86b104ca098c12f85bb001e031c34b813f02560d0c096838522ed004600f807a801b311400684bf024e045c68882fd004900361908064801300043588009068a0034482837d29620c5c22694af067a074c1278149046e4ae2006c00100120d1400a800d02e2197400883a325760014af1401180120054006800102e205d413d83450022060c133401180020054004800d02e20d14a85800505824aecaf1400d802a0004004800d00224c1c12d8261029a04ec3d38236802300043588009002a00340088345002600c40a4916d275a0cf4b16836f0052008c38083f11402198cb26955711a500a6157802900ea23b2014c28d0f12234c01b88a124e9004e00086b1002a0034008950b0f4e087a008c2170819003600a800100121ac4009930704b6098c130814d02760cfc008800d04fa00141d682b100521efc966807c805311c4143400d80024c1c09d826104b60d14358833d0bd60e0ca9092cd063e0f0c0064011801200040099307029a098c00a825b067e04ec1a285250d621884008827d000a0eb499685ed0d2e22dc014803904d610fa01cd475188a0a349dd83cb0f1200fc21f84bd247e0bfc01b8988802300240008013260e0534130825b002a1ac400887a700710046004800100264c1c0a694750d620d1419e813b002a51941d58c45033a0e0c13186210a4a19642f485ef0be222dc014843f04d64eec00883cb0f1200fc01b82ff101100e609d831f001a4754a1040138002002400a86b1007200f4018814d02760524009916c807b00e40008015001205a4983814922da185465b4039802a002400086b1006205340a4803b0072419201dd50b232500e600a800100120d14358833d23aa00cc36a93da802716e400985dc802b000400494f300020024358801500721864859824f000a4aac89780df01da05b41868d170f7d00e600a800100120d1429286b12166097c9558265225e4ddc06f80ed02da1b8410982f10b3a13c434b4015800200241a286b1067a56241a08383006205240ce80150c3200e412d88690f7e4b3c186403980021ac41a28341033a05341858486802b00043588009068a0d04018819d02920534ac482630616005412f8869090e097c00086b10bae187c2ed8351087e034c070915b09a900560008009068a098c18586b1068200c40ce8149029a1494ac481d5067a0e0c12f928b002621a400a8dcf237a110c2d4818d0b6e161c55485af14de2b0c55f869910f500560048031029200041a286b12b12097c434814d0026098c19e838325160d040ce852503aa0dbc2eb861f0d2e10fc007802904d60052018c001260e0022016c2f106a10056a3a8c4506160abc5aa80150796014415c804305260bfc34e81190cb648fc2618d0e802b51d462282af0d321b2c1e588d3007600da009c5d9116d003eb2385f8801300040098905001252c4a57837d0d62094400a834325720ba432e800f0556098416f961900690056a5794b106fa1ac4a0c812909d6164ca1194c304c2479418d9354802700c40008009002a09ec01682610e224fcc00983150d6200e428e815707ae562a01cc27b04fa197496683f2805b000400480150062004caaf86b10b72216c132851c8027000400a803104f600240098317065e098401c876b0b2600b201cc0310002002400a827b0026098438893f304fa4b32016c27b0ed6042c1a5859b03b1004e01c803d00620054004800100264c2c2c98609065e10b2009c031007245b402b820b000a40e4157803d051a002400a81db0e6651d446784032c5a311440b86ed2bb210fc25e802d0b6e1d240098678807300f40008031002a0024a85826309d60abc81c85e1188a0b0406980dd111e08f44369475119e1f5ca0e86590f6e219c34c880910f60bfc4394031802a00040298031062a12bca3240318062098400a80090002018420180392616164c89383ae8073002400a80010062096c130865d00710186467805380120054018825b0cba00f401383f28063002400a8053004254f410580310c6a00846b1828d055e076c6229475102e1f8c37680610cb244542d885d1092a1e6a030d5d928ea311402f85b72a6a1d22029c009002a00c40af88ce80630004358885b09c600c48c9402d897e4fb409340218b82199c88a401580120004358802d002a093c95590b326ee037c07491fb0b260764029806100c60c54010819a80c700b495580df049e) (ReplayFast.packedGroup 5 0x2e000800927be1ac400b800d027e002c12d94d3012e0c3498f95a88017003418a8009029e04fc005800127be1ac48b69193067a53fc1c284eb216200648c195f303f9006600086b100160024006814f23260c5409f93df22da53fc1a0851f067a0e0c1c2801729a6003c0a98619011a00644b6400d8012005c007800127be003412d80b5249a07fc10c824301b2044c15892fa801b0004004800b001e4f7c35880330416056400680fb09d600fc07480eb070a166c091400d84161ac4206808f009e45b400680e901d600ba006d57d22ed002e004801700024f7c8ad800b027e008a005c0170012000413186b10bee003c9ef802d005200c48bb812d0252072c34b85d70bb2091c0fa800b0c5a57643b98651001900a607492ab005100b60048001062e005c8ad825f04ca003c9ef86b109a2128410982f1005a187c98f86970a26132c01b92ab06564ddc07482b6806f132c358804101d200be1c2866f0686158cafa40298d62011a00fd3df01f5005e000800927be007c01486b1005e096c18a800f29a6005c04b84f1116a0d842cb8092802f00240148153005e096c00f80010d62015418a814f0c324f7ca698097002e475434a836103ba00dc0ad8043027e20ec0fe8115034e017201bc5e50f7d00be00f80090052054c00086b100aa053c30c800f27be00dc3e3950d007900a601c825b04c2000400f8619001e00249ef94d3005e155484a8029002d00be004800127be534c01c825b04c2007c30c86b1006a0c348ea931f008a479401787be808b002400093df29a600e412d86b1061a098401a91d5003e18640478043a3061efa01fd0b122ed00f61b288ae80730004358801f001e00cc0ac8695041600249ef810d00264c2c0e3840d00625984036401f800200249ef801f027e534c011c31504be098c35884a10b560e7c062802280170c2c008818b135624e44ac89af001626b200fc0090002098c12f86b104ca4f7c086801f038604b40948697004e00f401c80ba807b1ac410082430073036495583430dae418a013c00100124f7c2fb80fa8047024c026401f80264b04016400f800200249ef86b1001e24141be94b1133252bc1f182a70392021c18684a105a2025c30c8601009208049738243003e02ac205401fa5ce090c0118416801f0004004800f27be1ac400f813f029e0c5401394d30072096c05a8625061a236a01cc6b122da1814015c6d50679009e004801f029e054c09f8001001e18643588055005600dc0138068806f00043588033232613ac01b402b8056009c015825b0012007c0a78153027e0004007861901f2005a015c0010012003c00f814f027e))) (q (ReplayFast.packedGroup 4 0x4f7c3588263249a07fc12d82190486036400d81132a9e04b497d80252ddd0036004800100161ac4007865d00220034142809704f6128418a802b2229003600780110016000432e8009000e4f7c358831709420034275930b23ca164c1f5831b293e163c18490632ac60cb412186e1022a0052006c6b1011e00fc027838502f60032007c00100124f7c358800f001200049ef8137000200249ef86b105d6009c105808f007e013c1c2800da2da0d0a003c00100124f7ca6980010012002c00680132146098c32e93df04c2096c01a839b09de05e4ac5875520e6022400384cf0d19004e004801325c61e9a009c00100124f7c07d800d04b6098400481530e790036004800d00b6004c004800b00020c6c98591e50b26053c98991fb20c60cb418b400f801e03ea009c0010d620024006801f001f17dc206400d800200249ef94d3001e0034008c00100161ac400e84ef00750036000800b001e1974004800d2a1a4f7c0098285012e09ec00c875d051a005c0109115188a19643fd88052bb2017c00886750e91006632e82128027004c004401786420d9200ac5ef23b20172007c0010012007c006c1530bee0052005c00100124f7c358800f001624141be94b1133252bc1f181c925720944250833d061a0af418a8261006a475430c80310f7d) (q (ReplayFast.packedGroup 2 0xdf4a58899907be52bc0e4800304c20a74168831f073647541d383e904c600143df86210be610fca1184ab0b39000ea5881c907be0df448282bd020a0eb411182ad0962577400181c50869001e000800927be534c004800700160004358800d001e04fc12d8097061a0ab4ad4400f800e002400680b50002) (ReplayFast.packedGroup 0 0x86b100124f7c0058007120a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37410 : (runProg 6 (evenMask 217) (s37410,get4 s37410 0) p37410).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1.H2 := by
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
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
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
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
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
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3958 := (m.poolC true [52] [2, 4] 0 1 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4481 := (m.poolC true [35, 44] [2] 0 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4553 := (m.poolC true [41, 42] [2] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 51] [60] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6127 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 51] [60] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 23] [57] 0 0 (by decide))
  have Z6307 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6331 := (m.poolC false [15, 39] [60] 0 0 (by decide))
  have Z6341 := (m.poolC false [15, 51] [57] 0 0 (by decide))
  have Z6347 := (m.poolC false [15, 54] [60] 0 0 (by decide))
  have Z6405 := (m.poolC false [18, 23] [57] 0 0 (by decide))
  have Z6407 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6429 := (m.poolC false [18, 39] [57] 0 0 (by decide))
  have Z6441 := (m.poolC false [18, 51] [57] 0 0 (by decide))
  have Z6443 := (m.poolC false [18, 51] [60] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6503 := (m.poolC false [23, 33] [60] 0 0 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6521 := (m.poolC false [23, 46] [57] 0 0 (by decide))
  have Z6525 := (m.poolC false [23, 51] [57] 0 0 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6561 := (m.poolC false [27, 51] [57] 0 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6623 := (m.poolC false [33, 51] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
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
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h28 h44 h48 h52 h64 h82 h84 h89 h90 h94 h108 h127 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u18 := (R u82 Z864 82)
  have u26 := (R u90 Z1288 90)
  have u112 := (R u48 Z2454 48)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have u63 := (R u127 Z3211 127)
  have u124 := (R u128 (R u127 (R u126 Z3291 126) 127) 128)
  have u120 := (R u128 (R u127 (R u126 Z3292 126) 127) 128)
  have u96 := (R u128 (R u127 (R u126 Z3294 126) 127) 128)
  have good : Claims4 f s37410 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3824,(R Z7848 u52 52),(R u1 Z4 1)⟩,⟨(R (R Z704 u94 94) u110 110),Z4969,(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨Z1797,(R Z5512 u96 96),Z1797,Z1797⟩,⟨Z2656,Z6909,Z2656,Z2656⟩⟩,⟨⟨Z185,(R (R Z4178 u84 84) u120 120),Z185,Z185⟩,⟨(R Z966 u84 84),(R (R Z5089 u84 84) u96 96),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1954,(R Z5612 u96 96),Z1954,Z1954⟩,⟨(R u57 Z2939 57),(R Z7150 u52 52),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4702 u124 124),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1203,(R (R (R Z5190 u84 84) u120 120) u124 124),Z1203,Z1203⟩,⟨(R (R (R Z2185 u108 108) u110 110) u122 122),(R Z5729 u120 120),(R (R (R Z2185 u108 108) u110 110) u122 122),(R (R (R Z2185 u108 108) u110 110) u122 122)⟩,⟨Z3373,Z7336,Z3373,Z3373⟩⟩,⟨⟨Z543,Z4853,Z543,Z543⟩,⟨(R u127 Z1595 127),(R Z5304 u120 120),(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨(R u62 Z2365 62),Z6307,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3596,Z7668,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3861,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u71 Z742 71),(R (R Z4989 u96 96) u124 124),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u44 Z1829 44),Z5533,(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R (R (R Z2718 u84 84) u120 120) u124 124),Z6938,(R (R (R Z2718 u84 84) u120 120) u124 124),(R (R (R Z2718 u84 84) u120 120) u124 124)⟩⟩,⟨⟨Z267,(R Z4372 u96 96),Z267,Z267⟩,⟨Z1058,(R Z5110 u84 84),Z1058,Z1058⟩,⟨(R u7 Z1995 7),(R (R Z5640 u96 96) u120 120),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z3020 57),Z7197,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u1 Z398 1),Z4746,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1362 u28 28),Z5227,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2232,Z5762,Z2232,Z2232⟩,⟨Z3428,Z7382,Z3428,Z3428⟩⟩,⟨⟨Z577,Z4879,Z577,Z577⟩,⟨(R u65 Z1689 65),(R Z5437 u96 96),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u48 (R u44 Z2459 44) 48),(R Z6527 u52 52),(R u48 (R u44 Z2459 44) 48),(R u48 (R u44 Z2459 44) 48)⟩,⟨Z3644,Z7715,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3976,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z808 u96 96) u112 112),Z5013,(R (R Z808 u96 96) u112 112),(R (R Z808 u96 96) u112 112)⟩,⟨Z1867,Z5560,Z1867,Z1867⟩,⟨(R (R Z2770 u118 118) u125 125),(R Z7007 u52 52),(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4504 u120 120),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z1102 u18 18),(R Z5134 u84 84),(R Z1102 u18 18),(R Z1102 u18 18)⟩,⟨Z2042,(R Z5669 u120 120),Z2042,Z2042⟩,⟨(R u62 Z3181 62),(R Z7250 u28 28),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨Z473,Z4803,Z473,Z473⟩,⟨(R Z1391 u89 89),Z5250,(R Z1391 u89 89),(R Z1391 u89 89)⟩,⟨(R u44 Z2252 44),(R Z5794 u124 124),(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨Z3501,(R Z7459 u52 52),Z3501,Z3501⟩⟩,⟨⟨Z625,(R Z4915 u84 84),Z625,Z625⟩,⟨Z1740,Z5458,Z1740,Z1740⟩,⟨(R u121 Z2544 121),Z6768,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3696,(R Z7767 u28 28),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4038 u120 120),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u90 (R u82 Z907 82) 90),(R Z5049 u124 124),(R u90 (R u82 Z907 82) 90),(R u90 (R u82 Z907 82) 90)⟩,⟨Z1911,(R Z5590 u96 96),Z1911,Z1911⟩,⟨(R Z2849 u63 63),Z7070,(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4578 u120 120),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u71 Z1158 71),(R Z5159 u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u57 Z2095 57),(R Z5696 u124 124),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u127 (R Z3263 u125 125) 127),Z7286,(R u127 (R Z3263 u125 125) 127),(R u127 (R Z3263 u125 125) 127)⟩⟩,⟨⟨Z514,(R Z4829 u96 96),Z514,Z514⟩,⟨(R (R Z1499 u89 89) u125 125),Z5273,(R (R Z1499 u89 89) u125 125),(R (R Z1499 u89 89) u125 125)⟩,⟨Z2332,(R Z5855 u124 124),Z2332,Z2332⟩,⟨Z3528,(R Z7486 u52 52),Z3528,Z3528⟩⟩,⟨⟨Z653,(R Z4935 u124 124),Z653,Z653⟩,⟨Z1760,(R Z5479 u124 124),Z1760,Z1760⟩,⟨Z2629,Z6884,Z2629,Z2629⟩,⟨Z3778,(R Z7817 u52 52),Z3778,Z3778⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3829,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u7 Z713 7),Z4975,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1813,(R Z5517 u96 96),Z1813,Z1813⟩,⟨Z2660,Z6916,Z2660,Z2660⟩⟩,⟨⟨(R Z191 u84 84),Z4206,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z976,(R Z5093 u84 84),Z976,Z976⟩,⟨(R Z1973 u118 118),(R Z5617 u96 96),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u57 Z2943 57),Z7164,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4716 u124 124),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R Z1229 u84 84) u96 96),Z5211,(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨Z2189,(R Z5740 u120 120),Z2189,Z2189⟩,⟨Z3385,Z7346,Z3385,Z3385⟩⟩,⟨⟨Z547,Z4859,Z547,Z547⟩,⟨Z1608,(R (R Z5310 u120 120) u124 124),Z1608,Z1608⟩,⟨(R u48 Z2402 48),Z6405,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3611,(R Z7680 u52 52),Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3868,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u71 Z749 71),Z4996,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1845,(R Z5539 u120 120),Z1845,Z1845⟩,⟨Z2735,Z6943,Z2735,Z2735⟩⟩,⟨⟨Z271,(R Z4428 u96 96),Z271,Z271⟩,⟨Z1070,(R (R Z5115 u84 84) u96 96),Z1070,Z1070⟩,⟨(R u71 Z2010 71),(R (R Z5647 u96 96) u120 120),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z3033 57),Z7216,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4759 u84 84),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1366 u28 28),(R Z5232 u120 120),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R Z2236 u108 108),Z5774,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3445,Z7391,Z3445,Z3445⟩⟩,⟨⟨Z586,(R Z4892 u124 124),Z586,Z586⟩,⟨(R u65 Z1698 65),(R (R Z5441 u96 96) u124 124),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u48 (R u44 Z2467 44) 48),Z6713,(R u48 (R u44 Z2467 44) 48),(R u48 (R u44 Z2467 44) 48)⟩,⟨Z3651,(R Z7725 u52 52),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3996,(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨(R u1 Z823 1),(R Z5018 u120 120),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1871,(R Z5564 u124 124),Z1871,Z1871⟩,⟨(R u62 Z2780 62),Z7028,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4542 u120 120),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R (R Z1126 u94 94) u118 118),(R Z5140 u84 84),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨Z2053,Z5675,Z2053,Z2053⟩,⟨(R u62 Z3193 62),Z7264,(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨(R u90 Z480 90),Z4808,(R u90 Z480 90),(R u90 Z480 90)⟩,⟨Z1447,(R Z5255 u120 120),Z1447,Z1447⟩,⟨(R u48 (R u44 Z2259 44) 48),(R Z5808 u120 120),(R u48 (R u44 Z2259 44) 48),(R u48 (R u44 Z2259 44) 48)⟩,⟨Z3508,Z7465,Z3508,Z3508⟩⟩,⟨⟨Z631,Z4922,Z631,Z631⟩,⟨Z1746,Z5464,Z1746,Z1746⟩,⟨(R u121 Z2551 121),Z6807,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3735,(R Z7780 u52 52),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4080,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z917,(R Z5058 u84 84),Z917,Z917⟩,⟨Z1922,(R (R Z5595 u96 96) u120 120),Z1922,Z1922⟩,⟨(R u127 Z2865 127),Z7079,(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨(R u71 Z330 71),Z4602,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1167 71),(R Z5167 u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2119 121),(R (R Z5705 u120 120) u124 124),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3328,Z7294,Z3328,Z3328⟩⟩,⟨⟨Z519,(R (R Z4836 u96 96) u124 124),Z519,Z519⟩,⟨(R u62 Z1515 62),Z5281,(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z5864 u124 124),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3545,Z7581,Z3545,Z3545⟩⟩,⟨⟨Z663,Z4955,Z663,Z663⟩,⟨Z1764,(R Z5486 u124 124),Z1764,Z1764⟩,⟨Z2640,Z6889,Z2640,Z2640⟩,⟨Z3784,Z7822,Z3784,Z3784⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3835,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u7 Z720 7),(R Z4980 u96 96),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1817,Z5522,Z1817,Z1817⟩,⟨Z2664,Z6925,Z2664,Z2664⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4244 u120 120),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1023,(R (R Z5100 u84 84) u124 124),Z1023,Z1023⟩,⟨Z1977,(R (R Z5622 u96 96) u120 120),Z1977,Z1977⟩,⟨(R u121 Z2955 121),Z7179,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z367 71),Z4736,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R (R Z1234 u84 84) u96 96) u120 120),Z5216,(R (R (R Z1234 u84 84) u96 96) u120 120),(R (R (R Z1234 u84 84) u96 96) u120 120)⟩,⟨(R u44 Z2198 44),(R Z5747 u120 120),(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨Z3412,(R (R Z7360 u28 28) u52 52),Z3412,Z3412⟩⟩,⟨⟨(R u44 Z553 44),Z4864,(R u44 Z553 44),(R u44 Z553 44)⟩,⟨(R Z1630 u64 64),Z5423,(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨Z2438,(R Z6443 u52 52),Z2438,Z2438⟩,⟨Z3616,(R Z7696 u28 28),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3876,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u48 Z771 48),Z5002,(R u48 Z771 48),(R u48 Z771 48)⟩,⟨Z1851,Z5545,Z1851,Z1851⟩,⟨Z2744,(R Z6969 u52 52),Z2744,Z2744⟩⟩,⟨⟨Z289,(R Z4456 u96 96),Z289,Z289⟩,⟨Z1075,(R (R Z5119 u84 84) u96 96),Z1075,Z1075⟩,⟨(R u71 Z2018 71),Z5654,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u127 (R u121 Z3057 121) 127),Z7237,(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩,⟨⟨Z440,Z4774,Z440,Z440⟩,⟨Z1376,(R Z5237 u96 96),Z1376,Z1376⟩,⟨(R Z2240 u108 108),Z5779,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3452,Z7435,Z3452,Z3452⟩⟩,⟨⟨(R Z596 u108 108),(R Z4904 u84 84),(R Z596 u108 108),(R Z596 u108 108)⟩,⟨(R u65 Z1704 65),Z5446,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2507,(R Z6729 u52 52),Z2507,Z2507⟩,⟨Z3670,(R Z7740 u28 28),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4010,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u82 (R u65 Z843 65) 82),(R Z5027 u124 124),(R u82 (R u65 Z843 65) 82),(R u82 (R u65 Z843 65) 82)⟩,⟨Z1895,Z5577,Z1895,Z1895⟩,⟨(R u62 Z2787 62),Z7038,(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨(R u7 Z317 7),Z4554,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1137 7),(R (R Z5146 u84 84) u124 124),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2078 u112 112),Z5681,(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨(R u128 (R u127 Z3244 127) 128),Z7271,(R u128 (R u127 Z3244 127) 128),(R u128 (R u127 Z3244 127) 128)⟩⟩,⟨⟨Z484,Z4816,Z484,Z484⟩,⟨Z1469,Z5262,Z1469,Z1469⟩,⟨Z2295,Z5824,Z2295,Z2295⟩,⟨Z3515,(R Z7472 u52 52),Z3515,Z3515⟩⟩,⟨⟨Z641,Z4926,Z641,Z641⟩,⟨Z1752,Z5469,Z1752,Z1752⟩,⟨(R (R Z2582 u18 18) u52 52),Z6857,(R (R Z2582 u18 18) u52 52),(R (R Z2582 u18 18) u52 52)⟩,⟨Z3741,(R Z7794 u52 52),Z3741,Z3741⟩⟩⟩,⟨⟨⟨Z158,(R Z4122 u84 84),Z158,Z158⟩,⟨Z938,(R Z5062 u84 84),Z938,Z938⟩,⟨Z1928,(R Z5600 u96 96),Z1928,Z1928⟩,⟨Z2888,(R Z7116 u52 52),Z2888,Z2888⟩⟩,⟨⟨Z334,(R Z4616 u124 124),Z334,Z334⟩,⟨(R u71 Z1174 71),(R Z5178 u84 84),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2126 121),(R Z5714 u120 120),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3341,Z7299,Z3341,Z3341⟩⟩,⟨⟨Z525,Z4841,Z525,Z525⟩,⟨Z1554,Z5287,Z1554,Z1554⟩,⟨(R Z2347 u125 125),Z6029,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3575,(R Z7610 u52 52),Z3575,Z3575⟩⟩,⟨⟨Z676,Z4960,Z676,Z676⟩,⟨Z1787,(R Z5497 u124 124),Z1787,Z1787⟩,⟨Z2645,Z6893,Z2645,Z2645⟩,⟨Z3792,Z7831,Z3792,Z3792⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3854,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u71 Z733 71),(R Z4985 u96 96),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1822,Z5527,Z1822,Z1822⟩,⟨(R (R (R Z2714 u84 84) u120 120) u124 124),Z6931,(R (R (R Z2714 u84 84) u120 120) u124 124),(R (R (R Z2714 u84 84) u120 120) u124 124)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4330,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1049,(R Z5105 u84 84),Z1049,Z1049⟩,⟨(R u7 Z1987 7),(R (R Z5629 u96 96) u120 120),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7192 u28 28),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z386,Z4741,Z386,Z386⟩,⟨Z1341,Z5223,Z1341,Z1341⟩,⟨Z2209,Z5755,Z2209,Z2209⟩,⟨Z3422,Z7376,Z3422,Z3422⟩⟩,⟨⟨(R u44 Z561 44),Z4870,(R u44 Z561 44),(R u44 Z561 44)⟩,⟨(R u1 Z1663 1),(R Z5432 u96 96),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u127 Z2444 127),Z6503,(R u127 Z2444 127),(R u127 Z2444 127)⟩,⟨Z3632,Z7707,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3881,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z785,Z5008,Z785,Z785⟩,⟨Z1860,Z5551,Z1860,Z1860⟩,⟨Z2764,Z6983,Z2764,Z2764⟩⟩,⟨⟨Z295,Z4483,Z295,Z295⟩,⟨Z1080,(R (R (R Z5125 u84 84) u96 96) u124 124),Z1080,Z1080⟩,⟨(R u71 Z2023 71),Z5664,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),Z7243,(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨Z467,(R Z4782 u124 124),Z467,Z467⟩,⟨Z1386,(R Z5242 u96 96),Z1386,Z1386⟩,⟨(R u48 (R u44 Z2247 44) 48),(R (R Z5786 u120 120) u124 124),(R u48 (R u44 Z2247 44) 48),(R u48 (R u44 Z2247 44) 48)⟩,⟨Z3471,(R Z7442 u52 52),Z3471,Z3471⟩⟩,⟨⟨Z609,(R Z4910 u84 84),Z609,Z609⟩,⟨Z1726,(R Z5452 u124 124),Z1726,Z1726⟩,⟨(R u121 Z2535 121),Z6749,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3677,(R Z7753 u28 28),Z3677,Z3677⟩⟩⟩,⟨⟨⟨Z88,Z4026,Z88,Z88⟩,⟨(R u65 Z856 65),Z5043,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1902,(R Z5582 u124 124),Z1902,Z1902⟩,⟨Z2825,Z7056,Z2825,Z2825⟩⟩,⟨⟨(R u71 Z321 71),Z4566,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1145 7),(R Z5152 u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R Z2082 u112 112) u120 120),(R Z5685 u124 124),(R (R Z2082 u112 112) u120 120),(R (R Z2082 u112 112) u120 120)⟩,⟨(R u127 Z3254 127),(R Z7281 u52 52),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z493,(R Z4824 u124 124),Z493,Z493⟩,⟨(R (R (R Z1495 u89 89) u94 94) u125 125),(R Z5266 u124 124),(R (R (R Z1495 u89 89) u94 94) u125 125),(R (R (R Z1495 u89 89) u94 94) u125 125)⟩,⟨Z2316,(R Z5832 u120 120),Z2316,Z2316⟩,⟨Z3522,Z7478,Z3522,Z3522⟩⟩,⟨⟨Z649,Z4931,Z649,Z649⟩,⟨Z1756,Z5475,Z1756,Z1756⟩,⟨(R u82 Z2596 82),Z6869,(R u82 Z2596 82),(R u82 Z2596 82)⟩,⟨Z3762,(R Z7806 u52 52),Z3762,Z3762⟩⟩⟩,⟨⟨⟨Z163,(R Z4154 u84 84),Z163,Z163⟩,⟨Z956,(R Z5067 u84 84),Z956,Z956⟩,⟨Z1948,(R (R Z5606 u96 96) u124 124),Z1948,Z1948⟩,⟨(R (R Z2904 u52 52) u64 64),Z7140,(R (R Z2904 u52 52) u64 64),(R (R Z2904 u52 52) u64 64)⟩⟩,⟨⟨(R u7 Z338 7),Z4678,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1193,(R (R Z5184 u84 84) u120 120),Z1193,Z1193⟩,⟨(R u44 Z2151 44),(R Z5723 u124 124),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z3355,(R Z7305 u52 52),Z3355,Z3355⟩⟩,⟨⟨Z535,(R Z4847 u124 124),Z535,Z535⟩,⟨(R Z1579 u63 63),Z5298,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R u62 Z2358 62),(R Z6095 u52 52),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3591,Z7638,Z3591,Z3591⟩⟩,⟨⟨(R Z699 u94 94),(R Z4964 u124 124),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1791,(R (R Z5506 u120 120) u124 124),Z1791,Z1791⟩,⟨Z2649,Z6898,Z2649,Z2649⟩,⟨Z3806,Z7836,Z3806,Z3806⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3825,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z705,Z4970,Z705,Z705⟩,⟨Z1799,(R Z5513 u96 96),Z1799,Z1799⟩,⟨Z2657,Z6911,Z2657,Z2657⟩⟩,⟨⟨(R Z188 u84 84),(R (R Z4182 u84 84) u124 124),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R Z967 u84 84),(R Z5090 u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1957,(R Z5613 u96 96),Z1957,Z1957⟩,⟨(R u57 Z2940 57),Z7153,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4710 u120 120),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1205,Z5208,Z1205,Z1205⟩,⟨(R (R Z2186 u108 108) u122 122),(R Z5730 u124 124),(R (R Z2186 u108 108) u122 122),(R (R Z2186 u108 108) u122 122)⟩,⟨Z3375,Z7338,Z3375,Z3375⟩⟩,⟨⟨Z544,Z4855,Z544,Z544⟩,⟨(R u127 Z1597 127),(R Z5305 u124 124),(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨(R u62 Z2367 62),Z6331,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3606,(R Z7671 u52 52),Z3606,Z3606⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3862,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u71 Z745 71),Z4992,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1831,Z5534,Z1831,Z1831⟩,⟨Z2719,Z6939,Z2719,Z2719⟩⟩,⟨⟨Z268,Z4408,Z268,Z268⟩,⟨Z1062,(R Z5111 u84 84),Z1062,Z1062⟩,⟨(R u7 Z1996 7),(R (R Z5641 u96 96) u124 124),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z3021 57),Z7199,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u65 Z415 65),Z4747,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1363 u28 28),Z5229,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2233,Z5764,Z2233,Z2233⟩,⟨Z3430,Z7383,Z3430,Z3430⟩⟩,⟨⟨Z578,(R Z4881 u124 124),Z578,Z578⟩,⟨(R u65 Z1692 65),(R Z5438 u96 96),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u48 (R u44 Z2461 44) 48),(R (R Z6561 u28 28) u52 52),(R u48 (R u44 Z2461 44) 48),(R u48 (R u44 Z2461 44) 48)⟩,⟨Z3645,(R Z7716 u52 52),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z3978 u84 84),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z809 u96 96) u112 112),Z5015,(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,⟨(R Z1868 u108 108),Z5561,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R Z2771 u125 125),Z7017,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4506 u124 124),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u82 Z1103 82),(R (R Z5135 u84 84) u120 120),(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨(R u48 Z2044 48),(R Z5670 u124 124),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u62 Z3183 62),(R (R Z7255 u28 28) u52 52),(R u62 Z3183 62),(R u62 Z3183 62)⟩⟩,⟨⟨(R u90 Z476 90),Z4804,(R u90 Z476 90),(R u90 Z476 90)⟩,⟨(R Z1393 u89 89),Z5252,(R Z1393 u89 89),(R Z1393 u89 89)⟩,⟨(R u48 (R u44 Z2253 44) 48),Z5802,(R u48 (R u44 Z2253 44) 48),(R u48 (R u44 Z2253 44) 48)⟩,⟨Z3503,Z7461,Z3503,Z3503⟩⟩,⟨⟨Z626,(R Z4917 u84 84),Z626,Z626⟩,⟨Z1741,Z5460,Z1741,Z1741⟩,⟨(R u121 Z2547 121),Z6782,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3712,(R (R Z7768 u28 28) u52 52),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4042 u124 124),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u90 (R u82 Z908 82) 90),(R Z5051 u120 120),(R u90 (R u82 Z908 82) 90),(R u90 (R u82 Z908 82) 90)⟩,⟨Z1914,(R Z5592 u96 96),Z1914,Z1914⟩,⟨(R Z2850 u63 63),Z7071,(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4582 u124 124),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u71 Z1161 71),(R (R Z5162 u84 84) u120 120),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 Z2112 121),(R Z5700 u124 124),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3318,(R Z7290 u52 52),Z3318,Z3318⟩⟩,⟨⟨Z515,(R Z4830 u96 96),Z515,Z515⟩,⟨(R u62 Z1504 62),(R Z5274 u120 120),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨Z2334,(R Z5857 u120 120),Z2334,Z2334⟩,⟨Z3530,Z7487,Z3530,Z3530⟩⟩,⟨⟨Z654,Z4952,Z654,Z654⟩,⟨Z1761,Z5482,Z1761,Z1761⟩,⟨Z2632,Z6885,Z2632,Z2632⟩,⟨Z3780,Z7818,Z3780,Z3780⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3830,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u7 Z714 7),(R Z4976 u120 120),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1814,(R (R Z5518 u96 96) u120 120),Z1814,Z1814⟩,⟨Z2661,Z6919,Z2661,Z2661⟩⟩,⟨⟨(R Z192 u84 84),Z4212,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R (R (R Z992 u18 18) u28 28) u52 52),(R Z5096 u84 84),(R (R (R Z992 u18 18) u28 28) u52 52),(R (R (R Z992 u18 18) u28 28) u52 52)⟩,⟨(R (R Z1974 u110 110) u118 118),(R Z5619 u96 96),(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨(R u57 Z2945 57),(R Z7165 u52 52),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4722 u120 120) u124 124),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R (R Z1230 u84 84) u96 96) u120 120),Z5212,(R (R (R Z1230 u84 84) u96 96) u120 120),(R (R (R Z1230 u84 84) u96 96) u120 120)⟩,⟨(R u44 Z2193 44),(R Z5741 u124 124),(R u44 Z2193 44),(R u44 Z2193 44)⟩,⟨Z3386,Z7348,Z3386,Z3386⟩⟩,⟨⟨Z548,Z4860,Z548,Z548⟩,⟨Z1614,(R Z5418 u96 96),Z1614,Z1614⟩,⟨(R u48 Z2408 48),Z6407,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3613,(R Z7689 u28 28),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3873,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u71 Z751 71),Z4997,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1847,(R Z5540 u124 124),Z1847,Z1847⟩,⟨Z2738,(R Z6944 u52 52),Z2738,Z2738⟩⟩,⟨⟨Z286,(R Z4430 u96 96),Z286,Z286⟩,⟨Z1072,(R (R Z5116 u84 84) u96 96),Z1072,Z1072⟩,⟨(R u71 Z2012 71),(R (R Z5648 u96 96) u124 124),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z3034 57),Z7227,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4766 u84 84) u124 124),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1372,(R Z5233 u124 124),Z1372,Z1372⟩,⟨(R Z2237 u108 108),Z5775,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3446,(R Z7421 u52 52),Z3446,Z3446⟩⟩,⟨⟨Z589,(R Z4896 u124 124),Z589,Z589⟩,⟨(R u65 Z1700 65),Z5443,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u48 Z2469 48),Z6723,(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3661,Z7726,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4002,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u1 Z825 1),(R Z5019 u124 124),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1879,Z5573,Z1879,Z1879⟩,⟨(R u62 Z2781 62),(R Z7029 u52 52),(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4546 u124 124),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1129,(R Z5142 u84 84),Z1129,Z1129⟩,⟨Z2057,Z5676,Z2057,Z2057⟩,⟨(R (R u62 Z3194 62) u64 64),Z7266,(R (R u62 Z3194 62) u64 64),(R (R u62 Z3194 62) u64 64)⟩⟩,⟨⟨Z481,Z4809,Z481,Z481⟩,⟨Z1455,(R Z5256 u124 124),Z1455,Z1455⟩,⟨(R u48 (R u44 Z2260 44) 48),(R Z5809 u124 124),(R u48 (R u44 Z2260 44) 48),(R u48 (R u44 Z2260 44) 48)⟩,⟨Z3509,(R Z7466 u52 52),Z3509,Z3509⟩⟩,⟨⟨Z632,Z4923,Z632,Z632⟩,⟨Z1749,Z5465,Z1749,Z1749⟩,⟨Z2556,(R Z6827 u52 52),Z2556,Z2556⟩,⟨Z3737,Z7781,Z3737,Z3737⟩⟩⟩,⟨⟨⟨Z141,Z4108,Z141,Z141⟩,⟨Z924,(R Z5059 u84 84),Z924,Z924⟩,⟨Z1923,(R (R Z5596 u96 96) u124 124),Z1923,Z1923⟩,⟨(R u127 Z2866 127),(R Z7080 u52 52),(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨(R u71 Z331 71),Z4606,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u71 Z1169 71),(R Z5168 u84 84),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2121 121),Z5709,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3333,Z7295,Z3333,Z3333⟩⟩,⟨⟨Z520,Z4838,Z520,Z520⟩,⟨(R u62 Z1516 62),(R Z5282 u120 120),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R (R Z2344 u110 110) u125 125),(R (R Z5866 u120 120) u124 124),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3550,Z7583,Z3550,Z3550⟩⟩,⟨⟨Z667,Z4956,Z667,Z667⟩,⟨Z1765,Z5494,Z1765,Z1765⟩,⟨Z2642,Z6890,Z2642,Z2642⟩,⟨Z3786,Z7824,Z3786,Z3786⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3837,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u7 Z722 7),(R Z4981 u96 96),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1818,Z5523,Z1818,Z1818⟩,⟨Z2665,Z6926,Z2665,Z2665⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4246 u124 124),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1032,(R (R Z5102 u84 84) u96 96),Z1032,Z1032⟩,⟨(R u7 Z1981 7),(R (R Z5623 u96 96) u124 124),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2956 121),(R Z7186 u52 52),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4738 u96 96),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u57 Z1248 57),(R Z5219 u120 120),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2200,(R Z5748 u124 124),Z2200,Z2200⟩,⟨Z3413,Z7365,Z3413,Z3413⟩⟩,⟨⟨(R u44 Z555 44),(R Z4865 u120 120),(R u44 Z555 44),(R u44 Z555 44)⟩,⟨(R (R Z1631 u28 28) u64 64),Z5426,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R u127 Z2439 127),(R Z6493 u28 28),(R u127 Z2439 127),(R u127 Z2439 127)⟩,⟨Z3617,Z7700,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3877,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u48 Z774 48),Z5003,(R u48 Z774 48),(R u48 Z774 48)⟩,⟨Z1854,Z5547,Z1854,Z1854⟩,⟨Z2757,Z6975,Z2757,Z2757⟩⟩,⟨⟨Z291,(R (R Z4462 u96 96) u124 124),Z291,Z291⟩,⟨Z1076,(R (R Z5121 u84 84) u96 96),Z1076,Z1076⟩,⟨(R u71 Z2019 71),Z5655,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z3058 121),(R Z7238 u28 28),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R Z461 u26 26),Z4775,(R Z461 u26 26),(R Z461 u26 26)⟩,⟨Z1377,(R Z5238 u96 96),Z1377,Z1377⟩,⟨Z2241,(R Z5781 u124 124),Z2241,Z2241⟩,⟨Z3456,Z7436,Z3456,Z3456⟩⟩,⟨⟨(R Z597 u108 108),(R Z4907 u84 84),(R Z597 u108 108),(R Z597 u108 108)⟩,⟨Z1706,Z5448,Z1706,Z1706⟩,⟨(R u57 Z2509 57),Z6733,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3671,(R (R Z7746 u28 28) u52 52),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z4012,(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨(R u82 (R u65 Z847 65) 82),Z5032,(R u82 (R u65 Z847 65) 82),(R u82 (R u65 Z847 65) 82)⟩,⟨Z1897,(R Z5578 u120 120),Z1897,Z1897⟩,⟨(R u62 Z2789 62),Z7042,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u71 Z318 71),Z4555,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1139 7),(R Z5148 u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2079 u120 120),Z5682,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u128 (R u127 Z3245 127) 128),(R Z7276 u52 52),(R u128 (R u127 Z3245 127) 128),(R u128 (R u127 Z3245 127) 128)⟩⟩,⟨⟨(R u90 Z485 90),Z4817,(R u90 Z485 90),(R u90 Z485 90)⟩,⟨Z1470,Z5263,Z1470,Z1470⟩,⟨Z2304,(R Z5826 u124 124),Z2304,Z2304⟩,⟨Z3517,Z7473,Z3517,Z3517⟩⟩,⟨⟨Z644,Z4927,Z644,Z644⟩,⟨Z1753,(R Z5470 u120 120),Z1753,Z1753⟩,⟨(R (R Z2584 u18 18) u52 52),Z6858,(R (R Z2584 u18 18) u52 52),(R (R Z2584 u18 18) u52 52)⟩,⟨Z3754,Z7798,Z3754,Z3754⟩⟩⟩,⟨⟨⟨Z160,(R Z4124 u84 84),Z160,Z160⟩,⟨Z940,(R Z5063 u84 84),Z940,Z940⟩,⟨Z1931,(R Z5602 u96 96),Z1931,Z1931⟩,⟨(R (R Z2899 u52 52) u64 64),Z7121,(R (R Z2899 u52 52) u64 64),(R (R Z2899 u52 52) u64 64)⟩⟩,⟨⟨(R u7 Z335 7),Z4626,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1175 71),(R Z5179 u84 84),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 Z2128 121),(R Z5715 u124 124),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3351,Z7300,Z3351,Z3351⟩⟩,⟨⟨Z526,Z4843,Z526,Z526⟩,⟨Z1559,Z5288,Z1559,Z1559⟩,⟨(R u62 (R u48 Z2351 48) 62),Z6031,(R u62 (R u48 Z2351 48) 62),(R u62 (R u48 Z2351 48) 62)⟩,⟨Z3577,(R Z7633 u28 28),Z3577,Z3577⟩⟩,⟨⟨Z678,Z4961,Z678,Z678⟩,⟨Z1788,(R Z5500 u120 120),Z1788,Z1788⟩,⟨Z2646,Z6894,Z2646,Z2646⟩,⟨Z3801,(R Z7832 u52 52),Z3801,Z3801⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3858,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u71 Z736 71),(R Z4986 u96 96),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u44 Z1823 44),(R Z5529 u120 120),(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R (R Z2715 u84 84) u120 120),Z6933,(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4332,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1051,(R Z5106 u84 84),Z1051,Z1051⟩,⟨(R u7 Z1990 7),(R (R Z5630 u96 96) u124 124),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7193,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z387,Z4742,Z387,Z387⟩,⟨Z1352,Z5224,Z1352,Z1352⟩,⟨Z2226,Z5757,Z2226,Z2226⟩,⟨Z3424,Z7377,Z3424,Z3424⟩⟩,⟨⟨(R u44 Z564 44),Z4872,(R u44 Z564 44),(R u44 Z564 44)⟩,⟨(R u1 Z1666 1),(R Z5433 u96 96),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u127 Z2446 127),Z6513,(R u127 Z2446 127),(R u127 Z2446 127)⟩,⟨Z3633,(R Z7710 u52 52),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z3903 u84 84),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z795,(R Z5009 u120 120),Z795,Z795⟩,⟨Z1863,Z5553,Z1863,Z1863⟩,⟨(R (R Z2766 u118 118) u125 125),Z6986,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨Z296,Z4490,Z296,Z296⟩,⟨(R Z1098 u18 18),(R Z5128 u84 84),(R Z1098 u18 18),(R Z1098 u18 18)⟩,⟨Z2024,Z5666,Z2024,Z2024⟩,⟨(R u62 (R u57 Z3129 57) 62),Z7245,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u90 Z469 90),(R Z4800 u96 96),(R u90 Z469 90),(R u90 Z469 90)⟩,⟨Z1387,(R Z5243 u96 96),Z1387,Z1387⟩,⟨(R u48 (R u44 Z2248 44) 48),Z5790,(R u48 (R u44 Z2248 44) 48),(R u48 (R u44 Z2248 44) 48)⟩,⟨Z3472,Z7443,Z3472,Z3472⟩⟩,⟨⟨Z615,(R Z4911 u84 84),Z615,Z615⟩,⟨Z1729,Z5454,Z1729,Z1729⟩,⟨(R u121 Z2538 121),Z6753,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3689,(R (R Z7757 u28 28) u52 52),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4030,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u90 (R u82 Z895 82) 90),(R Z5045 u124 124),(R u90 (R u82 Z895 82) 90),(R u90 (R u82 Z895 82) 90)⟩,⟨Z1903,(R (R Z5584 u120 120) u124 124),Z1903,Z1903⟩,⟨Z2826,Z7060,Z2826,Z2826⟩⟩,⟨⟨(R u71 Z322 71),Z4568,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1146 7),(R Z5153 u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2083,Z5693,Z2083,Z2083⟩,⟨(R u127 Z3255 127),Z7282,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z499,(R Z4826 u96 96),Z499,Z499⟩,⟨(R (R (R Z1496 u89 89) u94 94) u125 125),Z5268,(R (R (R Z1496 u89 89) u94 94) u125 125),(R (R (R Z1496 u89 89) u94 94) u125 125)⟩,⟨Z2318,(R Z5833 u124 124),Z2318,Z2318⟩,⟨Z3524,Z7480,Z3524,Z3524⟩⟩,⟨⟨Z650,Z4932,Z650,Z650⟩,⟨Z1757,Z5476,Z1757,Z1757⟩,⟨(R u82 Z2602 82),(R Z6872 u52 52),(R u82 Z2602 82),(R u82 Z2602 82)⟩,⟨Z3763,Z7809,Z3763,Z3763⟩⟩⟩,⟨⟨⟨Z164,(R Z4166 u84 84),Z164,Z164⟩,⟨Z958,(R Z5069 u84 84),Z958,Z958⟩,⟨Z1949,(R Z5608 u96 96),Z1949,Z1949⟩,⟨(R u57 Z2935 57),(R Z7143 u52 52),(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4682 u120 120),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1195,(R (R Z5185 u84 84) u124 124),Z1195,Z1195⟩,⟨Z2161,Z5726,Z2161,Z2161⟩,⟨Z3357,Z7306,Z3357,Z3357⟩⟩,⟨⟨Z538,Z4849,Z538,Z538⟩,⟨Z1591,Z5299,Z1591,Z1591⟩,⟨(R u62 (R u48 Z2360 48) 62),Z6127,(R u62 (R u48 Z2360 48) 62),(R u62 (R u48 Z2360 48) 62)⟩,⟨Z3593,(R (R Z7650 u28 28) u52 52),Z3593,Z3593⟩⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R Z4966 u96 96),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨Z1793,(R Z5509 u96 96),Z1793,Z1793⟩,⟨Z2651,(R Z6899 u52 52),Z2651,Z2651⟩,⟨Z3818,(R Z7840 u52 52),Z3818,Z3818⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3827,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u7 Z707 7),Z4971,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1805,(R Z5515 u96 96),Z1805,Z1805⟩,⟨Z2658,Z6912,Z2658,Z2658⟩⟩,⟨⟨Z189,(R (R Z4184 u84 84) u124 124),Z189,Z189⟩,⟨(R Z968 u84 84),(R Z5091 u84 84),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R (R Z1971 u110 110) u118 118),(R (R Z5614 u96 96) u120 120),(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨(R u57 Z2941 57),(R Z7156 u52 52),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4712 u120 120),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1206,(R Z5209 u96 96),Z1206,Z1206⟩,⟨(R (R Z2187 u110 110) u122 122),Z5738,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨Z3382,Z7340,Z3382,Z3382⟩⟩,⟨⟨Z545,(R Z4856 u120 120),Z545,Z545⟩,⟨(R u127 Z1598 127),(R Z5307 u120 120),(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨(R u62 Z2368 62),(R Z6341 u52 52),(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3609,Z7672,Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3864,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u71 Z746 71),Z4993,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u44 Z1833 44),Z5536,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨Z2729,Z6940,Z2729,Z2729⟩⟩,⟨⟨Z269,(R Z4412 u120 120),Z269,Z269⟩,⟨Z1064,(R (R Z5112 u84 84) u120 120),Z1064,Z1064⟩,⟨(R u7 Z1997 7),(R (R Z5644 u96 96) u120 120),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z3022 57),(R Z7200 u52 52),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4749 u124 124),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1364 u28 28),Z5230,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2234,(R Z5765 u120 120),Z2234,Z2234⟩,⟨Z3441,Z7389,Z3441,Z3441⟩⟩,⟨⟨Z580,Z4890,Z580,Z580⟩,⟨(R u65 Z1694 65),(R Z5439 u96 96),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u48 Z2463 48),(R (R Z6563 u28 28) u52 52),(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3647,Z7717,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3984,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z810 u96 96) u112 112),Z5016,(R (R Z810 u96 96) u112 112),(R (R Z810 u96 96) u112 112)⟩,⟨(R Z1869 u108 108),Z5562,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u62 Z2774 62),(R Z7020 u52 52),(R u62 Z2774 62),(R u62 Z2774 62)⟩⟩,⟨⟨(R u7 Z306 7),Z4524,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u82 Z1108 82),(R (R Z5136 u84 84) u124 124),(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨Z2046,Z5672,Z2046,Z2046⟩,⟨(R u62 Z3191 62),(R Z7256 u28 28),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u90 Z478 90),Z4805,(R u90 Z478 90),(R u90 Z478 90)⟩,⟨(R u90 Z1423 90),Z5253,(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨(R u48 (R u44 Z2254 44) 48),Z5803,(R u48 (R u44 Z2254 44) 48),(R u48 (R u44 Z2254 44) 48)⟩,⟨Z3505,Z7462,Z3505,Z3505⟩⟩,⟨⟨Z628,(R (R Z4918 u84 84) u120 120),Z628,Z628⟩,⟨Z1743,(R Z5461 u120 120),Z1743,Z1743⟩,⟨(R u121 Z2548 121),(R Z6783 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3713,Z7771,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4056,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u90 (R u82 Z910 82) 90),(R Z5052 u124 124),(R u90 (R u82 Z910 82) 90),(R u90 (R u82 Z910 82) 90)⟩,⟨Z1919,(R Z5593 u96 96),Z1919,Z1919⟩,⟨(R Z2851 u63 63),Z7074,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4584 u124 124),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1163 71),(R (R Z5163 u84 84) u124 124),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u121 Z2115 121),(R Z5702 u120 120),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3319,Z7291,Z3319,Z3319⟩⟩,⟨⟨Z517,(R Z4832 u96 96),Z517,Z517⟩,⟨(R u62 Z1509 62),(R Z5275 u124 124),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2336,(R Z5858 u124 124),Z2336,Z2336⟩,⟨Z3531,(R Z7488 u52 52),Z3531,Z3531⟩⟩,⟨⟨Z656,(R Z4953 u96 96),Z656,Z656⟩,⟨Z1762,Z5484,Z1762,Z1762⟩,⟨Z2633,Z6886,Z2633,Z2633⟩,⟨Z3782,Z7820,Z3782,Z3782⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3832,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u7 Z716 7),(R Z4977 u124 124),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1815,(R (R Z5519 u96 96) u124 124),Z1815,Z1815⟩,⟨Z2662,Z6920,Z2662,Z2662⟩⟩,⟨⟨Z194,Z4214,Z194,Z194⟩,⟨(R (R (R Z994 u18 18) u28 28) u52 52),(R Z5097 u84 84),(R (R (R Z994 u18 18) u28 28) u52 52),(R (R (R Z994 u18 18) u28 28) u52 52)⟩,⟨(R (R Z1975 u110 110) u118 118),(R Z5620 u96 96),(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨(R u57 Z2946 57),(R Z7172 u52 52),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4733 u84 84),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R (R Z1231 u84 84) u120 120),Z5213,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u44 Z2194 44),(R Z5744 u120 120),(R u44 Z2194 44),(R u44 Z2194 44)⟩,⟨Z3388,(R Z7351 u52 52),Z3388,Z3388⟩⟩,⟨⟨(R u44 Z550 44),Z4862,(R u44 Z550 44),(R u44 Z550 44)⟩,⟨(R (R Z1628 u28 28) u64 64),Z5421,(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨Z2412,Z6429,Z2412,Z2412⟩,⟨Z3614,(R Z7692 u28 28),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3874,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z758,(R Z4999 u120 120),Z758,Z758⟩,⟨Z1848,Z5542,Z1848,Z1848⟩,⟨Z2740,Z6945,Z2740,Z2740⟩⟩,⟨⟨Z287,(R Z4434 u96 96),Z287,Z287⟩,⟨Z1073,(R (R Z5117 u84 84) u96 96),Z1073,Z1073⟩,⟨(R u71 Z2013 71),(R (R (R Z5650 u96 96) u120 120) u124 124),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u127 (R u121 Z3055 121) 127),(R Z7228 u28 28),(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4771 u96 96),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1373,(R Z5235 u96 96),Z1373,Z1373⟩,⟨(R Z2238 u108 108),(R Z5776 u120 120),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3447,(R Z7432 u52 52),Z3447,Z3447⟩⟩,⟨⟨(R Z594 u108 108),(R Z4899 u124 124),(R Z594 u108 108),(R Z594 u108 108)⟩,⟨(R u65 Z1701 65),Z5444,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u48 (R u44 Z2472 44) 48),Z6725,(R u48 (R u44 Z2472 44) 48),(R u48 (R u44 Z2472 44) 48)⟩,⟨Z3663,(R Z7730 u52 52),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4004,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u1 Z827 1),Z5023,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1893,(R Z5574 u120 120),Z1893,Z1893⟩,⟨(R u62 Z2783 62),Z7030,(R u62 Z2783 62),(R u62 Z2783 62)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4548 u124 124),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1132 7),(R Z5144 u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2069,(R Z5677 u120 120),Z2069,Z2069⟩,⟨(R u128 (R u127 Z3242 127) 128),Z7267,(R u128 (R u127 Z3242 127) 128),(R u128 (R u127 Z3242 127) 128)⟩⟩,⟨⟨(R u90 Z482 90),(R Z4811 u124 124),(R u90 Z482 90),(R u90 Z482 90)⟩,⟨Z1461,Z5258,Z1461,Z1461⟩,⟨(R u48 (R u44 Z2261 44) 48),(R Z5812 u124 124),(R u48 (R u44 Z2261 44) 48),(R u48 (R u44 Z2261 44) 48)⟩,⟨Z3510,Z7467,Z3510,Z3510⟩⟩,⟨⟨Z635,(R Z4924 u96 96),Z635,Z635⟩,⟨Z1750,Z5467,Z1750,Z1750⟩,⟨Z2560,(R Z6837 u52 52),Z2560,Z2560⟩,⟨Z3738,(R Z7785 u52 52),Z3738,Z3738⟩⟩⟩,⟨⟨⟨Z153,(R Z4112 u120 120),Z153,Z153⟩,⟨Z926,(R (R Z5060 u84 84) u96 96),Z926,Z926⟩,⟨Z1924,(R Z5598 u96 96),Z1924,Z1924⟩,⟨(R u127 Z2868 127),Z7096,(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4610 u120 120),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1171 71),(R (R Z5169 u84 84) u120 120),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2123 121),Z5711,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3335,Z7296,Z3335,Z3335⟩⟩,⟨⟨Z522,Z4839,Z522,Z522⟩,⟨(R u62 Z1520 62),(R Z5283 u124 124),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R (R Z2345 u110 110) u125 125),(R (R Z5869 u120 120) u124 124),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3572,(R Z7586 u52 52),Z3572,Z3572⟩⟩,⟨⟨Z669,Z4957,Z669,Z669⟩,⟨Z1771,Z5495,Z1771,Z1771⟩,⟨Z2643,(R Z6891 u28 28),Z2643,Z2643⟩,⟨Z3787,(R Z7825 u52 52),Z3787,Z3787⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3840,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u7 Z723 7),(R Z4982 u96 96),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1819,Z5524,Z1819,Z1819⟩,⟨Z2695,Z6927,Z2695,Z2695⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4248 u124 124),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1044,(R Z5103 u84 84),Z1044,Z1044⟩,⟨(R u7 Z1984 7),(R Z5626 u96 96),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2961 121),Z7187,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z369 71),Z4739,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u90 (R u82 Z1328 82) 90),(R Z5220 u124 124),(R u90 (R u82 Z1328 82) 90),(R u90 (R u82 Z1328 82) 90)⟩,⟨Z2206,(R (R Z5750 u120 120) u124 124),Z2206,Z2206⟩,⟨Z3415,Z7370,Z3415,Z3415⟩⟩,⟨⟨Z557,(R Z4866 u124 124),Z557,Z557⟩,⟨(R (R Z1632 u28 28) u64 64),(R Z5429 u124 124),(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨Z2440,(R Z6495 u28 28),Z2440,Z2440⟩,⟨Z3619,(R Z7703 u52 52),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3878,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u48 Z777 48),Z5004,(R u48 Z777 48),(R u48 Z777 48)⟩,⟨Z1856,(R Z5548 u120 120),Z1856,Z1856⟩,⟨Z2758,Z6976,Z2758,Z2758⟩⟩,⟨⟨Z293,Z4478,Z293,Z293⟩,⟨Z1078,(R (R Z5122 u84 84) u96 96),Z1078,Z1078⟩,⟨(R u71 Z2021 71),(R Z5661 u124 124),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z3059 121),Z7241,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R Z464 u26 26),Z4778,(R Z464 u26 26),(R Z464 u26 26)⟩,⟨Z1384,(R Z5239 u96 96),Z1384,Z1384⟩,⟨(R u48 (R u44 Z2243 44) 48),(R Z5783 u120 120),(R u48 (R u44 Z2243 44) 48),(R u48 (R u44 Z2243 44) 48)⟩,⟨Z3458,Z7437,Z3458,Z3458⟩⟩,⟨⟨(R Z598 u108 108),(R (R Z4908 u84 84) u96 96),(R Z598 u108 108),(R Z598 u108 108)⟩,⟨Z1712,Z5450,Z1712,Z1712⟩,⟨(R u57 Z2512 57),Z6737,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3672,(R Z7749 u28 28),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4014,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u65 Z849 65),(R Z5033 u120 120),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1899,(R Z5579 u124 124),Z1899,Z1899⟩,⟨(R u62 Z2790 62),(R Z7051 u52 52),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u71 Z319 71),Z4556,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1141 7),(R Z5149 u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R Z2080 u112 112) u120 120),Z5683,(R (R Z2080 u112 112) u120 120),(R (R Z2080 u112 112) u120 120)⟩,⟨(R u128 (R u127 Z3246 127) 128),Z7277,(R u128 (R u127 Z3246 127) 128),(R u128 (R u127 Z3246 127) 128)⟩⟩,⟨⟨(R u90 Z486 90),Z4818,(R u90 Z486 90),(R u90 Z486 90)⟩,⟨Z1472,Z5264,Z1472,Z1472⟩,⟨Z2310,(R Z5829 u120 120),Z2310,Z2310⟩,⟨Z3519,Z7474,Z3519,Z3519⟩⟩,⟨⟨Z646,Z4928,Z646,Z646⟩,⟨Z1754,(R Z5471 u124 124),Z1754,Z1754⟩,⟨(R (R Z2586 u18 18) u52 52),(R Z6861 u52 52),(R (R Z2586 u18 18) u52 52),(R (R Z2586 u18 18) u52 52)⟩,⟨Z3756,(R Z7801 u52 52),Z3756,Z3756⟩⟩⟩,⟨⟨⟨Z161,(R Z4142 u84 84),Z161,Z161⟩,⟨Z942,(R Z5064 u84 84),Z942,Z942⟩,⟨Z1937,(R Z5604 u96 96),Z1937,Z1937⟩,⟨(R (R Z2900 u52 52) u64 64),Z7123,(R (R Z2900 u52 52) u64 64),(R (R Z2900 u52 52) u64 64)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4642 u124 124),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1177,(R (R Z5180 u84 84) u120 120),Z1177,Z1177⟩,⟨Z2131,Z5719,Z2131,Z2131⟩,⟨Z3352,Z7302,Z3352,Z3352⟩⟩,⟨⟨Z529,Z4845,Z529,Z529⟩,⟨Z1574,(R Z5289 u120 120),Z1574,Z1574⟩,⟨(R u62 Z2354 62),Z6041,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3579,Z7634,Z3579,Z3579⟩⟩,⟨⟨Z680,Z4962,Z680,Z680⟩,⟨Z1789,(R Z5501 u124 124),Z1789,Z1789⟩,⟨Z2647,Z6895,Z2647,Z2647⟩,⟨Z3803,Z7834,Z3803,Z3803⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3859,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u71 Z739 71),(R Z4987 u96 96),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1825,(R Z5530 u124 124),Z1825,Z1825⟩,⟨(R (R Z2716 u84 84) u124 124),Z6934,(R (R Z2716 u84 84) u124 124),(R (R Z2716 u84 84) u124 124)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4334,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1054,(R Z5107 u84 84),Z1054,Z1054⟩,⟨(R u7 Z1992 7),(R Z5638 u96 96),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7194,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u1 Z389 1),Z4743,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1358,Z5225,Z1358,Z1358⟩,⟨Z2228,(R Z5758 u120 120),Z2228,Z2228⟩,⟨Z3425,Z7378,Z3425,Z3425⟩⟩,⟨⟨Z574,(R Z4873 u120 120),Z574,Z574⟩,⟨(R u1 Z1672 1),(R Z5434 u96 96),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2449 u112 112),Z6521,(R Z2449 u112 112),(R Z2449 u112 112)⟩,⟨Z3635,Z7712,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3927,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z805 u96 96),(R Z5010 u124 124),(R Z805 u96 96),(R Z805 u96 96)⟩,⟨(R Z1865 u108 108),Z5554,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R (R Z2767 u118 118) u125 125),(R Z6990 u52 52),(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨Z298,Z4492,Z298,Z298⟩,⟨Z1100,(R Z5130 u84 84),Z1100,Z1100⟩,⟨Z2030,Z5667,Z2030,Z2030⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z7246 u52 52),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z470,Z4801,Z470,Z470⟩,⟨(R Z1389 u89 89),(R (R Z5244 u96 96) u120 120),(R Z1389 u89 89),(R Z1389 u89 89)⟩,⟨(R u48 (R u44 Z2249 44) 48),Z5791,(R u48 (R u44 Z2249 44) 48),(R u48 (R u44 Z2249 44) 48)⟩,⟨Z3498,(R (R Z7451 u28 28) u52 52),Z3498,Z3498⟩⟩,⟨⟨Z620,(R Z4912 u84 84),Z620,Z620⟩,⟨Z1735,Z5455,Z1735,Z1735⟩,⟨(R u121 Z2541 121),(R Z6754 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3690,(R (R Z7761 u28 28) u52 52),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4034,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u82 Z897 82),Z5047,(R u82 Z897 82),(R u82 Z897 82)⟩,⟨Z1905,(R Z5588 u96 96),Z1905,Z1905⟩,⟨Z2829,Z7063,Z2829,Z2829⟩⟩,⟨⟨(R u71 Z324 71),Z4570,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u7 Z1148 7),(R (R Z5154 u84 84) u120 120),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u57 Z2086 57),Z5694,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u127 Z3256 127),Z7284,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z503,(R Z4827 u96 96),Z503,Z503⟩,⟨(R (R Z1497 u94 94) u125 125),Z5269,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2319,(R (R Z5835 u120 120) u124 124),Z2319,Z2319⟩,⟨Z3525,(R Z7481 u52 52),Z3525,Z3525⟩⟩,⟨⟨Z651,Z4933,Z651,Z651⟩,⟨Z1758,Z5477,Z1758,Z1758⟩,⟨(R (R Z2607 u118 118) u122 122),(R Z6876 u52 52),(R (R Z2607 u118 118) u122 122),(R (R Z2607 u118 118) u122 122)⟩,⟨Z3775,(R Z7810 u52 52),Z3775,Z3775⟩⟩⟩,⟨⟨⟨Z166,(R Z4170 u84 84),Z166,Z166⟩,⟨Z961,(R (R Z5070 u84 84) u120 120),Z961,Z961⟩,⟨Z1950,(R Z5609 u96 96),Z1950,Z1950⟩,⟨(R u57 Z2936 57),Z7146,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4686 u124 124),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1197,(R (R Z5187 u84 84) u120 120),Z1197,Z1197⟩,⟨Z2171,Z5727,Z2171,Z2171⟩,⟨Z3359,Z7332,Z3359,Z3359⟩⟩,⟨⟨Z540,Z4850,Z540,Z540⟩,⟨(R u127 Z1592 127),(R Z5300 u120 120),(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨(R u62 (R u48 Z2362 48) 62),(R Z6163 u52 52),(R u62 (R u48 Z2362 48) 62),(R u62 (R u48 Z2362 48) 62)⟩,⟨Z3594,Z7660,Z3594,Z3594⟩⟩,⟨⟨(R (R Z702 u94 94) u110 110),Z4967,(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨Z1794,(R Z5510 u96 96),Z1794,Z1794⟩,⟨Z2652,Z6900,Z2652,Z2652⟩,⟨Z3821,(R Z7846 u52 52),Z3821,Z3821⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3828,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u7 Z710 7),Z4973,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1808,(R Z5516 u96 96),Z1808,Z1808⟩,⟨Z2659,(R Z6915 u52 52),Z2659,Z2659⟩⟩,⟨⟨(R Z190 u84 84),(R Z4204 u96 96),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z969,(R Z5092 u84 84),Z969,Z969⟩,⟨(R Z1972 u110 110),(R (R Z5615 u96 96) u124 124),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u57 Z2942 57),Z7158,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4714 u124 124),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1207,Z5210,Z1207,Z1207⟩,⟨(R (R (R Z2188 u108 108) u110 110) u122 122),Z5739,(R (R (R Z2188 u108 108) u110 110) u122 122),(R (R (R Z2188 u108 108) u110 110) u122 122)⟩,⟨Z3384,Z7342,Z3384,Z3384⟩⟩,⟨⟨Z546,(R Z4857 u124 124),Z546,Z546⟩,⟨(R Z1600 u96 96),(R Z5308 u124 124),(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨Z2401,Z6347,Z2401,Z2401⟩,⟨Z3610,Z7673,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3866,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u71 Z748 71),Z4994,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u44 Z1836 44),Z5538,(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨Z2731,Z6941,Z2731,Z2731⟩⟩,⟨⟨Z270,(R Z4416 u124 124),Z270,Z270⟩,⟨Z1067,(R (R Z5113 u84 84) u124 124),Z1067,Z1067⟩,⟨(R u71 Z2007 71),(R (R Z5645 u96 96) u124 124),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z3032 57),Z7201,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4755 u84 84) u96 96),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1365 u28 28),Z5231,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2235,(R Z5766 u124 124),Z2235,Z2235⟩,⟨Z3443,(R Z7390 u52 52),Z3443,Z3443⟩⟩,⟨⟨Z583,(R Z4891 u120 120),Z583,Z583⟩,⟨(R u65 Z1695 65),(R (R Z5440 u96 96) u120 120),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u48 (R u44 Z2465 44) 48),(R Z6623 u52 52),(R u48 (R u44 Z2465 44) 48),(R u48 (R u44 Z2465 44) 48)⟩,⟨Z3649,(R Z7721 u52 52),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3994,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z811,Z5017,Z811,Z811⟩,⟨(R Z1870 u108 108),(R Z5563 u120 120),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u62 Z2777 62),Z7021,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u7 Z308 7),Z4530,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u82 Z1114 82),(R Z5138 u84 84),(R u82 Z1114 82),(R u82 Z1114 82)⟩,⟨(R u48 Z2047 48),Z5674,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u62 Z3192 62),(R Z7263 u52 52),(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨Z479,Z4807,Z479,Z479⟩,⟨(R (R (R Z1445 u84 84) u96 96) u124 124),Z5254,(R (R (R Z1445 u84 84) u96 96) u124 124),(R (R (R Z1445 u84 84) u96 96) u124 124)⟩,⟨(R u48 (R u44 Z2255 44) 48),(R Z5805 u124 124),(R u48 (R u44 Z2255 44) 48),(R u48 (R u44 Z2255 44) 48)⟩,⟨Z3506,Z7463,Z3506,Z3506⟩⟩,⟨⟨Z629,(R (R Z4919 u84 84) u124 124),Z629,Z629⟩,⟨Z1744,(R Z5462 u124 124),Z1744,Z1744⟩,⟨(R u121 Z2550 121),(R Z6791 u52 52),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3733,Z7777,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4072 u96 96),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R u82 Z913 82) u84 84),(R (R Z5054 u120 120) u124 124),(R (R u82 Z913 82) u84 84),(R (R u82 Z913 82) u84 84)⟩,⟨Z1920,(R Z5594 u96 96),Z1920,Z1920⟩,⟨(R u127 Z2862 127),Z7077,(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨(R u71 Z329 71),Z4598,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1165 71),(R Z5166 u84 84),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 Z2117 121),(R Z5703 u124 124),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3326,(R Z7292 u52 52),Z3326,Z3326⟩⟩,⟨⟨Z518,(R Z4834 u96 96),Z518,Z518⟩,⟨(R u62 Z1510 62),Z5279,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2339,(R (R Z5860 u120 120) u124 124),Z2339,Z2339⟩,⟨Z3534,Z7580,Z3534,Z3534⟩⟩,⟨⟨Z657,Z4954,Z657,Z657⟩,⟨Z1763,(R Z5485 u120 120),Z1763,Z1763⟩,⟨(R Z2635 u52 52),Z6888,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3783,(R Z7821 u52 52),Z3783,Z3783⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3833,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u7 Z719 7),(R Z4979 u96 96),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1816,Z5521,Z1816,Z1816⟩,⟨Z2663,Z6924,Z2663,Z2663⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4240,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R (R Z996 u18 18) u28 28) u52 52),(R (R Z5099 u84 84) u120 120),(R (R (R Z996 u18 18) u28 28) u52 52),(R (R (R Z996 u18 18) u28 28) u52 52)⟩,⟨(R (R Z1976 u110 110) u118 118),(R Z5621 u96 96),(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨(R u57 Z2948 57),Z7173,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u71 Z366 71),Z4734,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R (R Z1233 u84 84) u96 96) u120 120),Z5214,(R (R (R Z1233 u84 84) u96 96) u120 120),(R (R (R Z1233 u84 84) u96 96) u120 120)⟩,⟨(R u44 Z2196 44),(R Z5745 u124 124),(R u44 Z2196 44),(R u44 Z2196 44)⟩,⟨Z3390,(R Z7357 u28 28),Z3390,Z3390⟩⟩,⟨⟨Z551,Z4863,Z551,Z551⟩,⟨(R (R Z1629 u28 28) u64 64),Z5422,(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,⟨(R Z2427 u63 63),(R Z6441 u52 52),(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3615,(R (R Z7695 u28 28) u52 52),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3875,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z770,(R Z5000 u124 124),Z770,Z770⟩,⟨Z1850,Z5543,Z1850,Z1850⟩,⟨Z2741,Z6960,Z2741,Z2741⟩⟩,⟨⟨Z288,(R Z4440 u96 96),Z288,Z288⟩,⟨Z1074,(R (R Z5118 u84 84) u96 96),Z1074,Z1074⟩,⟨(R u71 Z2016 71),Z5653,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u127 (R u121 Z3056 121) 127),(R Z7236 u52 52),(R u127 (R u121 Z3056 121) 127),(R u127 (R u121 Z3056 121) 127)⟩⟩,⟨⟨(R Z436 u89 89),Z4773,(R Z436 u89 89),(R Z436 u89 89)⟩,⟨Z1375,(R Z5236 u96 96),Z1375,Z1375⟩,⟨(R Z2239 u108 108),(R Z5777 u124 124),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3451,(R Z7434 u28 28),Z3451,Z3451⟩⟩,⟨⟨(R Z595 u108 108),(R (R Z4901 u120 120) u124 124),(R Z595 u108 108),(R Z595 u108 108)⟩,⟨(R u65 Z1703 65),Z5445,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R u48 Z2478 48) u64 64),Z6726,(R (R u48 Z2478 48) u64 64),(R (R u48 Z2478 48) u64 64)⟩,⟨Z3665,(R (R Z7739 u28 28) u52 52),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z4008,(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨(R u82 (R u65 Z840 65) 82),Z5024,(R u82 (R u65 Z840 65) 82),(R u82 (R u65 Z840 65) 82)⟩,⟨Z1894,(R Z5575 u124 124),Z1894,Z1894⟩,⟨(R u62 Z2786 62),(R Z7036 u52 52),(R u62 Z2786 62),(R u62 Z2786 62)⟩⟩,⟨⟨(R u7 Z316 7),Z4553,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1135 7),(R (R Z5145 u84 84) u120 120),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R Z2077 u112 112) u120 120),(R Z5678 u124 124),(R (R Z2077 u112 112) u120 120),(R (R Z2077 u112 112) u120 120)⟩,⟨(R u128 (R u127 Z3243 127) 128),(R Z7270 u52 52),(R u128 (R u127 Z3243 127) 128),(R u128 (R u127 Z3243 127) 128)⟩⟩,⟨⟨(R u90 Z483 90),Z4814,(R u90 Z483 90),(R u90 Z483 90)⟩,⟨Z1464,Z5260,Z1464,Z1464⟩,⟨(R u44 Z2262 44),(R (R Z5814 u120 120) u124 124),(R u44 Z2262 44),(R u44 Z2262 44)⟩,⟨Z3512,Z7469,Z3512,Z3512⟩⟩,⟨⟨Z637,Z4925,Z637,Z637⟩,⟨Z1751,Z5468,Z1751,Z1751⟩,⟨(R Z2581 u52 52),(R (R Z6846 u28 28) u52 52),(R Z2581 u52 52),(R Z2581 u52 52)⟩,⟨Z3739,(R Z7789 u52 52),Z3739,Z3739⟩⟩⟩,⟨⟨⟨Z156,(R Z4116 u124 124),Z156,Z156⟩,⟨Z935,(R Z5061 u84 84),Z935,Z935⟩,⟨Z1925,(R Z5599 u96 96),Z1925,Z1925⟩,⟨(R Z2874 u120 120),(R Z7105 u52 52),(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4614 u124 124),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u71 Z1172 71),(R (R Z5170 u84 84) u124 124),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2125 121),Z5713,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3339,Z7298,Z3339,Z3339⟩⟩,⟨⟨Z523,Z4840,Z523,Z523⟩,⟨Z1553,Z5286,Z1553,Z1553⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z6023 u52 52),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3574,(R (R Z7595 u28 28) u52 52),Z3574,Z3574⟩⟩,⟨⟨Z675,Z4958,Z675,Z675⟩,⟨Z1773,(R Z5496 u120 120),Z1773,Z1773⟩,⟨Z2644,Z6892,Z2644,Z2644⟩,⟨Z3789,Z7826,Z3789,Z3789⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3841,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u7 Z725 7),(R Z4983 u96 96),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u44 Z1820 44),Z5526,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R (R Z2713 u120 120) u124 124),(R Z6930 u52 52),(R (R Z2713 u120 120) u124 124),(R (R Z2713 u120 120) u124 124)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4322,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1046,(R Z5104 u84 84),Z1046,Z1046⟩,⟨(R u7 Z1986 7),(R Z5628 u96 96),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R (R u121 (R Z2964 u89 89) 121) u122 122) u125 125),Z7191,(R (R (R u121 (R Z2964 u89 89) 121) u122 122) u125 125),(R (R (R u121 (R Z2964 u89 89) 121) u122 122) u125 125)⟩⟩,⟨⟨(R u71 Z370 71),Z4740,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122),(R Z5222 u96 96),(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122),(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122)⟩,⟨Z2207,Z5753,Z2207,Z2207⟩,⟨Z3417,Z7372,Z3417,Z3417⟩⟩,⟨⟨(R u44 Z559 44),Z4868,(R u44 Z559 44),(R u44 Z559 44)⟩,⟨Z1659,(R Z5431 u96 96),Z1659,Z1659⟩,⟨(R u127 Z2443 127),Z6497,(R u127 Z2443 127),(R u127 Z2443 127)⟩,⟨Z3620,Z7705,Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z35,Z3879,Z35,Z35⟩,⟨Z779,Z5006,Z779,Z779⟩,⟨Z1857,(R Z5549 u124 124),Z1857,Z1857⟩,⟨Z2761,(R Z6982 u28 28),Z2761,Z2761⟩⟩,⟨⟨Z294,Z4481,Z294,Z294⟩,⟨Z1079,(R (R (R Z5124 u84 84) u96 96) u120 120),Z1079,Z1079⟩,⟨(R u71 Z2022 71),Z5663,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z3060 121),Z7242,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R Z466 u26 26),(R Z4781 u120 120),(R Z466 u26 26),(R Z466 u26 26)⟩,⟨Z1385,(R Z5241 u96 96),Z1385,Z1385⟩,⟨(R u44 Z2245 44),(R Z5784 u124 124),(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨Z3469,Z7441,Z3469,Z3469⟩⟩,⟨⟨Z599,(R Z4909 u84 84),Z599,Z599⟩,⟨Z1724,(R Z5451 u120 120),Z1724,Z1724⟩,⟨(R u57 Z2518 57),(R Z6746 u52 52),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3675,(R (R Z7752 u28 28) u52 52),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z4020,(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨(R u65 Z853 65),(R Z5034 u124 124),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1900,(R Z5581 u120 120),Z1900,Z1900⟩,⟨(R u62 Z2792 62),Z7055,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u71 Z320 71),Z4558,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1143 7),(R Z5151 u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R Z2081 u112 112) u120 120),(R Z5684 u120 120),(R (R Z2081 u112 112) u120 120),(R (R Z2081 u112 112) u120 120)⟩,⟨(R u128 (R u127 Z3247 127) 128),Z7278,(R u128 (R u127 Z3247 127) 128),(R u128 (R u127 Z3247 127) 128)⟩⟩,⟨⟨Z488,Z4821,Z488,Z488⟩,⟨Z1487,(R Z5265 u120 120),Z1487,Z1487⟩,⟨Z2313,(R Z5830 u124 124),Z2313,Z2313⟩,⟨Z3521,(R Z7477 u52 52),Z3521,Z3521⟩⟩,⟨⟨Z647,Z4929,Z647,Z647⟩,⟨Z1755,Z5473,Z1755,Z1755⟩,⟨(R u82 Z2590 82),(R Z6867 u52 52),(R u82 Z2590 82),(R u82 Z2590 82)⟩,⟨Z3759,Z7802,Z3759,Z3759⟩⟩⟩,⟨⟨⟨Z162,(R Z4150 u84 84),Z162,Z162⟩,⟨Z943,(R Z5065 u84 84),Z943,Z943⟩,⟨Z1945,(R (R Z5605 u96 96) u120 120),Z1945,Z1945⟩,⟨(R Z2902 u64 64),(R Z7126 u52 52),(R Z2902 u64 64),(R Z2902 u64 64)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4644 u124 124),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1182,(R (R Z5181 u84 84) u124 124),Z1182,Z1182⟩,⟨Z2136,(R Z5722 u120 120),Z2136,Z2136⟩,⟨Z3353,Z7304,Z3353,Z3353⟩⟩,⟨⟨Z531,(R Z4846 u120 120),Z531,Z531⟩,⟨(R Z1577 u63 63),(R Z5290 u124 124),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R u62 Z2356 62),Z6043,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3589,Z7636,Z3589,Z3589⟩⟩,⟨⟨Z683,(R Z4963 u120 120),Z683,Z683⟩,⟨Z1790,(R Z5504 u124 124),Z1790,Z1790⟩,⟨Z2648,Z6896,Z2648,Z2648⟩,⟨Z3805,(R Z7835 u52 52),Z3805,Z3805⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3860,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u71 Z740 71),(R (R Z4988 u96 96) u120 120),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u44 Z1827 44),Z5532,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R (R (R Z2717 u84 84) u120 120) u124 124),Z6935,(R (R (R Z2717 u84 84) u120 120) u124 124),(R (R (R Z2717 u84 84) u120 120) u124 124)⟩⟩,⟨⟨Z247,(R Z4362 u124 124),Z247,Z247⟩,⟨Z1056,(R Z5109 u84 84),Z1056,Z1056⟩,⟨(R u7 Z1993 7),(R Z5639 u96 96),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3018,Z7195,Z3018,Z3018⟩⟩,⟨⟨(R u1 Z392 1),Z4745,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1359,Z5226,Z1359,Z1359⟩,⟨Z2230,(R Z5759 u124 124),Z2230,Z2230⟩,⟨Z3427,(R Z7381 u52 52),Z3427,Z3427⟩⟩,⟨⟨Z575,(R Z4874 u124 124),Z575,Z575⟩,⟨(R u1 Z1675 1),(R Z5435 u96 96),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u48 Z2458 48),(R Z6525 u52 52),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3642,Z7713,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3958,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z807 u96 96) u112 112),Z5012,(R (R Z807 u96 96) u112 112),(R (R Z807 u96 96) u112 112)⟩,⟨(R Z1866 u108 108),(R Z5557 u124 124),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R (R Z2769 u118 118) u125 125),(R (R Z6999 u28 28) u52 52),(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4502 u120 120),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R Z1101 u18 18),(R Z5133 u84 84),(R Z1101 u18 18),(R Z1101 u18 18)⟩,⟨(R u48 Z2041 48),Z5668,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7247,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u90 Z472 90),Z4802,(R u90 Z472 90),(R u90 Z472 90)⟩,⟨(R Z1390 u89 89),(R (R Z5245 u96 96) u124 124),(R Z1390 u89 89),(R Z1390 u89 89)⟩,⟨(R u44 Z2250 44),Z5792,(R u44 Z2250 44),(R u44 Z2250 44)⟩,⟨Z3500,Z7454,Z3500,Z3500⟩⟩,⟨⟨Z621,(R Z4913 u84 84),Z621,Z621⟩,⟨Z1739,Z5456,Z1739,Z1739⟩,⟨(R u121 Z2542 121),(R Z6762 u52 52),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3691,(R Z7762 u28 28),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4036,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u90 (R u82 Z899 82) 90),(R Z5048 u120 120),(R u90 (R u82 Z899 82) 90),(R u90 (R u82 Z899 82) 90)⟩,⟨Z1909,(R Z5589 u96 96),Z1909,Z1909⟩,⟨Z2848,Z7069,Z2848,Z2848⟩⟩,⟨⟨(R u71 Z325 71),Z4576,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u7 Z1149 7),(R (R Z5155 u84 84) u124 124),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u57 Z2089 57),(R Z5695 u120 120),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u127 Z3257 127),(R Z7285 u52 52),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z512,(R Z4828 u96 96),Z512,Z512⟩,⟨(R (R (R Z1498 u89 89) u94 94) u125 125),Z5271,(R (R (R Z1498 u89 89) u94 94) u125 125),(R (R (R Z1498 u89 89) u94 94) u125 125)⟩,⟨Z2320,(R Z5854 u120 120),Z2320,Z2320⟩,⟨Z3527,Z7482,Z3527,Z3527⟩⟩,⟨⟨Z652,(R Z4934 u120 120),Z652,Z652⟩,⟨Z1759,(R Z5478 u120 120),Z1759,Z1759⟩,⟨Z2613,(R Z6883 u52 52),Z2613,Z2613⟩,⟨Z3776,Z7811,Z3776,Z3776⟩⟩⟩,⟨⟨⟨Z178,(R Z4174 u84 84),Z178,Z178⟩,⟨(R Z964 u84 84),(R (R Z5071 u84 84) u124 124),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1951,(R Z5611 u96 96),Z1951,Z1951⟩,⟨(R u57 Z2938 57),Z7147,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4688 u124 124),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1200,(R (R Z5188 u84 84) u124 124),Z1200,Z1200⟩,⟨(R (R (R Z2183 u108 108) u110 110) u122 122),Z5728,(R (R (R Z2183 u108 108) u110 110) u122 122),(R (R (R Z2183 u108 108) u110 110) u122 122)⟩,⟨Z3372,(R Z7333 u28 28),Z3372,Z3372⟩⟩,⟨⟨Z541,Z4851,Z541,Z541⟩,⟨(R u127 Z1594 127),(R Z5301 u124 124),(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R u62 (R u48 Z2364 48) 62),Z6305,(R u62 (R u48 Z2364 48) 62),(R u62 (R u48 Z2364 48) 62)⟩,⟨Z3595,(R Z7665 u52 52),Z3595,Z3595⟩⟩,⟨⟨(R (R Z703 u94 94) u110 110),Z4968,(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨Z1796,(R Z5511 u96 96),Z1796,Z1796⟩,⟨Z2655,Z6902,Z2655,Z2655⟩,⟨Z3823,Z7847,Z3823,Z3823⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37410 ok37410)
