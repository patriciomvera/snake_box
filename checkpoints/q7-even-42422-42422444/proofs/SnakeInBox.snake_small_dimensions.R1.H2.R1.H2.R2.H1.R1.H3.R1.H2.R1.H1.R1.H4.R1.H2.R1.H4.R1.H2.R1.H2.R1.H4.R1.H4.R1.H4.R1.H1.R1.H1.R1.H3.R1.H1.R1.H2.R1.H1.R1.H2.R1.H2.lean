import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s35457 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1080947482513244184) (lf 108856349163556) (lf 90117)) (node (lf 53330676293657) (lf 1008918478797406284) (lf 53330676293657) (lf 53330676293657)) (node (lf 1663051) (lf 16845471756) (lf 1663051) (lf 1663051)) (node (lf 140203907735759) (lf 3221520392) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 1155085) (lf 1035951068658057312) (lf 7969885257028256448574) (lf 1155085)) (node (lf 26941055131661) (lf 136353670414390) (lf 26941055131661) (lf 26941055131661)) (node (lf 62127843418185) (lf 137998641790996) (lf 62127843418185) (lf 62127843418185)) (node (lf 140204310388927) (lf 7453160222693544607756) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 14161191059) (lf 9371927857734559154200) (lf 14161191059) (lf 14161191059)) (node (lf 2039989) (lf 116561118150720) (lf 2039989) (lf 2039989)) (node (lf 1794139) (lf 16845094948) (lf 1794139) (lf 1794139)) (node (lf 3522845) (lf 891794094777729044) (lf 3522845) (lf 3522845))) (node (node (lf 14563942553) (lf 8486340038001930223660) (lf 14563942553) (lf 14563942553)) (node (lf 13624713411) (lf 16644735062) (lf 13624713411) (lf 13624713411)) (node (lf 16175128805) (lf 13959413840) (lf 16175128805) (lf 16175128805)) (node (lf 3473751) (lf 7674737329858134196246) (lf 3473751) (lf 3473751)))) (node (node (node (lf 1138823) (lf 119858848129114) (lf 108856349163558) (lf 1138823)) (node (lf 123708011454617) (lf 1008926175378800730) (lf 123708011454617) (lf 123708011454617)) (node (lf 8634058124478226456714) (lf 137999044263944) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 202317723713616) (lf 93461709930504) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 7527046280383705464964) (lf 136355549110384) (lf 8781623064364780814404) (lf 7527046280383705464964)) (node (lf 4228243499) (lf 9371981917422762115126) (lf 4228243499) (lf 4228243499)) (node (lf 132506252353681) (lf 107762206408726) (lf 132506252353681) (lf 132506252353681)) (node (lf 9482770504547611443392) (lf 891789696731217932) (lf 9482770504547611443392) (lf 9482770504547611443392))) (node (node (lf 117110136316053) (lf 8486276978811053899804) (lf 117110136316053) (lf 117110136316053)) (node (lf 105015911211163) (lf 1035953271506518080) (lf 105015911211163) (lf 105015911211163)) (node (lf 69825364451407) (lf 1130511270018580522) (lf 69825364451407) (lf 69825364451407)) (node (lf 3195179) (lf 7969885233938512265236) (lf 3195179) (lf 3195179))) (node (node (lf 120409073901723) (lf 1080958476085805100) (lf 120409073901723) (lf 120409073901723)) (node (lf 125908377215173) (lf 1053965465221333078) (lf 125908377215173) (lf 125908377215173)) (node (lf 1974473) (lf 909804095508938760) (lf 1974473) (lf 1974473)) (node (lf 3490145) (lf 891797393312628762) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1409392645) (lf 136351925231674) (lf 1071975465952673830) (lf 1409392645)) (node (lf 160531650748450) (lf 1053968768722354278) (lf 160531650748450) (lf 160531650748450)) (node (lf 130305886871693) (lf 14496235528) (lf 130305886871693) (lf 130305886871693)) (node (lf 2056371) (lf 972881979022753800) (lf 2056371) (lf 2056371))) (node (node (lf 1302667) (lf 8264961083723387158552) (lf 1302667) (lf 1302667)) (node (lf 91882494649641645491191824) (lf 1117004870256787514) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 119311307415701) (lf 1130512368456482842) (lf 119311307415701) (lf 119311307415701)) (node (lf 3227913) (lf 882782499087351820) (lf 3227913) (lf 3227913))) (node (node (lf 84022336846697872777953286) (lf 7527172387765978988572) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 106115691405471) (lf 1117004871196311624) (lf 106115691405471) (lf 106115691405471)) (node (lf 141302345441489) (lf 14496235568) (lf 141302345441489) (lf 141302345441489)) (node (lf 3506491) (lf 882787994900398102) (lf 3506491) (lf 3506491))) (node (node (lf 86322065875085) (lf 9371981911925203976236) (lf 86322065875085) (lf 86322065875085)) (node (lf 56630687899719) (lf 8855473103149164445786) (lf 56630687899719) (lf 56630687899719)) (node (lf 9224444023324234498218) (lf 82465788182536) (lf 9224444023324234498218) (lf 9224444023324234498218)) (node (lf 3441009) (lf 936836688792289312) (lf 3441009) (lf 3441009)))) (node (node (node (lf 1630343) (lf 1080976069815566412) (lf 972885277557686320) (lf 1630343)) (node (lf 90068884532267569981440010) (lf 8633913996089433210934) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 6375989323) (lf 137998104920076) (lf 6375989323) (lf 6375989323)) (node (lf 2089211) (lf 972891874627551240) (lf 2089211) (lf 2089211))) (node (node (lf 3288473609) (lf 8855337958876459368472) (lf 3288473609) (lf 3288473609)) (node (lf 170428463505430) (lf 9371981919621785370682) (lf 170428463505430) (lf 170428463505430)) (node (lf 53332287234073) (lf 108862389141536) (lf 53332287234073) (lf 53332287234073)) (node (lf 3195157) (lf 7010438369321756573716) (lf 3195157) (lf 3195157))) (node (node (lf 18143619751945) (lf 1117019161894895644) (lf 18143619751945) (lf 18143619751945)) (node (lf 9371806279240076607646) (lf 136353670594636) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 15772442819) (lf 1130517868833275972) (lf 15772442819) (lf 15772442819)) (node (lf 3293511) (lf 936831191234248726) (lf 3293511) (lf 3293511))) (node (node (lf 6375596055) (lf 105565196566592) (lf 6375596055) (lf 6375596055)) (node (lf 48933166964745) (lf 1080992568731107434) (lf 48933166964745) (lf 48933166964745)) (node (lf 62129856929895) (lf 936833390257324040) (lf 62129856929895) (lf 62129856929895)) (node (lf 83571943604235) (lf 7969876233336327274528) (lf 83571943604235) (lf 83571943604235))))) (node (node (node (node (lf 155659) (lf 837764098019508268) (lf 972881979022753828) (lf 155659)) (node (lf 87046201075363972785569808) (lf 136353133527116) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 99740291179273090748661770) (lf 2056230) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 140203773485263) (lf 114354578292744) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 81000834017446539126980612) (lf 16644866183) (lf 7969930293024530235454) (lf 81000834017446539126980612)) (node (lf 130303739125901) (lf 1026940574022451254) (lf 130303739125901) (lf 130303739125901)) (node (lf 101553310987325458780586000) (lf 114359142055956) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1153061709118554302) (lf 6272586616372495335436) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 14161240211) (lf 9371954879332323426328) (lf 14161240211) (lf 14161240211)) (node (lf 16711688345) (lf 136353670496320) (lf 16711688345) (lf 16711688345)) (node (lf 1558297154224209946) (lf 138001460477990) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3277089) (lf 1071938082556919828) (lf 3277089) (lf 3277089))) (node (node (lf 50031738740763) (lf 1116998272247398444) (lf 50031738740763) (lf 50031738740763)) (node (lf 14161600707) (lf 126459139752038) (lf 14161600707) (lf 14161600707)) (node (lf 16712081639) (lf 138003205570648) (lf 16712081639) (lf 16712081639)) (node (lf 3391835) (lf 7674755344256643710998) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1204363) (lf 16644472971) (lf 891820483057057830) (lf 1204363)) (node (lf 8265006124671624773784) (lf 136354073051226) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 44535388921925) (lf 16844636168) (lf 44535388921925) (lf 44535388921925)) (node (lf 16175194349) (lf 93464796938248) (lf 16175194349) (lf 16175194349))) (node (node (lf 253969) (lf 1026906487148216344) (lf 8781560015069509140550) (lf 253969)) (node (lf 7449600047) (lf 1144050657008795702) (lf 7449600047) (lf 7449600047)) (node (lf 8855446076609906966672) (lf 114359276273686) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 3219847) (lf 76969035481100) (lf 3219847) (lf 3219847))) (node (node (lf 117110136283269) (lf 136351522717724) (lf 117110136283269) (lf 117110136283269)) (node (lf 1126002723126591642) (lf 1144039662563606592) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 105785658228184424664121374) (lf 1130517867088445482) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3178801) (lf 936830092662407188) (lf 3178801) (lf 3178801))) (node (node (lf 8043618172539944263818) (lf 8634058105779951190060) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 125907840311429) (lf 16644866134) (lf 125907840311429) (lf 125907840311429)) (node (lf 61030076604459) (lf 675621309442588680) (lf 61030076604459) (lf 61030076604459)) (node (lf 3359083) (lf 855768597904474138) (lf 3359083) (lf 3359083)))) (node (node (node (lf 4630683653) (lf 105562176667712) (lf 7969849217236121141290) (lf 4630683653)) (node (lf 30239724199971) (lf 1080992565509881962) (lf 30239724199971) (lf 30239724199971)) (node (lf 130305886822541) (lf 15972810760) (lf 130305886822541) (lf 130305886822541)) (node (lf 1126035161941164210) (lf 909834881834975240) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 1433735) (lf 7084387477402337886232) (lf 1433735) (lf 1433735)) (node (lf 12148170915) (lf 136351924797498) (lf 12148170915) (lf 12148170915)) (node (lf 118761551593620) (lf 1130522264061280282) (lf 118761551593620) (lf 118761551593620)) (node (lf 3178765) (lf 891789698342109196) (lf 3178765) (lf 3178765))) (node (node (lf 6715326495144419672198) (lf 8486421093999130017820) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 140200686117039) (lf 1008916274136924232) (lf 140200686117039) (lf 140200686117039)) (node (lf 140752589619408) (lf 138004682096688) (lf 140752589619408) (lf 140752589619408)) (node (lf 3350935) (lf 855766396733538326) (lf 3350935) (lf 3350935))) (node (node (lf 87971467575436) (lf 1117024660526858284) (lf 87971467575436) (lf 87971467575436)) (node (lf 98531217821735768159698950) (lf 9371999951612480929882) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16175177963) (lf 882787994900283400) (lf 16175177963) (lf 16175177963)) (node (lf 3252619) (lf 891800691847512096) (lf 3252619) (lf 3252619)))) (node (node (node (lf 79791760533807327459983364) (lf 123154362794070) (lf 972886377069330480) (lf 79791760533807327459983364)) (node (lf 129204227498147) (lf 864791189785149494) (lf 129204227498147) (lf 129204227498147)) (node (lf 7449862223) (lf 1130512367516958732) (lf 7449862223) (lf 7449862223)) (node (lf 2105595) (lf 1071975465952673800) (lf 2105595) (lf 2105595))) (node (node (lf 5436219409) (lf 8855355973274968883224) (lf 5436219409) (lf 5436219409)) (node (lf 1107989974220161174) (lf 1117024661466382394) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 123709622493337) (lf 118757993938976) (lf 123709622493337) (lf 123709622493337)) (node (lf 3162391) (lf 7969669061156398088212) (lf 3162391) (lf 3162391))) (node (node (lf 10330573015638421454868) (lf 1117024659453116444) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 175926223028256) (lf 1144026463994560588) (lf 175926223028256) (lf 175926223028256)) (node (lf 15906676933) (lf 114362497499206) (lf 15906676933) (lf 15906676933)) (node (lf 3162443) (lf 7231979443291280621590) (lf 3162443) (lf 3162443))) (node (node (lf 12819112095) (lf 1080969475765698624) (lf 12819112095) (lf 12819112095)) (node (lf 48933703852041) (lf 1144046262049292400) (lf 48933703852041) (lf 48933703852041)) (node (lf 69826572574799) (lf 765699900402040840) (lf 69826572574799) (lf 69826572574799)) (node (lf 123154362793995) (lf 7674737335355692335136) (lf 123154362793995) (lf 123154362793995))))) (node (node (node (node (lf 548883) (lf 125355869397036) (lf 909835981346619428) (lf 548883)) (node (lf 106113677910169) (lf 119858847760470) (lf 106113677910169) (lf 106113677910169)) (node (lf 129206375243971) (lf 16845979722) (lf 129206375243971) (lf 129206375243971)) (node (lf 9372026984762366017742) (lf 93461307244552) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 95118293082253) (lf 136354877988966) (lf 8781623061066245931070) (lf 95118293082253)) (node (lf 129753983303820) (lf 9371954895824997842998) (lf 129753983303820) (lf 129753983303820)) (node (lf 123709085573325) (lf 1130488178931875862) (lf 123709085573325) (lf 123709085573325)) (node (lf 17249067233) (lf 6272613637970259607564) (lf 17249067233) (lf 17249067233))) (node (node (lf 10182728842672787832836) (lf 1144039659879251992) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 34638576050203) (lf 1026940574693539904) (lf 34638576050203) (lf 34638576050203)) (node (lf 137453652033690) (lf 138002668584998) (lf 137453652033690) (lf 137453652033690)) (node (lf 3309861) (lf 7305766418486741418004) (lf 3309861) (lf 3309861))) (node (node (lf 85232590957989897477251082) (lf 8855355984270085161004) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 8338874188302428700867) (lf 136355147055210) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 2040039) (lf 693631310173929480) (lf 2040039) (lf 2040039)) (node (lf 3539291) (lf 8781587010278994346006) (lf 3539291) (lf 3539291)))) (node (node (node (lf 1597587) (lf 1053942375476805643) (lf 909835981346619430) (lf 1597587)) (node (lf 1335331) (lf 1080987067951743072) (lf 1335331) (lf 1335331)) (node (lf 1495239061920104516) (lf 13153894408) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 17248952529) (lf 111055640854536) (lf 17248952529) (lf 17248952529))) (node (node (lf 647199) (lf 864790094702706712) (lf 972886377472131142) (lf 647199)) (node (lf 130854635823274) (lf 8265006138411358617658) (lf 130854635823274) (lf 130854635823274)) (node (lf 14295916739) (lf 1130534358420930582) (lf 14295916739) (lf 14295916739)) (node (lf 3293443) (lf 7969759128750899150860) (lf 3293443) (lf 3293443))) (node (node (lf 7822230218758660702340) (lf 1116992773615435804) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 69823350956091) (lf 9371981922920320254016) (lf 69823350956091) (lf 69823350956091)) (node (lf 53332690018385) (lf 12751192112) (lf 53332690018385) (lf 53332690018385)) (node (lf 3309873) (lf 693636812295585814) (lf 3309873) (lf 3309873))) (node (node (lf 18143888236565) (lf 8855446056262632734764) (lf 18143888236565) (lf 18143888236565)) (node (lf 8412634141899923931268) (lf 136355548889174) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 199018785882154) (lf 855765297221763080) (lf 199018785882154) (lf 199018785882154)) (node (lf 3506539) (lf 891797394923503642) (lf 3506539) (lf 3506539)))) (node (node (node (lf 13221666949) (lf 1144019866924613643) (lf 7969885246033140170794) (lf 13221666949)) (node (lf 88859811120685952352403462) (lf 1144046258828066928) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1062962225558880396) (lf 1130488178260787212) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 17114783975) (lf 1071964470836232200) (lf 17114783975) (lf 17114783975))) (node (node (lf 1695919) (lf 8265006119719660945432) (lf 1695919) (lf 1695919)) (node (lf 12282388627) (lf 8634058113476532584506) (lf 12282388627) (lf 12282388627)) (node (lf 52232641372183) (lf 137999447015456) (lf 52232641372183) (lf 52232641372183)) (node (lf 3326221) (lf 936825694615896076) (lf 3326221) (lf 3326221))) (node (node (lf 819742003734659206) (lf 8486484144393913319452) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 140200551866527) (lf 1117015866312753224) (lf 140200551866527) (lf 140200551866527)) (node (lf 1153045214162190496) (lf 1130517868430622782) (lf 1153045214162190496) (lf 1153045214162190496)) (node (lf 3473729) (lf 972859988790001686) (lf 3473729) (lf 3473729))) (node (node (lf 2214846491) (lf 125356540854326) (lf 2214846491) (lf 2214846491)) (node (lf 1035941177416278150) (lf 136354744500320) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 16175177957) (lf 972859988789870600) (lf 16175177957) (lf 16175177957)) (node (lf 3416479) (lf 891800691847594016) (lf 3416479) (lf 3416479)))) (node (node (node (lf 106507) (lf 139647037456470) (lf 972891874627551280) (lf 106507)) (node (lf 129205167022243) (lf 8486367065097252634678) (lf 129205167022243) (lf 129205167022243)) (node (lf 13893198023) (lf 9396011020) (lf 13893198023) (lf 13893198023)) (node (lf 2089087) (lf 7010429357724455305228) (lf 2089087) (lf 2089087))) (node (node (lf 114359947894924) (lf 136353670168600) (lf 114359947894924) (lf 114359947894924)) (node (lf 12953510041) (lf 954873085050814528) (lf 12953510041) (lf 12953510041)) (node (lf 123709622395033) (lf 16844636196) (lf 123709622395033) (lf 123709622395033)) (node (lf 3293463) (lf 7305604288900155785236) (lf 3293463) (lf 3293463))) (node (node (lf 10268893333) (lf 125356406571052) (lf 10268893333) (lf 10268893333)) (node (lf 17248559295) (lf 9371954907919625748556) (lf 17248559295) (lf 17248559295)) (node (lf 196819964190790) (lf 138001997611078) (lf 196819964190790) (lf 196819964190790)) (node (lf 3457357) (lf 855766398881218582) (lf 3457357) (lf 3457357))) (node (node (lf 855771900802187414) (lf 116561655791688) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 114912455614661) (lf 9371999958209550696550) (lf 114912455614661) (lf 114912455614661)) (node (lf 69826438324303) (lf 891800691847462920) (lf 69826438324303) (lf 69826438324303)) (node (lf 774702707851493400) (lf 7674755349754201849888) (lf 774702707851493400) (lf 774702707851493400))))) (node (node (node (node (lf 1138821) (lf 136350985707564) (lf 972891874627551268) (lf 1138821)) (node (lf 106113677893777) (lf 128654940913750) (lf 106113677893777) (lf 106113677893777)) (node (lf 129207314800843) (lf 9932275720) (lf 129207314800843) (lf 129207314800843)) (node (lf 9372026984762097385646) (lf 111055640772616) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 112710479093893) (lf 1144042957273284714) (lf 8781541999571487998020) (lf 112710479093893)) (node (lf 3288719399) (lf 136354744156214) (lf 3288719399) (lf 3288719399)) (node (lf 132506252353741) (lf 137998775926806) (lf 132506252353741) (lf 132506252353741)) (node (lf 17249018049) (lf 7305631306099873546252) (lf 17249018049) (lf 17249018049))) (node (node (lf 117110136283283) (lf 1117024659184680984) (lf 117110136283283) (lf 117110136283283)) (node (lf 172627285327898) (lf 9371927879724791709760) (lf 172627285327898) (lf 172627285327898)) (node (lf 69825498701915) (lf 138004682096678) (lf 69825498701915) (lf 69825498701915)) (node (lf 3260711) (lf 7674728321559367811092) (lf 3260711) (lf 3260711))) (node (node (lf 102814874558611) (lf 1053958872580833324) (lf 102814874558611) (lf 102814874558611)) (node (lf 125907840311491) (lf 1035947767908483158) (lf 125907840311491) (lf 125907840311491)) (node (lf 2040037) (lf 765688905285599240) (lf 2040037) (lf 2040037)) (node (lf 3375457) (lf 6272613645666841002010) (lf 3375457) (lf 3375457)))) (node (node (node (lf 872488965) (lf 981886982408585274) (lf 972888576092618790) (lf 872488965)) (node (lf 12013887651) (lf 128658162745450) (lf 12013887651) (lf 12013887651)) (node (lf 130306155323595) (lf 13556596744) (lf 130306155323595) (lf 130306155323595)) (node (lf 2023635) (lf 130849266073608) (lf 2023635) (lf 2023635))) (node (node (lf 1187975) (lf 125356406407192) (lf 972888576495386698) (lf 1187975)) (node (lf 62126769446929) (lf 1116998273186922554) (lf 62126769446929) (lf 62126769446929)) (node (lf 981901281160872082) (lf 1130496975293464602) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 3514795) (lf 972854491231944716) (lf 3514795) (lf 3514795))) (node (node (lf 30238650343447) (lf 9371783744745506291740) (lf 30238650343447) (lf 30238650343447)) (node (lf 96111964126363120197550110) (lf 1117024661869035584) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1585320401457315920) (lf 138001997414448) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3359035) (lf 7674566193072293806102) (lf 3359035) (lf 3359035))) (node (node (lf 1279039888305635348) (lf 1144039661221429292) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 47833655337027) (lf 1080989269525135450) (lf 47833655337027) (lf 47833655337027)) (node (lf 130307900137643) (lf 972858889278226440) (lf 130307900137643) (lf 130307900137643)) (node (lf 3309935) (lf 765699900402073632) (lf 3309935) (lf 3309935)))) (node (node (node (lf 188423) (lf 136352864723016) (lf 972881979022753840) (lf 188423)) (node (lf 58827831894059) (lf 8043618185729653817398) (lf 58827831894059) (lf 58827831894059)) (node (lf 5436465223) (lf 9395552268) (lf 5436465223) (lf 5436465223)) (node (lf 2040055) (lf 108857959956488) (lf 2040055) (lf 2040055))) (node (node (lf 2214731789) (lf 9371810764144247308312) (lf 2214731789) (lf 2214731789)) (node (lf 12148170901) (lf 136354744188986) (lf 12148170901) (lf 12148170901)) (node (lf 1777753) (lf 104464342564896) (lf 1777753) (lf 1777753)) (node (lf 3260687) (lf 5903633724897170210836) (lf 3260687) (lf 3260687))) (node (node (lf 48929945346069) (lf 136354743943196) (lf 48929945346069) (lf 48929945346069)) (node (lf 9371810785588751548590) (lf 1117021363870974024) (lf 9371810785588751548590) (lf 9371810785588751548590)) (node (lf 15369789603) (lf 1130534361105285182) (lf 15369789603) (lf 15369789603)) (node (lf 3162439) (lf 7305676347593705472022) (lf 3162439) (lf 3162439))) (node (node (lf 2080595991) (lf 125356809289786) (lf 2080595991) (lf 2080595991)) (node (lf 48933166964805) (lf 1053968771943579750) (lf 48933166964805) (lf 48933166964805)) (node (lf 15906676909) (lf 84664945688584) (lf 15906676909) (lf 15906676909)) (node (lf 3441023) (lf 7969849211738563002400) (lf 3441023) (lf 3441023)))) (node (node (node (lf 1155211) (lf 136354072682586) (lf 7674728344649111994430) (lf 1155211)) (node (lf 8633913990596238000266) (lf 1117002670965063734) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1712209) (lf 1130488178797658132) (lf 1712209) (lf 1712209)) (node (lf 210015244501054) (lf 6272568601973985820684) (lf 210015244501054) (lf 210015244501054))) (node (node (lf 1812127763) (lf 136349643096088) (lf 1812127763) (lf 1812127763)) (node (lf 16711606425) (lf 9371846814931498893376) (lf 16711606425) (lf 16711606425)) (node (lf 1117015867454554264) (lf 138001863180324) (lf 1117015867454554264) (lf 1117015867454554264)) (node (lf 3293467) (lf 7305631310497920057364) (lf 3293467) (lf 3293467))) (node (node (lf 14563877015) (lf 8633895976193365557292) (lf 14563877015) (lf 14563877015)) (node (lf 4765294659) (lf 1117019165116121164) (lf 4765294659) (lf 4765294659)) (node (lf 16577847527) (lf 13556760650) (lf 16577847527) (lf 16577847527)) (node (lf 3342673) (lf 7969876227838769135638) (lf 3342673) (lf 3342673))) (node (node (lf 35736342732825) (lf 1035937877538422856) (lf 35736342732825) (lf 35736342732825)) (node (lf 14027399365) (lf 9372026982006338224234) (lf 14027399365) (lf 14027399365)) (node (lf 132507192090855) (lf 87967238717448) (lf 132507192090855) (lf 132507192090855)) (node (lf 116558434197528) (lf 8781623044573571514400) (lf 116558434197528) (lf 116558434197528)))))) (node (node (node (node (node (lf 155653) (lf 136349643497496) (lf 114354578391076) (lf 155653)) (node (lf 87045020344130017658339344) (lf 125358017249356) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 58829979623499) (lf 16845553686) (lf 58829979623499) (lf 58829979623499)) (node (lf 140203907735727) (lf 107756703219720) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 42334217805837) (lf 1080987064931844192) (lf 891817186132803646) (lf 42334217805837)) (node (lf 24741897609229) (lf 136351656362038) (lf 24741897609229) (lf 24741897609229)) (node (lf 62128917192781) (lf 1130507970007253012) (lf 62128917192781) (lf 62128917192781)) (node (lf 1153061709118619886) (lf 7674521151578461880332) (lf 1153061709118619886) (lf 1153061709118619886))) (node (node (lf 10403111059) (lf 1026943870544117784) (lf 10403111059) (lf 10403111059)) (node (lf 16711590041) (lf 1035944475413495872) (lf 16711590041) (lf 16711590041)) (node (lf 52232909840411) (lf 138004682096676) (lf 52232909840411) (lf 52232909840411)) (node (lf 3178785) (lf 882786895388786708) (lf 3178785) (lf 3178785))) (node (node (lf 972865490711134356) (lf 8633913990591875072044) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 14161584323) (lf 125358957035610) (lf 14161584323) (lf 14161584323)) (node (lf 16711999717) (lf 138002668699728) (lf 16711999717) (lf 16711999717)) (node (lf 3490135) (lf 7969885235038023893014) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1204359) (lf 15302295563) (lf 118753161773094) (lf 1204359)) (node (lf 123708011454609) (lf 125358956773466) (lf 123708011454609) (lf 123708011454609)) (node (lf 8634058123378647646346) (lf 10737680392) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 202317723713584) (lf 882798990016725000) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 7527046286980976582794) (lf 1144046255204073483) (lf 7674755370644922777670) (lf 7527046286980976582794)) (node (lf 7449468971) (lf 1117021362663014454) (lf 7449468971) (lf 7449468971)) (node (lf 8855446076609906966728) (lf 1130511268676403222) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 3162371) (lf 936825693676011532) (lf 3162371) (lf 3162371))) (node (node (lf 99516339626117) (lf 1116987276057215004) (lf 99516339626117) (lf 99516339626117)) (node (lf 1126004372998078634) (lf 1053967670016032832) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 69825364451359) (lf 1130512369530224682) (lf 69825364451359) (lf 69825364451359)) (node (lf 3244331) (lf 891794096388620308) (lf 3244331) (lf 3244331))) (node (node (lf 120409073868947) (lf 136350985273388) (lf 120409073868947) (lf 120409073868947)) (node (lf 117111478853765) (lf 136354475016278) (lf 117111478853765) (lf 117111478853765)) (node (lf 2040009) (lf 936825693675814920) (lf 2040009) (lf 2040009)) (node (lf 3514795) (lf 855768595756875802) (lf 3514795) (lf 3514795)))) (node (node (node (lf 2483134469) (lf 900825487650652224) (lf 891806189405732906) (lf 2483134469)) (node (lf 1315075282931302404) (lf 1080990366486626406) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 130306155323589) (lf 138003205521416) (lf 130306155323589) (lf 130306155323589)) (node (lf 1859795) (lf 104459913379848) (lf 1859795) (lf 1859795))) (node (node (lf 1433739) (lf 1026920780799590424) (lf 1433739) (lf 1433739)) (node (lf 11216124835161333678096) (lf 9371864826031473524794) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 118761551708356) (lf 1130514567479771162) (lf 118761551708356) (lf 118761551708356)) (node (lf 3260681) (lf 7453376395475658784780) (lf 3260681) (lf 3260681))) (node (node (lf 84023517438318590189256710) (lf 8633977032190565351452) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 140200686117051) (lf 116561655021640) (lf 140200686117051) (lf 140200686117051)) (node (lf 123709622460577) (lf 138003205521456) (lf 123709622460577) (lf 123709622460577)) (node (lf 3244351) (lf 891795194289356822) (lf 3244351) (lf 3244351))) (node (node (lf 88521223348365) (lf 8855491092258906521644) (lf 88521223348365) (lf 88521223348365)) (node (lf 98530627489893313900199942) (lf 9371981937213971415130) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 9224444023324234301610) (lf 82465922400264) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3457393) (lf 972865486348124192) (lf 3457393) (lf 3457393)))) (node (node (node (lf 40133852209157) (lf 131955623518320) (lf 107758448312368) (lf 40133852209157)) (node (lf 102816082665643) (lf 1116994974383554614) (lf 102816082665643) (lf 102816082665643)) (node (lf 7449731147) (lf 1130507969470382092) (lf 7449731147) (lf 7449731147)) (node (lf 2056427) (lf 114355518177288) (lf 2056427) (lf 2056427))) (node (node (lf 5435957257) (lf 1117002668951797784) (lf 5435957257) (lf 5435957257)) (node (lf 12819292339) (lf 8855491099955487916090) (lf 12819292339) (lf 12819292339)) (node (lf 1549291054346977304) (lf 1130512368859136032) (lf 1549291054346977304) (lf 1549291054346977304)) (node (lf 3227925) (lf 7305586274501646270484) (lf 3227925) (lf 3227925))) (node (node (lf 48930482233365) (lf 9371981903129110954012) (lf 48930482233365) (lf 48930482233365)) (node (lf 1581121) (lf 1008918473160179788) (lf 1581121) (lf 1581121)) (node (lf 15772442787) (lf 138001863393348) (lf 15772442787) (lf 15772442787)) (node (lf 3342663) (lf 972859988790083606) (lf 3342663) (lf 3342663))) (node (node (lf 6375858207) (lf 981890283963367488) (lf 6375858207) (lf 6375858207)) (node (lf 48933703852101) (lf 136355147186282) (lf 48933703852101) (lf 48933703852101)) (node (lf 69826572574827) (lf 84668703784968) (lf 69826572574827) (lf 69826572574827)) (node (lf 105562176487435) (lf 882793494203629600) (lf 105562176487435) (lf 105562176487435))))) (node (node (node (node (lf 286731) (lf 918828891043889196) (lf 891820483057057828) (lf 286731)) (node (lf 88521357631641) (lf 123159530864736) (lf 88521357631641) (lf 88521357631641)) (node (lf 99740291233317385788735498) (lf 16845717546) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 140203773485231) (lf 118753161674760) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 81000834017453136398098442) (lf 1053968763756265479) (lf 936853182406590526) (lf 81000834017453136398098442)) (node (lf 11611226252) (lf 8634058111277509328950) (lf 11611226252) (lf 11611226252)) (node (lf 101553901283135817486237712) (lf 1130517865612050452) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 1148555360443678910) (lf 7010456379322219577356) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 7748434236364146507923) (lf 1053967667331678232) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 2039961) (lf 125357211172928) (lf 2039961) (lf 2039961)) (node (lf 190221619118106) (lf 138001863180326) (lf 190221619118106) (lf 190221619118106)) (node (lf 3178789) (lf 882786895388868628) (lf 3178789) (lf 3178789))) (node (node (lf 50031738707987) (lf 954873083708637228) (lf 50031738707987) (lf 50031738707987)) (node (lf 15235342531) (lf 16644866260) (lf 15235342531) (lf 15235342531)) (node (lf 16175128777) (lf 15972810846) (lf 16175128777) (lf 16175128777)) (node (lf 3440987) (lf 7969903249436533407766) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1335435) (lf 864791188308672523) (lf 936856480001851430) (lf 1335435)) (node (lf 8265006124671624773776) (lf 1144034164200161370) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 44535388921869) (lf 138000118136840) (lf 44535388921869) (lf 44535388921869)) (node (lf 17248952559) (lf 104457765781512) (lf 17248952559) (lf 17248952559))) (node (node (lf 385041) (lf 1116978479695626264) (lf 7969930297422576746566) (lf 385041)) (node (lf 12819226795) (lf 7379562422871689527354) (lf 12819226795) (lf 12819226795)) (node (lf 8855446076609906933904) (lf 1130517865746268182) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 3227907) (lf 882782497342275596) (lf 3227907) (lf 3227907))) (node (node (lf 6641530511650192507012) (lf 6863008536317934354460) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1564735) (lf 8634112159970596012096) (lf 1564735) (lf 1564735)) (node (lf 105785658228184424395685918) (lf 1130522265135022122) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3211569) (lf 972858889681436692) (lf 3211569) (lf 3211569))) (node (node (lf 8043618171440365453450) (lf 1117012565898772524) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 125908377182341) (lf 139653278580822) (lf 125908377182341) (lf 125908377182341)) (node (lf 199018987479114) (lf 720657306387382280) (lf 199018987479114) (lf 199018987479114)) (node (lf 3391851) (lf 7305793443383040573466) (lf 3391851) (lf 3391851)))) (node (node (node (lf 4630814725) (lf 1053947873035026443) (lf 8781505956480817807402) (lf 4630814725)) (node (lf 10846928735012479320070) (lf 136355146793066) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1062963875027697860) (lf 81373255860236) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 17114800375) (lf 936856480001851400) (lf 17114800375) (lf 17114800375))) (node (node (lf 1695879) (lf 8633913979596758794264) (lf 1695879) (lf 1695879)) (node (lf 12148170899) (lf 1144016568389910586) (lf 12148170899) (lf 12148170899)) (node (lf 52232775721031) (lf 137999044821018) (lf 52232775721031) (lf 52232775721031)) (node (lf 3195149) (lf 7969903243938975268876) (lf 3195149) (lf 3195149))) (node (node (lf 711652314142883974) (lf 136353670201372) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 140200686117023) (lf 136352864321608) (lf 140200686117023) (lf 140200686117023)) (node (lf 123709555343520) (lf 1130511271360757822) (lf 123709555343520) (lf 123709555343520)) (node (lf 3375425) (lf 882787994900414486) (lf 3375425) (lf 3375425))) (node (node (lf 86321998758028) (lf 9372026947921477763116) (lf 86321998758028) (lf 86321998758028)) (node (lf 927851487757353094) (lf 1117024663613866074) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 15906726117) (lf 891795194289242120) (lf 15906726117) (lf 15906726117)) (node (lf 3449251) (lf 936836688792305696) (lf 3449251) (lf 3449251)))) (node (node (node (lf 9740205138888510980100) (lf 126450683002891) (lf 108857959956528) (lf 9740205138888510980100)) (node (lf 129205167038635) (lf 8043645207327418089526) (lf 129205167038635) (lf 129205167038635)) (node (lf 14027448523) (lf 1130514566540247052) (lf 14027448523) (lf 14027448523)) (node (lf 2056429) (lf 130849266450440) (lf 2056429) (lf 2056429))) (node (node (lf 10805715085) (lf 1117004867975086104) (lf 10805715085) (lf 10805715085)) (node (lf 1499317) (lf 9372026955618059157562) (lf 1499317) (lf 1499317)) (node (lf 136903762026697) (lf 10738188320) (lf 136903762026697) (lf 136903762026697)) (node (lf 3211543) (lf 675621314274443284) (lf 3211543) (lf 3211543))) (node (node (lf 10330573011789929414664) (lf 9372026939125384740892) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 1441187619047604256) (lf 1026940575498846284) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 129757741859012) (lf 1130517868967493702) (lf 129757741859012) (lf 129757741859012)) (node (lf 3195211) (lf 7305766419586253045782) (lf 3195211) (lf 3195211))) (node (node (lf 10671579287) (lf 136352328220736) (lf 10671579287) (lf 10671579287)) (node (lf 12101460473106039095364) (lf 139654621593726) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 69826572574767) (lf 87964151709704) (lf 69826572574767) (lf 69826572574767)) (node (lf 126452897726475) (lf 7969885240535582031904) (lf 126452897726475) (lf 126452897726475))))) (node (node (node (node (lf 548899) (lf 1035922481624170540) (lf 936857579513495588) (lf 548899)) (node (lf 123708011454623) (lf 123157382692950) (lf 123708011454623) (lf 123708011454623)) (node (lf 129207314784459) (lf 2056286) (lf 129207314784459) (lf 129207314784459)) (node (lf 9372026984762366017710) (lf 3221536776) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 112710479126669) (lf 1144040757645852683) (lf 7674737355146901635140) (lf 112710479126669)) (node (lf 15839109260) (lf 1035953270835429430) (lf 15839109260) (lf 15839109260)) (node (lf 123709085573321) (lf 87970996813846) (lf 123709085573321) (lf 123709085573321)) (node (lf 17249067201) (lf 720652909414711308) (lf 17249067201) (lf 17249067201))) (node (node (lf 117108257235091) (lf 8634112137980363456536) (lf 117108257235091) (lf 117108257235091)) (node (lf 172627486793770) (lf 8486484164185122619456) (lf 172627486793770) (lf 172627486793770)) (node (lf 137453651968154) (lf 138003205521446) (lf 137453651968154) (lf 137453651968154)) (node (lf 3162407) (lf 7674701299961603538964) (lf 3162407) (lf 3162407))) (node (node (lf 85232590957989897410068490) (lf 1117004869317263404) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1613893) (lf 136355549708400) (lf 1613893) (lf 1613893)) (node (lf 1892553) (lf 720652908340805640) (lf 1892553) (lf 1892553)) (node (lf 3277151) (lf 972859989193064470) (lf 3277151) (lf 3277151)))) (node (node (node (lf 1597603) (lf 136351656796214) (lf 936857579513495590) (lf 1597603)) (node (lf 2617548835) (lf 136354475704416) (lf 2617548835) (lf 2617548835)) (node (lf 1495237412451287052) (lf 138001863180296) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 1153054011731837136) (lf 114354578391048) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 647215) (lf 900818891721736216) (lf 8781623065464292442182) (lf 647215)) (node (lf 35737416605713) (lf 1026926280639512634) (lf 35737416605713) (lf 35737416605713)) (node (lf 14295916691) (lf 1130491477735243802) (lf 14295916691) (lf 14295916691)) (node (lf 3318163) (lf 882782497342357516) (lf 3318163) (lf 3318163))) (node (node (lf 7822230220957683957892) (lf 9371765730346996776988) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 69823350956087) (lf 8855491103254022799424) (lf 69823350956087) (lf 69823350956087)) (node (lf 53332690018337) (lf 138001460478000) (lf 53332690018337) (lf 53332690018337)) (node (lf 3359031) (lf 720658406972850198) (lf 3359031) (lf 3359031))) (node (node (lf 18143888236557) (lf 1117015864433705004) (lf 18143888236557) (lf 18143888236557)) (node (lf 8412670170696942895236) (lf 139654620758102) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 131407546245347) (lf 882786895388639240) (lf 131407546245347) (lf 131407546245347)) (node (lf 3539307) (lf 7969930273233320935450) (lf 3539307) (lf 3539307)))) (node (node (node (lf 107762072780933) (lf 109960223178824) (lf 7969930282029413957674) (lf 107762072780933)) (node (lf 1400875) (lf 139654621200510) (lf 1400875) (lf 1400875)) (node (lf 1062963875027648652) (lf 87970325725196) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 17114783927) (lf 909835981346619400) (lf 17114783927) (lf 17114783927))) (node (node (lf 7600842271574581133446) (lf 1026926278357811224) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 12550824099) (lf 8855419042361449857082) (lf 12550824099) (lf 12550824099)) (node (lf 1540282755513507910) (lf 1130496975696117792) (lf 1540282755513507910) (lf 1540282755513507910)) (node (lf 3162383) (lf 8781587004781436207116) (lf 3162383) (lf 3162383))) (node (node (lf 1253401) (lf 1117012564825030684) (lf 1253401) (lf 1253401)) (node (lf 140200551833775) (lf 136354744303688) (lf 140200551833775) (lf 140200551833775)) (node (lf 15504023779) (lf 1130522266477199422) (lf 15504023779) (lf 15504023779)) (node (lf 3506497) (lf 82469680627734) (lf 3506497) (lf 3506497))) (node (node (lf 2214846487) (lf 1053942380443287606) (lf 2214846487) (lf 2214846487)) (node (lf 1035941177349128326) (lf 9371981940512506298464) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16175177933) (lf 82469680496648) (lf 16175177933) (lf 16175177933)) (node (lf 3359103) (lf 936836688792387616) (lf 3359103) (lf 3359103)))) (node (node (node (lf 221195) (lf 1008926172358901850) (lf 118753564753968) (lf 221195)) (node (lf 6862972516324592599178) (lf 8633941017687197483062) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 16040714443) (lf 137998105296908) (lf 16040714443) (lf 16040714443)) (node (lf 69826438225983) (lf 7305577262904345001996) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1204243) (lf 1008889885857857560) (lf 1204243) (lf 1204243)) (node (lf 16711688375) (lf 8043681241621995257920) (lf 16711688375) (lf 16711688375)) (node (lf 136904298930329) (lf 138000118136868) (lf 136904298930329) (lf 136904298930329)) (node (lf 3424537) (lf 6272613642368306118676) (lf 3424537) (lf 3424537))) (node (node (lf 119307280507029) (lf 136351522848812) (lf 119307280507029) (lf 119307280507029)) (node (lf 17248559265) (lf 1035953272311824460) (lf 17248559265) (lf 17248559265)) (node (lf 196819964190758) (lf 1130534361642156102) (lf 196819964190758) (lf 196819964190758)) (node (lf 3490125) (lf 7305793441184017317910) (lf 3490125) (lf 3490125))) (node (node (lf 1318945) (lf 109963243077704) (lf 1318945) (lf 1318945)) (node (lf 119310502125765) (lf 1117024664419172454) (lf 119310502125765) (lf 119310502125765)) (node (lf 69826438291535) (lf 909815090625380360) (lf 69826438291535) (lf 69826438291535)) (node (lf 864774700399067160) (lf 7969930276531855818784) (lf 864774700399067160) (lf 864774700399067160))))) (node (node (node (node (lf 1204357) (lf 1144008872681259052) (lf 114355518177316) (lf 1204357)) (node (lf 123705863938193) (lf 131953475846230) (lf 123705863938193) (lf 123705863938193)) (node (lf 129207314768067) (lf 137998641561608) (lf 129207314768067) (lf 129207314768067)) (node (lf 9372022478413690945710) (lf 114354578309128) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 112711552966797) (lf 1144042956669141003) (lf 7969930296323065118788) (lf 112711552966797)) (node (lf 4228259887) (lf 1144039661892517942) (lf 4228259887) (lf 4228259887)) (node (lf 123709085556881) (lf 1130496975025029142) (lf 123709085556881) (lf 123709085556881)) (node (lf 17248952545) (lf 7674566187574735667212) (lf 17248952545) (lf 17248952545))) (node (node (lf 99516339658901) (lf 9372026936926361485336) (lf 99516339658901) (lf 99516339658901)) (node (lf 1414164371814563866) (lf 1026943873228472384) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 69825498701911) (lf 11408900138) (lf 69825498701911) (lf 69825498701911)) (node (lf 3309863) (lf 882786897133862932) (lf 3309863) (lf 3309863))) (node (node (lf 120407060603027) (lf 136353670332460) (lf 120407060603027) (lf 120407060603027)) (node (lf 125908377182403) (lf 136354072313942) (lf 125908377182403) (lf 125908377182403)) (node (lf 1876169) (lf 76969035268104) (lf 1876169) (lf 1876169)) (node (lf 3408225) (lf 7010483408616565243930) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1409359877) (lf 981886982677020730) (lf 972891874627551270) (lf 1409359877)) (node (lf 15235113123) (lf 131956697628784) (lf 15235113123) (lf 15235113123)) (node (lf 114912724082829) (lf 138002265882632) (lf 114912724082829) (lf 114912724082829)) (node (lf 2023603) (lf 882809985133166600) (lf 2023603) (lf 2023603))) (node (node (lf 1302673) (lf 136351522684952) (lf 972891875030270032) (lf 1302673)) (node (lf 11215908654132681342992) (lf 9371810782835944980538) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 119311307530437) (lf 137999044444186) (lf 119311307530437) (lf 119311307530437)) (node (lf 3383707) (lf 76972122570764) (lf 3383707) (lf 3383707))) (node (node (lf 47830836387863) (lf 1026926278626246684) (lf 47830836387863) (lf 47830836387863)) (node (lf 96114251527134608856825886) (lf 9372026958916594040896) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 1585320401457315872) (lf 138002265882672) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3391803) (lf 7969714098252183502870) (lf 3391803) (lf 3391803))) (node (node (lf 1279038238836817932) (lf 8634112148975479734316) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 56629748359235) (lf 136354744451162) (lf 56629748359235) (lf 56629748359235)) (node (lf 131407411962059) (lf 81370168852488) (lf 131407411962059) (lf 131407411962059)) (node (lf 3342703) (lf 87964151742496) (lf 3342703) (lf 3342703)))) (node (node (node (lf 319495) (lf 112159246434380) (lf 104459913379888) (lf 319495)) (node (lf 58827831861283) (lf 8264979114614571089974) (lf 58827831861283) (lf 58827831861283)) (node (lf 6376005711) (lf 137998104838156) (lf 6376005711) (lf 6376005711)) (node (lf 2105593) (lf 1071965570347876360) (lf 2105593) (lf 2105593))) (node (node (lf 3288473613) (lf 7527172385566955733016) (lf 3288473613) (lf 3288473613)) (node (lf 12148162708) (lf 1144039662160953402) (lf 12148162708) (lf 12148162708)) (node (lf 53332287348809) (lf 1130507970812559392) (lf 53332287348809) (lf 53332287348809)) (node (lf 3293455) (lf 675621310382129172) (lf 3293455) (lf 3293455))) (node (node (lf 18143619768329) (lf 1144039660147687452) (lf 18143619768329) (lf 18143619768329)) (node (lf 9371810785588751548574) (lf 1117024662405906504) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 15772475619) (lf 108864805060676) (lf 15772475619) (lf 15772475619)) (node (lf 3211591) (lf 7674611229068567592982) (lf 3211591) (lf 3211591))) (node (node (lf 4228112411) (lf 1053944579466543162) (lf 4228112411) (lf 4228112411)) (node (lf 40136939708425) (lf 1080990369707851878) (lf 40136939708425) (lf 40136939708425)) (node (lf 15906480301) (lf 84665616777224) (lf 15906480301) (lf 15906480301)) (node (lf 3473791) (lf 855771896439357472) (lf 3473791) (lf 3473791)))) (node (node (node (lf 1269899) (lf 136354072715354) (lf 7969876249829001691198) (lf 1269899)) (node (lf 8633913991695749628042) (lf 9371846809433940754486) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 53331750412361) (lf 1130491477332590612) (lf 53331750412361) (lf 53331750412361)) (node (lf 141304358953199) (lf 675616913140924428) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 10134659219) (lf 1143997876692238360) (lf 10134659219) (lf 10134659219)) (node (lf 1581237) (lf 1026932878112030784) (lf 1581237) (lf 1581237)) (node (lf 1117012018828214424) (lf 138001997414436) (lf 1117012018828214424) (lf 1117012018828214424)) (node (lf 3375389) (lf 7674566191972782178324) (lf 3375389) (lf 3375389))) (node (node (lf 10805780629) (lf 8855256905078282829868) (lf 10805780629) (lf 10805780629)) (node (lf 5033730115) (lf 1117024662674341964) (lf 5033730115) (lf 5033730115)) (node (lf 16040911047) (lf 138002266046538) (lf 16040911047) (lf 16040911047)) (node (lf 3359063) (lf 882787996645490710) (lf 3359063) (lf 3359063))) (node (node (lf 53328528777241) (lf 1053952276047937608) (lf 53328528777241) (lf 53328528777241)) (node (lf 14564270277) (lf 1144050660498456682) (lf 14564270277) (lf 14564270277)) (node (lf 140203907735787) (lf 1071944679626637320) (lf 140203907735787) (lf 140203907735787)) (node (lf 83571944112152) (lf 108856349081636) (lf 83571944112152) (lf 83571944112152)))))) (node (node (node (node (node (lf 286725) (lf 136349643530264) (lf 118753161773092) (lf 286725)) (node (lf 87046200935750735069642768) (lf 1035940076561678412) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 58829979607107) (lf 16845586458) (lf 58829979607107) (lf 58829979607107)) (node (lf 140203773485287) (lf 108856349065224) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 80999653353768227677749252) (lf 136354475335776) (lf 8781541996272953114686) (lf 80999653353768227677749252)) (node (lf 26941055082509) (lf 1144014369366655030) (lf 26941055082509) (lf 26941055082509)) (node (lf 62128917192777) (lf 1130512368053829652) (lf 62128917192777) (lf 62128917192777)) (node (lf 9445881521099734106302) (lf 7969669056758351577100) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 14161207443) (lf 8855446045267516456984) (lf 14161207443) (lf 14161207443)) (node (lf 1581209) (lf 1053958873923010624) (lf 1581209) (lf 1581209)) (node (lf 190221820584010) (lf 138000118136870) (lf 190221820584010) (lf 190221820584010)) (node (lf 3211553) (lf 891794094777745428) (lf 3211553) (lf 3211553))) (node (node (lf 1269787) (lf 1116994973712465964) (lf 1269787) (lf 1269787)) (node (lf 15235326147) (lf 136354073313370) (lf 15235326147) (lf 15235326147)) (node (lf 15504023753) (lf 1130534362313244752) (lf 15504023753) (lf 15504023753)) (node (lf 3178841) (lf 891795195900248086) (lf 3178841) (lf 3178841)))) (node (node (node (lf 1335431) (lf 128654941151338) (lf 891817184522125350) (lf 1335431)) (node (lf 7084274890716363292816) (lf 1035947773143072858) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 8634058124478159274122) (lf 137999446966280) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1657386792661942320) (lf 891806189405683720) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 7527046286980775231620) (lf 139654620864638) (lf 7969903275824812474438) (lf 7527046286980775231620)) (node (lf 4228243495) (lf 9371999931821271629878) (lf 4228243495) (lf 4228243495)) (node (lf 8265082710607389065360) (lf 1130512368188047382) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 3187075) (lf 972854491231846412) (lf 3187075) (lf 3187075))) (node (node (lf 117108525670533) (lf 864790094971142172) (lf 117108525670533) (lf 117108525670533)) (node (lf 1126004372998078618) (lf 1080989267780304960) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 69825364418639) (lf 111062083518506) (lf 69825364418639) (lf 69825364418639)) (node (lf 3309867) (lf 7969903248337021779988) (lf 3309867) (lf 3309867))) (node (node (lf 6862900449933387776138) (lf 1026940573351362604) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 125908377247941) (lf 128658162139222) (lf 125908377247941) (lf 125908377247941)) (node (lf 1117024664420122824) (lf 972854491231649800) (lf 1117024664420122824) (lf 1117024664420122824)) (node (lf 3359079) (lf 891797393312710682) (lf 3359079) (lf 3359079)))) (node (node (node (lf 4630618117) (lf 918839886160166976) (lf 972870983906361386) (lf 4630618117)) (node (lf 160531180961796) (lf 136354878357606) (lf 160531180961796) (lf 160531180961796)) (node (lf 114912724033677) (lf 770056) (lf 114912724033677) (lf 114912724033677)) (node (lf 1859763) (lf 1071961172301299720) (lf 1859763) (lf 1859763))) (node (node (lf 1695883) (lf 1116992773347000344) (lf 1695883) (lf 1695883)) (node (lf 11216124835161333661712) (lf 136353670447162) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 118761551708308) (lf 1130517866014703642) (lf 118761551708308) (lf 118761551708308)) (node (lf 3293449) (lf 7674737324360576057356) (lf 3293449) (lf 3293449))) (node (node (lf 84023517546408279848181766) (lf 1117002669220233244) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 106115691372719) (lf 1008922878186094664) (lf 106115691372719) (lf 106115691372719)) (node (lf 141302345441441) (lf 770096) (lf 141302345441441) (lf 141302345441441)) (node (lf 3277119) (lf 936831191234150422) (lf 3277119) (lf 3277119))) (node (node (lf 720662262378037388) (lf 1117021361991925804) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 98531217785703672605851654) (lf 8855491117547673960538) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 9224435015574619766954) (lf 82466593488904) (lf 9224435015574619766954) (lf 9224435015574619766954)) (node (lf 3482023) (lf 87964151758880) (lf 3482023) (lf 3482023)))) (node (node (node (lf 40133852274697) (lf 16644735111) (lf 909835981346619440) (lf 40133852274697)) (node (lf 129204361732267) (lf 9371783759039157452854) (lf 129204361732267) (lf 129204361732267)) (node (lf 6375989319) (lf 1130511268005314572) (lf 6375989319) (lf 6375989319)) (node (lf 2056411) (lf 1071971067906097160) (lf 2056411) (lf 2056411))) (node (node (lf 3288604689) (lf 8265060162915189489688) (lf 3288604689) (lf 3288604689)) (node (lf 12819292311) (lf 1117021362931449914) (lf 12819292311) (lf 12819292311)) (node (lf 123709622493385) (lf 1130514567882424352) (lf 123709622493385) (lf 123709622493385)) (node (lf 3277077) (lf 7453160227091591118868) (lf 3277077) (lf 3277077))) (node (node (lf 48929945329673) (lf 1117021360918183964) (lf 48929945329673) (lf 48929945329673)) (node (lf 35738356162593) (lf 125358016479308) (lf 35738356162593) (lf 35738356162593)) (node (lf 8634112179769926238370) (lf 1130534361507938372) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3424585) (lf 82469680709654) (lf 3424585) (lf 3424585))) (node (node (lf 10805829787) (lf 125357211942976) (lf 10805829787) (lf 10805829787)) (node (lf 44535120437257) (lf 1144042963514409066) (lf 44535120437257) (lf 44535120437257)) (node (lf 69826572574823) (lf 87963346403336) (lf 69826572574823) (lf 69826572574823)) (node (lf 112159246352395) (lf 8781532972581023940640) (lf 112159246352395) (lf 112159246352395))))) (node (node (node (node (lf 548875) (lf 94567060389932) (lf 972885277557686308) (lf 548875)) (node (lf 106113677910173) (lf 15302557876) (lf 106113677910173) (lf 106113677910173)) (node (lf 120410416455883) (lf 2056240) (lf 120410416455883) (lf 120410416455883)) (node (lf 140203773452495) (lf 6308528136) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 81000834017453136196747268) (lf 1053968763756265483) (lf 8781587032269226901566) (lf 81000834017453136196747268)) (node (lf 15839109290) (lf 9371927874227233570870) (lf 15839109290) (lf 15839109290)) (node (lf 101553901350691461298487312) (lf 137998642167828) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 17249067257) (lf 7305604284502109274124) (lf 17249067257) (lf 17249067257))) (node (node (lf 1220629) (lf 1080989265095950360) (lf 1220629) (lf 1220629)) (node (lf 1116998272919437464) (lf 136352327450688) (lf 1116998272919437464) (lf 1116998272919437464)) (node (lf 120410684874907) (lf 138001997414438) (lf 120410684874907) (lf 120410684874907)) (node (lf 3195173) (lf 891794094777827348) (lf 3195173) (lf 3195173))) (node (node (lf 85231410240267290920763402) (lf 1117002670293975084) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 14161633475) (lf 136354878619750) (lf 14161633475) (lf 14161633475)) (node (lf 1974503) (lf 138004682096734) (lf 1974503) (lf 1974503)) (node (lf 3473755) (lf 7969930271034297679894) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1597579) (lf 900819990092513334) (lf 972885277557686310) (lf 1597579)) (node (lf 8265006124671624741008) (lf 125359359426656) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 42336231399437) (lf 16844718088) (lf 42336231399437) (lf 42336231399437)) (node (lf 16175194321) (lf 107756703318024) (lf 16175194321) (lf 16175194321))) (node (node (lf 253959) (lf 8855211858086892765208) (lf 936857580453101638) (lf 253959)) (node (lf 16040452267) (lf 864793388808405050) (lf 16040452267) (lf 16040452267)) (node (lf 8855446076609772716176) (lf 118757322850326) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 3252619) (lf 891789696731234316) (lf 3252619) (lf 3252619))) (node (node (lf 7822122132367603810436) (lf 7084369465202851627036) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 35738356244535) (lf 8855473088855513284672) (lf 35738356244535) (lf 35738356244535)) (node (lf 105785658223678075989245982) (lf 138000118562858) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3244337) (lf 7010456384819777716246) (lf 3244337) (lf 3244337))) (node (node (lf 8043618172539877081226) (lf 9371927868729675431980) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 8412670172896167502018) (lf 1053968763756265558) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 199018987479082) (lf 81366410756104) (lf 199018987479082) (lf 199018987479082)) (node (lf 3441003) (lf 7453376403172240179226) (lf 3441003) (lf 3441003)))) (node (node (node (lf 10000375941) (lf 1053947875249963072) (lf 7453376411968333201450) (lf 10000375941)) (node (lf 10847144907794593103878) (lf 1144042960293183594) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 936861435992506508) (lf 1130484879725854732) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 16712130791) (lf 972885277557686280) (lf 16712130791) (lf 16712130791))) (node (node (lf 1433759) (lf 1116994972370288664) (lf 1433759) (lf 1433759)) (node (lf 12550856883) (lf 8265123232001670463546) (lf 12550856883) (lf 12550856883)) (node (lf 52232775720983) (lf 1130534358689366042) (lf 52232775720983) (lf 52232775720983)) (node (lf 3244301) (lf 909804096851623948) (lf 3244301) (lf 3244301))) (node (node (lf 819738705199775878) (lf 125354795253788) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 140200551866551) (lf 1026940575230410824) (lf 140200551866551) (lf 140200551866551)) (node (lf 140752589619360) (lf 1130512370872401982) (lf 140752589619360) (lf 140752589619360)) (node (lf 3408193) (lf 891795194289373206) (lf 3408193) (lf 3408193))) (node (node (lf 87971467526284) (lf 1144050656337707052) (lf 87971467526284) (lf 87971467526284)) (node (lf 8486430125394151096454) (lf 9372026973210245202010) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15906726093) (lf 909809593067159560) (lf 15906726093) (lf 15906726093)) (node (lf 3187075) (lf 972865486348140576) (lf 3187075) (lf 3187075)))) (node (node (node (lf 9740205143286557491204) (lf 131950455947350) (lf 936859778536783920) (lf 9740205143286557491204)) (node (lf 102816082649251) (lf 8265006136212335362102) (lf 102816082649251) (lf 102816082649251)) (node (lf 14027448519) (lf 114358605185036) (lf 14027448519) (lf 14027448519)) (node (lf 2105581) (lf 5534689831825006821388) (lf 2105581) (lf 2105581))) (node (node (lf 14026940557) (lf 116558433796120) (lf 14026940557) (lf 14026940557)) (node (lf 16711606453) (lf 1144050657277231162) (lf 16711606453) (lf 16711606453)) (node (lf 119311307448473) (lf 137999447474208) (lf 119311307448473) (lf 119311307448473)) (node (lf 3227927) (lf 6272586620770541846548) (lf 3227927) (lf 3227927))) (node (node (lf 10330573015638421438472) (lf 1144050655263965212) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 175926222913568) (lf 1117012568046256204) (lf 175926222913568) (lf 175926222913568)) (node (lf 1892455) (lf 1130522267014070342) (lf 1892455) (lf 1892455)) (node (lf 3293515) (lf 7674701301061115166742) (lf 3293515) (lf 3293515))) (node (node (lf 12819095707) (lf 1144019870549000256) (lf 12819095707) (lf 12819095707)) (node (lf 12101460473106039095304) (lf 8855491124144743727206) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 69826438324327) (lf 855771894291628040) (lf 69826438324327) (lf 69826438324327)) (node (lf 16644104203) (lf 891800693458386976) (lf 16644104203) (lf 16644104203))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1053936880133685292) (lf 972886377069330468) (lf 77978150488493595035746308)) (node (lf 88521223381137) (lf 15302295638) (lf 88521223381137) (lf 88521223381137)) (node (lf 120410416439491) (lf 16846274670) (lf 120410416439491) (lf 120410416439491)) (node (lf 8855513644349823500462) (lf 107756703236104) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 112711552868493) (lf 1080992560946429959) (lf 7969885260326791331908) (lf 112711552868493)) (node (lf 1433647) (lf 1053967669344944182) (lf 1433647) (lf 1433647)) (node (lf 132506252353743) (lf 1130491477466808342) (lf 132506252353743) (lf 132506252353743)) (node (lf 17249018097) (lf 7010483400919983849484) (lf 17249018097) (lf 17249018097))) (node (node (lf 99516339626131) (lf 1117019161626460184) (lf 99516339626131) (lf 99516339626131)) (node (lf 172627486793754) (lf 8634058116775067467840) (lf 172627486793754) (lf 172627486793754)) (node (lf 1126020317460381850) (lf 770086) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3211559) (lf 7969849205141493235732) (lf 3211559) (lf 3211559))) (node (node (lf 102815008792731) (lf 116559775973420) (lf 102815008792731) (lf 102815008792731)) (node (lf 117111478853827) (lf 139654621462654) (lf 117111478853827) (lf 117111478853827)) (node (lf 1974501) (lf 76968229961736) (lf 1974501) (lf 1974501)) (node (lf 3318163) (lf 8781623039076013375510) (lf 3318163) (lf 3318163)))) (node (node (node (lf 7158066364012550996100) (lf 1144014369366392843) (lf 972886377069330470) (lf 7158066364012550996100)) (node (lf 2885984291) (lf 1144037462735044704) (lf 2885984291) (lf 2885984291)) (node (lf 1495239061920055308) (lf 13288128520) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 2056439) (lf 118753161773064) (lf 2056439) (lf 2056439))) (node (node (lf 81605370723245044590002182) (lf 98966247751704) (lf 7969930299621600002122) (lf 81605370723245044590002182)) (node (lf 62126769446957) (lf 8486367067296275890234) (lf 62126769446957) (lf 62126769446957)) (node (lf 14698569923) (lf 137999044345882) (lf 14698569923) (lf 14698569923)) (node (lf 3350935) (lf 891789696731316236) (lf 3350935) (lf 3350935))) (node (node (lf 7822230220957885309060) (lf 7084387479601361141788) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 69823216705591) (lf 1117021363334103104) (lf 69823216705591) (lf 69823216705591)) (node (lf 53332689952801) (lf 13153894448) (lf 53332689952801) (lf 53332689952801)) (node (lf 3408183) (lf 7231844335302459260950) (lf 3408183) (lf 3408183))) (node (node (lf 15944730714125) (lf 1035953270164340780) (lf 15944730714125) (lf 15944730714125)) (node (lf 8412670172896167501956) (lf 1035953273251348570) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 131407546245323) (lf 891794094777597960) (lf 131407546245323) (lf 131407546245323)) (node (lf 3244399) (lf 972862188216320026) (lf 3244399) (lf 3244399)))) (node (node (node (lf 1105927) (lf 1008916276754251848) (lf 891817184522125360) (lf 1105927)) (node (lf 58827831877675) (lf 7379535399074901999670) (lf 58827831877675) (lf 58827831877675)) (node (lf 1695823) (lf 1130491476795719692) (lf 1695823) (lf 1695823)) (node (lf 16577781943) (lf 936857579513495560) (lf 16577781943) (lf 16577781943))) (node (node (lf 1187857) (lf 8633941001194523066392) (lf 1187857) (lf 1187857)) (node (lf 12550824083) (lf 9371927876426256826426) (lf 12550824083) (lf 12550824083)) (node (lf 1540282755513507862) (lf 10737811488) (lf 1540282755513507862) (lf 1540282755513507862)) (node (lf 3211535) (lf 972854491634925580) (lf 3211535) (lf 3211535))) (node (node (lf 18143619768341) (lf 1026943870812553244) (lf 18143619768341) (lf 18143619768341)) (node (lf 140200551833759) (lf 8855473093253559795784) (lf 140200551833759) (lf 140200551833759)) (node (lf 15772459235) (lf 138001460740158) (lf 15772459235) (lf 15772459235)) (node (lf 3522881) (lf 765694403246637078) (lf 3522881) (lf 3522881))) (node (node (lf 4228128799) (lf 136351657132086) (lf 4228128799) (lf 4228128799)) (node (lf 1646665) (lf 1117024664016519264) (lf 1646665) (lf 1646665)) (node (lf 16175177901) (lf 1071939182068416520) (lf 16175177901) (lf 16175177901)) (node (lf 3383707) (lf 972865486348222496) (lf 3383707) (lf 3383707)))) (node (node (node (lf 352267) (lf 1035947767908483083) (lf 1071975465952673840) (lf 352267)) (node (lf 8633859947400709554314) (lf 1116998272918487094) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 16040714439) (lf 1130534357749841932) (lf 16040714439) (lf 16040714439)) (node (lf 210015244632158) (lf 5682272791614206427148) (lf 210015244632158) (lf 210015244632158))) (node (node (lf 1543675923) (lf 125354526818328) (lf 1543675923) (lf 1543675923)) (node (lf 1499289) (lf 8486403099391829803072) (lf 1499289) (lf 1499289)) (node (lf 1117015867454554312) (lf 16844718116) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3195163) (lf 7010483405318030360596) (lf 3195163) (lf 3195163))) (node (node (lf 10805780631) (lf 1144013272942362668) (lf 10805780631) (lf 10805780631)) (node (lf 140750441922720) (lf 136354744336460) (lf 140750441922720) (lf 140750441922720)) (node (lf 16040911075) (lf 1130517869235929162) (lf 16040911075) (lf 16040911075)) (node (lf 3178833) (lf 7453367393773962166294) (lf 3178833) (lf 3178833))) (node (node (lf 35736342749213) (lf 981894682009878600) (lf 35736342749213) (lf 35736342749213)) (node (lf 14027399367) (lf 1144050660230021222) (lf 14027399367) (lf 14027399367)) (node (lf 110620845065368920025317422) (lf 936836688792256520) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 900803497418096664) (lf 936836689732173856) (lf 900803497418096664) (lf 900803497418096664))))) (node (node (node (node (lf 1335429) (lf 112162266734668) (lf 118753564753956) (lf 1335429)) (node (lf 123708011454621) (lf 16644472918) (lf 123708011454621) (lf 123708011454621)) (node (lf 8043708269824413548682) (lf 10066509832) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1974385) (lf 118753161691144) (lf 1974385) (lf 1974385))) (node (node (lf 6346382602072256233604) (lf 1144042957541720170) (lf 936856480941473860) (lf 6346382602072256233604)) (node (lf 7449485359) (lf 8634112154473037873206) (lf 7449485359) (lf 7449485359)) (node (lf 132505178579089) (lf 137998776008726) (lf 132505178579089) (lf 132505178579089)) (node (lf 17248952513) (lf 7969714092754625363980) (lf 17248952513) (lf 17248952513))) (node (node (lf 117108525703317) (lf 1144050654995529752) (lf 117108525703317) (lf 117108525703317)) (node (lf 105015911276715) (lf 1117015865775882304) (lf 105015911276715) (lf 105015911276715)) (node (lf 52232909938767) (lf 138000118186026) (lf 52232909938767) (lf 52232909938767)) (node (lf 3326247) (lf 7453376399873705295892) (lf 3326247) (lf 3326247))) (node (node (lf 120409073885339) (lf 1008900880974135340) (lf 120409073885339) (lf 120409073885339)) (node (lf 117111747322053) (lf 1144034160575987798) (lf 117111747322053) (lf 117111747322053)) (node (lf 16712081609) (lf 882782497342062600) (lf 16712081609) (lf 16712081609)) (node (lf 3440993) (lf 7305631313796454940698) (lf 3440993) (lf 3440993)))) (node (node (node (lf 2483101701) (lf 1053944576446644282) (lf 114355518177318) (lf 2483101701)) (node (lf 124256760709283) (lf 16644866228) (lf 124256760709283) (lf 124256760709283)) (node (lf 130305886871749) (lf 13959299080) (lf 130305886871749) (lf 130305886871749)) (node (lf 2056419) (lf 891817184522125320) (lf 2056419) (lf 2056419))) (node (node (lf 1433745) (lf 6863008534118911098904) (lf 8781623070961850581072) (lf 1433745)) (node (lf 11216124835161333678124) (lf 1117002671233499194) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 119311307530389) (lf 1130507970409906202) (lf 119311307530389) (lf 119311307530389)) (node (lf 3178761) (lf 7305793435686459179020) (lf 3178761) (lf 3178761))) (node (node (lf 47832447000599) (lf 1116998271173656604) (lf 47832447000599) (lf 47832447000599)) (node (lf 96114251527134608588390430) (lf 1144050657679884352) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 1585320401457250336) (lf 13959299120) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3440955) (lf 765694402843934742) (lf 3440955) (lf 3440955))) (node (node (lf 88521223397525) (lf 8855473077860397006892) (lf 88521223397525) (lf 88521223397525)) (node (lf 47834058006599) (lf 1144039664308437082) (lf 47834058006599) (lf 47834058006599)) (node (lf 131407411765419) (lf 1071938082556772360) (lf 131407411765419) (lf 131407411765419)) (node (lf 3375473) (lf 855771894291660832) (lf 3375473) (lf 3375473)))) (node (node (node (lf 581639) (lf 1008918475777507404) (lf 891820483057057840) (lf 581639)) (node (lf 90067113590792198824411146) (lf 1026922981836144694) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 7449747535) (lf 1130496974353940492) (lf 7449747535) (lf 7449747535)) (node (lf 17249018073) (lf 936859778536783880) (lf 17249018073) (lf 17249018073))) (node (node (lf 5435957261) (lf 954873082366459928) (lf 5435957261) (lf 5435957261)) (node (lf 1499191) (lf 8634112156672061128762) (lf 1499191) (lf 1499191)) (node (lf 53332287348761) (lf 107762877497376) (lf 53332287348761) (lf 53332287348761)) (node (lf 3326223) (lf 675621310516346900) (lf 3326223) (lf 3326223))) (node (node (lf 48930482233367) (lf 8634112140179386712092) (lf 48930482233367) (lf 48930482233367)) (node (lf 9371810785588751483038) (lf 1144050658216755272) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 15504007363) (lf 1130512371275055172) (lf 15504007363) (lf 15504007363)) (node (lf 3227975) (lf 882787994900496406) (lf 3227975) (lf 3227975))) (node (node (lf 6375596059) (lf 136351925567546) (lf 6375596059) (lf 6375596059)) (node (lf 48933703852103) (lf 136354878750822) (lf 48933703852103) (lf 48933703852103)) (node (lf 8855504637150434525356) (lf 882790193923571720) (lf 8855504637150434525356) (lf 8855504637150434525356)) (node (lf 3506559) (lf 7305793446681575456800) (lf 3506559) (lf 3506559)))) (node (node (node (lf 1400971) (lf 1144034161180262490) (lf 7453376422963449479230) (lf 1400971)) (node (lf 1417261) (lf 1026932877440942134) (lf 1417261) (lf 1417261)) (node (lf 62127843434569) (lf 137998641709076) (lf 62127843434569) (lf 62127843434569)) (node (lf 141304358953151) (lf 7231799293808627335180) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 10403094675) (lf 1026940572009185304) (lf 10403094675) (lf 10403094675)) (node (lf 16711688373) (lf 8486421113790339317824) (lf 16711688373) (lf 16711688373)) (node (lf 1117015867454455960) (lf 138002265882660) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 3391773) (lf 7969714097152671875092) (lf 3391773) (lf 3391773))) (node (node (lf 119307817394325) (lf 1116992774689177644) (lf 119307817394325) (lf 119307817394325)) (node (lf 5033746499) (lf 1144050658485190732) (lf 5033746499) (lf 5033746499)) (node (lf 16577781959) (lf 1130534361910591562) (lf 16577781959) (lf 16577781959)) (node (lf 3408215) (lf 8781532967083465801750) (lf 3408215) (lf 3408215))) (node (node (lf 53328528777233) (lf 1080973873812209736) (lf 53328528777233) (lf 53328528777233)) (node (lf 14564335817) (lf 1144050660901109872) (lf 14564335817) (lf 14564335817)) (node (lf 132507192090831) (lf 2550431752) (lf 132507192090831) (lf 132507192090831)) (node (lf 1008889888475185176) (lf 891806189405683748) (lf 1008889888475185176) (lf 1008889888475185176)))))) (node (node (node (node (node (lf 548869) (lf 136349911965724) (lf 891817184522125348) (lf 548869)) (node (lf 87046201075363972919787536) (lf 1080976072835465292) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 99739700883462732043010058) (lf 2056228) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 131407411994799) (lf 111055640756232) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 81000833945388945089052676) (lf 1144037459715145824) (lf 7969903271426765963326) (lf 81000833945388945089052676)) (node (lf 1351106279510458380) (lf 8265123229802647207990) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 53331750363153) (lf 1130514567077117972) (lf 53331750363153) (lf 53331750363153)) (node (lf 1153061709118619838) (lf 693631310979350540) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 12013756563) (lf 1117015863091527704) (lf 12013756563) (lf 12013756563)) (node (lf 2040001) (lf 1080980471687282752) (lf 2040001) (lf 2040001)) (node (lf 190221820583962) (lf 16844718118) (lf 190221820583962) (lf 190221820583962)) (node (lf 3244321) (lf 936830091722539028) (lf 3244321) (lf 3244321))) (node (node (lf 50031738724379) (lf 9371783753541599313964) (lf 50031738724379) (lf 50031738724379)) (node (lf 13624729795) (lf 136354475966560) (lf 13624729795) (lf 13624729795)) (node (lf 1892581) (lf 14496284760) (lf 1892581) (lf 1892581)) (node (lf 3359067) (lf 8781541974282720559126) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1597575) (lf 16644472843) (lf 972881979022753830) (lf 1597575)) (node (lf 8264866511433774596240) (lf 1080983769416859738) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 1679437) (lf 16844619784) (lf 1679437) (lf 1679437)) (node (lf 202317723467824) (lf 936842186350477320) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 139275) (lf 810733705034432536) (lf 909835982688829510) (lf 139275)) (node (lf 7449468967) (lf 1117024661197946934) (lf 7449468967) (lf 7449468967)) (node (lf 8855378520966094717072) (lf 1130514567211335702) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 3195139) (lf 1071933684510392332) (lf 3195139) (lf 3195139))) (node (node (lf 117110136348821) (lf 1008905283047260188) (lf 117110136348821) (lf 117110136348821)) (node (lf 1126004372998013082) (lf 136354744238144) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 105784551419033653416149022) (lf 1130514568553513002) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3391789) (lf 7969930269934786052116) (lf 3391789) (lf 3391789))) (node (node (lf 8043492070650799079562) (lf 8486484153190006341676) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 117111747289221) (lf 131956697071702) (lf 117111747289221) (lf 117111747289221)) (node (lf 1925227) (lf 76972122275848) (lf 1925227) (lf 1925227)) (node (lf 3424615) (lf 7969849208440028119066) (lf 3424615) (lf 3424615)))) (node (node (node (lf 2483200005) (lf 116561118552128) (lf 93464796987434) (lf 2483200005)) (node (lf 160531650748420) (lf 1144040761269928038) (lf 160531650748420) (lf 160531650748420)) (node (lf 130306155323533) (lf 16845094920) (lf 130306155323533) (lf 130306155323533)) (node (lf 1728691) (lf 891820483057057800) (lf 1728691) (lf 1728691))) (node (node (lf 1302663) (lf 9371765728147973521432) (lf 1302663) (lf 1302663)) (node (lf 12550840499) (lf 981886979388653626) (lf 12550840499) (lf 12550840499)) (node (lf 117112082825364) (lf 118757591285786) (lf 117112082825364) (lf 117112082825364)) (node (lf 3326217) (lf 7969885229540465754124) (lf 3326217) (lf 3326217))) (node (node (lf 84023517546408279781031942) (lf 1026932875696111644) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 140200686117047) (lf 136353670561864) (lf 140200686117047) (lf 140200686117047)) (node (lf 141302345375905) (lf 16845094960) (lf 141302345375905) (lf 141302345375905)) (node (lf 3309887) (lf 972859988789985302) (lf 3309887) (lf 3309887))) (node (node (lf 87971467575444) (lf 9371999926323713490988) (lf 87971467575444) (lf 87971467575444)) (node (lf 98531217821735768226848774) (lf 1117021365078933594) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 9224444022773874507946) (lf 855766396733407240) (lf 9224444022773874507946) (lf 9224444022773874507946)) (node (lf 3539313) (lf 882793492458553376) (lf 3539313) (lf 3539313)))) (node (node (node (lf 9739988966106397196292) (lf 119855827861590) (lf 936857579513495600) (lf 9739988966106397196292)) (node (lf 102815948431523) (lf 7379562420672666271798) (lf 102815948431523) (lf 102815948431523)) (node (lf 7449731143) (lf 108861046964236) (lf 7449731143) (lf 7449731143)) (node (lf 2056379) (lf 118753564753928) (lf 2056379) (lf 2056379))) (node (node (lf 5436088337) (lf 1026932875427676184) (lf 5436088337) (lf 5436088337)) (node (lf 16577454263) (lf 9371999934020294885434) (lf 16577454263) (lf 16577454263)) (node (lf 136904298930389) (lf 1130517866417356832) (lf 136904298930389) (lf 136904298930389)) (node (lf 3293461) (lf 7674521155976508391444) (lf 3293461) (lf 3293461))) (node (node (lf 48930482233353) (lf 9371999917527620468764) (lf 48930482233353) (lf 48930482233353)) (node (lf 175926223028272) (lf 136353132757068) (lf 175926223028272) (lf 175926223028272)) (node (lf 15369789637) (lf 1130514570432561222) (lf 15369789637) (lf 15369789637)) (node (lf 3457353) (lf 1071939182068629526) (lf 3457353) (lf 3457353))) (node (node (lf 10805829783) (lf 1035933479491911744) (lf 10805829783) (lf 10805829783)) (node (lf 48933166948361) (lf 136355549839472) (lf 48933166948361) (lf 48933166948361)) (node (lf 62129856897103) (lf 87963480621064) (lf 62129856897103) (lf 62129856897103)) (node (lf 9060401163) (lf 7453376406470775062560) (lf 9060401163) (lf 9060401163))))) (node (node (node (node (lf 286739) (lf 1008900883591462956) (lf 107758448312356) (lf 286739)) (node (lf 123705863954589) (lf 16644735156) (lf 123705863954589) (lf 123705863954589)) (node (lf 120410282221763) (lf 16845881406) (lf 120410282221763) (lf 120410282221763)) (node (lf 140203773452463) (lf 130849265975304) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 86321394720901) (lf 1080990363466727526) (lf 972881979425620030) (lf 86321394720901)) (node (lf 129753983303820) (lf 8634085132875273601078) (lf 129753983303820) (lf 129753983303820)) (node (lf 101553901350691461298454544) (lf 1130534358286712852) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 17249067249) (lf 720652908743622668) (lf 17249067249) (lf 17249067249))) (node (node (lf 10182728842672787832836) (lf 136354743910424) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 1531963) (lf 1144019866924793920) (lf 1531963) (lf 1531963)) (node (lf 137453652033738) (lf 138002265882662) (lf 137453652033738) (lf 137453652033738)) (node (lf 3227941) (lf 936830091722620948) (lf 3227941) (lf 3227941))) (node (node (lf 85232590831888008332066826) (lf 8265060173910305767468) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 15235375299) (lf 1080992567657365610) (lf 15235375299) (lf 15235375299)) (node (lf 16711999689) (lf 675616911396012040) (lf 16711999689) (lf 16711999689)) (node (lf 3490139) (lf 936831192174034966) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1335443) (lf 1053942377423388726) (lf 107758448312358) (lf 1335443)) (node (lf 8265006124671490523280) (lf 1053965470187470944) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 44535388872717) (lf 138001460477960) (lf 44535388872717) (lf 44535388872717)) (node (lf 16175177937) (lf 108856349163528) (lf 16175177937) (lf 16175177937))) (node (node (lf 385055) (lf 1116987275788779544) (lf 8781587036667273412678) (lf 385055)) (node (lf 16040583343) (lf 8043645209526441345082) (lf 16040583343) (lf 16040583343)) (node (lf 14698586323) (lf 137998776385558) (lf 14698586323) (lf 14698586323)) (node (lf 3285391) (lf 972854491231862796) (lf 3285391) (lf 3285391))) (node (node (lf 7822230220957885309074) (lf 1026920781068025884) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 35738356244511) (lf 1117019164310814784) (lf 35738356244511) (lf 35738356244511)) (node (lf 1843297) (lf 1130534359763107882) (lf 1843297) (lf 1843297)) (node (lf 3260721) (lf 7305604289999667413014) (lf 3260721) (lf 3260721))) (node (node (lf 1286173) (lf 8486511174787770613804) (lf 1286173) (lf 1286173)) (node (lf 7822338331541218279556) (lf 136355146186838) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1630363545428901930) (lf 81367081844744) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 3457387) (lf 7674737332057157451802) (lf 3457387) (lf 3457387)))) (node (node (node (lf 13221601413) (lf 136352327884864) (lf 7674737340853250474026) (lf 13221601413)) (node (lf 10847144912193109417990) (lf 136355549446256) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 1062963875027697804) (lf 82472767504396) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 16712130743) (lf 107758448312328) (lf 16712130743) (lf 16712130743))) (node (node (lf 1695903) (lf 9371783742546483036184) (lf 1695903) (lf 1695903)) (node (lf 12282388643) (lf 8486484160886587736122) (lf 12282388643) (lf 12282388643)) (node (lf 48934106488855) (lf 137999446999072) (lf 48934106488855) (lf 48934106488855)) (node (lf 3293453) (lf 7969930265536739541004) (lf 3293453) (lf 3293453))) (node (node (lf 819742003801809030) (lf 136349911531548) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 140200551866543) (lf 9371927884122838220872) (lf 140200551866543) (lf 140200551866543)) (node (lf 140752589553824) (lf 1130514569895690302) (lf 140752589553824) (lf 140752589553824)) (node (lf 3440961) (lf 936831191234166806) (lf 3440961) (lf 3440961))) (node (node (lf 1302559) (lf 864791196093382710) (lf 1302559) (lf 1302559)) (node (lf 1035937878814244998) (lf 1144050659424714842) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 15906726061) (lf 936831191234035720) (lf 15906726061) (lf 15906726061)) (node (lf 3219847) (lf 882793492458635296) (lf 3219847) (lf 3219847)))) (node (node (node (lf 9740205143287027277830) (lf 16644104278) (lf 972888576092618800) (lf 9740205143287027277830)) (node (lf 129205167055019) (lf 1026926280371077174) (lf 129205167055019) (lf 129205167055019)) (node (lf 16040730831) (lf 1130517865075179532) (lf 16040730831) (lf 16040730831)) (node (lf 17181917420) (lf 6272559594774731063308) (lf 17181917420) (lf 17181917420))) (node (node (lf 14027071633) (lf 1008922874964869144) (lf 14027071633) (lf 14027071633)) (node (lf 1581239) (lf 7527172407557188288576) (lf 1581239) (lf 1581239)) (node (lf 136903762026649) (lf 1130534359092019232) (lf 136903762026649) (lf 136903762026649)) (node (lf 3277079) (lf 7010456383720266088468) (lf 3277079) (lf 3277079))) (node (node (lf 88520954929301) (lf 900818893063913516) (lf 88520954929301) (lf 88520954929301)) (node (lf 12953575585) (lf 1117015866581188684) (lf 12953575585) (lf 12953575585)) (node (lf 61029808136231) (lf 13288325190) (lf 61029808136231) (lf 61029808136231)) (node (lf 3391821) (lf 7969849206241004863510) (lf 3391821) (lf 3391821))) (node (node (lf 12819095703) (lf 918844287226576968) (lf 12819095703) (lf 12819095703)) (node (lf 12101460473106039078920) (lf 1117021365884239974) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 61030076833871) (lf 882793492458504200) (lf 61030076833871) (lf 61030076833871)) (node (lf 702645113813434392) (lf 8781541979780278698016) (lf 702645113813434392) (lf 702645113813434392))))) (node (node (node (node (lf 1106053) (lf 136350985674796) (lf 108857959956516) (lf 1106053)) (node (lf 123705863938201) (lf 126455917625430) (lf 123705863938201) (lf 123705863938201)) (node (lf 129206509461699) (lf 137998104625160) (lf 129206509461699) (lf 129206509461699)) (node (lf 9372026984762365821102) (lf 108856349081608) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 95118293049477) (lf 136355146457194) (lf 891820484667686980) (lf 95118293049477)) (node (lf 3288719403) (lf 1080989267109216310) (lf 3288719403) (lf 3288719403)) (node (lf 123709085556937) (lf 137998775910422) (lf 123709085556937) (lf 123709085556937)) (node (lf 17249018081) (lf 7231844329804901122060) (lf 17249018081) (lf 17249018081))) (node (node (lf 117108525670547) (lf 1117021360649748504) (lf 117108525670547) (lf 117108525670547)) (node (lf 1414164371814563866) (lf 1117012567240949824) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 53332690034775) (lf 16845094950) (lf 53332690034775) (lf 53332690034775)) (node (lf 3227943) (lf 7305793440084505690132) (lf 3227943) (lf 3227943))) (node (node (lf 120407194837147) (lf 1035944474071318572) (lf 120407194837147) (lf 120407194837147)) (node (lf 117111747289283) (lf 125358956036182) (lf 117111747289283) (lf 117111747289283)) (node (lf 16711983305) (lf 76968364179464) (lf 16711983305) (lf 16711983305)) (node (lf 3342687) (lf 720660605190799386) (lf 3342687) (lf 3342687)))) (node (node (node (lf 1089541) (lf 864793387331960843) (lf 108857959956518) (lf 1089541)) (node (lf 2886000675) (lf 126459139489894) (lf 2886000675) (lf 2886000675)) (node (lf 114912724082885) (lf 138001997414408) (lf 114912724082885) (lf 114912724082885)) (node (lf 2023651) (lf 6308626440) (lf 2023651) (lf 2023651))) (node (node (lf 1187979) (lf 1008905282778824728) (lf 936859779476357194) (lf 1187979)) (node (lf 62125695672337) (lf 8633941019886220738618) (lf 62125695672337) (lf 62125695672337)) (node (lf 14698569875) (lf 137999044362266) (lf 14698569875) (lf 14698569875)) (node (lf 3482023) (lf 936825693676109836) (lf 3482023) (lf 3482023))) (node (node (lf 1237015) (lf 1026922980091314204) (lf 1237015) (lf 1237015)) (node (lf 69823216705567) (lf 9371999937318829768768) (lf 69823216705567) (lf 69823216705567)) (node (lf 53332287299617) (lf 138001863180336) (lf 53332287299617) (lf 53332287299617)) (node (lf 3424567) (lf 7305631311597431685142) (lf 3424567) (lf 3424567))) (node (node (lf 18143888187405) (lf 136354744074284) (lf 18143888187405) (lf 18143888187405)) (node (lf 1630279) (lf 1053967671760863322) (lf 1630279) (lf 1630279)) (node (lf 131407546245291) (lf 936830091722391560) (lf 131407546245291) (lf 131407546245291)) (node (lf 3285391) (lf 87963480653856) (lf 3285391) (lf 3285391)))) (node (node (node (lf 73735) (lf 125357748445256) (lf 909831583300042800) (lf 73735)) (node (lf 32438747488291) (lf 837769592020877366) (lf 32438747488291) (lf 32438747488291)) (node (lf 5436465227) (lf 137998104821772) (lf 5436465227) (lf 5436465227)) (node (lf 1144050661371723958) (lf 972886377069330440) (lf 1144050661371723958) (lf 1144050661371723958))) (node (node (lf 1140957193) (lf 1116998270905221144) (lf 1140957193) (lf 1140957193)) (node (lf 6863008549520194945170) (lf 9371954898024021098554) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1540279456911376406) (lf 137999447097376) (lf 1540279456911376406) (lf 1540279456911376406)) (node (lf 3244303) (lf 8781623033578455236620) (lf 3244303) (lf 3244303))) (node (node (lf 13745439023113) (lf 1117015863359963164) (lf 13745439023113) (lf 13745439023113)) (node (lf 7084410014100092207262) (lf 1117019164847685704) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 15369789635) (lf 130854635290686) (lf 15369789635) (lf 15369789635)) (node (lf 3547567) (lf 7010528442413815775254) (lf 3547567) (lf 3547567))) (node (node (lf 6375612447) (lf 900822192135667770) (lf 6375612447) (lf 6375612447)) (node (lf 44535120453701) (lf 1144050659827368032) (lf 44535120453701) (lf 44535120453701)) (node (lf 15906676941) (lf 720660604922314760) (lf 15906676941) (lf 15906676941)) (node (lf 3408255) (lf 7674701306558673305632) (lf 3408255) (lf 3408255)))) (node (node (node (lf 614411) (lf 1053962166686400519) (lf 7305793463174249873470) (lf 614411)) (node (lf 8633913991695816810634) (lf 8265042165009354391606) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 1071971074416656582) (lf 1130485979774369812) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 210015244632126) (lf 675616912335618060) (lf 210015244632126) (lf 210015244632126))) (node (node (lf 1812111379) (lf 1080947480969527320) (lf 1812111379) (lf 1812111379)) (node (lf 2039991) (lf 1117002671636152384) (lf 2039991) (lf 2039991)) (node (lf 1008925627771322520) (lf 138001460477988) (lf 1008925627771322520) (lf 1008925627771322520)) (node (lf 3277083) (lf 7231844334202947633172) (lf 3277083) (lf 3277083))) (node (node (lf 119307817394327) (lf 1026920782141767724) (lf 119307817394327) (lf 119307817394327)) (node (lf 1597507) (lf 1144039663368912972) (lf 1597507) (lf 1597507)) (node (lf 15504007367) (lf 1130522267282505802) (lf 15504007367) (lf 15504007367)) (node (lf 3244369) (lf 7674728322658879438870) (lf 3244369) (lf 3244369))) (node (node (lf 53328528793629) (lf 125357748813896) (lf 53328528793629) (lf 53328528793629)) (node (lf 14564270279) (lf 1117024664687607914) (lf 14564270279) (lf 14564270279)) (node (lf 110621361578709332299202606) (lf 972865486348091400) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (node (lf 918817895927611416) (lf 972865486751203360) (lf 918817895927611416) (lf 918817895927611416))))) (node (node (node (node (lf 1597573) (lf 14228553863) (lf 104457765781542) (lf 1597573)) (node (lf 123705863905425) (lf 139650057355350) (lf 123705863905425) (lf 123705863905425)) (node (lf 8634004080183119200394) (lf 137998775795720) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 62129856716849) (lf 6308544520) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 7526974222789667537028) (lf 136355549077616) (lf 972885277960503364) (lf 7526974222789667537028)) (node (lf 3154468903) (lf 1117019163639726134) (lf 3154468903) (lf 3154468903)) (node (lf 123709085524113) (lf 1130507970141470742) (lf 123709085524113) (lf 123709085524113)) (node (lf 17248821441) (lf 720652912501719052) (lf 17248821441) (lf 17248821441))) (node (node (lf 117108257235077) (lf 8264916049926136627228) (lf 117108257235077) (lf 117108257235077)) (node (lf 105015911276699) (lf 9371954901322555981888) (lf 105015911276699) (lf 105015911276699)) (node (lf 69825364451415) (lf 1130507971483648042) (lf 69825364451415) (lf 69825364451415)) (node (lf 3162411) (lf 7674737328758622568468) (lf 3162411) (lf 3162411))) (node (node (lf 120407194820755) (lf 125355868995628) (lf 120407194820755) (lf 120407194820755)) (node (lf 125907840344261) (lf 125359358738518) (lf 125907840344261) (lf 125907840344261)) (node (lf 2040049) (lf 891789696731021320) (lf 2040049) (lf 2040049)) (node (lf 3473761) (lf 891797393312612378) (lf 3473761) (lf 3473761)))) (node (node (node (lf 4630585349) (lf 1053944576715079738) (lf 118753564753958) (lf 4630585349)) (node (lf 1315075282931302404) (lf 139653279023230) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 112713566560397) (lf 138002668584968) (lf 112713566560397) (lf 112713566560397)) (node (lf 2056403) (lf 936853181466918920) (lf 2056403) (lf 2056403))) (node (node (lf 1695889) (lf 7084369463003828371480) (lf 1071975465952723032) (lf 1695889)) (node (lf 11216124826914795126800) (lf 9371846811632964010042) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 117112149942421) (lf 1130511268944838682) (lf 117112149942421) (lf 117112149942421)) (node (lf 3211529) (lf 7969876222341210996748) (lf 3211529) (lf 3211529))) (node (node (lf 47832447049751) (lf 9371810766343270563868) (lf 47832447049751) (lf 47832447049751)) (node (lf 106115691405487) (lf 8486421118188385828936) (lf 106115691405487) (lf 106115691405487)) (node (lf 1585320401054597152) (lf 138002668585008) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3473723) (lf 82466593603606) (lf 3473723) (lf 3473723))) (node (node (lf 88521223397517) (lf 1117019162968637484) (lf 88521223397517) (lf 88521223397517)) (node (lf 56630151028807) (lf 8634112174264247173210) (lf 56630151028807) (lf 56630151028807)) (node (lf 9224444023324234498250) (lf 720658405899026440) (lf 9224444023324234498250) (lf 9224444023324234498250)) (node (lf 3408241) (lf 882793492458536992) (lf 3408241) (lf 3408241)))) (node (node (node (lf 1237127) (lf 1035940073541779532) (lf 936856480001851440) (lf 1237127)) (node (lf 90068884478223274941366282) (lf 8486340043499488362550) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5302214727) (lf 9395634188) (lf 5302214727) (lf 5302214727)) (node (lf 2040025) (lf 111056983244808) (lf 2040025) (lf 2040025))) (node (node (lf 2214731785) (lf 8265042148516679974936) (lf 2214731785) (lf 2214731785)) (node (lf 34638307581975) (lf 8855473085556978401338) (lf 34638307581975) (lf 34638307581975)) (node (lf 48934106505241) (lf 1130511269347491872) (lf 48934106505241) (lf 48934106505241)) (node (lf 3178773) (lf 675621311187435540) (lf 3178773) (lf 3178773))) (node (node (lf 48929945346057) (lf 8855473069064303984668) (lf 48929945346057) (lf 48929945346057)) (node (lf 9371810785588483047582) (lf 125358554316876) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 15504007331) (lf 114362363281476) (lf 15504007331) (lf 15504007331)) (node (lf 3260743) (lf 891795194289455126) (lf 3260743) (lf 3260743))) (node (node (lf 4228112407) (lf 900825490670551104) (lf 4228112407) (lf 4228112407)) (node (lf 44535120453641) (lf 1144040764491153510) (lf 44535120453641) (lf 44535120453641)) (node (lf 1957999) (lf 891797393312530440) (lf 1957999) (lf 1957999)) (node (lf 3539327) (lf 7674728328156437577760) (lf 3539327) (lf 3539327)))) (node (node (node (lf 1663115) (lf 1144034161448697946) (lf 7674737351848366751806) (lf 1663115)) (node (lf 26941055131685) (lf 1117004869988352054) (lf 26941055131685) (lf 26941055131685)) (node (lf 53331750395977) (lf 1130496974890811412) (lf 53331750395977) (lf 53331750395977)) (node (lf 141304358887615) (lf 7305586270103599759372) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 12013707411) (lf 1117012564556595224) (lf 12013707411) (lf 12013707411)) (node (lf 1482905) (lf 1117004870659440704) (lf 1482905) (lf 1482905)) (node (lf 9150593986187708924056) (lf 138002668584996) (lf 9150593986187708924056) (lf 9150593986187708924056)) (node (lf 3473693) (lf 720657310548230164) (lf 3473693) (lf 3473693))) (node (node (lf 14563877013) (lf 7084387488397454164012) (lf 14563877013) (lf 14563877013)) (node (lf 13356277955) (lf 123159530176598) (lf 13356277955) (lf 13356277955)) (node (lf 1108016365720846534) (lf 118761215164496) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3424599) (lf 7453376400973216923670) (lf 3424599) (lf 3424599))) (node (node (lf 53330676293661) (lf 136352865091656) (lf 53330676293661) (lf 53330676293661)) (node (lf 972891882211819716) (lf 2056200) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 140203907735783) (lf 93461307228168) (lf 140203907735783) (lf 140203907735783)) (node (lf 1035911486239457304) (lf 972870983906312228) (lf 1035911486239457304) (lf 1035911486239457304)))))))
set_option maxRecDepth 524288 in
private def p35457 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1ab435e875d2337466c03551d7816a0f1436b91d58f921d728dcc1ef1396199c330835d06c20d8c16e82c30e521a943698713016a093c8dc51d383de017c172814ea39f168c5f951c98e361e543b051c58cce198c5f68adf04aa0afa8dec05b00ba34328dcc189196d453e1269141846209ea89dc2370499029e89d80a7185a037c8a18cd693870fd41e846af80f21994331914e814f44ec06a80a91386305468382a700b6327405391cf1a3a08dc61680df19ae45ec8a08cbb049603e438c86af0dde05040a9815719020dbc0e18224a36b095456f40a7a27602a40538c15237a341c15381e9236946de1be84d1079144ee60a91bd1a0e0a9c89d81cf03de07b40f48cbb00e646d289dc9c300f2341c60a91c9239e34748e880c901a246dc89d91c4a36f08dc8de82a700b619943318661139632ec8db824d0ada15bc69c90fb237234ec05a85a90daa1aa43b58d470a062f2420585e506ee2f142d083cca36f272c65d91bd054e016c8db8716a3a3199c33091cca36f1ab436b91b70169473e3338661055647361ae82ef06c1472e2b783c4a393199c331807300ea32ec68e91270556471e017827aa38b46f4153805b016a1b5c3568717238245048da51c180b6199c331824b227a08c468e9195855609ea8a0c6670cc20b748a0513b80f244ec8ca91bfa2f6335a4e1cc15237a341c153805b22e631848a880711a3a46fc8e291c1138602d289dc1d103a632ec89d8c9ca38b08dc03882a700b6199433186d50dae1aa435687210e2e09342b78d3921f634ec2d4825f23870a0c67a51bfa37e199c330835918c203641b78cd6a37f341c8b991511a3a08dc6308c15237a0a9c02d82dd04961c5c35686d7237e470603881cf03d202d406c8cd6a37f341c8b991511a3a08dc153805b05ba092c38b86ad0dae318403891bd138602d406b8c2ca37b1994331846308ce46ee69d90fb1a71270e4e191b9939632ec8dbc1dd1a8d272e03d913a938732740f08d469037198c33089bd1396270a409c6630cc2206c40a85ed1025272e2f689caa36b335c67a8c2d231632728d9d0fb1ae146c607980f922c232e28d7ccc121f6330a8d6c06700060502160c2c1016946ae04282bb23531b2c8d3c7cf0e55469623580d2a33f467c05a4b3b8f921bb2596c6630cc22cec59985ed1659468e37691a18f921b5a8cfc6d9233b43bc0a042c18db60b04398c6b30e61466e00383c4a33301cc03a8cb8a32f03a40708c3ea32346448c9827f232b32ec0ec8c9ca32732e40ec8c9aa323325c0ec8cb4a31f01e40e1912ea31b1f34374518b80b200f406f815b2313019c8c3c0b5226744cc35e518589a2051a37bc7b70ded33e667c8c2707b633ea8c1c2dd06c645e28c0c29900b6199c33080b522721b5c1b186ad06b21c5c16e824aa2ff44f41b182dd06b145568aa8712a2fb44e48968d8ca2f706fc8b35179857643e412551778f9a1c4a8bac7cf0de945ce3358292a2e3109c332866321f610fc21d8d731aca36141bc83d722da36328b7c7cd0eb145b622c805d03ba02d436986d70d4a1ab43ba875d0912145c1e1516b8f9e1b528b4c7030409459e333866522cb01ec0d45131a26206cc03c8c74a2c7199c33081e906de0d728b0c1ed224d457e07d8148a27f039489f805b04061c0c38387090d4a1ab435786d30e261b0439780b5049a01bc03382c30ada0efc23e803f1ae6361486d8d64a2bb016c0ad814104961bbc8adc7b70e3145660a0806722af1ba48aac7cd0d791b863e786e0a2a7109c20351518cce198c8a2c07d2289453e21d8420a29b1bc411b824b22971acc38d51498fae1eae3e887aaa28f1c6c05a86b30db544ee3338665227545161558276a287199c33082e522830dbc1ac513f839e199c33281d103a63334658807b227502b605780ad227b08dc125513b820606b289cc2bb226f02d489ac72922671f343695131835e06c40d98c8f18ea44be026809ca25b1994331846508c244ae6b990fb1af91f0e3338661017602f41b046b78d6e1f0a894c51f1345449e333866506b701ec0d6435986b603341ac5125873a130a891c1fb0a7544860c381b88e970f0426946bb8d761d2a35cc7a10d721d4c1b4511f8d761d2c1b4511d86d2446e17087338e961f543995119842a04740e351178bca0f04857511589b60f048595113827a0b82888c6610c961a123a0c78f0f461d023c3c7d50f0d1dee3ea877aa21f199c192832705a609d2886c02f00621592885c09304360722884c4dd220f04f426a5105855609ca881c5d7074a112a3e9c6750c4212b63e987d50f79128e25180bf0959440600d8031075d43fe75f828520c143f61a18324a1c70e1c87150fb80fe11c41c38424a1f31c4c3e687288653199c19450f78cc21a4c33750f5817e033c11350f380c20f2a878c75f21df1edc37750ed818a032c01a50eb80c211c41e550e9820212e2117c5190a7908a611780bb0451439e33086630cce2b9a872c64b0ca21692871c07f08e21072870c5470cdd437e61d8503188d437634f866ea1b301fc1c090d8a1b711b403083f106fe0f3286cc43708d6107286bc5b721ab0ab413b50d3880616ba868c63f219f176c33750cd8806142a249c493093e034a865c7d50fa5432608481a6a18f12c42598034a18b0ad431350c3865a0c4a860c5170a092dbe240848516dd) (ReplayFast.packedGroup 6 0x449c07e8c7f22ce06bc02d829d0cce198c330836f22f60d6462e82dd0082021436486cb0d4a1aa4389872b049e0afc2f085e5138d457e335828d22e601e413e9143181230542318077014e199c33182ab04f6458c017823122c2457c8c091a181ca0384612515f83a60764659514398123054231807704b6029c33386632286326c03e82ab04ee09ec8b1827d005e08c464a916101ca32440e89180a28701dc14e866b0cc6198412985a9046e307c64b828d01c209fc4a8825f138e17943909137a34e0afa695c27f18ad2fb601d8066934f0a744c0c1d31852462c678425b8cce19840f791df04b50af6687856f1acd096e12d81ef13963054053829d0cd619a43328663233226044d389af057a343c03f90fb237a34342338bc7046a17842f68bed0c661abc23590d918b610846858281008a109c15f91a901112fc63e786ca97db199c3328661179a2bac12a8189102744dc15f4235814e2f1c60a881304692f1e07480db1a221abc62d4235982a029c14e89ad057e1ca43528234935b09fc67848138cc6198430f85e51a221abc8b98c5b0502271a15ecc1503de272c12d89a7135e26048cc80a70cca198c15e90fb1026261e13f8cfc857b30542b7823700b6029c14e86670cc2359c5e385ef04be1c7c39086a50d521ca438a913d05ba0d641b182bd0576187c06d8d6b0d5e31a22f7cc150ade029c33386650cc217bc2f085ed17e21abc8b98c69135a261c06d8bec97e3029c33586690cce199433086331ad62f3457580e917db06248c04bc7982a15bc053827f19f52b7e16e913c935f19943318cb7198615bc87d8cc0934f26040f789cb2332029c60a85a9134e32dc4d789c184fe32d24d7c1ef139608dc02d829d0cce198412f871f0e421a9435487290e2a44f416e835906c60aec4d4c0e1184108d638f825f046a33c24d3cc1304b630544c085a90cca198c3308503179217945e2859f178d26060f789cb2332096c60a80a7053a199c33286630cc2341465c805b0ade348c87d888b1a4e34b423181dd0a0602d436986d70d4a1ab43948717068a092c16e835906c60b0c3e1c5e50bc22f221a2c23319e5096e0f789cb182a029c14e86650cc6096c87d834523c234146968cb91a4e11a403b888b00b634b4333866103ba1f0c05a91390dae0d8c35683590e2e0b7412747c383de34b428181dd00ee016c3e180b51117038461547c384fa01dc02d86670cc21b5436b86a90d5a1bd43b58717049e093416e800f00261f0c1b0818f080e030c0d784270106028c62e434583de096c4e58c15014e0a741a288130b52254465b888b1a2d254603a805b046e44ec44ac25f0e2a1f3c390488b982a029c12d81ef068a204c2d482530cd619943318503051a26a2409c07503de198c33290fb1396330c6878d7b03ba08dc234918101c230ea1a2c0750cc6199487d89cb053a09fc1a282b71026330c6878d7b03ba016c89d8469228d21de8d087169027199433185a91a02222c02d881310ed222e2318d0100ea260436b80b503ba32d21a2c9cb053a0d1423185a90bea1ed435687171116345c02d913a9117199433188950b1a222c4a88bbe912b19943318895178a254689d88138a0632da1a2c27f0cc6199487d8cfc84b707bc4e58c15014e19ac334863d0c6a15fc1a2881304b609fc4d389510c66165435789af0b5233f24d7c66317b1269e13f8075237a0a7433286630cc22b7415b825517e22efc2f489a7016a148e0c485231995269e8de86d713031ab438b913b19e125463338663236a2fb212dc66b068a094c146825a9243178c5e1425b90260d1403a86350c7a15fc0f789cb014e305433586690cce19943318661134e26044dd89c115be096c2d485f10c661abc6878cc30312460407090de90270d1403a91bd0c6a18f42bf81ef13963054053829d0cd619a433386650cc645cc8a181c91a56457c14080db134e26044dd895115be248412d80d10c66061c4098cb7196626bc0fb9180a2bf01d462d8c5118aa44ec07281d1228d204e33386650cc6204c4d3898113762b7c49085a90932061c2108cc29a5711a42338d7095bf198c33089bb1382178c40d4951853a199c33286630cc2269c4c089bb1382178c8dc4345a37a18d431e857f03de272c60a80a7053a19948f08d051a4630ac23380e115be317401c91ed07be0f841ed8d291a56348486c8d2712a203bc1a291e892a3317465c91990cca198c0e48cd3036647bc4ae840312a10d160f789cb00be05dc2a1822d044e0d148af81caa3df07440d980b5010e478e36987cd0d912b7e56f91e11856348c03c91e307be0f6c6948d2101da111402780a095bf4784335828c95bb199c331866115c2178c56e495f8cce19945e08adf030e257a8f6c0390d6601ac12686bd00261a943ac83c48d5f11ac35751eb88c6119c6b3519b8ec61ad605a86b50db91ace389871b0d4a1acc35e87612335478e8f091bd0c6a18f42bf81ef13963054053829d1a0a348c615846701c2478c8f480d10d5e349c1be83c50eb21d8435286b30d7a1c6c0358005049947a60f789cb19724664333866106c20b741278d2d0e2e07748f3c6ad23cb1b5c05a51e38cd619a431991daa3c307bc333866123bf0aac8eec2e506c1476e8cb829d0cce19948cc8cb91a4634a461584670c3e2f0456f818923b302d436986d70d4a)) (q (ReplayFast.packedGroup 6 0x2d568ce805b0db21c6405a85f304a12a763e6871e9117222c6958c5c937719943318d2721f6348a4d3c07d0556199c331827704f609f41189180930f199433184211812109c01c80869303016c89e824f0ade348a48dc8772279244e3e487169147326c63f8c2b111b055c0a0488b850a0a0467946ad8e0e1aa63e486c08d4b19943318c3b21f630da15cc05b17d90ace2d48d0e84b7343c87d8d0c846b016405a91a3028d029e60a86670cca198c33080a7053a096c15982351a1e32645e3807f21f6016468684670572341403a86a506b20b743548cd122c60344212803122c232dc0ec80f9016a1b5c35686ed028e206e2688d168d5301d423389a68d4b08d41598d0f182a029c12d82b91a0a01d4331866521f634342338c99053a0dbc4c08cd0868b1f5439c42b980fe199c33286630cc20aac13d8033084a033c8e64235a2be016c11a82b304b63054053829d0cca198c15c90fb194e33f461d823301c200f41a286a910360afc15d85e106c6093438986a50d7a019c0ad815f19ca35dc0f487b49037016c33386610e521cb435286ad0e261b04125806705ba056c1ac836f19c91aa6070805b053a19ac33486610c6635d422e861f057e1ca439686a50d5a1b4c38986c1049a092c03385ed0272228c05a434584fa09fc8a88d2685730acc60a80a7053a19ac334863d0c6a15fc15c8cfd19f6309c35484670ade0d143198cff0c3e0f7c8e78b54868b309c67d805b0cca1abc86c8c5719f247b215ccc15014e096c15982b922be016c14e8233068a30ec15e91eb1ace038401e824d0e261acc35283df07c21af46ba8d7700ce056c67281e906de1ed607785ef8a8608b21a2c233182a029c12d82b3057218d431e857f22be08d433586690cca198c03f83450ade17842f68c370f6a18cc23c846b181210940388285006217bc8b089ae8f6b19ac330891b02b6338c8b182ab051a348c13f881a868b029c354807f046618d431e857f22be016c60a829d0cd61994331824d0e261a9435e8345186e00f4033815b02ae057c6718c851ada07a48b1836f017a0344112822d084a10840e185430702114a354c0e101b6465c3578c16868b305423387130d4a1ca4364807f014e199433186a90f6a1abc23590d9182e10846198071050a01141a247b5982a029c14e866b0cd218cc61f861f057e471413e915118551aa638986a50d921af403f86650cc600f4359806707be0f6c0ad86a919ce35848b1838101a21092354c07f0cca198c357846b21b231942108071050a0d1621380888573016c14e8665194e325c60f8ca504660384233856f049a1acc1ef83db1956436465142358566096c60a80a7053a19943318913057208d464c8ca721f6329464b856f04fe254211ac0a704b60acc48982b904a601d431a86670cc20d6416e8c150cd61994331863d00b21ed487d857f068a0a34678827f046a26ea1a2c6630cca305405382b30cce1984489835905ba096c15c80590f6a43ec1298075053a08dc89e87150d521c8412f827f05020d140f48c5719f6309c8bd846701c2464444547b580ea0a746878237227a1c543548721130e097a15ccc150cce198c3308a9d0572349c687807d055609dc13d916306ba09f41188ce5039e07b4072914285730164333866106b20b7460a829d0cca198c31e863500fe43ec2bf8bad01a20aac2128d051a4600c4233856f22c22cac446824f23261c5c35686d70f6a02d415c85f4975b198c33290fb00fe199c330835d019e1094019827b175a341254ec6670cca198c3308ca7193601fc155827b06ba00cc067842492270acc12d86670cca198c3308ccf1226329c64d807f1539244e66782b3014e305433386650cc6198431e863522fe01fc87d857f1226341454ec2ab04f600cc21282ef019e0d82489c6630cca43ec03f8059053a457c177836f234e034415584251a46334c018837708ce15bc07281d322c22a74489813d07921d748cc91e6a34f198c33290fb00fe199c3308361019e1094019827b175b348c696856f09a22eb28bfc6670cc6349c687807d055609dc13d916304fa00bc1188ce522c203940e99143998601cc8c084691af5333e1b7834498131994331807f21f61084634843b1ad50d1603a82b304b63054053829d0cca198c1a28d0f1932334487d898108ce34321a2c0a7234201d4159825b182a0a74332866322fe09fc64b8cfd199e43ec0e98cfb08ce222a159c0a72286039407082b306de3092159d14318120d1411b8c150b52016c03b80a7053a199c331866106b20b7417b913d0e2a1aa4390825f05662cd28a1cc15068a16a48a18c0908c601dc053829d1116073c0e981d922fe09fc1408ccf196a45ec62b4b2d8cc619845958b2d0bca2cda8bfc23700b6199c330825f0e3e1c8435286a90e521c548bf82baa2bf199c330830505ea0d62445c05b053a199c3318661016a1b4c36b86a50d5a1ca438b913b227a0b741ac836305f60b0c2f28a4c868b450c60a846300ee029c14e915f22a20d146698c2b03a6462c6794345982a029c12d807708c630248a1915f11160d148a891b100b60a74333866103d2458c1b780bd06b20bd411281af234e45ec62e828519e5469e03b9193197202d436a86a90dea063c8b9c5031a59222e8a8888a868b45441a281d3232645cc6694345868a46028b9d15103da) (ReplayFast.packedGroup 6 0x1b3a35ac6b50ef11ac63ca86b0907b272c3308663019e185c6578673196120c605a913300d120563eb87898fa21e2239cd11f0e711c7e36d80b48be732f44e58c9e866f1e0c3d187dc865f19943318667066e2fb440a832f139617cc6998c9f00b21c7c66d81d3109a03340678d551062347c13d80331a12109467b82991a9e01dc230883c9063198433182971062356430d856d12a23422418c469106121364e585f3193e1c7c66d81d300b234cc40a86650cc6199c0d681a9005e00c407e81cd109a347c44a88991ab220c422a8463084a353a418c29700ea039405a86d50f9e1c84418489999b6327c3348663199e11bc23a8d511aaa153c6a6853509a22e8244acd331a3e0a5c03a80e50cc2198c06882b11a12254411b856d04be1844390861d226d21364e58c9f03a61994331866722c209ec04d80d1052a0ab467b84211ab2353c03b8463107b462c617471f902a17cc4e58c9f00b234cc33286630cce07940d681a922f600bc01880fd035e318c641807101b6010404286cb0d921f3c3e686d50e3e20f413d80d1052a0ab42128d591a9e118c05a883f83c2355241ecc6300e234cc68f82971063097c11b8d08905f09ec68f45f3939619a43358831231e20bc2f9837503ca45ec14948318c8218d4174852386c6198c3338830865f2fb43318667197a148c197836310632b9441f90e6865f0cdc5f68cbd0a4620bc335828d17da32f429185f305f60cbc3308663055a33348cb8a4c8be7198c33388308a470cbc65d8bed197a0a6c19b82dd196e0bbc1758523055a33343308663107a17cc8cb8b36907b33348cb90e68be7198433183311499148e02d8cb9233208dc44a913c865f2fb465e8669196e0cbc291837505de17ca418cae5156d20be33086630cce25e44c14523866e2054197836305de0c1429148158cd6198c03e8079051e20522f9c6650cc2198c0f382131922332c16f8aa515161464547452380b632ec5f68cbd05360cdc33286610cc620f42f9882f154a20c4545884b0e261f3439482bb01aa034c291919c8be720f45f68cbd066e198433586630cce0cd416f89c7113217ca41ecbed197a0cdc33586630cce260c41e8a6105be17ce6488149005e09ec146432f97da32f43318667065e439c55b833314c20bac4ed432f8be632cc58a8bed2326017c65b8cbb197a0cdc4d48ae505ba016c14d86610cc62134198832f113a212c38d87130f2a1f3436d8729057e18748d8889b016946c6330866308aa034c30b80ef199a1174662484b80b6198c333884a909b016c3318667109a0aec39687c90e2e212e89e824b228232e22f9cbed196e016c65d8cbd05360cdc33086630cce07541b280e5156e212c59b82bb22720cd439684550f921c5c1278ccf0be6333258acbed23262c540f38cb2a32732dc65e86410c6a198c3338c9105d20b7c5728a60962b073c65b805b19762fb465e829b066e1994330866306ca03944258b15166e44e42908cca92f3271c19a897895cb19843318ae5065a0cd459b4ae58cc2198c552833114e5232e1b386bb8d761ce241fc33314c10cde19b90e70c8218d43318667119620fc4e58ae51a66464c8da8ab6a32709f48b08d1d0cd2464a572c6630cce46c455b830715c946c64e590e70c8218d43318667236246d619982e914c146c613e91612353347c8d3c27f19ed20fe65d8337119632f4873883f196a09fc65c82ad233b33348cbc673199544be10e837493830b0c30e8610907f199c3318337107e09f413b89c11971308630e86129197198c3339143225e457c8b18c2b119632cc648815b1841461628d8678866f0cdc8a191d103da301219bc337181d458603d86630cce45824e9c6610cce450c3b6c1ed06c10cde13e86610cc6199c4e9833705ba0cd4196889d11322cdc3b68cb904f209dc01780cd196e0b7c182814919211db63308663113a09f433389cb0eda458613c8277005e0334893476d99360b7c6824337866e0cc43b6433793a60cac13e86610cc6199c44e9185139632e419b8bf9846209e23b6c6630eda0bbc17b8b348edb198c8b0433784fa199433086690cd6198c3338cb900fa09e413b801d006602f40688295055a109465a8cb719763334661828500b6092c03b846318a21c6c0508795084e1b6c3b6840906f632fc2228cc50c6603a430f80b5066e2fe24e9c9d3196a09fc65d49d386561984334866313a60cd41968b372327464c0f28374a32719a41ba825322f6222c8e18c6093a7272c19591850662274a8b0d16114e5274e33189d305d60bec53949d39396198c8c789d2a32307948bd518f8c8218d417451858c8218d4330866305d22a924e5c1eb139545fe03d86650cce45fa8c0c07b0cca199c01c803b18c6320c8bfc0fd038206aa8b0c2ef05f6274a8a1c2af014d44be0f680a7055e4742894c0eb231d31360ad815718f645ec62650df8cc2198c1578d7788de35b631686169a5732e42d48cc299f7437c610452388aa11cc2378523227203a46c18d750a06331267cd129135533ce2bd861a999f19843318bc699470a5c14c8d0498cb01646968d23236207848c24c5786fa005212dc46508c2096a615c6610cce07bc8ee4c27817603048974bed814e0abc330866323a2033c5e3c61b0b1a185a172c05f03de0b925d6c6610cc6184c30d861d08aa0b02172c2e50291))) (q (q (ReplayFast.packedGroup 6 0x458c1ac82dd106a213614c8cd6906b015c07c883519ca118403981cf23021c6c3ca86db113202d241ac1cf019e033406086650cc6199c87d842519c600cc268827b028e334c377829f22b644f2397cd550a47458c676451d842204dc0a281cf019a030402b86410c6a198433586630cce0cac15282df05d245ac291851d199601cc0f88d4701c245640ab8c8d0be2299418881871a5a24cc13b81c3052517c60e780cf019a1cbc127871b0f2a1b6c05a85f1199e3632397c0cf019a1984331856d0bda186c6c645e7909a1c6a28ec2df22d60a94333872f0a3a0cc42f3451d828a073c06680c100ae198441a8a6b0a3a240405a86d70f921c5c4254a6b8cc22a12480c14501c232ea397c32b026e05140f8916b0cc21c6419881871266083c548851715091c66330866714ca179e28f8a568423000409b8145019e033406086650c8218d433086630cce32dc668916305d2342468b82110582140c68790fb084a343401984d104f634141888a5706662b2a160c6650cc2199c8b5832d06662b52108c00119a2345c12d80cd22c634240a28cb700e6073c06780c100ae198433186670422346430b861d0bce341413b827d1a0e038414d82c08dd31994330866714d62c6419a8aae8bcf03340008cd122c6342415080cf0cc619841088d190c2e187468b825b1a0e051465b8073039e015c07089ad058108460008cd11a2e033409b91631a12190431a82e9028a32dc33086670ce6179c682831114ca2aec10888cf027a2b2a2f3c00119a2345c06691631a120aa412d8145196e01cc0e780c100ae198c333827704fa341c07091388003465c63d8001019e03343308663014e186c30b8d1703e619a486f857b0b1634442a78d0d0a6a13441ef8b488003056c06f805722be1ba438387090f921edc36087170db21cbc033815b19ea00e40028001006e037c0e780cf019a015c33086630532467416180b5049a06bc30e85e70c2e44fa374c15b01be073c02b8207040606bc48086e90dde1f343db86bd0e521b6438c8067006e00040028039007e46746a38535232546760e780cf0176033406086610cc60a6415d82c3016a093413e861d0bce027430b8c74a32702ec0608c611a6e464c69f4901839e037c0ad820722be051402b8cb501f2050c4808d00a2bf199c0ad80df028a073c06680c100ae198c8c886bd0d821f343e486e90e0e1cb4103820322be32ec14c82bb04fa09fc13b8cb8a2bf06bc0e780f9036206cc0a189011a8e31cc6468299057609f461349018cca198428b851b22be24028c8c057232131ee330866706c631ec16e8359232d20be06680c10cc6199c1188237105d465e0f98137028a07c28c9c445013d0f2e1bf83ca98f7056c06f8145039e015c63d8cb713b61ba43e686bd19e2464601e8066a31f056c06f829922b145fe2b6861a98f7015c0ad81cf18f6276c37487cd0d7a056c06f81cf00ae45640338299007a33d263dc15b01be05140e79159154b0a6465d483d85420a5c6994145828a345c0a281e503da073c06780cd0182015c33286630cce2a946848cd104b620f4682916104f609f401984251a1e01dc6838365053644e241ec14518aa096c41e81e519a2056c0f68d09154a073c02b80750542462262ac0390076316c8bf8c7c84b71994331825a951f0aa4697497986ca0b0a41ec145151d20de1ed83c4905714d42474145939607b40a28c9f054a079464a80df106e190431a82e9030a0cbc02b866906ea32741b2882b107905160f281451133037c8d08cd6828b20dc0f289cb039e033c06080570cca199c0a282a522b222640ad8c7b19da45fc07e8c55035601c40d791810e361e544bc5181819a03043318667227a092c8a0d14119a5456602b91330f2a1c6c125800f000a4562899c0570d8a1bc48d6511f88d244b243bc877049d051641b89cb03da190431a82e903ca073c06080570cca1984333918119b6355406f815b00ce1af436086c30f9a1f243db86e90e0e44cc0a08145151a03cc28d911ea2d719943308667151a0cc452c513799ca43ec67151338e121bbc0e780c100ae1994333815b028205140798517223f06ac0d78204989b02d419e86d90f6e1d1241bcc4d030a0cbc0f281ed1396015c33086690cce325464f80df054a0dd45f68365107a20dc19a8850907b272c0f28c9503da327c1b28caf223e073c06686610cce02d489c86d304fa1f348b0872919360b0c12a861d107a2aea88fc6650cc611842328ca721f63292626c1e503da015c16f918119b6037c0ad80670d7a1afc3e687cf0da61ba43658c4d21cf0a646994c4d83da079466d815b01be35540e780570cca198c6268c8301ea050c2688d4d21f6353c03b8461016931360f681e519b6037c6aa81cf019e030402b86650cce45fc07e8c63035601c40d780b508c2116c23289871a9d2fb669982df19392e8600a80b522d61a9a59bc7950e492c5666683111a5d0b9607d82e48ec71d243b14ae5a3c602d255bc6d501692a9606f80d719a2464462d4a8f9396326244cc15711312a2e35486cc93b703e40a049c78a2e141a4d4c07504b9260e198836692f31b6c36780b508b61184232898719c922763eb873b8fa21cea44dc05701be074c101814116761c1a0d4c07b0cca199c0d4912701fa073404089cb189a31dc44cc16119292256392884d8f2a) (ReplayFast.packedGroup 6 0x1cc06f80b50da61f3439489791a0d000606686630a3a04dc0f380c100ae199c000833d19da037c6a38365151a08c411b827b1a590cf63a280cf019a1984331851d0c3615b409b81e7028a073c06080570cca199c19e8cb301be20bc532827b006608c4212821100ee330a532d1991972261e11b8210905f1994331846108ca46ba19ec745019e033433086630a3a186c2b6813703ce073c02b866500e620bc4c3833d042211842329136930f033406086630cce08c411b8a6a905f037c03980010e8a033c3318661019a147430b861d039e015c4c3882f016a0d944edd1350585261e06780cd0cc2198c30d80c10cce1184232890106ca2a34118823704f626ea480c57b1a7120be0a28cbb00e604dc0f38cd70e8a073c02b86b5019e198c33080cd0a3a185c30e861b0af618b469c8d3f0a6a0f7c24740018e8a033c06686610cc6147430d856d026e079c0f78001039e015c2f98cdb105e355403980df042220de332866308c211946a790fb1a991d1609b81ef0e8a0a948734745826e07bc684829b1a0d147609b81ef0a3a1cbe39782a705523422397cd19054a356228ec51d026e079c0f78145039e033406080570cc6199c3978d19199a33bc6ac8d8d225a01cc05a86d30f9a1c2c3a28d2f04f609dc118827d1a0600f41214745828a333403981cf00ae44b405a86d50f9e1c8437a80cf017603043328663062208dc12e827d226206340c880110006140c6be90fb084210946b98427070247bc6b28c7507b61abc8b68d848e5f147409b81ef028a1994331872f1a2e355466587451a5a0c4441b846308ce21468d98d7a906f1d146968237028a332c03981cf019e030402b86650cc602d436a86d70f9e1f24390875d04c216a46bd90fb084a35c41bb83810ade20dc6b14745828a332c03981cf019e033406380c100ae1994331866704f600cc11884251a0235ec01e8463042202d42b6856f0da635c43e689008e5f147409b81e703de073c02b86650cc219a423483750e5e214403980b50dae1f243ae8745130e33446848d0f1a0e19cc4ed4a6186ca2c624c3c9870cd207bc0f38375019a030433286610cc6199c1188233105e09ec67a867319a6349c4edc3650a062c624c3c469039e015c03980b50dae1f2438b866903de079c1ba8211049615bc16e8a610ce6261c4ed8ce50a060b02530c56d019e033406380c10cc6199c6a68d1f04f600cc1e949878ce6276c1b289870581276e03984690cca198458c8b2d130f140c69d48518cd204dc0f781e706ea11a40a281cf019a030433086630cce32dc65e8cb3197632e4339836504f621441188b2c8e5f19a409b81ef03ce0dd42348145039e01d43978cb7197a32cc65d823706ca2cb2480c6bd13b5213633286611a3e349c339850317851d1606780cd0182015c33286630cce1004212803306ee0e0413d8d211a0a212c4dd472f88d214740e7805700e602d436b87c90e2e1d7436987cd0d9204dc0f381ef019e0304332863d0c6a198c39790fb084210942bf842706ee1d141c084790d5e2134530890118d206cc4c34a6180e6342c62d803f0366021a480c057113315bc89d484d80ae33446718cdf109715bc41b47458182033c3328663026e07bc0f38469039e015c03980b50e5e10941bb90fb0dae1f243ae874519a2339c67183df23951d1609b81e70cd2153c33180c10cca033c0f78469039e015c03980b50db21edc3a2872f0842109c87d86d30f9a1dd436486610cce212c339831106762b8456b81ff0a6a261c2b78d10909735446a6853507be1222397cc0f0cca1984333867306222b5438cc503182117c62d48ad08a3b04dc0f38898867b038466b4211a28e093209bcc030003190431a813704221474000832b05be0ba439785f1065604dc0a281f11a8e03e416f82a500ae0cf4125823319e90cf60e786650e361c5c3ca87c90de21d0c0a3833d0a36147c3748213150d17c6108851d00020b7c09b86410c6a0cac174872f054a015c070884b0e32363403982a50cc2198c333884d1a5a0c4453285f114c121360e780cf019a030433286630cce09ec13b803304fa109489c84631af51c6602b82a505be0384425872f00e605140e780cd01821c64426867308d23132426c6630cce45f458a827d04ed212e06780cd0cc2198c30d86170ada187441ac84d049d1cbe1528145039e033c06680c10cc2198c665884b0e261c5c3e687c90e521d0c19e8673199a185c30e8cbb01c20b0a38cc6650cce1c6452c4001828a20d465e800119b6084409b86410c6a0ba4066872f0a3a2aec4804b2d854e015c07080b50da61b5c3e687c90e521c5c161824d0c3a17842b68b2c9577051465e8073105e073c06680c100ae198c3338bed01c20a645468d5908d244e413e827723512a3614c80cf019a1984331861b0c2e15b430e824d109b43e41614835819a000428e821122c6213406780cd0182015c33086630cce335c070883519de186c30b856d0c3a0b0c39687c90e2e093489d914094d709ec66948358bbe029a28ec001028a033428e8835197a458c6594835819a000428e872f06c620d460749db879a0f540354901905e03e403981cf00ae1994330866321ce092c38d87950db61bc44ed814702be13446a98d4d21f6353c2308503016a2a34071851b1aa2150c54348358422000406686610cce)) (q (ReplayFast.packedGroup 6 0x38c22d9137016a357436983e50f9a12763ba848a84b3077403982591a7e35ac6b080e108ca10161ed8a6a84b30774039805701c6116c89b89871a19095e0c582ad0192140c0ee82568317140c00080570cc2198c333818b04b211bc30b861b0c3a15b40e782511a9e349c69d835d01c20a5c1b182c30e5a1f2438b8ac284a31994331825084b30964667433d80021984333836105ba34ec14b8d0f22c608dc8ae8ce484b3062c12c850303ba01cc00086610cce115423a84731ace353c8be8d7506c234ac07182dd01f2134411a82971a75096628181dd00e61994331833d04b201fc210915f084a109c69489bb06ee44dc6518d1c84b3353c6ba8d2701c6116c12c433d80e611542398d4f1aea349c07182599a1e269c69d418b8cc2198c6bb818a84a301fc21280270939073e331866700fa09ec0128c568317250c0c582a1039e140c0ee818900e6015c33086631a5635d407c80e308b602d436986d50dae1f343e787c90d7a1dd437a87210e2e063412c861b0ada343c16f823704a109666ba80e3018a02fc23a8d6707be0cf4202825c8317140c0ee80730cca198c0c5825900fe11cc0138424839f140c0c480010cc219ac331866700be148c237861718ae12746938d3b039e034c03c8c6b051e0a0440441cf9a76349c19586690cd6199c07780ed19ca0dd4635828f0502073a24ec6650cc601fc24e842098af19ac331866700fa45ac13b452380be062412c82a11286140c0ee807300ae19843318d7501c6116c05a86d70f921c5c291861b0ada2b0e89d8d0e8a4701cc2818d7501c6077402b845b016a1b543e787210dea1b4c3e687750d7a017c00080c5017e11d46b383df067a0974202818d01e6000c034851d82a6052a19ec057067910160d7866b04fa101404e80a3009e112a202cd7508b619843358667089e31ac0418ac30a32122212cc50303ba01cc0c5915f04af26ec898912c8317198c3338d751a4e116c03e827b19fa08c48ad41898312061c0c58257080a147406482af04b2355228eccaf00021984333851d1aaa0d841ae82dd06c6226c29146cb8c3a0b0a28ec6630cce0c4412c8d2d004a008413d4405830e06240398057080a1b2c23c8c57052a0abc156851d1a3e20dc69980d700720a0489acae501091b2e20280730cca19ac33186cb00fe11cc2108425084e0ddc1c084530102315c14a82af0a3a44d466f4c578d96250e2398cce8d97101428182570316061c00086610cce34ac6a782af06c20d7416e83631136458c67244058a0619943318667062244fc0128021004e0324065827b0809095e0c5818900be095c12c91731aa9096603980010cd6198c33383111a5a01f4156827722be09ec68b8d7b04620a94680803d04b2360c237916a84b3015c330866301c6115c10880b50ada1b5430d87cf08ea1a9c62b8d7084af017c89f825722e6337a12bc05f227e140c0c58187031201cc02b86650cc611948b6825908f211bc86f851d1a9e035c01c807f084210942138377010e1b3436587c90f9e1aac36a801504ae02d212cc50300be44fc8b686650cd6198c8be807f08e61084212842706ee0e04229808104b20a5415791370a39096633586630a0645f403f866508e61084212838108a60ddc213805f0002198430b80d30c36024c2c582591856354212cc18707be44dc12c8942a2fb45cc6a7449d893a034a8b6d16d22be347c8b9c2af185545b669391e11a9d44fe281818900e6000433586630cce0c4489f8cdb00fa0ab413b827b0462457c6b3915b08da45ae06980ed0525457e333807d0cc60ab413d80330cca11cc212515b80ae19843318d671aea343c23a80e308b60a9430d91418ada084289fc3110a06061c0c480730002015c332866308ca44b4898847901de11bc6b68d271ab201fc21080d70072034c2138087052a2b92898c4650a0601cc00086650cd6198c67e807f08e61084212842700660ddc1c08453226203ac89b80d3055a34a267ec0571aea038c67e512d88ca140c03980570cca198c896847908de35b46938cd31ab201fc21080df0072109c8f7829b1a3935b623786610cc60ab46b6512d88ca140c03986650cd6198c333912d00fe11cc2108425084e00cc1bb838108a6020489891371ab20ab413d513780e644d607183df22d944c63318667052a0a6c13d8d1ca25b015c6728d7501be33f61ef8d0f054a33f4626c0b5007a3132895cd8d09a232c25cec6650cc2347c64d8d2d1a5e13443398b9ca1cf31cc3578d8298c731d43578d848a3b35546a88c630a0614726accd2d18ba34a428186af1a4d354e6588d5901f20c440c946dd8dba02d2695ccaf0a06329a668ca8f19a1339e33286632255337e33286631a9a355487d85031a9d336e8b989ba99a3347c1518d5898f702d4626c6d30f9a1af40354c0f884e1082601c42709112d260ab8142965b015c0ad814296330cbc6958ccc957716a42054a8f85422a3a546c0b50da61f3435e8057150f00fc1ed806a880b1094693426185420c440088013032610141304a6b80ae47624edc3990ad525fe26882349137056c44d482fa3d635cc22f8d7c8e8b1b4c05a451d8d5e353a19ec00500d5073e1b2831112fd051641e829b1a3d04de4ed80b4800305140e780cf019a015c3308663026e07bc0f3851d0c2e18743a28001196e33446848d1704b6) (q (ReplayFast.packedGroup 6 0x1dd4309861d091e146c2ce8b4e98d331946348c6b18f631bc2f84c7b9aa211b46a64c6f8cca198433383110ce62b52635cc651b0a11b46b94c699a5211b46914c6588de11d46b54c6388de360a2f8c6650cc6199c6b88d2d1b1a43ec18885f11af509460c480731b1a34b41288d7b06fa2aea566c6650cc2199c56a8acd0a362b1a630c193000601aa609c1db03ba35524a1c6d70f921d7436a87cf0dea20244a18c0b1a9d2f3e22c8c1290ef21dc05a459d8b3a2f3a296c6730a5a2f0c26583c11a260ff45a74c5b8eb6315e3e7876a884301fc2104a6b94d6101a609c6650cc6116c22b88509823015c05a86d30f9a1af40358005042114b6339852c981f015c36a86d70f9e1f2437a875d0786302e0ed818900e600441be819306221aba480c0b52346050a41ac00100ae19843318667055e0d741b086170c360d8c16e861d0ada15ec48088351a19300e3308663052a185c3168d11053234fa600c6650cc62bae03f842495cf015c68e8d050ade476a571c057228114860ed80730a4129ae02b800700d5261e15e89868547015c151496785be45624b1c9631ace348c22b8d6d1ad5258e22f84591a4e35b46ba495d85360a94683484b8cc2198c1568cf28e33015c33186671a1a348c03e82ad229d1abe6938d6d19f9148607c840585be08d2151c56f04210946151807303b60c4412842a381ae038c87342519b1a0a8c20286630cca43ec6b8846700fe015c05a86d30f9a1b246a38a6b0a42360c357846b04a231ca290c6610cd219ac331866708f2187c3198aeb0bda2b8a202c6630cca43ec6b883db07be358c86c8d82831306246094251850209421bbc07f00ae199433183df054217841bb42a187be01fc02b86650cc60a821bbc48f0916145c21383c306ee108a150c943078e0ddc28b8c0308450946607896a83131c6462d81890e32101412882a100fe199433180d1084a0e041bb8295223e07740398057016a1b5c3e4875d014e062460a805719be34244258d4a8543094c19582b084a31c6462d84050312094433186650e3243ec150911f00e6077460a82a300ae02d436b87c90e2e22640538d088543029c6a6425183121c6420281dd00e60c4415086730cc2199c3318ae70c6a199487d863d0afe2b842f08aeb0cd219ac000863308d60942150c2a101ae038c63142a19a3208dc15086630cca43ec03f911f00ae02d436986d50f9a1f3c35e872104ba35245438281070231d421f8422880b06244b38c150e3201fc88f81dd00e61994331852112ba034414a82ab084a337c6848d33070215bc07084051a9525762908189182a1c64608895d12bf0a741538d0692bb1994331807f0cce09ec0198423084e1094235827704fa18d487d863d0afe447c0ee807300ae19a433580b50da61f34364877512d6315c21f809b0c66258c28c895d12be1234688856f1ad5257633185e30bca2b740c3895c8a43259c33186650e3243ec0c4911f03ba01cc02b8d2f1a0a347c15385211822479c6004521831234bc68282a719b61c6403f86650cc603442108425084e0ddc1c091370a41300637680010cc2199c1b082dd18ca30ac64d49678e3201fc332866312ce03442128033052a199c60582791802316e07080e30e461abc69f4c0184fa062431a86630cca1c6487d863d0afe01fc21283810842447c0ee807300ae198433380b50da61f3435e8a870ce6258c3578c0115ce2b842f08aeb09322b5c28b8aca980301cc02b80b50da61f34364866300fe19942108427030e022c60049638cc219a433586630cce114c319809b12c6061c5738ae10bc22baa4b1c6610cc6258a543c0571ae62a1c6b249678e32259c608c07f0002198c33380d501c2035c0718d5904f60094069846b1a7d259e0c4832b0e5e18d433186650e3243ec31e857f00fe447c0ee807300ae1984334866b0cce02d436987cd0d9230443398c0b04ee09ec0198425084611ac4b3818715ce2b842f0863315d525ae01c808892cf109c13e8057016a1b4c3e686c90c6a18f42bf86610cd219ac331808b18ae026c319896392d6259c2f0896298af31bc62d8c6907be15bc5354c1180fe01cc33286630cce34bc13b827b04fa00cc2118d03084e45c401e808918e92b0e02b913c831306246094a8d858643e489e480988ae015c1be88089287015c404c3df0789148e89e87130d66095e3e6856d0e521b2c309418b80ae345c1528c4d1a01062603986650cc2198c0ee85030316030c0688295055e0ab412b81891a3e337c6a78d33084210dc21280e106ee148c19dc56d04b318b4308418984ae11e40c582ad052a0344061850303ba062403986650cc60cec87d84210d5e10dc21283770a421c8c31680570cc2198c308856d0a46343412c8d388a47015c23291e70a451c8e07080d718c1148e02b875d0e2e0f141ed913b1a15148628181dd00e6015c6ac89bb1a42035c01c846510110cee156829501a2015c6938d3b1a1e03843168259846e198433186670c2215b412682110e2e14843e48aeb0e461d0c12e82b50675095e0c582af052a034406185030cca198c12b8cdf1a9e35442108425084e0ddc89b425783160a5406880c30a06077403980570cca19843318257182243ec2108425084e0ddc1c082590ada184430e85231a7e35ac6b080e108ca2a32404c3db18f5148e0ee807300ae) (ReplayFast.packedGroup 6 0x198c19d913a854720f4606806f1a22354411b81db054609fc67f46af981a01bc0c4807300ae199433086630bee11bc6b68c031a3e076c05a895f0daa0f541ed87cf1a421bd43b5862d21b2302c30b86af017a246e2038759884e129a2fbcc0d00de198c3338d111a523544152807d055a09ec13b81db0b1708c413e82a2858b14bc05e82c50c3a17dc1fa856d07a10b1623683f5095501be5e7806e84c3199433191ba80df0b140538c13058a1cbc48d84790cd219ac319806f031201cc02b86630cce098460a8d090eb2187c2c5807d0ada204c108827d17f10986162872f00e6015c05a86d30f9a1ca448d84790cd219ac31981890cca198433382610c3e2f3456983cb86620b0a130c26100fa0b14397807300ae02d436987cd0d7a062403784790cd219ac319891b124201844a18ce71a32001c03583d507ca0f2c6b2400780e6015c05a86d50f9e1dac37a8189006e001c00180050072101c0c782a318ea109c0d7827d01490986162872f04c2246a3acc6650cc630546a68d1f0c3e43ec3ac49439826198c332818900de0b1423c86690cd618cc48d892121f61cbc06880c500e6015c3338943182a353c30f8bc5102616a413e82771a3d250e0c482c508f219a4335863301a20314331866704c209ec13b823104fa0a8c68c89431a2d0a8e0398057016a1b5c3e48717031244e412582dd058109860398057016a1b543e7876b0e421bd436987cd0d7a11e4334866b058a18cc0378189030a199433385f11286339c6978b1504c20a8c5698481080d250e33286610c3e19cc5e649218c7a18d46b9857f0b15246e23c86690cd60b14319806f0312199433086631a6634e46a490fb1a76351c339891b03b601cc02b82a9016a1b6c3ca87b90db21edc3c986d50f9e1dac36987cd0d7a062433985290bee12142418a6a92372f242f08bcc858b01bc49082c5123620d465182991096343248dc0010cc2199c157836105ba01cc02b84751a1a35c414c81dd134e02d448d8d22858b34e423a884b106a0b1468e4921982601bc606892100e6015c330866312863534684884b0532347c11b8ae30c2218748d38812928730340c4807300ae0a6c05a86d50f9e1bd439089430622064c007825d04fe301a4a1c07300ae01bc606829b016a1b5c3e4871712421c64691895f00c215ec1ea83e5079a0dfc69047198cc2198c156884b0c3615b438c4921831201cc02b86610cc6199c06280d108ea304c6868d4d054a02d436986d70f9a1f243948717124215b4309861d10260b0c13e82c104ee0b7489e8d229243343402b913b0e3101be23c81890cca18f431a86610cd219ac33183b700de18cc60a857f0b16148c683856f0b3b24845df458b8c3e148a0b9c3b70c6a18f42bf86650cc234cc6838d491a8e19cc2b78bc280df05cc1ef81890cca1984331806f055e185c30d858b0b022d32037cc1302e60f7c039800100ae1984331859d107a02d436986d50dae1f343e787c90d7a1bd43ae871705460c446848c11227a01ac037856d05ba001c0a9861b0786032409e814f193d16762ce894312ba0a6468449438b3a05cc1ef807300ae198433180b512be457c156917f1285257e0398057016a1b5c3e487170daa1f3c37a86d30f9a1ca435e81890cc2198c6828d1f182201ac2b68003000a18440c9824b0c3a0cb4161459d9a6634748af82ad0b3a351a3accd4f0b522f12151c18900e6015c630418b9a8e134464e417387be0edc23c81890c7a18d4334866b02e618cc2bf82570316076c60a85230c3e0a8c69945238cca19843318bcd178a17b45e042a380ae341c607856f0d65062e0b980a702e6095c0c583df0a460a8c68b452384ae06241518d0918de3462151c073182215bc60a425792be30520c5c66b0cc603440628667030a11e41ef817304ae09dc13d829300660edc0398057016a1b4c3e686bd0eea062c23b83df076e19943318423084e10fc245861f150d095e1db86350c7a15fc334866b0c662b9c697418b9a0e33d46a48233054505ce06883df0002015c33086630cce05cc05781dd1826345c6a3835d06c20d8c16e818b0a4634b20c5c0d1018a198c333827b04ee08c413e917882e70344039800100ae1984333818b06c20b740b98d171a8e0a6405a891b189905ce0b9825304ae1b0665182c5853e341a12bc17300021984068866703160d8416e835d06c611cc1ef807300ae02d436b87c90eba1c5c12b82c51586343a162c07300ae02d436b87c90eba1b543e7876b0da61f343ba83df03121984331837d1012102c2b68613175a187412a848f0a5e2b3212bc0d100ae34ec1be83c309a230ac64e41738cce0344000866103160d741b18473018a0f7c03980570cc6095c13d8277005e08c413e8c4d02e60a646878cf1007a01ac35e86c10f9a1f243ac872d10120b142b68c2082e7032c039800100ae34ec67a837d007a01ac35e87cd0eb21a8c1e1801509a2132c07b8c9d1a8632040b9814a989b198c06880c50cce0f7c000866106ba0d8c12b827704fa015c05a86d70f921c5c89c8c0f80021984068866706c20b7406291c11a0d095e02b86610cc634746828299016a304412b86d283170f7c0398c0f03163552607c47301a20f7c03980570b3a34246998cf7053231322cec3df031201cc02b86650cc2198c4ae80b50da6250c60787cd0ada))))) (q (q (q (ReplayFast.packedGroup 6 0x3e0c4800701c2038c0078d3f0cca19846998d491a8e19cc0b9887d1a7211b44e186650cc2001c0708d33001e352407180df1a8e19cc0c48d3f0e4605cc69c846d19ae03541fa858d0956129c5a78543088a350c1f38d36801f0644237800701c2000433386650312038c0078d33062220e468380ab032629641598bec815700040c8846f000e038c070800f1a660c440c480d51a0e037c66b80a9015601cc02b86410c6a0b74174913d05de05d4128871a8323001c037c0e301c234fa003c06f000e029a09bc0571519001e003806f0cc6198422a82af178d01be003806f106e3552037c25d0cce19940c48137062220e40378c0d000e000468b819114b2064c16f8caf05670c140a741918622199c0c486651a2e02c405980730002015c16e913d05de0bd438d8aaf0f2a0d9437c8ced032203bc151c1af0449097609b83110cce0624332866115aa001c2928ac684a31e5411286f9035e0642037c00700de199433182511ad643ec6ba84611b050946003806f08ca360a0c9c2c10dd104de0038137223e305423384630cca198c4284137800e04dc0c989bb08c234b20c9c4651a5904de22a915f1096258a007cd3f1a3a0ab40e74007800e029c3318661000e0abc03780010cce303400782970326344423786170c3a0d741b1807300ae345c0ee8136832730340078297000219840038667055e0d8416e835d06c601bc03980570cc644f438d87130f2a1f3436d8729016a0b0c0ee861d18c6185a007c007055e303403790df00021984333836105ba0d741b180570cc634a403e915104f6344413e8231053245e2003c06f182630340c4807300ae199433182a30e5e02d436986d50dae1f343e787c90d7a1ca437a87210ed61c5c1288007001e35446a68d09182a43ec6a7913b157615b41bd90db1a95003e0c4806f04a631a43978c1300e61994331866706222b440c9800f04ba0a0460482c505663462162cc1300e606241888193000603cc33386651072198456a800100ae44f489d806705ba0f2c0a981491aa5001e128806f182601cc02b82a30e5e02d436987cd0d7a30340c480010cca198c0038d511a9a31ec6848d1f00c243ec0e78d4f017a0b1486d8d4b007e17c2162c07d016a1b543e7876b0cc6199c2b6821107ea08c40098279080e09f421388130c3a129a003c25100de304c039805705461cbc05a86db0f2a1ee436c87b70f26062400080071a3234346828d1100c211b468b81cf0ce60b14294400784a201bc609807300ae0a8c39780b50da61f343948c0d0312199433086630cce148c2ce807d0676162c06480bd01a215b400385f707962f242f08bcd1026168413e83cd006609e21e5c6650cc6199c2f685e507962b422fbc6d90f6e1e4c36987cd0e52000433286410c6a19843318d710ce62f2429485e10a5e0b0c4bc83630582338c17481750459001e606807300ae02d436987cd0d7a339c6b980070be301ac1ea83d08b3b09441518c0d00de062400086650cc219a41588d2f1a4631a403085f10ce621fc06980ef06ea298466945238cca1984334866b0cc634a43198d850b1615b43e185228b1701f405a86d30f9a1ca4331866710ee084416e8231058209e413e82ba867701f460686630cce162a128c06f182601cc02b82a30e5e02d436b87c90e2e1b543e787210dea1b4c3e686bd181a06241db833b04a216741888d09113230522cec6350c7a15fc0c480730cca1984331866715a22b5441d819303222b3c00780f7035e17b412e8c8f150e09f4140805118ea03b404e42518c6a0a8c31e83b70afe1cbc6098c0d031201cc02b86650cc2198c33382511a12347c60a807d0ade2efc1088bc30462178c296c27904fa204a128c18900de0a8c19d86350c7a0edc2bf8c1300e6015c39780b50db21edc3c986650cc2094468c852d1a2d09460c4806f05460cec31a863d076e15fc609807300ae1cbc05a86d70f921c5c36987cd0e52303400086630cce09442fb807d039e02f42ce861d10260b0c13e82c104f20b74118824a8b3b18d431e83b70afe062433286610cc61abc2b7859d0a451abe0c4806f06760edc0398057016a1b543e7876b0da61f3435e8665150e43646be837d07f2246a2fbc3b70cca19843338d2f130215bc5678335178509460c4806f05460cec31a863d076e15fc609807300ae1cbc05a86d50f9e1dac60686630cce0314068846b04a2162e13d858b04ed094669782510ade213219dc6350c7a0edc2bf86650cc219a433586631a2218cc6c2856f0b3a2f02151c06f182601cc33086630546319419d883d0bee1abc684823715c60962357c07300ae02d436a87cf0e421bd40378c65181a062433286610cce0c4456a8193001e097413f8cf100ae02d436b87c90e2e1b4c3e687290cc2198c89e8ae3066627022fbc06f182601cc02b833b107a02d436b87c90e2e1b4c3e687290546319460681890cc2198c6888d51046e44f457182dd0c220b04365433b80de304c1518c65067635344258d1e867717dc0378c1305463194606807300ae0a6c05a86d70f921c5c38c89bb1a0a257c1ea862d00e6015c05a86d50f9e1dac0378c650312198433186170c2202f457184a70026454a151c6af054620f4606818900e6015c05a86d50f9e1bd4390833b1a120c440c9800f135a097219dc6d70f921c5c23780570cc2) (ReplayFast.packedGroup 6 0x326419d8c7c846b01dc02b80b50dae1f2438b86d30f9a1ca413e8007065e0afc2f08211049e08cc16f8c968327015c64e8c810542341a0c5c6650cce01ec00081ad01fa03cc4e5859d0be106260038ccd0a4a32ec6618cc1196e01dc231819101c201f4003832f00ae198c33380b50da61b5c3e687c90d7a1ca438b818919220b7c43b824b0bc208c4296418981c201f400380010cc6199c0c4802f01f609e413d8c7904fa02f415c82bf0576054c0b081650c3e0d8c6598cc90bde33120c4c0070312464465a41898002018428e4145800e0644007872f032601ec4e581790cca199c00081ad01e603f41db882f00ae096c05a86d70f921bb40c4800f0e5e064c4e5825b0cca199c03d8001035a03cc320863505d205e41db882f028a062c8b0827d0469096e31a83b70c7a15fc03b8d7d194e35ec15e84d110d508d61db86350c7a15fc02b858b2272204c2b78add065a21da0c5cd3b17da32740c58077046905160c989cb02f20edc4178057028a11dc2948075130d064e1db882f000e33346618cb7032215bc03b80071976038402b8211046632d2037c07d000e015c331866701a209ec11881910421003e0c9800f00de0ddc03d89cb000205e43328667035a03f42fb82ad12ba015c1598d0518aa326463e8d1700ea055c12d91888567003c037837700f6272c00081790cca199c0d6802301fa17dc156803112ba123c12883d3056608dc03a80570ada2b8c89d84610e3632bc646879505be055c89945f792ba1984331861b0af634340c98251994a0944642448f98fe094464d4377800e3012161c0ed039901be007806f1396064c0bc86650cce01ec00081ad01fa257466782ad028a0b0668782b3994e321c128c2df02ae45620c9c007032105e600080df01c246fc391414586fa117c03b895d0cca199c03d8001035a03f407989cb00ae02d436986d50dae1f343e787c90d7a1a9c3768717028a05e40c4cc9918fa206c5a441798cca199c03d8001035a03f407989cb00ae08dc00a803b18ee0b7c89e41458cca199c03d8001035a03f44e58c7f19360624682406f801e001c66180071976001c65b8ccf055a32e411b845f00ee0a6c070832f00ae199433086630cce064405a82110da61b5c2b687cd0f92184439487750e2e187431682bf0586092c662825506660f7c245840315a9003e003800100ae19943318667018a034422a846f08ea01bc0c8800f139606b401780fd04f605140bc8d67194a321403b803b02ae46220a2c83d028a34720bcc66701a2198c06286650002003c0d6802f04f603f407989cb000e0644237806f08aa015c4ae82b300ea02d436987cd0d7a064c0bc8d0f194e0624643419380de34446558c8b0313055c15c417986fa11544ae8007032211bc03780570cce034433180c50cca000400781ad005e09ec4e580f301fa0acc03a80b50dae1f243ae86410c6a0ba48b3832f0cd20f7c1bb825103120f0c2b682c1032610ac0c58bad06ea09548bd821d159a31ca007c007032211bc037847508aa02fc06880c50002015c33086631976330c6628ccb19820a6c03b8189001e0f7c1be80b5084e10a4215856d0da61b5c65f8c510c261f343e4804f014218743ba875d04fa123c41583c3175a14bc2988cb309a20d8c6648c9102f208b22f8c057196234bc68c81df05be4534202459d8cca199c03d8001035a03f407989cb000e0cbc02b807708c616a46828c7f1936055c16f81410dde1edc36c80b501be035c669917b18b914a600381910cca199c03d8001035a03f407989cb00ae34bc6c6840500ea447c37787b70db214a405a458b8cca199c03d8001035a03cc4e58007032232c48958d1905be08d4294c0df01ae14a2292c0071631148e64d889b19a511de31a863d076e15fc69685250a45101602b8cb1191e0a8468c42b388aa034406280570566341464d807705be02d48d188a286ef0f7c071845501a2031402b800f0566329c64380750076055c41842a185be2232045c9cb0c8218d417483b70c7a15fc33380d10cc603143328001035a00bc13d8a8f01fa03cc0189167035e0f7c071847908aa001c1978057032211dc211842706ee0a845ce8075016a1b4c3e686c90eea122c244852f0a6a2b3412a808b080a1784294ccef22f631d2202c6650cc22f0c28d8b9886ef001c0c883b70c6a18f42bf8a8f00ae19846c68d2d1a2e32bc64680750ade08dc16f815716aa2a82150ca8f07be038c003832f00ae0a842928075016a1b4c36b87cd0f921dd43ae848906ee145c65884051a311496697856f1a090a861db86350c7a15fc54780e300ae148c03a82a08a4719846978d05193619cc16f8aa0893b001c6668cb70ade0edc31a863d0afe0aa4071847908aa015c330819108ee332c3398893054302d436986d70f9a1f243ba875d05410f2e2688b4919150cee0ab806684a3001c0c8847308aa031400086650cce09446618d7b1a1e272c0d68ca701e60b7c4bf42c5a2de1af212ec007000219943318667197a347c03d825c8567001c00086650cc6199c6618d2704bb471c0d64251800e0cbc20181888323077c0f18caf1396332a0c4c07707be015c3308663001e02d42b686d30c261f3430e849c801f015c03b919b1011001e00380df01c2003c66b80a7055e458a0bac7550eae1f1c86241738f8e02ae3ab875506d9)) (q (ReplayFast.packedGroup 6 0x92a044c07101110236038808c84bf01d412f418f80e6063a1e2c05d078902160388084881301dc20443c380ba0f0a1e4c05d07910f1e02e83c6849f016c127414780b2051a0a1c0590285050602c8140880f01dc203408780e2021a218c4830861102e03b840a846b198411a47118f961e9a387c7cb0efd1c363e587648e131f2c39b46f38f961bca380c7d10edd1bf63e887268deb1f4437e40158f920052377c7c90e1d1b8e3e486e28ddb1f343a2433d8f9a0cf2374c7cd0ed11b963ab87548db71d5c38046d98f461e8236bc7a30f1d1b563d187828da71e8c3b946cf8f8a1eba365c7c50ee11b063e287668d631f543d446af8faa1e92355c7490f751a9e3a487968d4b1d243bc46a38f2a1c42345c7b70f251a263db87088d0b1f3c34246878f9e1c3200ac6ab00291a163538014867b1a8c00a41d183a20cf2341c07d2209107603f841c814b01e405240a180f2028220fc07f083d108e03f84228b83198c2e0427b80fa09ea139c07d04e509d603e827484ef01f413b427980fa09e2334c6610d1518f633086888bef198434243258cce0c922f9c6610d0517c633086868a23199428845c58cc61712289c6650a25143e332850e8bdf01f486b43cd80c20f320a4c05f0291054602f8150813f01e404f409d80f20272051c0790145052e02f814a8b87198c2e145c78cc6171a2dfc6630b7d0c9e33383268647199c191459d80f643220d3c07b034d069603d81a4835701ec0d545158cca14521e7c061079d0f4603083d085cb0004352417182e20b922c5c38721d514b60008c468a5300046214525800230fa291c001187514760008c36893b0004619448f800230b2245c001185111de0008c24884b000460f44058002306a1e9c001182d0f2e348866e876f175c337437782e20cba19ec07301ee06c40c6433b8ac200d2197c0fb029b017c0a642b981c20ae2160c44721c10af60f3814f80be053a14ac0eb00f2027c04e8227052a0892159c5db05190a8e14d80e506ca0aea150c25f0e421c943e787950e561b3c15d808506c60a8a14ac69f219d02b6056845b0a6a1b4c3e687030eea081c15a848c84c31514337425d80c20f4a12dc23304b30a1411f425787aa094632f84fc849b173c14742358bf61a3c34441ad81de129a0d4c7950e8d064e38b87c90e8506460ef9158831701c406d8285008602120c4c0150d621c6a0bcc0f502aa05020a2c00119f504de03e90d481e7000461740b580b60932056c0e908b602d2045c6d9016901be5728088801f24ac1998934800f2ffc000c00f0002199433086630cce001c03f8377035a00c421280d100dd001e003800f0116029a054c7b70dc9022e00780010cc2199c157806f86ba0d848b1836305ba1994333807b000206b40799167035e272c037808b11360784676408b992a075c657400780de02a4057800f000e000402b86610cc6199c65b8cbb011601f48a882ab04f609f41ae83610462460a045c007198601bc05480af001e000433086630cce149465c82af06ba0d841b182dd026e02b430e871b0c2e184c3ca846f08ea15b43b08cc510123302037c17900de01fc00086650cc6199c0a281ad00621094068845508e6095c045414580de003c0038cb719760a640a280a680df01bc0bcc17901c2001c65d406f801e000433286610cc6199c037829506ba0d841b182dd031201ec4e59167035a458c0d7802f01e609ec36085228313001c5528cb680df003c00086650cc6199c037807b035a00bc8ca800f014e062422a86650cce01bc03d8001035a03cc8b381af001e272c33082af06ba0d848b1836305ba148c41a845f067a329a0c4c00f00de450c045c6650cce01ec00081ad01e600bc8b381af1396003c02b86610cc60d741b0916304f60d8c16e81a90a4601d405a86d30dae1f343e487030dda080c0a08c9480df001c65d8cc3196e01bc2308cca80df001c6618077001e000402b86610cce02d44d386d70a4a32e43e482af0e2e2b7c1b0400f800e000402b86650cc6199c0078cbd1a6617cc03d89cb035a05e4017803101e603f40458d4f21f610942118d4d01a21154239846b084e097413d8cd1182a355403a81e100de02d2045c00f1a12001c00785f3107e003c69980070be632f4332866700f600040d680fd1906055c0bc82b90d7a1f34369829900ee015c05a84611aa901be02b86d30dae1f343e487750dda01bc65583cb1b0501be1ef861f0915003e003819112ba198c332800f21f601fc20080070002199c03782611982343407089cb035a03f4128406f801e25740a286630cca01fc00086410c6a1984333806f139606b41748031084a022c2358cab1a2236146c182df0ce61344542406f92ba0514200800700ae333465d8cb7135e119c0708a6500de30041c08cbf07b63044359800b049901be0038ccd08ce10044d78cb70cc6199487d86350c7a15fc235806f198a127443a41458cc6199487d80070002015c330847322be30040188381224e32fc65d8cc1196e466465c803f07b6038403586bd0f9a1b4c38980b5227611642b682591989003e0038191001e051439781890cca199c03d8001035a03f40bc89cb0582003c39781450312062c0c984631829064e8b080770cca199c03d8001035a03f407981791396015c05a86d30dae1f343e486bd0dda10140c9823518aa) (q (ReplayFast.packedGroup 6 0x2e461b41d583aa214264cc2990ec1325e14c82108d671acc05a4c958c86191c11e477784660a9c05a477389121dcc3bb4c91887e0e0420e4c8f8ca617da646c29d01b64792645c07500e6389c1908de08e3f01640f0871e990f0e3c3244c85817202dc1c08051006905be0b7814a990704140a84c818ade31fe03b85a9046e084405a87170e3a0adc35585f498fb0eac2b54c7b8446126c2a74c7988e616ec1c7841e98ef228c2a7478d8d9e1e3239fc1870e7d31d6333866e8bff17fc639c6510be5304e3298347182531be336912e96ab07a45aa4c6b95ba3182634c1c9038e01340504c658cda114c2a084c298c70b2c08c82da98c314642824c5d8bc216aa62dc33306d131562748a5898a3013c05247af80fe01f43d74c4d80f201f42ec8290988f12043104c4398863a0c2148e7c988710ac2168f76987f192c2f84c3b86fa2e8261bc62d095530ce31784aa985f432c33b4c2d8b8a171c2e48618982b0c1c60a4c2b89ca130a147c07900fa0a3a614c07900f6072a610c07900f63082612ce751d0e0b7c74541b384aa06ca607c07f00f6144a0d9c07d181e30940d981b51de53096607807900fa39bc0d88e90984308740e44c1f880616aa60bc07f00f6305a60dc07900f6072260bc4af0a29305617d882898271a4c2f845758aea1922147c5d5051d1cfe12a83190b5a1b3c39f4c0f80f201f403d8e891f3206dc7764c0d981e303477a81b51d29303e6078f9a982317ec3194c0f9dde06dc7454c0d836206cc7384c0ba2ae0502604c04f014108e611c823b0c91301e324823b065130163c4879b0a75300e03a82970e3d102e62d840a97ff016c119833c88c7118c1be856f07912fe603b84610dd9078e15281e323c92fb606d80e51b2508fe119823e979f07b419081a4979b169c13a4bc983d2034a5e3c43d0cdd2f1623a83d097872d54069807b0651205640a8506878f055c0b28f62858b11641ef82c5078d2f0614c829d1e112efe1f483e51ef12eb60ec80f903192e763b286cc97332a2c0424b5580fa0aac0694b4f8b9a17025a6c10706b52d2634286be920301644804b2d846e26a258cc6910be52c5632a864895cf176c04a828e95cb07ac0818150950f11c45434ae383da0c84155835695bf0c8434146cb810610d436581ba95bb1e3436785e30b552b5612a85e320952b4e2a6854f09e2129a568c2210a992b3e29d8acd8db21f72563c6990cdd04d607e81a4825f04d400d812e95870e742644abb895e4492557c2ab06bd2a9625784c2951f139c52c4a8d8b9219ba543c38707991a56332866e876b1a5433743ad875a007c1da4a6b81da0282532c04f087e0e041d74a61866619e252cc4af0989272e1638328938712bc26349c18a8a071a4ddc2c705b526be1d284c6935b0e8426449a78d3619ba4c3c3a50ad5260613583288b5f178c2d7497f8aaa16fa4bcc4130a1d25ae3cd853892c70674288495f873e114a4aec69d0cdd2546100853e928715642ab8034926b12bc287492b8c72143a490c6030c02034c45184a10a9d246e30180d29147086c10780d29137049c16d4899823a131244ac5b50cdd224e13585c0911b1984337487f84d60c8a3b6c4730c291bfe15583210ed91b2e36586fe8ec3016c3b091d52296002e8f2800b016921f603c80eb01a50fce1bf83f321e521de027809e90eb21dc0ec887490ef21dc79681e11f5121de0ef81db03c63cc243ac1dd03b63dc23adcbf10eb521ae07180d701c23ada41fc3c5058b0b1403542a9907e38ac1548e3890a30a6c1b28338909b156c2df484b81b610b4022806e907f0a7414d8e44907b20ec83483e720b920ee1ed83e120c120e62378614906f176c2284835820e0b1c0d2483183be0b7c0a0482f81fa07940de81a484bf0a7c11b825e90570374022842f01111b8e2e586e2821306948b281090a1d206e06884a68313062405a433b8ac60cea409c81308b611948514813a16e116485348099012055c0b28f8a90133b940af8f248fab194c2f947d183d208921c5c38b071219223e7c747075d1f36119919122aa092a3e5c5cd0b891f2630485f28f8f46348b447c58ba619ba188c31103b606323e1c35d06be1eee16683288f730d0406947b78c32185c3d7c55b0b891ea61bc83c28f4f03ec0a84705840a021c5f887048f4b1d1c1d946e38aaa1712087c10f0dc61b32356c6ad04091e5e23687968f4711b487942c18f4203ac16047a18c6218bc337479786fe43ca3cac03307611e4e0d7810e8f1f197c27d478381ea1d0c15c477f855e18623b7c76f06ad1de61bf825c8eeb09f405042a181c20a5c03a828100720a823b9c6a900d51dc623a837f07991dbe15785f28ed707bc3b4c0fb02911d9e2e6866e8ecb1aa4033475d81da1114050425f810a225412f475781de089a3aad15700cd1d2637283688e8f0e141c186488e8b0abc33f835e8e871afc370810e8e6f1bbc11f472f8db214e2393c29901b6010c14287268e5703bc25242c189560b042534295809a070c14a47299226092a056c0e901591c9e03891aa80df01c4037421180b60842359c05d0d651c960e9918a8a430a94290472388c246da0bcc1d302f11c860e98b2c8e37074c8c7471980e225aa38bc29f12a11c4e33390fc80d7015c035406780ae019a036c05700d901a602b8068831b01cc0c6424b80b6) (ReplayFast.packedGroup 6 0xf6472783dd1cc614b41ea80cb017220b63d0866f0886129a006cbc10bea0f54006882d0a8615046fc8e3700be374c0e980e50a5a032c05c8c190a5a16e4727866f084e387c14c80611cb2032402a802519ce176c2e684471cbe09d46d3845f1c520114140806e905b00342fa83d5105a398c1eb817f0cbe393c26084fa8b73214c337447b88b201542dc8e2300ea0a7c37686c919f633f423d862919b639447248c811c5933f606580b9004e005c2eb85d90142107c7018d9d1c920a0c215808899f717242e5847a8b7303240128cfb04ea17242e585b908f601dc7244cfb8bb21754144847b00e23672429c4c110a533de72e842d1b4533d632f886e905b30d4006cbc10bea018400683e507b620b427484e7215a018402f85431f0a3fb40ad880299cf032c05c862f0872129a416c3db07ca018402f882d0a863e147f6817f02b61fe2416c061215900365e085f5105a0032669cfdd07be3f7a006c00107aa01840138017001a334c1ef8ce719de130467b4cefa13a150c7f14ce78a8a15046734cd380c2009c00b90971fda13041d983af0a8a0eda006ccd300c2017c011801701be003484b8f85098205fc0e9812d035e33bc80b400d99a60f541ef8cf50a82003427484e71005003600080cb019202e4012800d02fe1e8433784a7088e176c2e6900f1d821fc413a82850506411a006c001001933de1d983b7075d33d606f805f0046005c84e8f8f098205fc0e9812d203606bc677c6ad2321334e00083d500c2017c013801719a613041d983af0bae19bc2a2854119ce056c7c283df1f1d339e7fa83df1fd9334e030805f19a60f7c84b4cd3a13a150c7bd815b1fc5330e06380b900c205ec113822d035e070c1b187271d8d32f60309035198640ca659d01507d2404a64dc65f10051fde0308db507d23c8466483d5004e005c1d783b109d21fdc2408595100117d603085f51e4530663d084a6978320b43afc7f5110917d660c83df07aa17d41ea8c1907b60f841ef840500be3cac7948eeb1e36150c2a08cb30ebe110c337475f819602e40138017094e0ebc1d8858109d2326a008cdb907ba36da006c8530cdd002602f8da903a636b40308db500aa21446d78dbd17820394233856f00120f240068011120100263af91d521de47940048142905b14bc4164c9999320f22448c28500dd20b606580b907aa20b444884ab0c6230cc6694891815230f2416c3d5105a22443fa8cde99630a944b3489181520f5465e8cb10fea163444883c110dd32c63fa8cb101520f5429680cb0172018465a90aa8d3b1a7463a4c7f92ba121a416c0a907aa17d62968cb71e51121e06380b90be90746318866e81530744030805f1f0a074467780611e460f543fa848708fe074463f8ce7105a13d40c0815307ca031c05c80610046005c01d80f51fda425c25d810f1d9202a40d781b1013e3ec421f850f034d02a6030803b022202a43619191202d043e0db810e99e733cc7ce81b51d3133ce0db81b11d1920b61f4882c99e3055c4014cef98fe0fa4673817f105933b62ca83b099cf31fc1f483d50fea13f44164ce58cde175c2e8886099c715a4337489f8cde0ec42e9889e99af104c2df4cb189b621ba63fc1d1186b018461a47e58d1e19ba0e8c4850fea074444f46ab86de08b223dc5a50ada38b47018233192d0a760bf84c109fd07461eb83df07ba11ec23f8487090a0f543fa805f00aa335c34e868f0c56074470f8e671c9e374c71b84fd09ea12ec0a9817f0302143c6dd8df901ea074c35587e51cd60a748cf47e58192031c16e835f19611aae03887e5087e369a2fac181045907463fa80cb0192017c02a8027004a399c70f8e4f1ba639ac71b82a70ade338c6f1807303b22adc36e91750d5617d42d38aeb1cbe31fc71484fd04f605fc0c0830f1b7607446fc4ce38196031c70f8e6b0ade0a9c02f8dd30fea015401181a709fa054c0bf8181039a36ec6fc8c9101ea074c72f807718fe467c71482dd0dfe32c266bc3d707be335c7274cdf82fe13f266dc0cb004e3332203c37d080d335e1ea8ccf19a714b4337485f90b60f0442f4cd199a2364c0da8dd699a306dc0d88d90999f009c00b85d30ad20ec2087c10f010d33362e985c9083d20fe3f389008feb197c3fa40138026001441f4ccb87ca3dca664c06119920f7c1f28f16999301846da83d71b6533162cf886c90a7009c00b85690765210e2ec90f68fff176433747f5998a1ffc3fa882d80c2399c1ef90b08feb168c1858cc5018e02e402f87f5060e0bdc1168843105a3cec09e8852998b0c2c2d187fc998701841ee83e91c2d1ffe185865f060e032c06380b900c2017c11685a30b22167c25587fd1cc23e3481d90ab20323fcc838815b10860a643f087ff077e1c9242acf471c16056c7e147fd8ffa215443484e110a5215626e84df10a91ff63fe87f509b61fea660c06100be399c6e984cf1cb132fe81f84cf1ea532f602f8061019602e425590bb1f1e42b41f084cf10a532ee2f287d29973172c20f4c33819602e46194cb78172032c65ac7a1095532ce0ab815b1dfd32c602f8dd305be390a657c6790e5f1cbc3ee4cab866619e4653c367194b1b943ef4ca3833a071a3bdc77b2211210e42a87f50402210a64fc15b02c23b9a64ec34306e9326e3ff87f507821fea61bc5390ef71dec3cc48518196)))) (q (q (ReplayFast.packedGroup 6 0x9c00b8405075e13041d880ad019602e43fb83df0b2a129c64447f78022197c1ea8017004e10141d784c1015a003402f8da90fe3134443745b9853215bc3f58210880b00441ea8405098205fc3c7449d80be075c0f08dbe880b003405680110b72101424e842700be3b9c22285431cda3b640eb8edf00be36a406b80391dba01541df8eda880b16e420283d5196e322235ac6b5091916e605683df0022003402f8da9093b134467a40ad87aa004400680c70172018401380170a3a12742dc8f1f0cbe02b42978535090a11fc77c8181045a0dcc672889e815b01846da87fd00be3b8c0f0845b01c63c1402a80ad0fe247943778f01007a09161198244815b01846da87fd08b6017c771882d1df2056c05687f70fd2212e3928f00815b018402f8ee31b6a056c3fe81e101c6015421380ad1ce610fc78e8bf90d7a464478040ad80c2017c7718db502b61ff40f0845b01c60154038803900de02b4786482d8a0201846da87fd0cbe017c77181e108b6038c28e83d500aa060441691e50dba244c353852709f613f425d85450a1e2f1c030805f1dc63c143fb813d1e0208cc125482d8172018400b807100ee01cc7398f1d1de206fc21f809e8ffb018478282991e191fc6065806100e201dc7398c911e3916e6030851d00220f54260817f0b72197427d46ab84aa430a2a3c5e50ae114b62f284f7866619da24ec01107aa1274030851d1a06073a24ec3d51a06018428e8011001a032c05c84ab094a10dc24e84bb0a1e13dc43488730a3e1f9444344f780220f5400680cb0172129421b849d1a0612ac25d850f09ee21e4030851d0a32145c3f2887089ef018428e865d0cdd127627a830b09ed073e2a0866e8023003402f81cf0022127441684650a8e38d47308dd11c3a03a414c84d10fce1c7c705914b0466092c16e82df1c8214b468285488a5b031c05c852d02f61aaa2a3c82d07aa0f7426587f10ffa21a40bd8546905b018402f8e551cae372c29884cd10d21fc64168548893b018402f849d0fe20fa47c0815f1a0d1fc60308cbd00be42ac8348f8301c6116c14c81e1196600f43f88cc31fd614d43f487248fe3031c05c806100aa15242a5869f02f608940d781c31d8e01c41429134893b0f841ef8d7e839f00341ea80cb0172017c02a849d00022f043f883db07c2212c0e78f631ef2038468187a121c23d1c2538f3b007a109c22281d7077e3a120e7c00d0fe20f5424e800107b60f8442584d103c20f541f083db0002032c05c80550f42129c21381cf10760384445806302b63f8480682c1077e3afa425c0cb0172017c7a8902d09a2212a3f8c00d093a00041ea80cb0172018402f87f1206a3d341f384cd2052212e3d0884a8fe3003424e8bc100020f5406580b900c2017c02a87f11f063d7c1f380e105323dcc68187a121c2129c7a18f37086e00f40b381d71efe019c5fc86bc8fe3003424e800107aa032c05c80610fe220f48348d03099a19bc318884b839e129a3f8c00d03c212745e0800107aa032c06480b900c2015401282990fe2057c0ad8feb21c2340c84a87a10582339c25388371d8e42942e6846104ea212c14090508fe30a6424e80e1001a07845e0915912ce0b743f88d07899a20063fd87f3861621ba3f8c00107aa018479090811a0a1534337817b06de1fcc31780cb0172129c2ed87f11001341606480c70d3e1a441af4cc587aa32da5e0c3d510c7032c05c88630955222e232805503c213443f3800381c20a6437689010d7a000c033449d9882003424e80070f4112761ea80cb019202e4030805f004a129c24e851d1c5e372c266882d0cde176c2e68447101a09d44298d9e893b02e41ea80cb094e132c1ec81cf1c5a20b424e80c9004a19bc2ed85cd088e203413a88531b39073e06580c9018e340c2228293101a20b433781cf1116123a416c65b10dd17d61ea80cb017212ac30e8cc510dd004603080110bea3c841f48f1e8beb0f841ef8f26802301840088db48a8f14cc6fa452d80be37dc7308dd10a6a1344434400d8a5a20b42fa8bc1001a151c68283e107b600041ea866f1a06427a682c3e107b60f7c00083d500be015401380172076426c7c690710aa219bc070817b0ad240641d8803d084e176c2248ecf02770a1409d83be905b2f04006882d0a5933b667684a69a07032c05c8443199e129a431c0010f411fc615a87f0908f211c15a8862973b03840308ffb1d5a00f438cc285173a1c62680c253218520b62a3800107aa032c05c806121620f9c1f49097105a42b22a3c0610a8e41ac1f090728a8f1a6c1ea80cb0172017c02a80e11a020f7c1ed83e1207e427c85d8f930a8e129c80e8ff7084e111401e81d3077e3b52680c061206e340c14c8d0101c2018480a815f1a0a077c4b34d058d2e1a4434f80c9018e0184841835f05ea200a681c2991a020384348869f0192031c03090b102be1f3416e82df06be420a680c06100be3e12296c00d0a5a2f0267fc06f02771fc409d880c99fb0a640e9805505be0d9412587e3228d33ee1ec8e2e9983005c5358c818baa19ba1dfc29904660a140378089077e1b3448980b4852f0a6414b8e1090a70a041428dfe909321b442482b5101914b61ea80cb017201847338e5919820f741ec8e631c9e14b4336869f0d362124253886d1c6e111415a8293101914b60308e591cce) (ReplayFast.packedGroup 6 0x27c0e9843f1f5a01dc22b8fa505720a648c340118022074c02f806103ae3e121bdc1cd0fdd00461ea80cb01720dec00846ad95160ae21bdcc350012058406f803b06f61d94383437b8a5e30d4004816101be08140308009186a1ab40db805f1cfe03d4756816101be00ec08683d50d6a340c75e83e71d8e197c6738ec300ce3a843f6837b17fe1af235ac05f00c239fc28e866f1d9215040c186b51d8d1ab60d781610d591ad626687fa8d5b018428e80b9002e027c222810d07aa017c5e0818309921fe2353c5350151004600884aa815b06dc05643c980ea08dc342410f808202b606c8086808b06dc382403f81b2043a008c0610a3a1e82006c4db0ebd00261ea8061001a004401f8045015a00243568db480130f5402f865f0fee1ab46d48dab09a200240a984fc815b02b401f83c8891f018423dcdef1bea0f5c6f843c98ffa00440bf804504ad0a561eb8e1a81cf368c1eb8d9c80c738b41eb8e32808b00fc0568011001a0324063806100be0154012852f00c6039c1e4851d1c8e37c46e58db50302150c13081e11caa0a5422d8d9f00e2011406e842f1c5e0a6435a806f0c3e09f41408e5b1c4a16dc13a43c987aa031c02f848f079236cc6e48def02fe07842a182611c960a5432f8d9d01ba11ec0218e0287930f242a18deb0792150c32f8541091e0f54295c66f08830a6402f8dbf093a123c23280550cba11046738bed0ada37cc3b0872287930de41eb848f08ca14bc06580c9018e01543fe88791bea05fc0f084d104c20a546d18e3309161d8c35383c90a5615b42b786711cca18a430c448b80e20a6406d86dc81cf018c01f80ad002200341ea8061091636d40308e4701ce367c02280d90a3a075c0f988130a821e8444f866e902701846cf8e470a9e3954336869f0d3610bc2298861108a0a4c71782b51015039e030805f1b9614740f980c9018e2f042a78e550d3e1a4422d80e71c0a38bc119829919fa38f4682835d05ba0bac187824b10261c540d7917503822eb46ef4bc18a821974337489f8196032405c806100aa009425384270bb6173421c82751ca63894230829f00de0a04717465d8cda032c05c84471982129a245c00d03e602b401f865d0cda153c247806303ae0f5406580c9017200943d084a70bb617342238275080a122c2688d9b1b32365413f880c912307cc02a866b0dba2fb406c8d9a8cd70a64335488788ca07cc3b183c90ada110232ec00d091e0044056803f0cde150443c84d10cb921e602f8dc910970f5c6e7465d80220034247866f0cba21ba3feccc91b6d123e06580c700be009c0118665084a300489384d1028a219a245c0110cbe02b401f8c31001a0044056803f00c60f5c06c807103ae1014268846503e60f5406580c901720094245848f1c6638042a082330f4219bc25384410bb617342b68275042219ae14f8e2089170de41eb80d900e211940eb81f30a5e0f5406580c900aa0a6436e87630d4e0f24295856d0ade19c42208293101a0a147048e0f0c5a1862220c0cb017219ac336854f0f42129c2eb85a4880b0f5406580b900be01542128dc91b1e0f5c02280d91b9e1e8425384271b820efc6e24063807e02b4008800d07aa018402f8e171b86385423281e107ae386c2a185411bce012e24580cb019202e402a80250cde1e8425384270bb617342238dfd1c2609d46cb804b01ca0a5c448403f80220f5406580b900c2017c0008063080a0f9401f8f051e9a40cc0bf82510a8615047e4815b0cde1e842538427088e2e74810403f8002004401f8441039e1ff2409c023002e04cc274812a8ffb2f0422047f783020942356c17f04a1110601f840507ca018c008800d07aa018402f8f1f1f0205fc0f0865f20ce110427e446985be1c6a220c29901c2017c0308f810002032406382611fd2153c0ad871b0d3e1a444b382dd06be41fa150c6ad00cd00fe20283e500c6004400683d500c20a8401f82370466404c06580c901720184012862f094e176c2e682751ff90a86030805f1dc63c7c67388710ffa3c7477c807708c2212a01fc0110cbe05fc202803f00c600341ea80cb019202e4030805f004a0a84220862f19ce129c21385db0bae173422382750b4a1fb42b684691ebe3f44821906503c2037c14f8461042111a6030805f01c20a6405a871522ee452c5f886bd00ce11a47a188731cfd11a638f815b08c23f9a220c66d0a9e13f2150c40507ca018c00883d500c221c48099067080a0f9402f806300c20f5400888711f0200fc00680cb004e038414c82a10fee15b405a871522962fc43f6871f08c211a440990af0b6a107c21384411d8a21ce142808890e3150c61942a18192031c05c8061002e009431785c90ba617543148cdb05411fde06580c9018e02e40308027002e00942d285d70b961764253841f0c2a0a8613a80a1214642bc8278ec50b520a82202c0ad00c601846ad406387be0f6c0568d5f002221c42a08543080a1fdc032806307b60004056800d10e600441ed80ad10e2150c3fb815b19b921ce213805f00aa3d2c79a81d70cde111c73e8f41077e3d72438c7f702a6095c00847f7801a004405683db0fee21c40bf8f0311163c2a438c00d015a0f6c3fb882d89a21fea3fbc05f194110161ea80ad07b60f7c00080cb0172017c2028c191eed1016008865f0fe20032056c01107aa)) (q (ReplayFast.packedGroup 6 0x7d40058cc503a6037c01d815301ea009c00b852f09d20a7c12d83af084e011412280651d75096e0e980f504b62cec3838205036e3aca14fc0df000206343aa825b80ca418a0fac0df01ee00441ed8009007600040a981e301ea0f5443184e903ea0914032818d205d091606f875483eb14bc0e9800901ea00440fa8eab205e06dc3e3806483eb14bc0e9800907aa009c00b83af084e011462c40f78022002401d81e30302054c07b80df048a07d403383df01ea1af48c68065207907d606f83db07be00ec02a800b00ce417c02a800b07be00ec07a86bd0d7e4634370872103ea0ee421f906d200601dc5ff400b83a6037c07a82b905321af4354918d22ee1c841e083bd0015091607a824501be0f7c75191910d7a46340328ed0848b037c01d8067036e0aea104c071041103de1ed83df007603d4030805519a63f2c07b8e9b00e2035c7e08209846608248c883b9169103de7e08fcb0076015411980f7087e3fc47e9807706fa2d2415c4209846601c406b91910d7a46348bb8bff02860eec05780b483c7002407a801104120f841ef815703c640ec83882b90d7a463403290ba83c70f5400882090012055c00080f5021a0a7c0f1818d048a1fec268825a853f0024104815700220f6c1f0902d213e222c41d4245801204341ea80110412055c00080f503c60634122825b8022002401d83e1207e3b5485c907300e20df415c86bd17fe4072122c4d10fe508260088c4100120564267880083a30db429f86d90ea5063e00b8ce3076105062748224802b010403880f503a602b406c86cd0d922cec00a86ed049205020c6cd03019602e422284a5134e129a07bc0b9002e02840fa827d0dce1a8c121406583c213440a14011802230d400483d5019602e4030805f004e005c0e88065031a0f1c83483e920ce33b4030851d01ee3ad406b803b084e063c35f8066831f035c030805f1ebe408401d802317e2021c04481af036a40047d28283053e410c3e68bcf05be41520c6c06507aa07440088009186a00ec030851d031a055c0c780f7197a0ae435f8687048a32ca0fac0b9002e1e4c04f41e3804e005c21b90d914b20eba0c7c18d02ae00ec1ea8061031e32f415c86bf0d0e32cc12d8ec507d23b1a0c7c0cb0172009c00b8ced086e109c0ab80e10076019c35e86bf231a2fc45ce8299031e01840128087011206d4439827d05021b1c7cf8adf1ff9063e03080551d923b0c0f08bf8831b038401d80610a3a0f5402f8f8307d205947c080670d7e1b145f8873101ee39fc0c78427031a02220c7c05f00c23d3414c80cb0172129c30e82bf031b0a147a140f781960b02032c3d503a2002461a80110076018428e810d00be0604150820902ae01947c08f5f1e861a247b581e31cfe063c0c681bf01ee3cba0f1c05f00c2055c7a6803b00aa01c4142823f1f0a1bbc22d81e283b70a1404286cd0dde08fa0c6c05f00c23d3414c83d50a3a0a847c081810172015400b818f037e063479786f90dee01cc0ed8731011611f422b82bf1efe09f421f80a0831f031c05c8017044a089c04f844921b9063602f80611e9a0a6428e80cb0192015401281af037e3cbc03981db0622063c0c68f590a020c3c64882731efe09f4144845722720d8c0fa468980be01847a6851d1e8608cc14c865f0302031c05c8027002e0dbc344822505ba06bc125871517e2021473f81f50ad21c1622483b0810b0a1404246dd83c20502363c06100be3d0c80380f510611a2606480c706de0d5c4dd830c8413004432f81811005074661a8061001200440e882090cbe060467886888d6b0ad41b6468980c2017c6658f8083a3018428e810d07aa032c05c82a1107a13240e8862f094e175c2ed8689108e2042344c2fb103d0a8606580b910e2150c63f84aa83a3018428e83d5019602e415081d109550a86030851d21c1082610483e907ce424a104d09507ca42aa0fac261090d02c60ef8cb0802300440308ce08023002461a803b07aa018402f80df02c200440fa82a10162074c7a68f811ebe0f941f486a705723dcc7c186bf0d861b1c32f86870d121a9410486b5110a13a440146b580be01847a68027002e0ebc7a184270466123415a8242854330d400481610076018402f82a120663e043c19066854330d4004816101be00ec15086a78a5e1a9a15dc0f502c200ec3a141f5802230d4004816101be02e4030805f002e06bc0db81b103ea3e047628faf03a6027413e8023018e0694187805f00c23e048199067053e0ae44b386bd20fe2a745e78b2d209d07d600481b7035e30d40b080df00c202e402f8055002e0f9435a86dd1e9a39fc7b9809f013a10fc13e8f7f1ebe0a7c03b845705721af436286ed0e6207d415d46dd804606bc0638009186a0f9435a81a5036e018405c80170dba3ab4814809f013a10fc2249021206201dc22b828d06423fec812829b0e491b7600481af186a0f9435a81b700c2319c61a80090e0a0a7c05c8017013e02742ed81d307ca058406f80610a3a10fc82e90970cde1c6c29a845b12ce0b7436e90771a0a1fa2382c29f018e008c0e981a502c2037c03087050dba116c22b90a68e0b01d403b904d0642259c83e429f80c2008c14c82a5053e41545e790428dbb074c0b080df007601548c446b5836206bc0b080df00c202e402f8055002e33cc7d08f2f1f56) (q (ReplayFast.packedGroup 6 0xf5400a81e3001200fc2a2804708b2197c0378ccf089210f42b485a51b2e369c6ca8d9b1b4215b40f0823301d20a6403b821080df001c337404783c615141ea8027002e0ec40038ce2807f11641ef80b9002e379c6c98deb01d20a6401f80a104fa37940238233048637e435184d10fce1c7a01fc3df007e011c6f2403f87be364c21f8df306fa11241ea865f08f203d401f910309f500fe03b8de708ee37ac14c89a71bce01542d2856d007e3792025c011002a002407a804100960f54013801700de0ec42ca858710be120443683c1111d01be06e808108b20f7c23c80c9004a109c22785db0b9a09d4038805500de384c71b8e311c4219ac0f0837d040901be02a829710a633fa025c1e30012004400a804107aa032c0138c01009601bc043842701ba0f7c33780a91bd6379c04080551bca0a4c09d406580ca3792043c3d500de012c01380cb1802078c00883df0cde021c054c373090d021e0408de5052637ac142880f08fe202a037c0cb004e005c21e8cb90761012e0f18027019630041ea804b0a8a2f1c01380cb1802063a025c011004e02041ef83d5002e01bc1d88569009601d623c854e80df0f7c01380cb1802020421e804b0cdd0196119829910e60efc36681390e51012e34f869b1bf20a4c6f584d1109100560f1801509d20bfc40f4015802a078c0c0806518450056004801103c60194025806f002a1a9c43484d1002200240f18065009601bc00a86a70ebd00fe1198188802b06040a980f500aa01d40388041002a397470d8df508be0df40e981b701b2044412286df231a0cf41248178802b01d41ea818102a606d4213804101ea005401f8de6802b020402a80151bd637cc5f6829908be0df40fa8055002a0104040807101ea008c8cf80f705be2fc41e48ded010e37a40d78bcf19a10056020807101ea074c06c8015015901d6003818102a603d41ea8075031a36846c98d9700ee117c0d48d9a80eb06046fa8e331cba117c03b8e1b02a603d414c81d509a2398a037c04b00ca078c0c08153001203d400883d5004e005c03a806f075e0ec427480a91c3637d40e98e3305320394731846509a220fa054c0110166217442d84d1015102ce23f848110d2220c1e08581110100563668bf1167603dc0a180b307720052037c04b087e0f540f1807500ca06040088027002e01bc0388da31b261a9c3f484e907661f9c1e085870fd501be025843f084e0f540f1807500ca06040088009021e37d46f58d9308b203a40fa80411bce0a6402a806f050a3792087c04b087e109c1ea81e300ea01940a9800901ea00440878da31b2e366c22c81a9853207542688da6821f074c0328153001203d40088055008206dc06c810f008a2fc435380f71c360a647194075886e06d2025c1e300ea012c1ea8ce7004e032c60080b9039e32d2025c01103c6019403a81a90302054c00480f500aa012c6f98e191c9238c40e983790092039414c80f70d0a08cc70341d583a60394480404b8022001c0f1806500ea00241ea80cb0172075402584a518661142025c007035206040a9854109e6012c0e981f583c237e2025c66f06fa117c1ea80c9004a07d421388370b9a09d4101804b1bce37ac2208df88097117c025837d08be015400a88911b4e1344443420380aa38546f780151b3907d61ea80cb017230620d4c0cb004e01dc0d48c010a4506a60d481d587aa032c05c81d5088e19bc5e08631095507561ea80cb01722f0425241a980ee01c41ea80cb01720f4c6d087a119ce073c25540f78dd603dc55b40758022019404480630532078c0c0848f01ca074c0a9800901ea015403a81a90d4e081c0fa83050fc506a604482990302123c07281d302a603d40638023041220c416f86f1167606a438381d504060c3c0d781b1034a3782104ce4b00920de40c0848f0112054c71f830503a603d402a87e303ea080c15f82091c4e08161e48ab680eb0194008807508b2082203ac0650022018c0f18181091e0d941b1829501ce022414c80e503a6054c00480c701720154011801705760f5c3538e3b00ea08140d781b1013a377413e81a5179e0c3c711823713522cdc601407583a603d402a870703ea2cec03a807302f2388c6ee82dd15c50aee0c0848f06ca022414c80e503a6054c07a80551c9638fc1bc804905762adc1e48e27048a0afe01181af03622f3c6f042bb86c603240638c8b05ea0d5a122c0f504890a5600880650112018c14c81e30302123c07281d302a6002407a805500e201040db81f5040a1a9c10482458dda1b7c088420988ca398a0fac7070e062cec37680f7877a050a044c2951c2901960f1818102a6004400483d500020f6c07b81f5011206347e78001031a3f1c07a82b90d7a46340328fe2811307d407b801107b6002401d81e30302054c1ea80891f8e3a3c0da80d71f6e109c38c8fc4811307d407b81e30302004400482450112035c0708e9281130f540da84270302054c07a820905721af48c6806501123a7a0dac0cb0172009c00b84a509d20eba044c2b90d7e2fc401d81b50111082601d80f500aa3a4c1048fba836b03d415c86bd231a20c435f8bf1007601540118209010e0a040d781b51f7a3ee45e78f96848b07d400883db001200ec0f1818102a603d402a8e9701ae08247df41f581ee00441ed80090002054c0f183d500aa) (ReplayFast.packedGroup 6 0x101607e812a87a720bc2a643c98cca1f921e3c68d187d0efe000885886331d0418c43bd855607b41ae43bb8f1225aa1dcc031003e04c21bdc1f306d10b0652782c114650de635887bc8417082c0694373842a04c2188c34d06210d8e3488c72867b1a4c2f943118ca619a2162c473055a0b1217ac5b10f1a142a162c27b00662baa0fac34303e90b065148c6b14a50afe3d587bf0c410aee2f2867485732ccc2f28b2a856f178c2f68a428543199c4d3429f8f0e1e6214bc69b0a9d07d634981f4852b033411642618d1e18f212dc3c10ae1095e1988ad884a315fc2c790f2849316bc2f182458d9e090e3ed8676847f0ea42b54237941e089e2cc8a0c8423179433b420983ca034a103c1fb11a508162ca8a0c8407080445341f58c7a17c4328806283c7293452489fb14822864242911683af178488a41d5913a19da0e9c2ad0c2d06d6071877280e301c464641a981c60b120c7c5cf00290636021887280b7016c2454189807a08fa0b7c1e702dd05e616383228277172c4bf41398d1e17fa088c68d2221043e05c80d9014103de2c685a10799039e210841f095e0e0426340df8842107c019838d12c609e206cc01d003e032e13a80d1083d004e2b780128193067428940c7833a14443238328817302f405f82750066107a059c4830a7102b631d8322815313942a44089843a153a043c19d00a90216070801280cf0b1c192406581da028a031c473055a16f430a401380261aca02fc6910be1011601c804480ab12bc288404b8c921d1c023c55f0069011606b8b9900cd00fe1ae87d506ad009e2e68561082216fa00bc61101a2184a00ac26b0519004634387148017013c04e400980e603e40ec8ba0800713745c34001819602e402f83d50012004400084250006002c1f0803b07b60f7c7a88f791f1a06347428f6301ae00542528851084e3e542b78f4710e6179c3bb401580060004008800907aa017c00583e107b63de421283df1f1a0634742810d002a060c79d81b702c20dea00ac3d500160f8402f83df1f1a0f6c7bc8d03084a4382005c05f084a0f546e883dd07b2373c6e48d030016374c265886f001b1a5c337400b8bea132c006400380be0004212801107aa031c05c8027002e002c00a803f1b8636fc0c082a10152121c113800306c606bc6e28dc10cde1c9c2b487051b1d00fe02f842507aa032c05c8027002e0f7c01f84a500063ce41d880a919c500fe1ea805f084a032c05c8cb507be00fc02f842500063ce422480a90cdd00fe1ea805f084a032c05c8cb507be017c06380b91e9e3ce47418181090e089c7a28363035e1c9c7b040158016017c000801100120f5401f803b07be058400a8427008a011c7a78e83015a1ab47b0404780be109465b4045802a0f5402f8425019602e465a816101be0f7c02f805500063d3c21f8f891ec201dc22f829905721af437681d71f1d00561ea816101be0f7c01d805f019602e400b84a51e9e3d147b0823323221afc5f88687002a090c3ba8e82807f000402f8c1c802b06dc042400b8002004400483d5001600541ed803b0a82150c297805f084a032c05c866f1782340c79a8f7b1cfa037c0b081d70c5e1d6402240158016017c00084250022073c2a1805f1ba612746df8dc3084a0f54681865d0809002e02f800100220f5401380170006002c32f8dc5002a15a41d884490bb6363c6e08285102d005602f80010016373c21280110cbe37146e18dc10466005433740238e6e1b3200ac0e908b2017c6e185450d361a446e9849d002a15b43f68c96802b017c6e180cb019218642dc8dd480170f5400880010006017c004810d0192009c00b802500760f7c7a7865f00163ce464f80df100613a41d784271e8a08cc8c886bd0d7e1ba45f88687015a090c741827d14ca3d847c4827f08be0df42048bcd1eb5002e32f805f1e9e009c00b85451e8a08cc7b080e10532002c66785690762169421384490ada3a0c05a85e710e5002e02f84250cdd000e02f887907b60f7c7bb40018022078c01f802307b60f7c0018001008e33ba000c01100460f6c1ef803f000240ac004815700aa002c82f400383c60044011800902ae00541ea804a8003008c00081e307aa0a8400a80090046055c00881e307aa012c00a80090046055c3f0801107b600ec01f80f507aa0154297800301be011c817800b053e096a023c0090046055c00880151059000e02a8fe31f8e078423284d100063f3a011c03f002a078c0048011021a011c0aa82570cbe001c1ea80cb004e13ec26384af00ca123c01183d708b2393c0f084d1010e098403185cd06fa2bac724408790ce0f5c06580b9004e005c42d841d1c9210ac28180e71bba06fc04f40238196031c01380231cc6392c0f0846509a20de4433806310b6107472e8503085a378407381bf034d018e04483d504c2174c2eb85db10da018c2d2880d0ada0adc64c40658cbe001c1ea85430a8237e46f3852b1bd5012e02584fc807f00540f180090cbe00fc0aa8802807f002400881e3002a00fc04380651935021e0f1865f002a002467883d5000e078c150865f007e00443f88e6280cb001c1ea80cb017201540ab8de71bea340c0c68d931bd601045f68087094a109c0324087800e073a025c82d0fe900fe004803f02aa011e00a8c9b03c500fe1ea801503c60944025801107be)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1c842eb867f0ad6166c2c38513079e10dc0eb9073204638d4802906920ea3d8c838856f007a13440d4439f82ea067416382db02361d8406fc0df0651075e0eb8b0513320ad45c741d7873e2e4c15a8995132e075c4c5439f960e2c0458181d715e10ce6163819d05b6046c19480670672037e28980df021e02e4067879286db17844df4339833a0dbc63480b9019105d60ba869d0ff61c84346829f170d05d634e87fb0e421a34394829f058e17fc39086930d1a199c3ac85d706722e4c4cd886516120ad422082db0ad6046c1cf88f1168e0804242817506d920c635b87509043033c25247fb8cce1a743ac88210ff5209615688249043208414f882d86022e1a412c6930c790416082814c8ef71dec29c4821858e0a7c410830111e2046c16d482190420a7c1808b610906166c0a984a3168e13fc2708d7e90430a7c1808b92903b1974860469d8b321ca417d85990d3a207240fc1850656019a40ec599053e2e1c14f8599172a2e145c8881d08062d8240ec51918d61a145c685811725205e26d84e111d9204e28d82ba90231fb4407c04f0395203628b91089017178c27b480386522abc19248018bc21be2398c01d005e1cc23fec34d0db51abe35787bc815702ac3ef47fb8b321ca23fcc5e30ce91d861a187608c27067430985128feb094c2d647ed838e072c07580a08f8f007401983ae85eb100c17a45378aa62c52220c5590aae14da19cc5d7003e02641d484408327064c19c47758c8a1564358473182621faa394c29f141d008603d80210fc117462e88b868e330b54191400391e2000c5c0469d8e4218ae2ca86a08bff01ec01586b083230a9416f815701c206422e8cb8109b62d1a160c5590ad50a7e3c18667053e1c643e38719074a0e84333829f0e52128c04387ed0e621fbc1dd8d80853f1e0c38c83a50742199c043829f0eb228cc3fc8a090fea0eec5258a290ee6287214fc719074a0a7c16043bb890612144f7429f8ba21a7438c839b074a108c1d583a114660eec3f787f9053e06142ff87b109fa0b5485c8821104a100c40e45ff823a446460481ca8777199c2e8866f0e320e841d28a330fde1fe414f81850eea13f42c0862b149617fc85f429f8ff21fbc50489ff08fe0eec5088a1908060a7a1ddc3bb14511fe64ff84db14391fde325875e8feb286c5038a27149227f4201847f0e851c662cc87188777271c28b83ba8fcf11cc2f347198e321e0e163889a8e33021c38c87e70cce1d643fa878314651fd626c84c9023a28cc50e84dd11751e0e5258a29149e28243c18a1c8fe717842d6429f8a720a7c28446d38da6130a3f3c0870fcd1fc63f888b309ba27ca3f8c4e109b622d2398c5830e611f9e2cc87e68fdf1fbc5158517143d1cc650d8a07144e29245288a430a2e1cc23f7c51b0a3228423f6ca21142628045178a3514621c6e201871a8fcf16543f381270e320b023f5c787064a1fa60f481c68fcf165438c84c70c8e0b6c160ca4b1452282420182c08e331f9c38c87e38bae1f8a3f2c5d70fc91f9e2eb811d0fcb131c3f1c643130d1f86192832700fa0b523eac07b00fa0c9a3e3c68d19c51ec605b80c1045a306a29bc2d5006a066435845318a62422c29b8fda8a6314cc2988fd68a6b3f648448535211d0b5616982d500691e4e11681c88ec30c9c192807d0c761d82366c4c3098e166c366448f891e1d7a3c3c1c7039603ac116478389061dca3bac11d03961ac488c801d01411dce2018742888311042284765856a0d9a3b0c6930686443c19382ad0bed1d7e34983430be11c6638c84c28eb317443f24755874a1d4e1c0841e8e93100c63547438a2e0eec86047418a3632ea39bc11d09da1322398c4030d091ca62e883b48e4f329c33b47238a3e19d2390c5d718e91c7e19586da8e37147c56e85048e33166c27e46db8c9e0b34192819503321b6a373c4ef0dcd1c1e0e581c7021e103443e4705859a0d341924703859a0d3419142518c9a0674063840f081a14440e9864304a11be615a86228c27031c06585d70c251bde333803505a6012a378c51b22451bbe3c5870f22111bae1c084228cbb1c3c3c545e78d1a179a0fac1f50d261972374c1ff0a751b9e08e84c88dc3175463a44098a32102236fc59f04891b6e17482f902951b4e26386cd823a13f2363c6550d8b157c32446bf8a3e14645d146bd947e036451b46b38c8618e42bf46b186520c9415582748d5b191419141bb8f661ec436d86d303751a9e1c0843380a20ec2122c595147906ee041843303760e4c08684c681b317b412280d88d47199c166864f0c911a261af83228d0b03648a485ed0ce919ae01782748cbb0d0c05646318a3619d20d0c1a106a2144431c85f08c27068c206819d018e14443218647064a15ac155843f075209d40e48373004a2d52308c0cd04490dce04981c906e6072a24cc4990a9d17fe52985ed148917d60ff81f9116d179e32585f28b730e3464340d98bda16aa065c0cb01b2043c0ce81c9039605ec09845b18c721442295c08316e9032e01780310195148e23585488a3b03b404f449d88d611cc31941a3896e068c288448f8c761c4a245c46b083d121e1a686530be111f6323832488ef1d243ef4465870215aa056c0ad0be1116e0ff81f912051106575846b08a510b62d084fc840f081c49d4425819e0d7a204c51b172d) (ReplayFast.packedGroup 6 0x220e02883ae9103088c438487d89d2131243cc2b506d521ce300891a90e30d2c1a480d290df146433c486d817a02fc30b4869819a033c30b472786621c9a433c07900fe11423e1c07b00fe1452010c07b00fa030406187c30041219619889d690c71564430c2cf0479217e10e81cc90bb0cc445e410b85aa042a3c9c3ab0f25216e25784b306b51ec6614811d0f61042e863810b0069216605e829490a707941ad481f903e2cf23f0c03503321f82428c3a508a521261cd84b1098d17e62fc85c086bb07a41ae822c908f01ec03e8328907701fc41d446588ca411475c828320091196232827f050a3ac2232cea505023ffa0cdc19b08c9208612a831283d702ec410414b83d6052a422c1eb0206052241fc1ed06b520ee1c08034906f20dc77e8db902b63ba20a1c0f5028520de4168dd102c23cea416c15502ae37da3f7c7ef12e50e361c6841c903f2bb41968aa8902f0cc41b44815883604ea3c8ce3320be0f6c8334177832e1442085c78b022e066408581c702ee1faa398c7311e29195632a82d10c911c1e38387908ffb0cc452a47fb86fe1ee23fbd059201209fc824435d817a02ec1ae47ef93ba095452547c5822a00d23dcc2c9059600d23c9c39b0f250b4616782d08ebb013c3ae42d185a200d23c9c1270f191e4655c833514e90c5e1988679113a0c5a3c6cc6305b60b2401a478ba18e00d408b84c48eeb0cc41998a568e631cc47b7475986620c4a3a4c32d119d1cc60ab8e408e53145c47d471f8cae1922383c3330662298a07fc0ff0202192210ac0bf019e08b2105c21504151bbe07e81c88db7173c14646d586620842232c4b70a21031e13580c70daa119236bca0708fe27f236ac5cf04d6026c14846bd8d021922232c26b0aaa173c2e285c108e6119420e433f867e1ee2351c5cf0d3b198c86e468b896a107a342c4390cdd19d65c088f109be2d1a32ecf771b920f7c7b9464f8806147c293865d0a0918ae10781bd1005189e05e80bb06bd17fe21481b48b130dfc1e7453b892a12845e145278a3e441a284c17f0399096e2f0825a8a0f43fc80644ef892e13ea1a0c3410ce91356652867688130ccc23b84f6876b147c40a8674873f0d440ca83248607126c24880d282371e3486640ab823602ac51e82c711360c0a1c7c5ab0f1a1422023c55d008d0dce1cb84c686830cdc26a43038156046c5c542fd8d1e174c63a429f8d1e1f12128cc2f0f7902ae055811b060228b2045c08b0d16149a0f1c51f102a19e20e8c2b5194d05d65b1851f16e1037e09e85e31ecd026604c81cc815702ac17981d10236199c06f8175147e10245118309142a28e44e888b922121df436a87890fba31843fc84031476078c50141758156037c4b18647095e12dc184819d0d62009400e8325067e0d0419481310e0e032206fc2fd0155032e56786788157032c08d80ab03a2094414f80df147e280c51c87490dbe28ea06fc11b03a2032c0558251053e0b1c181817508120dcc1c7890b174a037c88482ed15290e3e33384030d0a31846bc86d708460e341c787dd0c921a8c530864d15250dce1818b6511ce037c88482ed14f905d65bb8be5175624442018517040205d214fcbbd172e1024511830311fa080426e853b0f3a1c3c88482ed151109465918b2915f62c44201840918d61a145928589164105d626e8c052181037e28c877d0daa1e243ee89c7103e19e2055c0df030a199c0f181d10196046c128840901562c945dc8ba7138e1b5c3ee8a610cf21c7c54b40ab8236032c0e8866703c6037c0c2825101560c0c0ba811b081228544e386d70fba19d42f18a3882eb046c51140ab8cce078c128840902ea02ac28386d70fba298433a86790bc60cac36d8a94815710244d288fd176e0ad410085e3015619d20bac409161605d4588425196522fa44dc8bab177a271c3c886e5147e0c0c35a8201122105d64e3878b0dae1c3c3ee91850cea0cac2f186db14e6442446a40df81be0c0c0e880cb0cce078c08d8175081227944b88a3b056a35120bac303147d037e08d81d1019605d4166866703c60b1c06f41758cce078c0e880cb023605d4327830101bd05d63f581d10196199c0f1811b02ea049c17b80de83c7174c1da40df93ca25c451f8a3b13a21fbc15a8caa8197078c0ce89630c8e12bc19480df0606032a102c667180e1ac20f1c19d03a2258c32386b1003a12bc25b839f06060dcc192832b0652168c08d851308020814128840d00c612ac35e858b03c5032e0ce80cb0a25037e0ce80de83a31fdc14f868d18ea046c2d181d10606174c51d89f7090a283437384ef142a110c26d8d7e83a3168c14f868d18ea174c3fe811b073e0c0451d85ff13ee25c445c8485056a138410081d08c270ad40b9c1730c4d17fe4ef89e3139e27a4458848509c2278409e8517186e135225cc2b5218a20c41b3439f810e0674180839f0c8e258a220c13d22390e7e39886b086e304f428b89c70cba135219cc78d0b550a7e08d868d0cce167c2ee866e82eb199c3588329005e05d20ebc5170dde271a0bac033097208e20b8c2ad04e9046e08d829f105a282a08dc175053e184c0b882c705b6046c14f859b0353205c5a184dd11b905c60ba819d00ce05c419c872106e2196c3154171858e05d40ce82db0236019c0b886b100661dd414f86670ec21d6418084f9073e)) (q (ReplayFast.packedGroup 6 0x13ac55d4a399496166451c49838662260c65286788f4f320c3d384c4913313a444c4c2d8aa6222a611c5e504a1307655289951269306e2ed8c74980f11bc40f44998d361262602c353191d2cc659890aa980717641464bef831a129c2a44b7f96fe2fcc2f68bf696ff178c2f28bee968b2fd45fe85e117f523be2f68572850717142df82ad0c3109461288620835306a45a288ef09be2dfa040c081050639e2600c27104790afe0c381f9065a0afc89045ab827a324a08dc403023616aa5ffc5cd18e92fe62e586c697e30cc48c24bed82b605746d24565966e1594886801d02552f3e25789788c1b194430685f28ff71cec18a406180c21fea5e6c50f03552f26725842b1c912f0e6218f74810302041418f3d050a3d525e0c38b21e52ef600e802f0259184605e8610814703ac05147a5809e1e925dcc69f18e92ede32885f08edf1dbc2f84bada1c62eb41ff4af9865a0cd457c4bad88d610725d5c1c9009a071a55bc077156d2e9e02b829923112e9612a87f29743250c5924b9d81fa069a28ec04d0a392e5e07e81e5034d2e3e0758b85809a027a534c69b15191aee3ba8a6886d70cb486186bb06d505ce240817296ef173466b4b71806609cc13c82ad004d2d8e2b18b0e8523173c13582909693048c4dd4b438bf617da546c66315192cee3dc82da90f30e9c26348318bb60a4a311c2b510f220c43114b378062007c0954b33939226cc24189929663297c1f28e56965b17542ed84a696570b2c08a82da965317843104b258bb215aa591c5e3188d286612a8a18962b173c13585c4962304a44dd4b0f88261f2a570c12905b52326336844b08a203b404e481f855e2f223a4c81f0e920ccc19a88c895b7005c30c84730b892ace2e6884c956310fc6044aa187f22a6e21b84a68d8f15542b546b38b9e0a4a125c2df04950f0e2888aea828f051c87883c2859f0b3c35986c68f530f5c3d44a6f847209ea370c389098d097623a825c8c370fd43d145bd855a11cc2de861b00c6107c347803304f61b8413a40e981d20a9c1ef8012932b10dc4ca45758af215d252fca5f1c9a0f7c84d4a5f87ae0f6c7304a5d8baa0a3212bc257164d282e5058ae1065a2a8246cca9b16520cb456d48c7918e29bc19a8ab2918f0ccc1988a5c90bb282c199833114bd1d2640f874911b1207e42e88c68e0f1c1c40f4a6d94da0cd45584b0b82be05940b38ed885072c2c141827f1cf52c2e73b82811e7d2c1e0268132960b01440994acb865207b419148bf952a192242ec85d117d014e32282d905920b2c1c880530069296e198833314b5041e08381a48ffb0ccc3fe4a8595962a141968b0e9607007401983b2845f2b341174b01824e30a257dc6e513052b76241853e95a30954465c2b51195219e2eb8866959f01e403e829090cf0e944334ab589ca26b22fcc5d905250a3e147807d108e1f5405583430c8a17e455a4a6189ca13124f9c9f314c1093603c807d04990ce620183390a0910d604184348f6f1edc2e14ab788be30ea3ddc07d00f61eea54eca9d156e365413f8d9a956f0a041418e008183030c0608c1506ad2ad606280c300fe01f46164aaf9b22140c6d349cb80fa01ec4e54a9d9b3237fc1428e20952f13ac5614a95806600c416b47e5874a1f92362c6610ca21b12545c4b50a1d0f2e33083ca951310342874a7d80fa01fc3714a738bb231f2538c5591115135619884d5102d298e09e833322360d9a52bc2af0b811dfe239877e94ab241c24188ea949b10ec076846b094d292610e854c849f111443b4193854a0b7c0c9824e871f100c1c74a4183ca123a51ad0c304a60a32174c34d059a1c1408182e88f2b00743ca4a31809a0292517c3a5098528ae20980c8944f015c51340e581c203940748df4944f016402e8dca804b00cc0158025003a1c62510c0510985286619a83129427178c2d645f98ab617e2508c0fd02021442505cb31156a0cd4538401388ce004a503c0d700d528062f880168d9f0ab413d424384861b3c2d549fd88da0f42465d0c3065a232a4fdc69310e217c24f9cca518b506362a480ef0a99008e0218285004606324f1c9e302ce056c7b149e39b8a057471a49d7805e04aa4e7c02d076126e61fc8550935303fc09549a5847209ca4ccc1ed064204223cbc501034d0fc61f88796878b0df422f83c480d300e403449978176033c253499588d61d4a4c5c69f0a9d261e0d28921803600c41d84535806600c416b87468a631a5c2a8414b8a6214d2081c10302950e1e238838704b91bee2e589208a47148c28745fda18e130a24ec49d0bfa16fa1a2c41b0a1d0afe37d8345062909be15f85aa810b0a64042426384de098c055497f83ca01ec07791a492d707940d2414383c213340a143c388be0df41e141d38b7a074a4b3c0ed08d610ec04f801f083924862aa85c0923717ec2e049018ab6224a476cca5102d237631c896291ab13e441b48cf830e271a45ec4ed14b122de2ef8570916313b445848b587f6131a459c649097a0b6a449c5cf112522c61d08aa48bf317242fc40898d3e022211fc5db047d0b162de82c49117175c4c3418d81b606320b7c68d111503ee07d816e83b7035c0ed48a78d1e248244fc69f15a122762b784632392093a448c6910a9d223e02891010259222e32585f3055e30fa443c4e50a992216328860f0bed) (ReplayFast.packedGroup 6 0x314a285c59d034e2e7461843198806061c18c850a990332046684d278d1e19846404d238102057c54e4371830e0dc2690ca010bed347e34881a118cd347668384c495a72b4c2f943d38d2212bc52c83d30a210dae0fc8255056a0daa40dc0bd103534664cb854e99ef2e141454bc98d22153c4cb876e885f18f40f4803e845702fc0678224828305041154429979233dc214842f1b410d1e1a380c110e1338630a863c907f20fc02f41cb99c2072a686ca59098a132425984b1076234340278ce09a2f0d6c0e448bf917e107a4fbcb53060227da689c11d0d22085c27481cd0aa21d742644d1193c63f52687c64b15a6179a220c32d04021102686c80f0761342e30a866899072a545e041e18c86191c641414783c203d40a342c398ee228c16180d28fd307b43f44d09977a0b6a65ac0bd094d00060008cb4841300041044bc380022f0a569c00115a52e3e0008b8e9937000464d4b4380022d0a59dc00116752e860008ba098ef000463b40478002011a40fc001103d19560008654928700044a140538002014a4fdc00113f517f600085fc8e33000438c4871800221c2440c001110125fe000897e90e7000443947e180021f82105c0010415042e000810a9077000441d433f80020cfa3c5c0010f151ee600087b88f2700043c9430380020c0a29dc0010a751e36000878c85a3000416842d580020b5237bc0010ded012e000804a96ab00045aa48a38002228a453c001114d034e00080d2892700042494035800200d2683c001218d1a2e288868b0a2534162c5857e9a071a3c5464c6f8002303c04483cb094212544388c6e805b17ec34782350be618e431b802c99ff24ac58c4cfd8bf62c642dd82350c7200b6329802d15c6144267dc1090a2533d66468bef0c72148a679c0010ca218344fd4ac78bb62b1a678c63b0c8a0b245038683005933be330829e8f931a4c33090ce871b18e43e4838c8d5b09ac3568b14814b0294628804d098d2c3e6288bf8945725e451586431333104c58789990a250d160008bc3068a00d22ddc6430c6e143c2dd8b1899db0cec3244ce58c96139c646433b80020cea646c001181e2b4c58c4b7f8b9616922e9cce50d6916f65bf8c8c83eb1d7c31c869306862edc31e80ad0a1e0f2c0fa85d30b79339e348854c99cb1d4435b86f88d73173c337453f8d7214fa670c8530399114e2eb8452981707940de8224815f035c3e69191015e302a583c00100f22c1c01a90c719bb0e5c261475b89a21d6a3e2c00102461f125e4cbc91b39336e1ed902a99af173486e43bf877e0b6a444c127111132be0938caf1135334654680aa999f32bc16d4ccb87b63fa2664cdeb1e66057c7ea4cc5953a11940af80809887140420e488991360efe32384c680030efc0008888877f166c2cc83be946b310c7b848318bb228d204dc09b1061330e2688f6290af0ff42a740018b32168c0008856998338b467d8e34997b36fc1ed8f369973190c4bc4cb798863dba65ac647178632ce1388328901f01444074cb1895e1672639c60518e532be32384c4995716fc2e282ad1349301e1558c06841301ec1044ca786ae0cf41b041e3830e078a121c5e304853286855861f20d1051e2688146899f139426444cd899e13348354c439886134426690809887420c267908e88cf017423391d6978712dc25a803488bb2a9c59c832d15d111666218bc31d0210bc7c4445788b2117422b90a8993f12fc8744ad38d22017c2a68b430a91246e58a8473112520ae05d80bd007e18f23d4c5cf0ac609a42e0406b80d6246c01d8c4a8eb71ea43ad882a820f07b418f8106927302f40688ad2810b0f7c042492d8176033c255400f801e24b449c4c9d86860c8a64dc35905aa200a5bfcb5109ba238a5a2cb7f168932663498c9c992f07e426a4c9384d61bea648c647113511de23b8210991b23e45a584e11745322e26584cd1ed5002e227800b08953226329805e990f104c5594c83978215fa3f1c7e3145d31fe2428b2898c3061c39cc32d0e72318255fc7fd157d31ee302884c939f00644e74c7988e61072635c1e90edd24fe6d8815f1dc124ce0ae8da888c301e41454029805204aa099c031003e04ca045c6071099003e496800e80e701cc2818461011524b6499892d127d2c168808b04925b0cd44964c67831a08942a64c61865a0c52499c331065a24ca62cc1ff102d31060ff84d4987f07b43b74c319242131a46ccc790a1d231e46388d8980f18ec320864714dd2ffe19a8678972f161c51e4b8f8226047c01a4b4381de301a152cbff1861092e152824a954311ac5504a8b881e2a2a24ec5c90939257e2eb895e880f117c2034a498d3e29223d4c4590f51281e3478b42851f3084147406981ae01a248dc039140d074e23981d2828705640a1402d8b92246a010c02d00411836348860c8387070c5c7424f837a2e5a02cc0ed049d002602c8008913f13a444f489d854e2272412c349104920b60ac882c8043006401046e18d3e31ea1bfc37f0dc103ae0758876987704ac097805115492cc62a8866d08952a6e0278381087e0ec252fc46b15350f8e1f18a5f07c20f741ec8e4a87c72cc461d83e707c6395261dd09307d2391a598cb31212930de27389ad8d2e1522276c4ed135930d628d8cae98670cb48894c31983602aa617c13d1951292e09e8f8c89d7))) (q (q (ReplayFast.packedGroup 6 0xccc5ae45a9a10e41242d490909c53113487d83d68ecf198c3b3405980b229ba713c48104a1389653485c50cda2fba711d0891c820f7c8404e218d2e153270ec70707ad386e5608a7f16da0afc57f4e198e92245c45788ab1232247448388d70bc607fc3114e01817a29ba3dcc2c70f722dc47004e1789b6230270ac1a710051dae422876b0649384672083db2101382604181871ce90dc61b88bd51762137448c4e07883624d2700c64508221ee26ffcbeb0bc62f8a6fec59b1715104620887ca9be715842e348d38bc2234a6dccdb9123137a628b8bb286e325a45d88919154e2ba45ea837117952da628b8b688a4f1f043878ba917d62eec54c8527121d29be14582930b9e29ba474c4110dc50d864748ece814f1984331866714f60d840534dd1822a048c16c89430c910a7614e84ff1ac60b6a6e5c4c1111d0f5e6e583d707b60f9483f4dcba0f238ec1ef9076977f3e345df8dd09497128c5254385870a0e0c0188033004e37a42ba82c716e12fb671a907107be41a25e2ce8517da3a72525c8e3169629e452588e196b62d042418b5091bf093c5ce89970aa11dde09e8080816b1ddc05a829920e921c6438837491b7238446d848311bd2c8e32384b115a60b6a1ebce3d07ae38fa482c5cd08a123a61f483df1d8d2396474890509022392425c58b178a04ea32ec65d1646212a67cccf9139936b647c88ff0a3e2472425c84b1b9516f66d685bc91d311fc24288e89bdb2fe42d24deb97f220ec3714de9875a20ec3e54de7882e034a6f2c9db01d617e256dcadb0b81378e15682728b8717042e1807f067534ee0288d3a9bbb1a0432b4dd79c1640641ef9014876701441d94757a1c21d5a66dce1d206a0f7c81d403b8076336a096c031003e04b26e4c1cf060617725e0c57d071643b45e04cdb99b6386a1b0c2af06c1336e70a83d71c2d00ee01d83e507be40a201dccdb206500e601d80391895370e71683d71c5d2c8e1f283db1f0116be45784df13450de62d78379164537065d48bbb0a3e2faa6decbb11796147c5fe4db9923a36be2f182509b5b36b427084db11f136b648384df1745366e5e285e69b33177c2f34d9791e22e0409e8a8099d3252c4788b8703f633a26cac5871715095612a899a9b2711fc5bd4d9181de12a26c6c65f1bed361632f8ff29b07194c64649c1938213126bec3ab024a270a6bdc8a3175535de01881a49aeb194c58c411fa252027424d85508227219c3f2888b0226047c4a14cd189d233424edc5db05b635d432289da9aeb313416d8b3b0c8a08fa6b9c2c906e535b634885488d9f1a446a143a98c8a0b2c164856b07320ea401a43738c761b3c1b985f6909321241df83ab0f1934ce332865119af041c3244cd18bae219c1d28a2f0582334264fcc4d08b60b6c42483ab0f7132061948acb173931de34884970a91301e1d28aa496630e6c3dc4b1b8fca222c49dc125022e250a49bc63900bd17d61158b30840717d410149279116219c69987e4915322a44a6893b186624da22dcc630faa2c943228ae0840f249c22d820716350e261e78389098521e63238878974f303c63b4ba18cce32021a3c343068d1e4e3c98888820f18ec0834ab78cc6335a4aac383193d0d56348835486e70c7460342a789620dca029c64700a5076e01c81da80bb017455b41df81c22e9a009c2a70025064e0ef81928fab31345d047198faa1c62493c93b115208044aa42038406249a3c9cb010f25316e0fc8c5a8d132b2c3444d638c8e0b646b1429b9ede3d1c7b18f511ba20a6c1198d6d031135c649a841f019e04d402a41078c8e041c2884d6d802202d24c3c0cf130d34a632886611a5135ae3248747097e220a1d1c3a3185534a60238d289acf19446a884fb058e272c5888d050346011a6b2c6471ac70dcc43c4c3f8d2212bc2888c3f00bd21e61648ad310f21ee26b0c351176d31ae348889118d6017a6afc25304790e8e1d1839515a6341c53046ef843a1bbc42f4d2f9a5e282a6aec89b1a9a22226adc5e30c6131de306869106c6183c63b4d59808e34126aac14d065e12cc2624abb89ca2a9455d84af0a4624d41ca841e9aa7099c11e4d4f9a9e341a6a8c65119192f7e2378ca691a7178c5ef48c39222230c19988d29a9f099c64a4a0b88de185a0bcc1990069019e0338179032a098c069485d90ba282a6a6c3a3072a1ee245ec121117934261648d0891b318dc46c4d4b873600d2083c10700bd3526328875e9a8f175c1e54d43907e065c3b7436190d20d823c5c39b0f1534fe115854a91b3190c46c8b189a7703fc0964d398416073269bc5d921b921f6683887c9a67155c2ac8ad29a5f02f406884a89a5b08ac2a7487d971e21f239bc3a10e6d34ae1d5894297a7145c5e943558ca60d542f849a9803602822b2c5651351261e4e1898700a934a668386489a0b1994257864895a704a4569439799a213142618397171d33462588d07171e0e9c264455d8c86157451083b109850a5e06984a1052d1e9622587a5089d288651084c495f711b45e04af981fa06aa10fc21f103d2b4e08c8034957f1a4456944158a1e2a2404484150832122a168c2d10c912aae07e812c94f71a7c8974a67856a2bea3fec7fd14ce1ff457c8aaa8ffb2afc19687fd14f5314e7b78e4102b63f62426cd0510990c6612a8318847308e413c4c318106) (ReplayFast.packedGroup 6 0xee01d865d05be01745518aa706f229fa05ac32f01be314c1918253016a03ae7b48dc707b63daa06fc32f0cba0f5c05a862704a633da042c2fb0ada008c18082ff009613ec26084bd05b2199c2ba81290232272c02388b30afa009c197808518360acc2ed854104a6112c20080df1c5a2d6c5ae824916b1037e01d865d016a0b7c54c40b580ba243c7188249154604f45d740858cce0cbc25e84c10232021407280b511c62d6c57b8b5d14f22d2c5ac898d056a037a05ac30f065e00ec32e80b505be064c02e8aa312622a9c4be88c503f2178c2e940e5839e10e428740b59512272c09483d70c4e0274632844d081e2b4c11e8b550a9d021633384bd098238546138c650cde2d4c613832f09b202141958325049e153c23c890f01ca27345fe80b51679039613d88a104f203ac072427b9c620624075c6730a4e1882042c4d9010a113423c854301d509e64b481f9167103ae56b80eb1142091c12cc96d03f22cf2123cbe71b5e2f8a075c0eb00b907667ba8f7f07b63732075ce31031236bc67c8b35016b149c8624085819e2bac21c80331c5207b4358402785fe0b6418082fb031e3004144802704b101765d980eb1239008e1808023199e2e2a021ce41204e41648048f151ede421c7d3908101c200f414c80f503b20172011c04b05fe0c0417d82d9171602141ac8b5300461c1c02180330f2a2b5430d8d3f21e5010e17d808506b20c0417f804b05b22e2c01180430e0e03cc5f18c63029a2d4c094856d17822b5425f883b121e15d405a851d048e0a2c40d827a848f09e42d48d230b5d010e2ae8b5306b2091c02180330f2a130c31c870715aa15ec30d8e2f1099091e03e807f018a3892021c66316462b4c2fe8575070237cc2df866d0b9e1534308827280472d4c1ac812918c6109c021870701e607840238cdd029a00cc118824708f21e8c56a8443088a243c87082930046137c2d78bb109722c32123c0f3048e12fc2ba86490afa36e47114247954a2b5487d85f521e5078603e82b3048d010e094810d0ada198c2ad87670b9a1ebc66e823d04a609a40f084bf0aea19245bb8ab30afa10fc21b80430546137c5418b0d1592253c15f8b9a8547247445588cd11ae23fc6d68187062d078655284c3119218e42c582c50afd021617d830105fe012c5c5812918c60b644e58047010a0a8c3ca8c0103c10a8e0948c631396011c333856d16462b4c2fe8bc10aea0e042468b53016a265c60e8e14831338c40728bb301d704f455440e58fa6178c59a896501ca2a8a05acdb90c3e336c6eb8bed18a203ac43b8233016a09f431387151226388c343872d03120a8c6fb461f9b72010a246c5bf0cda152422bc99718cd101e5e28855050a3442072c1f913e5021617d830105fe012c16c8b8b0252318c4e580470cce15b466e80330462354c60081e1097e1bdc2ba857d16a6109c3b586670a5e02143ae844321c2243c01184df1751008e5e2885500463442042cdb919b6010c6eb8bed2252309c54d80b501ca385438a871d0a02315c35280852156101c85a408588ae123430f8e69010a42ca6dcce471a9e137c5d88bb30bc62eba6a7c9171232178c48e4cdd964633745694c538c4e1094253404b8602012c2d24ae18b9e269214ec0a1009e072a144c9cb15a626ea0f0c2c718c60bec0f0404b86020bec17f828917161a8402582a5111232bc04d829c809715b43508ae10cce272c16389bb0cde318c3b3812909fa16f40f084bf0892110c02585750afa010c5a941e18cce130c55286391c2a033c43481e095c31a841ac8ae1219e1c1c0794ae189fa0d6411486a10ece386412387071ac60b6c2de832f18a50a763508767048e0a72144c30105122e2a14dc6eb0a1d0a2618082ff1b7237ec63184a30ada0c0417d86a105fe0a6c33389cb058e26ec3b58ae11a9e011c2ba84fd0b7a1924525857d00862e1433780bd05121a2214dc22904fa318c251856d06b22d4c38384fd0b7a053414d8e4121123f640ad88e49bf70bec18082ff04b236e627e8cae8e2f3d2404087171ead09665568b528087375c5f68cdb046602d438a868706c2010c12c436186c236920f3c1e70f4d34b609483a28d5727345fd8aed167a1aac55445fd825217f265ec9fd1a5a0f4256accbd15aa384265ed0771c760f8483d4b3187562cc20e9c1d304792e4625f871e848f030c0628246963f13ec33a8e2295af36e448b4ad587ce0f6471e4aad96ea25645f389b7164e243c0fc82b502e5261e6198b668dd71bac4c380e69523303c5e18510914332f479a47b99fca3fbc1ed8dfa8c2f29d446b89890eee2c32050c2cb03961ee43f680a101760d6a123c617048d1096068842480cf0b1c4e5832500ce07040de80f084ab13fc1f18b46848f01f41ac88971032210445288a10e0e2b52120cb9104aa2b12002c241000a091a542cad7163e0cb45484775817a02fc30c46bb950a1aec19a87751559391e72383dd07d2396a723ce6507c242ba722c333150138de721908307be422a5eec6a10cdd1b5656c8be7164e2fac36a8bdc9bc72d145fa8b2f09ee2a7a3e5c5cd0f96378c2df48e196de238258ec1fb03f22c721d1cd07074538ce00b8b451aad3366114820719b138c6553813d1761298e5bd8b6714fe264c5be8aff056a298a365c8af11d61b2c4554e2f8cda1522716caf714f2)) (q (ReplayFast.packedGroup 6 0x8c4dd810d058e00ec195832304a6284c3d687ab0de61c443df854711de2ca41ef83dd05be05aa123c5870045010e01182fb06020bfc123804312322ce45538bfd15d209ec0fc8292853b155411e8dea84f7205c26a874d0bbe1cec68086fa80870bec12383590046166c2c38bf90aaa172c025839306020bfc383804316ba2bb448e8b3d1552038c4e686db04a60c4c39e873b0e121c343a682e106d2056c0fc815d07de25b4240809b16f9010e17d8301048e1c1c1ac80230b36161c5fc85550b96012c53e82ff053a010c3c98b3104f6327c07182a280870a7438383590aaa172c0258a7d0cc60a9c15885f91656026c5328097075e0a0c1c180cf0292143c1ad82b309f619d4021902704664022159c6571ba10ac64cd80e3856a12e41b3901f1c5641543a880e307be1adc00986f8854f0a7438383590aaa198c15385f914ca04ec3ba887713b6195c69d42a785460ad469842a3937e248c2f28248853b1c1c46b8b2f14ea08443ec870922262c3213dc6631721091e0118bf90aaa0bec18082ff058e26ec600824712322ce45538bfd04f60a4e4b48793172509ee02881f90812177c09d883b02322e4a123c02317f226ec0288555058e300453e8301048e09ec01a839b172909ee08c8b94848f0bec18082ff0046161c5fc89bb0aaa0b1c60081ef048e09ec14982b50df2174c3de90cb09ee23144f184c115010a4e18080230b0e2fe40c789bb0aaa0b1c600859b048e09ec4c689bf12fa14b43ed86b7188e264c493899a84f701442ef85e5027620ec08c8b8c848f0bec18082ff0046161c5fc859b0aaa0b1c6008a7d15ee2cbc2f282470f262c22123c9bb00a20b1c01d832b064a03f46a58aaa807709442408aff124e2c22011c2fb0602091c0118017168a00ec1ac87071aad00ee1808be706022fac17d8301004600ec12c8253164e2f8c54c880b2292284a12cc9bb058e0bec3448329017a0acc14581c11709092612488c503a625f2124c3330a5a11dc3ed81f90d6e1be445741d383f2174a011c24700460bec18082ff04920d640f0870704b2173c5678d5d19b2173c5678c6303a509e625686f884b32f9c5f586d515b226dc5938a670fbd074e2728ccf05b204a4696833b0f5209a40e985c483df211440181ef0649092616389cb0cc6091c18089bb1716318c094833b1802341c38f42478b26008a0a0c90f1532444c5d440eb8abe354a023c1f9124500ee01d804717ce26dc54c8beb164e02d60e884f681330b2c14e406182ee034a011c3010046169202ec6570e8d012e54387710b7d008e0a080990046091c16d863b0c82191c4dd804b01360eb417f8d0d05f60c04165864516a630a402e8097153601842bf88690e0e0d6449a8b4d038e1ed46e08e3680bb026c53781cb01a2039c49a404b8096008c04c824705b619042e7866f05960b2431d864705f60c044dd8b5306b230a40a082ff01360a3414983ad1a1a094c04b89c101d6073c05a814d030a177c1a287071c6e36f4124805d16fa12047b642498cee09443eb84810e760c6c560424781320504011812701360eb204cc1410096008c17f830105f6091c61489bb05b6190431d8645013232bc6b282490bba19bc2a281cd009e3024030886d0afd092640881850c76191c5a980eb0bbe1c1c12489cd17fa2cf45be84810971092633b87d70e760c545748e271581026631d86410c8e2d4c1ac83ad049208e438380990eba016487081cc81330b2c3238c290132018458f40999852013c04c81cb041e086c54480d3056215ec58f424985960b243228c290f96104c14e424785b2049c09183b3075a0e0c1c08007070a15d427d8675065e091c1ac8b710e0e16a43fb89c4848f18ac4878d1117ce2c9c15a89b683c30c045c5414180460c044448b8a80b3110c2ee4047964e2a641998bea804f02040ab8a9c80470bfc18082fb0046009c4dd8359008e1c1c0798059077e12ec123857510d221b441a814103c221dc606895883c326ec15381e110f1091e1df89bb06b21c1c0798247097626ec49089cf0dd6143c5e6890f17c626ec383835909b20b6c31d86450afe0fcc03080d10456013c5378c0d14c6253c4a989310c9e25b2123c9bb054e07841d3878c81bf185c1bd80f080b30bec01389bb06b20c0438380f3008e2d4c011856d05fe169c1df84bb01be24840a682470bbe15e42bd86070492173c149828d1536094c287825900b236f471b42598e0e2fac33b82510fae120439d831315810926383835918a2269430b871700ba062433b82510fb212043848ac114fe261c4754247897626ec075863b05b503ae2ad80b50afd037e15385cd074e1ebc3c640b58ab6198c2bd858b07e621342e380d115c10216454892e808f0c0417f84fb004500ee6ff8be6804f008c02582fb06020bfc16c84fb09820cbc013835916a600ec38380f3008e0f5c23c80eb048e0172023c5770afa22ca01dcb5306b21304331855b116615f401d870707ae073c2e78aac8077198c1ac84c10b9a073c70e402785fe012c01182fb060213ec19784bd0982046409482d90cce272c2ba8047116615f4013808516a62ab46a982890722100405a832b0646094c01d84790a86037c45081931a9e0924339825884933dec6e983db1f09064e7be8f8707b637520c4ce311231037e02e890f031219cc3dc815b1891) (q (ReplayFast.packedGroup 6 0xbac0118301008e049c042c11517162fe42cd829d11061f1c1c08384808f18ec16d810d05fe0c0417582fb008e201c40288411066213c15f887a808f0c5402382fb05d60c0417f863b05b6043424e8af91462008c1bb8637028219b4348867d0b8216fc1b8839d04a60ad404290e305fe0c045fc859b1b9643642de80128283011c17d82eb06020bfc31d82db021a1274518802306ee0fd42e582470c2e02040c482b50c7a0cac1b381410e9d091e18083f50b96169417d82eb05fe18ec16d810d093a011c5188023091a1a0c1558bbd085e221c0f7893d15fe091c618449d93122614457897d12460afc4d5448d85d6008c023863c83df07bc5e84085936e081c1ce808512d22ba448c8287954e0afc5e54085856a1ad43a6874f0dfa1c24143852b01090fd6175888d0045011e31d82db15f228c4175802306ee0bec180866105fe177c2fd860b0c1219ec34083d703e607c406980f10cde172c2f785a507ea011a23dc01f003a182c3048273083a171202ec05d0075114e10483fd18d5112e114800311aa23c221fd1d30be1105e5fc859b0f9d011e30b804707ad0fbe31c85110a1e0614572838707dd0c56175802305f629a418a43ef8bbe018c340861707de011e0238a9d010206240ad80e30813233419688c487df0fbc1f9c9850e7225f21f7c0810ba60622023c047115d0e761ce8afe87af0f5c4c4898512fa248c63089aa87af0f5c5bd85d315fd0f5e1ce85d312d22f2c0c48e0915d10e7649e8a7515722c5c041839c87a7105c30485be879319ec33e85bf03e2379a1e1cd4d0b490ebe47288da802741d471a906917da408c435801281d33b5c75c8da51d9e3b1c0748eae873b061c61240678d02019a1ccc39b15a50d867fc90411cd23e5483a84692121076e7f98feb1f9a3f540748df6836f0bfc01182fb220205340db82db0d221984323863b19560e04083841d019e1dba0dbc67509f6128c114883711c623946eb836119b62fb47938ff31cc206dc0ed438584e6182c09d437b88e633ea1bcc119025200d43a385fc84f3179413c40f3840203ca124cc1704910c6e64483551aea0d4c3b68cfa8413008c34882fb19ce32340c682ff0c2208ac31c82090a210c5e3028362862b172434785fb054e18dc2d08633093a07ac25280bd007e0982189c2eb004617241e442e19a3e0f4a162cb011ab90ace1e985bb095e34cc27285a4856304d4417899711210a9e34785fb0be50a8e2dd8979133224da0d1c1a306890a062e683ca8003198446e819d000219220dcc1f9037103ce0fc891e8047008c2ca80f282d708040fc895681e70bec079816b06021c1a079c28105f605ac1ac80230546175407942a380460a0434d82fb02d60bfc18082a3123a2aa454686ab0e7a1c248898bb285470c0454c802305020c0453482ff05462f8c4db8a190e7a0506384814081e703cc4d342a3860205ac56c4293950a296c536428186020bec0b582ff04ff2f440f78b2684eb26144578441134507be4878a9915b211045d441e1873a22220b5c0230b2a05ac0e9c78303c105ae0b582fb05fe0b1c0f7866700460c042d085951376074c34d8275134e18bc2a48cbd098209ee4878a9917522d4c09e865c8477320411d81d084eb1a6c33387a109f615220e9c30105f60bfc011859503a50966543893483a31ac40e88b9c84930cec682424791ae2c7449e421188f6334c1f28cca83a7081c5e88a9917d62c9c5d4851b13e507460668275159505ae2c6802282d3101c487405d915e26cc021c2010a7d00ee46b84071311008e18082fb0046010c01d8bf716722a9c5fe805d15d2161c5a284f70fae1cec50c88311391017612389bb058e0c0417d804300762ce45fe8aa705fe24645fb8017168a13dc3eb87ab00ba1fd412c405d89ee1f7c37287d70f560ccc5fb89c90b5a1024129836703f20ca413f828112d20704753403b85f60c04021803b0e0e0d641238e328077008c2cd802302d21e4c1808b9500860c040b4824700462d244e589bb022a250c3c9803b058e199c0b581d1052601743e241d185f60c040118043139600ec0b48793169226ec08a8943048e05ac5a281d11c8a2d244e589bb022a250c16386770fb61adc3eb87ab06021be413d89c507321fcc6af87c483a32a7c6f189bf066607420b5cb45164a15ac2eb8b8d1c8a09ea0b4c0230b3600ec17f8301008605ac48e896d03f22fec55489bb021a091c5ae8b4517ea174c4e6825904a616b43d687b30f561bcc38886e50f7e15cc2b8836916520b7c1ee816882d7008c2cd803b004626ec16382fb00860bfc1808247168a05ac02881d307360e9414482930492378c65282108527099c12c4211922a2a7c62d896083a72aac19283290656094c5c682110fae1f7c3d586e50fe62a8c48b8c5b12c905ae0218301048e2d1401d802305fe05ac22d892703a6092613d8333049224c213dc21104a21f6c35b86f9131a12044c941d3922a26fc0e9896082d70c0401d8e45004626ec17f812d1a12010c17d8301048e2d1400b803b058e07bc0b58b250bf2190c0268aab10060c9406781e909f619d41e190bf0a2a3fe47348f9502b636b20b5cb450d622aac0268b8d042209443ed86b70df2263423c848108a6264a01dc2fb0602008c01d859b15ed00ee17d804306022cd41238b2f167a29d42f182ff11ae) (ReplayFast.packedGroup 6 0xbec48782db0c8e18ec1648373098e10fc62881410c2d052649889230eee253a09bc137228a17da0a0cbbb12b22b6454c89b7004e0afa048c95903f22eec4ac8ad918c22a62009c2fb05d60c0417f8023000226ec00982db0c8e18ec1658141029205a433081b702ee1e1c4788091045a06fc70041b78006074c0488919120e23ac47c88ff14aa1dcc48b41698cc21a443ff8b8a8293004c0a082db05960c0417582ff05f605240b4414185b6191c1808c9f028216920a4c01305b60b2432389bb00020bac01183010d220dcc14685d90b4a29845c540139376000417580230cc20bfc18082fb00260b6c323863b059608e40db8149008e053400184f90122074c0bb8787037e119430b898512fa268c22089b283a708544298787019a1fa468541a38ede07a42f841498d22007e6a181c7041e1dba009c9bb00020bac17f830105f60b6c16580130452007c0238091829a000c46a4047919a246445788c511ae2b4448b401f80260bec18082ff04520b6c16582eb029a02842cd884909fa16f441b880480270b6c31d89bb00020bac01182ff06020bec348843f00262e2c2cd801f0c2234840f4835680270f2c2ee8569077d000617580230cc20bfc1808001049a173c36d86b304d2099402383cb0122025c00982d90386070409381150f8a349c337833b07a612a41bb84f907920e2c20b874707fe1692009c00105d6008c6938301008e06dc0098b8a80a7014c574401385d6008c00085cf05b619143598047012e093459d83d3079602442548301059606dc36d818f04fa0bfc17d859b09fe000c1e8814d1496375c66d800504661c2c8bb80851c462d54009408588ba092c5b78f8c808f0bec175830105fe0004023824d0db609a404286b3170a02ec3b485cf0046012e1e580a0808f000417580231a4e000416d82eb0046011c08382cb049a0bfc18082fb02d2327c1e189c2808f000416d82cb0c8a1acc2e782eb00460bfc18082fb0096011c0a48169829a112a0a4c2eb0046000402ec5cf0795012e2fd868f0c66259c2df404780020c0402382db049a16946a683be808f000416d82cb0d660bac17f83010b362fe46f28c9f10ee02ec0a4801f89f619d4009c83711e100061758023003e011c16c80131396012c5a4811506760002025c2eb008e0bfc16c80130ed6272c00f80230cc20c0417d8a3100ba076c684808502d217ec34785c90b4218cc5038cfd09f619d423c81eb0eae012a0b4ca31040e16943488695163232342ef85b707fa2f9c30b899b112207cc2e9405d803e0c4c17f80470026272c16c86371802021417586391462007c18082fb00ba08a42d281ef05120e5420d839107ee2a92042cbf90b360e64447405d8026011c16c863718020bac01189cb003e0c040d186910d2a04a42e58b8a8027011c16c82eb00460c04009889b02460212009c2eb0046340c009404b865605a402e4013803e011c16c801303b628c417582ff06020bec02585a503a6081e11481ef86ee07ba0edcc63025209220e9c02305f6114a009c2eb0046340c00982eb008e0ddc31c8a31003e0bfc18082fb0b4a074c0ed822903df000c27c88f1080e266a0edc0230d221444104882f10ad074e18082eb00460ddc17d82ff05660282009c2eb008e008c1bb8a3105f60c0400f866105fe2fe42e5859b0b2a212c6e583cb0cde128c2de83ef045219f4525801300760d84711836503b5011e00f82eb00460bfc18082fb13760b6c323863b05920b2c678804702ee06dc0a480670f0e061400184f911e220dc0f981bf045a02f4139846507e6185a033c6911a861442023c9bb05d6008c16d8cf1059618ec323801f05fe0c0417d850f020e012c03f85a5029a112c6a689c2803f0bac0118661003e0b1c0238b491136019c20b81d28183226c5c540678602007c4dd82c7008e226c175802313962d2408a833b18021f145c589cb169226ec08a833b17f2172c2cd859507020f2c1e9813b0946019a023c01f13760bfc1808047025a2e2c5fc859b1105011e1758023003e0b1c4dd8c8104e20bfc3b589cb15a6011c681830105f60bfc17585a51a5a02861148ba9040e243c2d58a98808f0e6c5fc401f85d6008c3308301008e030400f82d9024e048c20b8b8a803f0bac011804701820b6c00f80a081332ba448c8b3900a72a9c5d8844117a9007e16481ef0c8a007c2e0866d0be5007e00f80190c8a182c304825d08f6107404c866d00a6023c06987e90be107be13986830c1619a2050cc29014106de3c982c50b49030617d82eb06020bfc0118047054e06dc08680e3009603045c540e392d22ba448c8287167103060db812918c60bac1bb82fb06020bfc086849d14620b640238023054e012c33080e30c2e2a7404081ef0cda08f42fb80c1067619241c685c6847b177c2d985d3116608f40ad880506f107be1e581ee81c706dc0948c6305d60ddc17d830105fe043424e8af914620b640118047054e012c2d2866100fa0cec32488b312aa12c45d680e30cda16dc2f940e38cc20f2c33785bf0bbe19fc12e83d7073a038c0b58408836f0c041758023008e0a9c02585a517160b6c3238141916a333a025c2eb004619845fc85cb0b361554025814105b235aa0a0cb0f0aaa166c2e58bf914fa0bac1808849036d011e180863b05b6011c094805117f22e2a023c63b05b6))))) (q (q (q (ReplayFast.packedGroup 6 0xbec00282eb05fe1e4c13f401f800a000417580230ca20bec348804705960b6400f404785d6008c00286610d22011c3ff80c0808f000417580230b1a0f2c18b85870bb9001602582fb05d60bfc00282cb029a02840028001008e161c5c582eb0046198434890cf05020b64000865105f6358c40388191082225c0d181b2808f012c5c582eb0046001417d80010b1a1a4416c86470ca22984023400585f60bac00280f385fe012c13f400580962e2c00082eb00460bec17f804b05b604343288c3f0009012e2c3800186020002008c303089d000617580010022008c17e804b01e62e2c3c18010809703cc5c582fb01e6012c00882ff058e26ec3b580a08097008c000804b01e7004417f82c70002272c09180231a8e249c2cd800309fe1dac04ccd971959004604c80110002026c1758115000233bc07982fb158a2a04584899b1726090446541238bae0ea416d411585d60bec000828101e600ee17f8b09007623c2079c00100220bac0118cef0f2607842d240e3892e02a2008c01101330bac011404b8b4a139463b401185f6004400085db07960bfc175827f002200042ed83cb05fe0bec2cd89270cea13ec025401180222e2c0008661053e004417d82ff05d6000404c80e315860ddc63b80a081c7139413f40998b4a00462ca8010809708a4674401185d600042cd892705fe038c17d80990cea13ec584804b0021038e6a3800081bf05bc30a40b984ae2faa048c4f1157d021623985f280eb13c42d24067865e0282029c1ed0c5a0982002c005121d011e0d18bc880772a045c08ac508822e1a009c3230a76153a008c97d04ea26ca002c959164e2a645dd82bf15b10006009830105b200ec44d8b8b05d6004c1bb803b022a048c18082ff00020b6417d889b04fa008c33085d90b3616542fc87d5079613ec33a81c10b121f3c2518a4b0ffe336c6eb867d0466001419280111c4500ee180803b17160c0401d800100260bfc2cd85f909f6147405c8b468077000417580231a4e0bac009837705fe0c0417d803b0b36028401d859b00260004175802305fe0c0434884e500a60a2c023890e80a7070c28e8550808f0bec175802305fe00ec27282e10b360c040098129000201f41d1826701222c9a01dc013025204641758377000209f416c80230cc20bfc18082fb0b4a176462685f908b60a341e589430a3a372c1cc85890b7a35ac337823104ce292c33e8dd719b6388c002801180220212000c03b0b2a0c045c582eb004600ec2ca85a100260ddc000830105b20bfc17d8127014219841e587a10c52243c5938a310d1e04340238053095e14440d0889104c20614112832b0642037c03a814880a707440198795079e09ea023c091095e1444417889080770004180801305fe0bac17d83770076019c6fe84f90006128c52580b90156011c07180531671038e5b78d7e817304b444783cf07c5019e01d82eb00020c0401182ff05f60f2c2ee859b09f619d45c98b091336012e15a8d4080770bac009837705b2000401182ff06020bec09380670076166c025403b9462043412c80b9094613f42de8229154a00ec525839300aa038c5f6818516de0ad47f980f30d9502e62578511126a061420080b9123222bc4758915122e050445540b9817205cc57b40b9926a10042578511030a1a4467a84c11462038c05c8989127a2cd45978aff028306ec62e40b9946202e4071cb7b17e606245d889c912d2020c1e08e7e81730ac43488a3101c6224423c846b094e02f405c86150646052419581f909721ee41b689c481c70614518810d03e618441158c0b0c2a02e431e814906560da403ac74d0dea06e2033c013024e0bec18082eb06ee000401182ff00960004009812705b20bec175830105fe008c0868377023228c403381d10066108c2cd814102d201d425184fd0b7a08a4071816b16663fca03ac2fb06020bfc00981271462166c0a082eb00460f2c2b480748283246445788d711d622ac15a808318bd01d617580230d220004009812705b20bec18082ff021a0ddc08c8a3100ce074401983cf084605a40b9816d00ea237c1f1832508f20cac25c85af028101d618080010026049c17d82eb06ee28c416c82ff0046043408c806703a200cc211816902e608ec33084d900ea22ca0b9cb5b128a2d645ab898d03f217842e94169931224f453a8b3515fe2c3458b8083027a100c740407583a200cc21183cf02da1a44086816902e60c946ee807514ea2cd45978b0d0bc204f40c941739a32069a03ac691065601d40a0416d97ee2dec5e58189080607620a0c4b9124607e40a04169821a07cc115824f035a0c9432e832b0312050453a813d161905061b4874f0de61c240b6814112fa444c4d14141856a12e41f28d3480cf06ac033804b8bba012a033c047093a166c071869100cd038e27e85bd0452101a033c047079615a465e849d01c6019c4a28af716b22af41b58a7880cf127407180670c2e020454e8149056a056c0b98e1a80cf09dc8a280bd01a218441ce84a7056a1974108879102b6370a009c00105d6008c4dd80130d1e019c52e8d7305b5019e009859506022e2c00985a113760bac01182ff06020bec0a0889b111232bc6488c630c76204427e8067107d050600985a10b2a26ec000814113861bac49a414185d6008c00985950d1e26ec00082ff0602) (ReplayFast.packedGroup 6 0x16d41f941239122012c1a380ed0392018428682fb0dc223640cd8c130cca33940988649003a0c7a030c89100960d1c24f8ce7181e0d24348834b058605fc49a830709f5012e0028c1303ea1a4406880bf019e048c448846b0922012c237806119f5048e34880cf03ea087467d847306de18f2002c1f50d2219943ff83d304ee00143e4850f07ae11ac20c87e7112200041108123141d0f5e3488277181e1f240b983d684ef0f4c33286910ffe303c6378089032e29ec1a4849321ca0fbc2878c0f01120f4c0cb8a7b069207d4609827705f60c0c46c86650d4622fa1f9ca95083d0fbe5248c0f01120f4c0cb8a7b06921a440fa8c1304ee0b0c0bf8493095e1e3a13bc27717bd0f5e34881f507a60014287841f006206944b580bb10e1001631c84b7000a17c21e9c6910a22144c0ec84b521a211cc0b9841e879f28241e785e1126a100413743cf8902120c1e789ff1466139450743cf88f2120c6b68a328793178c1b343c388e624d21dfc81d10190eb600083a99172166445d41e189f6339a029c4950d16014c084c1e1021106ae0b081aa874700044ff439d894221ca1ccc5570ad501ce06d80728077088c109803b0c1a034a1c8c105098d05a60e48bab01da0e42030cca702d218e403041c18d2631ca026c04d01fa0704095439591460c2658c82af00bd04c60e6830902610e462238b2d14d50e3628090d881bb037424440ff8ace03fa080c12f02560404261438b800228321c2c001025d0dfe18a822c86f300c449089c3083909662ec806e818f031c12c43738806090a1b8c1870ff50db60008a4486d710dc86c8a5f09461e541d68921190a2a3a180c301196d0da626f874a86cf146c397863084d7000451c414d85ba054c09e865f029a09ac15e83771cae3fac0b08f20829b0f542c483cf13fa00c40a68bbe84d7197c7c14261803a275a12ecb7916f60aec5be42198432034a092c1251a0d09662aa823f04c209ac4498b1511d21c6416a877f1302097456582590b3a092a141c8ed17e108ee141823a83ab286419a81d485c70b8c186436590ca277a07ac0f50db90d8619b906886a7167c122c0010489047e0008a3c8017173408f800a869b24ac646434587422fe2132ccd50146317a11dc66704c21554649826b047e08ec38c82d5055e260456582650b3a1af219fcc8321e50cf605e80bb06ad0c7e18f82d6867341cc19bc4cd1eca132c7af431583d20f1a14ac2150eea0a5430c4163906e2c2c18a882d02c636fa18acb0b126636aa189c90911820ccc4684301991628d217fc96b0a210bf62dc848a85d7085439542e98e6224fc0b281591b8d0b8614e83ce85b7112433742c185820b64615423d84ce08f206fc0df0bcd0b062ec82c085b3190c5398d068597199456342c984a61fca163c4e910fa341c1cd84c2858b0cdc15d406780ce224215fc4010a090ade2aa8b768567146c158c539159a0aea153cd2b032508064f2820111710a7e2f28be4853b2cdc1bf429b830e28a214bc125101e131a146c4851869096e63f86af04b50a262428740850f23845ea8d9316b50a0e166834d10fd0a0615b8a388497198c125402584ce0092033c3550ca6019a0b9c6630d71025e04b817284ff1f0c54480d284f701f423041ef833607ba13bc6390829028668380a084eb18d433742738826065c289416982da05a41ad426584d61a22130c41314561ab212ec26b10fe246c573833e84b309ac48086070d11093e347824e84830b4c12042578a3e0ce2127c5c9182106262748188849b12bc46c8cd68497156c32a424984a61d62123c4c51442130c490812a8483158c600423d8abe218211dc561082108c603d8296841330a469c41dd809a2c1a039c1dd00e5081e32982e883df303c1a241eb8d2220aa0f0cd770915076e30a8a0108e624aa0ecc5b10679074e13580ac83a31eac2d6406198421054030416b962a246c20e4123895e2aec091829b02d5072e03280a3131506ee473894701d62d920dcc665182e12bc32a41b78d2217cc41c854e836702ec1078195181207220d5c1571e6d068e5c784fc8327190c49d84c6831324d452c8aa5070235c20b9c01b024a072a0b4c9a902d105b610e8c6882d7048c4e14169843a1bbc68b41498b961a720a0c3fb137104b64cb81a4825329cc3c5412787f20fec2a44123966e35c208fc413162a0a0c0678cfa82331aec3fe83c110b9002e2098b7705061dd4237800a822b0a1476340f38802177c09d40eb89ba1bc2060cb610106266a050c66319d90266330857480cf0c0c1a9805e809711bc31e40478c161824069403b8d260d2444240238d2222440c08548800b0d2c0d240038d260334067834b19c1000617580010b220bfc000803b0006049c6ca40038002008c328803b008e012c00284f9065e000a002c001000a164c6b3404b800a0b1c4e58001162204646ac4047800a0b1c01d80470002199c0118651025a43a432485531715011e000800513960b1c011803b02520464694803301d63204138826d0d8a12f425f8587008e0bec03340478b1a183434883cb15d635842ee8303023e113201dc9bb000b00042c88004803f0ff427d400585f6001417580f2800b0014175801f0002161c5c580230d220f2c000865105f6049c444844903460732001c0030131007e00f804705f60bac01d4047803e)) (q (ReplayFast.packedGroup 6 0x1aa025c013181e229c01680231122339c00f84f10096017c31c850f149a0732025c013181e00b4011889100721a4415782c2803f0004011889119ce0014607801f06aa194c64480670612236424984fb00630b8c682401f800200141864013803e004c58c86390a1e179c0118891007200b4673800507fa169427d8cfd0932039a00fc5e71aea001400986910c7a2c6431c851115c6143c0118891007200b467386fb013a007a009c02d0046004c65181cd163218e467384f10a1e224401c843b00c1004e01186910c7a001458c86390a2207b4009803f034a00c431c850f112200e467386910cca039413a8ccd1271004e2f38001005a31540118ce709e21a4431e8d75000a2c6431c851115c607b4195863b112211e4332834f0026012c3ff81308097179c2d2403988d611bc67f402d8046339c4488a1100720014025802d054601b404683850046339c2798084811b13940968054810b000401c802300960a8c002802d19ce13a42788b051bd901b6025806d0c1600e401188910546001401685bb020e339c60786910cca068424980850c7212bc6b5838509e637b2042c6910cca01b402588950a1d01b6002804b005a00e40118891181e1a442f38d75163218f431c851115c607b437d8135069e124c2d2404b80462244673866500961264248806b0c720392035c3090c2a2c62025c039004622440358b1908de012c345406b9122339c31c850f00020126024848a8097008c34885f106122c640f682310c29012659b84e9026500e60118ce711221a4433280490c722374287800108d6039413a8039083e012c0308023112218e4287846b02ee303c3488681114e32d40ed4061800a19940f58c188097221c27883b8807322442358ce7000a00b42da81eb00710126011889106122c64237804b0a1e14440bb82310091012e011889106121a442f88ce7000a303c257804b03da0674249876f02fe0bdc27d404b8046224458c846f0612144c020804984ee06da020c00519fa1264345403987fa129a011cc0f0d22008c01c81bd0a22144c31c8085072900e60118001142200e40bd8c3a8073008c01c8041000200140be830c8083303c6878ce509e60e1201cc0230d220d54243806b026a01541c24023981e1a4433280231b06194c243804b00d600e41ca8107008213ec257824d1a0a0bfc15187e5221901060118c0f0ca600e41ca8691090e0d5467d8d750cca168444a831a8073008c035804b1aea360c2a1869105ba0014297845508e60f0c30484750c0208ac2898103035e13ec0df81270d2a11341ea803904fa166c2ee40398072010402480610122055c03686c321de03d40468ecc812311640da8e82811b3b442ff8ec080c336846cf8d8f028e369a024c04100720184214808d0da21a9406e8e5d1b9e39540a38e62808300e46258061009100e601c8041189601266d98dbb1b5236dc3ad8db4808301040248d9c80d732246ba8691090e0d54607821706f6087a030c0d7173201aa025c0230cbe360a011c0010dbe008c0028c0f0d22012c02f863d0c72143c28881e500c2011c04883c703ca1a4431e806300be18ec000830d042e169424b8323021102461e385a50d22152400283c7000213c4186406180961a441e38001004603bc2d280a9141d012e01186910096063432f811e809707a40118005181e1a44025881f055e2d0c340847306ae1524064822501220782025c1e90656008c00285e71632000431c851115c6012c1a7830d163218e428885e70046001462a821712d6006c10b800100c211e42d28497013e0a2c098cb09149e12e44b940618d2201d42a4404b963218e428885e7000a303c34880d30a4601d403040238b2a00143488023069a144c28781e50c7217c43b7830916322b8c0ce86e30c2a06041154023800a1a440258b190c7a18e42888ae30df604c40b7897f004505be10b80d1069e25ac0188d47083d04c6002804b0bce038e000830c813b1d544e1406181a208ac0ce842e80971654239804b0c2a16d43488694809711cc05e83090c7214440b780050c1603343488d47083e039c018804b0a9201840ce8023044901864b582170b3613ea025c5950b3606b2002cc0f0d2207d4002804b00c2087410988810076088c67d80d3078e017c31e86030c16000431c8511105e25ac00d8031013a107c098854903b2038c4af8a0c83b3088427d87e50b4904c60258061043a07d41098cfb0d22303c440863d0446034c305805f0c7214444b58031083e199421c90dc80c3012c00281f50d22339c44880610262179c1b18b1903b218f431c834b068e143c0d281350dc2128424f802f02122b7c37d81e106f213ea098c0611122012c0fa8691026202ec370831f18e60424345431f80c207d409880bb19f602f402588910942185413bc5b50795078627985a4826301844488ce7009607d4607834713f60f1c31c850f0a2204c4066860b026a04244ca84c7092e0c1427d41318096303c67980610246303c02580d3068e01844488ce703ea04c411a805282630ff44cb41238546126430a406194f631bc4488ce70096303c348834b068e0d2416186e1093e0bec0bf80610bce0d8c58c81e104ea2dfc1b68a4f079e28e2030c06119ce303c1a4804b0d220d2c1618891068e05fc24f82fb0dc2236460981f50d02048c0f090f71a0a) (q (ReplayFast.packedGroup 6 0x175c4284097812e077a091c0970dd9048604b872482130e9c683410793c63322081c3bb0dad0406348825881ff18ec64e88250ca20d0c3498ce081eb000451440eb8b46038a061c58706d9020e5048929010625ca04bc0c3012d039e0008226818700042cc8822812f000441340298c8612cc25784b101ba05ac04b803480330064014407d80fa01fc06180c50f6d039614d89dc81bb00cc2e7856304d2170463c85c4804b009405540d78992130c64a812481a3034426f8e1681a30eb426e8a76819b166450a40c98886128a063d0ab217a15bc81d40c18b322e7a04fc09f216642841ed8e68813f027c84c83e11ca1027e1ec83e71cb5027626d828c8133000450b409189ba30d2046c29d21e501de0008a4e80e3000401640699e9e15bc7c040579e6a37bc0ab8ef6808301042138483012217ac2f485e50a5e146c046861d1b02128c1ea805719d614f46c8879b08da11ac3c48d6f1af2233c1be840b0789015e29784a307aa07ec0fe81f700ae11b42358d6f1af20df403b846680af128c1ea84a901da35146228c7100ae01a435480708123146c3e9408d8c3a19c42d385e31b1634bc6c040418082047c2c8809f01220db404c8041011a027427589f717b202e624284db0791027e0488041171102760488099008202e43eb8d5b17b102660488041011a06bc28d809f0132031c04e80b90fae2ffc060409d8c3a0272063c099012201040468bf10fae02e45e78b888133027c2c7809f0132164404880410a3602e43eb8bff17e2030659082f3152502e604880410f12233c5da4099813e0234020861d035e0c3c338852f0132104c2e686630c9a25e432384af0f4a24b467d409f811a17343318091008214bc1b680c1013e104c64389790bbe18e432384af0f4a174423c8366813f146c338809f0f361f5c075867917fe02e2060c0910b260db205cc30f121e02e41788a98813f1e244678bba81230104046861d0ada204c14487d70fba27dc3c486d9119e03ac048809f17162f3c5dd409f813e2e0c47e8a970242288a04fc1af013b19c404cccb9001502462f2856d0c3a146c33880171b1501062cd808d01220cc430e851b0082121414484db07920d9c29c85df0f361e24467809905f6027451c82b70b06289204eca39056e28a204cc5df01322c5c15b8b348133177c04c85830571026615b8583162501060468091066206bc18786710a5e02643eb8813013a01042c18af4813b0bec4ff858313f102663c488cf0f56023404881af061e19c4297809900821ff417683648123146c8c287d70fba1eac1b886d901221ba461a8485013200044ef409985f627fc4fa869905961d9c2c1896f14722e944fc4091a30a1f7c37287d706e2136426d8c5901220bec4f883a5154a27d2048caf3180e2bc2046c09d01320234048858f16e502360d7808d0b22026204ec099035e02742c1808c813b165c04ccb75013a024404c409d8c3a14bc5a0828709b630d41988aff05f6282204cc58506d9024640987d70fba1e2436c88cf01d602445b688eb16ea22c45b0409190261f5c3ee86d90f12233c04881af0b2e2dac0dd88bd140502462cb8b5e811b02340488b3f0bca310457782fb13dd0246242828909b630d41988afd05f62812046c94905122502042c4dd0ef5020641e8cc080eb42942688f8a807304042644031818e00e4018406d80a22cdc09580ff086501ae28f82c506d100e6349803880cf0e841604061819e0182031c005107d01860688bde80a7205c3998c328097211c0bc86b080931cec124404196a22d7455e894515ee07fc14140398686074a018c09b047500b651685991465007e32f8f2680270f0426f814c800b19940098363000a041c00f84af0ae9007e00f80238002283a002c00500261944607860d072a2e9c011802d08760732016c013000a0d8c307869118e62edc3068c0f0d1607b4161402380261944607860d072a2e9c00f83630c1e1a445db8d51126a144c0f680d3092603b428484fa800b004c2c3800100260d8c0188005020e04bc2578098800b00140188023003e1a440098c731aa219443328ba7005a191c25784ef05f900160188023142200040098651000a24d4289812f033a1b3a018c02300260d8c307869118e62edc6a8860d02720014607866502fa2244018851303da2b8c06980ed05163722018c0131aa205f4448869118e6008c3288665005a191c34282fc805b000400983630c1e1a446398bb71aa219440028c0f0a2207b43b7830312c60122011c01306c6183c3488d51181e0d542438023092600b40bf801f002613ec6a8402d8d22004c1b1860f06aa303c2438023060623646a8801f00022edc328800509d200c2011c0010d22004c5db860d06c6303c4488ba7043e20bc02a812e803f1644009c0130046197c67340138026008c448803919ce007c278802d019a01044cb861504e6048a020c691005a068401188910072001467e84990082065c029402d8026008c4488c0f073a012c00980231122339c00f84f1005a315401c800500c2019c31c86530a1e144457285a509e20004348806302a601ac5fc856b0c2a10e449c406b949a11e421b8aa101aa252c145813112e62c245278081153a030415a80b11d51019e011889100721a4403580670b961a52033c01f004601d467340618046224401c86370b76) (ReplayFast.packedGroup 6 0x198c33080b9833602e20f1c095025d075600586611a6e047a0bcc3eb02f107461f68178839f0f740bc41b987b605e20dbc3df02f1068e1f0817883430f940bc419d87ce05e20c4c48502f105f61ec817882db0fa40bc412d89be05e207ac3c102f1039626d817881bf140421040c38a020d6a060c51101e9027e28980f4813b145407a409b881a03d2048c41301e9023620c80f48117106c07a4081833a03d2035c4b501e9019e25b80f480a7199407a404981822e8a018c01306fd00a61a980de803703b40b6400386a6000a00ac3830101004651e80c300160d4c527818f04d617641e58a1d005a096c0d0400b947a165452785870022002c2ec8a53002a0db413585e51412287412b80f5141e166c49a8179080212041374011941e00444ee800b1412294c00d802d005206dc5278483006235f450e8041066a275417883ad09ba0acc1b3836d0bbe066c2a988150371010604e809102f21cdc1d64031803600b401481b7149e27745298041125100a600886650bb216545ee401b802219944ee800b1412176452988290b2a019c86e8a4f02f227ac2408331003600a46d7826a805335f436d826903dd006e52985d90022199486e8a1d13ba27ac198800b14121654527882900ce05e424084af1252006c2aa8e0714e600a416387a90bbe0942014c9eb066220a41d681f900a611dc4ea824b06d9006e49489eb13ba294c0cd8189192e0eb2008c9dd14a603d42ca8a4f005200b40968a53001628244f58331143a0dcc28f826b0cf21f5c02486da8017294c04d892900161654527819b0022006c07a803101ca0ed450e4031825a27ac13580070bb220a401889d50666090c507840114e20b6451781cf220500c607a803106da283c0e98cd102f2287403583ac8063027c507401b941e04b44f5809b1252001c2ec882903a60e9453884af145e006c0bc8a89075a02340fc84d513ba306c0e78545042100462ca8a4f14a620a4016802901ea283c0e98a710fca12bc10b81a3145d002e2ca809b1252294c4148a4f0062277400580410059002e04d8829006227742aa823f1252294c096800b13d603d419881e31439002e2e6841300162a2c045801080bf017c51e8a0f02e3155444540f3979e03d206ec3a5023d017e02f8a4f04d617845cb836c80bf09f43f7826b149e00b40e98179090a18840e887be800b09f43f7826b149e2824002802d0906017c07980f480bf293c86987ab0f7e037431240058ca6001407a90d30f661b9402f8c1306561d944f540b994a609ac4ee81d513aa09ac05c89dc8253120c50440f38ca6169c33084af04721fbc5278d1b01bb304c15a89ea8173169c0cd8a53149e05f417789ea805300a4494817113ba01060208a1c805302e413585550a0220a404d8a0901ba120c5078029143a04a426c836701e61d0a094c129098505c60c7826b0a321fe43eb87ab02e102e60e9817901722872071cd13040e038a00dc4e9072d004600d80110069085e2078934842732fc26884cb1ea1082682b8fa30a06416a0fec65f1fd507d623f8178810f021c07a41eb983a03d20d3c587023d067e390811e8337294c0d38a4e832f0c841de4181833603d20bfc181032d025625780f4803709a45b140118036176c2098bc3033e004404a827e825f143c07a41158d22323a02ac05501e903b60968307023d03ae0e985a4813f1eec1668667025e14da040c4bf0765004e0fa801280f330844fd80ed10bd004e075830b02fe02042d181790b3e164417b811500f226f44bd89a1002622b2040c1fd022a05fc04f849702f20c2c17b85990b2201e40f583ac80f3020403c8d0e813f366430e86970b4604540bc81f7013e11bc5f741fd83ee04562d181ec8103020408a81fd1c060a146ce41fd83fa0a146d283d91b3d07f670283d91c1504560fe83e707b6045480a41fd8a0e0f8480582851d7907de1f183ff02f105fe0bf81f58b32139c1c541ed8b22366a0bfc27b1a1d03ae17b830b060e388434b864b01d60c543b740eb860e03ac2cc864b0d2e05fc55f85490886273a0f5c9b5133e004c4bb41e1800227820efc00501e9076600081d883b700044b941d98bae28f20e9c5a3037700042cd8a3c833f067c54841b785f61b7a0dacba10945069e2f18a38834b13840bc4193890205e207ac0f50002064a0d0c59b02f1064e2cc8a22809715540c985570ab20eac0254181830217b42f08be8832f2f644698bda83030a7c5f0400d8cce0034055417f8cce00320bec2b50e4d05e64fb85990745040e081802c82ef047410441718b0e300c164836c82df0b4c65940ff99320c143af80ff043a0c1c0a9834314821a4c00086390c7632743898a0f000a069c0178b9d07962984285863d0bb205c207fc30702a61a4c000866101fe02ac3ff8a3c81ff05ac18380ff0ebe000431c8595085a168412340ffa1ea054c1a1869301fe17c20b5c3070045054e3498c1506de05ac0a9820d02dd01a60348f9082a705ac1b78c150d26054c109816f808e18f20a9c30505de0af418383ad06de000487a82351b22054a0b5c30505de0af418383ad0002088c077824f02a72874527802d13aa28242418c2e829b11bc0d641478c1a194424d89fa827308bc43741359cb23e140ad8fec826713d408984fc810b145c042413187360e62097c23d05b104b60038d36824f)))) (q (q (ReplayFast.packedGroup 6 0x20c15a81ff04c901960428001002206bc1a98973149e27ac04182b5147a166c01d8c5f00ca34f2042c001014200b418283ad0142304c0008353143a011c04289d48023004405ac00113b902ae0358011015502b60d18fe8815336346fa81cf1be1029e04c851f17a5028e000800a81430c14001409f8866130a04dc1e50f2d023e72e85031cc502360468d9f02da3b12046c1cf0346368a02bc0571f5e05b46ef4057839e015a045c8c702fe421484681cf212102060c4862080fb19441b6405f92e60c3c02f869103de0eda035c11f0b96006a02bc1a31bc1012e32982d0808f0234016401b80460044023806b0036047c2ca81311636012c2b583ab00fa022c0c28199010200d402b825310c5015e13582f516fa2d9c2c3851f00ad022e08f8011008e01ac58d804b0ad601f409883ab05aa0e8433387ed064a0b9c6b5407d823e04c4008804700d6012c2b583ab05aa2c6c00d866700fa1fb41928117010202ac86e81b3193501f608f8011008e01ac025856b07562c6c09880010b2a006c03e86670332020405590dd14a6293c4ea819b13d6022c05a404b8c8a012a046c129149d01fe03f809c8117275419989ea810300d413885c30b8a11cc621407d8022076a03cc66d033d006e040801a80d7199c01090dd051e01f4055401b80d601fc00d406b80f2022c035816f011203043238067064a0ca401a82ab1af501ae008806b0c86191431b820480d7006c060807901160044323806b06521ac420f826d2216228c08f81c9156215aa045c66721ba0a840238011019e030400d86470802023404d847108e60c94194880304d61ac4087832b059e07241b68b4503e603644e68bfd0c462cf203cc6670cde011c00880ab011601e4046801a8117098c19483270c8a295a03cc011015602240b780791756028203cc08b0d420044055808b00f2082c044816f011e03bc04f80a1830200d204fc80f0b4203dc12a408f81a607a423e80c08117083410c408980d6022c04e4047804600045cb804680f31ec40408095013a05bc14b808b0215011e87b8001008e0f2c016801106da31d40558a1d00f20d443a280870a2e047c09d83871ade362c2b78d1480f300441e580ab00020d4c016804713aa287403c80eb21ee0f2c3d88011015605bc1928647052e1f841cd86cc80f3061404089c703ae145c3c483ad0f36047451e855509da222c01d80e50a71011e00883cb0e06098c3dd8023015609c438281990ca60b34050839f040e0c443048047011e05da008c0010021015e1358b45071e16b48a4825c804f11cc06f401b8102027a001c0ed0006006c177802680070c1c03c80ed0002000c1a9897303b202e2001c6e1060e01e400d8057000203b40ef835304d61a7c4148973149e33cc1b680030bc21cfc4ee8343091e02b431e8797055a19aa03cc69f0ece0bbc00d80ed004f01e4032801b01da0c1c1d68001004e020c4ea8c4b065e287409e8c4e80f3006c076830700021a7c4c580a302d602a40418245007631b200dc3070036018e0a4811e80370bbc183869f0036018c053810480c70c1c00d807704d629ec17780891842000408d81df01fe0d241a5849300c619441b68a090bc2307c3d687110ae203d450e406386960224610834909260f2c10e806102d201e407e80628237022453d801b060e01dc135832b08f200046d78a5280370bbc53d8089043a1264250801b13a61e8202bc30700ad04161db811e81bb02e44b9406383be29ec1a180c280af000449440278002009c11b403b949e064c5044027860e09140138221043a00ec34f802701ba0c1c110800102360bbc1d68a53143a04b42ef8057012a04d41a0813d13a9015e1d68a53021a287409685df098e015c09a834102ae311202bc12f00a611cc3378bc70b6a1d4a013c11b060e043434f83050a9e0bbc0138105029e05044cb40278d3e153c183810d060a0eb408d8001004e131c31c863f0c8e025457d8063026a015a031c4b30c72043401d875f00c6071a013c2ef0d3e153c0868305004e00ec42f80ed0eb9009e34f810d060e153425d8027028326bc08f4027860e009c0d38656804f1a7c2a7811b000e0c1c1f8854d00020504013856921b9009e322881b075a1a7c2d289210f2a15fc16b8a0b031e0dd418e875d004e25ca0a0c307097619242b3811e826b287428f8a5280af04d402b8dd302aa37e202bc10d0372058402b411b860e043408d40dd85f60c1c11083ad021a287406e811b02590376183810d01ba046e55a811e81bb0c1c527869f0236002c0f780dd0cde066c2e5811e8237088410e803a81bb0874183800b02e2282404181cb03263b5c2a18ed280770c1c086800106a6077c527892905de0504135814712e600ec1b680030bc2037439f89dc81bb0c1c13585e1028e077c3b081851962046c26380dd141100ee0a381410075051e18381d48077077c18389291a922774414803b04d625cc18c8a09028e22420a0c1c1156e0c1c1b6869f02e625cc08683ad143a275409e892906a6293c50481530356050426741ab821a04b417080f50326135c3be87810e021b0421a81d107260e440d541c5888a0712113c663132a0512112c0e506cd088e04a84c4843f03bc6058054842f1afc6f48bd68423146c07286e882e3002c4b981d9017205c451e41d983b22ee20f7c9730cce) (ReplayFast.packedGroup 6 0x99c19140778b120e22031c1fd0005010e001806306a601fc1d4807b03f2010c50f801b148e074c09680f500ee000c02f8a1f148e03d452883a9025a08a411586110d2e139c1e88619216617846508a390ece06b2021c05f000601fc03d8353002608a42c881d30006004c01683a903f21fc46cd8043143601e452140438006004c016868d0c9606244a880430f3e0cac35b85f70bbe000c0098081005901ee001805f00fe0ea403181e113da004c016822903f6137400d89e703a6000c6cd807981ea07f203bc2e103f9018e001859f0006018c27380790fc62854001805f00c601e427387e313ca000c03c806309ce1f8c51d807b000601e403184e70fc6020c03f80770445020e00186970e460ed43ed81870d6e276437c8c1b12e101fe185800280f7178c51c800300c61a5c3b3807880c701e40e9802d0106146c0728353010a08443cd87990f12432c31885df00f60a0403f813b1476018c51b408580be039428d89e90312018c11285390792279c2ef879b14722acc3c4807e81070334001407f88021414048407b8006177c016851b00f628e42f18583147501ee55982bf01e501e602f800303a601e434b84e700f601f41a9845680fb30dc001407b8006074c17c859f0b3201ec5018193147501ee00d89d1146e017c4f2807b147501e600181d3061601e203dc333184501e61a9800300be00b41d481fb0fe208a425181031b0901de001805f0d2e152410f854c80d7039c001406785ee000a030c0030c9601841e340659cb2394c2818dde80c70624158405f860e000a02ec1f5032626c2029c5990005013615281b48097023c6f040418c5e0322011c0230e522422011c51f004500fe01f80411c7a0674840404182fa06e4720403fa0f638ec0d19076807706f411440359222230c4868daf1215009e03880010406009c00081fb0751009e001830700022492011c51911e5006e2c88002801742b485d81a31cc5001671080038006001433880a2800b047c00180230036009c0058bd7000a074c01a4027823e008c43380051149002e08f80030002040400580028037074c297811f0006008c00d802710ce00d653882d9026628ba013c00516f9006e0018427000a028a001c0010036000c4f5401b806a009c0418973023e165400d82b500ed006e01a80230036025401380a518bd009e00d8023006a047c2ca804d00ba0d140138287000a047c011803f143a293c016804114a5009e08f805d17f20e4c011801b012a15542e58c7d02620d1401a804d009616540298899075a017c0138331007625ca013c005000626145608ae9004e2b2202fc00500062df44e68bb317fa009e0968193218a12e43e087070e1a1954013836c80bb006c01a804d000a047c2ca80dc809b021c011404b80f601fa01ac01b023e008c04a89af145e074c66f801b048a047c2eb8023074a1b1c13581df006a049c2288479080230b45a2826f149d00d608f8023003602544d78a2f09d2013402a401b803600144b9803506da091450e8a53149e147c13c82ba806b006c0028035023e28745048a530a3e012c527871b04d601ac0418b0f18e1012e2c0811e803709144b980350036293c35b811f00460e946168bf906da2004135401b949e1d4400d811f004624a435a81ff03f200b466883ac806b012c01a8a52809725cc4ee811f143a147c2ca8983056a293a023c58b03c500ee01d84b9149d00fe001800114a627ac19889dc806b00141a98001006a2772001c1a7000228f42ca8003060a00fc0258004807f0c14001803f06da0004025805d09b2293c50e8a53005a011c159405d802e2d141d6805d143a1374016405d80ba011c85e405d804642fc10b81ea8097074c27e802303a6018a001c023113e000a01fc1bb0096172c01f404b8096198c4ae404b8046012c02e805f09fa018e3f185a480bf012c01181130b490176011800319a2047a025c245060a000c27e85bd09460a1c6bf403f8b92169201ac00100be047a00dc07900350046044809d00ce00d2002c001143a0014182803e800b000450480110e6a012c1d6800509ba00fc34983530002293c56e81f318262754889832b06e9004601f801121ed012e01f90f70f36004600083530022293c3d5873b007e1a4c187811f1086172c4b9826b0fde208403e85ac807f06ec00280b90182120c011852f00020d4c33084a3105227ac50e80e5007e025402e84010b16018c3cd8add016607fc494805503021b4c6b484d1070228f465483ab15ca0a9c025406389061c042188d69037230f202ec023000a000405c80c1143a078c01fc0e5090600043b985170e8628f413580b30802172c3ce8c7b0e1e0db407a84d2804f03d40bc4005817200140388101023d001602e800100ca00b400089eb03be09ac504840300220c3c3f789730d220d4c46589d50ca60d5409b8a0f1a4a00140138063180a00fa03ec32b00c50196050807080c7177c2f0807d0bed0176000802d00ba0194000806300590196000802d002200041a989eb023e25cc18b859b06da00ec86284b90f820cac196871113aa287408a80f5116d004600880ff01690046008806503be01c2008c0b500ca077c05580110002021449440c180022822032c065016a000449480ab014202d405580010022038c50740b986a601da042c1af06a600044b98a4f13d6)) (q (ReplayFast.packedGroup 6 0x40408c812d020e00bc7f58f8308d240d2002c0050097014c082403f80fe03fa019c01b00ee001c0244005816a00cc0e9800500e2006c04f81e700ee01f401f8223099213141c6805b00ba0ba4025405da10e423c2818fa680b7079442d404b89c61e148c6804b0346420c7b581431e21012e7218dc7028636c201fc01b00ee001c01f4005800a01c2019c1d3006602d405080c10096130c31f864700ab2bec01f404b814202d41f8807f1aaa0c02002c09f000900d603f83a8806700cc05a80a10036079c0e98077060100ce03880d3013e1542017c0f5025a395a012c0a10009005e02a8174800f001c00b80d319c5005e01780d3004a005c200843d0cde14a429281cf05c9005e1a980d3004a05ec0338017002600c406e80a5054a047200bc01b005e034c003802502f600cc16d844f0b9a005c03e82a5023e022a017c025097e05ec07784370886043c04e814501a619ba012c001097e03ec0bd81c30d4e091c0d781bd013a0094077822702664384018820f0c5e206c0d6814d08aa019c058802f006a30e455782a900ca14bc513804b1c26084c70f80731bb1012e154806510ea289c0258dc500c6082471c82df1139012e06d805b02461d8c364818b1c1e0174231402f9b0e331c2818f8b20de40e47659087005e036c2904035834600d403a90311d863dfc83e804b202100d60d1806b1d1a3e7c7978285006901d62818f85202e40dc7649083009703e40af82df015d00961a980d3097e05ec00082470d4e001c33780c1037a10cc07d80670a6a01d403e8024808b0234074403582be0112012c09d006a037c00d800b0096029c01280c680eb1a9c0e1817b021a006c0048083025203b430a82910b6e0ebc662803880d7376c0d18fa480c70d8419c83371985015628c8b688077088c01d8054803b0cfc00e4003800602a202ece050996383202bc11501621bfc1578b4f1886171a024c0a103ed00e602e898f0312264201ac0010205007600e800b015a0442019c07d014900be03a90b88057042c1488028804b015c0d1850321450076012801d02da073c71e40259c7e41fc0d19088803b39040db9080801b012405f80bb006600bc00e801b079a018c035800d004a19b42e585cd02de02041d88797000a01340fb402586a6018c0068271003a00ac017833b0cce006c05e809715b500361a980530166006c05f80bd0c2a03640318033003a01ac00083cd009202ec017806700fe0544006812b0072088c0b187950126008c0668034801b00cc015801d00f2003401280930bb902ce00d80bf00ce00a4079407b81920632031c067017e00cc00d83cd00920074029835300c60ec40fb80050945018e05d804906a601ac03f802f02a2000405e80b3017e00cc00d83cd0126018c130822302c6037407f80230602033403d4093893603da031c093009201ac01780c301e20d4c029812700c5030e05d809303c6030c0e4406388f2024c03580bb017a02cc05f803300360f34024803f01c6130c069863910b602540b4810b08a2044c08880ff08020efc06887428007000c0b681b700c5002e00580cd819a39640e78e66819b05b40db90b0815b145c0384097819a19ba024c0ef017e02ec019801d21e607dc02983b1009202e4066801300fe019c05282a50215012606980ef0092025c03e807f0149025e01980bf21e603bc00d81f7003a014c1d8835300ce03cc3ba821b054a022e1a9801b00a6019c3b3808a809303bc05f803300a62c0c87981f6807b004c06480f3022a2d542a6400980a60d4c004808300fe012401e408980fe012201ec07f1cc240ec85a8f8d203242ac22f801b20e2046c14c81210151002603f80130092398481d90b520e23e3480c90ab0532117c070803d0012025c47a813f0f99012602488f501ca240a024c1a5025a0122004c03d003e022411982990012068c0af8f80801301fc00f90b51f1a42ac0ad837d08be3fcc004803b1f6502a66fa80ad1fe501a673080451d9d017e02f80a7018e0574034405fa17605747c7403580be00d2045c05f0115000e05480028027004c001413583da000a08cc05f0231003600680028267017c175413180be1f42097c05f032d04a602f8858824f0dac00140318006017c018411f80be0d7208ec05f0679046e02f8294805300a4001411780be080208ac05f0849044e02f82928223017c35d410f80be302a007c05f001d042e02f876e820b017c463410180be217207fc05f0e9103de29880028043017c01040f380be189a076c05f042903ae02f87ea81cf017c40140e38dce000a06fc5e7000503761e3800281b3044400140d38cb6000a066c68d0005032634b80028183196400140b98c96000a05ac05f06b102ce02f83568163017c1af40ab80be08b2052c05f0451028e02f89ec8143197c001409f89ce000a044d03b02ce057c7e580fb1e9d007e001830b0112197c00f85a30b2206a46db807703463c7a044c0030cbe000c02f8f0f1b6e038400982f706163c9c0448ee702be168c2c88f07013e02c42128f128113017c79382bd23a63bec0448f290a963c4c2998312813f000c00f819d03463c643bc8f1e8133017c4e8833313c900ee02f803a811f4224838903b1e4e39840c88f8c8113059c0b28efa810b05946e74083935a000a040c095013e088a03dc8f7013232ec47d407985aa) (q (ReplayFast.packedGroup 5 0x2405280a1003601dc0088015071a009c001401581a60284002801b00ee199c34280488023034c05080051836003403f80010012098402980110c8e12cc00a81dd120a1ac2008c0d301420014000800d00fe002400d80530182199c51087670ac9002e000800d00fe002459b82610036014c05080c1000a199c04a80811442159420280910021002600280a1003601dc00380d3009a01240068053054a00cc00186a7021a01fc0338d5506a60004043800b0206002406f805f0045001e00680a1003601dc03f80671aaa0d4c029800501a6001c2618049002e31d406b81250482099c13685dd060600f4107819503e1005e003807f00020ea405084c3012a004c029801712b600b44a640178002010a003c0a1003601dc00680d3000e1532006c0a10992131400e800d1a3a042403d80a1044602fc26284b118861324027803701aa02ec00d807700fe019c6aa83530946002c07880a5035e203c012802901e61dd400b801f005e10ac022402986a6128c03f80a100ce355400d80c1000a034c06e802b00520c842d38cc5007200c40d2812d133900c6767903b04be414a012c3530946028400d80770016014c03f8005075e008c06e832101121194034401d8142131425886470992014c03f800501a6007401282a501d60ec40ca804f01560732012c025000200d2012c025003900be05088091871007e00f808f02b20212016c0a1025a147c6c3402580fe0284069854d098a191c00280670026083c07381bf1aaa014c0008025051604bc1748099147d009605084c50c8e0014033801300fe034c2a6820f01ce07cc63a84b10c8613241118d5506a6014c0008083014211e402c805705d2026452880a30c2625d200ec0a1098a191c03f8005001e007401281310649007605084c50966088c069809b0a99003e000807f0142019c6aa80a502c60ea2002c05303a60014000807f005e004c016800f006200740508117000500be09a8004803b019c1a9801300c212aa007c0050172019c06980bb0215001603380b5000a003c025807f03a60074050801b0a5e03b41e881f3007614640659083039e04e200ec00f000a14bc03f80ed057a012c00d80b507a200740508300803b000450f400f83a6028402a80050a5e003c05a814b0082034c037400f801e088c0238377005d003e002811101ca145c29780551fee00fc7958d890182000405a8e6702c203fc0c18ae50f4e3ed405d80cf0362007400781c5094900fe002811101ca0ddc7c98e6702b600fa02ac0c1000a02d4261863f0c8e025402a811101ca145c733909f034206e485d8afb2161015602a814a805f044403f801b01fe) (ReplayFast.packedGroup 2 0x823703a602840298353003601dc00180b7018a001400984ab000e273c024400580420012003c003000201fc00280d3054a006400740038142006c03b8353000201fc0028667001a001c004800b0022000c07e84050f2e014449680488023030403684a30091000e005807f000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35457 : (runProg 6 (evenMask 217) (s35457,get4 s35457 0) p35457).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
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
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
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
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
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
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4693 := (m.poolC true [50, 52] [2] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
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
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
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
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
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
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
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
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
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
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 9] [57] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5961 := (m.poolC false [3, 10] [57] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5969 := (m.poolC false [3, 15] [57] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 33] [57] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 34] [57] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 36] [57] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6009 := (m.poolC false [3, 39] [57] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6013 := (m.poolC false [3, 43] [57] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6017 := (m.poolC false [3, 46] [57] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 54] [57] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6033 := (m.poolC false [5, 10] [57] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6049 := (m.poolC false [5, 18] [57] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6073 := (m.poolC false [5, 34] [57] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 46] [57] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6149 := (m.poolC false [9, 39] [57] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6173 := (m.poolC false [10, 15] [57] 0 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6201 := (m.poolC false [10, 33] [57] 0 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6213 := (m.poolC false [10, 39] [57] 0 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6217 := (m.poolC false [10, 43] [57] 0 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6277 := (m.poolC false [12, 43] [57] 0 0 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 23] [57] 0 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 30] [57] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 33] [57] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 34] [57] 0 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6333 := (m.poolC false [15, 43] [57] 0 0 (by decide))
  have Z6337 := (m.poolC false [15, 46] [57] 0 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6437 := (m.poolC false [18, 46] [57] 0 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6449 := (m.poolC false [20, 23] [57] 0 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6469 := (m.poolC false [20, 36] [57] 0 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6501 := (m.poolC false [23, 33] [57] 0 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6517 := (m.poolC false [23, 43] [57] 0 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6521 := (m.poolC false [23, 46] [57] 0 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6597 := (m.poolC false [30, 54] [57] 0 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6601 := (m.poolC false [33, 34] [57] 0 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6609 := (m.poolC false [33, 39] [57] 0 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6633 := (m.poolC false [34, 39] [57] 0 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6641 := (m.poolC false [34, 46] [57] 0 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6661 := (m.poolC false [36, 46] [57] 0 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6673 := (m.poolC false [39, 43] [57] 0 0 (by decide))
  have Z6677 := (m.poolC false [39, 46] [57] 0 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6689 := (m.poolC false [43, 46] [57] 0 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h58 h61 h64 h84 h92 h94 h107 h110 h111 h116
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u83 := (R u116 (R u92 (R u84 Z1005 84) 92) 116)
  have u82 := (R u116 (R u92 (R u84 Z1011 84) 92) 116)
  have u88 := (R u116 (R u92 (R u84 Z1014 84) 92) 116)
  have u68 := (R u116 (R u92 (R u84 Z1016 84) 92) 116)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u59 := (R u58 (R u57 Z2933 57) 58)
  have u49 := (R u58 (R u57 Z2935 57) 58)
  have u41 := (R u58 (R u57 Z2936 57) 58)
  have u25 := (R u58 (R u57 Z2937 57) 58)
  have u122 := (R u58 Z2965 58)
  have u62 := Z3177
  have u126 := Z3178
  have u60 := (R u62 (R u58 (R u57 Z2966 57) 58) 62)
  have u50 := (R u62 (R u58 (R u57 Z2970 57) 58) 62)
  have u42 := (R u62 (R u58 (R u57 Z2971 57) 58) 62)
  have u26 := (R u62 (R u58 (R u57 Z2972 57) 58) 62)
  have good : Claims4 f s35457 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4038,(R (R Z7515 u82 82) u88 88),(R u1 Z4 1)⟩,⟨Z777,(R Z5366 u26 26),Z777,Z777⟩,⟨Z1871,(R u58 Z5878 58),Z1871,Z1871⟩,⟨Z2859,(R (R (R Z6795 u68 68) u82 82) u88 88),Z2859,Z2859⟩⟩,⟨⟨Z247,Z4654,Z7778,Z247⟩,⟨Z1079,(R (R Z5471 u42 42) u60 60),Z1079,Z1079⟩,⟨Z2042,(R Z6128 u88 88),Z2042,Z2042⟩,⟨Z3255,Z6911,Z3255,Z3255⟩⟩,⟨⟨(R u65 Z422 65),Z4882,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u92 (R u84 Z1435 84) 92),(R (R Z5608 u42 42) u107 107),(R u92 (R u84 Z1435 84) 92),(R u92 (R u84 Z1435 84) 92)⟩,⟨Z2295,(R (R Z6392 u82 82) u111 111),Z2295,Z2295⟩,⟨Z3458,(R Z7088 u82 82),Z3458,Z3458⟩⟩,⟨⟨(R u92 Z591 92),Z5230,(R u92 Z591 92),(R u92 Z591 92)⟩,⟨(R u65 Z1692 65),(R (R (R Z5759 u42 42) u60 60) u107 107),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u116 Z2693 116),(R (R u58 Z6677 58) u111 111),(R u116 Z2693 116),(R u116 Z2693 116)⟩,⟨Z3721,Z7273,Z3721,Z3721⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z4282 u26 26),(R (R Z7581 u83 83) u88 88),(R u65 Z24 65)⟩,⟨Z803,(R Z5390 u26 26),Z803,Z803⟩,⟨Z1921,(R Z5968 u68 68),Z1921,Z1921⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R Z6818 u68 68) u88 88),(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z296,(R Z4724 u60 60),Z7814,Z296⟩,⟨(R u7 Z1143 7),Z5502,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2076,(R u58 Z6201 58),Z2076,Z2076⟩,⟨Z3315,(R Z6952 u82 82),Z3315,Z3315⟩⟩,⟨⟨Z482,Z4932,Z482,Z482⟩,⟨Z1487,(R Z5638 u50 50),Z1487,Z1487⟩,⟨Z2415,Z6464,Z2415,Z2415⟩,⟨Z3519,Z7154,Z3519,Z3519⟩⟩,⟨⟨Z641,(R Z5282 u107 107),Z641,Z641⟩,⟨Z1752,(R Z5798 u107 107),Z1752,Z1752⟩,⟨(R u116 (R u84 Z2711 84) 116),(R Z6725 u68 68),(R u116 (R u84 Z2711 84) 116),(R u116 (R u84 Z2711 84) 116)⟩,⟨Z3762,(R Z7325 u83 83),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4416 u60 60),(R Z7629 u83 83),(R u1 Z40 1)⟩,⟨(R (R (R Z886 u20 20) u26 26) u50 50),(R Z5408 u26 26),(R (R (R Z886 u20 20) u26 26) u50 50),(R (R (R Z886 u20 20) u26 26) u50 50)⟩,⟨Z1960,(R (R u58 Z6013 58) u68 68),Z1960,Z1960⟩,⟨(R u121 Z2960 121),(R Z6852 u68 68),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u71 Z324 71),Z4806,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1206,(R Z5540 u60 60),Z1206,Z1206⟩,⟨Z2177,Z6268,Z2177,Z2177⟩,⟨Z3353,(R Z7013 u111 111),Z3353,Z3353⟩⟩,⟨⟨Z514,Z4991,Z514,Z514⟩,⟨Z1582,(R Z5661 u60 60),Z1582,Z1582⟩,⟨Z2497,(R (R u58 Z6517 58) u88 88),Z2497,Z2497⟩,⟨Z3595,(R Z7207 u82 82),Z3595,Z3595⟩⟩,⟨⟨Z683,Z5306,Z683,Z683⟩,⟨Z1773,Z5829,Z1773,Z1773⟩,⟨Z2767,(R (R Z6750 u68 68) u82 82),Z2767,Z2767⟩,⟨Z3828,(R Z7406 u82 82),Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4542,(R Z7708 u88 88),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1049,Z5427,Z1049,Z1049⟩,⟨(R u7 Z1992 7),(R Z6060 u88 88),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 (R u121 Z3151 121) 126),(R Z6874 u68 68),(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨(R u7 Z340 7),Z4846,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R (R Z1364 u25 25) u28 28) u59 59),Z5580,(R (R (R Z1364 u25 25) u28 28) u59 59),(R (R (R Z1364 u25 25) u28 28) u59 59)⟩,⟨Z2260,(R u58 Z6321 58),Z2260,Z2260⟩,⟨Z3413,Z7044,Z3413,Z3413⟩⟩,⟨⟨Z557,(R Z5049 u60 60),Z557,Z557⟩,⟨Z1605,(R (R Z5715 u42 42) u60 60),Z1605,Z1605⟩,⟨(R u121 Z2550 121),Z6612,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3649,(R Z7243 u88 88),Z3649,Z3649⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z5343 u26 26) u107 107),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1827,(R Z5857 u50 50),Z1827,Z1827⟩,⟨Z2826,(R Z6774 u68 68),Z2826,Z2826⟩,⟨Z3895,Z7464,Z3895,Z3895⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4200,(R Z7535 u82 82),(R u1 Z12 1)⟩,⟨Z784,(R (R Z5371 u26 26) u60 60),Z784,Z784⟩,⟨Z1894,(R (R u58 Z5902 58) u83 83),Z1894,Z1894⟩,⟨Z2865,(R (R Z6801 u68 68) u82 82),Z2865,Z2865⟩⟩,⟨⟨Z270,(R (R Z4686 u50 50) u60 60),Z7787,Z270⟩,⟨Z1112,(R Z5482 u50 50),Z1112,Z1112⟩,⟨Z2052,(R u58 Z6149 58),Z2052,Z2052⟩,⟨(R Z3261 u111 111),Z6920,(R Z3261 u111 111),(R Z3261 u111 111)⟩⟩,⟨⟨(R u65 Z431 65),Z4888,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u92 Z1439 92),(R (R Z5615 u42 42) u60 60),(R u92 Z1439 92),(R u92 Z1439 92)⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z6416 u83 83),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3472,(R Z7106 u83 83),Z3472,Z3472⟩⟩,⟨⟨Z615,(R Z5245 u60 60),Z615,Z615⟩,⟨(R u65 Z1700 65),(R (R Z5774 u42 42) u50 50),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u116 Z2697 116),(R Z6692 u111 111),(R u116 Z2697 116),(R u116 Z2697 116)⟩,⟨Z3735,Z7278,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4308 u26 26) u60 60),(R Z7605 u83 83),(R u65 Z28 65)⟩,⟨Z807,(R (R Z5395 u26 26) u60 60),Z807,Z807⟩,⟨Z1925,(R (R Z5980 u68 68) u83 83),Z1925,Z1925⟩,⟨(R u116 Z2905 116),(R (R Z6826 u68 68) u111 111),(R u116 Z2905 116),(R u116 Z2905 116)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4745 u50 50),Z7822,(R u7 Z304 7)⟩,⟨(R u7 Z1149 7),(R Z5508 u60 60),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2080,(R u58 Z6213 58),Z2080,Z2080⟩,⟨Z3320,(R (R Z6960 u83 83) u88 88),Z3320,Z3320⟩⟩,⟨⟨Z486,(R (R Z4950 u26 26) u60 60),Z486,Z486⟩,⟨(R Z1498 u94 94),(R Z5642 u50 50),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2425,Z6476,Z2425,Z2425⟩,⟨Z3545,(R Z7164 u111 111),Z3545,Z3545⟩⟩,⟨⟨Z649,Z5288,Z649,Z649⟩,⟨Z1757,(R (R (R Z5805 u50 50) u60 60) u107 107),Z1757,Z1757⟩,⟨Z2735,(R Z6731 u68 68),Z2735,Z2735⟩,⟨Z3801,(R Z7367 u111 111),Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4434 u107 107),Z7656,(R u1 Z44 1)⟩,⟨Z928,(R Z5412 u26 26),Z928,Z928⟩,⟨Z1969,(R (R u58 Z6025 58) u68 68),Z1969,Z1969⟩,⟨(R (R u121 Z2964 121) u122 122),(R Z6857 u68 68),(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨(R u71 Z328 71),Z4813,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u121 Z1270 121),(R (R Z5557 u60 60) u107 107),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R Z2188 u110 110) u122 122),Z6280,(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,⟨Z3372,(R Z7019 u111 111),Z3372,Z3372⟩⟩,⟨⟨Z540,Z5007,Z540,Z540⟩,⟨Z1588,(R Z5673 u107 107),Z1588,Z1588⟩,⟨(R (R Z2501 u110 110) u111 111),(R Z6532 u88 88),(R (R Z2501 u110 110) u111 111),(R (R Z2501 u110 110) u111 111)⟩,⟨Z3613,(R Z7218 u83 83),Z3613,Z3613⟩⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R Z5310 u60 60),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨Z1791,Z5834,Z1791,Z1791⟩,⟨(R u126 Z2800 126),(R Z6756 u68 68),(R u126 Z2800 126),(R u126 Z2800 126)⟩,⟨Z3854,(R Z7416 u83 83),Z3854,Z3854⟩⟩⟩,⟨⟨⟨Z163,(R Z4594 u107 107),(R Z7714 u88 88),Z163⟩,⟨Z1056,(R Z5434 u107 107),Z1056,Z1056⟩,⟨(R u7 Z1997 7),Z6076,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 Z3195 126),(R Z6880 u68 68),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u7 Z344 7),Z4856,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1393 u83 83),(R Z5584 u60 60),(R Z1393 u83 83),(R Z1393 u83 83)⟩,⟨Z2281,(R u58 Z6333 58),Z2281,Z2281⟩,⟨Z3422,Z7049,Z3422,Z3422⟩⟩,⟨⟨(R Z569 u28 28),(R Z5054 u60 60),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5724 u107 107),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u116 Z2598 116),(R u58 Z6633 58),(R u116 Z2598 116),(R u116 Z2598 116)⟩,⟨Z3661,Z7257,Z3661,Z3661⟩⟩,⟨⟨(R u71 Z739 71),(R Z5349 u26 26),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1836,(R Z5861 u50 50),Z1836,Z1836⟩,⟨Z2833,(R Z6781 u68 68),Z2833,Z2833⟩,⟨Z3947,Z7469,Z3947,Z3947⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4230 u50 50),(R Z7546 u82 82),(R u1 Z16 1)⟩,⟨Z790,(R (R Z5382 u26 26) u107 107),Z790,Z790⟩,⟨Z1903,(R u58 Z5930 58),Z1903,Z1903⟩,⟨Z2872,(R (R Z6806 u68 68) u83 83),Z2872,Z2872⟩⟩,⟨⟨Z287,(R Z4702 u60 60),Z7793,Z287⟩,⟨(R (R Z1127 u82 82) u94 94),Z5493,(R (R Z1127 u82 82) u94 94),(R (R Z1127 u82 82) u94 94)⟩,⟨Z2058,Z6172,Z2058,Z2058⟩,⟨(R u126 Z3293 126),Z6934,(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨(R Z462 u42 42),(R Z4893 u50 50),(R Z462 u42 42),(R Z462 u42 42)⟩,⟨Z1461,(R Z5626 u50 50),Z1461,Z1461⟩,⟨(R (R Z2344 u110 110) u111 111),(R Z6432 u83 83),(R (R Z2344 u110 110) u111 111),(R (R Z2344 u110 110) u111 111)⟩,⟨Z3495,Z7138,Z3495,Z3495⟩⟩,⟨⟨Z623,Z5265,Z623,Z623⟩,⟨Z1706,(R (R Z5784 u42 42) u60 60),Z1706,Z1706⟩,⟨(R u116 (R u84 Z2701 84) 116),(R Z6715 u68 68),(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩,⟨Z3741,Z7286,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4355,(R Z7612 u83 83),(R u65 Z32 65)⟩,⟨Z811,(R Z5400 u26 26),Z811,Z811⟩,⟨(R (R Z1945 u46 46) u54 54),(R (R u58 Z5997 58) u68 68),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u116 Z2921 116),(R (R Z6833 u68 68) u88 88),(R u116 Z2921 116),(R u116 Z2921 116)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4786 u26 26),(R Z7827 u111 111),(R u7 Z315 7)⟩,⟨(R (R Z1177 u83 83) u88 88),Z5514,(R (R Z1177 u83 83) u88 88),(R (R Z1177 u83 83) u88 88)⟩,⟨(R u121 Z2117 121),Z6232,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3325,Z6978,Z3325,Z3325⟩⟩,⟨⟨Z490,(R Z4964 u60 60),Z490,Z490⟩,⟨Z1557,Z5646,Z1557,Z1557⟩,⟨Z2459,(R (R u58 Z6497 58) u88 88),Z2459,Z2459⟩,⟨Z3550,(R Z7185 u111 111),Z3550,Z3550⟩⟩,⟨⟨Z653,Z5295,Z653,Z653⟩,⟨Z1761,(R (R Z5814 u60 60) u107 107),Z1761,Z1761⟩,⟨(R (R (R Z2744 u49 49) u54 54) u61 61),(R Z6739 u68 68),(R (R (R Z2744 u49 49) u54 54) u61 61),(R (R (R Z2744 u49 49) u54 54) u61 61)⟩,⟨Z3808,(R Z7380 u111 111),Z3808,Z3808⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4467,Z7669,(R u65 Z70 65)⟩,⟨Z943,(R Z5416 u26 26),Z943,Z943⟩,⟨(R Z1975 u110 110),Z6040,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u121 Z3055 121),(R Z6862 u68 68),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u71 Z332 71),Z4831,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u121 Z1277 121),Z5562,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2207,(R Z6300 u83 83),Z2207,Z2207⟩,⟨Z3380,(R Z7028 u111 111),Z3380,Z3380⟩⟩,⟨⟨(R Z545 u107 107),Z5031,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1595,(R Z5691 u60 60),Z1595,Z1595⟩,⟨(R Z2506 u110 110),Z6584,(R Z2506 u110 110),(R Z2506 u110 110)⟩,⟨Z3617,(R Z7223 u83 83),Z3617,Z3617⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z5321 u26 26) u50 50),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1816 u107 107),(R (R Z5841 u50 50) u60 60),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u126 Z2809 126),(R Z6760 u68 68),(R u126 Z2809 126),(R u126 Z2809 126)⟩,⟨Z3875,(R Z7437 u88 88),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4618 u107 107),(R Z7723 u88 88),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1067,Z5438,Z1067,Z1067⟩,⟨(R u71 Z2016 71),(R (R u58 Z6089 58) u111 111),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3211,Z6892,Z3211,Z3211⟩⟩,⟨⟨(R (R Z386 u68 68) u88 88),(R (R Z4866 u42 42) u60 60),(R (R Z386 u68 68) u88 88),(R (R Z386 u68 68) u88 88)⟩,⟨(R u92 Z1426 92),(R Z5588 u42 42),(R u92 Z1426 92),(R u92 Z1426 92)⟩,⟨Z2286,(R (R Z6352 u82 82) u83 83),Z2286,Z2286⟩,⟨Z3428,Z7061,Z3428,Z3428⟩⟩,⟨⟨(R u92 Z575 92),(R (R Z5202 u26 26) u50 50),(R u92 Z575 92),(R u92 Z575 92)⟩,⟨(R u92 Z1639 92),Z5737,(R u92 Z1639 92),(R u92 Z1639 92)⟩,⟨(R (R (R Z2634 u49 49) u52 52) u59 59),(R Z6644 u111 111),(R (R (R Z2634 u49 49) u52 52) u59 59),(R (R (R Z2634 u49 49) u52 52) u59 59)⟩,⟨Z3675,(R Z7262 u111 111),Z3675,Z3675⟩⟩,⟨⟨(R Z754 u111 111),(R (R Z5353 u26 26) u42 42),(R Z754 u111 111),(R Z754 u111 111)⟩,⟨Z1845,Z5865,Z1845,Z1845⟩,⟨Z2839,(R Z6786 u68 68),Z2839,Z2839⟩,⟨Z3982,Z7474,Z3982,Z3982⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4248 u60 60),(R Z7557 u82 82),(R u65 Z20 65)⟩,⟨Z798,(R (R Z5386 u26 26) u107 107),Z798,Z798⟩,⟨Z1911,(R (R u58 Z5957 58) u68 68),Z1911,Z1911⟩,⟨Z2876,(R (R Z6812 u68 68) u83 83),Z2876,Z2876⟩⟩,⟨⟨Z291,Z4718,Z7802,Z291⟩,⟨(R u7 Z1135 7),(R (R Z5497 u50 50) u60 60),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2070,(R Z6184 u83 83),Z2070,Z2070⟩,⟨(R u126 Z3303 126),Z6939,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z476,(R Z4901 u60 60),Z476,Z476⟩,⟨(R (R (R Z1472 u25 25) u30 30) u61 61),Z5631,(R (R (R Z1472 u25 25) u30 30) u61 61),(R (R (R Z1472 u25 25) u30 30) u61 61)⟩,⟨Z2404,(R Z6448 u83 83),Z2404,Z2404⟩,⟨Z3503,Z7147,Z3503,Z3503⟩⟩,⟨⟨Z631,(R Z5273 u42 42),Z631,Z631⟩,⟨Z1744,(R Z5791 u107 107),Z1744,Z1744⟩,⟨(R u116 (R u84 Z2707 84) 116),(R Z6719 u68 68),(R u116 (R u84 Z2707 84) 116),(R u116 (R u84 Z2707 84) 116)⟩,⟨Z3758,Z7295,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4390,(R Z7619 u83 83),(R u1 Z36 1)⟩,⟨(R u65 Z854 65),(R (R Z5404 u26 26) u50 50),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1953,(R (R u58 Z6005 58) u68 68),Z1953,Z1953⟩,⟨(R u121 Z2956 121),(R (R Z6838 u68 68) u88 88),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4793 u26 26) u50 50),(R Z7837 u111 111),(R u71 Z319 71)⟩,⟨Z1202,(R Z5519 u60 60),Z1202,Z1202⟩,⟨(R Z2131 u107 107),Z6248,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3337,(R Z6988 u88 88),Z3337,Z3337⟩⟩,⟨⟨Z499,Z4978,Z499,Z499⟩,⟨Z1574,(R Z5650 u60 60),Z1574,Z1574⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z6508 u88 88),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3589,Z7197,Z3589,Z3589⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z5302 u50 50),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1767,(R Z5825 u50 50),Z1767,Z1767⟩,⟨Z2755,(R Z6744 u68 68),Z2755,Z2755⟩,⟨Z3824,(R Z7399 u82 82),Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4506 u60 60),(R Z7701 u88 88),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1038,Z5423,Z1038,Z1038⟩,⟨(R u7 Z1984 7),(R (R u58 Z6049 58) u83 83),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u116 (R u92 Z3106 92) 116),(R (R Z6866 u68 68) u111 111),(R u116 (R u92 Z3106 92) 116),(R u116 (R u92 Z3106 92) 116)⟩⟩,⟨⟨(R u7 Z336 7),Z4837,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u92 Z1317 92),(R (R Z5575 u50 50) u60 60),(R u92 Z1317 92),(R u92 Z1317 92)⟩,⟨Z2242,(R u58 Z6313 58),Z2242,Z2242⟩,⟨Z3386,Z7038,Z3386,Z3386⟩⟩,⟨⟨Z550,(R (R Z5045 u50 50) u60 60),Z550,Z550⟩,⟨Z1601,(R Z5703 u60 60),Z1601,Z1601⟩,⟨(R u121 Z2542 121),Z6600,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3642,Z7231,Z3642,Z3642⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z5334 u26 26) u50 50),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1820,(R Z5853 u50 50),Z1820,Z1820⟩,⟨(R u126 Z2816 126),(R (R Z6766 u68 68) u83 83),(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3883,Z7457,Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4642 u60 60),Z7771,(R u71 (R u65 Z221 65) 71)⟩,⟨Z1074,(R Z5452 u60 60),Z1074,Z1074⟩,⟨Z2030,Z6108,Z2030,Z2030⟩,⟨(R (R (R Z3234 u59 59) u61 61) u64 64),Z6905,(R (R (R Z3234 u59 59) u61 61) u64 64),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4874 u60 60) u107 107),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u92 Z1430 92),Z5597,(R u92 Z1430 92),(R u92 Z1430 92)⟩,⟨(R Z2291 u107 107),(R Z6372 u82 82),(R Z2291 u107 107),(R Z2291 u107 107)⟩,⟨Z3447,Z7075,Z3447,Z3447⟩⟩,⟨⟨(R u92 Z582 92),Z5218,(R u92 Z582 92),(R u92 Z582 92)⟩,⟨(R u1 Z1663 1),(R Z5745 u60 60),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u116 Z2644 116),(R (R u58 Z6661 58) u111 111),(R u116 Z2644 116),(R u116 Z2644 116)⟩,⟨Z3696,Z7268,Z3696,Z3696⟩⟩,⟨⟨Z770,(R Z5358 u26 26),Z770,Z770⟩,⟨(R u116 Z1856 116),Z5870,(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨Z2852,(R (R Z6790 u68 68) u111 111),Z2852,Z2852⟩,⟨(R Z4010 u42 42),Z7485,(R Z4010 u42 42),(R Z4010 u42 42)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4042 u60 60),(R (R Z7517 u82 82) u88 88),(R u1 Z5 1)⟩,⟨Z779,(R (R Z5367 u26 26) u50 50),Z779,Z779⟩,⟨Z1879,(R u58 Z5886 58),Z1879,Z1879⟩,⟨Z2860,(R (R Z6798 u68 68) u82 82),Z2860,Z2860⟩⟩,⟨⟨Z267,Z4662,(R Z7779 u111 111),Z267⟩,⟨Z1082,(R (R Z5479 u60 60) u107 107),Z1082,Z1082⟩,⟨Z2044,Z6136,Z2044,Z2044⟩,⟨(R Z3258 u111 111),Z6912,(R Z3258 u111 111),(R Z3258 u111 111)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4883 u50 50),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u92 Z1436 92),(R Z5612 u42 42),(R u92 Z1436 92),(R u92 Z1436 92)⟩,⟨Z2310,(R Z6400 u82 82),Z2310,Z2310⟩,⟨Z3469,(R Z7099 u83 83),Z3469,Z3469⟩⟩,⟨⟨(R Z594 u68 68),Z5231,(R Z594 u68 68),(R Z594 u68 68)⟩,⟨(R u65 Z1694 65),(R (R Z5762 u42 42) u50 50),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u116 Z2694 116),(R Z6680 u111 111),(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨Z3722,Z7274,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4291 u26 26) u50 50),(R (R Z7584 u83 83) u88 88),(R u65 Z25 65)⟩,⟨Z804,(R (R Z5391 u26 26) u50 50),Z804,Z804⟩,⟨Z1922,(R (R u58 Z5969 58) u68 68),Z1922,Z1922⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),(R Z6821 u68 68),(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z297,Z4727,Z7818,Z297⟩,⟨(R u7 Z1145 7),(R Z5504 u60 60),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2077,Z6204,Z2077,Z2077⟩,⟨Z3317,(R Z6954 u82 82),Z3317,Z3317⟩⟩,⟨⟨Z483,(R Z4935 u60 60),Z483,Z483⟩,⟨(R Z1495 u94 94),(R Z5639 u50 50),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2417,Z6468,Z2417,Z2417⟩,⟨Z3521,(R Z7155 u111 111),Z3521,Z3521⟩⟩,⟨⟨Z644,(R (R Z5283 u60 60) u107 107),Z644,Z644⟩,⟨Z1753,(R (R Z5800 u60 60) u107 107),Z1753,Z1753⟩,⟨(R u116 (R u84 Z2712 84) 116),(R Z6726 u68 68),(R u116 (R u84 Z2712 84) 116),(R u116 (R u84 Z2712 84) 116)⟩,⟨Z3763,(R Z7344 u88 88),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4422,(R Z7636 u88 88),(R u1 Z41 1)⟩,⟨(R (R Z887 u20 20) u50 50),(R Z5409 u26 26),(R (R Z887 u20 20) u50 50),(R (R Z887 u20 20) u50 50)⟩,⟨Z1962,(R Z6016 u68 68),Z1962,Z1962⟩,⟨(R u121 Z2961 121),(R (R Z6853 u68 68) u111 111),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4807 u50 50),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1207 u20 20),Z5541,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R (R Z2183 u110 110) u122 122),Z6272,(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,⟨Z3355,Z7016,Z3355,Z3355⟩⟩,⟨⟨Z515,Z4998,Z515,Z515⟩,⟨Z1583,(R (R Z5663 u42 42) u107 107),Z1583,Z1583⟩,⟨Z2498,(R Z6520 u88 88),Z2498,Z2498⟩,⟨Z3609,(R Z7208 u82 82),Z3609,Z3609⟩⟩,⟨⟨Z689,Z5307,Z689,Z689⟩,⟨Z1787,Z5831,Z1787,Z1787⟩,⟨Z2769,(R (R Z6751 u68 68) u83 83),Z2769,Z2769⟩,⟨Z3829,(R Z7407 u82 82),Z3829,Z3829⟩⟩⟩,⟨⟨⟨Z156,(R Z4578 u42 42),(R (R Z7709 u88 88) u111 111),Z156⟩,⟨Z1051,(R Z5429 u60 60),Z1051,Z1051⟩,⟨(R u7 Z1993 7),Z6068,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 (R u121 Z3155 121) 126),(R (R Z6875 u68 68) u111 111),(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4847 u60 60),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u92 Z1368 92),Z5581,(R u92 Z1368 92),(R u92 Z1368 92)⟩,⟨(R (R Z2265 u42 42) u60 60),Z6324,(R (R Z2265 u42 42) u60 60),(R (R Z2265 u42 42) u60 60)⟩,⟨Z3415,Z7046,Z3415,Z3415⟩⟩,⟨⟨Z559,Z5050,Z559,Z559⟩,⟨Z1606,(R Z5718 u107 107),Z1606,Z1606⟩,⟨(R u121 Z2551 121),(R Z6620 u111 111),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3651,(R Z7244 u88 88),Z3651,Z3651⟩⟩,⟨⟨(R u7 Z725 7),(R Z5344 u26 26),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1829,(R (R Z5858 u50 50) u60 60),Z1829,Z1829⟩,⟨Z2827,(R (R Z6776 u68 68) u111 111),Z2827,Z2827⟩,⟨Z3923,(R Z7465 u111 111),Z3923,Z3923⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4210,(R Z7539 u82 82),(R u1 Z13 1)⟩,⟨Z785,(R (R Z5375 u26 26) u42 42),Z785,Z785⟩,⟨Z1897,(R u58 Z5906 58),Z1897,Z1897⟩,⟨Z2866,(R (R Z6802 u68 68) u82 82),Z2866,Z2866⟩⟩,⟨⟨Z271,Z4693,(R Z7788 u111 111),Z271⟩,⟨(R (R (R Z1123 u82 82) u88 88) u94 94),Z5484,(R (R (R Z1123 u82 82) u88 88) u94 94),(R (R (R Z1123 u82 82) u88 88) u94 94)⟩,⟨Z2053,Z6152,Z2053,Z2053⟩,⟨(R Z3263 u111 111),Z6923,(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩,⟨⟨Z436,(R Z4890 u50 50),Z436,Z436⟩,⟨(R u92 (R u84 Z1440 84) 92),(R (R Z5619 u50 50) u107 107),(R u92 (R u84 Z1440 84) 92),(R u92 (R u84 Z1440 84) 92)⟩,⟨(R (R (R Z2320 u41 41) u46 46) u61 61),(R Z6420 u83 83),(R (R (R Z2320 u41 41) u46 46) u61 61),(R (R (R Z2320 u41 41) u46 46) u61 61)⟩,⟨Z3488,(R Z7120 u88 88),Z3488,Z3488⟩⟩,⟨⟨Z618,(R Z5248 u42 42),Z618,Z618⟩,⟨(R u65 Z1701 65),(R (R (R Z5777 u42 42) u50 50) u60 60),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u116 Z2698 116),(R (R u58 Z6705 58) u111 111),(R u116 Z2698 116),(R u116 Z2698 116)⟩,⟨Z3737,Z7279,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4319,(R Z7607 u83 83),(R u65 Z29 65)⟩,⟨Z808,(R Z5396 u26 26),Z808,Z808⟩,⟨Z1928,(R Z5984 u68 68),Z1928,Z1928⟩,⟨(R u116 Z2909 116),(R (R Z6830 u68 68) u88 88),(R u116 Z2909 116),(R u116 Z2909 116)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4749 u60 60),Z7823,(R u7 Z305 7)⟩,⟨(R u71 Z1169 71),Z5509,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2081,Z6216,Z2081,Z2081⟩,⟨Z3321,(R Z6963 u83 83),Z3321,Z3321⟩⟩,⟨⟨Z487,Z4952,Z487,Z487⟩,⟨Z1553,Z5643,Z1553,Z1553⟩,⟨Z2426,Z6480,Z2426,Z2426⟩,⟨Z3546,(R Z7167 u111 111),Z3546,Z3546⟩⟩,⟨⟨Z650,(R Z5290 u60 60),Z650,Z650⟩,⟨Z1758,(R (R Z5806 u50 50) u107 107),Z1758,Z1758⟩,⟨(R (R (R Z2740 u49 49) u54 54) u61 61),(R Z6733 u68 68),(R (R (R Z2740 u49 49) u54 54) u61 61),(R (R (R Z2740 u49 49) u54 54) u61 61)⟩,⟨Z3803,Z7370,Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4455,Z7659,(R u1 Z45 1)⟩,⟨(R Z938 u20 20),(R (R Z5413 u26 26) u60 60),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R Z1971 u110 110),(R u58 Z6029 58),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u121 Z3045 121),(R Z6858 u68 68),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u71 Z329 71),Z4822,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u121 Z1271 121),(R Z5558 u107 107),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2194,(R Z6284 u111 111),Z2194,Z2194⟩,⟨Z3373,Z7023,Z3373,Z3373⟩⟩,⟨⟨(R Z541 u107 107),(R (R Z5019 u42 42) u60 60),(R Z541 u107 107),(R Z541 u107 107)⟩,⟨Z1589,(R (R Z5678 u60 60) u107 107),Z1589,Z1589⟩,⟨(R (R Z2502 u110 110) u111 111),Z6572,(R (R Z2502 u110 110) u111 111),(R (R Z2502 u110 110) u111 111)⟩,⟨Z3614,(R Z7219 u83 83),Z3614,Z3614⟩⟩,⟨⟨(R (R Z703 u94 94) u110 110),Z5311,(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R Z1813 u107 107),(R Z5835 u60 60),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u126 Z2803 126),(R Z6757 u68 68),(R u126 Z2803 126),(R u126 Z2803 126)⟩,⟨Z3861,(R Z7418 u83 83),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4603 u107 107),(R (R Z7715 u88 88) u111 111),(R Z164 u20 20)⟩,⟨Z1058,Z5435,Z1058,Z1058⟩,⟨(R u71 Z2007 71),Z6080,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u126 Z3197 126),(R (R Z6882 u68 68) u111 111),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4857 u60 60),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u92 (R u84 Z1422 84) 92),Z5585,(R u92 (R u84 Z1422 84) 92),(R u92 (R u84 Z1422 84) 92)⟩,⟨Z2282,(R (R u58 Z6337 58) u111 111),Z2282,Z2282⟩,⟨Z3424,(R Z7050 u111 111),Z3424,Z3424⟩⟩,⟨⟨(R Z570 u28 28),Z5055,(R Z570 u28 28),(R Z570 u28 28)⟩,⟨(R (R Z1630 u30 30) u64 64),(R Z5726 u50 50),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R (R Z2611 u82 82) u122 122),Z6636,(R (R Z2611 u82 82) u122 122),(R (R Z2611 u82 82) u122 122)⟩,⟨Z3663,Z7258,Z3663,Z3663⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z5350 u26 26) u60 60),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1839 u52 52),(R (R Z5862 u50 50) u60 60),(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨Z2834,(R (R Z6782 u68 68) u88 88),Z2834,Z2834⟩,⟨Z3955,Z7470,Z3955,Z3955⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4236,(R Z7547 u82 82),(R u1 Z17 1)⟩,⟨Z794,(R (R Z5383 u26 26) u107 107),Z794,Z794⟩,⟨Z1905,(R (R u58 Z5942 58) u111 111),Z1905,Z1905⟩,⟨Z2873,(R (R (R Z6807 u68 68) u83 83) u88 88),Z2873,Z2873⟩⟩,⟨⟨Z288,Z4707,Z7798,Z288⟩,⟨(R (R (R Z1128 u82 82) u88 88) u94 94),(R Z5494 u50 50),(R (R (R Z1128 u82 82) u88 88) u94 94),(R (R (R Z1128 u82 82) u88 88) u94 94)⟩,⟨Z2061,(R u58 Z6173 58),Z2061,Z2061⟩,⟨(R u126 Z3294 126),(R Z6935 u88 88),(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨Z470,Z4894,Z470,Z470⟩,⟨(R (R (R Z1469 u25 25) u30 30) u61 61),Z5627,(R (R (R Z1469 u25 25) u30 30) u61 61),(R (R (R Z1469 u25 25) u30 30) u61 61)⟩,⟨(R (R Z2345 u110 110) u111 111),(R Z6436 u83 83),(R (R Z2345 u110 110) u111 111),(R (R Z2345 u110 110) u111 111)⟩,⟨Z3498,Z7140,Z3498,Z3498⟩⟩,⟨⟨Z625,(R Z5266 u60 60),Z625,Z625⟩,⟨Z1712,(R (R Z5786 u42 42) u60 60),Z1712,Z1712⟩,⟨(R u116 (R u84 Z2702 84) 116),(R Z6716 u68 68),(R u116 (R u84 Z2702 84) 116),(R u116 (R u84 Z2702 84) 116)⟩,⟨Z3754,(R Z7287 u111 111),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4364 u60 60),(R Z7613 u83 83),(R u65 Z33 65)⟩,⟨(R u1 Z814 1),(R (R Z5401 u26 26) u60 60),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z6000 u68 68),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R Z2928 u88 88),(R (R Z6834 u68 68) u88 88),(R Z2928 u88 88),(R Z2928 u88 88)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4787 u26 26),Z7829,(R u7 Z316 7)⟩,⟨Z1196,(R Z5515 u50 50),Z1196,Z1196⟩,⟨(R u121 Z2119 121),Z6236,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3326,(R Z6984 u88 88),Z3326,Z3326⟩⟩,⟨⟨Z491,Z4965,Z491,Z491⟩,⟨Z1560,Z5647,Z1560,Z1560⟩,⟨Z2461,(R Z6500 u88 88),Z2461,Z2461⟩,⟨Z3572,(R Z7191 u88 88),Z3572,Z3572⟩⟩,⟨⟨Z654,(R Z5296 u60 60),Z654,Z654⟩,⟨Z1762,(R (R Z5816 u60 60) u107 107),Z1762,Z1762⟩,⟨Z2746,(R Z6740 u68 68),Z2746,Z2746⟩,⟨Z3809,Z7388,Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u82 82),(R Z4478 u107 107),Z7678,(R (R Z87 u68 68) u82 82)⟩,⟨Z1023,(R (R Z5417 u26 26) u60 60),Z1023,Z1023⟩,⟨(R Z1976 u110 110),(R u58 Z6041 58),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u121 Z3057 121),(R Z6863 u68 68),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4832 u50 50),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u121 Z1279 121),Z5563,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2210 u41 41) u59 59),Z6304,(R (R Z2210 u41 41) u59 59),(R (R Z2210 u41 41) u59 59)⟩,⟨Z3382,Z7030,Z3382,Z3382⟩⟩,⟨⟨Z546,(R Z5034 u60 60),Z546,Z546⟩,⟨Z1597,(R (R Z5696 u50 50) u60 60),Z1597,Z1597⟩,⟨(R u121 Z2535 121),Z6588,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3618,(R (R Z7224 u83 83) u111 111),Z3618,Z3618⟩⟩,⟨⟨(R u7 Z710 7),(R Z5323 u26 26),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1817 u107 107),Z5846,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u126 Z2812 126),(R (R Z6761 u68 68) u111 111),(R u126 Z2812 126),(R u126 Z2812 126)⟩,⟨Z3880,(R Z7439 u88 88),Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4622,(R (R Z7727 u88 88) u111 111),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1070,Z5439,Z1070,Z1070⟩,⟨(R u71 Z2019 71),(R Z6092 u111 111),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3231,Z6894,Z3231,Z3231⟩⟩,⟨⟨Z387,(R Z4869 u107 107),Z387,Z387⟩,⟨(R u92 Z1427 92),Z5590,(R u92 Z1427 92),(R u92 Z1427 92)⟩,⟨Z2287,(R Z6356 u82 82),Z2287,Z2287⟩,⟨Z3434,Z7070,Z3434,Z3434⟩⟩,⟨⟨Z576,(R (R Z5206 u26 26) u60 60),Z576,Z576⟩,⟨(R u92 Z1651 92),(R Z5738 u50 50),(R u92 Z1651 92),(R u92 Z1651 92)⟩,⟨(R (R (R Z2635 u49 49) u52 52) u59 59),Z6652,(R (R (R Z2635 u49 49) u52 52) u59 59),(R (R (R Z2635 u49 49) u52 52) u59 59)⟩,⟨Z3677,Z7265,Z3677,Z3677⟩⟩,⟨⟨Z758,(R (R Z5354 u26 26) u107 107),Z758,Z758⟩,⟨Z1846,(R Z5866 u60 60),Z1846,Z1846⟩,⟨Z2842,(R Z6787 u68 68),Z2842,Z2842⟩,⟨Z3998,Z7479,Z3998,Z3998⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4252,(R (R Z7558 u82 82) u111 111),(R u65 Z21 65)⟩,⟨Z799,(R (R Z5387 u26 26) u107 107),Z799,Z799⟩,⟨Z1914,(R Z5960 u68 68),Z1914,Z1914⟩,⟨Z2877,(R (R Z6813 u68 68) u83 83),Z2877,Z2877⟩⟩,⟨⟨Z293,Z4719,Z7808,Z293⟩,⟨(R u7 Z1137 7),(R Z5498 u50 50),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2071,Z6188,Z2071,Z2071⟩,⟨(R u126 Z3304 126),Z6941,(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨Z478,Z4902,Z478,Z478⟩,⟨(R (R Z1473 u25 25) u61 61),(R Z5632 u50 50),(R (R Z1473 u25 25) u61 61),(R (R Z1473 u25 25) u61 61)⟩,⟨Z2407,(R (R u58 Z6449 58) u88 88),Z2407,Z2407⟩,⟨Z3505,(R Z7149 u111 111),Z3505,Z3505⟩⟩,⟨⟨Z632,(R (R Z5275 u42 42) u60 60),Z632,Z632⟩,⟨Z1746,(R (R Z5794 u60 60) u107 107),Z1746,Z1746⟩,⟨(R u116 (R u84 Z2708 84) 116),(R (R Z6720 u68 68) u88 88),(R u116 (R u84 Z2708 84) 116),(R u116 (R u84 Z2708 84) 116)⟩,⟨Z3759,Z7298,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4392,(R Z7623 u83 83),(R u1 Z37 1)⟩,⟨(R u65 Z856 65),(R (R Z5405 u26 26) u50 50),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1954,(R Z6008 u68 68),Z1954,Z1954⟩,⟨(R u121 Z2957 121),(R Z6848 u68 68),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4797 u26 26) u60 60),(R Z7843 u111 111),(R u71 Z320 71)⟩,⟨(R Z1203 u20 20),Z5520,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2164,(R Z6252 u88 88),Z2164,Z2164⟩,⟨Z3341,(R (R Z6989 u88 88) u111 111),Z3341,Z3341⟩⟩,⟨⟨Z500,(R Z4985 u50 50),Z500,Z500⟩,⟨Z1577,Z5651,Z1577,Z1577⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z6512 u88 88),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3591,Z7198,Z3591,Z3591⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z5303,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1768,(R (R Z5826 u50 50) u60 60),Z1768,Z1768⟩,⟨Z2757,(R (R Z6745 u68 68) u111 111),Z2757,Z2757⟩,⟨Z3825,(R (R Z7400 u82 82) u88 88),Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4518 u107 107),(R (R Z7702 u88 88) u111 111),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1041,Z5424,Z1041,Z1041⟩,⟨(R u7 Z1986 7),(R Z6052 u83 83),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u116 (R u92 Z3115 92) 116),(R Z6868 u68 68),(R u116 (R u92 Z3115 92) 116),(R u116 (R u92 Z3115 92) 116)⟩⟩,⟨⟨(R u7 Z337 7),Z4838,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R (R Z1339 u82 82) u94 94) u122 122),(R Z5576 u50 50),(R (R (R Z1339 u82 82) u94 94) u122 122),(R (R (R Z1339 u82 82) u94 94) u122 122)⟩,⟨Z2247,Z6316,Z2247,Z2247⟩,⟨Z3388,(R Z7039 u82 82),Z3388,Z3388⟩⟩,⟨⟨Z551,(R Z5046 u50 50),Z551,Z551⟩,⟨Z1602,(R Z5705 u60 60),Z1602,Z1602⟩,⟨(R u121 Z2544 121),(R u58 Z6601 58),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3644,Z7233,Z3644,Z3644⟩⟩,⟨⟨(R u7 Z719 7),(R Z5336 u26 26),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1822,(R Z5854 u50 50),Z1822,Z1822⟩,⟨(R u126 Z2818 126),(R (R Z6768 u68 68) u88 88),(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z3884,(R Z7458 u111 111),Z3884,Z3884⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4644 u60 60),Z7772,(R u71 (R u65 Z231 65) 71)⟩,⟨Z1075,Z5453,Z1075,Z1075⟩,⟨Z2035,Z6112,Z2035,Z2035⟩,⟨Z3242,(R Z6906 u88 88),Z3242,Z3242⟩⟩,⟨⟨(R u65 Z415 65),(R Z4875 u107 107),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u92 (R u84 Z1431 84) 92),(R Z5602 u50 50),(R u92 (R u84 Z1431 84) 92),(R u92 (R u84 Z1431 84) 92)⟩,⟨(R Z2292 u107 107),(R Z6376 u82 82),(R Z2292 u107 107),(R Z2292 u107 107)⟩,⟨Z3451,Z7077,Z3451,Z3451⟩⟩,⟨⟨(R u92 Z584 92),Z5219,(R u92 Z584 92),(R u92 Z584 92)⟩,⟨(R u1 Z1666 1),(R Z5750 u60 60),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u116 Z2645 116),(R Z6664 u111 111),(R u116 Z2645 116),(R u116 Z2645 116)⟩,⟨Z3716,(R Z7269 u111 111),Z3716,Z3716⟩⟩,⟨⟨Z771,(R Z5359 u26 26),Z771,Z771⟩,⟨(R u116 Z1858 116),(R Z5871 u60 60),(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨Z2853,(R Z6792 u68 68),Z2853,Z2853⟩,⟨(R Z4014 u107 107),(R (R Z7494 u82 82) u83 83),(R Z4014 u107 107),(R Z4014 u107 107)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4044 u60 60),(R (R Z7518 u82 82) u88 88),(R u1 Z6 1)⟩,⟨Z780,(R Z5368 u26 26),Z780,Z780⟩,⟨Z1888,(R u58 Z5890 58),Z1888,Z1888⟩,⟨Z2862,(R (R Z6799 u68 68) u82 82),Z2862,Z2862⟩⟩,⟨⟨Z268,(R Z4666 u60 60),Z7781,Z268⟩,⟨Z1088,(R Z5480 u107 107),Z1088,Z1088⟩,⟨Z2047,Z6144,Z2047,Z2047⟩,⟨Z3259,Z6913,Z3259,Z3259⟩⟩,⟨⟨(R u65 Z428 65),Z4886,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u92 (R u84 Z1437 84) 92),(R Z5613 u42 42),(R u92 (R u84 Z1437 84) 92),(R u92 (R u84 Z1437 84) 92)⟩,⟨(R (R (R Z2316 u41 41) u46 46) u61 61),(R Z6404 u83 83),(R (R (R Z2316 u41 41) u46 46) u61 61),(R (R (R Z2316 u41 41) u46 46) u61 61)⟩,⟨Z3470,(R Z7100 u83 83),Z3470,Z3470⟩⟩,⟨⟨Z599,(R Z5233 u60 60),Z599,Z599⟩,⟨(R u65 Z1695 65),(R (R Z5766 u42 42) u60 60),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u116 Z2695 116),Z6688,(R u116 Z2695 116),(R u116 Z2695 116)⟩,⟨Z3725,(R Z7275 u111 111),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4298 u26 26),(R Z7598 u83 83),(R u65 Z26 65)⟩,⟨Z805,(R Z5392 u26 26),Z805,Z805⟩,⟨Z1923,(R Z5972 u68 68),Z1923,Z1923⟩,⟨(R (R Z2902 u54 54) u64 64),(R Z6822 u68 68),(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨Z298,(R Z4732 u60 60),Z7819,Z298⟩,⟨(R u7 Z1146 7),Z5505,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2078,Z6208,Z2078,Z2078⟩,⟨Z3318,(R Z6955 u82 82),Z3318,Z3318⟩⟩,⟨⟨Z484,(R Z4939 u26 26),Z484,Z484⟩,⟨(R Z1496 u94 94),(R Z5640 u50 50),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2418,(R u58 Z6469 58),Z2418,Z2418⟩,⟨Z3524,Z7159,Z3524,Z3524⟩⟩,⟨⟨Z646,(R Z5286 u50 50),Z646,Z646⟩,⟨Z1755,(R (R Z5803 u50 50) u107 107),Z1755,Z1755⟩,⟨(R u116 Z2713 116),(R Z6727 u68 68),(R u116 Z2713 116),(R u116 Z2713 116)⟩,⟨Z3784,(R Z7346 u88 88),Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4426,(R Z7639 u88 88),(R u1 Z42 1)⟩,⟨(R (R (R Z888 u20 20) u26 26) u50 50),(R (R Z5410 u26 26) u60 60),(R (R (R Z888 u20 20) u26 26) u50 50),(R (R (R Z888 u20 20) u26 26) u50 50)⟩,⟨Z1963,(R (R (R u58 Z6017 58) u68 68) u111 111),Z1963,Z1963⟩,⟨(R u121 Z2962 121),(R Z6855 u68 68),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4811 u60 60),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1208 u20 20),(R (R Z5549 u42 42) u60 60),(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨(R (R Z2185 u110 110) u122 122),Z6276,(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,⟨Z3357,Z7017,Z3357,Z3357⟩⟩,⟨⟨Z518,(R Z5000 u60 60),Z518,Z518⟩,⟨Z1584,(R Z5665 u42 42),Z1584,Z1584⟩,⟨Z2499,(R (R (R u58 Z6521 58) u88 88) u111 111),Z2499,Z2499⟩,⟨Z3610,(R Z7210 u82 82),Z3610,Z3610⟩⟩,⟨⟨(R Z699 u94 94),(R Z5308 u60 60),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1788,Z5832,Z1788,Z1788⟩,⟨Z2770,(R (R Z6753 u68 68) u88 88),Z2770,Z2770⟩,⟨Z3830,(R (R Z7412 u83 83) u88 88),Z3830,Z3830⟩⟩⟩,⟨⟨⟨Z159,(R (R Z4582 u42 42) u60 60),(R Z7712 u88 88),Z159⟩,⟨Z1053,Z5430,Z1053,Z1053⟩,⟨(R u7 Z1995 7),Z6072,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z6877 u68 68),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u7 Z342 7),Z4852,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u92 Z1373 92),(R Z5582 u60 60),(R u92 Z1373 92),(R u92 Z1373 92)⟩,⟨Z2279,Z6328,Z2279,Z2279⟩,⟨Z3417,Z7047,Z3417,Z3417⟩⟩,⟨⟨Z561,(R Z5052 u60 60),Z561,Z561⟩,⟨Z1614,(R (R Z5719 u50 50) u107 107),Z1614,Z1614⟩,⟨Z2556,Z6628,Z2556,Z2556⟩,⟨Z3654,(R (R Z7245 u88 88) u111 111),Z3654,Z3654⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z5346 u26 26) u50 50),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1831,(R Z5859 u50 50),Z1831,Z1831⟩,⟨Z2830,(R (R Z6779 u68 68) u82 82),Z2830,Z2830⟩,⟨Z3931,Z7467,Z3931,Z3931⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4218 u107 107),(R Z7542 u82 82),(R u1 Z14 1)⟩,⟨Z787,(R (R (R Z5376 u26 26) u42 42) u50 50),Z787,Z787⟩,⟨Z1899,(R (R u58 Z5910 58) u88 88),Z1899,Z1899⟩,⟨Z2868,(R (R (R Z6803 u68 68) u82 82) u111 111),Z2868,Z2868⟩⟩,⟨⟨Z272,Z4695,Z7790,Z272⟩,⟨(R (R (R Z1124 u82 82) u88 88) u94 94),Z5487,(R (R (R Z1124 u82 82) u88 88) u94 94),(R (R (R Z1124 u82 82) u88 88) u94 94)⟩,⟨Z2054,(R Z6160 u111 111),Z2054,Z2054⟩,⟨(R u126 Z3291 126),Z6925,(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨Z440,(R Z4891 u50 50),Z440,Z440⟩,⟨(R u92 Z1443 92),(R (R Z5623 u60 60) u107 107),(R u92 Z1443 92),(R u92 Z1443 92)⟩,⟨Z2339,(R Z6424 u83 83),Z2339,Z2339⟩,⟨Z3489,(R Z7121 u88 88),Z3489,Z3489⟩⟩,⟨⟨Z620,(R Z5256 u60 60),Z620,Z620⟩,⟨(R u65 Z1703 65),(R (R Z5781 u42 42) u60 60),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u116 (R u84 Z2699 84) 116),(R Z6708 u111 111),(R u116 (R u84 Z2699 84) 116),(R u116 (R u84 Z2699 84) 116)⟩,⟨Z3738,Z7283,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4322,(R Z7608 u83 83),(R u65 Z30 65)⟩,⟨Z809,(R (R Z5397 u26 26) u50 50),Z809,Z809⟩,⟨Z1931,(R (R Z5988 u68 68) u88 88),Z1931,Z1931⟩,⟨(R u116 Z2910 116),(R (R Z6831 u68 68) u88 88),(R u116 Z2910 116),(R u116 Z2910 116)⟩⟩,⟨⟨(R u7 Z311 7),Z4781,(R Z7824 u111 111),(R u7 Z311 7)⟩,⟨(R u71 Z1171 71),(R Z5512 u107 107),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2082,(R u58 Z6217 58),Z2082,Z2082⟩,⟨Z3322,(R Z6964 u83 83),Z3322,Z3322⟩⟩,⟨⟨Z488,Z4953,Z488,Z488⟩,⟨Z1554,Z5644,Z1554,Z1554⟩,⟨Z2427,(R Z6484 u111 111),Z2427,Z2427⟩,⟨Z3547,Z7179,Z3547,Z3547⟩⟩,⟨⟨Z651,Z5291,Z651,Z651⟩,⟨Z1759,(R Z5807 u107 107),Z1759,Z1759⟩,⟨(R (R (R Z2741 u49 49) u54 54) u61 61),(R (R Z6735 u68 68) u83 83),(R (R (R Z2741 u49 49) u54 54) u61 61),(R (R (R Z2741 u49 49) u54 54) u61 61)⟩,⟨Z3805,Z7377,Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4456,Z7667,(R u65 Z66 65)⟩,⟨(R Z940 u20 20),(R Z5414 u26 26),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R Z1972 u110 110),Z6032,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u121 Z3046 121),(R Z6859 u68 68),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4824 u60 60),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u121 Z1274 121),Z5559,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2196,Z6292,Z2196,Z2196⟩,⟨Z3375,(R Z7024 u111 111),Z3375,Z3375⟩⟩,⟨⟨(R Z543 u107 107),(R (R Z5023 u50 50) u107 107),(R Z543 u107 107),(R Z543 u107 107)⟩,⟨Z1592,(R Z5681 u50 50),Z1592,Z1592⟩,⟨(R (R Z2503 u110 110) u111 111),Z6576,(R (R Z2503 u110 110) u111 111),(R (R Z2503 u110 110) u111 111)⟩,⟨Z3615,(R Z7220 u83 83),Z3615,Z3615⟩⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R Z5312 u60 60),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨Z1814,Z5836,Z1814,Z1814⟩,⟨(R u126 Z2806 126),(R Z6758 u68 68),(R u126 Z2806 126),(R u126 Z2806 126)⟩,⟨Z3866,(R Z7419 u83 83),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),(R Z4610 u107 107),(R Z7718 u88 88),(R Z165 u20 20)⟩,⟨Z1060,Z5436,Z1060,Z1060⟩,⟨(R u71 Z2010 71),(R u58 Z6081 58),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u126 Z3201 126),Z6884,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4859 u42 42) u107 107),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u92 Z1424 92),(R Z5586 u60 60),(R u92 Z1424 92),(R u92 Z1424 92)⟩,⟨Z2283,(R Z6340 u111 111),Z2283,Z2283⟩,⟨Z3425,Z7056,Z3425,Z3425⟩⟩,⟨⟨(R Z572 u28 28),(R Z5056 u60 60),(R Z572 u28 28),(R Z572 u28 28)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5730 u60 60),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2613,Z6640,Z2613,Z2613⟩,⟨Z3668,Z7260,Z3668,Z3668⟩⟩,⟨⟨(R u71 Z745 71),(R Z5351 u26 26),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1843 u52 52),Z5863,(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨Z2836,(R Z6784 u68 68),Z2836,Z2836⟩,⟨(R Z3967 u60 60),(R Z7471 u111 111),(R Z3967 u60 60),(R Z3967 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4240,(R Z7548 u82 82),(R u1 Z18 1)⟩,⟨Z795,(R (R (R Z5384 u26 26) u50 50) u107 107),Z795,Z795⟩,⟨Z1908,(R u58 Z5950 58),Z1908,Z1908⟩,⟨Z2874,(R (R Z6810 u68 68) u83 83),Z2874,Z2874⟩⟩,⟨⟨Z289,Z4709,Z7799,Z289⟩,⟨Z1129,(R Z5495 u50 50),Z1129,Z1129⟩,⟨Z2064,Z6176,Z2064,Z2064⟩,⟨(R u126 Z3301 126),Z6937,(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨Z472,(R Z4896 u60 60),Z472,Z472⟩,⟨(R (R (R Z1470 u25 25) u30 30) u61 61),Z5628,(R (R (R Z1470 u25 25) u30 30) u61 61),(R (R (R Z1470 u25 25) u30 30) u61 61)⟩,⟨(R Z2347 u111 111),(R (R (R u58 Z6437 58) u83 83) u111 111),(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨Z3500,Z7141,Z3500,Z3500⟩⟩,⟨⟨Z628,(R (R Z5268 u42 42) u107 107),Z628,Z628⟩,⟨Z1740,(R (R Z5788 u42 42) u60 60),Z1740,Z1740⟩,⟨(R u116 (R u84 Z2705 84) 116),(R (R Z6717 u68 68) u82 82),(R u116 (R u84 Z2705 84) 116),(R u116 (R u84 Z2705 84) 116)⟩,⟨Z3756,Z7289,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4367,(R Z7614 u83 83),(R u65 Z34 65)⟩,⟨(R u1 Z817 1),(R Z5402 u26 26),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R Z1950 u46 46) u54 54),(R (R u58 Z6001 58) u68 68),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u121 Z2954 121),(R (R Z6835 u68 68) u88 88),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4790 u26 26) u107 107),Z7833,(R u7 Z317 7)⟩,⟨Z1197,Z5516,Z1197,Z1197⟩,⟨(R u121 Z2126 121),(R Z6240 u82 82),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3328,(R Z6985 u88 88),Z3328,Z3328⟩⟩,⟨⟨Z492,Z4966,Z492,Z492⟩,⟨Z1566,(R Z5648 u60 60),Z1566,Z1566⟩,⟨Z2463,(R (R u58 Z6501 58) u88 88),Z2463,Z2463⟩,⟨Z3574,Z7194,Z3574,Z3574⟩⟩,⟨⟨Z657,(R Z5298 u50 50),Z657,Z657⟩,⟨Z1764,(R Z5823 u50 50),Z1764,Z1764⟩,⟨Z2748,(R Z6741 u68 68),Z2748,Z2748⟩,⟨Z3821,(R Z7392 u111 111),Z3821,Z3821⟩⟩⟩,⟨⟨⟨Z88,Z4486,(R Z7698 u88 88),Z88⟩,⟨Z1032,Z5419,Z1032,Z1032⟩,⟨Z1977,Z6044,Z1977,Z1977⟩,⟨(R u121 Z3059 121),(R Z6864 u68 68),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z334,Z4834,Z334,Z334⟩,⟨(R u121 Z1280 121),Z5565,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R Z2212 u41 41) u59 59),(R (R u58 Z6305 58) u88 88),(R (R Z2212 u41 41) u59 59),(R (R Z2212 u41 41) u59 59)⟩,⟨Z3384,(R Z7031 u111 111),Z3384,Z3384⟩⟩,⟨⟨Z547,(R Z5036 u50 50),Z547,Z547⟩,⟨Z1598,Z5699,Z1598,Z1598⟩,⟨(R u121 Z2538 121),(R Z6592 u111 111),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3619,(R Z7227 u88 88),Z3619,Z3619⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z5325 u26 26) u60 60),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1818,(R Z5850 u60 60),Z1818,Z1818⟩,⟨(R u126 Z2813 126),(R Z6763 u68 68),(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨Z3881,(R Z7440 u88 88),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4631,(R Z7729 u88 88),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1072,(R Z5441 u60 60),Z1072,Z1072⟩,⟨(R u71 Z2022 71),Z6100,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R (R Z3232 u59 59) u61 61) u64 64),Z6901,(R (R (R Z3232 u59 59) u61 61) u64 64),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4870 u50 50) u107 107),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u92 (R u84 Z1428 84) 92),Z5593,(R u92 (R u84 Z1428 84) 92),(R u92 (R u84 Z1428 84) 92)⟩,⟨(R Z2289 u107 107),(R (R Z6360 u82 82) u88 88),(R Z2289 u107 107),(R Z2289 u107 107)⟩,⟨Z3443,Z7073,Z3443,Z3443⟩⟩,⟨⟨(R u92 Z578 92),(R Z5207 u26 26),(R u92 Z578 92),(R u92 Z578 92)⟩,⟨(R (R Z1656 u88 88) u94 94),(R (R Z5741 u50 50) u60 60),(R (R Z1656 u88 88) u94 94),(R (R Z1656 u88 88) u94 94)⟩,⟨(R u116 Z2640 116),Z6656,(R u116 Z2640 116),(R u116 Z2640 116)⟩,⟨Z3689,Z7266,Z3689,Z3689⟩⟩,⟨⟨Z761,(R Z5355 u26 26),Z761,Z761⟩,⟨(R u116 Z1850 116),(R Z5868 u60 60),(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨Z2848,(R Z6788 u68 68),Z2848,Z2848⟩,⟨Z4002,(R Z7480 u111 111),Z4002,Z4002⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4270 u26 26),(R (R Z7561 u82 82) u111 111),(R u65 Z22 65)⟩,⟨Z800,(R (R (R Z5388 u26 26) u60 60) u107 107),Z800,Z800⟩,⟨Z1919,(R (R u58 Z5961 58) u68 68),Z1919,Z1919⟩,⟨Z2878,(R (R Z6814 u68 68) u83 83),Z2878,Z2878⟩⟩,⟨⟨Z294,Z4720,(R Z7809 u111 111),Z294⟩,⟨(R u7 Z1139 7),Z5499,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2072,(R Z6192 u88 88),Z2072,Z2072⟩,⟨(R u126 Z3305 126),Z6942,(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨Z479,(R Z4903 u60 60),Z479,Z479⟩,⟨Z1484,(R Z5636 u60 60),Z1484,Z1484⟩,⟨Z2412,(R Z6452 u88 88),Z2412,Z2412⟩,⟨Z3506,Z7152,Z3506,Z3506⟩⟩,⟨⟨Z635,(R Z5278 u107 107),Z635,Z635⟩,⟨Z1749,(R Z5795 u107 107),Z1749,Z1749⟩,⟨(R u116 Z2709 116),(R Z6723 u68 68),(R u116 Z2709 116),(R u116 Z2709 116)⟩,⟨Z3760,Z7300,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4406,(R (R Z7624 u83 83) u111 111),(R u1 Z38 1)⟩,⟨(R (R Z859 u82 82) u83 83),(R (R (R Z5406 u26 26) u50 50) u60 60),(R (R Z859 u82 82) u83 83),(R (R Z859 u82 82) u83 83)⟩,⟨Z1956,(R (R u58 Z6009 58) u68 68),Z1956,Z1956⟩,⟨(R u121 Z2958 121),(R Z6849 u68 68),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u71 Z321 71),Z4799,Z7845,(R u71 Z321 71)⟩,⟨(R Z1204 u20 20),(R Z5530 u60 60),(R Z1204 u20 20),(R Z1204 u20 20)⟩,⟨Z2166,Z6260,Z2166,Z2166⟩,⟨Z3351,Z7009,Z3351,Z3351⟩⟩,⟨⟨Z503,(R Z4989 u60 60),Z503,Z503⟩,⟨Z1578,(R Z5652 u60 60),Z1578,Z1578⟩,⟨(R (R Z2478 u46 46) u64 64),(R (R u58 Z6513 58) u88 88),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3593,(R Z7203 u82 82),Z3593,Z3593⟩⟩,⟨⟨Z679,Z5304,Z679,Z679⟩,⟨Z1770,(R Z5827 u50 50),Z1770,Z1770⟩,⟨Z2761,(R Z6747 u68 68),Z2761,Z2761⟩,⟨Z3826,(R Z7402 u82 82),Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4526,(R Z7705 u88 88),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1044,(R Z5425 u50 50),Z1044,Z1044⟩,⟨(R u7 Z1987 7),Z6056,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u92 Z3116 92),(R Z6869 u68 68),(R u92 Z3116 92),(R u92 Z3116 92)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4839 u42 42),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1341,Z5577,Z1341,Z1341⟩,⟨Z2249,(R u58 Z6317 58),Z2249,Z2249⟩,⟨Z3390,(R Z7040 u83 83),Z3390,Z3390⟩⟩,⟨⟨Z553,Z5047,Z553,Z553⟩,⟨Z1603,(R Z5707 u60 60),Z1603,Z1603⟩,⟨(R u121 Z2547 121),Z6604,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3645,(R Z7240 u88 88),Z3645,Z3645⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z5338 u26 26) u60 60),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1823,(R (R Z5855 u50 50) u60 60),Z1823,Z1823⟩,⟨Z2821,(R Z6771 u68 68),Z2821,Z2821⟩,⟨Z3885,Z7461,Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4646,Z7776,(R u71 (R u65 Z232 65) 71)⟩,⟨Z1076,(R Z5458 u50 50),Z1076,Z1076⟩,⟨Z2036,(R Z6120 u83 83),Z2036,Z2036⟩,⟨Z3244,Z6909,Z3244,Z3244⟩⟩,⟨⟨(R u65 Z418 65),(R Z4877 u50 50),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u92 Z1433 92),Z5603,(R u92 Z1433 92),(R u92 Z1433 92)⟩,⟨(R Z2293 u107 107),(R Z6380 u82 82),(R Z2293 u107 107),(R Z2293 u107 107)⟩,⟨Z3452,Z7078,Z3452,Z3452⟩⟩,⟨⟨Z585,(R Z5220 u60 60),Z585,Z585⟩,⟨(R u1 Z1672 1),(R Z5752 u60 60),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u116 Z2647 116),Z6672,(R u116 Z2647 116),(R u116 Z2647 116)⟩,⟨Z3718,Z7271,Z3718,Z3718⟩⟩,⟨⟨Z773,(R Z5360 u26 26),Z773,Z773⟩,⟨(R u116 Z1861 116),(R Z5872 u60 60),(R u116 Z1861 116),(R u116 Z1861 116)⟩,⟨Z2854,(R (R (R Z6793 u68 68) u82 82) u83 83),Z2854,Z2854⟩,⟨Z4022,(R Z7505 u82 82),Z4022,Z4022⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4116 u60 60),(R Z7532 u82 82),(R u1 Z7 1)⟩,⟨Z783,(R Z5370 u26 26),Z783,Z783⟩,⟨Z1893,(R (R u58 Z5898 58) u82 82),Z1893,Z1893⟩,⟨Z2864,(R (R Z6800 u68 68) u82 82),Z2864,Z2864⟩⟩,⟨⟨Z269,Z4670,Z7783,Z269⟩,⟨(R (R Z1100 u30 30) u54 54),Z5481,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z2048,Z6148,Z2048,Z2048⟩,⟨(R Z3260 u111 111),(R Z6919 u83 83),(R Z3260 u111 111),(R Z3260 u111 111)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4887 u60 60),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u92 (R u84 Z1438 84) 92),(R Z5614 u42 42),(R u92 (R u84 Z1438 84) 92),(R u92 (R u84 Z1438 84) 92)⟩,⟨(R (R (R Z2318 u41 41) u46 46) u61 61),(R (R Z6408 u83 83) u88 88),(R (R (R Z2318 u41 41) u46 46) u61 61),(R (R (R Z2318 u41 41) u46 46) u61 61)⟩,⟨Z3471,(R Z7102 u83 83),Z3471,Z3471⟩⟩,⟨⟨Z609,Z5234,Z609,Z609⟩,⟨(R u65 Z1698 65),(R (R Z5772 u42 42) u60 60),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u116 (R u84 Z2696 84) 116),(R (R u58 Z6689 58) u111 111),(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩,⟨Z3733,Z7277,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4307 u26 26) u60 60),(R Z7601 u83 83),(R u65 Z27 65)⟩,⟨Z806,(R Z5394 u26 26),Z806,Z806⟩,⟨Z1924,(R (R Z5976 u68 68) u82 82),Z1924,Z1924⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),(R Z6824 u68 68),(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4735 u26 26),(R Z7820 u111 111),(R u7 Z302 7)⟩,⟨(R u7 Z1148 7),(R Z5506 u60 60),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2079,Z6212,Z2079,Z2079⟩,⟨Z3319,(R Z6958 u82 82),Z3319,Z3319⟩⟩,⟨⟨Z485,(R Z4945 u26 26),Z485,Z485⟩,⟨(R Z1497 u94 94),(R (R Z5641 u50 50) u60 60),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2423,Z6472,Z2423,Z2423⟩,⟨Z3528,Z7163,Z3528,Z3528⟩⟩,⟨⟨Z647,Z5287,Z647,Z647⟩,⟨Z1756,(R (R Z5804 u50 50) u107 107),Z1756,Z1756⟩,⟨Z2719,(R (R Z6728 u68 68) u111 111),Z2719,Z2719⟩,⟨Z3787,Z7366,Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4430 u42 42),(R (R Z7640 u88 88) u111 111),(R u1 Z43 1)⟩,⟨(R (R (R Z890 u20 20) u26 26) u50 50),(R Z5411 u26 26),(R (R (R Z890 u20 20) u26 26) u50 50),(R (R (R Z890 u20 20) u26 26) u50 50)⟩,⟨Z1966,(R (R Z6020 u68 68) u111 111),Z1966,Z1966⟩,⟨(R u121 Z2963 121),(R Z6856 u68 68),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z327 71),Z4812,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u121 Z1268 121),(R Z5551 u107 107),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R (R Z2187 u110 110) u122 122),(R u58 Z6277 58),(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨Z3359,Z7018,Z3359,Z3359⟩⟩,⟨⟨Z519,(R Z5006 u50 50),Z519,Z519⟩,⟨Z1586,(R (R Z5670 u42 42) u60 60),Z1586,Z1586⟩,⟨Z2500,(R (R Z6524 u88 88) u111 111),Z2500,Z2500⟩,⟨Z3611,(R Z7211 u82 82),Z3611,Z3611⟩⟩,⟨⟨(R (R Z701 u94 94) u110 110),Z5309,(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨Z1790,(R Z5833 u60 60),Z1790,Z1790⟩,⟨Z2771,(R Z6755 u68 68),Z2771,Z2771⟩,⟨Z3832,(R Z7415 u83 83),Z3832,Z3832⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4590 u107 107),(R Z7713 u88 88),(R Z162 u20 20)⟩,⟨Z1054,Z5431,Z1054,Z1054⟩,⟨(R u7 Z1996 7),(R u58 Z6073 58),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 (R u121 Z3157 121) 126),(R (R Z6878 u68 68) u111 111),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4853 u50 50),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u92 Z1374 92),Z5583,(R u92 Z1374 92),(R u92 Z1374 92)⟩,⟨Z2280,Z6332,Z2280,Z2280⟩,⟨Z3418,Z7048,Z3418,Z3418⟩⟩,⟨⟨Z564,Z5053,Z564,Z564⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5723 u60 60) u107 107),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u116 Z2589 116),Z6632,(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3656,(R Z7247 u88 88),Z3656,Z3656⟩⟩,⟨⟨(R u71 Z736 71),(R Z5347 u26 26),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1833,(R (R Z5860 u50 50) u60 60),Z1833,Z1833⟩,⟨Z2831,(R (R Z6780 u68 68) u83 83),Z2831,Z2831⟩,⟨(R Z3939 u107 107),Z7468,(R Z3939 u107 107),(R Z3939 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4226,(R (R Z7543 u82 82) u111 111),(R u1 Z15 1)⟩,⟨Z788,(R (R (R Z5380 u26 26) u42 42) u60 60),Z788,Z788⟩,⟨Z1902,(R u58 Z5918 58),Z1902,Z1902⟩,⟨Z2869,(R (R Z6805 u68 68) u82 82),Z2869,Z2869⟩⟩,⟨⟨Z284,Z4698,(R Z7791 u111 111),Z284⟩,⟨(R (R Z1126 u88 88) u94 94),Z5490,(R (R Z1126 u88 88) u94 94),(R (R Z1126 u88 88) u94 94)⟩,⟨Z2055,Z6168,Z2055,Z2055⟩,⟨(R u126 Z3292 126),(R Z6933 u83 83),(R u126 Z3292 126),(R u126 Z3292 126)⟩⟩,⟨⟨(R Z461 u26 26),(R (R Z4892 u50 50) u60 60),(R Z461 u26 26),(R Z461 u26 26)⟩,⟨Z1447,(R Z5624 u107 107),Z1447,Z1447⟩,⟨(R (R Z2342 u110 110) u111 111),(R Z6428 u83 83),(R (R Z2342 u110 110) u111 111),(R (R Z2342 u110 110) u111 111)⟩,⟨Z3491,(R Z7123 u88 88),Z3491,Z3491⟩⟩,⟨⟨Z621,Z5261,Z621,Z621⟩,⟨(R u65 Z1704 65),(R Z5783 u42 42),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u116 Z2700 116),(R Z6714 u68 68),(R u116 Z2700 116),(R u116 Z2700 116)⟩,⟨Z3739,(R Z7284 u111 111),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4354,(R (R Z7609 u83 83) u111 111),(R u65 Z31 65)⟩,⟨Z810,(R Z5399 u26 26),Z810,Z810⟩,⟨Z1937,(R Z5996 u68 68),Z1937,Z1937⟩,⟨(R u116 Z2916 116),(R (R Z6832 u68 68) u88 88),(R u116 Z2916 116),(R u116 Z2916 116)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4782 u60 60),Z7826,(R u7 Z314 7)⟩,⟨(R u71 Z1175 71),Z5513,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 Z2115 121),(R Z6224 u111 111),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3324,(R Z6967 u83 83),Z3324,Z3324⟩⟩,⟨⟨Z489,(R Z4960 u50 50),Z489,Z489⟩,⟨Z1556,(R Z5645 u60 60),Z1556,Z1556⟩,⟨Z2454,Z6492,Z2454,Z2454⟩,⟨Z3548,Z7181,Z3548,Z3548⟩⟩,⟨⟨Z652,Z5293,Z652,Z652⟩,⟨Z1760,(R (R Z5812 u60 60) u107 107),Z1760,Z1760⟩,⟨(R (R Z2743 u54 54) u61 61),(R (R Z6737 u68 68) u88 88),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨Z3806,Z7378,Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4464 u60 60),Z7668,(R u65 Z68 65)⟩,⟨(R Z942 u20 20),(R (R Z5415 u26 26) u60 60),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R Z1974 u110 110),(R u58 Z6033 58),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u121 Z3048 121),(R (R Z6860 u68 68) u111 111),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u71 Z331 71),Z4825,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u121 Z1276 121),Z5561,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2198,(R Z6296 u82 82),Z2198,Z2198⟩,⟨Z3378,Z7027,Z3378,Z3378⟩⟩,⟨⟨(R Z544 u107 107),(R (R Z5027 u60 60) u107 107),(R Z544 u107 107),(R Z544 u107 107)⟩,⟨Z1594,Z5686,Z1594,Z1594⟩,⟨(R (R Z2504 u110 110) u111 111),Z6580,(R (R Z2504 u110 110) u111 111),(R (R Z2504 u110 110) u111 111)⟩,⟨Z3616,(R Z7222 u83 83),Z3616,Z3616⟩⟩,⟨⟨Z705,(R Z5314 u26 26),Z705,Z705⟩,⟨(R Z1815 u107 107),(R Z5837 u60 60),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u126 Z2807 126),(R Z6759 u68 68),(R u126 Z2807 126),(R u126 Z2807 126)⟩,⟨Z3868,(R Z7436 u88 88),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),(R (R Z4614 u60 60) u107 107),(R Z7719 u88 88),(R Z166 u20 20)⟩,⟨Z1064,(R Z5437 u50 50),Z1064,Z1064⟩,⟨(R u71 Z2013 71),Z6084,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u126 (R (R (R Z3210 u94 94) u110 110) u122 122) 126),Z6889,(R u126 (R (R (R Z3210 u94 94) u110 110) u122 122) 126),(R u126 (R (R (R Z3210 u94 94) u110 110) u122 122) 126)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4861 u42 42),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u92 (R u84 Z1425 84) 92),Z5587,(R u92 (R u84 Z1425 84) 92),(R u92 (R u84 Z1425 84) 92)⟩,⟨Z2284,Z6348,Z2284,Z2284⟩,⟨Z3427,Z7059,Z3427,Z3427⟩⟩,⟨⟨Z573,(R Z5196 u26 26),Z573,Z573⟩,⟨(R u92 Z1638 92),(R Z5736 u60 60),(R u92 Z1638 92),(R u92 Z1638 92)⟩,⟨Z2632,(R (R u58 Z6641 58) u111 111),Z2632,Z2632⟩,⟨Z3672,Z7261,Z3672,Z3672⟩⟩,⟨⟨(R u71 Z748 71),(R Z5352 u26 26),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1844 u52 52),(R Z5864 u60 60),(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨Z2837,(R Z6785 u68 68),Z2837,Z2837⟩,⟨Z3974,Z7473,Z3974,Z3974⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4246 u60 60),(R (R Z7549 u82 82) u111 111),(R u65 Z19 65)⟩,⟨Z797,(R (R Z5385 u26 26) u107 107),Z797,Z797⟩,⟨Z1909,(R Z5956 u68 68),Z1909,Z1909⟩,⟨Z2875,(R (R Z6811 u68 68) u83 83),Z2875,Z2875⟩⟩,⟨⟨Z290,(R Z4716 u60 60),(R Z7800 u111 111),Z290⟩,⟨(R u7 Z1132 7),(R Z5496 u50 50),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2067,(R Z6180 u82 82),Z2067,Z2067⟩,⟨(R u126 Z3302 126),Z6938,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z473,(R Z4899 u60 60),Z473,Z473⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5630 u60 60),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2402,(R (R Z6440 u83 83) u111 111),Z2402,Z2402⟩,⟨Z3501,Z7145,Z3501,Z3501⟩⟩,⟨⟨Z629,(R Z5272 u42 42),Z629,Z629⟩,⟨Z1743,(R (R Z5790 u50 50) u107 107),Z1743,Z1743⟩,⟨(R u116 Z2706 116),(R (R Z6718 u68 68) u83 83),(R u116 Z2706 116),(R u116 Z2706 116)⟩,⟨Z3757,(R Z7293 u82 82),Z3757,Z3757⟩⟩⟩,⟨⟨⟨Z35,Z4371,(R (R Z7615 u83 83) u111 111),Z35⟩,⟨(R u1 Z823 1),(R (R Z5403 u26 26) u50 50),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1951,(R Z6004 u68 68),Z1951,Z1951⟩,⟨(R u121 Z2955 121),(R (R (R Z6836 u68 68) u88 88) u111 111),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4792 u26 26),(R Z7834 u111 111),(R u71 Z318 71)⟩,⟨Z1198,Z5517,Z1198,Z1198⟩,⟨(R u121 Z2128 121),(R Z6244 u83 83),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3335,(R Z6987 u88 88),Z3335,Z3335⟩⟩,⟨⟨Z493,(R Z4973 u50 50),Z493,Z493⟩,⟨Z1569,Z5649,Z1569,Z1569⟩,⟨Z2472,(R Z6504 u88 88),Z2472,Z2472⟩,⟨Z3575,Z7195,Z3575,Z3575⟩⟩,⟨⟨Z663,(R (R Z5301 u50 50) u60 60),Z663,Z663⟩,⟨Z1765,(R Z5824 u50 50),Z1765,Z1765⟩,⟨Z2749,(R Z6743 u68 68),Z2749,Z2749⟩,⟨Z3823,(R (R Z7398 u82 82) u83 83),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4490 u50 50),(R Z7699 u88 88),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1034,(R Z5422 u107 107),Z1034,Z1034⟩,⟨(R u7 Z1981 7),(R Z6048 u82 82),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R Z3069 u107 107),(R Z6865 u68 68),(R Z3069 u107 107),(R Z3069 u107 107)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4836 u60 60),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1282,Z5571,Z1282,Z1282⟩,⟨(R (R Z2213 u41 41) u59 59),(R Z6308 u88 88),(R (R Z2213 u41 41) u59 59),(R (R Z2213 u41 41) u59 59)⟩,⟨Z3385,Z7033,Z3385,Z3385⟩⟩,⟨⟨Z548,(R Z5040 u60 60),Z548,Z548⟩,⟨Z1600,(R Z5700 u60 60),Z1600,Z1600⟩,⟨(R u121 Z2541 121),(R u58 Z6597 58),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3620,Z7229,Z3620,Z3620⟩⟩,⟨⟨(R u7 Z714 7),(R Z5328 u26 26),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1819,(R Z5852 u60 60),Z1819,Z1819⟩,⟨(R u126 Z2815 126),(R Z6764 u68 68),(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z3882,Z7456,Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4633,Z7769,(R u7 (R u1 Z207 1) 7)⟩,⟨Z1073,Z5447,Z1073,Z1073⟩,⟨(R Z2024 u111 111),Z6104,(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R (R (R Z3233 u59 59) u61 61) u64 64),(R Z6903 u82 82),(R (R (R Z3233 u59 59) u61 61) u64 64),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4873 u107 107),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u92 (R u84 Z1429 84) 92),(R Z5596 u60 60),(R u92 (R u84 Z1429 84) 92),(R u92 (R u84 Z1429 84) 92)⟩,⟨(R Z2290 u107 107),(R Z6368 u82 82),(R Z2290 u107 107),(R Z2290 u107 107)⟩,⟨Z3446,Z7074,Z3446,Z3446⟩⟩,⟨⟨Z579,(R Z5216 u50 50),Z579,Z579⟩,⟨Z1659,(R Z5742 u50 50),Z1659,Z1659⟩,⟨(R u116 Z2642 116),Z6660,(R u116 Z2642 116),(R u116 Z2642 116)⟩,⟨Z3691,Z7267,Z3691,Z3691⟩⟩,⟨⟨Z762,(R (R Z5357 u26 26) u50 50),Z762,Z762⟩,⟨(R u116 Z1852 116),(R Z5869 u60 60),(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨Z2850,(R Z6789 u68 68),Z2850,Z2850⟩,⟨Z4006,(R Z7483 u111 111),Z4006,Z4006⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4274 u26 26) u42 42),(R (R Z7579 u83 83) u88 88),(R u65 Z23 65)⟩,⟨Z802,(R (R Z5389 u26 26) u107 107),Z802,Z802⟩,⟨Z1920,(R Z5964 u68 68),Z1920,Z1920⟩,⟨Z2888,(R (R (R Z6815 u68 68) u83 83) u111 111),Z2888,Z2888⟩⟩,⟨⟨Z295,(R Z4722 u60 60),(R Z7812 u111 111),Z295⟩,⟨(R u7 Z1141 7),(R Z5501 u60 60),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2074,Z6200,Z2074,Z2074⟩,⟨(R u126 Z3306 126),(R Z6943 u111 111),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z481,Z4930,Z481,Z481⟩,⟨Z1485,Z5637,Z1485,Z1485⟩,⟨Z2413,Z6460,Z2413,Z2413⟩,⟨Z3517,Z7153,Z3517,Z3517⟩⟩,⟨⟨Z638,(R (R Z5279 u50 50) u107 107),Z638,Z638⟩,⟨Z1750,(R (R Z5796 u50 50) u107 107),Z1750,Z1750⟩,⟨(R u116 (R u84 Z2710 84) 116),(R Z6724 u68 68),(R u116 (R u84 Z2710 84) 116),(R u116 (R u84 Z2710 84) 116)⟩,⟨Z3761,(R Z7313 u82 82),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4408,(R (R Z7627 u83 83) u111 111),(R u1 Z39 1)⟩,⟨(R (R Z885 u20 20) u26 26),(R (R Z5407 u26 26) u50 50),(R (R Z885 u20 20) u26 26),(R (R Z885 u20 20) u26 26)⟩,⟨Z1957,(R Z6012 u68 68),Z1957,Z1957⟩,⟨(R u121 Z2959 121),(R Z6851 u68 68),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u71 Z322 71),Z4800,(R Z7850 u111 111),(R u71 Z322 71)⟩,⟨(R Z1205 u20 20),Z5531,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2171,Z6264,Z2171,Z2171⟩,⟨Z3352,Z7012,Z3352,Z3352⟩⟩,⟨⟨Z512,Z4990,Z512,Z512⟩,⟨Z1581,Z5658,Z1581,Z1581⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z6516 u88 88),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3594,(R (R Z7204 u82 82) u88 88),Z3594,Z3594⟩⟩,⟨⟨Z680,(R Z5305 u60 60),Z680,Z680⟩,⟨Z1771,Z5828,Z1771,Z1771⟩,⟨Z2766,(R Z6749 u68 68),Z2766,Z2766⟩,⟨Z3827,(R Z7403 u82 82),Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4534,(R Z7707 u88 88),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1046,Z5426,Z1046,Z1046⟩,⟨(R u7 Z1990 7),(R (R u58 Z6057 58) u88 88),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u116 (R u92 Z3117 92) 116),(R (R Z6871 u68 68) u111 111),(R u116 (R u92 Z3117 92) 116),(R u116 (R u92 Z3117 92) 116)⟩⟩,⟨⟨(R u7 Z339 7),Z4842,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1358,Z5578,Z1358,Z1358⟩,⟨Z2251,Z6320,Z2251,Z2251⟩,⟨Z3412,(R Z7042 u88 88),Z3412,Z3412⟩⟩,⟨⟨Z555,Z5048,Z555,Z555⟩,⟨Z1604,(R (R Z5711 u42 42) u50 50),Z1604,Z1604⟩,⟨(R u121 Z2548 121),(R u58 Z6609 58),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3647,(R Z7241 u88 88),Z3647,Z3647⟩⟩,⟨⟨(R u7 Z722 7),(R Z5340 u26 26),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1825,(R Z5856 u50 50),Z1825,Z1825⟩,⟨Z2825,(R Z6772 u68 68),Z2825,Z2825⟩,⟨Z3886,Z7463,Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4648,Z7777,(R u71 (R u65 Z233 65) 71)⟩,⟨Z1077,(R Z5462 u60 60),Z1077,Z1077⟩,⟨Z2041,Z6124,Z2041,Z2041⟩,⟨Z3246,Z6910,Z3246,Z3246⟩⟩,⟨⟨(R u65 Z421 65),(R Z4881 u60 60),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u92 (R u84 Z1434 84) 92),(R Z5606 u60 60),(R u92 (R u84 Z1434 84) 92),(R u92 (R u84 Z1434 84) 92)⟩,⟨Z2294,(R Z6384 u82 82),Z2294,Z2294⟩,⟨Z3455,(R Z7079 u111 111),Z3455,Z3455⟩⟩,⟨⟨(R u92 Z588 92),Z5222,(R u92 Z588 92),(R u92 Z588 92)⟩,⟨(R u65 Z1689 65),(R (R Z5754 u42 42) u107 107),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2665 u83 83),(R u58 Z6673 58),(R Z2665 u83 83),(R Z2665 u83 83)⟩,⟨Z3719,Z7272,Z3719,Z3719⟩⟩,⟨⟨Z774,(R (R Z5361 u26 26) u60 60),Z774,Z774⟩,⟨(R Z1866 u68 68),(R (R u58 Z5874 58) u68 68),(R Z1866 u68 68),(R Z1866 u68 68)⟩,⟨Z2856,(R (R Z6794 u68 68) u82 82),Z2856,Z2856⟩,⟨Z4030,(R Z7508 u82 82),Z4030,Z4030⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35457 ok35457)
