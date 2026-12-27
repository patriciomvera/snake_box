import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s33940 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3293463) (lf 57349) (lf 57349)) (node (lf 10671579287) (lf 868363) (lf 10671579287) (lf 10671579287)) (node (lf 1581121) (lf 8412697194487219961932) (lf 1581121) (lf 1581121)) (node (lf 999920078253867162) (lf 91268592222216) (lf 999920078253867162) (lf 999920078253867162))) (node (node (lf 9740205143287027277830) (lf 3211601) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 15369281669) (lf 136349643374616) (lf 15369281669) (lf 15369281669)) (node (lf 8412670172895966150788) (lf 9150593986731289870426) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7181459523) (lf 91269397528596) (lf 7181459523) (lf 7181459523))) (node (node (lf 14026940557) (lf 100064618266635) (lf 14026940557) (lf 14026940557)) (node (lf 97318390292645) (lf 900818889976905780) (lf 97318390292645) (lf 97318390292645)) (node (lf 120410282221763) (lf 1103472078591655956) (lf 120410282221763) (lf 120410282221763)) (node (lf 15638241481) (lf 114360215797796) (lf 15638241481) (lf 15638241481))) (node (node (lf 7895918115861830975622) (lf 954873081225707592) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1098977826827436180) (lf 8412634137495366893632) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1008921229322190992) (lf 1103489672657010736) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 16577781975) (lf 114361960628286) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 1335429) (lf 3162407) (lf 1335429) (lf 1335429)) (node (lf 12953329823) (lf 7896026202248525037592) (lf 12953329823) (lf 12953329823)) (node (lf 869299194036617376) (lf 13691240524) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 69825498701911) (lf 8191237149027105013768) (lf 69825498701911) (lf 69825498701911))) (node (node (lf 1155085) (lf 3440987) (lf 1155085) (lf 1155085)) (node (lf 12282290339) (lf 900814490588217388) (lf 12282290339) (lf 12282290339)) (node (lf 127007083520195) (lf 15033253984) (lf 127007083520195) (lf 127007083520195)) (node (lf 125909316706469) (lf 91269531746326) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 12013707411) (lf 10201653272) (lf 12013707411) (lf 12013707411)) (node (lf 11879702699) (lf 1008905281033994292) (lf 11879702699) (lf 11879702699)) (node (lf 121510062301381) (lf 1103490770423824406) (lf 121510062301381) (lf 121510062301381)) (node (lf 61030076833839) (lf 7453376409769309945894) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 88520954929289) (lf 13690830859) (lf 88520954929289) (lf 88520954929289)) (node (lf 100617327796375) (lf 981890278997311552) (lf 100617327796375) (lf 100617327796375)) (node (lf 14698602707) (lf 1103496270666399806) (lf 14698602707) (lf 14698602707)) (node (lf 1121531563521933496) (lf 111063962566726) (lf 1121531563521933496) (lf 1121531563521933496)))) (node (node (node (lf 4630585349) (lf 3473717) (lf 4630585349) (lf 4630585349)) (node (lf 2617548835) (lf 9150485864056349065240) (lf 2617548835) (lf 2617548835)) (node (lf 14161633475) (lf 125358553464916) (lf 14161633475) (lf 14161633475)) (node (lf 122610245099727) (lf 82472767504396) (lf 122610245099727) (lf 122610245099727))) (node (node (lf 385055) (lf 3309929) (lf 385055) (lf 385055)) (node (lf 12416589989) (lf 8043744281021662281772) (lf 12416589989) (lf 12416589989)) (node (lf 57729796874311) (lf 1117019159881777254) (lf 57729796874311) (lf 57729796874311)) (node (lf 108203214755541699262988326) (lf 130851950936086) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 14295408787) (lf 1008905281637974068) (lf 14295408787) (lf 14295408787)) (node (lf 1369129474381430800) (lf 900819989488533558) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 7449731143) (lf 1103503965234642976) (lf 7449731143) (lf 7449731143)) (node (lf 811059) (lf 108863462883376) (lf 811059) (lf 811059))) (node (node (lf 1302683) (lf 14362402902) (lf 1302683) (lf 1302683)) (node (lf 16711622839) (lf 12885934144) (lf 16711622839) (lf 16711622839)) (node (lf 1098999269653364884) (lf 16443375696) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 3195139) (lf 127558247841886) (lf 3195139) (lf 3195139)))) (node (node (node (lf 7231862348606289805445) (lf 3522881) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 29140078338053) (lf 8486484142194890063896) (lf 29140078338053) (lf 29140078338053)) (node (lf 125907840311491) (lf 9150566962934502342742) (lf 125907840311491) (lf 125907840311491)) (node (lf 141302345490641) (lf 1071957875780075532) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 1695919) (lf 3424633) (lf 1695919) (lf 1695919)) (node (lf 1400875) (lf 11543756844) (lf 1400875) (lf 1400875)) (node (lf 128107132035269) (lf 1103503963624030216) (lf 128107132035269) (lf 128107132035269)) (node (lf 1908841) (lf 936849888300892192) (lf 1908841) (lf 1908841))) (node (node (lf 30238650343447) (lf 1026920779659116598) (lf 30238650343447) (lf 30238650343447)) (node (lf 12148170899) (lf 123157516910646) (lf 12148170899) (lf 12148170899)) (node (lf 44535388905489) (lf 134702523793446) (lf 44535388905489) (lf 44535388905489)) (node (lf 2007253) (lf 1071965575314260038) (lf 2007253) (lf 2007253))) (node (node (lf 120956615032972) (lf 123154363039840) (lf 120956615032972) (lf 120956615032972)) (node (lf 12752076954) (lf 9150611991234194735176) (lf 12752076954) (lf 12752076954)) (node (lf 999917328870719638) (lf 6493929528659879837704) (lf 999917328870719638) (lf 999917328870719638)) (lf 3326217)))) (node (node (node (node (lf 548869) (lf 3522841) (lf 548869) (lf 548869)) (node (lf 14966579351) (lf 16644104312) (lf 14966579351) (lf 14966579351)) (node (lf 1441187619047604256) (lf 1008918473831350348) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 14832853205) (lf 891813890416492552) (lf 14832853205) (lf 14832853205))) (node (node (lf 13490069641) (lf 3391829) (lf 13490069641) (lf 13490069641)) (node (lf 125906229436549) (lf 98967589650476) (lf 125906229436549) (lf 125906229436549)) (node (lf 56629748359235) (lf 1026940570264436826) (lf 56629748359235) (lf 56629748359235)) (node (lf 15369789603) (lf 107762072190996) (lf 15369789603) (lf 15369789603))) (node (node (lf 11879587985) (lf 1105931) (lf 11879587985) (lf 11879587985)) (node (lf 96768634470540) (lf 116560312827956) (lf 96768634470540) (lf 96768634470540)) (node (lf 981897982156300426) (lf 1103486372243030036) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 7181459531) (lf 891813892429758502) (lf 7181459531) (lf 7181459531))) (node (node (lf 1253401) (lf 13422878792) (lf 1253401) (lf 1253401)) (node (lf 34638307581975) (lf 8265096213702441074752) (lf 34638307581975) (lf 34638307581975)) (node (lf 5839167571) (lf 1103503966308384816) (lf 5839167571) (lf 5839167571)) (node (lf 2039929) (lf 8781695118660283990078) (lf 2039929) (lf 2039929)))) (node (node (node (lf 1335431) (lf 3309863) (lf 1335431) (lf 1335431)) (node (lf 123708011454623) (lf 819738703521300504) (lf 123708011454623) (lf 123708011454623)) (node (lf 1153027619828400288) (lf 117661971955796) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 52232909938767) (lf 8560181037701221892104) (lf 52232909938767) (lf 52232909938767))) (node (node (lf 9887797121270329483274) (lf 3342687) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 15503646887) (lf 8412634126500250615852) (lf 15503646887) (lf 15503646887)) (node (lf 118211393151171) (lf 1117015861346893920) (lf 118211393151171) (lf 118211393151171)) (node (lf 9003056068993060733092) (lf 936849887629803542) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 14161207443) (lf 954857688062918700) (lf 14161207443) (lf 14161207443)) (node (lf 11745452199) (lf 126455917625396) (lf 11745452199) (lf 11745452199)) (node (lf 990906280989769868) (lf 1103503964563554326) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 69826438291503) (lf 114360350015526) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 101715631349909) (lf 981901276059746388) (lf 101715631349909) (lf 101715631349909)) (node (lf 9076653869361651925142) (lf 8486511185782886891584) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14698569875) (lf 1103490773510832196) (lf 14698569875) (lf 14698569875)) (node (lf 2007261) (lf 8560226107782356140102) (lf 2007261) (lf 2007261)))) (node (node (node (lf 4630814725) (lf 3408183) (lf 4630814725) (lf 4630814725)) (node (lf 11208532131) (lf 112160387203096) (lf 11208532131) (lf 11208532131)) (node (lf 46734143692867) (lf 9150621005030519259220) (lf 46734143692867) (lf 46734143692867)) (node (lf 1008928926708973726) (lf 7305604284502109274124) (lf 1008928926708973726) (lf 1008928926708973726))) (node (node (lf 1187975) (lf 3244399) (lf 1187975) (lf 1187975)) (node (lf 15637880997) (lf 119858310889516) (lf 15637880997) (lf 15637880997)) (node (lf 44535120437257) (lf 1103458883646619656) (lf 44535120437257) (lf 44535120437257)) (node (lf 135805324288199) (lf 12349292570) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 14295441557) (lf 1026919677798285323) (lf 14295441557) (lf 14295441557)) (node (lf 12953460909) (lf 8043735279319965663286) (lf 12953460909) (lf 12953460909)) (node (lf 14966989007) (lf 1103478676735262756) (lf 14966989007) (lf 14966989007)) (node (lf 2007267) (lf 891817192172601406) (lf 2007267) (lf 2007267))) (node (node (lf 1794203) (lf 117656200593419) (lf 1794203) (lf 1794203)) (node (lf 12416622745) (lf 9150503904843137646664) (lf 12416622745) (lf 12416622745)) (node (lf 1761367) (lf 16443490398) (lf 1761367) (lf 1761367)) (lf 3326211))) (node (node (node (lf 319495) (lf 3342661) (lf 319495) (lf 319495)) (node (lf 10773348927598900822020) (lf 981868290106933272) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 112713432342661) (lf 8486529212276024311894) (lf 112713432342661) (lf 112713432342661)) (node (lf 141302345375905) (lf 8191264172823892541452) (lf 141302345375905) (lf 141302345375905))) (node (node (lf 3288473613) (lf 3539321) (lf 3288473613) (lf 3288473613)) (node (lf 11611234467) (lf 7822284277342989189172) (lf 11611234467) (lf 11611234467)) (node (lf 1044949476249747652) (lf 1103473177566429196) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 66527500738633) (lf 104464342564896) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 84022336846697872777953286) (lf 12214951990) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1466531) (lf 9150611981338590085174) (lf 1466531) (lf 1466531)) (node (lf 12396644407632502292496) (lf 1103492970520854566) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 8121147495) (lf 999913478834339920) (lf 8121147495) (lf 8121147495))) (node (node (lf 2214846487) (lf 15301927012) (lf 2214846487) (lf 2214846487)) (node (lf 69823350956087) (lf 13422641224) (lf 69823350956087) (lf 69823350956087)) (node (lf 9076798001593970114710) (lf 8559964864919107715080) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3162383)))) (node (node (node (node (lf 548875) (lf 3293467) (lf 548875) (lf 548875)) (node (lf 53330676293663) (lf 136348502573176) (lf 53330676293663) (lf 53330676293663)) (node (lf 141300197744825) (lf 9150611993433217990732) (lf 141300197744825) (lf 141300197744825)) (node (lf 15101305037) (lf 999900281473581064) (lf 15101305037) (lf 15101305037))) (node (node (lf 106507) (lf 3539285) (lf 106507) (lf 106507)) (node (lf 56628540137507) (lf 100067101294636) (lf 56628540137507) (lf 56628540137507)) (node (lf 56630687883331) (lf 14630764634) (lf 56630687883331) (lf 56630687883331)) (node (lf 1876069) (lf 127553281785876) (lf 1876069) (lf 1876069))) (node (node (lf 1204243) (lf 900803497418096664) (lf 1204243) (lf 1204243)) (node (lf 3288719399) (lf 9150548929844295155764) (lf 3288719399) (lf 3288719399)) (node (lf 5436448843) (lf 16442884116) (lf 5436448843) (lf 5436448843)) (node (lf 876621) (lf 1044936279760633894) (lf 876621) (lf 876621))) (node (node (lf 18143619751945) (lf 963882479503720524) (lf 18143619751945) (lf 18143619751945)) (node (lf 11437512784544503578646) (lf 954868682575216704) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 6107619411) (lf 134703329247300) (lf 6107619411) (lf 6107619411)) (node (lf 25233924200) (lf 7674755369545411149892) (lf 25233924200) (lf 25233924200)))) (node (node (node (lf 1597579) (lf 3178801) (lf 1597579) (lf 1597579)) (node (lf 12953329809) (lf 8265006119719660945432) (lf 12953329809) (lf 12953329809)) (node (lf 5033746499) (lf 981901274113589332) (lf 5033746499) (lf 5033746499)) (node (lf 69825364418591) (lf 8191291192222633558024) (lf 69825364418591) (lf 69825364418591))) (node (node (lf 112711552868493) (lf 3490145) (lf 112711552868493) (lf 112711552868493)) (node (lf 11208532105) (lf 918828890439909420) (lf 11208532105) (lf 11208532105)) (node (lf 8486430125394151096454) (lf 15301689444) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 61029942616135) (lf 104463671476246) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 29138736029715) (lf 1116987274648551468) (lf 29138736029715) (lf 29138736029715)) (node (lf 16040452263) (lf 1116991671688314932) (lf 16040452263) (lf 16040452263)) (node (lf 5436465227) (lf 1103472079396962336) (lf 5436465227) (lf 5436465227)) (node (lf 16040902830) (lf 12349423658) (lf 16040902830) (lf 16040902830))) (node (node (lf 720660063086346376) (lf 1117009264881107028) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 106115288719541) (lf 125357211287616) (lf 106115288719541) (lf 106115288719541)) (node (lf 186922681647172) (lf 1103496271203270726) (lf 186922681647172) (lf 186922681647172)) (node (lf 1720444884563640382) (lf 8560226109981379395658) (lf 1720444884563640382) (lf 1720444884563640382)))) (node (node (node (lf 11074084997) (lf 3244351) (lf 11074084997) (lf 11074084997)) (node (lf 11476983971) (lf 8043744270026546003992) (lf 11476983971) (lf 11476983971)) (node (lf 55531042086981) (lf 116556689129556) (lf 55531042086981) (lf 55531042086981)) (node (lf 1843297) (lf 87970325725196) (lf 1843297) (lf 1843297))) (node (node (lf 1302667) (lf 3482023) (lf 1302667) (lf 1302667)) (node (lf 15637815433) (lf 1026915280154820652) (lf 15637815433) (lf 15637815433)) (node (lf 12101532526851584983048) (lf 1103478674856214536) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 131407143297191) (lf 8560226083593100328986) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 12147925125) (lf 1116991672695062580) (lf 12147925125) (lf 12147925125)) (node (lf 864788446912544912) (lf 8043744286519220420662) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 16040714443) (lf 1103490771363348516) (lf 16040714443) (lf 16040714443)) (node (lf 2023635) (lf 936856486981271620) (lf 2023635) (lf 2023635))) (node (node (lf 10805797005) (lf 14630469643) (lf 10805797005) (lf 10805797005)) (node (lf 136902151184537) (lf 8486466154184659615816) (lf 136902151184537) (lf 136902151184537)) (node (lf 65426780905495) (lf 1103512765488545886) (lf 65426780905495) (lf 65426780905495)) (lf 3514795))) (node (node (node (lf 1368199) (lf 3260743) (lf 1368199) (lf 1368199)) (node (lf 99517413499043) (lf 8486529178191163850776) (lf 99517413499043) (lf 99517413499043)) (node (lf 125908377247941) (lf 126458199326806) (lf 125908377247941) (lf 125908377247941)) (node (lf 9445746397716005126304) (lf 127552744914956) (lf 9445746397716005126304) (lf 9445746397716005126304))) (node (node (lf 5435957257) (lf 3359103) (lf 5435957257) (lf 5435957257)) (node (lf 26941055131685) (lf 8412580087702768582708) (lf 26941055131685) (lf 26941055131685)) (node (lf 1044949476249747592) (lf 1103486371706159116) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 136904835916005) (lf 114359947362336) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 100615582834835) (lf 963875882433953856) (lf 100615582834835) (lf 100615582834835)) (node (lf 169328347856916) (lf 12214681654) (lf 169328347856916) (lf 169328347856916)) (node (lf 123709085573321) (lf 1103509463195516966) (lf 123709085573321) (lf 123709085573321)) (node (lf 8523800663) (lf 15973417070) (lf 8523800663) (lf 8523800663))) (node (node (lf 4228112411) (lf 125352782102535) (lf 4228112411) (lf 4228112411)) (node (lf 12953575607) (lf 8412670172889455689804) (lf 12953575607) (lf 12953575607)) (node (lf 1558297154224275482) (lf 84671522357256) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3293455)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178789) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10625612834976808763408) (lf 9150359763266782461976) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 106115288670369) (lf 13691076684) (lf 106115288670369) (lf 106115288670369)) (node (lf 1810637) (lf 7305793433487435923464) (lf 1810637) (lf 1810637))) (node (node (lf 1155211) (lf 3490135) (lf 1155211) (lf 1155211)) (node (lf 10847144912192639614982) (lf 864785694911365164) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 98531217821735768226848774) (lf 1026943868799320160) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 57731139018789) (lf 87970996813846) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 3422740499) (lf 981868290710913048) (lf 3422740499) (lf 3422740499)) (node (lf 4228243499) (lf 981883683269722164) (lf 4228243499) (lf 4228243499)) (node (lf 44535388872717) (lf 1103473178237517846) (lf 44535388872717) (lf 44535388872717)) (node (lf 630829) (lf 8191210143922015158310) (lf 630829) (lf 630829))) (node (node (lf 1261025489527668744) (lf 1026932874555457612) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 105015777091751) (lf 963875880487796800) (lf 105015777091751) (lf 105015777091751)) (node (lf 14430150867) (lf 2007224) (lf 14430150867) (lf 14430150867)) (node (lf 141303956185273) (lf 8560226106682844512324) (lf 141303956185273) (lf 141303956185273)))) (node (node (node (lf 7158066364012550996100) (lf 3309873) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 123705863905425) (lf 105563317338136) (lf 123705863905425) (lf 123705863905425)) (node (lf 15235326147) (lf 1008922871877861460) (lf 15235326147) (lf 15235326147)) (node (lf 123710025195727) (lf 130851011411976) (lf 123710025195727) (lf 123710025195727))) (node (node (lf 13758734477) (lf 3457381) (lf 13758734477) (lf 13758734477)) (node (lf 15637815463) (lf 954857686116761644) (lf 15637815463) (lf 15637815463)) (node (lf 1646665) (lf 1117018060370149476) (lf 1646665) (lf 1646665)) (node (lf 56631493189671) (lf 8191246163922941165590) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 10268876947) (lf 900818890580885556) (lf 10268876947) (lf 10268876947)) (node (lf 35737416622125) (lf 864791191127326774) (lf 35737416622125) (lf 35737416622125)) (node (lf 5302214727) (lf 1103486373048336416) (lf 5302214727) (lf 5302214727)) (node (lf 974947) (lf 1044936280431722544) (lf 974947) (lf 974947))) (node (node (lf 828750302635262088) (lf 1008923973335646294) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 12953526455) (lf 126456722931776) (lf 12953526455) (lf 12953526455)) (node (lf 186922681532436) (lf 1103512763877933126) (lf 186922681532436) (lf 186922681532436)) (node (lf 17248821441) (lf 122059750096976) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 13221601413) (lf 3375425) (lf 13221601413) (lf 13221601413)) (node (lf 15235113123) (lf 9150548914451132366872) (lf 15235113123) (lf 15235113123)) (node (lf 112713432342723) (lf 8265123247394833252438) (lf 112713432342723) (lf 112713432342723)) (node (lf 1585320401457250336) (lf 8560054939110678544396) (lf 1585320401457250336) (lf 1585320401457250336))) (node (node (lf 1433735) (lf 3506547) (lf 1433735) (lf 1433735)) (node (lf 1044931881714614408) (lf 11543593004) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 110514274869385) (lf 1103490769484300296) (lf 110514274869385) (lf 110514274869385)) (node (lf 8781695141208057757862) (lf 8191102054232423186464) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 7822230218758660702340) (lf 954863185621057590) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 3557187603) (lf 8265123229802647207990) (lf 3557187603) (lf 3557187603)) (node (lf 8781650092566125297862) (lf 1103509463061299236) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1728691) (lf 909835988728627270) (lf 1728691) (lf 1728691))) (node (node (lf 14832279693) (lf 123154362876000) (lf 14832279693) (lf 14832279693)) (node (lf 12819194011) (lf 9150593976835685220424) (lf 12819194011) (lf 12819194011)) (node (lf 12618104422856248573974) (lf 81372987424776) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 3211529))) (node (node (node (lf 9739988966106397196292) (lf 3457353) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 11611185285) (lf 126454038577176) (lf 11611185285) (lf 11611185285)) (node (lf 8412670172896167502018) (lf 1117010363788755030) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 6913040483) (lf 828750302298767380) (lf 6913040483) (lf 6913040483))) (node (node (lf 82209907429036952849055752) (lf 3473791) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 26941055082509) (lf 8412616116499787612212) (lf 26941055082509) (lf 26941055082509)) (node (lf 99739700883462732043010058) (lf 16442818572) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16712016103) (lf 8560081973902582349860) (lf 16712016103) (lf 16712016103))) (node (node (lf 118209782161559) (lf 12886007872) (lf 118209782161559) (lf 118209782161559)) (node (lf 101716973625493) (lf 8486403099391829803072) (lf 101716973625493) (lf 101716973625493)) (node (lf 123709085524113) (lf 16443064362) (lf 123709085524113) (lf 123709085524113)) (node (lf 7986667575) (lf 108864402407486) (lf 7986667575) (lf 7986667575))) (node (node (lf 10805829787) (lf 1117019160485757030) (lf 10805829787) (lf 10805829787)) (node (lf 106115691372703) (lf 8043744298613848326220) (lf 106115691372703) (lf 106115691372703)) (node (lf 122610245066955) (lf 8191075019440519381000) (lf 122610245066955) (lf 122610245066955)) (lf 3162391))))) (node (node (node (node (node (lf 90117) (lf 3326231) (lf 90117) (lf 90117)) (node (lf 12819095707) (lf 1138794) (lf 12819095707) (lf 12819095707)) (node (lf 35738356162593) (lf 981896876067078220) (lf 35738356162593) (lf 35738356162593)) (node (lf 999920078253801626) (lf 96766150443016) (lf 999920078253801626) (lf 999920078253801626))) (node (node (lf 10268778629) (lf 3244369) (lf 10268778629) (lf 10268778629)) (node (lf 99517413499013) (lf 10201579544) (lf 99517413499013) (lf 99517413499013)) (node (lf 8412670172896167501956) (lf 1008926171754922074) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 7181459491) (lf 96766955749396) (lf 7181459491) (lf 7181459491))) (node (node (lf 10805715081) (lf 105562176487435) (lf 10805715081) (lf 10805715081)) (node (lf 97318390292621) (lf 8412634130898297126964) (lf 97318390292621) (lf 97318390292621)) (node (lf 120410416439491) (lf 1103473178103300116) (lf 120410416439491) (lf 120410416439491)) (node (lf 16712016073) (lf 122056797306916) (lf 16712016073) (lf 16712016073))) (node (node (lf 7896026202252887867526) (lf 963880280480464968) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1098979476296204436) (lf 112163071557696) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 1008921229322158224) (lf 1103490772168654896) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 16577781943) (lf 122058542137406) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 1597573) (lf 3211559) (lf 1597573) (lf 1597573)) (node (lf 15100813471) (lf 8264961083723387158552) (lf 15100813471) (lf 15100813471)) (node (lf 1153027620231119024) (lf 8043744303011894837332) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 53332690001951) (lf 8560172030501967134728) (lf 53332690001951) (lf 53332690001951))) (node (node (lf 9887652990688889487364) (lf 3490139) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 15503515811) (lf 109962706092076) (lf 15503515811) (lf 15503515811)) (node (lf 118211393167559) (lf 1117015860944126048) (lf 118211393167559) (lf 118211393167559)) (node (lf 128108474179749) (lf 96767089967126) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 14161191059) (lf 1116976279532273688) (lf 14161191059) (lf 14161191059)) (node (lf 11879702695) (lf 8486529193584326639668) (lf 11879702695) (lf 11879702695)) (node (lf 114912724033677) (lf 1103492969447112726) (lf 114912724033677) (lf 114912724033677)) (node (lf 69826438324303) (lf 108862791794726) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 101715631349911) (lf 13691347020) (lf 101715631349911) (lf 101715631349911)) (node (lf 105015642742935) (lf 119859653066816) (lf 105015642742935) (lf 105015642742935)) (node (lf 14430134467) (lf 16443228222) (lf 14430134467) (lf 14430134467)) (node (lf 1153058410180968632) (lf 8560199086184591867974) (lf 1153058410180968632) (lf 1153058410180968632)))) (node (node (node (lf 2483134469) (lf 3506485) (lf 2483134469) (lf 2483134469)) (node (lf 2885984291) (lf 900803496814116888) (lf 2885984291) (lf 2885984291)) (node (lf 15235375299) (lf 9150611997831264501844) (lf 15235375299) (lf 15235375299)) (node (lf 122610245099679) (lf 6272586616372495335436) (lf 122610245099679) (lf 122610245099679))) (node (node (lf 647215) (lf 3342697) (lf 647215) (lf 647215)) (node (lf 11879620745) (lf 8412679162496524402732) (lf 11879620745) (lf 11879620745)) (node (lf 44535120453641) (lf 16643981418) (lf 44535120453641) (lf 44535120453641)) (node (lf 135805726957799) (lf 882806692369694746) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 117110136283283) (lf 1008905281906409524) (lf 117110136283283) (lf 117110136283283)) (node (lf 1369129474381414416) (lf 8412634131997808754742) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 7449862223) (lf 1103509462792863776) (lf 7449862223) (lf 7449862223)) (node (lf 679987) (lf 114361021104176) (lf 679987) (lf 679987))) (node (node (lf 14698143899) (lf 14362001419) (lf 14698143899) (lf 14698143899)) (node (lf 136901614297241) (lf 1116998269160849472) (lf 136901614297241) (lf 136901614297241)) (node (lf 1098995421161226388) (lf 1103503968455868496) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3227907) (lf 130856782774366) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1105927) (lf 3547567) (lf 1105927) (lf 1105927)) (node (lf 55528894341157) (lf 981868288764755992) (lf 55528894341157) (lf 55528894341157)) (node (lf 125908377182403) (lf 8412724221582542372950) (lf 125908377182403) (lf 125908377182403)) (node (lf 123710025113761) (lf 7453340366678639755276) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 7600842271574581133446) (lf 3449251) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 10994466657705893576714) (lf 100067638165556) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 114912455598217) (lf 1103509461182251016) (lf 114912455598217) (lf 114912455598217)) (node (lf 66527500755045) (lf 12349341728) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 47830836387863) (lf 1035927978913873974) (lf 47830836387863) (lf 47830836387863)) (node (lf 1499315) (lf 8486529194683838267446) (lf 1499315) (lf 1499315)) (node (lf 53331750363153) (lf 1103486373450989606) (lf 53331750363153) (lf 53331750363153)) (node (lf 2007221) (lf 936859785516154954) (lf 2007221) (lf 2007221))) (node (node (lf 120957017686156) (lf 1035953265466703879) (lf 120957017686156) (lf 120957017686156)) (node (lf 11946770586) (lf 1026930674659786824) (lf 11946770586) (lf 11946770586)) (node (lf 1108007568553951382) (lf 828744803935240200) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3178765)))) (node (node (node (node (lf 286727) (lf 3162395) (lf 286727) (lf 286727)) (node (lf 14966841503) (lf 16643981323) (lf 14966841503) (lf 14966841503)) (node (lf 175926222913568) (lf 123158993305676) (lf 175926222913568) (lf 175926222913568)) (node (lf 14832853197) (lf 909828288926007304) (lf 14832853197) (lf 14832853197))) (node (node (lf 13490135177) (lf 3424597) (lf 13490135177) (lf 13490135177)) (node (lf 8412526040113556504708) (lf 9150395803058917769260) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 47834058006599) (lf 126458467762266) (lf 47834058006599) (lf 47834058006599)) (node (lf 15504007363) (lf 108861583835156) (lf 15504007363) (lf 15504007363))) (node (node (lf 14027071633) (lf 136348502523915) (lf 14027071633) (lf 14027071633)) (node (lf 95119165653132) (lf 8043744285419708792884) (lf 95119165653132) (lf 95119165653132)) (node (lf 981896882577490058) (lf 1103489670777962516) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 61030076604459) (lf 936849888703545382) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 18143619768341) (lf 13422911560) (lf 18143619768341) (lf 18143619768341)) (node (lf 65424633159703) (lf 8412670166292385923136) (lf 65424633159703) (lf 65424633159703)) (node (lf 6107603027) (lf 1103509463866605616) (lf 6107603027) (lf 6107603027)) (node (lf 206716307161192) (lf 7674737355146901635140) (lf 206716307161192) (lf 206716307161192)))) (node (node (node (lf 1597575) (lf 3326247) (lf 1597575) (lf 1597575)) (node (lf 10805780625) (lf 7379562404179991855128) (lf 10805780625) (lf 10805780625)) (node (lf 1597507) (lf 9150548947436481200212) (lf 1597507) (lf 1597507)) (node (lf 69825364451415) (lf 7674755336560062316552) (lf 69825364451415) (lf 69825364451415))) (node (node (lf 9887797121270128132100) (lf 3375457) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 8486322024707295297670) (lf 918828889097732140) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 127008023044291) (lf 1035953265735155812) (lf 127008023044291) (lf 127008023044291)) (node (lf 1099004218327990436) (lf 12349259798) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 14161240211) (lf 11543830572) (lf 14161240211) (lf 14161240211)) (node (lf 12819226795) (lf 9150620987438333214772) (lf 12819226795) (lf 12819226795)) (node (lf 990904631520952460) (lf 1103509462121775126) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 13503516619794991923246) (lf 122056931524646) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 101715094446217) (lf 1026937272333533268) (lf 101715094446217) (lf 101715094446217)) (node (lf 9076626847213796245654) (lf 123158187999296) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 8043744303020015894674) (lf 1103496271069052996) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 17181868252) (lf 122059079008326) (lf 17181868252) (lf 17181868252)))) (node (node (node (lf 78582687194285503361908741) (lf 3424567) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 11476967587) (lf 8043735262827291246616) (lf 11476967587) (lf 11476967587)) (node (lf 46734412161093) (lf 1035944470984310868) (lf 46734412161093) (lf 46734412161093)) (node (lf 1008928926708908190) (lf 7453178237092054122508) (lf 1008928926708908190) (lf 1008928926708908190))) (node (node (lf 1302673) (lf 3285391) (lf 1302673) (lf 1302673)) (node (lf 15637717129) (lf 1008900881645305900) (lf 15637717129) (lf 15637717129)) (node (lf 57729259970569) (lf 1103464381204840456) (lf 57729259970569) (lf 57729259970569)) (node (lf 135805324288167) (lf 7674728324857902694426) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 99516071190661) (lf 12080021511) (lf 99516071190661) (lf 99516071190661)) (node (lf 11879686289) (lf 954863183674900534) (lf 11879686289) (lf 11879686289)) (node (lf 16040730831) (lf 134702523777060) (lf 16040730831) (lf 16040730831)) (node (lf 2007251) (lf 12752191550) (lf 2007251) (lf 2007251))) (node (node (lf 14698143899) (lf 1008926169741606919) (lf 14698143899) (lf 14698143899)) (node (lf 16711622837) (lf 116561655005256) (lf 16711622837) (lf 16711622837)) (node (lf 52232641470487) (lf 16443572328) (lf 52232641470487) (lf 52232641470487)) (lf 3350935))) (node (node (node (lf 581639) (lf 3162439) (lf 581639) (lf 581639)) (node (lf 11611185315) (lf 8486511163792654336024) (lf 11611185315) (lf 11611185315)) (node (lf 125908377215173) (lf 1026938369899003990) (lf 125908377215173) (lf 125908377215173)) (node (lf 1153045214564942032) (lf 8781559983183671934988) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 5435957261) (lf 3187075) (lf 5435957261) (lf 5435957261)) (node (lf 11745452195) (lf 7896071253637961613364) (lf 11745452195) (lf 11745452195)) (node (lf 936859236700815496) (lf 1103475376589717516) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 1621353597059760200) (lf 107762877497376) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 84023517438318590189256710) (lf 1116992772206690358) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1466515) (lf 1026920779055136822) (lf 1466515) (lf 1466515)) (node (lf 12396644407632502259728) (lf 1103496269055787046) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 8121147479) (lf 1044949475108126800) (lf 8121147479) (lf 8121147479))) (node (node (lf 4228128799) (lf 15301640203) (lf 4228128799) (lf 4228128799)) (node (lf 69823350956079) (lf 136352864600136) (lf 69823350956079) (lf 69823350956079)) (node (lf 1794139) (lf 828747002958528520) (lf 1794139) (lf 1794139)) (lf 3211535)))) (node (node (node (node (lf 286739) (lf 3178785) (lf 286739) (lf 286739)) (node (lf 35736342700049) (lf 7895981166252251250712) (lf 35736342700049) (lf 35736342700049)) (node (lf 106115691323553) (lf 1026932873683042380) (lf 106115691323553) (lf 106115691323553)) (node (lf 1843421) (lf 1044936277747367944) (lf 1843421) (lf 1843421))) (node (node (lf 221195) (lf 3359063) (lf 221195) (lf 221195)) (node (lf 56628540203047) (lf 7896071249239915102252) (lf 56628540203047) (lf 56628540203047)) (node (lf 56630687948871) (lf 1117012562812010586) (lf 56630687948871) (lf 56630687948871)) (node (lf 6778806309) (lf 130851816718356) (lf 6778806309) (lf 6778806309))) (node (node (lf 1543675923) (lf 954846692946640920) (lf 1543675923) (lf 1543675923)) (node (lf 4228259887) (lf 963869284760207412) (lf 4228259887) (lf 4228259887)) (node (lf 44535388921869) (lf 1103503964429336596) (lf 44535388921869) (lf 44535388921869)) (node (lf 876589) (lf 1071957877524906022) (lf 876589) (lf 876589))) (node (node (lf 1261025489527685140) (lf 1026932871938015239) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 11437512780695877238806) (lf 8265105220901695832128) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 5839151171) (lf 134703463465030) (lf 5839151171) (lf 5839151171)) (node (lf 141303956300009) (lf 8560199085085080240196) (lf 141303956300009) (lf 141303956300009)))) (node (node (node (lf 1335443) (lf 3211569) (lf 1335443) (lf 1335443)) (node (lf 15100813457) (lf 8412580072309605793816) (lf 15100813457) (lf 15100813457)) (node (lf 13356277955) (lf 119860995244116) (lf 13356277955) (lf 13356277955)) (node (lf 105784551419033653416149022) (lf 8560226073697495678984) (lf 105784551419033653416149022) (lf 105784551419033653416149022))) (node (node (lf 11610988677) (lf 3514795) (lf 11610988677) (lf 11610988677)) (node (lf 15637733541) (lf 7896161321232462676012) (lf 15637733541) (lf 15637733541)) (node (lf 8486466154191170060422) (lf 125352782151780) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 61029942616103) (lf 8191210135125922136086) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 46732801122323) (lf 94566456066055) (lf 46732801122323) (lf 46732801122323)) (node (lf 16040583343) (lf 136351522422836) (lf 16040583343) (lf 16040583343)) (node (lf 5436465223) (lf 1103473178908606496) (lf 5436465223) (lf 5436465223)) (node (lf 131407076245678) (lf 108863060230186) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 828750302635278484) (lf 116556688949255) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 12416639157) (lf 9150611986836148224064) (lf 12416639157) (lf 12416639157)) (node (lf 186922681647124) (lf 16443293766) (lf 186922681647124) (lf 186922681647124)) (node (lf 1720444884563509310) (lf 122059347443786) (lf 1720444884563509310) (lf 1720444884563509310)))) (node (node (node (lf 13221568645) (lf 3277119) (lf 13221568645) (lf 13221568645)) (node (lf 12013854883) (lf 8265105198911463276568) (lf 12013854883) (lf 12013854883)) (node (lf 97926681115943860034904130) (lf 136353669906516) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 53332689952801) (lf 8560027917512914272268) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 1433739) (lf 3359091) (lf 1433739) (lf 1433739)) (node (lf 15637880969) (lf 125355869110316) (lf 15637880969) (lf 15637880969)) (node (lf 12101532530700077023240) (lf 134702523547656) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 135805189808295) (lf 127553684439066) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 14295408773) (lf 98965107228724) (lf 14295408773) (lf 14295408773)) (node (lf 1466419) (lf 8265105215404137693238) (lf 1466419) (lf 1466419)) (node (lf 14966972615) (lf 1103496268921569316) (lf 14966972615) (lf 14966972615)) (node (lf 2023603) (lf 13154844740) (lf 2023603) (lf 2023603))) (node (node (lf 10403094669) (lf 1117012563415990362) (lf 10403094669) (lf 10403094669)) (node (lf 16711622809) (lf 117661166649416) (lf 16711622809) (lf 16711622809)) (node (lf 12618104422856248672326) (lf 1103512766159634536) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 3547567))) (node (node (node (lf 1630343) (lf 3293511) (lf 1630343) (lf 1630343)) (node (lf 125905692565667) (lf 1026904285038542872) (lf 125905692565667) (lf 125905692565667)) (node (lf 117111747289221) (lf 1035945570495938646) (lf 117111747289221) (lf 117111747289221)) (node (lf 1153045214564843680) (lf 828744804740546580) (lf 1153045214564843680) (lf 1153045214564843680))) (node (node (lf 3288604689) (lf 3383707) (lf 3288604689) (lf 3288604689)) (node (lf 26941055131661) (lf 8486367063997741006900) (lf 26941055131661) (lf 26941055131661)) (node (lf 1044949476249731208) (lf 1103489670241091596) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 128108608659657) (lf 122056528871456) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 118207768879251) (lf 1035933476472012864) (lf 118207768879251) (lf 118207768879251)) (node (lf 1387137825643986964) (lf 136351656640566) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 123709085556937) (lf 1103512761730449446) (lf 123709085556937) (lf 123709085556937)) (node (lf 8523800631) (lf 1044957171689521246) (lf 8523800631) (lf 8523800631))) (node (node (lf 4228112407) (lf 15435874311) (lf 4228112407) (lf 4228112407)) (node (lf 12953575599) (lf 954875278302806092) (lf 12953575599) (lf 12953575599)) (node (lf 1558297154224209946) (lf 8559982879317617229832) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3326223)))) (node (node (node (node (lf 1106053) (lf 3195173) (lf 1106053) (lf 1106053)) (node (lf 10625756950164884619280) (lf 7084360455804573614104) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 141300197695665) (lf 1117004865827848268) (lf 141300197695665) (lf 141300197695665)) (node (lf 1826911) (lf 7453367386077380771848) (lf 1826911) (lf 1826911))) (node (node (lf 1269899) (lf 3539287) (lf 1269899) (lf 1269899)) (node (lf 10847144912193109417990) (lf 7527172396562072010796) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 98531217821735768159698950) (lf 126458870415456) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 6778560549) (lf 8560009908611962896406) (lf 6778560549) (lf 6778560549))) (node (node (lf 5570224147) (lf 1008889888475185176) (lf 5570224147) (lf 5570224147)) (node (lf 4228243495) (lf 8486511179185817124916) (lf 4228243495) (lf 4228243495)) (node (lf 114912724082885) (lf 1103478675795738646) (lf 114912724082885) (lf 114912724082885)) (node (lf 1957999) (lf 8560145025396877279270) (lf 1957999) (lf 1957999))) (node (node (lf 88520954929301) (lf 1035940073541779532) (lf 88520954929301) (lf 88520954929301)) (node (lf 105015777091735) (lf 117660629778496) (lf 105015777091735) (lf 105015777091735)) (node (lf 14698586323) (lf 134705074077790) (lf 14698586323) (lf 14698586323)) (node (lf 1153058410315284712) (lf 122058944790596) (lf 1153058410315284712) (lf 1153058410315284712)))) (node (node (node (lf 872488965) (lf 3375413) (lf 872488965) (lf 872488965)) (node (lf 123708011454617) (lf 8412616101106624823320) (lf 123708011454617) (lf 123708011454617)) (node (lf 13624729795) (lf 123159530176596) (lf 13624729795) (lf 13624729795)) (node (lf 123710025195679) (lf 8560289124092278980616) (lf 123710025195679) (lf 123710025195679))) (node (node (lf 7527046280383705464964) (lf 3457383) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12416508041) (lf 116559775957036) (lf 12416508041) (lf 12416508041)) (node (lf 44535120453701) (lf 15435907174) (lf 44535120453701) (lf 44535120453701)) (node (lf 61029808136231) (lf 114359276273686) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 99516071190675) (lf 918833289090400308) (lf 99516071190675) (lf 99516071190675)) (node (lf 35737416605713) (lf 105565330604086) (lf 35737416605713) (lf 35737416605713)) (node (lf 6375989323) (lf 1103489671583268896) (lf 6375989323) (lf 6375989323)) (node (lf 974931) (lf 1071957878195994672) (lf 974931) (lf 974931))) (node (node (lf 1269787) (lf 1026938371845161046) (lf 1269787) (lf 1269787)) (node (lf 106115288719513) (lf 1035933475868033088) (lf 106115288719513) (lf 106115288719513)) (node (lf 117112149942421) (lf 16443326538) (lf 117112149942421) (lf 117112149942421)) (node (lf 141303889002688) (lf 127557308317776) (lf 141303889002688) (lf 141303889002688)))) (node (node (node (lf 11074183301) (lf 3408193) (lf 11074183301) (lf 11074183301)) (node (lf 8338730055520019054755) (lf 963853891597418520) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 117111478853827) (lf 8412697199984778100822) (lf 117111478853827) (lf 117111478853827)) (node (lf 1585320401457250336) (lf 8560081960708442816524) (lf 1585320401457250336) (lf 1585320401457250336))) (node (node (lf 1695879) (lf 3252619) (lf 1695879) (lf 1695879)) (node (lf 1044936279761125512) (lf 1116987273641803820) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 128107132035271) (lf 1103492968507588616) (lf 128107132035271) (lf 128107132035271)) (node (lf 9076843046387410583718) (lf 96767761055776) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 1237015) (lf 963870384875814966) (lf 1237015) (lf 1237015)) (node (lf 12282405043) (lf 8412697182392592056374) (lf 12282405043) (lf 12282405043)) (node (lf 1712209) (lf 1103512761596231716) (lf 1712209) (lf 1712209)) (node (lf 1108019663920054450) (lf 13289062470) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 87971266199692) (lf 15033491552) (lf 87971266199692) (lf 87971266199692)) (node (lf 12013887643) (lf 8486529204579442917448) (lf 12013887643) (lf 12013887643)) (node (lf 122609976631495) (lf 8559955857719852957704) (lf 122609976631495) (lf 122609976631495)) (lf 3227913))) (node (node (node (lf 79791760533807327459983364) (lf 3162443) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 15369347237) (lf 9150620972045170425880) (lf 15369347237) (lf 15369347237)) (node (lf 7822338331541218279556) (lf 8412724223781565628506) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7181475939) (lf 87970862596116) (lf 7181475939) (lf 7181475939))) (node (node (lf 9731940489) (lf 3506559) (lf 9731940489) (lf 9731940489)) (node (lf 3288703013) (lf 8486403092794760036404) (lf 3288703013) (lf 3288703013)) (node (lf 99740291179273090748661770) (lf 1103509461450686476) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 15638257865) (lf 12349374500) (lf 15638257865) (lf 15638257865))) (node (node (lf 118209782145171) (lf 12885426187) (lf 118209782145171) (lf 118209782145171)) (node (lf 1098979476296319140) (lf 109964048269376) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1008921229322191048) (lf 1103509463463952426) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 16712130791) (lf 8191246185913173721150) (lf 16712130791) (lf 16712130791))) (node (node (lf 10805829783) (lf 126452897923174) (lf 10805829783) (lf 10805829783)) (node (lf 12819292335) (lf 8412679180088710447180) (lf 12819292335) (lf 12819292335)) (node (lf 122610245001371) (lf 8560009900915381501960) (lf 122610245001371) (lf 122610245001371)) (lf 3211543))))) (node (node (node (node (node (lf 155653) (lf 3408153) (lf 155653) (lf 155653)) (node (lf 14966579355) (lf 136348502524010) (lf 14966579355) (lf 14966579355)) (node (lf 175926223028272) (lf 119860458373196) (lf 175926223028272) (lf 175926223028272)) (node (lf 990912328639266970) (lf 855785093397463048) (lf 990912328639266970) (lf 990912328639266970))) (node (node (lf 13490004101) (lf 3342673) (lf 13490004101) (lf 13490004101)) (node (lf 125906229502117) (lf 7527082324569524437036) (lf 125906229502117) (lf 125906229502117)) (node (lf 1630279) (lf 1026940568922259546) (lf 1630279) (lf 1630279)) (node (lf 15504023779) (lf 12349243412) (lf 15504023779) (lf 15504023779))) (node (node (lf 11879456905) (lf 117656804573195) (lf 11879456905) (lf 11879456905)) (node (lf 96768634470564) (lf 918833287144243252) (lf 96768634470564) (lf 96768634470564)) (node (lf 8043708269824413548682) (lf 1103478675661520916) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1117020816129425608) (lf 127554355527716) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 7896026205551489900678) (lf 981894678989979720) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 1499191) (lf 918839885556187200) (lf 1499191) (lf 1499191)) (node (lf 1008921229187940496) (lf 1103496269726875696) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 16577650871) (lf 127556100358206) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 1138823) (lf 3227943) (lf 1138823) (lf 1138823)) (node (lf 106113677910169) (lf 819738702179123224) (lf 106113677910169) (lf 106113677910169)) (node (lf 1153027620231119008) (lf 8265105231896812109908) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 69825498701903) (lf 7674737322161552801800) (lf 69825498701903) (lf 69825498701903))) (node (node (lf 9887797105876965343236) (lf 3277151) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 12282355879) (lf 7822338316140471222316) (lf 12282355879) (lf 12282355879)) (node (lf 127007486189767) (lf 136354475212896) (lf 127007486189767) (lf 127007486189767)) (node (lf 1099005867797004484) (lf 855785094336987158) (lf 1099005867797004484) (lf 1099005867797004484))) (node (node (lf 10403111059) (lf 83571944439832) (lf 10403111059) (lf 10403111059)) (node (lf 12819243183) (lf 125356405981236) (lf 12819243183) (lf 12819243183)) (node (lf 990906280989769924) (lf 1103496267982045206) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 69826438324271) (lf 8560199068592405823526) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 101715094462601) (lf 1117004866834595916) (lf 101715094462601) (lf 101715094462601)) (node (lf 7010591510958326464662) (lf 981890280339488832) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14430134419) (lf 1103503967247908926) (lf 14430134419) (lf 14430134419)) (node (lf 2105589) (lf 8781560015069509140550) (lf 2105589) (lf 2105589)))) (node (node (node (lf 4630618117) (lf 3522869) (lf 4630618117) (lf 4630618117)) (node (lf 3422871587) (lf 7896125281440327368728) (lf 3422871587) (lf 3422871587)) (node (lf 8338874188302428700867) (lf 1026937271729553492) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1008928926708973774) (lf 828747003226963980) (lf 1008928926708973774) (lf 1008928926708973774))) (node (node (lf 81605370723245044590002182) (lf 3391851) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 15637815461) (lf 117659287601196) (lf 15637815461) (lf 15637815461)) (node (lf 57729259986953) (lf 1032298) (lf 57729259986953) (lf 57729259986953)) (node (lf 131407277777095) (lf 891813891624452122) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 10268876933) (lf 1026919677798285319) (lf 10268876933) (lf 10268876933)) (node (lf 11879702701) (lf 8486421108292781178934) (lf 11879702701) (lf 11879702701)) (node (lf 14027448523) (lf 1103473179177041956) (lf 14027448523) (lf 14027448523)) (node (lf 1666396739890462770) (lf 122057602613296) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 1269907) (lf 1117010364392734806) (lf 1269907) (lf 1269907)) (node (lf 12953526453) (lf 918844282260521032) (lf 12953526453) (lf 12953526453)) (node (lf 9003002017000365523092) (lf 1103509466014089296) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3260675) (lf 130857453863016) (lf 3260675) (lf 3260675)))) (node (node (node (lf 73735) (lf 3195205) (lf 73735) (lf 73735)) (node (lf 10773132750418740527108) (lf 119856968712216) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 117111747322053) (lf 123159664394326) (lf 117111747322053) (lf 117111747322053)) (node (lf 141302345490593) (lf 108861046964236) (lf 141302345490593) (lf 141302345490593))) (node (node (lf 1187857) (lf 3473785) (lf 1187857) (lf 1187857)) (node (lf 90068884478223274941366282) (lf 819754096684089396) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 128106595131529) (lf 1103464381473275916) (lf 128106595131529) (lf 128106595131529)) (node (lf 57731273498697) (lf 999900283084193824) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 47832447000599) (lf 12214919222) (lf 47832447000599) (lf 47832447000599)) (node (lf 12282388643) (lf 1026920777712959542) (lf 12282388643) (lf 12282388643)) (node (lf 12396644407632502292552) (lf 1103489671985922086) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 2023543) (lf 13557497930) (lf 2023543) (lf 2023543))) (node (node (lf 1302559) (lf 1035953267681312868) (lf 1302559) (lf 1302559)) (node (lf 1564735) (lf 1035937872572366920) (lf 1564735) (lf 1564735)) (node (lf 1108003719927611542) (lf 7231799291609604079624) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3195149)))) (node (node (node (node (lf 155659) (lf 3195163) (lf 155659) (lf 155659)) (node (lf 1318945) (lf 1106046) (lf 1318945) (lf 1318945)) (node (lf 106115691389105) (lf 1026932872340865100) (lf 106115691389105) (lf 106115691389105)) (node (lf 1810651) (lf 936849886690279432) (lf 1810651) (lf 1810651))) (node (node (lf 7379382255801213173892) (lf 3473749) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1368103) (lf 8043600165833586163756) (lf 1368103) (lf 1368103)) (node (lf 56630151028807) (lf 14630600794) (lf 56630151028807) (lf 56630151028807)) (node (lf 15504007331) (lf 114359142055956) (lf 15504007331) (lf 15504007331))) (node (node (lf 14027202705) (lf 810731504870522904) (lf 14027202705) (lf 14027202705)) (node (lf 96768634421388) (lf 8265105214304626065460) (lf 96768634421388) (lf 96768634421388)) (node (lf 981897982089117834) (lf 1103490770289606676) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 13355938164155175485482) (lf 12349390886) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 13745439023113) (lf 1117002667811340360) (lf 13745439023113) (lf 13745439023113)) (node (lf 11437260579116744491030) (lf 954868681233039424) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 5704933443) (lf 1103512762401538096) (lf 5704933443) (lf 5704933443)) (node (lf 206716307161192) (lf 108864805060676) (lf 206716307161192) (lf 206716307161192)))) (node (node (node (lf 1204363) (lf 3195179) (lf 1204363) (lf 1204363)) (node (lf 12953329817) (lf 7822284261949826400280) (lf 12953329817) (lf 12953329817)) (node (lf 4765294659) (lf 963886876946251860) (lf 4765294659) (lf 4765294659)) (node (lf 69825364451407) (lf 8560199052099731406856) (lf 69825364451407) (lf 69825364451407))) (node (node (lf 11611021453) (lf 3408225) (lf 11611021453) (lf 11611021453)) (node (lf 11879637157) (lf 112161729380396) (lf 11879637157) (lf 11879637157)) (node (lf 127008023109831) (lf 126459138850916) (lf 127008023109831) (lf 127008023109831)) (node (lf 1099005867796758692) (lf 999900282413105174) (lf 1099005867796758692) (lf 1099005867796758692))) (node (node (lf 7748434236364146507923) (lf 11543085067) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16040452267) (lf 1035926878798266420) (lf 16040452267) (lf 16040452267)) (node (lf 990906280989720716) (lf 134702523695130) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 13503584176538181550126) (lf 127554489745446) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 101715631349897) (lf 14228185172) (lf 101715631349897) (lf 101715631349897)) (node (lf 9076653869361651826838) (lf 1008911878103760960) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1744981) (lf 16443277380) (lf 1744981) (lf 1744981)) (node (lf 69826438225983) (lf 127556637229126) (lf 69826438225983) (lf 69826438225983)))) (node (node (node (lf 9463472261) (lf 3473719) (lf 9463472261) (lf 9463472261)) (node (lf 12013838499) (lf 954846691000483864) (lf 12013838499) (lf 12013838499)) (node (lf 55530505183301) (lf 14227947604) (lf 55530505183301) (lf 55530505183301)) (node (lf 1008928926440472734) (lf 8191048000041778364428) (lf 1008928926440472734) (lf 1008928926440472734))) (node (node (lf 1433745) (lf 3309935) (lf 1433745) (lf 1433745)) (node (lf 12416589961) (lf 123156845821996) (lf 12416589961) (lf 12416589961)) (node (lf 57729796874249) (lf 1103472077786349576) (lf 57729796874249) (lf 57729796874249)) (node (lf 128108608413863) (lf 8560172040397571784730) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 117108257235077) (lf 12080701492) (lf 117108257235077) (lf 117108257235077)) (node (lf 106114751766673) (lf 116560447045686) (lf 106114751766673) (lf 106114751766673)) (node (lf 13893198023) (lf 1103486373316771876) (lf 13893198023) (lf 13893198023)) (node (lf 2007219) (lf 1044939579503476798) (lf 2007219) (lf 2007219))) (node (node (lf 14698111123) (lf 14630469639) (lf 14698111123) (lf 14698111123)) (node (lf 12953526425) (lf 9150539933640156676168) (lf 12953526425) (lf 12953526425)) (node (lf 47834326425623) (lf 16443621486) (lf 47834326425623) (lf 47834326425623)) (lf 3449251))) (node (node (node (lf 1122439) (lf 3211591) (lf 1122439) (lf 1122439)) (node (lf 12148056227) (lf 123155503644696) (lf 12148056227) (lf 12148056227)) (node (lf 117111478853765) (lf 125358687682646) (lf 117111478853765) (lf 117111478853765)) (node (lf 1013431976714698912) (lf 114358605185036) (lf 1013431976714698912) (lf 1013431976714698912))) (node (node (lf 2214731785) (lf 3219847) (lf 2214731785) (lf 2214731785)) (node (lf 783720904639398026) (lf 8043645206227906461748) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 8560226109437932765320) (lf 1103478675124649996) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1621361843598311496) (lf 108862389141536) (lf 1621361843598311496) (lf 1621361843598311496))) (node (node (lf 84023517546408279848181766) (lf 100064618856502) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 1482805) (lf 126456051843126) (lf 1482805) (lf 1482805)) (node (lf 114912858317001) (lf 16443031590) (lf 114912858317001) (lf 114912858317001)) (node (lf 8121147447) (lf 14899675230) (lf 8121147447) (lf 8121147447))) (node (node (lf 6375612447) (lf 15301959780) (lf 6375612447) (lf 6375612447)) (node (lf 11732417495893667069982) (lf 13422805064) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 52232909840411) (lf 7231817306008113594376) (lf 52232909840411) (lf 52232909840411)) (lf 3244303)))) (node (node (node (node (lf 548883) (lf 3244321) (lf 548883) (lf 548883)) (node (lf 53330676293657) (lf 8043555118842196099096) (lf 53330676293657) (lf 53330676293657)) (node (lf 141300197744817) (lf 1035940071595622476) (lf 141300197744817) (lf 141300197744817)) (node (lf 14832804045) (lf 104462731952136) (lf 14832804045) (lf 14832804045))) (node (node (lf 352267) (lf 3408215) (lf 352267) (lf 352267)) (node (lf 10846928735012479320070) (lf 8412580083304722071596) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 98530627489893313900199942) (lf 1026943867457142880) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7047258181) (lf 828750302432985110) (lf 7047258181) (lf 7047258181))) (node (node (lf 1812111379) (lf 963853892201398296) (lf 1812111379) (lf 1812111379)) (node (lf 7449485359) (lf 8265123228703135580212) (lf 7449485359) (lf 7449485359)) (node (lf 42336231399437) (lf 1103509461987557396) (lf 42336231399437) (lf 42336231399437)) (node (lf 827469) (lf 7305766428382346068006) (lf 827469) (lf 827469))) (node (node (lf 1261021641035644936) (lf 1026932874287022156) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 11437512784544503480342) (lf 8412679173491640680512) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 5839151123) (lf 134703731900490) (lf 5839151123) (lf 5839151123)) (node (lf 141303956299961) (lf 114362363281476) (lf 141303956299961) (lf 141303956299961)))) (node (node (node (lf 1597587) (lf 3244337) (lf 1597587) (lf 1597587)) (node (lf 15101075617) (lf 8486367048604578218008) (lf 15101075617) (lf 15101075617)) (node (lf 13624713411) (lf 981901275455766612) (lf 13624713411) (lf 13624713411)) (node (lf 105785658228184424395685918) (lf 122054918258696) (lf 105785658228184424395685918) (lf 105785658228184424395685918))) (node (node (lf 13758472325) (lf 3539297) (lf 13758472325) (lf 13758472325)) (node (lf 12416589991) (lf 8043735273822407524396) (lf 12416589991) (lf 12416589991)) (node (lf 8486466157489772093574) (lf 136354743648356) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 57731273252903) (lf 107762206408726) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 46732801155093) (lf 819754097288069172) (lf 46732801155093) (lf 46732801155093)) (node (lf 8781505959783715651750) (lf 12080627764) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 6376005711) (lf 1103478676466827296) (lf 6376005711) (lf 6376005711)) (node (lf 16040706222) (lf 12349472816) (lf 16040706222) (lf 16040706222))) (node (node (lf 828746454143238280) (lf 116557293273172) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 101717107974297) (lf 1026926276613275712) (lf 101717107974297) (lf 101717107974297)) (node (lf 1531270608053633044) (lf 1103503967784779846) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 17249018081) (lf 127556905664586) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 10000375941) (lf 3309887) (lf 10000375941) (lf 10000375941)) (node (lf 15235080355) (lf 8412679151501408124952) (lf 15235080355) (lf 15235080355)) (node (lf 97926681079912863791333380) (lf 14228111444) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 193520556818512) (lf 7453250294686092181516) (lf 193520556818512) (lf 193520556818512))) (node (node (lf 1695883) (lf 3391859) (lf 1695883) (lf 1695883)) (node (lf 828759099600830600) (lf 9150611975841031946284) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 114912455614661) (lf 1103486371437723656) (lf 114912455614661) (lf 114912455614661)) (node (lf 9076870068535266394310) (lf 828753601639006240) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 14295670933) (lf 900819990092513334) (lf 14295670933) (lf 14295670933)) (node (lf 3691421747) (lf 8486466144289054965814) (lf 3691421747) (lf 3691421747)) (node (lf 16040714439) (lf 16443015204) (lf 16040714439) (lf 16040714439)) (node (lf 1859795) (lf 999906881764573252) (lf 1859795) (lf 1859795))) (node (node (lf 10805747853) (lf 119855828156506) (lf 10805747853) (lf 10805747853)) (node (lf 9150449853405433594008) (lf 119860189937736) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 12618104422856248672278) (lf 76974940848136) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3383707))) (node (node (node (lf 1122313) (lf 3342663) (lf 1122313) (lf 1122313)) (node (lf 125906229436579) (lf 125354526933016) (lf 125906229436579) (lf 125906229436579)) (node (lf 125907840311429) (lf 14362165334) (lf 125907840311429) (lf 125907840311429)) (node (lf 1153045214430625952) (lf 82473304375316) (lf 1153045214430625952) (lf 1153045214430625952))) (node (node (lf 5436088337) (lf 3408255) (lf 5436088337) (lf 5436088337)) (node (lf 3288703019) (lf 105565196386356) (lf 3288703019) (lf 3288703019)) (node (lf 1663051) (lf 1103490769752735756) (lf 1663051) (lf 1663051)) (node (lf 15638257893) (lf 127554087092256) (lf 15638257893) (lf 15638257893))) (node (node (lf 100615985504407) (lf 105562176831552) (lf 100615985504407) (lf 100615985504407)) (node (lf 169328347742228) (lf 12214845494) (lf 169328347742228) (lf 169328347742228)) (node (lf 114912724066449) (lf 1103478677137915946) (lf 114912724066449) (lf 114912724066449)) (node (lf 7986798679) (lf 1071984267011932264) (lf 7986798679) (lf 7986798679))) (node (node (lf 6375596055) (lf 15436144742) (lf 6375596055) (lf 6375596055)) (node (lf 12953575583) (lf 116561923440716) (lf 12953575583) (lf 12953575583)) (node (lf 1558295504352788506) (lf 828750301493461000) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3490065)))) (node (node (node (node (lf 1138821) (lf 3227941) (lf 1138821) (lf 1138821)) (node (lf 10625756967207516225552) (lf 8486313005409049673752) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 141300197695649) (lf 112158642618444) (lf 141300197695649) (lf 141300197695649)) (node (lf 53332690034775) (lf 7674728314962298044424) (lf 53332690034775) (lf 53332690034775))) (node (node (lf 1400971) (lf 3359067) (lf 1400971) (lf 1400971)) (node (lf 88859811120685952352403462) (lf 7822320301741961707564) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 113812943986883) (lf 9150621011627589025888) (lf 113812943986883) (lf 113812943986883)) (node (lf 13134550210374361710628) (lf 90170020102166) (lf 13134550210374361710628) (lf 13134550210374361710628))) (node (node (lf 10134659219) (lf 1026904286984699928) (lf 10134659219) (lf 10134659219)) (node (lf 7449468967) (lf 1008905279691817012) (lf 7449468967) (lf 7449468967)) (node (lf 114912724082829) (lf 134702523662358) (lf 114912724082829) (lf 114912724082829)) (node (lf 69826438324327) (lf 8781505954281794551846) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 84122774184073) (lf 13690830855) (lf 84122774184073) (lf 84122774184073)) (node (lf 135802505339063) (lf 963875881829974080) (lf 135802505339063) (lf 135802505339063)) (node (lf 14295916739) (lf 134705745166440) (lf 14295916739) (lf 14295916739)) (node (lf 9445854497302812360888) (lf 127556503011396) (lf 9445854497302812360888) (lf 9445854497302812360888)))) (node (node (node (lf 1409359877) (lf 3391797) (lf 1409359877) (lf 1409359877)) (node (lf 8265006124671624741008) (lf 8486403077401597247512) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 14161600707) (lf 1008922873220038740) (lf 14161600707) (lf 14161600707)) (node (lf 123710025162959) (lf 81373255860236) (lf 123710025162959) (lf 123710025162959))) (node (node (lf 139271) (lf 3178857) (lf 139271) (lf 139271)) (node (lf 15637880999) (lf 9150539918246993887276) (lf 15637880999) (lf 15637880999)) (node (lf 57729259987013) (lf 136354877866086) (lf 57729259987013) (lf 57729259987013)) (node (lf 65427854647335) (lf 122055857782806) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 117108257235091) (lf 954862086109429812) (lf 117108257235091) (lf 117108257235091)) (node (lf 11215908654132681342992) (lf 8265042165009354391606) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 7449731147) (lf 1103496268653133856) (lf 7449731147) (lf 7449731147)) (node (lf 974899) (lf 104465416306736) (lf 974899) (lf 974899))) (node (node (lf 1270031589404983306) (lf 1035945571099918422) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 136902151184567) (lf 12885770304) (lf 136902151184567) (lf 136902151184567)) (node (lf 121510330671253) (lf 1103503968053215306) (lf 121510330671253) (lf 121510330671253)) (node (lf 3162371) (lf 130855843250256) (lf 3162371) (lf 3162371)))) (node (node (node (lf 13221666949) (lf 3440961) (lf 13221666949) (lf 13221666949)) (node (lf 1351717) (lf 8265123213309972791320) (lf 1351717) (lf 1351717)) (node (lf 125907571876035) (lf 981902373625217110) (lf 125907571876035) (lf 125907571876035)) (node (lf 193520556703776) (lf 12349177868) (lf 193520556703776) (lf 193520556703776))) (node (node (lf 1433759) (lf 3375481) (lf 1433759) (lf 1433759)) (node (lf 1044936280432230536) (lf 94566456573996) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 114912455614601) (lf 1103496267042521096) (lf 114912455614601) (lf 114912455614601)) (node (lf 9076870068535266164902) (lf 855785095008075808) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 30238247673875) (lf 981884783385329718) (lf 30238247673875) (lf 30238247673875)) (node (lf 1482931) (lf 119858981978166) (lf 1482931) (lf 1482931)) (node (lf 53331750412361) (lf 1103475378334548006) (lf 53331750412361) (lf 53331750412361)) (node (lf 2040053) (lf 999907981276201030) (lf 2040053) (lf 2040053))) (node (node (lf 120957017735316) (lf 15033171979) (lf 120957017735316) (lf 120957017735316)) (node (lf 12752142506) (lf 1026930673317609544) (lf 12752142506) (lf 12752142506)) (node (lf 122609976533143) (lf 6051207670890045292552) (lf 122609976533143) (lf 122609976533143)) (lf 3260681))) (node (node (node (lf 9740205138888510980100) (lf 3195211) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 12148056197) (lf 1035911485635477528) (lf 12148056197) (lf 12148056197)) (node (lf 8412634141899923931268) (lf 1008926170412744794) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7181492323) (lf 8560009907512451268628) (lf 7181492323) (lf 7181492323))) (node (node (lf 10805715085) (lf 3539327) (lf 10805715085) (lf 10805715085)) (node (lf 3288702989) (lf 109963242962996) (lf 3288702989) (lf 3288702989)) (node (lf 113813212455107) (lf 1103464382010146836) (lf 113813212455107) (lf 113813212455107)) (node (lf 136904835899593) (lf 104464611000356) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 118209782210711) (lf 1116998269764829248) (lf 118209782210711) (lf 118209782210711)) (node (lf 1098979476296319124) (lf 900825487046672448) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 8265082710607389065360) (lf 1103512761998884906) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 16712130775) (lf 8560181067388035842110) (lf 16712130775) (lf 16712130775))) (node (node (lf 12819112095) (lf 868359) (lf 12819112095) (lf 12819112095)) (node (lf 12819292319) (lf 963882477557563468) (lf 12819292319) (lf 12819292319)) (node (lf 120410684874907) (lf 90169080578056) (lf 120410684874907) (lf 120410684874907)) (lf 3227927))))) (node (node (node (node (node (lf 286725) (lf 3490073) (lf 286725) (lf 286725)) (node (lf 12819095703) (lf 16643981319) (lf 12819095703) (lf 12819095703)) (node (lf 175926223028256) (lf 8412724216084984234060) (lf 175926223028256) (lf 175926223028256)) (node (lf 15101305051) (lf 882806691161735176) (lf 15101305051) (lf 15101305051))) (node (node (lf 10268844169) (lf 3375445) (lf 10268844169) (lf 10268844169)) (node (lf 125905692565637) (lf 810742498040643628) (lf 125905692565637) (lf 125905692565637)) (node (lf 47833655337027) (lf 125358956118106) (lf 47833655337027) (lf 47833655337027)) (node (lf 15369789635) (lf 104463537258516) (lf 15369789635) (lf 15369789635))) (node (node (lf 14026940553) (lf 123154362793995) (lf 14026940553) (lf 14026940553)) (node (lf 792728653582860428) (lf 112162266251316) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 927853687049044106) (lf 134702523645972) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 7449960491) (lf 96768163708966) (lf 7449960491) (lf 7449960491))) (node (node (lf 7896026205551422750854) (lf 1035937874518523976) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 30239992635415) (lf 7896161332227578953792) (lf 30239992635415) (lf 30239992635415)) (node (lf 1728595) (lf 16443113520) (lf 1728595) (lf 1728595)) (node (lf 1117028512710705334) (lf 130854635290686) (lf 1117028512710705334) (lf 1117028512710705334)))) (node (node (node (lf 1204359) (lf 3260711) (lf 1204359) (lf 1204359)) (node (lf 123705863954585) (lf 100065759117336) (lf 123705863954585) (lf 123705863954585)) (node (lf 1153027620231053472) (lf 963886875604074580) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 69825498701855) (lf 108860778528776) (lf 69825498701855) (lf 69825498701855))) (node (node (lf 81000834017446539126980612) (lf 3318163) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 15503581351) (lf 8265060173910305767468) (lf 15503581351) (lf 15503581351)) (node (lf 127008023060679) (lf 15033417824) (lf 127008023060679) (lf 127008023060679)) (node (lf 1099005867797004452) (lf 891813891356016662) (lf 1099005867797004452) (lf 1099005867797004452))) (node (node (lf 12013723795) (lf 819749699241558060) (lf 12013723795) (lf 12013723795)) (node (lf 16040468655) (lf 1026919679543509044) (lf 16040468655) (lf 16040468655)) (node (lf 936861435992506508) (lf 16442900502) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 69826438291535) (lf 8781559997477323096102) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 88520954912905) (lf 963886877550231636) (lf 88520954912905) (lf 88520954912905)) (node (lf 9076653869361651925158) (lf 8412724209487914467392) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14698569923) (lf 1103509464806129726) (lf 14698569923) (lf 14698569923)) (node (lf 2105565) (lf 114362497499206) (lf 2105565) (lf 2105565)))) (node (node (node (lf 2483200005) (lf 3359031) (lf 2483200005) (lf 2483200005)) (node (lf 6644097059) (lf 8043699234030272217112) (lf 6644097059) (lf 6644097059)) (node (lf 1613893) (lf 126458065109076) (lf 1613893) (lf 1613893)) (node (lf 8265145767599913156766) (lf 7010456379322219577356) (lf 8265145767599913156766) (lf 8265145767599913156766))) (node (node (lf 1187979) (lf 3441003) (lf 1187979) (lf 1187979)) (node (lf 12416491657) (lf 8265123224305089069100) (lf 12416491657) (lf 12416491657)) (node (lf 57729796874309) (lf 16644030584) (lf 57729796874309) (lf 57729796874309)) (node (lf 131407277777063) (lf 936849887898239002) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 12147957909) (lf 1026919680147488820) (lf 12147957909) (lf 12147957909)) (node (lf 12953460911) (lf 112162400469046) (lf 12953460911) (lf 12953460911)) (node (lf 14027448519) (lf 1103475378200330276) (lf 14027448519) (lf 14027448519)) (node (lf 2023669) (lf 130853695766576) (lf 2023669) (lf 2023669))) (node (node (lf 14698111123) (lf 117656804900950) (lf 14698111123) (lf 14698111123)) (node (lf 136902151184565) (lf 112163608428616) (lf 136902151184565) (lf 136902151184565)) (node (lf 1098999269653250196) (lf 1103512764549021776) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 3318163))) (node (node (node (lf 188423) (lf 3227973) (lf 188423) (lf 188423)) (node (lf 10773348923200854310916) (lf 9150566928849641881624) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 125907840344261) (lf 9150593984532266614870) (lf 125907840344261) (lf 125907840344261)) (node (lf 123709890896033) (lf 111060070252556) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 1140957193) (lf 3506553) (lf 1140957193) (lf 1140957193)) (node (lf 11745468587) (lf 7379562419573154644020) (lf 11745468587) (lf 11745468587)) (node (lf 128107132035209) (lf 1103472078054785036) (lf 128107132035209) (lf 128107132035209)) (node (lf 66527500755017) (lf 1044936279357980704) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 47832447049751) (lf 12214255627) (lf 47832447049751) (lf 47832447049751)) (node (lf 12282388627) (lf 125356540198966) (lf 12282388627) (lf 12282388627)) (node (lf 12396576851988690042896) (lf 1103490771497566246) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 8523817079) (lf 13960151120) (lf 8523817079) (lf 8523817079))) (node (node (lf 2214846491) (lf 15301640199) (lf 2214846491) (lf 2214846491)) (node (lf 35738356211759) (lf 126457259802696) (lf 35738356211759) (lf 35738356211759)) (node (lf 1108007568553853078) (lf 82472499068936) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 3244301)))) (node (node (node (node (lf 286731) (lf 3244315) (lf 286731) (lf 286731)) (node (lf 53328528793625) (lf 1032203) (lf 53328528793625) (lf 53328528793625)) (node (lf 106115691389089) (lf 125358016593996) (lf 106115691389089) (lf 106115691389089)) (node (lf 15101305045) (lf 12349145096) (lf 15101305045) (lf 15101305045))) (node (node (lf 1138699) (lf 3490133) (lf 1138699) (lf 1138699)) (node (lf 30239724199971) (lf 819749697295401004) (lf 30239724199971) (lf 30239724199971)) (node (lf 56630687899719) (lf 136354072559706) (lf 56630687899719) (lf 56630687899719)) (node (lf 1035953273856082082) (lf 122055723565076) (lf 1035953273856082082) (lf 1035953273856082082))) (node (node (lf 7674638256168252833928) (lf 819738704125280280) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 3288719403) (lf 117659824472116) (lf 3288719403) (lf 3288719403)) (node (lf 1679437) (lf 1103496267847827476) (lf 1679437) (lf 1679437)) (node (lf 876645) (lf 999900283486847014) (lf 876645) (lf 876645))) (node (node (lf 18143619768329) (lf 109960223506504) (lf 18143619768329) (lf 18143619768329)) (node (lf 11437512784544503578662) (lf 116561118134336) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 5704933395) (lf 134702926594110) (lf 5704933395) (lf 5704933395)) (node (lf 25233924214) (lf 8560181070686570725444) (lf 25233924214) (lf 25233924214)))) (node (node (node (lf 1335435) (lf 3244331) (lf 1335435) (lf 1335435)) (node (lf 15100813465) (lf 7896071238244798824472) (lf 15100813465) (lf 15100813465)) (node (lf 5033730115) (lf 8265123246295321624660) (lf 5033730115) (lf 5033730115)) (node (lf 69825364451359) (lf 114358336749576) (lf 69825364451359) (lf 69825364451359))) (node (node (lf 13758505101) (lf 3440993) (lf 13758505101) (lf 13758505101)) (node (lf 12416508069) (lf 9150503889449974857772) (lf 12416508069) (lf 12416508069)) (node (lf 7896134315035445444742) (lf 1035953267077333092) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1892455) (lf 1044936278686892054) (lf 1892455) (lf 1892455))) (node (node (lf 1220629) (lf 11543863340) (lf 1220629) (lf 1220629)) (node (lf 12819226791) (lf 12080463924) (lf 12819226791) (lf 12819226791)) (node (lf 1695823) (lf 1103503964831989786) (lf 1695823) (lf 1695823)) (node (lf 16040902862) (lf 8560081977201117233194) (lf 16040902862) (lf 16040902862))) (node (node (lf 6789122479188201341064) (lf 14227767307) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 9076653868811560468630) (lf 8486529200181396406336) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 46734814781461) (lf 1103509465208782916) (lf 46734814781461) (lf 46734814781461)) (node (lf 1720444884563640414) (lf 130855172161606) (lf 1720444884563640414) (lf 1720444884563640414)))) (node (node (node (lf 10000343173) (lf 3522871) (lf 10000343173) (lf 10000343173)) (node (lf 15235063971) (lf 116558433779736) (lf 15235063971) (lf 15235063971)) (node (lf 55531042054213) (lf 1117009263874359380) (lf 55531042054213) (lf 55531042054213)) (node (lf 1004422578034032798) (lf 8781343810401557757964) (lf 1004422578034032798) (lf 1004422578034032798))) (node (node (lf 1695889) (lf 3342703) (lf 1695889) (lf 1695889)) (node (lf 15637881009) (lf 8486529189186280128556) (lf 15637881009) (lf 15637881009)) (node (lf 12101532530700077023300) (lf 1103473177297993736) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 127008828350631) (lf 108861986488346) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 117110136316053) (lf 12080021515) (lf 117110136316053) (lf 117110136316053)) (node (lf 12953460881) (lf 954863185017077814) (lf 12953460881) (lf 12953460881)) (node (lf 14966972619) (lf 1103489671851704356) (lf 14966972619) (lf 14966972619)) (node (lf 2023651) (lf 909834889216999492) (lf 2023651) (lf 2023651))) (node (node (lf 10805797013) (lf 14630838362) (lf 10805797013) (lf 10805797013)) (node (lf 16711688377) (lf 954873080621727816) (lf 16711688377) (lf 16711688377)) (node (lf 52232641372183) (lf 1103509466953613406) (lf 52232641372183) (lf 52232641372183)) (lf 3457285))) (node (node (node (lf 1237127) (lf 3227975) (lf 1237127) (lf 1237127)) (node (lf 15369281699) (lf 1008889887871205400) (lf 15369281699) (lf 15369281699)) (node (lf 125907571875973) (lf 1026938371241181270) (lf 125907571875973) (lf 125907571875973)) (node (lf 1153045214564941984) (lf 122055186694156) (lf 1153045214564941984) (lf 1153045214564941984))) (node (node (lf 3288473609) (lf 3416479) (lf 3288473609) (lf 3288473609)) (node (lf 1417261) (lf 8265006135112823734324) (lf 1417261) (lf 1417261)) (node (lf 1044945627757707400) (lf 134702523580428) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1621361843598295112) (lf 8191246169420499304480) (lf 1621361843598295112) (lf 1621361843598295112))) (node (node (lf 84023517546408279781031942) (lf 100064014286859) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 169328347856932) (lf 1035927978309894198) (lf 169328347856932) (lf 169328347856932)) (node (lf 123709085573325) (lf 1103503965637296166) (lf 123709085573325) (lf 123709085573325)) (node (lf 8523800679) (lf 15570763880) (lf 8523800679) (lf 8523800679))) (node (node (lf 2080595991) (lf 1117018060974129252) (lf 2080595991) (lf 2080595991)) (node (lf 11732696719070564040734) (lf 8265096220299510841420) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 1558297154224275530) (lf 7674539163777948139528) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3260687)))) (node (node (node (node (lf 548899) (lf 3277089) (lf 548899) (lf 548899)) (node (lf 53330676293649) (lf 94568200896536) (lf 53330676293649) (lf 53330676293649)) (node (lf 141300197744801) (lf 126457528238156) (lf 141300197744801) (lf 141300197744801)) (node (lf 1810645) (lf 8191210127429340741640) (lf 1810645) (lf 1810645))) (node (node (lf 614411) (lf 3424599) (lf 614411) (lf 614411)) (node (lf 10847144907794593103878) (lf 105564659515436) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 98531217785703672605851654) (lf 125359358771296) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7047258149) (lf 7305631311597431685142) (lf 7047258149) (lf 7047258149))) (node (node (lf 1812127763) (lf 981868287690473479) (lf 1812127763) (lf 1812127763)) (node (lf 3154468903) (lf 119858847760436) (lf 3154468903) (lf 3154468903)) (node (lf 5436448837) (lf 1103469879702585366) (lf 5436448837) (lf 5436448837)) (node (lf 827437) (lf 104464745218086) (lf 827437) (lf 827437))) (node (node (lf 1261025489527685128) (lf 1026932871938015243) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 101717107957911) (lf 8486466149786613104704) (lf 101717107957911) (lf 101717107957911)) (node (lf 6107586627) (lf 134704134553680) (lf 6107586627) (lf 6107586627)) (node (lf 136905775456441) (lf 8191291225207982391364) (lf 136905775456441) (lf 136905775456441)))) (node (node (node (lf 1597603) (lf 3260721) (lf 1597603) (lf 1597603)) (node (lf 106113677861009) (lf 864774698452910104) (lf 106113677861009) (lf 106113677861009)) (node (lf 14161584323) (lf 8412724220483030745172) (lf 14161584323) (lf 14161584323)) (node (lf 123710025195735) (lf 127552476479496) (lf 123710025195735) (lf 123710025195735))) (node (node (lf 112711552835717) (lf 3391845) (lf 112711552835717) (lf 112711552835717)) (node (lf 11879637129) (lf 8486457131592242069548) (lf 11879637129) (lf 11879637129)) (node (lf 8486466157489704943750) (lf 15301853284) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 61029808365607) (lf 108861718052886) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 10182981044251920580612) (lf 864790093830291508) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1450033) (lf 7896071254737473241142) (lf 1450033) (lf 1450033)) (node (lf 7449747535) (lf 134702523744288) (lf 7449747535) (lf 7449747535)) (node (lf 131407076245678) (lf 999900284157935664) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 828750302635278472) (lf 981902375571374166) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 136901614297269) (lf 1035933474525855808) (lf 136901614297269) (lf 136901614297269)) (node (lf 1531270608053633044) (lf 1103509465343000646) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 17249018049) (lf 8781695125257353756746) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 11074117765) (lf 3350935) (lf 11074117765) (lf 11074117765)) (node (lf 12013887651) (lf 117657945423896) (lf 12013887651) (lf 12013887651)) (node (lf 97926681115943859833552900) (lf 1117009264277127252) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 193520556818464) (lf 93467883945996) (lf 193520556818464) (lf 193520556818464))) (node (node (lf 1302663) (lf 3424627) (lf 1302663) (lf 1302663)) (node (lf 1044936280432230564) (lf 126455380754476) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 128106595147973) (lf 1103489669972656136) (lf 128106595147973) (lf 128106595147973)) (node (lf 9076870068535266394278) (lf 91270202834976) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 117110136283269) (lf 918834388602028086) (lf 117110136283269) (lf 117110136283269)) (node (lf 3557187619) (lf 117659958689846) (lf 3557187619) (lf 3557187619)) (node (lf 16040845519) (lf 1103503965503078436) (lf 16040845519) (lf 16040845519)) (node (lf 1859763) (lf 1044942878038360132) (lf 1859763) (lf 1859763))) (node (node (lf 14832378005) (lf 1035951068658057312) (lf 14832378005) (lf 14832378005)) (node (lf 12819259547) (lf 123158724870216) (lf 12819259547) (lf 12819259547)) (node (lf 12618104419007622332438) (lf 828743704423596040) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 3178761))) (node (node (node (lf 40133852209157) (lf 3424585) (lf 40133852209157) (lf 40133852209157)) (node (lf 12148121765) (lf 1026904286380720152) (lf 12148121765) (lf 12148121765)) (node (lf 125908377182341) (lf 14362329174) (lf 125908377182341) (lf 125908377182341)) (node (lf 1859683) (lf 8559964871516177481748) (lf 1859683) (lf 1859683))) (node (node (lf 5436219409) (lf 3441023) (lf 5436219409) (lf 5436219409)) (node (lf 24741897609229) (lf 9150449850652492824628) (lf 24741897609229) (lf 24741897609229)) (node (lf 58829979623499) (lf 1103496267310956556) (lf 58829979623499) (lf 58829979623499)) (node (lf 136904835915977) (lf 8560054952304818077732) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 118208171548823) (lf 105562445267008) (lf 118208171548823) (lf 118208171548823)) (node (lf 101716973740181) (lf 8265042170506912530496) (lf 101716973740181) (lf 101716973740181)) (node (lf 123709085556881) (lf 1103496269324222506) (lf 123709085556881) (lf 123709085556881)) (node (lf 7986798647) (lf 7674737351848366751806) (lf 7986798647) (lf 7986798647))) (node (node (lf 6375858207) (lf 15435874315) (lf 6375858207) (lf 6375858207)) (node (lf 106115691372719) (lf 9150539935839179931724) (lf 106115691372719) (lf 106115691372719)) (node (lf 12765570287405265141786) (lf 87970057289736) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3195157)))) (node (node (node (node (lf 1204357) (lf 3309861) (lf 1204357) (lf 1204357)) (node (lf 10805829785) (lf 98966247473176) (lf 10805829785) (lf 10805829785)) (node (lf 141300197630113) (lf 136353133035596) (lf 141300197630113) (lf 141300197630113)) (node (lf 69825498701915) (lf 107761266884616) (lf 69825498701915) (lf 69825498701915))) (node (node (lf 1663115) (lf 3391835) (lf 1663115) (lf 1663115)) (node (lf 11745419427) (lf 8412616112101741101100) (lf 11745419427) (lf 11745419427)) (node (lf 118210990497987) (lf 1035951068054077536) (lf 118210990497987) (lf 118210990497987)) (node (lf 128108474425541) (lf 828753600967917590) (lf 128108474425541) (lf 128108474425541))) (node (node (lf 10403094675) (lf 1035911486239457304) (lf 10403094675) (lf 10403094675)) (node (lf 7449600047) (lf 123157382692916) (lf 7449600047) (lf 7449600047)) (node (lf 112713566560397) (lf 1103486372377247766) (lf 112713566560397) (lf 112713566560397)) (node (lf 61030076833871) (lf 107763280150566) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 101715094462613) (lf 13691314252) (lf 101715094462613) (lf 101715094462613)) (node (lf 101717107859607) (lf 8265123235300205346880) (lf 101717107859607) (lf 101717107859607)) (node (lf 14295916691) (lf 134706147819630) (lf 14295916691) (lf 14295916691)) (node (lf 1153058410315284664) (lf 8560289157077627813956) (lf 1153058410315284664) (lf 1153058410315284664)))) (node (node (node (lf 2483101701) (lf 3424565) (lf 2483101701) (lf 2483101701)) (node (lf 1335331) (lf 109961363914776) (lf 1335331) (lf 1335331)) (node (lf 15235342531) (lf 1026937270387376212) (lf 15235342531) (lf 15235342531)) (node (lf 123710025162911) (lf 5682272791614206427148) (lf 123710025162911) (lf 123710025162911))) (node (node (lf 253969) (lf 3228009) (lf 253969) (lf 253969)) (node (lf 15637733513) (lf 954857687458938924) (lf 15637733513) (lf 15637733513)) (node (lf 40136939708425) (lf 15436071014) (lf 40136939708425) (lf 40136939708425)) (node (lf 108203214782563847118798918) (lf 127553416003606) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 12147925139) (lf 963869285364187188) (lf 12147925139) (lf 12147925139)) (node (lf 1369121227842879504) (lf 109963377180726) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 6375989319) (lf 16442982432) (lf 6375989319) (lf 6375989319)) (node (lf 811091) (lf 107763951239216) (lf 811091) (lf 811091))) (node (node (lf 10671579283) (lf 117657073172566) (lf 10671579283) (lf 10671579283)) (node (lf 12416639129) (lf 136352327729216) (lf 12416639129) (lf 12416639129)) (node (lf 1098999269653364932) (lf 1103509465611436106) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 3187075) (lf 8560289163674697580624) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13221798021) (lf 3506497) (lf 13221798021) (lf 13221798021)) (node (lf 29140078338083) (lf 8412697165899917639704) (lf 29140078338083) (lf 29140078338083)) (node (lf 117111747289283) (lf 119861129461846) (lf 117111747289283) (lf 117111747289283)) (node (lf 123710025212113) (lf 1044936278015803404) (lf 123710025212113) (lf 123710025212113))) (node (node (lf 1695903) (lf 3408249) (lf 1695903) (lf 1695903)) (node (lf 1044936280432214152) (lf 136350985551916) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 128106595147913) (lf 16442785800) (lf 128106595147913) (lf 128106595147913)) (node (lf 9076870067985174806694) (lf 891813892027105312) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 47830433718291) (lf 1008906381149601846) (lf 47830433718291) (lf 47830433718291)) (node (lf 12148170915) (lf 8486511180285328752694) (lf 12148170915) (lf 12148170915)) (node (lf 53331750395977) (lf 1103478676869480486) (lf 53331750395977) (lf 53331750395977)) (node (lf 2007269) (lf 1044943977549987910) (lf 2007269) (lf 2007269))) (node (node (lf 120957017735308) (lf 1117015861950873696) (lf 120957017735308) (lf 120957017735308)) (node (lf 12752142490) (lf 125357748158536) (lf 12752142490) (lf 12752142490)) (node (lf 1108007568553951430) (lf 6124994647185017716744) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 3293449))) (node (node (node (lf 9740205143286557491204) (lf 3178833) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 15369412773) (lf 10201415704) (lf 15369412773) (lf 15369412773)) (node (lf 8412670170696942895236) (lf 123159932829786) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 6913024067) (lf 90169885884436) (lf 6913024067) (lf 6913024067))) (node (node (lf 11879456909) (lf 83571943604235) (lf 11879456909) (lf 11879456909)) (node (lf 3020201997) (lf 9150485879449511854132) (lf 3020201997) (lf 3020201997)) (node (lf 120410416455883) (lf 1103469879568367636) (lf 120410416455883) (lf 120410416455883)) (node (lf 16712016101) (lf 108862657576996) (lf 16712016101) (lf 16712016101))) (node (node (lf 6715326495144419672198) (lf 105562176995392) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 9002839869819446395028) (lf 8265060184905422045248) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 941365585509941392) (lf 134702523875376) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 16712130743) (lf 8781541996272953114686) (lf 16712130743) (lf 16712130743))) (node (node (lf 14966595743) (lf 1106026) (lf 14966595743) (lf 14966595743)) (node (lf 864796144030826654) (lf 117661435084876) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 999920078253867210) (lf 828753600028393480) (lf 999920078253867210) (lf 999920078253867210)) (lf 3277079))))))
set_option maxRecDepth 524288 in
private def p33940 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4304053514d868e038a8a5c2b50751452643587d6a28f068c1d75145877e0e9a436c86d10fb23b443e50c5813a0c840714509813e1422437c0e30132077a3f6c0c5218a05aa3f4c0c50fd21fb447588db0fae21bc03d80090929143604f850ca28701c419180e2a2831524327513f871220a289ec0b90a5944ee01d80a6a2731f6c41751358a6201942189134a26f019489ac4c3092d21fe43f8566a267430405151318aa21cd2856d0ad018944be1998734a25b0cb439a47f38fe60312895c0c50fd223ac3eb807ca25301940c7816a9ff7194c7fd51278fd20312892d0a9052d446e88d80c491df037c06e873491ab23bc46a8744a23b019488e51238fb620d2890c18f223f03b4040c0650101447601f8078a1a3063c0768311105142ce20183409053019486888a710520a5400980072165434603287df1002434288dc7ef10a7232c42951198ffa203a85ac019018a42d43e043ed83e2024c1f6486791b6219a88bc24b061121d642b887490230c9c39a43ed87da06f442a88a71021430686080c48fd71fac0624ffb818a15ac7fd87e8a22b441c20550e9a1d20862889c06501ce028c03d91118fb61f9a887c11702d144362c8861d0be1442e30e8c9885c702541715109847619d2883c8e110b91f1e3e38884a20b162c84c47d18fa2223a881c5850cad44063b3878ca1ff23d444fc8ef113d43f626d857e91c3238c47047f18fe2031287dc899116623ea444c8ef111143e60c58370a1ef422c1b750f58ee218843d950f3908a218c878c8e90f1d43be2a5873491e323cc478908ea1db155c39a50eb8a96038a412c8db104943a640a87db91b61f6a871c06921c5439e03380c5218a05ba872c70f195920ce845878c905b20b4419833ea047013c81150e3807a01e2870d08d0f191f9647687e4a14b429419f50df91da20b286ec235085143063f488eb0fc5208607482f9067d1f2e43a87c7818a1f2c3f947bf904220a43df87c70fae21cc86050db8fda0312860d0c100f9436646d886ea1af20a44538872a1ab29e4541871d14fd434e08b90c2a1a301e40028168a19f028c19e90cd8fca20ce4768832a197027c864c54501c5431e86280c4a187430c06247fd91b61ff2862c7fd11b61fb2861c7ef204205a241cc7c71071430600484968ff323ac3fc50bf80ce00fc076818f217b01e4851c0c521461f5a857d0af104142ee0f78168a1730cbc1d550b791d62082406c8ed101921ae475886aa16b23b43f548139026086a856d0ad0fe1209e08e817e8fff1ffc4658826a16705a403c90b18ff242be47587d68fef23b43fb5015813e4052856c29521571f1c41448c591de2312854c829018a1f1c3f850a7867a42960628831214723ac3f450a19faa1e2a818c27f20613f663b38fd8909f1d8423286150b7d1f4e3e9884ea13f1d843cf509d84a609543ad50458c32411284dc15b036d42662d99097911e1e3c3e8c7d111cd1f563ea88f0810f021c0db509582f20eaa849c0af0a5942463b486e70f15423e3b387b2a11b0dc4845c8df107b23bc41e508991be1e3a841c76321051f3647087cd10ba10123eac7d511ba1e3a843c775210b123c2e9508386b60df2840c0e10c9941fe0978370a0fb1dfc3ae87b7077a1e7a83dc74306e141e63b3878ea0ef406401c50758cae1624457888b0b6541ce45887d120e3217c203506f8ee61eca836c215080d41ae203839120d32164423c8f3108d419e32a9065911223bc45650638ec2166430b81490b8120fe41f84070f9a2172830c8f111e620ea82fc35506e1417604584f0a0b7123c7d7505982ca0e4246bc8d70e89222e471888a900f1f444035057910e2276479889ca0ab08d433a50538f9a212c1c850518ba6413e443889391e6224a826c3df07c20da4176504b91c620fa824c033006a1a3a823c619015e08cc0ef5045846202bc0ef50438ef241060b285d4a07f0ca4176503d8f1640ee32a858591c2238c457457b8af6033c2c246a58ebe1a9281cc77307d20e3a81bc5890b610936126824b07c540d61ef83e3013a092c19582eca067027c2a6843b0a1940c63b183c506f540be607902d983e1b8c60b502b9c5e130471347a38f6a1e8a814c00700020c4414b833f104223ac41850278196033c325502580e612c43c084aea04701b408181a70119408646587fea03f0d741bd501d83fe192a80dc0d501b600e280cc24d049e1d6a80bc0730a9a12ba80ac54f0a19404e039879b0ef61df425b50118aae038a807c1230b5540363088528a0171d3c3aa85e2a0131edc3d150078ef61e82802c6110a59400e3ae87a2a003198c7ffc5490b053ff608483509ff723ac43f4ff9827609c401c45e7864e1cda2f0c5e70ea217827fbc6690cce1eaa7fac6610cbe1eaa7f9c5490b06032c3254ff18ec609fc3564fef8bc617843c086489fd7027c21a8fea8c93151c03984d5086612c2322c64901be19127f4c5471fd13fb6036810709c602327f5c51b0a8a14127f4c4dd0b053f9e144827500713f9630c87aa916f23bc45b4fe38c221eaa7f0c62d0bee14f43d74fdf89ee17d27eec123025607727edc5710af2038a7ecc78d1faf1ec47eac8dd1fa723cc4784fd18ed61e3a7e7c76d0f1d3f362ce859f00713f2e7e5871304fe2cba7e5c27b04fe2a227e4c25106520aaa7e3c61d0b2217ba267c48f099d) (ReplayFast.packedGroup 6 0xf8a2fbc62b0bed48fe2cd85c4a47b0a141c0523b8c1602e491cc1c903c148de3c283a8a46b16642e152338c42195a918c46b0b8d48be04581b8a45b0d541f48390a4571d5435386a500be10dc23d52298b321702913c61b211d489623886aaa44708d4212522187ca0f7a90fc60d243148764448621243722b432a52198392180290bc46b0d4948563448038a427185c2df52118c3e17ca907c08b09e5483645688af111223842d9873b0f1d482e0a985c4a4131a243438038a40f16cc2d8812f088e078c2969205841a156c32e52038ebe1eaa900c76b23ff1e3c8fed107080d47ee119822301c547e60aa8380a3ef05242e051f584fe0dea8f9c3e5080d47c612582ec88470d2421151efa21a47b645091eb91c21e3a86cc1550b8121ce2c585f4801f01a443990d92156436c007829690df1864822886ea3d3182c30251e78a12143421a9004a3cb10c426291e3892e47868a4807ca29f07fc085914ea3bf010407784cb00f9477630981e2a3b7452403d4f3f897e3cfa8ecc6410b4217fa8ebc0cf019a1cd2339c6730f4e19b28eac19f02fd474e20181eb22cd47461df8186a39f07cc1c48168a39b168430386370bfd20b61788243105942b60498069063607c485651cb83fa08f28e4c03f00f9471e347875aa38b185c3d551c3864a0d4221fc43f087a1d6a8e0d12708f5107e20f87aaa37f151c25851bd82b2185c0ef51bb8b3216fa8dcc241223a42bc14a51b786b60dea8dac553096d46ce037820701c546c6331823ca35f08240bf51ad864e0d428d5d1a107fd456e037915aa353143c05251a781ce00ec03c51a58c2a1eaa8d1c38507fd46861b183e2a33f0fd4071519d864a082c8a8519b84164042417c24305ca20bc13351998b32213a8cbc42d0929465608e8186a327449c23f51918aae45c2808c3332021463e2a984aea31b18542e0518b8a8e12ba8c4c36f107a216c202429d8ffe0a728c3c16b0f8b40843e25185841a06c28c1c4110f55460601b847c8fbb1f7440b821a90ff21ec43f517f80660a2a8bec13f04da00e2409c87b102545ee21984b6a2f3406414551778aaa45d621984b0a2e71d8c3ae83d4a2e30ccc39b516f885a125a8b6c547096d45ae1039169823a05fa416c30f105a0b928afc43309ae11fa8aac7db00f144ee0808523017544e6219847ea26f44e403e512990c2101a893c439086e1d6a85dc079216242ea892c33307fd444e33287aaa21f211c41d482f903a20ba86bc31121a303a402182f91ff1028e3f280a2a19f0ee411e50c19fee160a1d6c785074d0e961d28753075942fe177850f017542ce14d9013a1ae125a314c1f70c513fe604890ce91e7024486048ed80d244923dfc06b0f7d23ae0f490be91c7052c7fc48db862642ca46cc0912225235e3ae901291a707a48af48d180e64552467c1e9225123360f490d0919714cc89b48c3812244ea03ec06500f901e6032807880ff019403f407b80ca01ea0dec09303790a560348294814f024405340ab812202aa172c09505c9125e03584968147024405144fb812e13ea24ac06b0929126e035849a893301ac24c429980d20a6214ec06905390a6e034829a82df019c0b7416b80ce05aa0b6c06702d905a6033816889f3025c27c40a581220292054c091015123063ae910e917f238c46b489791c6225a43bc8e310ed212e471884a8f87236c3e148b391b622fa40ec8db103921ee47591268f7b23ac3de486391d621ea430c86310c1211643188449013218c40440f9916603e2458c8b31161228e45988a2913322cc44c488f9166223a025c8d1009522ee46888ba90f3234443c48b991a222e23e4c8f30f91215e42b88ce9153215c46148a790ae22a2442c857110921a642b8868914b229c4664865914e230240fc8a7103d206e46588a4902f232c40b47c191da1f023fac8ed10c91f3e476881a8e8b23643a247c991a61d1207cc7f501f1012e3e7804a80331f2400c47c58f8a00623e1c7c300311f063e080188f7b1ef400c516781da01948b350bb822e019c85d411583ce045284fc77d213d40fe04e903e8f471d743d150078eba401a804c75d20113fa60838fe8a003042c8004505813e141205dc09901751a9e3af86a686ff1d8c1bf43818ec60e02283c09f0a0d142e04f850a855701c415542ed813a0bb23cdc75d0f3517063b085c0896301cc258417f80de05fa0c2c06f0309061e0378186811b01b4046418380de060a0c0c06f03011ab63af86ac8d531d7c35446ab8ebe1aaa2e3c7610b8d170e3b085c28b7f1d842df45c58ec217121bec76306f90e0e3b1838286f71d8c1bd479d8eba1e723d0c75d0f411e7e3ae879e896701cc25944b580e612d2257c073095d407e3b1901ea02f10ec80b4fc980e23f220d1c06f03f6068c0bf5167a1d201e2413c1fb00de066c41341158126045288dc5230afd438e07790e2a21f1df43cd50e7862603cc201833c900307c40348389221d18a631490e702de18b4400885590aa0fba314c62b0c52446c1f744b780e612da8b2c64b0c9a16843025163821615fa42ac8a710a945863d38422901723ac405515f8226062c0b4515d806a12028adc1fb01c5456601b8480a2af05c40964fed894e17923f7c0531fd90a5e0348296818b1fbc0624115822a06f28aac10d22a7151c0715151821a453e2a480e2a183)) (q (ReplayFast.packedGroup 6 0x5c00391e28feb08340d7445588aa1fd43ec4dd780de01b46eb415d82c2057485a53a58efe0ef498a53a382ca3af29d0c1350b714e7e039806d1c6a130c7d5539d80e601bc2618eb7031e3bb29cdc77f076e4dc28c4c35523114e3e039806d1c721aec7135123a2460cfa7dec0d700e601bc75d8fa707121aec7c091251f794e2e9c5938e9cf3036c06b807300de193473c864aa7330f941d7539780e601bc9cac5990bc94e3e9c783cf00e23cac0378ebd27264e3c06c80d701924e5411e8ef3031e0f04487838907fe3e0a9cac3d3271d4e4e0368e34a7230854779538fa7163db29c6c7030f414e2e06d80d700e601bc326864b0efa39e62d085e49bc701b47074dd79ce639e46eb806f00da062c6f14e7980de39cc0368df49ce739e40c781911ce539e673c818d1d294e260c78ee4a70f01c4037877f270b0d8c1d5538387d241bc9c0c40526ff218447e537d8c1a07240ee537b907a0dc274bc6b51d2d4de63d5861726ef186423d53758c1a1eaa704c07300de01b47538e09031e3b7a48fc91f1222123c48a5373850a491e923837aa6e301c4037835b07554dbe1f3838ea6db01cc038936b8d0a1b6a9b4c0db0192160a827c58926ce413c8215367826a49d29b2c31111d91efe3df8296a0d707bc0f8906aa6c71d543ac825aa6c30d8c1ef535f84824d7618e8296a6b7125c0618296a6b3013407d808ca6af406c25853558aaa12c2282c4350a0905be0f7811702dd4d4e03381f50fe14d462d1934f88861d6a9a6c0c9018e10d402e80388337066c0c051d98c1613fc8ec534b88ee016c3555349a3fa1e429a3c711168d4d16335929f1fb54d0e60c871915b14d063888c16a67f042c337533d8e222ab299dc71117e94ce63888a48a66f1c445ff533587721092999c06f00da08ec0d853318ed21e2a997c599265b1e143ad532b8f721eaa8b6c4ef22da13ca994c77f07821e7a993c7850bc54bce39d873d25e519c63098670a64b0ed4841532383fa4a4a379c6850de5492e35386a500be492a990c36102860e0298fc61f0bdd4c7605c8308a63711742378038a2bb007c8ae531987d2101a98bc77b262b1edc3ce531381320274142830aa62309dc1c1530f91261752379c6f30d494c3609785b2a617027c04d860d0c054b8e06a80c7013e02649715309847610a2983c5730ce94c1604581b68e8b1d1444785b0a607223c3a253018c3214a297fc13521e743cc1b8520da41a195a97dc09901364bea7f6c7811fd94bf63079228a5f7184c11a81dea5f31b8435352f78b1616ca975c09f0136182497550598ef2416297ac7610f554bce2d992f186e24bbe4228890a37b0264016801d013646f40ed52ed8132027418452eb8b3618128f2c099013a0c2a501c53923c924be5018713125d4ba64f6870f14054b9e13b830aa0a7414c47b52e587221f4c47452e38b0614a2970c61f0be14b7e1168424a5bb026404d8613045e077a96dc77d0f3d4b668588168a5af016405d52d5907a0bfc1ba52d384ae09643ad52d18c9a032c2c052cf821a16023dec06904821ef2966c0970a7621ea965c31b03ee436a964c24104c94b1e02a92c581fe0c0c05d52c38ede1ec295fc109257707f407152b582124abe0ff80e2a5533d4c2648f66a54b151c2bf5289a54a4aa4957928903fa0f541ae83e5041a0ffc06980d9065e0cac1f181cf038a0e0413e826d04ee09fc01c92b5256e4aec65f92bf195a4b063748be6a57f44044748861080e2ee295dd2b925754af638b8cb6a5771da43c688e910c24aec2038bb0a5771c5c2038a96a5731b9c3718bdea56f32d438b8adea56b1e0434586d691e323c446e52b39f8a3cb435d8faca5134aa495283d506ba07f411e92b50cc60ffc06980d906560f8c0e781c507024a2413e826d256613c295ac1fd256a03841ff52b5a53e07f4955929301a60f8c0e781c50702068c13e826d0bc24ace24f8038a53f01bc94f52b18b42486286cc6130b324362957c1fd22494ab602f9192a5574a4c071809b07c54aa695283d506ba07f41648381039e49641f152a7a3fa3f3a952c1fd047a4a8e30992998eba4a628edd1db09294a26163838125114a8687f85f0a53f01cc2f043958a66130c8f08498871b0e3439e8394905b1c2c416529d89923ad294dc05b02b14a663da87aaa52f07f494744fb8e1613ea94ac1ef022e06f28d4c0e70076198c8d4857ca527027419580e2a52303bc03c528f864a0ffa946c7c10fb1028e03c80a30fb11fb603387eca517017c01c528987aa1df43da82d30f350b96187824305e20b92943c5410d62125a942c201024a061a941c553096949462a69250a18f07a4863816ca503412c42e527f83ae1eaa93ec3f106c60f72316c62d0e461eba93dc6190172078a93bd277085149e62ab85e6a49f08ec307924ea4ef467433a52758b1216ca937c58924dd49ce31090f524e3195c45888faa4df43d42d9888b11ed49b6309866ea4d70d242145269879e4022933c27706f549963db87aaa4c7183c2df52618b42180292fc5bf24bb1d54352525b8b36213a92cc32b07fd495e2cd85bea4ab04042c052538f6e0f443cf5251887612c2927c6750cde10a48ce8424890702e4186447988f2008c241524d80b2147c925c43508f549263cd874f0d4d491e3ab86aaa48b187c32b52438c12166c2e0524186ba) (ReplayFast.packedGroup 6 0x379c9ecc5cf13814f5e06484b901b615fc039806d1c4e143c039806f278e148c77f8eed1d6e39949eac0ed031e00fc88e9111014d4f1e7c684cb1f594f1630d84b901b6032403987ab277e4f040d493c70cde160c9e253d3897e13147ce53c5923e130c25f8f94923f36c42648da89213186c94f806f00da37dc7178de70ca6173c4dc4903866e0b3c35e866127891af6039806d205638da330c4c3098a3eea32fc4b9123e1af44818909098612fc32f8660a7a303b40c781e90fb94f2e7a982cf1f39197e9e58f9b0cbe3e52330c9031212198435e47dd8fba01e2330c4b9097e4f3c33087aaa79f4f046d64909923e1af44818661121201cc25c8fa71b6613247c693cb0f55242635e890312121984039865f1b661eaa484c0731f5519860398909273e3d6c9e286611f554f1603993af059e3d029cfc4c3098a3ddc3308fbb21a23d9a7bbcf6d1f820b3c7a249098972036c064807100de018c0778909098612fc2628f771ef63db47cd8fb91d7a3f0416486690afe3c0c779850f0a4600fc0f4848d1cdd3dee3dc80d901ae01bc33286611de23aec466838507120ffc7c04f779e561984794490980e63d6c9d9890900e63eac77f866105924eba484d0a900e63ddc7bd8311121223aa854c07300de3ada7bbc7b921524e7c7bb8978a73f01cc7bdcfab0cca3bb27bbc7b901b2035c039806f08063ddc1ff8385119a3ada7bbcf770cc23dea854c7b50f7201cc266939f0a6e1994506897914123bb42018fd892071af448f807300da4f147138de300e601b481593930972337c7178e37097614cc70f93cb059237f43d5807100da38041208e3700de379c06c80d700c61ee433282cf1bee380c0f480f50622240c70a83ff070a0a54412890921b5240e18881e900c60e242018295120642a29e6c8f122014f2e015801b0b7a4f26308847aa78b1af49e29392891b0c4412082f911e6029c24687e7104a0a5a9e3c06d19bd4f160368cdf1fe94f0e419905ea78300ac00d87610ebe11fa9dfc02700361d8c3b08158a77b07249b053bba73a1e4235ec6bd13b54ee606b80c900e606a411e81d50802435c73253b791be4ed641e905ea76701cc0388f22a75f3e9c2668faca73b237c97ac8890b71247e0398e8b1bc213147488de10972247c9b48f3389863a3248fc4b91bc212fc2618f331d1e3a3406d80d700de01b43318e891cea39ec0d8818f123e4bd4921864ea5eb00ac00d86f508fd3cce74792fd1d1a3ccc015801b0cc23a247f2847a848f091c12287c89c3b1e2c3e488dc9bc301b46ec46bd8ca200346f086bc8fd712f470e46bd8972036c064806d0b0638ba35cc6850d4d05763aa874f0bc9046618880630fd61fc49b287c121561af435c811902360a543e4815d11ba1e2c4914de1a5ea1b840068ddf1bc14dbe18d913ea1a30b3c7a1501d852e0e147de4de1a5ea40746f0800d09724e2c06d80c900e2160c79482c91e0200fc12082cf1e8603bc1888e6d124601e48dc83cd077e1f5c7de90b7052d39b60388f29062201bc75d80d7019206240c78ef1047a075420090d11cd94bd600684b901b6032403992f50b063e9a97ac4c5001a12e406d80c90b063eea36ec83d06e91b6636e874f0db1431e30a9228a03b003425c93691d193cce015801b0ec21d7c23f8d0a9d9f00ec85e4de1801a12e406d80c91bc13796755818f1dc537862c18f669bbf40ec3c8420f89724da2006c073041e00347ad455d8fa240da006c00d01b6035c326939e801b163c264820f097200340c48ddf273a035c064823d03ae107490192f50ab9377e006858f041e01cc0378ddf031a3ada6efc20f0f9701cc745473b831e39d22aec0730056006c3e5400d8b1e1324107855f0ac612e4039802b00360034490873b0aba1f2e23f8f8c8e77036c037806d273e06c4921901c8abb157426480731f19157626680731f5a1724351807300de01b475b8e8b03623bfc01e8113223a1f5c3ec87f90fca05ac0f78ecf03a2029473243178ece1eba006c58f09921334107855d0ac612e449085c900e600ac00d81a91f5a3e34776800d0e7611fa006c06f00e63adc0f480711e461a8c77f911d0fae1fe4467816d001a045c1c488eb1d9e3de418b83d91e651cee03980711e4601bc75b85c901b2035c9cb8785218e0f341ff8f788b1f083c149c06d00e6389a107c55d0ac64e2c26084c3097628243c888df11ba239c4448fd3108e22c410789ad206e16e42d886570e761d0c2c7858d1bc61f2c0c5829312411f2e484807100de01b40318ddf141a1ecc3d781eb06361aec3e5849a8527062448481e90fda05ac401887509360f341df897912ca0a4c9b7420f898601b4707855f133e4ebc9c58a0909821e4447488610976130c2ae8563041e2424038806f00da018c6f38e011c3e11c44f483cd07920b3c16483bf12f225347018dfd12ca098c1888389214a07a4203420fa75e4e2c50484c10f22239c403855f133e242425d84c30aba158c25c80d7019201c40368921041e380470f84710e0a0b3c16486af1c0637f4188824111da07cc0f48e151bee3776207823c841f01c4037806d1bbe37940cb8471041e1c1416782c90d5e37846ee93b184824d929d7c4c1098601b471b53ada2061e429d5c43109f1431e03183890636240486353a9907a0dba9d3c0d70192062411e8dd6a3c7))) (q (q (ReplayFast.packedGroup 6 0x1af47ca85d10bc2186c3338ddf11a6246a333c06f00e6178406d80d70ccd234e0388f290056006c23f83cd077e1bd44af8fbd13ad1746006857d098612fc7ca86bd098a01dc09784b901b6035c015801b11a6123c2e785d11f721e2c32388e7248622c423f86550dea275a469c0770afa063400684c5098604bc037806d137224543c881b111ce0834458865c8ccf490c325458f87a627122bec57d00da01dc097806f0b1e06c4490458f897201b400686671c5e12ec70f858f1206234a2c7c0d700da01dc05281130afa003433386bd1c5e14cc6fe8e15120203648d180a5001a199c35e806d1c5e01dc089857d0a6624046f880d70192375411e8de300c6430c0fa858f077e257a6f1c07100da38041888de29be301b46f84dfd80da37540388e0100c60c6c1c481f3218637c607b8de3859e380a6eac091012637540e88df0920301c40368e0100c610642078e031c2a0c4407b838903e6430c47f83bb1201199e2be800d0972036c064858300da198c94f8e350b9e08bc48a457d80da337c052800d00ee04bc25c80d7019206240c58df71bc6387c25d8e2f0afa08f433486670cc6171c94f8e350b9e269c2258fe5132115f620e823501b603247f2857c9bc701b403b818b1bee062466f80a50972035c064802b0036378c11e841d26f1378e25c890300da01dc0c58df711a700340368cdf0f56199494f93d91c69029603b806d014a234c0c68e0e91a701bc75544878712256a052c06d014a383a147c0db0192446a052c0a501ce003425f84b901b603246f1857f1cba148c7a940a580ee00f403c8de3014a0a3c0378eab00da003403b812f097201bc0da93690cc64a7c7b685cf12290a3e3eb87f90fb201dc01e800d025e12e4038806f00da018c0d788ff090e3b8c7558f0d1e66234c0f481131eca14e4218828e890f01b403b812f00de06bc47f87d70ff21f6400684c3007a01c40318ee11d523c2c46981e9022605ac243848b051f0a3c3e0429383ea173c0b5428f851e21ea052c00d097e3d4a006c0731eb6003414980731c823d0425c8eb92782003403b8293007a01cc015801b2152063408980a51cca4ecc87187d90fee1f3c1648eff048237f423f869105f6099a732c0730972036c0648e6d275e3fdc2be40a5a15204bc25c8073014a4ebc7328f33031a03bc06d80c900e601c40318f231f420c4487187d70fb21f948d48ef11f553cce015801b0a363fac921847a814b42a40c680ef007a12e403993b321c61f643f287cf05923bfc73282410056006c05282f90a1e099c348847c9de307d49664eb9801a0a4c0398f3300e612e46d98eb89c833bc41678e409f173e2c26484cb1f513e2e7c584cd1f1d3cce7c684c91f4d3bc6167807309724ebc75cc0db01924302736d3af0a464f1a720c4b900e64f046db87dd899636a2006c00d00e63bb210dc1f326dd0036039806f043600340f48eb6801b01cc7d3829300ee0644076803d001a1f726fec5ad026d0036328800c9bcb064401e8de183d2459a6eed0e30622428a10dc21b03d201bc03981ed1d7234847fa820e843712e406d80c90b060a4c03b819101da00f410d91551029086e328829300ee0644076821a801b194c0064909a53e2712483c6172451240e015801b0c1e4f22475c6a510531d542e247eb80e601c43c086da8f9713043f540a785f2029a3e3c6850d4919b644485b48837106c3d5465f8f8e15a22dec241052912363e88790891301cc03787550e9e17a208cc7590ea617a203bc0770c2604620ebc7d10b61046608c80770972036c06486190af9046603b865f097201cc015801b1bc6378408c82931f4e13247c685bd26ed046630981d70d7a186c94f807100de24242618f291d763bc40c793d721a101de32f861b253e01c4037806d0f9612346f18de100ee0a4c29f86bd1c0638bc6f38e0101ee0c442e7890505924d4c6fe90ab04820a541c283891c2a04649ed866a8233035c06489090352377203bcde300ee01cc9d793b30c3601bc7d38f411d6e03c429a831103ea0b2477f803f02324ee47768653120e23aa08cc07300c619b40ea8e6501220be489940779bc6186c94f807100de14fc33084c509863ca475d8f43059207d42e780ef27ae3c04482818900ee090473693650cd612243cc8118891b1f2c32f84b901b603240378063120637941078829097e13149e7913f1e663a8c75a8ebf01de0b247fb8e9d0afe3a6401f850f0a4607b42468e409e67197c41485cf0c363cca89fc61b253e01c403793d91d4120a603980711e4601cc0378eb70f9601cc7a08903041e01cc414818f1b663fdc77648298622240c077865f03ea083c414913f070a01cc6d98f790f564f6e06c80d70f720ffa9ebc53f00c607d42e7890527ab03bc188887b0fda1f5c00280789bcb12e406d80c90b06240c0398de50cbd3cce94f89c0920701cc03693db1c4d1f2e03689031bb2240c3e584c51d220b3c7424de180e637847998e8a9207197c03689031c1e378c25c80db019201cc2c18de59eb6378c30d929f097201bc03684bf279e3aac2e78ff7036e379448a4de380e6378c7ad93c589863d9a481d3c512051af633086bca78b197c9e2841b0972036c06c80c900de0b3c2c1857f05820d44334850f05de4f5c9ed93d3098a148c77a8ebf1e0a4f5473853db8cbe186c94f806f00da) (ReplayFast.packedGroup 6 0x1da470e425984b2092c35351ed8ece47b498f53f98eaa1d3c2ef46f388ce1bca83dc78f11be20f4444907aa7ef4bbc2d953f5888e1aaa9f9c10b0b054fc687b8790a7df20fc82f53ed8dea1a929f5c3e50f614fa622385b6a7cf1bfc94847c78de21f1a934c34924d14f9630f904ea7c70ff41d453e185ba0c0416d53df8e3a2f9a9eec71d188d308e30f862118454f6e30f8c8aa7b3110401a875d0efa17a49a8836302fd4f5e38e8b28a7a71b7446f531f8b164c7a9e8c5b10ba612ec32a53cf80720dac481c5a50eb519863308902a0af4c7c82b85b0a7972f34624905b18554f266408c67193a18ac38e8fc2a78f03dc43f52a9a552383a9e0c3131ff142662c49098a773425c2dc4df19be206da1a6c34d061949963ae9264a76f037411e48f191e21e3a9d9c48f0d7d4ebe33e871d0e194e7e12586aaa6f344043c5876b16254dde36f86d70dee12ba9aec34906194d5637a86a6a6671c3c65a50998ed64262997c70f18d94b4602f852ca59b11a429652cba76e3f3a448c891108a417a964c475050e1aaa960c1f901c54afe23a852ca5731ad440152b184f61aaa952c00d12714a4613d86aca51309ec353526d86921082934c27b061926060068980a3b71bec36c51d5811606c28e9d1a9177946e653c8a7f14ae2a0c82d8a3ea3531c3c5d851a386960c328bec70f192d416e38e905aa2cf1c3c62051559cf63a343298e8ea27f2ca438e8b34a0f741ec2d9513d93fe1c3c4f45133964a446e3878b2ea1c709f48be4ff981d23fe2868c0f70681430603492caa1531524968439581e20e524ebc76b13ad24162ad89048fff02643ff40a78086029a3e5c4c50f95428e9e993c6a1431d84997503f845e49b2815c03f2591407637192c0a02304349524fbd864a4afa2fbc5910bed236e07988da91b300ec46c4f018c1a3c0276bc6091dad199e97e86669f67186489e419b83f6066a7d0c3e920dd3e6e30692b09187039c4614f8f86ba0f727bdc7b525b53dde0a393249de33bc479f80ba9e87015c1454f418a12141c22092189e7f00840118f3385da03842834f0b8d761efa780c1c90c053bfe0e486010eb20f8a778c0cd019e0bb401b85069dd71d4c1ee4ee18ed6425c9b34671846a19c276bc1c911a53ae6378879a9d6b0d8c1d347e98e0649a2001c7e9000600448ed4ea98eae1b6a739c36f0e8616c2736c0ef0f7d39963ac83aa9ca3103c9444e41832200f48e94dfd86ba0f7a6f8c185232a06e26f1c2f121cd377e2a88733865a1cca3dfd1e30f7d3776105864a9bab0d141454cc197b632c438a8c1897b71c443878c0e93af16242eb49b99ce6383a4afc60f0b81246e3ba876b0ee23302489c7850f0612ca482c4c31f151986330902a920738dc330c661275d24065f092b917b5028e01d80a28fff01b407d901082db1ffc0b648f384820c6c14a48d38b36180245ac0eb0a6e23ca453c75b224e2036346803890071d9c85087ae8fab10cc8c547318d8a4d52273c10709ce0232397c251207d028e07380a28d7b00f49484397823a0e5c8ea463584920aaa147c72f01c21cc2052c7190acd01de35d935c801b01bc25c800d014a18d42618ebb26d202940068077097201bc31a84bf1d6a130c75d828f025e477431a806f09863aec6938ff68c6b01bc0368de68c5318640f145d18e961d1c2f4457d8b1616c2245c7d50f5d0fae015801b0a5211ea14dc1e901e61fb2107c58b03ad029603b80a5001a04bc038857d09860634107829b0d7a3ca41f59333059e3d0c07790e306221f5c85b82c91e0246e4120901c87d712e4107800d0afa130c25f829b1f2a240c0388f290d7a01dc0c680a50ba23ee41f5867521a201c4794818d022603bc87183110fae1fe485b82c9239e3c047c091b90482103c80e43eb801a130c7bd939e8537083c03b857d031a003425f803d022604bc038806f00da018c1f581b111fe1744314829b122a4bf431b8913124a24642c585b1110e22742f785f10a7210c40f7816b0ff6200c40687c110ea126c3b78247022a3b5a14dc0770afa0634006806d025e01bc1f581b111fe131425f807100c6122c14d8f1f27963bac79f80ed03d2377214dc00d0916123c10780770afa0634036812f00de0fac0d888ff09721314052807100c60a3c31a8e511dea3b5c07382cf1db6438c18887d7216e21ec0b3829a8c6b194401e93d08c5312e400684bf00ee04bc7cd8f33051e22d22e8c61b0b9e4a7c48a43eb841e12e4006857d00ee0634089812f0cc64a7c2e88f33051e0fac48a85cf116917461078663253e01dc2be818d001a131425f80711e3e3e6c9e593d71e7d0fae03b812f041e4ccc331929f041a194425c800d0afa06342628113014a018c799828f116a07d429f85cf0526174448289711006229c3c886330c6a23a4430840708160fa41f580ef0c5122d600684c500ee00f405280711f823cac7378fb31eee024421890e30fae1ef41648f028ba3173c2c7420f80ee15f40c6800d014a1744107861b0b9e4a7c2c78914841f00342e888d30afa01dc0c684c302260294097807100de01b49c589230362083432d88b510c2083c35e8f29079a25f41678f4321c61f5c3fc91cf080d234e4ef88d32715174625c80db0192160c2e848d38c36173c94f89b88ba301dc2be818d001a131426184bf014a04bc25c807300de)) (q (ReplayFast.packedGroup 6 0x160aa7dcacd163912263258488a9ef01b403980c901b653daa7cc0d905d953de2c084eca9eb07f40ee54f38c2e171aa5cc3bb297153c61ef83e1013a53a2a77c09b013a0f82a76c0c701a208f48de54eba9d200e40e2832a9f033ba47c086531f0553a61b4836b0071539e04d809903c1390671a8ef31c823d1259bc76d0ed62cdaa72c23d03bd529630b94a50b7d538e0ee81e101fa08f2a52caad0b3a1d643aa8617244a40d4a52942fa85e14aaa70c52b29bf04042c154dd86420bb2a6dc2810d5153663b5876d16a5535e0e983de8c8f038432354d58e021a92a69c4350a0d2b763af83690d121d6a558cadd0e221c4c5584add95ba1c6460e54d1998a1c4c57054cf8c3a486c7e3534388e22ab69a187110e262ab2869c06721a553362af8bd4a997157c5f454c9991a1c4c5644adb99861c4c56f4aaf955e2b6aa63c6f10f4153169a187111809530e3898a90a947185ca5154c18f060aa434286f50dad4c5e2c38743262d52fe1a9836e9e831e0c7a054bd959a32829c0d3810f6152ee1f88363075e3ad41dd8180a8bf1a94a2f86aca973303493e83f103a24e7c1908420954f1c4c3888aa6a96f1b8492f54b58db61b5c2aa84aea95f0374105904ca67b4cf4a578abaa9671d7c7f25445a80a0fa49c0533d80ae52bca22933ca95f1c4c02b54458c2e11c4a1c85bf0b8e14b40e994aea62f41fc2e24acd8e262b322fac1bb0be9415e1f8927d0f0a51123e3c6f9262d095e37c900680af529c3e38435088e015c27a825728c232846268cc5191a162c82b54b190b6102a12bc50b0c1a095c77853d985f63bfa3e3c0570f8e4c7e3068ef128c2095a3e3c05729624d0c650875f0c321eac62687c70f6e330a3e3ccc50f761f1c81984f5191a2ef465d861f263e1dbc45188fb0f663e841f28b7106c61dfc1ef83dd03820714397939f1d6a0ebc07083c303024f6428654b180ae328427a8c4d191a47b466254af8eaa1d6481a86aa914f00e41b488a680af015ca535455a4fa0fc4a2a405780ae11c49a1405780ae52b6304925680af529c02b8471086a142a02bd3430c2a015c2df54ab912e228202bc61527fa027c3aa859d0d5614342a2852d00ae3f34a52824ca95332c43748be8a94f32c438b8ad8a94b074c2e35433a8660dd2a51c1490b8d528638c8aa09597302438c8acaa857187ca15549f87d243d2a4ec7830d1a1d6aa4dc62b0c3e319aa4cc215291d0cae1f183df06560bb2a4bc35521e552562af8654a92704bca1a549186c64282631c62b18c5523e881878ea91b10d4a45c05d08f95226097905ea90f1a2413786a6a90b1e043ad548386c60fec1ee54818e222feaa3fc05f00b61712910c61f114223dc9088abfa11e2ade0dd922095671d741b1877f0eb52a7655f8a9d156e416c559539fa73e0bb23e6c7cd0f1951f63898abca3130fa48c4534f866e4d3aa3dc4410bbd424e30c9092a8f304d42d95477826a50d29cfc689273d51d602f847ea8e723eca38c71d0ede1eba844c35511aa4222568c2a915a151be3888c00a8db04d483d546b8e8e1d2436a52f1a5e216e2a34c48f0dce1e3c47288bb0d7d519e10691f2952b1c3c54a54658cfa4f461aa87770f914ece33e871d2765485635686a708ea485244cc8b11132223c3b893d0a8c73bfc17d8404a7a3162431093d0a8c3182ca2384ff03923bc430087550eb240d41ef86ab0656147c23a82ed03be50040149322a8bf1d5c81a4b3196621c4c545545d86c6516e3c183aaa7ef16249fb905ea8b3044c14d545784c643de87b8fce952b1c4c54a5401815e077ca0081e0a8ab1cbc75a54458e5e5112a29d2f126cd51161dc8eb4a69f0834205479d87821e727a0c2a922893cfe3b494449e67098c77fc35506dd3bc63068efe960b11049a74aaf8e221c4c5574a858e261c445424265903a099212bcb051e7e3bc4397809f1e8207247cd81df01c2037c281901b0c02078482682570ea205640cd81a9045a0eac1ff4aab8aa2038a554caa9155530361b183f107bd2b463c18eb495572b4438b871515552b4656887191819306e097907a95b72b6c38c8c1a95531c44387871315512c1601980351e652a1e543871916095146388870f17e1513e15486daa0f74bcc83d53ef87d24fbaa26d44b192a1c54604544b8e221c3c60354498e221c3c5c054478b52073430054458dc61e3283ac62120e9510e3c086d4a88310ec2a68506a87f1b849e65129a25223f2a1ec27b060943de1aa90f682571104095901b0a1950ee500870f13d550e630a851b0a8a16fc2ce859b0a1950de2a28582a86b4f4c3c753d7a7ae3f62a19d08b0f2150c63748afca85f14342a2852ca2af04f48ab542d81be0ffa2c2c5850f1550ae3108c5aa8531854239920aa3d71d9c8f5542787720e92999d33319855096006898ca54f0fa4953542397da32fc3728cb6a437227c90d5421806a008c0ac541f8b16507605c92070f21506e3878c86a8331c3c65b437386aa0dcaa0bc4671f6550562ba80e2a82702e493453fd80564ff2a08c20d080d503e2d18038a22b44543c753ff8b164ffaa06c1352209502e0bc85e0a813083493d5407825e49eaa02c77307d21ec2a01c21f01c550061158158a7ff1e3c46f8889113e16cc439812f037607829fec0db0a194fee221850ca40f186446f88e7111222c49034e1d8cfa) (q (ReplayFast.packedGroup 6 0x21bc23a84ff23d216a406d80d508c200e43ac83e304b21b843a885530aae1d5439786df08ce161c070904d07ca111c30d891316624de49e688dd165a2c045898893210d244e4898943153a16c4443888b115e3f4c32b820d03ba04bc97987b3198d2a765ec8ca91946319c82d8c9c9287315c9e58c4e92271e449e688df11ba23a441e8889112621844898407041a077409783710b6a1cf45e78c2d210a312a489cb9d16fa421c5dd491181a252ba437c54909fe1492364d4611e011b0e2a7864c87d700344884057a4ae015ca5986c9273e1b0c1f5841110dd0fae23a846708c2186492b802522aa0f741f0836906d653a40e9901b01924ff42c183ea90df52cc2308475153a21bc013806d00de2b72437d4b308c211d454e89130136034406980d510dd244e23a846129d600cca5c46c38c324e7c364805708ce11d423094b329ce1b0c8aa940108224a9445346c98c8a495c02b847508c252cc30c875f0d461b243dd8b1f08022c2c78189131eda104420d802512863d149f28f2b21ae1d4ca6b8e6e92272c7c58587bb0c8a18647479401083a104420d8f8305a63902364d25700ae11d423094b3273e244c361900f153a1b249a193e5a01e1a7c3af875b06d60f340ac402581360094a784a9d845a105c0e78159004e53c2364c47508c21b2454e90ad065653ac0e292851dd701b456ec1b702b12a761b5815920362a7421082d1036e01bc94294f0953b0fcc1fa83d7232a21bc4dcc06d036d1b269a18adc8d87244c9cf805708ea119c23094b30c32539c36191551372107420b8eeb0d9126e602b846108ea1864a7386c322aa244c9cf84672966495c4dc841107ba53a44c0800d13b60f344c18955130a263c9f28910937318640ee928508ce11d42308a9d0d921d3c4dc86a6a2ab0964a7c49b98c32539c23a846708c2078c2919359137209bca7580730cc22442365cfbb1dea194c7e046c98c32495c54e94e7296652eca7594f9004e032406d93fd26da16ac2c195070a52375c0e8841707c11b0e30c94e712264e7c322805708ea119c23094b324ae1a7c35186cb083a10440ee81e312860704057924d0a4645543a987870d861b241ee85592a1253e28aac64524ae52eca7589db130200341e6950122a91b2e02b86a30c32539c489875f273e119c23a846129662a74365841f0462105c046894305a952ee01985ab15b9250e038872f114f53a41ee46cba4ae119c351869f0c32539c322847508c207744a181e30382071494280af249a148c9ac89b92a0e229c3a986c30d921b2c2ac94bb2a1300a412d82eb01c5229e3af8add114e406c038807301b21cd436f55078f0e2b74a5dc92129d5413e310904e953b08b40ee92850365244e9cf925700ae119c23a8461088e0d8c606927d215a07040e2872f2976244ca7c82590dc2541c0978a9ca9f353e4a755507981a07141f883b92a1608b421082d103712a7660681c1038a49f439794bb0f061d94a83828f189a1c4c54e55078b72223c473878b15b5541625786d8aa0304d448854b984de48529cfc7bb296542b604d802f0655299e13794ea80af52e48568619285e026405a939f0de6015ca5992570f7649f43c3894d14cd53f60859092a973015ca8386870d4a1aac16494018c8a2c7c5858f6ca67b0324a82516da55653f42964057a966186492b80570de61eec856942f013202d49cf927d0f0e299c036870122d946e61e681b6a15b1a1ca6a4a678c3250bca808099016a2b74a7540578c8a52e4856803529661eec34386ab0d4a008c16482b305960b1437a86e124ae0564018805714ce08c420b91b925571864295852503a2160c070904ca37340cc99e91b9026a3a128dcc28f2371299e01a950b03060a3c015861903c6077421089b9015e06ec0e0950d07e64aac27e85250ab6299ca0094d98ece1db43b48b6ea15b1864a178099016a02bca8294eb0d121a94370939f29d20f8c0dd94b30f760f7420b841124ae540456e8765297249f4019818302b24d6402b89b9215a14942ad940114cf299c90d8a58a8031e2c47388b10caa53449e4c6210c3e317a856c64509ea4cf4540878b11be227c4398a6480af1914a5c94b30f76495c30c875f2a0e00c401a80230d0e056435286ab0dc21bd416482b3058a0b2c14795092a16060c3c3875b2a1a0774a008417209a038425a8583088a4cf402b90ad0c8a4f2465450ada9b21e2c7b68f671ea63d2c7558ec91e1a383c74288dd0a6a03c42d78247071242b2a86c02b006218640e083d707b6108419a823103a2038c27e852aaa1730341f881c103020e92a84c035006e18643ac8441065614ac0e081d1030226e453655078c3250bc04c80b5015e5414a8194eaaa0b036c9fe85830a49540e344826f0d554e7e9cf80d905d653aaa80c7550eb216ac35581c5206952e6a5987bb045a52e434386a50d560b2416282cb084206e40db83f107ea4652a5cd4b30f7608b492b8619285e026405a80af2972250ca8085250b06036c07080df29d653a49cf80330d120f741f181870d4a1aac20881d3059606d2a80c619285e52e405a809927fa53ac3448add0d4a4d0e37a878692873f742d5494192862504a755257a686495aa52d4b31559486e886861d2435495e30b9257294953fe36d86d5054e1cd2585cb0b163218745894b0b8c42187c58554fd89fa) (ReplayFast.packedGroup 6 0xe04355812f27d10f5e1eb8a868913123c7d644458252060a1e3c10b047a0ede06f8580849b2ab4a59824d0f12015c1ae90310f75093612683d7076e0f1c58e8ca313b21bf44438aac878f0edc12683d7155a119ca598259078e015c50288a0878f1edc22243b7849a0f5c1e3848904b20edc02b89df11431c0444343b7a966119c37e87b728be1a9404d86890d0e0edc4a0448994ce0f1e24483c729661edc45043c789120f1c450c05706ba40c21e3c489049a0f5c37e83c71509122612683d7153a119ca5982590f76111637e945f0d4a1ab404d81c503821a1c244844511422c2c9c54a9d955e0f5c542835d079647d2445c27f0d510936126805706ba40c4445489d8b461d6a445c24d273e2ab2443c35d159607147a290ad088a1a9435384611fcd093637f83d718ce222c30c825925c640ec23083b729f6495c0eb888b0c324b8c81d84472992162c2d88887113a534430f8a9d271606ec12643b7a2aa0d747c783e304060714450901f242a0edc014905a914309d482b8fe69117299c92b8aa5298a0f5c5438c67209a495c833835d2012411432281bb1562187c54e8fc11142227c44588ad166215f2833ca9b0e262f12826d04d0a1e299a826c50f24ae4134552500986ba3d1492b90450382071485684892012419c0149057a736416a826d04d20ae1c44a50506788f63f9c35450098b46402282dc35d215a00e4a7c80d907fe3e3a82bc50f1222187c558504d8a1e5312804c75f0efa12243ad4f4582a20a241c04e41a43a40da633c3d70f6e52cc54383c78f6e0f1c80149118896157c833857c87af0db402b891107ad315e1e8900892231edca52486f80b207821ebc05724ae3d141eb860d0392390430d891127160934437900f0eb2181404f8c5690df072463343d79e8a0f5c4378aaca08b244c1959035004200dc23d86a89fdf4c6c35248a387821e82437cfef1e8a52f4822925704b2228c43750459fde3d14a5e925706c62b2c451c1bb114540ee12c8619267a11143524fef9e8a52f47f7805687af2ab402b877b0d0a186412c86f30d4a4b8c1eb4fefa0762ab492b825910de06ec0eb94d12992187c54e90ff1fdd21bea2f824d08c221ba81dcaad06c62b2c0dd8259215a495c0eb94d12992187c54e938b1142111444586a5088e15f2807c3e324b20f7a451c1d729a253243898a9d0c3e2b5c45194729fdf2dc47d08bbc9fbf04d4a294c6786c62b2a19cc33b0672031262bc91318ae319a437c0d701b20ffc4374f458dfe015a364c6c90c364e2c37f824d8c32517c233847525c60932781c13506e93bae2a785069cdf112c81b4e418392183498f8602993b1684a5a4c67a49648ac3024c579596517c1b4836b26352e763c08b9c989f0a8c36d4c4b877e42525f9c24b29b92f663c18b9d894e1b6a596c76d16592cc62638654965b425c2be4ab9a0761e3a552caa50e321c4455c4aa597e61c4c5524a87950a2a1a520c13514812c660ee81e101fa02ea589c58b1fbd2b36010803708f52b2e48990350d4d015e02b8aac957713dc8f64aa78c3651c254ec58b25c1299e5538aca89fb0a0435644458d121a1ca7543d788c20f5a126c9130d4a1a9c230824d29d5104623086aa87af1bd49b68a670d4d08fe92b81d7989a1c4c55d405783ae244c02b846729a9015e9cf81d7208a186402b94b324ae4b8c11f8f9b0b42476432186050b061404401886f07e6104420b80e3236607740138eea847f18649cf92e303ae303402b94b324ae096411f86e10dea0f5c222844708c221bc20b81dd025e2b6ca6c939d0f15111630c92e304b208fc82289130d564cf481a82c9058a1d643a994e9088a413421080dd01c24aac32590330bbd11161f983f501c613f422243d787ae2b6a11fc91329661a943538461206a21bca748411082a08fa1ebc6e10dea0f5a401c619016a4afa0ebc057013607240e081c504b212240eb86a70d4a1184137901b29d6192c94f42598c32008c05a8475285d075e37081c9273e015c92b848903ae096422386f520ae2b6c1eb94d90f16237c444857d29910f5e1eb94d1189a4f74401861f18650f5e5668c3884b3072404d86190d561c0416482c504de4cf421094eb03a253f48b641d780ae1224370809b273e52cc92b83e507b20f5c2088415153a111c23084670d461bd4589828d03ae2cbc56d93d71669075e1f883d707b20f940e4825915b653643c588dd108e075c56e858b16b92c4e12d82d500da53aa12cc25901362604a75825b051a2c4a0ebc1d70f21123624685b496271e4446e8847169a2b761aa876d071d2a761eb939f07e6015c24486e10382072404d86190ebe1aac12e87010dea09bc99e94eb0b461d6c3b28a9d088a147430c94b3273e105c0f1812f07ca13d40e4861924ae2b745978b0916664f5c9ff8b1895bb50cc56d4445953a18642958445015e454a54ec6192126149427e80e2891307140e081c901361a24343901b091253aa4a1c8271fdd244e3ab8689065521be1ef83e1004a0da4a7c4259a8fa313a11fc06d00e20b7202bc0570392495c36489112966186432680d501b60384297854909fe154c2ab886f209a47a423084750eb216a401c83e3047e1cbc12c8c0d0822105c20a81871d923d9c7b88f351d563d6c7868ee3012607bc07a86bb26c9096630c805724ae1b240e489110c9a))))) (q (q (q (ReplayFast.packedGroup 6 0x3c32a72c09b01325392ab3c099013e14aaa88c09b013e1812851d0a31c3e544471b556582f60572ab1c17b2ac31794a8a85e2aabf05ec1d5555d87520abc1d7555b8b9e3d6a481d3d5120555660b883aa910f1d4c443555788e21a92012c09b013a034406991ab004931cea748039027207142d28c72aaab1e0c15494b4aaa703ec05d55518d0e118c352554f8d5a1a9c343847a83b7076c94281aeaa9b1d5c3a783a8aa970a8412d51dd846a4772aa4c58b0b6d551e30d866e841f102c10755458f061b6a787c4771e1d550e30b94e7029253b2aa0c68904e61a9aa9fc12303c154f606693b6a937078c0ef811f2535320602e8158984b526c6128c80aa7700e40e294f098e705cc09648b586c64242022c045116922763c2889c9237246c63955398c3e2afaa80c2892a0154de0fe900eaa6b0524921553388c616742e25531813602741f154e5818e0344a724df7813e37daa97c20b07bd54b62a4864c993b1d4464e532d8b424cb2a82d3bb2a0954ae8b28602aa533bec72e82f91e69549e1008180aa4b0d741be4e7b840204940bf4df7886a00e26ecc50b0d0e10d4355473b9bee39ec39d8dd8aa47044c0b54df79bee379c0c88e989bef062c0c68df6aa430eac1d3951f840e060241fc83f06dd42b606590acaa3b051c0da551b9cf24a7aa8cc6c30c09545e9288eeb0bbd54562a984b0837f06fc0ee81fb025948b63b9922caa270d6c9964b7d8a021492107cb7d041d544625e8e268a0f1834283550f9e9654367b687ad1ee1141e2d481c70a0e542e77586048a0f1834a1986010a0e071c80d510f9dfe443c91641c383861802972c76725ca41e2a55d4ab1d0d54067f394d52a0154263c193d50eb5541e19186d6aa0304fc1be54fb88664d5aa7cc3ab29d704a43ad49038f0a240aa6cc6a70eae1a1c344838129af04fc01c54d586be0d8401c4f0f88c63c3a9eac36527a944ee02c913aa98b037c25854bd82e606baa5dc5a1286552e67e28f850f5a3f029eac3670071277e3b389de89171d9c2454f3780d24f52787c15526413b967878e111e6e3ab44668ee498c3157c32e4c258c423182611cc23184952be30e8c2ca6434c841c0835f007142560e88125035d27864f089d50c3a271a5c8c7850b4a0d9c3ad4b858c2e3f3401c81410b812df65be8b8508962e42848c78521292f0e05c9300977705e41d240a39c1e028c72e4ba5828e0e0a107cbc317762df45c88ba5041e4242a55d4ab1d6130be7a58f3508063b8a612cc250c5630baa55c18d1c2929465288a5d0c56294a534ca6914b7187452d400380d6000aa53c7870eb552960e18604a9432fb42af8c20a8fb212c47b54738242048c3ad5075826a41d2a30c0cf01be08f2a2fc1ff0c99500e1159402a8a7186429554338c1a17faa0ac11f03bd500605681de98e71da463953ff8172467e13d830a87e70fcc8cf53fd803600ac0368073090213aa9f4c01b005601b4039848109dd4f96117930582f20efc98253d78aa613c29e5c4f520194a8601692a0a6f3496c9bc53bb8f021b5a8d7c5e5235e177a58ec7592852072458e4b39967228dc0b28b98832b12fc0ca539d8ece1dac63b539b8ece1db45ba53998dc62ca29bcc61308ca15cc42785c70b3a14b429281d5202a19ca9b2c1c90c094bae06680cb07fd2c763ac92eb163a18129a1c25d05a94cf621984b2a66b1b9465e51ed8ee247b2820c62b20814c7ea6c878aa61f162c2c48c5ea61b1ee411a83f126694bce0b28eaaa5c3186c7d052bfa12e0dea955c3e9080941062c89040979311445e452a1803a0564a7352818c6e3e6a938cadf04c62cca44ac77121f61eba40dc5890ef2059440d85d5037622540ee8889261944a61f4912928093c061fd83fd1e0149663da9306a15b033c3274f01a15a015c0e4832b208e00a407184ff0c723c025e4c44f179124c638b8930a4af15dc2b780e2a497185c2e0522b8e12418282dc3e920b548761069102a3df1e043ad880d8d162032627c68d189d47b64498fd30b2218ac2ea87b302b64e628f5c1c907bd47663158abea2ff1dc40b28fa121f743ec2ea516d8b162afe46f88dd113e3f4c55f85f091e31d9c4785155a1ea47ac47b5153a61e237287fc1c91f36190c807509784da09f401c50898f060aa434584a10db5421e1aa8773117d312e3c28c4a95b31c5c3878ad8a10b218c3f1506781ee0c5485250618eda422240dc77902ca206a542c451089e2f1a40dca850be118ce062881b0c65416e3b885910c564a843d95057911249d2641cb5907d2320a826c0b50c512b2e30681c90a022b2ca74504586aa40ee09a8370a06b06ec0ee5031a4e21eca804c05b22fd3f5e30b91ba80af015c5694ca387a64e32633c3d30f412b4ea5387130e1e2b4a598cfa120c23bfa528c61f0c42294258ec50129d12b2e0a280b503c12ac6227857c954b41b49408370953b1194a514a85a9561752533c56d2829281609785b893b31c0c46049138c3a195a443c5e30bca154c32546c983ba077c1ebc05502b108fe09a92f080af015c11f424d819e193202bc24d0392495c44380570d920f5c443caad049a07241ae9035203e0cac01489132966221c3cc8ada922709340e489130f12015c1ae9035065600a44ec8aac93bf3f5c3c749d986ba0e0409788870d561b8422393ba92831dac8f748a18b16) (ReplayFast.packedGroup 6 0x17244a389db0c421724002831f073a01cc038877b13f600344ab83ed0e060f4c7b78f5b0d6a3c321f6c77f13b618844b685c901ae0324037823d132a08540b28e98873b276c4be938b0efa0fb218fc005073a0c7c30d89db253e0fb64b8862112fd0e7618f861b13b61d943a78751073a1e3c46f883d11120fb44b9958312ba18743c38eff132209744d3857d088e1a6c35589ba92bb0fb418f89db073a00344ba8e092b0625cc3b2878f11d2218447388b111be227c44487530ea201bc03689b712ba26141aa90f3025e06c44ed807300da083420391f71352385e81b8f990cb9382648c861f124925d618f83ed12e61d944ed839d0f1e23a44308789000a01c40368189042a102c19b83d5274e04bc9a1943492e71e144f0478780e601bc2f0895a87db423418f439d863e254c30d89db00e601bc31085e1127d0c7e18f80050eca036c06b878f11ba3f4c1f685c90f0e1e0c326839d12e625fca388974873b0e143b2878f11d22184038806f00da38242038405041a0cdc772839d1e32385c4668eb29c1301c403783e5077e0e924cdc78f11ce22c446e889311be227c2c889411f8e19542ea80930a62434a3c3c0db07da172406b864d0eca1e3c18f87530ea21e1c4b691f712b2162490f8abf12b91e1e4cd878713b61d943c788e711620fb446e8fd311be2224006831f0ea201cc0368fa1131e47dc4da90370caa111c2ad86fb09d92ade07b840a8f0f1e241f685c90f0d26a61f283df0376072488689a8933700144bc43ed87da035c002899b0ea6036c039806f0bc243fc325499b8eca1e3c46e8fd312e2256c7d089c687db036c06b878513361934a44431f93b600143b280db01ae0324039807100da08f41f68921001a2adc704878512e2193418f4e09956e276c1f68005124223c406480d7047a1e2403883d51c1237e43c08ee3042a25cc4c68f0c9bf325c41f4895a956f001449080c901ae08f43c480db00de01b42e4864d156e0f5475693891c212ade1f680d70f06248400280c9047a1d944ed848b001a036c06b85c90c9a01cc038806d063e25cc38e8974863f23c4245831f042a3b647778df9222a15044c68e6c93371e144e348958a82090480943ed800a276c3b2897f29322492002c9db000a225490c899b2b0a0fb44e389d5124a16447e8894111ba06ec4499043181a25b21f6d5851336036c00280d70c9a48644ed8895291210043b2807300e22adc7e888f10916237438d831f1126561c36c958920820fb2ac4c00d0df62612ac3c8f109160c7c3c484010eca1e1c1c289cf07db3f4446e88930b2225042ea815f07d92ade3a9891911e22adc4a0558581b6001406b864d24320f347b6548980e601c47958fab131a26f43c1895b11e24ae6038806f1e560e2475e52a587ca23c24cdc0db000a035c326899aa43b046c08985b2932300344c1884f13224874a4485c2a43b00344c1846b0e2a26ea90cc00513c2423630d899b8ea2487a4c6c6bb257123ee478838922a63f4244ac005112a266c4e289b113b6036c06b864d1422251c3d7c58900e601c4037806d1e563af47d587af11ea23ec44488b1113216c432a898d1f33111c79fc55b09d51ebe3b287b30f5e0e2435d896b0f0627e24cdc00513b6266c9c54e51897e3e624f0c9db13c2188430f89b693371fa40068956932b24943108914912b00144ed800d112a4e2c3f48957930618844c74895800a255c1dc83cd124627144b5816513b600344c6875101b6035c03980710c9a28444a387870df61b6438d88950b22274c304921892af00144ed80db01ae19347b68947942218844e2421992b618844b64005800a08643be80db01ae50948cc929f134a192ca56846b12771c544f74219800a1e0406d80d7001a08644c39199253e266c32594ad08d61c544f246678c2a16fa10cc005043200343338988902b00344c446678f0a036c06b9199253e199c325812f295a11ac40a8355127626548468f3e92771c544f4481592ae1c544b0421981b6035c94f864b295a4a948cc846b12761c544a340058efa036c06b929f0c36192c002895112a61d4c728400593b6086440a80049ca323c41f291ea800b4a7c30d85c908021d94037806d1ca2523c0068e0f000a3aaa728c3cd124120564ed8219253e186c3b2806f00da009c00d818902b21e3c90e873a8433036c06b929f0c961e143be8753019201bc03689b10432205449181350e763a1472891ea902b01bc036822d03610866037806d004e006c0ac807b845a46e2002c0ed03d2086440a87db0ffa01ec002816aab07186c94f558180e601bc2f2557f8316101a6fdc18d031637eaabec07100de55ee3ab874f07554a36946807caaf320a435550d1862a4342a58c18b2961514e05c9452a4b3184492c53658c1a4d928fbc61723ed422637d90888ce31ee433847ff84161ffa053c0e9014d40fe3da903ea023136c80850c38c1a511a0cdc11d033541ae03390c283cf079c835524f8f72493a75cc77b1d71404e35d901300ed52c60f4952280a3014483b52d585fa4b54a585577809e0232153c2a70dad55d62478f5aaae71a94a43931aaae3017423d51fda3fa1e32ab7c08b29b705e40da536d86ce0d943c1936d0d0a422498d94db27a955b66618711183d55ae7428e0f031a3aaaab4c61f20dd0d36056834ca1af3cd477d8e5d21ae)) (q (ReplayFast.packedGroup 6 0x1d0434e558789461792ac2c0f101de3612ac1d1430dad0916120824506dd20ce3b688331dfd56060e48c0ca02714740809012867b03dc19e556f846a19ba321c7470e96190c0be85e28c7b1ea43d2863d01c5554e6d7805f272154be1688428aa4f0c741888d8ca9c70904a6dc311052d534e28f8480a933042418654898f521e9411393b58c7e19ba8fec76d23f94e9e0d882d303654e4e1df94daa7231d7c3b09138a68b1d1c3a581ff03f6178a31ec63d26894e361df956ea7131d7c3b0936f98821b8c6234b2b8e8e1d2c25185df0a9213c2588c7470e96560252ccb11026a296253dc135150129a653d8135165515e63d487a50af208e433a4a5194a229a453753558f060eba7a6cf111d5e0e247a645f9888217e4286534385d20f8a8c0c02123014cfe37d82daa57304bc91452558c2a11c42df4903920600e23cec77f0f39494e16b82d901160f5290cc2052a5d471601d87aea36f0d5c1b85157806e00bc0148021114d44ae2cd8363039a455a887c5990f0a05e42f2510d8c3e0c5a81ec76b0c3a40f287dc77121f61eca869c5890ee243d431090fa928f185c4a3404d809a554a867d2fd0c1e432602e85bea0a340dc2c49050a14f0ecc8db4f0b8f52077228ac5411e151156020842f0a2a11547fcc0e700f93ede2a384b49f4b18542e34fa39096225c1c88f278e86175a792d37f26313c8699f866a906f20dc7928fa30d763eda41bc8371e421ac479348378d6a1acc7d2481780763fe210ec21d102e20da846ce0f031e3aaa829ce03031e3a8a821c7350dad404e2a2857e9f3313543ea4f5f886214e424b4f2b8196037c2bf4f198252061a779c54529a53b9600f8ee49ddf08240c24ee5806a11f276cc095061e0bc48534ebd8fde19d2759c77f07824e32756c70326b13a6608181fb04793a3e3da86749d0f1a1437886a69d03538c0fd81dc824b0494a934e75809e0562736c103047912de0c281830196007c04640178a9a10ec25b400f801e125c008801711d9385e21a8eea9c13150c29b86549bf31a149aa49f980ce01a41c949e1a6b20b524e9c19f138f04740c149bd840e06124ddc13526f526de30086050a9e10d41f994f0935305e40db499b81de448c03e499192e24f54848498d80be0a2a4bfc7b5118125f63be87a092eb535401c813b06f925ce097895e92e31a2c25586da92bb055484149578eaa180430284431dd5251e7e685be92770fe421048f9917623e21d8c3b12105246602f8df69217147492a49098f6a1e6a2aec55d20f123ee3b9910e91a71aec3598f5e91571dcc829906e90e30f7c3a68fe490030b9c02b47c583f2026c08590c88f5f01948954797813a0ca407147878a7210c424a469b882e1eaa2e6c60911a5121e38089ee87db1d848e243bd9e1a0e247a5439d81de01f214ec77120a643d20b5c0db01ae19344ed839d02d601bc03681b52ad626547b6416b873a036c06b864d13b601cc038806f07da0ef43b3907911ba3f4c0b5862121ea4e4c7d58f2b1d7a3a3c95c831b0b9a263408981f3031a05a4123829c82d70ef41f6907911be22244ed839d01b6035c326893f02d6278492189a70d36245409a84870b651a6e92189a7001a260c83c88e71162237c444807300de01b40d8820d0cba156c27584470b62121e2c3921e82d70034039807100de01b47d58f2b1d7a38d4747848b11e226342a08499022607cc0c68871204205aa1dec3ed073a036c06b864d00de01b434d893f138a4e2c4f09243134e0f4c48a81351cea1cec06b80c900e2245411e8135081e0ef474384871d011a6e4ed807300e201bc03680630c421dc49c593931f563cac75e8e8f121600f42e6818d0226248c0d8820d0d3626c492189d30cae22b4455889f1fa6091c7e3910d21ea10c43e288008d3717343b886210cae22b445588891fa6091c81b90f5085a1f148e743ed873a01bc036895307da06c4106869b07a6284234dc00d131e271c4ed807300da3f4446f88e7111222c432b89e12486385c4da43ed938e276c06b80c900de01b4492873b041a08f41e78a111fa2237c473888911624d9c4da924313c2195a1ceca0d025e036c06b864d13b601c4037802700360e740ac818907da18849c9938b1e563af47b681a91de603b40f4936f0c4223c493789b087db009c00d839d02b2276c09780db01ae1934002893f134e1a6c1f6907b128e494c1e9860d01b2035c038806f00da06dc0e786010eb20eac1ff8df91e951a6e4f083eda71641ec4e2439d81b6035c3268005073a27849c583ed127e271434d895b0f0e04bc84793b511e91e1e34d92b912b51a6e038806f11e20f941b183ae87db0e744f080db01ae19341f680db01ae19349c9938b019201bc7b6814912463af40b2818f12d6433c77943ed8ee2276c0388f2b00de3af40398fab0b9a23ec9c9814907da063c07681e912321dc4478831b13350fb64ed8771291d0e7606d80d70c9a3b5a18fc84f08d624ec4d240058d36001418f83ed01b6172406b864d271628444ed839d0ea203243d789b123ee248c11e93908d37001418f839d07da4e2c06d80d901ae01cc03889c50f0a1e044b589f914220ffc1f48f791e2e1aec39b8f8687db001418f839d13b6036406b807300e2186c1f689090efe1dec3be83ff043226f44e383e91e963de478b87970d6a3e121f6c31f13b6) (q (ReplayFast.packedGroup 6 0x3a14755804702261f02007c6bb26be42dc3eb882b10ea209418e854122de3d4c2158009086257647b28e0f223a0b4472e8f6f01d60304260800e88571aec9af882b10ea225446584c11c1e0b447b740c1919202fc7b380c103ca570c7a9919f0e561cb47798f6508621c2c24b849b1e620034318832122a23db205fc0bf110613042b3856b092e126428785130c4610ac7b28eeb1ed9105620a87aa8bf717ec80a51f1865a47c2859c31d2165570e25e95c29ccb1d447324e27ab92389c7c656498c1e1ed4335560b8e9e1d5cb05564782a6050440656458c2215cc23385248bdf19542f7855b09ea5712903c589240d590e0cf909eac83212c1c7563f8c164992881d1031fa158f6279917b09e158ee2a9905cac7311b42e156378dfe319ab1ac2150cad58ce3da879ea32b4dfc3d94f199e3246542e052778f72184c93b922289fb1c0427e5153a2a61e2ab18c58b25ee17c481ac12f206958be23392918e024a42b16c7012c3928162238a04ac5748943aa9254ac5315cca0b556f8c2655ba132c2650fcd580e3af8fe282c70f4c3d1415f82c6057c85a49439286498a7d3c26f2c050876079821c9c4f389c7d350078dee401aa1ec34928793b7665e871d19853b3e76e8e0481cf024403280e71d9d589e2a58582ac4b209441a8820a167150435d90b2a317008c8c549438cd6250c33754858d0a5212b11c109047958862f2811d235d3a7e3be8c669bff05941c944398dfe4e921cbced51d3e063c6ff432f865e0aaa0cfc599245216fc02e847d006a10e421985df0bca08240cf817f072e4282834d069071d587eaeb86d6843b087446d4a85950a2f2c2268bf49bc3063c6f0561d88ce1ab227dc53d09f5586e02e942108fd586621f84aeac2f00cc01b8acd242a11fa8c9c05d232558561bc929a8f3b1be43ce51e1897e4782b09c1df00aa07728f0d1e10f0d503e1509090846f048ca074087846e021ab08c3bf054a0fdc5dd5335877e4cd2b07c083036d32ce38a87111965583690482850d55582e21f84b2ac131c446105335855222d2654cc251951240648093350dd21b9c6565335a66a32d2b03c08b0df60b7ab02c5dd29752e961e48ba4ac07482435444438886142a601c7150e1e300a72dc1511cb555ce2cc859d2aa913f6ab9948724124c6c27e53e382ea0d8c9f15601a9aa0e02affc7a70a594abe25391db8552476a345c68b09561b5277bc277214d396e14190b09557027c03883311555396604f854f255d394e77b8e5b1ca60bc472c50058ae64012afec61f18c957ee30e8c76abf331fc9e48c90a4471ee49114e27ab921324713424980e20922afbd08d1dc557d62cc9254abe70d8409f923c8d870d8c36155f188ca3e9290bc74f242d47662c891d8abdf03cc85255ed82ca4b92af5c4470ab91b0e90f86c326c957a633d9060abcf0d544dd88df1fa11b0e90c86c2abcb082c32655e380723f3422f85c2abc30324a7e810b123214a2aefc617016a11cc29555d78eae1d3c1d3551b84f637e296bc0052a354aee29a81f710f53cbe19992ba9df303ccaeb4ef79dee3cbc17b8ef89def0be41798ef6a03b1e9c0f144fb885e13ea480c901203a2faa945c099016a54ea88ec51f25ad42c61ae838082d305a4858911c8493092494555dd886612baaedc2ef067d42fe18790beabb3130c88c481f84ce207c3ef55d7862a436aaeac3d9084145be29984bb22dd1cc62198730a50f131494350eb821a43aaae9c39d000e0a52369c38905291b3e36786d30eb53fee0f68ffaa1d70c9c87555d180460232ae7c207030d53ae09394ea9ff714d47fd50af852a42bc040528ba24e4a2aae6c03f2231004e0098294a23303c403e50bf85e20cfa2fcc54f0bf13bce28d8ef2843b100c0f5821c8ad303dc29b8569217e0cfa0b7c16f22324a52398c4d70e61572e05681e2ab93572470f84c31f29572625d84bf1c5d18d631a82deab8f4f5491b532782fa4c9a0e1c60d0385571630c8524ab8710b49434319812a0c62ae0cdd31b6e1aec6b854d380be12029c8c0590ebe1d8421a94d2a2b31d7c3b0802122b136e69c886b30d6a36e29c8cd730d62359a24ac0592721005600a8494ab7f089c33755bd842a44a2addc64b2a56038aadcc1072aed388e26184bb1c4556de2638fa6ab6b008401b847eab671664a4255ad82aa56b28e8c1b923a206c2ad8c2a905b956be96e8056ab5b185ca7355ab84fe37e2973c099013a4b9aad4c61508e2559aad3c46b23753c967928fa0ab4b027c04c8528aa570354068809f013654aa835c7a729c90c6618c906aab471d4c3ab86d49dbb3b740c78ea4804b00c400e80249f171b842628f8a91471dfc45155a1a5c6119cab351a1813a026c8d0559f81a6031c1a8519fa5d2026404e919f125d3aa63a98ea8ab3b22a4415559b8c0e1812accc77f0dc2228aacbc7a71181490604e809b2481565613b8ba490531854238882924492c7642784650b3a50ba453cb1d05d2229a58ec039039a53c234dc76103922c740ef869b07bd564e27f86390bfd564634482732449563e23894399f6650e4a29558d8ebe1d243a3875d0e0a0ae436f558999c656246e25111a222230a53dc75d0ec21d8c5998a7b18a5554e26184c92aa5513e3a48747094e513aac5c6e314f1554eaa98db6ab13130c6db53a9a7322c923a0c8b72752) (ReplayFast.packedGroup 6 0x24d6711892091b341ec46c47d180de01b43e848d992f208641cb831f097201bc0368923036e06d410681d51c1e397496a88d88fa308bc0db431f80de01b4013801b03121f4418f85ad130d0c7e0c483970432035c064806f00da24d44d88a112bee08f418f896d12d50c7e038806f1cca0c7c931496d92f2036406b838507d20ffc7a549358fa201bc03689c52bee036406b807100de24d41c283ff077b0ef4755493581ae01bc036956b039e04bc3e88e29126a25b43b3900f06a643ca714c06f041a01c41d2957d07ca5244a2e851323fe25e24e2c18900de01b4013801b130f0564ab547d180de01b43e895f692b70d748f547d18ec6062410c80d7019208f430987d1130e256c4e249878432261c3e889b1269204bc106897900e201bc714816512d60e941f29071111e49d2714c20d0326415c40247d18fa20e1406b9349039e03641ff8dfc8fa3035c0648189047a184c3b187d112b7444c94f47d1a69204bc106898712f201c403787d1074a4dc41f2876523fd1f46714895b12b21f443c7534980de01b4ab5498780de01b40aa956a8fa31f4493a4397930e0e5a4dcc06f1371261e10c9425130e25e24c7c1550b861d641be4987841a00344c3898f12a9261e038806f074a55f41f2800d00e601c4203934910ba1b8447095450f1e1da44c3498f801a4a9c4c75387825e49d27d4c78527293b3e0a48e22872f01bc03681b72bee0faa10cd387102a1c0c4bc80d901ae0324038806f00da0ffc3d1897d13b64e2c10c8fa9132a08f410a83971d9e0e2474a4fa99f524ace037806d2a393ea63d1897d02d53de60398071256539467d785cf1d8138ce7bc8eb093df08c4a00486f80ba21ba498c93113dd38a63b5876d12b524164828e331ca23ea2711c06d00de06d254fcbdd0e262a7a482c9051c4638a2109c213222a03bc0cc48eb88e21854475525f8dfa11ac3cd87a724bd52a63be9636a5831d84a3985bb0181330e01a80272106438c8534b15a952330a586c09b25812c2e5858b0d1629571e3d287a90cd5570e3d28428ab6f12f4adb4fad9f3a3eb425d8fba9c97024404b8e4a8633044c18c4f838f0a17940ae8759120722744814f799f06173c7bc55b38b5256caadcc22f0c260772ad9c5a7007150c63aa9430863307cc18c54f98cea07fc33551df992e31b43108cb6a2470e248738313002620d2814c5a9025905b60f9838902da1b4a64cc31101de40a44cd4b5381de448c8ef4b3d967a2d7c2478b529643032c06f8582961b2c843158b0c98c7318c64c51a58ec246927eacfcf1faa5012805d4f9201556562d085e2ab2724043828f6e9e233dd44698f10a78f14dc9e3556fa9d2403aaa3d2510f02178a03cc03d01da064403c4edd821a160a007cf711df63d9c7ad800f1e1921b676e8cc68f0f433c4368786a1070ecc84150978eb216742cf909723f14fbe3a987570dad4bbe05c942ea0d341a42035237a5de4bda866c179077e48da410c0a7219a20829bdc4332a29443e2cc9229221e04f421985be8e7b1cf49bd533ba6763132970c6770d5518fe9f7905f041a20ec3378fd325c10c1e31f9326813302641835107880e441c88055438e222c1aa89c25d0d7153e6a8a815ca173034c9ea90b88d47017c351915ea93b09ac13c8038a1731e1485c95c6a8f71664931544f841a551aa18c12d10193a6ea188b329cfb39f46fd8e9a9fdf1d5c1b38feea8370f0496d54198dfe4a229d5c80711620664266865ca72f5064662537796ce1c3c5b8530794ea1c3c53f52c5800a4e5a8e7c7530bc946c60028e788ba7164431585d2a35b1884a4a4c93a83632320a6cc25192504f609e814d0071021e1e680868da70c6c3694e238982388a8b7c7612b6544b637d944ea23b03bc04050df83fe46c2283c0330a0d4346ad695428e171d5438550cf8a724eaa84ac4cd2b9941de3a4960aa0cf0434b1350418f7255ba80ac3d304ad1a2e3c0868a9ff304348d64ef38c0e564a74cc3c92b29327601d8ff896fb068474c49718f0225c2485c54512152b2e2a8912c8f2f01c43cb45138f12144a48dc599219d0146036805091930d9ca7c4883813e2b2a43ac53720cd20ae21d947a8fab1daca34472d8ef64dda283c01f0a0d1c2e2d38c9c8c6b047c84a46238ee241022b5c0ef140515a63058b7c8a3f1d8ca8945138ece246a24dc611260d12661b2949c825717f4095442b886610f42e242e3a02e1f5429440eb8c6a0b72060c05b20ed02fe1e98f7a80ef06acadc40138ffa209400991ce8023019c0f987f0801f090403b90b70fae209441a882b10ea208c86f86bb063a150412e828d22de3d4c0088e5d00b2003c25c8497001210c4aec8f651c1e147c24d804d258a0bbc1718f30802300441208077216e1f5c4158875104a1aec18e8541008603acaec88ed1c1e02fc7b7962505a23cd2007c24100ee20ac43a86bb22de3d4c412883510461f3c18e825d051a03047b2851f09321a4424d80ff0856003c00482ef04cd126e79a82d501ee576c02640c1848201dc41588750d7645bc7a980590022209441a888510460c742a0806b086244d42158e0f1e6a03ec9ac80f721a215a406088ed04223b8a008c24100ee20ac43a86bb0e360a342428091012e00444fb8e5d1eca225436c86f50972404c7b3916f1ea6126602c84350a3e11f2060d0230342)))) (q (q (ReplayFast.packedGroup 6 0x20da006c00500060d2400d80c90176185c039807102aa0ec41c1837d03c60b14754841312ca282400282c500e201bc0068f4c843301ec49040d7885a225203dc00300de01b403d400d801a1b8c4fa400d84fe27a2002c005001a000c038806d079a0b72006c005001a086418f80d7019205ac588807300da13bc06d85810a42249206bc0030192009c00d857301ae05642d984098176477206bc7610c1e2492002c00300de01b403d86e104320c7c2c28a09001a138449380050f1a237c44f88890006036c06b87b9046a4104213861b07ca4f3434e8409295a193a204c003208208d4037806d004e006c0ac873b08111a7600190410c36184c11a947b0c6e26d4b1889d4801b2824001831f0d3a00343b0861726564da234ec00301b6032448785828b0b000c1dc890f0009086618f821900060f143dc84290ec63fda10cc06d00060f1403882d504fe086418f893113b624ac370806d00060f142ad806f26d222342c286550cba186c106908d253e46e44ca4487850a0c3218fc92314122054001807300e201b427584f1088e0f1438082d504ba223424386fb0e02000c1e282190dc21ce418f806f00da1e2c46f88b7111216c42dc873f025e1a74ab5891c911b1d949b889268e73000c1e286e100de01b40da812f135a16e4446888f1172239c3c593310e721a744f2492b800601c403683c505b9249e3b687690df6258a491c94d1246000c038806f12ca0fc4a13492394122054039806d09e21c0449193fd0ec2185c492c00326560012491c06d00e613c437d84eb0eda248c46f883d06aa000c038801b00521194495828b05aa0f344928927135524ae039807109062f0c98e82c91bbe27d4494cf5b1e1a1aec7b84927a0762472492cf331255248e039806d0f1a1b8427849158f7241521f5c759239d0036001800d13020f341dc83c507d6255449c876d2bce50344c1898525024b5a487c7b921b9147e28f8380921b05548fc87590b8523fe0aa91f90eb2170210cc00300e201b41a4821891b3182491f47eb92121d444af47d1a16e1f5c1ce45b792c21c5c493451f8eb21712246c3550ee60fa4a0288f511ee44a441e884b21f20e4206cc27723f1000e006800301b2262437d89f481b3123406c807300e21b6406d8734891b000c4fa43978ebe3fda001c51f072e0f040014397872e1fac28f80d90d5e036c39b80031ef20f2c06c80d707fe1abc06d873712f201cc506894d12ca1dbc1aa83e920d21acc2db43978fd6036435780db0e6e0e5c24687d0872f0e5c490448d831e123228fc51f141120de962816a8fd7147c504870310291f46039807100de3a8475b86b51d7d196e1aa8fde8cb33e2478e85b78d6a3dfa28fc7690a3e003406d80c900e601b44c489e90e0213bc278844708d6119c4d685810f1e237c444857d206e273c4e08637253d163e0aa94f28a3f1a4489e448d80e201b49c78e00872f000c1df83971029121e2328486872f0e5c4d68149153a185c918848793d21c544cf439792ca01c40368397066e121c246851f05b21c044a689e928ae1c544958483133d123600183c904ba253424390f712c9121e00183d314110016002807300de05ac73c85e088a30fa4939439780060f241cb896508a2276c00183d30b1201cc037806d14123f4446f88e7111222c493a85b1025e111c0d8920509d51146117806d00de06c4097800307a6162403984510ae613c427586e1088e12345044451929a417c421888f0b1201cc03690990b6e26942238451090e13ba1cbc6590b1e0e5c4b2897900e601bc2f0861b270628422c7c58f000519664b289c10eda25e406d80d900e601c4037806d0bc2057430d86590c6e08bc0d8812f028e196c3c686e109e213bc3f585731fd61cdc3e88837133e273c27b89fe8fa325e49c189fa8cb7237c46e883d1fa6417c7d089528cb3186c037806d13b646c4a478147230916ce039807100da13c416c857304f64fa228fc3c900050e5e1e98002863f24a438b89aa843309dc16a4003863e248410c87d113b6000c7678397134e3f44474886111ce22c44bc831f00e601c4037806d036e3d6c7558e0f1e1a08342e7865b01e2086c20343978fa23b3c4ed821900060e5c039807100de01b42f089b91c46186c106812f028e24f400285e51cca25643b6835520be438442186e1116213c42ad86588433000c10c8ecf1361000e10c800311b2254418f92b31245000e18f80031241102630d88f11249000e00187d113b5000e46c831f0006102410689b900de01c41d283e52afa3994486851f122a455449244098ca2035c0648409047a3b8a204c06f00e2000c1d283e511b225e42d98f77240224fa001c8d9126a000c20485b3127e051ca9245b380e601bc2f08e230c3604bc9064409800624d43288979063e035c064807300e201bc03688ff047a243c74a8edf1daa37d43b68fcf0712523c474853f03ea218479b8408800724d44bc88d9063e083410b8211137224344878fcf11be23744448fd3108e000c097952480070c7c4878397097225e406c80d700e601b42d98743124a0ffc7d094050c4a0fa481c8e05063a000c7a4493591b20c7c037806d1fa2162446f88890b6604bc49a820d035e549448649359fa2237c4449037088e239c458839700e601b479f865c91b30c7c46c812f126925ae07680ef2229) (ReplayFast.packedGroup 6 0x92c19984a511a246ac0718673039242b24c4c989192d3a0609283ae9313262477b8ad2954f168c3b487630f1e441446e8c871fa64d446588aa72865330e0e39028902b1e0c7bb835b233e1b848418cc30766429c1548815074e0eac4b8951e97771d842cd84990b8611b4232845b0a0e00e24c4cb250f12467c4c48901195a1da474a8a751d021e145dd8bb11d5231049c486170b3246ec236845b129a4b4c93e4ea9a81a56046434e819d0231b274ace8118da418c9c68c1b18813a061b1894107be32dc1f29154928306ec0e48941190d26265688bb1131229d45ddccb7042a41e447388e911622184922906d190e26461f293bc93130aa48cf86e1077e3a0463689911776424411593ef1d5215544c44e81877e0aa43708cb71cf31e0c310848b11e21c6c1f2961e93230aa43c1919f0dc205e4b0789909cb33f4447388070ed64224154919f0dc2085488a833705b201d404281971262056c9aa4ad187e20ee456848c9919254825ecc2a917b138a610683e52061388e310848a8beb213c81743b586b64c941da85f506f5067e3c0819e9c2b0f346994e0586ba0f149334895879a225220dc6190835380682f8b2e89eb13d45ef495b89060cdc955407b83920d744ad807b0416403a4a1c5990c1e250c97e4df79dde3aaa038c23b00e118de31b95949beb183493085a1297639ecaa385e09bcb02e430c81de853b059414e4dd782ca18ac45549d5ab5a275269cc7b9046a109a699c7b9261126d611a92fb136a4102204c6190811348e7588e15031e3ba24b9c58712e526962cc89a49a4316142e0451f8b8a147c2cf859d050609c401c4d1f868a0d2c0714d19819a0cc404682d8940703c45014d1783f60612667c25d1621261e30b80b903c20714a738e5b216209c44c34b0da1ee1db412e8b0d222931ce77f905f04ba04bc58840d986ba03625f0d0531db52f2650491f6970b50a44c34b11a4f64d3c2414b0d866e120a54fc1b9036a087c0c34a9d820a0232533c1251d01284673d8e8093ab185c0aa89d50b8128364db86d694131d54ab949ff840653d24bac34f12e9000e00192c093f7000c58649f580063e0a4f4c0032b65279600194309207000c48149db8006443a060c003018127560019096939f000ca4e413d800604f24e2c00321712706001956e9373000c7f749b78006591a4dac00324ed26c60019600935b000cb0649ab800639624d3c0032c2d08de0018236901b000c40649a5800647ba4c8c0031321267e001928a932b000c8654919800624624c7c00321d526260018f2e930f000caf1463d800618f2453c003114d261600195088d37000c34d4983800648224c0c0032b7525e600193ce92eb000c8a649478006251a4b6c003136d1f1600187c492cb000c4ba44fd800613f24b1c0032a7525860018c7292b3000ca014955800653624a9c0031bed2546001950087e7000c1f9494d80062e1249fc00329a924f60018f0e9273000c92b493580064c82498c00327a9220e00188829257000c5334927800653a2492c00329e1248e00192149243000c98d491d80064c8a48ac0032189238e00192b49173000c94948b780063ef244ac003249d223600191fa906f000c8a748158006438a39fc00323351ce6001919c8d3b000c8a845f58006238a2dbc0031fcd038e00180e28b67000c7ed4039800600e22c2c0031f99148609283a88a3b187488144f58e1e2fa220dc003017249ec7d994530f8a0782206c25d26b9102605c945303c213d42fa43b1953e0c7e38b8aa284330d242414169878a0d2413b816882d702e41854169a6220b7c811842881b73e7c7c985ed1d99032607f835081772f345e48be080f7396c015407380064afa038c3cd084101be839865c80db000c7d3406385d2186405c8063086e11042954063800654ec01c83d92a7d00ae0018ef1243e0ba4ad9402988be199a013c0ef02d1006e001815129ad003608e8180800b53ac0c04003902a00143f48002800b00a400d800d005601c42408619000601ec013806302b20f149df800500de01b410c841f2bed01c6001801b00f60034013806302b20f1440a807100da09fc38082da80c7000c00283490192006c03180bb23ba015a031c07300c6000c0028619083501ce039807b1bae2482039c003046a00140318029102a036c039806d02d61c0423392cf09e105ae001800500520034015801b0902186420f40638ebe44f2014c00d102a000c002807b080201cc038806d004e006c01483c5059e106420683b905820564276831f29ee1864356862902d6147420d806307620e246998ccf1a8a00fc6f043b1800600140148419081a006c03d800d004e0f140ac881500da01cc16784ed063e53dc314851d0c32106c03184011a7234246f28cd480c701cc038806f00da018c6918d1719fa34846658d1f012e14e4076803d032207ac85e831b1a310c7e40a806d00e6001401482cf09da006c03d800d004e000c1e28159069203242b9840880532054002807300da00a480f82c509dd05ae0028003069216da014c01b00f60034013815900de01b4ab58920801b2054001807300da1d8430b800d237600a44c7816b09d63fd48204029801a2054002807300da0b3c277400d8c2e1d84001800508362054232846b0c2e0014001834900e201b400d8029001a0a2c16d84e1122a)) (q (ReplayFast.packedGroup 6 0x1fd2506c45b129928261f292269323318c63d498983360e92126c0cb049926163b0875a92bf19b401c495d888e40da44cc5ff0f521d6a40accb318250fee1fd83fd01c5055e2858469016e50ba0a1c157028504f630a873f0b8216fc22f813c8e7f18542ce8585027a11cc2e342058c9a081430246d98c2e2622290c3630a420f7a336d0c90b8117d63b3861f1571174e3748bec8a3b2c043748b2689232f3c3748c44891729dc3748a4286af05245c24333a0f22264473431f906a0cfa09fc31f027e0ccc3c483571201021e1dc919f0dc205e40459611010e26a411280e30946502c41b905c86af1b8c3c48357188e46645ec43578dc60d5c53c946d14190d5e9c68f77025e41ec9cc431f866604fc3748357266a0aa42e98bed147e0c7c36c8bca863f1d9c37487890a3a0c7a1abcad10f1204fc37482a9102a0d5c5eb8b7b1d3604fc3748bed0ece0ccc83c88df11ce23a441e88b110c2122c5e59063147e0854836924507ca4ef45ea448b8dd2147451f8697297e312a1abc5d306670d5c986813f0dc60ccc506813f06661b8c638848b14f22a9c62383631fa2124464591d9197d124676b93bd0c364a9465f448b827e0ccc3718bb918e21e2448083570916311c3368c8b197e18ac24887510e2a17d2336d25b17b1122e199813f0dc62614638431f9d363bdc18f433386660ee44da835686670d5c09f86e909162f4c1998a57102a2c3c1548783273a1e3c46e8fd30a3a30a45dd871b1d024fac63b451d826a1e3c24ed43521e6237c34c87430cd9122e4c882a90f0604fc3c4919f102a122c74d90891fa2237424e8ecd12ba2c5c8f68b34893b04fc40a8b350a3a2c22245c2a90f060d5c09f86e90dc2122c5f68a3f20f223745538bcb14120d8c74083fb23da12749b28bd48917422440a82a90f06467c72c8ecd177625742458ba31fa223748f68bc08917467c766876b0f061b847e888dd11d2224c430873f041a101c1f2848b26aa066c4af473f9d020fec1fe85b30ce642b439f4e599cb228e45c78aa78b1204d43b58fd111be22245534e598f063f4447488611cb23b3c2034e598f0626147e888dd0c26083462a83631d0247b41f28c3311e2072430d8e949793519c9be4aa7954e50d24c2cfd111be22244c2499186ae1b841998bc9027e1ba45f68bcb0a3b1a542ae4357827e1b8c1ab8c711936147453c8991177232fc31083b922aa0f948818717041a49b456b4991827e1b8c10a8fd111ce22c44898c8b11d221844c8906c97b31c54816451d827e1b8c1ab8c9b0f12240428e8c70941b4e6477b871715ad147604583bf0dc63f4446f8889130a311c0a495350372322c106851c86af04fc374835717ae2fb45e98bd9147e0aa43c186e90f12467c37088151d363b845e58e231412185c38d8a0d0b812f6609f86e906ae2f5c1548bd317da1b841df8e78930b1a5481b435795a20d5a4aec6170eb224c4236920a916b056c8694357916a0d5c40a82a90f0625745dd871b13092eee30b82a90f06467c37086d713131d544db85c092bb41e447388b112ba2bd458f8b0f143e1884b1a495d8f061b844c2871b0dae1d544c4895d18752a9e34c85b493133a0436183e5279223c24c2cecf13bd22d61ab88b492d70974a4948b595a222d43b090890f06467c6538c7715062f047e8821511ce23a44588861122641b464883e50b362eec72c8141018122d640a88b518a92576a369306916b2cd4385d46d15050d5e1df86e101160aa416d878306b2467c84489cf00ad08e61df808b135208e41138357054a22d21abd19f0dc216cc07184a320b904fe1ab89890f1225744808cad233e32dc9f28a75027e31048cc8cc0827f1da43c2870b164a0d6c84183b3027e04bc55380728e175034385495d85520d5c4c488150db22c94620933514ea04d465b8767220a1c2e9408c868db31b844b8919f0ec2166497e891b136e26122e9c4a70f0a467c37082a921122f649578c4f2aca4fe401c90ed010a0c9c277805f05b10c5e315876b1fa6224c18b86b10ba5050e0a18038893b405c89886d880e30ee48cf86e10476022c0db817500e216cc907905d0ce646d424e917a80e30fdc1a380708923022c1df919f0dc24f8c24882a5054216cc907846d08b6161409e895e89230b7475a833707ca10149bf908e89171e0c2c387550eb255141d7848502b6175a1acc3672ab10d5e3858789120226242898c6d195a4c3465b898906ae321c3158fd10916237435888930ba50d5e5d88cb706ae29d47e888df11120d64592908307662574097927518810d6665b946d1882166c774435793ce27ac25c8f77045e0efc0459535164a06e40db8c41025e056c83c943521e6383c46e835906ae25ac01f928d112612444eb4ecd9d9a116ca564ed58c56164455f8fd08e172b441548cb718da1e0c3708ed514ea3f4446e8edb190e3b7c3858ee9a43e4ef430d92a49dbf321c40a8b25233e4224766946d18813b561548c6d0f0626241df833317be3f4446f88dd11123b6c64395351daa31047378c0e9db732dc1b191ec9dab0aa44c4919f0dc21c2c77993bd28ba07241fd904723653b3e1f28e809d9b1d842cd8bbb09323aa60a9894c9d030d8c74083de9d2b511c3644333877e08bc1548783233e1b84844808b037206dcad882db028a04e40ba8931101a00e48a295450dae) (q (ReplayFast.packedGroup 6 0x23c2199cb6709ea0d241998c970f7205a459295e71c2a29d22e9c5892bd114768c5808c89230d543b68fcf21ee43cc474825d025e21845888bda80a3174c5c8805115a60bbc0388789162a2d9c4f589e71f9e23747e98e0517623f547d0848b8e4a3f3c47488611faa150c95392ab03da57ba028c0510d16124428e848b11de01c43fe8b6a91df01c43748b410ffb1db4477468b8ece01440388b91137118de2258c0e80a301442e9c5d3196d01460c48ad305de17245c880510c6e41e446f88dd11d220f47e9884710c22ec47d08fd50a864a9c95581ed01e60c5419f88350ffa1a2c4a4894521491a2e82f9523245918de0388b6680a31e04038919f0dc20f341a48d33192e2c945b3835520f223747e98847045a1084ae183e513be2b7497295690e360a340ad8c870d164fbc16e82d70c6e16840284b918dd213d2395c70f0e552aee391863293732c945b38c4111de29d24b5c80d0dad23be1aa92fe8c8f037432348eb819e0d421d9c039130622721ccc2df07320b621adc47113720c5e9a08cba827f16946224071827e01c418b846b07660d6c23588ee876709fc74d435b862e04fc038835b08d64a44370939d155a58744b588ea862f01c409f83b308e20c5c4dcc6e715750c5e1d98071062e32ec4dc813e87670ecc1adc071027e0d6c5c84bd9a5222ab25c8cb910dce2f645f44abb95762fa25ecc071027e57d455d4b91862e01c409f8cbb137201c42cc813f233e170c0a0815313065242580c59f1db50ece1d986e717da2fa438e8bd300e204fc8cf8e9b050209bc2c28e2324c62f5a1d9c31700e204fc65d83b3137311c49a043b3862e04fc74d827b1d290d6e30b95a6862f01c409f86e10d0a2e4418b95512aa901c609f835b00e1021eb0e8aac80e304fc043807107662ca43738afd165e23bc233954291df2cbc94887f58e262a2231bc13919850c5ea6086e10f060aa49b58555225e467c9b691451d6901c60388637010e311c62a8c4d27ba30a47e888dd13be0c5c1f293bd186501c6a3680708c6f01c40c48087027e1d7c37087830d0a0aa4a60936b0aaa18da1bfc613265501c64778087027e1b841bf8071188e1b9c5e58b01267501c6147939d00e231dc5418cbf0b120efc3738bed01163f447b888dd0d62224c117909b0bad01c64dc87f50dc204fc58086e7273a467c55684fd04f64a247498c7b077e022c0388171066e55340db83e5041a2f6488a8bbc96035914b1784670ae6005c276808b12211fd63738bd30fea2fa255dc711178d1fd609f86e10e261fd455149b998e204fc3708e950feb09ecaf586ac86ff23bc04387f51876315462693dd06fd1fd6477813f0dc226e455d87f50dce244413d8e92937332fc66286e717da5344388962f18411fd61df808711de4e7409f919f0dc22aec580808b13722ab427e81710fea4a241f2954c8feb2f6463a87f519412f6638e89de9373022c1df939d027e467c370961d08ce521c4dc84fd04ba1a940b887550e9e55741d582a517b224ac101949302592f6627680172b892c063738bd717a62fa438e8e229577021c9ce813f0dc232ec6388c9b0c423a54388827b182e1ab4b0e844717ce3904260905091df021c09f83b38ebe467c37087830d0a0aa4a60936b23ae23bc2aa80e3064e0ecc31bc3631cb10ece370878305524dac342919f077e0d6416b8c151db50dfe7118c2886b70ecc1ad91f4810f04fc1bf808717222c043738abb0c6e2ab477b892295772fa457e8ef715752c065948ef71d2918de3c2919f0dc23b3427e817b0c6d021e09f808704f62c02043c13f010e2e4437086ad088e2f6437387691d261e3c46f888927422f2c76fd61d26753a4e53f8a3f0e2258745244bd9988e51b453c4b01810e27121bfc13f06fe3f2c09f808706fe09ec4e2c1d728da244653f8713142d0dfe09f86e106fe58744888ef71559244609f86e106fe5874488892397b22c1a488c37f027e1b84b0e8087093f4cec83d813514921c4453f437f827e021c5c88785233e1b8424f87550d0e2c0462289831db6248ca8b837f122215ec37086ad051e017402989c5147e2f2c57e8bed17d204d49ef8e92938b1b84b028660893f04fc37092891dbd021e0bc83bf0f0a04fc3af919f0dc2021c140826f1dc208e4045938d036e08dc4fa85e32b0e127c0ff8931138a192c99688370d4213ca770c13f010e09ec76fcb911d2a1b9c767cbe915771c4c551408782f20efc09f875f0f123b3c11c808b010e4e340db87bb24fd24464888bd717962fb45ea8be915762f1a488c6e71222326c9ed8cbe92231b9c64d8c47182e24446454ecf82f204fc37086a716022e463af86e10d0a0aa44b88b911d9d3b6e140826f00713b3e8cf86e11bf2521c14080389d9b119c2b99645206613a239cc4250cde1ce433a4eb58d0a1e0c3af936b0dae129472c4e9b8dc21ab274accbb0e262b5a73cc0cd01c2160272cc78311de44bc002935499671a1497c4c7b81160efc16f4c6388d6528a0bac3bb07f205d41d2437f8dc2521c8cf83b306b609fc7f886a706fe1a1c0a19570988b1e14ab14c1588661a925ecc711165d2f3e7078e8503223b8a5e4c47124ba49525ddc4610d492e16356846112452c9e30e8c9e96031a1c8054acf8e262b3a53bc7150e1e3052521cbc927791fd6310858921f649bc818812f02b6) (ReplayFast.packedGroup 6 0x59482c839304820c6c14b88230f821a042c987c880a301c40b9937700e205cc5b880510e221c4c5a3962f152105ce10c817315a63a6489981db95a6330405c876d0f1e43dca4b88e904ba04bc430935d1622474a0b9c05102e61bcc44586e10d72097487b892282e7076c445805104321db437081732c3a097487b8fca82e701448cf84fd006a1e240388c630dc22ab45ec933b0a0e1e3c13d928916aa111c46f87550e9e0d144448cb302e6561c54d41db84320144038919f079a08b404584fd027252f40ed863503ba1e9c30c84290c730d24556407392ca00cc03945d38e222e0a28fc5731a71122e65b86e3197d09b604581b8843301c4136937704da174c10c861700a2147c245913319822b4c60a92cb017231b464b812f12820782245c071091648a49d4812f2595147e13682190c2e01448cf815519822b4c232851e85134b2c87b812f04ba170c3aa86a884eb055448685c3051209d22e9c21900a21b841368e58893b0724807426d80a2086430b846b296d08667208e731c8201c410c9377121e4c1a10cce4100e24ddc72093070eda39041368fcf11be23a44448861093a33045698277043112766608ad323a609dc5888483025e0cdc2dc91150d2a085464b426d9c8239cc720930704da01c49cd8e410ba62b8c5b38b75026a127483c45d384da3904487426da33e01442e98e4100e21b8431c8d3319821e04253857309e2313c13684e88c7318e47208fcf11d221843388cc084db11640a882c704d9256e6588cad196e206e38e8fd48c730f144da45d39c8201c431c881b144e29fc53a8a570ba6287a40dc6391c82206c487c7fd2265206e0388ae316ce2a9c5ab46399c824c1c720807126ee0144720881b0ae6467c7e788dd1fa618e447488610ce32b4c8e9827712b64e5a31cc3c5244618e450486709037390466046398c260f1411a890f244619c4192834f0c36082c07186391922206c63b4e419dbe014403886e111163904b0e825d1e1e289c87b8a1e9e1f51b47e54edf80a201c43708b4d1e1e2c2487b825d1dbd3c3e02886e11de309fc76f4e4191163902774d13f165d23fe3fe8922911701448cf86e106c23d1447f43618eae0d7c1b0892111153a4e0b2922c9c8301c44918e4100a212e437090f70ffa09747494e598c1e33042b9846524b639642744ee198da1b8c6384ecdab1629d275ad1a519813a6e0b289d69ce7459c62641b9836e06e4ae74e59a066149212dc2e904b53906a368a269c4b30143888c8c9c331ee48844e1596ce310453a95e718d934e6233920e97b32f640284d3380e22d9c3718b6c99870d2470a4c1580e23052659d30f0b6131ee235929098c32ffc3888c74837306e408e81b6982b1a5c38790f716e124d6a8d8cc088b7185c0aa851f08da116c13b893497b70c444cd4bc5840644924c8d42b13212e960e28038972337f47c781c11002038a5aad2531f920c125a0c283029642c258ac8650dd52a6e09c895902e64752374c7690dd123fe8cf86e111fd28a609a8a2891ff09fc4aa46e7a0c605248fb859f153d122e3c084a70b325884914427da1ee2bba136c5b704fa09b424542378b4646ba0a8cba50d360e040a882372c411a6e3ac8361235d16de1bd838302a224fa245c01b127e0df21adc20b040e17820aec781094e057436d4143879a581a028c789233e1b84028835b120216dc245876d0d3655049448ff10eae1a1c223923d025e050c9dc8bca8b6f01443c4890106b601c48cf86e10dce2db42db954125123fc43ab8687088e48f47e7812f0286237c97a8c46912b255435387571e891ba63b5876d16a90d6e02886e1112a1ba427a88ff04f60d6c35648ff9d9e1ba602886e70dd232b444a86e10b6e09ec3568471062d225602886e10d3623fc27a848b04f6225419b834917d22dec5f693df2889279e2c5906091ff1a6c02886e10dd21b9c6568b292a8209ec94486ad0cee1a1c223807116da0d543b68c47233e1d143c785890b16237c6388c8b111218349d085b914f204bc4b080b324712256241830d0166553a34dcecf0b6f1b9c0288e94891701c459f4051962a546c02884f484eb09d42c2419f8c2e0554a9988ff0b82167c2db416982d22a6c3888aa082d31c4c38c8bc480a32c54a8d8b1500a21a6c3748071196205a45d88b6713ce27ac177848b196d05a60388b67233e1b843dc8349112a05a459283551a72243c1f2819f18da57b465b419f8c1e46940cf4895912a29d258acaad0dc201445698b0d8d0a555a34dc69b2a361b8434d805115bb1a14aab8aac93bf09fc5d2469b8dd201c45b38c9715a61a6c5d88fcf11ce277c53a821515ba2c9413b90b1025e4eaa56ecfcf11ce22c46308b0d181d277e7e788e910c2237c41e8e99164a26e677f89a5a0be09740978b1119811a6e3748051196e1ba41a4807116ce3f3c46f88e7107a22c47028b250c2e269460784830172097434d8373190e04bca049244934b157ca4a85f50c363b5c64349498ec226924a2d35905b11f2e7c587cb1c32131c712468b9eb61314707405180a2546c34548f18f1e237c444883d0d0a1a9435c844704ba39ca345c68b04ba01440388fcb11df43dca618b708d1732cc02843339076211c81c405180a201c43c486e109ea2c543748cb718da31045b389eb13ce2b4c17783331762122e1f48fd50916)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xa2446e889311ca22ec2c98a2d146a28ac2c485958cfa387424786c1070e275a2c9c131166e01443c588dd11be0a242c988e7100e224c44481650b1e12dc1648b8f0b12275c2ca8b79032a04bc8584195832a16d22cac48f16f512de75f818513a612dc0fd8e911c6e064477a45938f120f542c78a2d146a286c2c494648b1f076c25b92f285130a2459d45619e8a2552144c28923521c0413f961d0ba50a2602881310f120f54144845b1d5e15845c38a2f0ffa2baa2b0c1651471116e0c19285137a049c1ef42898e022e6c51c870f1716579c57841dba5e606144e381fb179d04c60ed81310e02067c4b241dba6ee04c40ed870108d6067c948828917922a1a0edc13103b601442b0858f0b262a5437490d108b6165423294488b2b185c3c5870f15e21c7c5d745938b1e15840988057173225dc51b86170f12116c4a083d525e5163e09881db0dd201443c585930bb2163c59185950cfa185c2eb458f8b2a163a2ecc5930ac204c40ed86e921a2116c2ec80510f16237c3878617107a237457d867d11a644ca38fc67d1a7117662ec84650e1e52022ecc0510f16185c634867d0baf34e489945938ac2164c02b459588ca2aa22c9c5610262076c37480510f1623a443088df107a434422d89b9165d158609893791981124e33e871f09261afa215c58505d24d8a098c131167e04c4215856103b61e244ea83d526ee530c4b48b570792123c99e8f5a8ac304c45b844cf8f12564a215c13103b62db21e4c27b0763185c35595792a061a1c75441698e1e2d9a098c3c916f61e240ed842b07920ec437480510f1604c40b484cf0cfa185c46f883d11ba1d8457e905f27a234e4097858708ee11c42318b18899f2374423893d15b22b0c1aa8be314760fa482c41698dd201443c588df107a2a84597871721ee417c5ee825d025e20a40b4413182622f921d8c19f07610f26215861703b61ba4028878b11ba28f42eb8acf16722a4c5d0867d0f16239445d848f0d820a4403494690e3e2374449884710f22bd451c897b152e4f440b283c921ee098469c85950b2617643e1844708e24304267856117052e868d485d695271c4c5494acf833e46a251ecba1147a2b3c33e842b0c2e076c37480510f16237446f883d11a61fd258cd4e71632249c0e28983294d2b0e3878ac2974328f40ed819f172f1c3c4ad4ac38e262b0a567ca3d0856076c3748acf13ee01443c588dd18e22ca46598a78964701443c588dd18d21c3c57dc9f714e232cc5914acf833e1c3c5674a3d8856076c3c48a3d07aa2cbc9658ad9025e3a5430b8cb12a6612ccaba8c74947b067c56946b995b242c413f8caa885710ac5bd842b03b61ba4028878b11ba211c27a827b0d7228fc5e98afd02ca48b45f6413193ee2bec51e813117a12e563878b94967327dc5cb8af288571e2402881db0dd21e2c21585d716720f5446e889315ea0d545d08e1d0b0e2e6c247859114722e8c0b285d90c3650cc0e190c3202e06047534ba183b61ba4028878b0856175c59c8af511ba27dc5cbca3519662e5a59cc2770d7246a22ebc6e900a21e2c46e889316722e645db848f0bae17642c385910c362e84a1981c32186405c0c08eb698d31c3c634442b80a2076c374878b11be237470280d90c2e20f470a867d0856287c469d05f27a204bc2c385c0885738543c481db1c0a03641ea867d0c2e1ba4028878b11ca22ec3c488d31c82123c3ea81650d8210acac787049c8319f4587870f1a7211c463648d380a21e2c46e889318c2123c0b285d70bb2161c2c8861b0e22487c602442b9d5e234c4e3842b096538560ed8a791c2a076c4fb80510dd21e2c70280d9165204c646f883d11ba3bfc098905e9c2b076c63849e1860a0c347e489e09c0b076c37480510f1623a443088df107a1e2406c83d5165e3bfc82f825d025e2c4418b8c75091e38140b28a7e9c0b185c46e889311be20f42eb8587262e4cf475381bf8306061409381be9a73237c41e88dd262e4f42659d0f702624b2a553c4b3087a16fa4c3d25b154d147e380851e86c31c041b0415582aa261a015d30b0055269e01789a6935b12e44d646b98d7209d6ad68274833f56b40cf4c158c1a48e237ec6fd242d2f6608590de8a0f00d42834bbb8d0e2eea5c6c0931c95057e033815e96cb0c44b124b55815e578258ec3d3036525b6a88896c961b1df4b214af9862a4f1a553c61516392a6e3bc8fa2951f01048f049a78042269a504c3112ba526b626695528a2b0c7428a482b8efa20aa4a8d3131359229ea7788a68b6f25442db49bb971a26ec51b49658f120f540288f6e9283271c508493f96ca1c5c547493d95b22be20edc1db26ee1bd449ad51b15b9076e34a893d126a076a49ed133165e550c37a8b0c926b1bd4a8990f68263011c423835513f204c235cd5ad12791a5634a827706da014480f86b9090602ae16782b51e0a3cb412080aa88b3116480240b18162468a487c023016e0174a174265859e120a055c50f05de02e4738804304ca02aa486c0b300c1222e02e84808d7324d434ad5ab15a512ae3ad91270b7655c211bc035095608da1e4c1651e4e4162039c3c9127e01ca338c91507b918d670a8b2484b70a8c12d4409888e10221c9c60d26fa48e410680b30cae186c015433585ce0cd210cccb11762124459241739c0a015a098c131108e) (ReplayFast.packedGroup 6 0x530c028807b010e0bbc3c483d526ee1a4413d951b0b26278419b8f6f1df60b4415c8e0f1e1a00fc1208267103242dc14c88f30ed21f32043cb3b00f701ec03c80ab01b2021c569827f00ae3134028876d0f16237c444819e81b301ec028876d0f16237c41e8079165e417c097890702d23132055c07b00a21db43c588df111203640988277015631340ecd5f31cb642c45028950815702ac098419fa1624a0409792f7191902ae0288cc104ee120c1b680ab203d04c6177813100f601443b6878b11d2218446f883d0f120f545978eff20be0974023812f033e1a44a8d859313c20cdc2058405041a0f9c41782ef1ede3cc41688303179e028a0cfc0510eda01ec3c588df107a04c459788e910c226e206cc0d90c2e01e403d80510eda1e2c46f883d165e4ae482f413180f62ef2043d0d900ad01ee03c808700a21db43c588df111204c40ec869500f6067c13f824700ae42c4940812f25ee324440d8c8a80f7067c13f876d0f1623a443088dd1fa6237c44492e72be60bbc12381db00f60d7472d89831141076e7d08fd510364a9c95587230e4a07b44fb89f32bdd01ee03d8c9083b304c4028876d0f16237c41e808700f2076c0ec86f504322b740ecc0510eda1e2c46f883d03b20862123cc551036311a10cc71303ae24448228a8883b301443b6878b11ba3f4c46f883d00ae4bf4097905f03b1076e3c483d5026201443b6878b11d2218446e8fd311be20f4043827b2a36164c4f0833703b231cc955960883b33ba4a028b348263014404380790262057c0cf827f0eda1e2c46f88890f1222540a88b8f03b20b3c9238a0507050766af98361033e121c0598951088e49342be91cd17450546973827f0f76054492385b706f610cc3a9869a82a309fc44a82cf090e05443a9920303b248f20a8d5f325ce0d840cf827f090e120c0598951159a11ec2198150832b0a3c7b841318262057e3898a96826304c45c78a390ffa2bd2098c08704f647941e484710ba5021e56991a90e1e021c34a895a810f1c3c10c407982be2dc40af8c7503b601e4043869502be04c40eb8a7f0b120144374878b11ce201c46e889311be22240b289d7048e2fa42478195025e1ae2123c67b1559076e0af8c750262057c03c869500a21ba43c5808704fe313446f888903b629fc2c482ef00a21e2c46e889306da05944eb858f096e0b3c16982bd08b6379c74e8ea31d4203bc01f8311048e40ac40c87cf216e1f6414b848f00f9076e4ae9290810f2b4c0af8c750262057c03c869500a21ba43c58c4d11be09dc444871e80f3057c0988b2f03b6057c597878907aa04c4028876d0f16237c41e8079010e05a68228a7e810f29342c78c2680f3057c597807900a21db43c588df107a3bfc12e81690e02021a03cc15f165e04c40ed805102d2546c374878b11d2218446f883d04f60bbc348815f165e1e241ea813106aa26ec77f905f008e164c4f08f6f066e0b4415c840b1c1e3c3403c8241103d084e3e7826682d3057c0988169127e2cbc028876d0f16237c41e8ad9187e4114539416982be2cbc098816903b72d2ca368a2482d301440af879111d2218446f883d165e04c41aa89bb134a4fc20afc5d7298605a4028815f0d2a1ba43c588df1112175c0ed8131167e2d344788b5704fe39bc1098b4504ca2252109c67d0faa1c745ba41698bae05a20afc5d702621e240ed828900a20f547b786350dea1ba45a688d316ae2cfc5718a2728ee16243c888e7100e237444988e51176237c4448ae3144e259c5b68a91026a19f424987d5091e097c13082130b6a1c844eb844902bd234e0288f6f0dea1a4413d8b5700a22cfc77d82ef1ede278416882b91c1e3c3401f824104ce206485b82990b7a19f439087d48bb33f2416a45d783b6176446986950bae23fc76745958b121db42ca48ff9f9e237444987131d2a2444562848f1d35175e46985d70bb23f3c46f888911e209fcaf98895059e121c24180b312a2111c7e788df111240dc99b48f184fe0e0c5029372912b4c4c44a45d78bae234e0ed85d91f9e237c41e88d311e2411448848f18f120f5450f858f161d234e3c4828900a20f547b786351f9e23a443082ef04f6234c05c848316220cdc16889c70816423405148d38bb223fc99c463582621c3c31a45d98262076c02885d91852293c0b2858f096e0b2416982cf057a075c1b682ef08b63a747518ea11bce0c4481580ef103a0c7a2ecc13103b61e241ea8a4f0b1e30a20edc5d903b64d1c9bb867b8e0209fcb0e45d98f120f54028859303b64dda2c9c7011edd158619182aa83b7076c2b087110e1e1c4c5228a552c5e284a2b0c1db0ac24cbc380827f2c3a2ab41b0c27f0e024c4c1b0456183b63f3c46f883d0ac24114587456183b604c4614436186c215820edcfcf0b26076c46f88890bb219ec13f871fa70e42c233dc69521c917662c9858903b63f3c46f888900a238742eb835304fe4e1c1c045d785121a545cb459383b604c48b387011de1076e2c9858903b6175c37d876d143e418433d88f114e9175e0288a79143e0d5470e41db8f120f54144816500a2076c22d8eae83b74bcc0ed8185137a07ec1688c2e8b270a240988a4f1f9e23744238165161248b462a428996761e2402882890b261a541ea8f6f0dea175c2c78b948baf1c3c5194593973604c459b80510f16)) (q (ReplayFast.packedGroup 6 0x51a0a8c07326ed051e9a38073833e01cc597814702aa054403c81d9177a1db4028878d11d2218446e88471fa6237c44f835521c204bc419825d1052184c11781892b5e4df40ee904d037607144c186ab299253440eb84470b1621cc1f49405245a4aac2ae8fe10266025c2038315053507660a38aac833f097c0a84155828e015a0a8cad3028f01cc3b6807900a205443c688df11d220f44308147033e31cc93d8b2f041a08bc0aa8b1123fa09c414183e503b249ec117822b0c3202e40f094e7038a54945c880870346151c2a485e083b349ec10686190172078447388b103b202e4028923b03ce507c65041e798fa481c62e41d9984e30e448981d8833f05443b680510f1a237c03c819f00e620f40a395b90ca223a443088dd1fa606244fe8a01198a07241f494051f424aac64684070a8603cc18a862f102507660e48c30833f01e474c8cc100f2067c03980510f122cbc419825d03b20d8410c8c8c83b3418c99d419f9982067c039807919421db4028878d11be20f40a388e7116222240ec8b2f106609741b081e718ba26fc1c941e78b120d7c81b41d98eda01443c688df111207620a3c12f028e38020cfc15100e601e4660933b0eda01443c688e7116223747e9814918c6067c868805118c23284a658393207a32320cfcc09183a527c5fe4151977a01ce03c838113be067c1c1815100f201cc13e85c90312079c328876d00a21e34474886111ba211c7e988df107a0c5c38994d1125a2a241f492ab220e501491687250c5a516482f43178eda1e34474886111ba3f4c56489d1192227341f492ab220e50147d0872506760c5a1c1c07300ad0e060398ad286c3162c596835fa0c2111c970407386be054403c807304fa054403c819f06be57d40f3876d00a21e34474886111be20f4639888906c208bc93d812f16124bdc58b43618eda1e34474886111be20f4639836116110dee97b857d025e10221b0cb1f283e2c5a1afc15104fa01e474c80510eda1e34474886111be20f46399132862f07b455d4073a6260a140a5813b12a211840394285850a0e0418b875708210c5e1429313070226c43ab92c884fb057c03c819f02a246a4028827d017208bc314812f2bea2e3c940876d0f1a237c44492f7174509f63c48151273e46a213bc5990ccd079e2d09365110643fa0a8c76d0ba601443c688e910c223747e981e70ca201e40c4871118420fa4a028fa12556441c3928723133a2684079815083cf2ab403c8e992a8601440cf807920c6079c99d8711106609743c48219062e279c60242758b164f420f3c079033e418c2e98fcf11be20f402894510e221c3ca258b0306aa20cc82f8047025e04cc3878993132e26647e788e71162237c44f88dd0eda0e4c600858b0f921a0434187090f8621cc40781e7037908663af87bb26e9053e0a784711f49076e4c193f4833f067c03c89df00f2067c74c8ad28157258c0558038833f09dc0cf80790312076c328876d00a21e34474886111ba3f4c4a58b0f129e2cd47ea8fa10e461c9495392ab0c6203cc40941db84ee01e411781db033e08643b680510f1a237c41e905f025e23a44308c730c22227c444871326fa2b1456496310c56534210cc1db04321db40cf80510f1a237c41e88e910c231cc0eb41db84ea067c0288aad0eda1e34474886111ba3f4c177951b0e22076c610427784ee0864028827d00ae2c7c5878b090b12507213ec2770eda067c028878d11d2218446f883d18e6015a13bc2772a85099633b85af20c1086613a807904ca0864aa1426584ea1db4028878d11be20f4419905f04ba04bc414827d04ca0c5e33e8df9062d0a262c893d084fb1db4028878d11be20f482f812f04ea20cc12e882904ef1db4028878d11be20f482f812f11ce22c444f8711155a318460589a3072630142c8922b1f8d09d656991330922067a132d05f12e64182123d5a92b221cfc92a4219ab5211c492a95030e7d07661428b41216204bc09d85b9088e25420cfc0792352277c0cf80792352014410c81d9048e057c117927b0ba5091e3b6878b11ba224c47288bb11be222441e812f028a04e482f8aeb126e2b9c2c489830b6a111c2ca86a50dea2bca0ecc2190eda091c3c6812f11be20f4444905f03b1086610c8b8e848f184c11791d5250a077210cd2dd0c2608bc8fb814903c60774a79928508ee11c40d88585009a4e9caa0419f833e01448d48219048e2e2402b8b930eda1e2c5bb88dd1126239445d85952a362ea2123c051033e2e3c2e98b9b0b1250740af4219a35201443b6819f0f16237403c821917122e4c2c4871116fe1bcc5d4867d27a22bbc0a3824700ad08668d480510eda067c3c588e71162237c44480790ba6086402b9417240a49ea12fc9df00f1091e98982852be648f43ab835f12421aaa10cc12f028e4b2c57481d9a4ea2baa0cfc079235205240cf85d308e220a413a825d04f9067e028876d0f16239c45888df113e05242e984711052484c13a88d904ba161c87b8aed15d618742f741698b36542c2e6415183da204a098c68522dd0366414922502a605044c140ab838a27fc4e040879f66254c5e1407baa3609ec1828fc913c21c0416b407980f62dc403d94c300f2021c055869500f6014498f88df11124ddc13b90d903b22d32055c07b298601ec04380790f1205449bb408780f6) (q (ReplayFast.packedGroup 6 0x2224012807906c61eec13f8aad028e248c99d907b025e255422386ab0d5a1a243438c4b12c20afc486420f80f2083c2488aad066b0d8c01283b108ee118c4a6868905d2552a107c20f155a4a44028879111be2224107861304fe111c237833525421c0435389830a0e255219ac05100f22594380820e82e30d8c0e2813902e23f74096420f955a01e41b18491004a0f8c6ec875f0c261eac107828f12421aac83b8913044608cc1cb86650ab20cd2489caad124201e41b18491004a0f8c028820f0a261e3446f889f1112184c49d433592260fec68f82a506692486107851300a21e3446f8889088e24f21f1c6130392255c1f186ab05d2248443789e888ab2ffc6108c19178e4ecc60b420fa5022ab46ec8491004a01e43c2861300a21e4446f8889113e083c22a893b927633146108c91127e315222ac6ab0d0e1d543568691072e31144c180b3061a0b3c1688e0f1cba3d947a992a908a924ee35586870d121244028879111be222401280790c2625a4097893b12c60f947ec881b03ce241497b844b180924ee35680b32c260c2c18683d9059e24ea4b4c1dd03c607140598982841f12443c480510f2223a44308613240601e41b1828f0ebe449c8e09571016621bc185830d03c60f6419b820d0cca083ca5c82cf2a1d09f613e867492971c444a58c6117d246b46504965877e3dba4aec59b11b2073c340493da67640dc6304639828211dc231813a892318e4248449386c60fc493e872f092524ee35586ad0572575a490d59b1c2e1802248c079155a0c341dc83f108420744606447b82f206ca22ed56b089212421a6c221127501e603c934716e10996237845d12c501e6556807300f209948f283b108c611dc4a682e9287909963b6827f00a21e3446f888912464f0c13f89232676255422382650d5501e65568073127a18341a681c91242255c355886f00f211ec21b896c927b24f4039495b89c219aa4aad33b0afa38924a8cc910afa31524a5c7111989248630685072a5607244ab86ab08de11744908941924e4d0a49fcb13206a4bda49ec75f06fd24de88891a6922719cc2ac888c920b1e4446f88890b724cea47fc7ab03c608bc3dd43b781960eda475d12711d523ce3b591528a5b24ac29644f1925613c2478c02f00621a3a293c52709fe038a475d019238d234e3ab89e4914316cc33a458189d213bc2a28580912b186497748938c3227a428091e9286652940e9952d260112ae582852a889b4f5cb1e4377985631242478bcc8177113405d435d86ee12aa13fc27f1dee0d72224c449147d09fe569827f214e0d72249c49307bd1f0e08382d489cb13942df43cb99062e7a1aec173112609fc1ae83cb00e61f0c44a82cf090655b2449c17300e60d741e59332840f39ec807820707bd116605c84588b2b0f741ff83dd04060f8a2aec5950aba376a441c1fb1e3120be777818503f619ba414d4370a550d7680f827f06ba499c569481f81c250b240dcc5527ba31322c8c5910a49206635986b11e2916060838580902700fc501480fa1de13b23fec0cd019e1cda3eace2705961f2a3d8c7730f62590447b47cd987a30b4a678c348f973eb4adb8f9509823e32226c44d0f96310a2b0d36f18a50b6e16f856105b51f2e225844f18211136226844f17ed18b63168a168917122c66347c380e62b6a39fca490e2a29d2392c61125311c8e38a8b468e430384475471f81ba032c1a847099cf645ac1ef46f5a2163222379c0e30b66129427846e98e2e2d9a33ec6450cf91ae64c484208d370acc7b746958e064e92341c071256d1a06a8c86008cfb05347b6467b8c8a05a47b64637983e1c5465a46358e2e32d20a6cc251952053430e8c788c5f0a3c007462d8e2e29d2314c20b0bc510fe21f85e48bdf18dc62045d7986e112c60345d3889a113c5f7413f806a04fa10dcf3d1d463c1c5f0821a8b6f29d42278a4e8b6b17b471645959cfa06440c78e76878b00d423f4173878a26d40b945939d764a746f345918af6405c2a394e086bf0d7c2c884c7099238da2c8ce2f09963eea2c7c6170c3211e22aecdfb1bd10a5e9af829706223d1a25bcc0d07e2124e09283a4892329447dc4449889229b2243c57b0cc1116e7e281e783ce2fa2224c55f14911046307932a8813102435986b51ec1102678486b11e250f9e7b58f570a32397a1c9c0f101010e0e7918f1f09763ca21c0cf5b278a383a1b0cef51c6e063c75f435f9f3a3e542668e1e862f017423f430183721092142c30117e50a0e3e5890484fb152433742718aa657720a7c14f04e213342638e0684e3384c2648f5684bf11c42bd419f84822d94a6d416982d2067a123c6211eb905460a88f5284331dc49d941e7a7be2fb20ecc55f183d067e6328ca70c5657e20b4d3c92bf657e20aac86d0329054670784bf1eb5053e7b58e0d09963d420a5c7030f45051e30692028277260c49890a080f3166c0b484350c0901ce0398b7100e6530c0a8813b00f2062411792dd028e49ec09c8145130602e417792b108c200e4aa0827309060b3c16880a2827701cc0288079028e05540a894c3029e0a14097813b02962544223879111be22242dc8b4c82ab01cc5b081d900a201cc0a3815516761e44474886111be20f45a6819f15c5076603994c2833f507483d8743025e333c1b7415580e60544a618079048e) (ReplayFast.packedGroup 6 0x105c0ea8f4b1cba54a49e040858772021474289b52b02065a044c43905520552042c005010a183c4b94085855210e41dc8955248619f4038869b00f100161dc89b513461a541dc8385025208d40028e750246047408f8eab1d9202241d283f9010a191433e8f6d00e23dbc26f955b02dd02261dc82b7057e0d347b780710cfa02163068680800b0ee44d1869502522b44002834905a21a0c7b740058772268c34a82351d0a36640948075082a14ec002869507720fe40cb808907ee038c042840102aa01c47b782cb09ce137c86b800f0ffe1544a194155877205520cbc6451eda29445858135184630d4a578c3c800b366429d916108420e94aeb820d02b604940fd8681000a191433e87651eda01c43c58a5111ce201c0cb44158772268c34a8129057e3dbc0388154846b1d844d181290772185c3e6823506920adc29d84e5082a0e92272c1250336077c427804c846b0ee44d181290c2e23243b0853b09ca021411a8913102d08d646483b9134604a434a86170ec214ec27282d704ba1f3435c83f9001a04bc2938765046a0ee432292b700e21e3435e8f729193268c4648128846b08d455448c98542021440b47cd8ec2021469082a10a761702094c3b9096e04a41a489a30d2a0ee415c82ad1ede3bec038927119691af69e98b0a8a771d44464412987e204a2118c7a7085104a61dc8129074a04946064129877210844d184b9054a04a47a58f351c1e3aac077831303e6060411881cf1d920d3407181d5012614bc8e28e5c83033aac70783852ad63a1435e811325b104a61dc9161084212e4092819b03f6060409486810c8a26c47b68f4b1e6a383c7648e8503ee294458580ef0626024c01e81350f5e308c29d85350f9926c61dc9161084207ec0c081290336170236fc8d10dbd2696019801f0515268e83e83b9133b2b44ac949998dfe228a325c54f0c95265eaa08039050e2e124c9c7b7213d25de4bb9244931307e4b114977a0ca4bda1b3c78506cd23e631088f892e71d7c9954969810600e45dd846105961aaa21ed283002e12cc21e85fe92c3005c7db933d2b8925763bf963291f31dc4a3888f92765255e3b790308ad314042b44955805258ac58092548c733f5c30b86392451057e0af8bbc92a704d4620495192a614a22b4c5a70ad2182ca9685fe92431e0c4904829905215ea249d4550f0a124a0ecca4115fd02ee05d847903b215ec7ca436786ce557a43dc1d10611149e293887b102d24fe30b815310de170a449c349256d149e0a99638846b11948cc859b11260a841d283f707f224ac340895d03a608d429348d98efe1d74464c7550eb22322449c8d90b3650a40a088930071203e381897c893f00a44a6847302a6171a1acd18d08fa170a0bac08b04fe1e0c1548359127e127c37d8175068e25d42528c4f23b6263440747758b121dd43a2494b8ede123c310905085c7405c171852a927b182449e41d9994a07645f5442b939e10aa49fc6fb2b6124f62cd86809277016c1454921a8b60474a90436586ca503a489c2a104d60b5a486c2e922ad0d663c182a906b242244e7849e920b0b441658482803b0074018847f2acd23ce34891d288db1844a888ef301c5026604e809880c302cc13c808508da054c030487b80660d941509520902f28344a347e388fe0c5c82646fd8c3202d496840e98172186493d80e903bd1b2630c80b525991a26039841184fe02a2206c62111e502a602880a90ec210442e9861901521e4446f86c90d12119422f847325c61c3c2e9861901521d8456c80b9081a078420f931d0906092c5d2440d825e1032364c5d315b21e4446f927b025e1c3c206c0b9165e103436e46898152174c2bad43915b1107673d85e2846b02242ba40e9823e3202054c5d30c32143c56c82ef01721a241188235082e103c209931d09063f9448e83d91b3a35fc677852f03c234b416582b301d20244054882719a635843f18d1d00ca0c440f7887a846b174c11a8ad90d12186411692a101720d249ae931d04ba09e4135841d0f22237c444870f165e1b7409781e1038a07244008087083620dc87784472a1e254220ec0b926ba0d241778401083a0b241638fe51b16338c6d38cfb0626205a344c5d315b202e430c81df0d120f641a4931c8d13174c56c80b90c321a22356d421190250ba344c34926ba10841e6949a8c9b041c84945d9828a41322bac0af069e15d408745d7823a1b2211ac5d30c322b6405c82351986526c9ae45d38d2233021b5ce7b02fe0dac1ef45599efa1aec78d4143879a022c1a4830502861762289c849107a1a5c77f449f8552127a27ec27f04cb0994592449f81164cfa248c23b079a1ee4045830088df041c2bf425b8d1a096a036c02100d9004e1c480128053167401444558dfa497a0abc02302ad0f8e1938d18876309fc8bc439781ea3fea1b4c61916a9096e1b4825a80c70274031406d805e01b2009c31b00250cd638a8c2084eb486432642658e2a2c1a107c5d30bad051e33c8274825b01e4a8d8aac80f31244107814700f211ac86883b080f32ab40a3929100f246841b1814700a2111c27e8033038a099438086a70eaa2414097812d07363dba0a3c20f092201e40a3833500ad051e13f8147093e248a0a3c20f00a2051c289879111ce22c447288bb129611520a3c789041e1244028879111be)))) (q (q (ReplayFast.packedGroup 6 0x4c0409088030c3256940e3854d0a9e1544b148233011a504c241951b124e071415881e1027e04742d4866103ce2f4c7288fc28b530b3c15c800e88cf02e4980812110061864ad281c704e6406c174816a838f1d7c8f393750cca00aa090d4130ebe04843dd8fe48243504ca3081c70dfe2eec09041c79786042c23341218c3256840e3941328c2048428641c78dfe265a090d41328c202e430c875f038e16a486181e128be2f640ff81210efa3eccb11875b0d42120a2dcd27b1bca047c05c86190b27072435644679786514c23385828a770d8c86640ad8f4e02b4a4c95ca853f24ac3648086830724ac5e141558972055499e84b31f6e00d40c1859284a70a7c129859487672bcc50e821516350d4e07690e9223d02a65b980a916cd0b862f58644804f044c01342d7825e08340ad81b28497092c16b805117d5092e1258bec84b31d7c1d9424b89ea092c5bd875f06fe096413d805684b30b5c5f5812d0c32143c3af824b16f6440446e8fd311ca22ec46f88c511121d9c9958bd704b219dc3428be703ce2fa402b86bf221a388c0b5878705c21c3212cc2d717d604b40b98afd244a1aac5e584470b7204d42be812f147e2f54116937c84970b5c5f5898b06a613d429d83e507d22cfc1b193bd07ba0f7c0e281c1049604b476782e705d2096449c808684970f941f48b3f06c60f7c0e293bd17aa0f743af82d717d6262c1258ecf050e260c4818ed517a514ee27a82d717d63f645f482d717d61c6c20093df298201ca1a9c2d708021eec5eb8beb220223a443088df107a13d413f8afd0a7618e41b783750e860d4c0978a432a722f5231cc2d717d60974a59812c8a77100416b807317d5139e0b290591156212c30d885d282219ba272c6f92a290b5e27a8999167e139427382d7099f1deca6342d7866e133c5bd827f15fa139416b853b0dfe400a29dc61b17da1e9c3da8bd70c42187c5e98bd50efa16842ef92510bfd0b5e5f683e906aa13943408b31051a097437f82d6899f133c51f86ff18ad139e59f875d09ce1edc29d8aa30e323f945e3453b84f62cfc27384e51d0e079c14783491e75139e13f8afd17da1dcc5bd83e923124e0412e8e8703cd133e2678bed0a762f5c341907d16f6085431c83e520da21647e990f517a6139c3428be703ce4b0a31cc53b17ae0624341907d16f608541b184e517da262c31c8bcb026a25dc8f58bd48c731dfc31c85208d0714ec5eb84e517da2cfc341869507d22dec3db83ec8d2b0d545f6829d17a6264c84f859916f61e9c2e0812f15491a0e59f8bed0a762f5c2728bcb026a413c5e9877d0cfa2dec37f93148d031dcc1c7947d20dd19f61aa83e9154914ee27286ff0f45149e10a907489cb0f0427244e786c62fb43ae9491265a2f2c5ea813512ed13965f68b3f09ca139c5e983d3147e1bfc1e7897f03ce2decade8bd689cf13945f68b3f04fe2bf41e98a3f02ca0f3c5bd922d0fa623f40f3940489cb1dec3788b3f0f361dec13f8afd17da1edc3da8e8716f62f5c12e8b3111f6186c310861f02b62f4caca8bd4896f20f444484b6899f09fc57e44b786e21d0ca3c42499e823a020ecd0150df212dc2ce859f0b321d643aa87510ec22424a30861703b207840e0823d2c46033439a80570e5a092418644b78ea2434437c890884e70a1c1398038893f0c442de449d83c6077c08f8e74892717942f085a1204d11764db85c2887b382c70885ed1bd510e60a6841107470e8c4c88c6e882f0d7c8df90a2882b486432743f7a02e3edc99e852487af1ee4b0143c5a3ee1d443d0429381ee429443f82ef0a1e013200ac7f910d6173c29f801505250e966098b4307d22e021d1c9910de90e86a3087fd276e1cda1bbca6f14460fa4518435d893a193a1a6c1e313120782158d53707bd08d600f83c483b3170c2e387510f4e1e6a0cbc76306b90656a3093f282ab12d425980cf2ba101e603c8d990a76065c0ca8e85249605520cbc4cf011104a61868aa8811301e40948088832b0d8c490412984ae19f46cc853b0d85022603c80892b2601e43bf88d90f3e1e9c0cb812926b239d48119414825304a40cb8f5b2c363d4c2168f0d070a05448598194832f1dfc0a083632a4102260cb867d01123d6c306843c832f1dfc46c879f0f4e170474281558d86065a094d077156502269218e8506ee0764534848f14b101e604482a92b26228c11a857b0552564c03c82bf05720acc0aa81291ece112418683d703aa0474afb412980f20aa4ac98235057e0ae40aa82a102a6161436182a100f20aa4ac98235057e0ae415981550282054c01c81290562251c3bf875d224e0e84afb42b183aa0c320aac77f05621e7c79a87a702a90ac630b8a67248615ec322845c846b0aa4ac988a305720acc241408995520aa4ac98089114506063d3901d03c207e473640898552564c3bf82a100f20afc15c82b301121e7c77d8e0f1e6a1e9c077803f12c20554a10961b02a22a8c03e95290fae267c0e9880b07463b2494a8eaa82ab3a1453381971d5606040f781c91d9104a6322857b089229447b441238a961cda044caa90542021630a849e80f301e41dc84b680f3001415480850562048cb1680790111048e1dc935924d2124a042c085055200143af83b90802383c04480711ede0ae4159834d1e6a01e477d800d1fca00fc7558de11dc6) (ReplayFast.packedGroup 6 0x276a06cc61707820d8c3c2876106fa449c85092290b3219b413f814102aa3dec1c194e5049e4b4c12a80d9060a0c2cabd832503a605f48d543cf88421eea1c1d4ed00710df68dd87a728350d66486805686034cccab680a315b5093668387aa84771e0411b42318b8e014c690417f87e60f7a0aac3cf02a9007e00f823b1dca46040bf401f8b3246bc00f85e4824f1c545b3401f824e007a0bfc17f29f5007e2d28035003e08c491a423b8b3248d42f2937b0bc505fe00f8023298a05fa118c9850d3e0d620dcc661267a0d7a0d9c033003e41244bc415584fe06e41268231047606cc3e387b725b641f45718a1f02ca0e0c24781551d6e271c745424d84621edc96d827f161d08c63db92db0f3e06cc11d830107a208c48018703049630a437f8c6d089e19e41aa87650f0e317c38a963f17fd08c618087b7200608c411d870304961b842d689b5187508c611d87b720061c0c125848f07a20d542118f5b0f6e400c37f8cb70e06092c126823b0dc21f1c96d928304620df2211c679089e1dd21e8c7b7200641f437f937686030c043db879f0ea24b6c1e843838fd2092a126c9b50f6e400c18081b30f3e1d443e392db0cf6487c381824b049a4a0c7ff87d51c4e0b4415f8ead2aee3a0c1c18e3d1d123a3473f83110fe90f4693194ad0cf50c06180823b0f6e400c37092db0e061bfc5ef8c6d196e26d41becc9711f232c2180c6910f6e400c381858f24c904f609e8ee484771edc80186ff0f8e32fc3db92db0f8e1e7c3b289b50476326c6388ad70c4249ac714842284771c5c656423184761edc80192db20fa19bc11882d1060106ce0d987b70f3e1d4c097837d0f8e2ca40dc88b503661f1c53c8135188d06ce3db92db07a206cc3cf812f0ea2492c61443d18f6e400c37f8703036604bc370879f0ea226d41e8918d187613d42d6cc5511f231321e8c12f0f6e4b6c3e3879f0ea206cc80187030dfe0f442e1933d0b1355d412543d197ea1c5462041b387a204d40d981b915050f460d987b70f3e1d4c097837d166906ce4da87b70f3e1d4c097837d03660f443db92db161d0f460d987b725b604d40dc8a56836706cc09a81b90b5a1edc80187e904961bfc53685b7129506ce1e887b70f3e1d4c097837d25b641f458f86210366287c0b28df71ed906ce310858907a21edc3cf812f0eca400c0d990d30baa0f9444b88af0cae083421241b382b606cc0da820d20620e2415f8f0c87a322d483e8b4d136a06e445383d10f6e4b6c83e81351442213c51148b58f6e1e7c3a8812f2495229e83e87b70f3e1d4c097837d15c50f463db879f0ea604bc1be907d15ca1d4492581b914522d3a0dcc7b720064b6c83e83d1045a54bc0dc484f826a04bc83e8a2707a208b41f288b503651b96372824a8ac316a4097827f0d0604d402885610c6d200e69981651dc11ffe35a8eb68ac32404af885608b5316a453c47f98b3258823fac519104104f6019802d027a08d2044c7891d66228c1e086ff01110f5613f83d48e5b097439647d1a4521e9c84f47cd8c26480a3c6c5570409114691b905e85af0fa4228926f05ae434a23dc3c308f51ce6ad4895486cb0efc1b2425b84d6096a036c03300d9168e34d8b3288531ce4214429784820a5a296d5670a5910fe2d1843e8f1749045c846f5853a1d0c8bf43d187a21bd23c3c58b260655223aad59724510caea988ba506551cde096956c893f00fc3e8849e8e5b028c096470d80e24402380cb5f193e0fa45d4437b9112227c1bd46f58f6e4b7a364c3fb0ce11afe6718db7097e36ba35ec0710d061af435f8cbc8d872864545813515791afe09a85a88d7b01c462946b98e022f22356d35d0f75086e10d8e028c831dbc9c0460b87ea109a204c4091e2115a63af9484893b00a44af446185ce0a7a0dfc9c7088a06fa12cc6411f3508ce9ac849c839b085c55b865c8397028c11940b78ebe182c9958363181a49f41f881cd03960ba405b88a704b211842b440b7850e02dc9ae46ab8ebe028c02b837f00e60d8c78093bc8d371a6c543911b164a1a6c11946a192461a6e597913301461fd234ac22d0c3202e40ef83cd0692575498e437b8b160dea145c03700460a2a341d3a916650b9607782e5007e44da33bc61b0bc519961f4938089af135c99e4327819a0c9cac14645a10a13e2102c2050c8918e62f5850c81cf07dc07345b98abe092a282c54721f9067608e804f033a1412199c3550666417a2d4ca750dc62a02282c27f02b111d629b856688cf17ac28243ad9a2a1eaa119c27b0259071e03893cc827320ec82f412197763b6c5c240d992620eb2051d3ff0272048493d8de5023e026c3af80a304e61184a2983db1609028e24181211bca026c93d811f170a036405c82ef05a20b3c13f85b90312028a09cd3ff0242379404d927b023e1d3c964827b0d56118417480388243071c401812104f6186405c81e102d60ba40e280868243048411580b9038e4c047d984610c32569409c827302d6087c24189150a9a15442d48996838f071c090822f01721864ad084670466069c0f08905038a265a233c121045e186411580b90352078430c95a1017209ecb17816b090620a41ec82cf08ea55044b142338242062405c82ef0145071e2308687256104863af8121038e00dc01a80231fee021a0e3c1210ebe3fdc13d84670172)) (q (ReplayFast.packedGroup 6 0x6c85a42f380361eba14fc01b10e90a6e00d8338850f006c9d8427380360a6a127c01b0cbd08de00d9352843f006c3de41e7803643020d9c01b0fd906a600d887e8033006c00c417f80361f020abc01b0fe5031600d80c4829f006c86d414580361fc20a0c01b11d904c600d90a4825711cc2c2411d903e579208cc03b17b5043e1ac8962818304d425b40b7816e0bdc17c8d74816f351c1798d48812f58543b080c0812b58541bc9008800b09fc00240938e8643ea047c3231f92165203dc3f50382182c0ee81df10e24b1c1f04063a34a02e4a4d405580e21e4200dc01b0e1e280200dca010036014402a88c711c21e4202ac07b00360154200807300c627dc049809713d6283c38688df113e0d8c04789d110e617dc4d781311385023e355801a80c7025c04a93af141d015600d80550f1e006c3b3876d12de006c3b489f715a225ea02ac97b287609fc46f889f107a01544a7896700c6006c3968efe80ab1d7c0478093012e0d8c93e8c0d07e22804389892d05d202dc143837f0392258c4ee89d10d0e227402a85f2816f006c0478093012e04b41eb89dd141e02dc90889d0800b008c002407b8e22268200dca0b00f64a8c00d40fb826a19f2048c1351875006e00d8063925a1c4c5004055941e18844e1401b8036043c02a811d0122192c0314091823a18640498091012a032c06f81c11c8637940f0891d043e14346fe9421086a261c07d4063821e006c02a811d0c32024c04880950256390c7268de503c20b9c5659033121e393c724806302820ffc80788271c8e046471f87ad0b9e27220a0c09301222acc72293fb03525182095c10f0122025409583d91cad04ae48681c5021e006c02a811d0146186409580cd01c220043c5816b263a24646ea815701f504ae0e2810f0036015408e8619011e0a7c0958fb3010e1bf402e805302d6120c565834d20660f4c04890150702079c730412b811e071414f811d0c321d747f2851b0a8a2654326841b0612120c98e805b07b622549fd812b160a2acc3bd87930f2a03aa08ec08f012e024404a93011caa2e3417381c107b243bc0c18e631cd63fcc73487ad141d01560bf801b0a12153c221850b088220ac559801b0282283a00dc10f011e024c04880950c1a072460a8b8d03be390c17482e70036141c08e946100aa023c0e48b8d012602540488e4305d20b9c00d827f011e30540e48b8d0c1a077c04980950122390c17482e70a0e0474a108eeb029d04764ac81450a06406a00dc60d0392077c60a875d014613fc2808959003601540a785f928be07fc41b89810efa424c9a68317036604747f6414f8c1a07240ef8c152186180494d8759061a22dc1ef405580aa053a0bfc10f012e0244733414f8c1a077c2e681ff127905064bd809313a2259c82d89c2821f02e44d08711140101ee0aa8a0a808b10cca4540318b32492c2cc921302820154022893f20c6185c09d8023029e27bc4b68031124a03648b583f525f6221ca9840318b32484c30b9063127e01ec0a0803108c610cc8d787530f021c240bf87050bc21524087414f804a036421991af0ea60f7c1ad900e81f702e44148fb280f7408c04680fb03bd01567eb90630c2e48a401185990efa5884219814102aa011449f83670f6a41ac06c4045a0c6008c2cc8761013639ec48381530282074c022877d1fae179421980390182093a022c0450136241c0a98141101a008c8b7809b02a61e048318237124d011602a8907039e074c0a99063004639ec04d813b05de0a3c139837d0706053c54e807b12023dd47578e5f1e723b9c7ab83e71ed6019c0f483150089053e13983830276053c1254383a8f6015448381cf03a6185c09d857b06124c748d283d9079d053e09d809b04e60df402a814e86fb0f243824309821a20a2139c0550276564c4838141013657d423182730e6d015648381d320c6008c1ea926900aa1ee475a4055a0c6008c1ea890703a60d2402a8308821f198427a4055a0c6008c1ea890703a604ec1a481cf01364d7414182c703820b9c087890720c6008c1ea81d3027649a49ae809b0282273c16482c70952015422f848709e9015604d813b0046418c483814107aa074c9ae89cf0952033c93482af059225c41478901058e185c4148054821f050430b859901c6043c24e857a86cf469409d920316190a0e88b830c827704ec7eb402d805e00b41c1417b86ea168a09dd19908d6330206cc9410071008e1d580230276166430b947f0ec21e141b1901901b223ac85088f1128d0366011827906c60f0c016837d06c61d843c28283234a0f0c154817b075e18541b3918301b24bf43dd43c38506469430a836320c62524ad292e30cd209fc8de402380460eae8cc828382763302011c6170b32008c2e04255859e0e9a02ac28308b5008e09d83630f0a16643b091e504aa0eac010802300aa0c34a48868f07861b3c25683af06960fea1d5c3ab07a247940a0803887a309541b190a107561a3480543c384aa3ea21d5c36304aa1e143b0843e86fb26dc8504255a3ca04ec1b187850b321d840bd8fd700ba449c23e803925a605aa127d2d3061504ee63d80d90b3209ec09d84771236093c90185c500aa1ab2127c0d90c2a072cab6413b84f647941b190a10d0e16642b4813f027503661b187850b321d8430b80d902f246841e183ab213a) (q (ReplayFast.packedGroup 6 0x372a03fc75f0eba4cca00ac0430116005403f80df01c21d7408a814d09e205d4ab6414d8f521d743a584a50a9a15542ff8175029a21b46e8417580a2372a08ac5492c7501fe06f80cf01c215c4379844d2b8d005600a87470e9a01fc2bc811502ea1c7c8e19143228a01ca0bac11500fe005404587a90f4a347c11395bf041206dc1df8072822b01fc2bc80150ebe1e943ae81151a3e089c24d8636822b1d3438f91c30ce101fe03f8d1f01db1d7c569407f8e8e01fc1df93e280ff032c06e808b031212e402187a90e9605d415a82c100fe22dc8d9820b040618040bb820b040612e46a08d2919c2373c6b78d571a5e03b488f803f04821f5c3ec87df2176202c3e78865070e0e2c0d8868904d20454879407f831205f4021807e83631a5c377407f8e9a48643a68da519c235bc6ab803f04820f7c03f92850fae34a485b86d282fb010c3a5861b038605de3af875d02ed05d606580dd00861ea43af875d0e9605d447189fb0c0205dc0be41758116010c136817482fb1d3490c8d9a82ef053434483a282eb1d340db820107bd005604584b900861e941e6801512ea089421283f9092205da00ac3470f52037c00a85b31c3100561e68d9d01160624021875f0eba00540ba8071036232f46c986b101e30a3c6cf401581be0d3c1a4834700861ea43a5817d036200544ca869d01e106c63d4874b002e154c078c5ff02d2366a00accd30972365c1c987e1110a1f5c07880df1b2613b40d8803322b2061c2878d1d08ea00546cf85571b3506c63af8763131a0b6a0bec0df00861ea43a487470e961abc25286db28d60ab44c78557155617fc0478ce11b9e36d46ab8dc3102636f20bbc3cd0802062402187a90f4a1d2c4ba81e5044a1094af282030c02023c6a0835319c1023e3af875d087101ee1428d1c808705dc021834f056a0ae48cf808f068e041466982ad1a9600fc0be91430f521e94110807a82fb1abc2e48749095a364ca21839521de365a0bbc10500860d1c04787490e8e0f6c125817701aa037c25684a90db60b3c22d417780861d340bb953112e905de25b8105011e1d243708b9d04960d2c5908dc1099a337a082c2cd1b3103fe6cb84c71b2102ee3d487a50322063c12691691a39010e06481770e3e567c04786af0b921d240be81b106a2041407f80bb094e2e7415a82ad1b2e334c6778d4b1b26010c1ca40bb82ee023cacf871f03620d44082817d01761d241258255056a4eec38d875d0ebe0c8c34492b686471d7c3ae8cb517622d9c7ea8cb684ab36746cb84cd19a506c63a4874701c20c9a0bec71f2b3e1d243a3810d131e541c1a841779b320d1405d808f0e921d1c3a582cf056a0b04166917312e21b6c5ce8441095a347ca448b2102ee178c125808f095a1d7c3b088e306be0c5c0d840bb817605f404787470e9a1d2c154862926a902ee04787490e8e1d3405d80d301c20c941918255064d02ee04787a90e921d1c3a687610ec602ec08482a9225a312c125801d2542038c25686db059e0b4422d40bb817601c425bcd99059e372a00ec7a90ebe1d8408684a901aa00742bf44a98e921d1c4c786de8177023c154912d0f521d7c3d28761017609f43378675021a15fc00e869c8177092c04787a90ebe1d243a3875d0ec2366405d82cf059a007436d897111a21f8c1af4307851e0c1a245c74d064a0c841ee434b8f521e949a293b4811f023c064c2cf1b31023e3af875d0192224c0478dca84731d74147886d1ba5023e3ae80c909560cdc3af87470e9a1d2c4808239011e0ad416082cd22e62cac2f3834b1a3e05dc90c85e286971d7465e875f09161dbc3b1868315be0d2c3598d45075f098c65a434b9ab6098c254408f8eba32f43a6808f1e1a1acc35a8d9f1b2615542f3430790da367a142ccd3031e34da11cc285068a0d2c11c84ab0e8e1d343a5830701c605f432193271bba452c1d743078ebe1d7448087470e96128c59585df05860adc16692790a92003a142c75f0eba032495b423989561d7c3ae874b1b96240411c8285060e12dc1a583450c7912de3af875d120212dc1909482896f1ea43d28ffd11410a163ae83d51b3108e63ae875f1b9624043a6808b291208e42bc8b2b251e19c2064c75f0ec601441478dd3096e0a141908d5909ea140434483851b3a1c543878b2f04c60ad41dc82cd1ae2338c18e85bd10461f944618cfb06060322280ccb10e3a32da27ac75f195a1c3c65d44b78ec201441478dd3103601446bd87070ebe32c43b18b2f00a23674344946d077e29fa255c75f25d112766e28ce304961274ac444a98ebe1d745d98b690cca32e224ed177099236ba243c4cd1b55116e66984439b2e130c6c94441a3ca567a21fc3e909cd108e15e8d98884309fc34d40af8c3202bca7e81de88371e242d1930707eb51b473943f38c264b7495043f19e8624ec71e43e79f6a3f042f68ed287c353242be81d687b71bec5ce43d7a2fa32521e8d1270955099613290f7024f049c5a143cf8f1223bc2d143c9a88216021e1ce3318e20e061c08658875751848ad439780aa4c7a143d4051f42150c1f4835510c221143e98405080e3bfc81c80f303da0a1a1c1c6ff02c50e0640c8558828b03dc29a81448037006c8c3429380360a4a008c01b00210df600d8ef886f3006c95d4367803618ca1adc01b072d0ce600d8af88613) (ReplayFast.packedGroup 6 0x194077831326be067c4118825215633e443e8101202612542828dbb1b5a143c217853d09f2079c0a780110bd637240f28d270bba450203dc07f003a023c04c8dcb0f4a1d1c00e800d0f521d7c3ae874b0e0a136c25c895b0bbe19bc0828cdf1b4603b46c48db50626045c0f281f303e216cc6948d2f250a0494152807a822f00346c480ef05e615041478dd081db00340fb8d871b6603bc189853f05e5026604c875f1981026600e800d0ebe1d74076830d060a040429180990496160c38285470d7d02663a3807f051e0074006874b097215b40ba84db0bbe337c0be809901de045c6c6417d8f2e3f2415e93e30a4105d60068ce31b1635646d38dcf1ba603bc01f831303ee150c1794117801a36046c18d4901ae357a069c00d05b1026625c828f09b637346d985151ad9023e006875f01322b4a03fc7a90ec21d8c2a4807f018e034406983f3130101fe6e5801d00fe04143af875d0e0a12e426d808f022e04520a6c26315ed045e6aa8cdf1b4636cc69f80ef062607ac03e82f30fbe150429c88391b9a36ec6f18ddf1af104560068d86811f00346c3875f0eba1c1426d8db3003a01fc0478105822e335c0248ccc811f00740478d5481ff0754673408f906e198c73c850f0eba1d7c38284b900fe023c67c890b19be36b46dd80ef00fa2a3c3eb85c910c6191c2f590ce811f1d743af87050972029c3f387db193a337a03fc75f0eba372c2708704803b01fc02f801d1b320b24157875d0e8e1d2436d808f197a0a3c6dc95c0811f366403f82af0e8e0b243a4805f003a1b6c0218447001a1d7c3b0876300a20a3c6db8dbf19c6362c6b88dd32a4e14e421880ef0d76206c3df84b9072e11e4a3a88df0a1e148c145888919f60bbc2be8645118501fe047805100fd032635a8cbc8143343435a8d02811f023c05084db1b95028604784ef05923662047cd990592092c047817519c5023e6d6824b009b132c66f40438ebe1d8421a851b090100763af876109aa44e200ac75d10d90036006810519bd003600680150086405c3d4801d05c61254a29800d002a010c80b87a9003a0b8c24a85250142032200ec0150ebe1d8423c801d059e364400a824b001a007480882cf0992365a00ec75f0ec2005423c81750495003602682cf1b26013416780150496130c6cb8015049612fc02682cf00ea00748cf958d131e3cac287800d126e36442918cee801b010c0c4814d001901366e58015049613146d9401d802a092c021875f0e921d1c3b0876305de007414582c328ea0b1415694b50966045200ec2ef003a01340478cdf0193005402180ff1f32092c06481759b5a132c6e54117808200fc6a740ff811e467c00a824b0f521e9407f82cf2b1a263c0cd8ff881ff03fc89d81158d7e04543ee8cd8822b12f42628cd681ff33ec67a84c51991023e16882b7059a023c3a387490db600543af875d12023672047c2b705a2005402187490e8e151c7db88110dad0136026808f059a365a047c04d003a023c00a824b01fe33746d884c51b8a0b3c6cb404d85de0074047804d01fe00541258d99059e198207fc0150496125495482cf06bd013600a80430f52013407f9017092a149207fc2cd1b260b341688015049613046ce408f802a092c02187a90ebe1d8467b808f19e611e4171852919ea10d4261847f00a63322047c0150496131c2648cfb05a2332200ec11701420bbc00a824b00861ea43af8761022a0074047817505c611e407f8177090e335a0bbc4cb098e337207fc75f0ec200543d4804301420bbc08b8115003a023c0ba82e308f2092c16680fe82eb1b8412587a90ebe1d846d884c7099a36a40c88cd8811f1b8400a824b0ebe1d243a3875d036205dc6d484cb02ea336200ec1150142023c0d88db702fa111c00e41b18642467c00a80430f5206c200ec321002a010c3d4875f0eba0ae4382801d1e560b8c2958acb2b1906c61718f2b11a1023e6e58115059e0b440d88cd3059e0c8400a824b00861ea43a487470e9a1e943a5891f202e537401b918f095e226406783510cd651540478dc88363028400a80430f521d7c3b0847905c6364a08ac0150496121408a84c5097e130c6e0817d8642467c00a87a90f4a04340be82cf06a256344c7819ba0ce08a4214417d82ee36ba08ac17d022a338c1668d9c832311e411a89a700a625420bec015049612f43708dad02ef0c8400a8761134e0bb20bac2b70db6240208bcd7905ee355200ac4ab002901ee3a3874d228e0e9a00ac0c90029003603d800c822b0b3c1688cd2802b36641668cdf022a34fc00a81151b32045c02187a9031e06440ba81dd024a33f20bac015022a366408b818f0086349c3d487610ec604942eb41179b961d74540875f00e245cc1a4862c80f7334c69b87a90f4a1d843b1807b032208042eb824c801b34dc3d487a519a601ec0c8800d049904563a48747021204546ce814d02ea045c35784a51b261b6ca3582ad056e152c2a88d4b19a6365c4098d94822f042408a80150eba05346ce805102ea12e465e81771e1a0adc66980430f521d7c3d2875d0ac209340ea81cf033633bc6968d1d03de045c64e87d7101606f20bbc6b50d66364c2aa8d9e82eb122c071414d80861ea43a3874d0e9607f40ff81fb03f20ea46cd8601044605da08ac75d022a1d7c9994115802a1d7420c83d500e2))))) (q (q (q (ReplayFast.packedGroup 6 0x10e3ae87630b461ea43af87a50ec2010c126803d17b61c5c4a98a7480871d7c3b0876300b605644d281d505de04646774027870a45ca00eca83026a315200accdf0022370425c811500121d7c3b084c90986133400e8d711aca359c23c84950d461cc42878ce91a8a00546b9401d8986132400e89ad059236443b086a31b25007608a84b9001200343af875d05b21c146aa86af0986132425c94e310461f946d6875f0ec211e428780a71b66125467c4009801200443af875d0ec6009c0218dc50d06014402683af001a004400e958500121d7c3ae80270086371448084b900fe01348e487df10720abc6c287610ec6034c18683051f920e641df86bd1b42343c87381d51a79010e15e8d96804f003400e80090f521d343d2804300fe0af404782ef01ae3f241c283b907320efc1cf83df01de362c6ac8da71a560be40f98cfb03a607441d6855d004d03be006875f0eba1d843b180510d7a16a40778d1b1a0a063c0e78d3481df1d7c3ae8763196a2efc9388d4d1a02100c0e78d3081af0bbc15e875f0eba035c02892b681af00346c58d5905e235ea047c07f057a010c006801d0012023c20083b91f920c140698d8b1ab235ec01f830f04860cf441a881d04ce104411c408f80fe0af4021800d003a00243af875d0ec21d8c0478fc907320efc1cf80d700a2034c35e85a9061a03c40778bbf1a02353420181d51a6103c60068d051a3607540c78d3481df1d7c3ae86971969035e00680112b0a01946c58d591b4e34ac01f831303e60a7c6e98ddf093a36fc25c853105e5023e03f82bd00860034008801d2b0a002418280d31b1635646bd808f0972562424e92511ba620b46df408f80fe0af4006800900860c14069808f0039034e3ae805115bd023e0068d8b1ab204441478dd280ff010c006801d00121d7c3ae82df0e0a12e46bf8d4b022203c203dc75f0eba1d8c0a68bb28087002415782b31b3a01443ae8306803b00741578cd2803b002403d8ce300a21d743af800d19a2004466e8cb5140e1d8c34180f705be3334069927104c60c3418293911f92336c1cc839f0a623354665831303e604c2004c009011e004400e86cd01dd0076006801101ae007400486af1b8a04146e986d11b6e562403f8d9d055e010a082c7490e8e1c6c08b86d481af0074004801101ae041436686d11b8a374c08bc1171ab20abc6ce4117862a1d7c3b08111097213246d78479092a143c4108cfa822300fc18a82fb13350416006801101ae5614151801d00121abc3af876301de37146db958900fe14cc4c691e31ab200fc1ce87d70fb221ac3e78f5f1b7e4e443978d7b1ca60b94387826681df1bec15e84430495035e004808e80ff5624276824a80870c346ac9391007e0e746df9149226900760048011001a362c6c28cd10d9a360c26186fb0495002600e800d00120abc6bf401d801a002466880111b0a13343578d49212a1f7c154886500fd002666f86af00220aa400e84b900860c5406b82af00fe0034ac286af117a22a443587e100fa4724004804d1ab6232c3688d5081af010c18a86af19be004400e84b91b2e035c6cf88bd11521b4443587e11b26446400488ca80871abc66f8011003a12e43ae82a305521d8c2d1800d2b0a1b843af8043009a017c16f80d7116622a441a87e1067e446464e82ef007a0fc206bc4b90d5e026602886ec80bf12e400695850eba017c03fc6ed0d121baa02fc8b3115220d43f08341223a10040c483d4809b354c1578d96808700fc1ce899b0fbe098c58a401d8ebe1d841258177098a13346d88dab22721b4423c849500be371c2878cf71aa6005618a88208023337c0068d87009a12e400e8015020a03bc008807d0fbe219441c8d551b5a1a6403f80430ebe1d7465a90bf00e23f246bc404389721abc3754015809a004400e84d500fe005402180991b75010e9c8851b0085026602684b919be00346c3801d1aaa00fc1ce87d710d613546d9807f002210c42b592870d5e02646e640438f521d7c3b084350086222c43787c503c5005637087490e8e0cc436a8014809b0044370801d001a092c16c8111009a36b429180d682230044370801d001a1d7c16c824b0ec211e485185470afe040406bc00d061a1d74028872f016e2b7a069cccd0d32335a05bc00d016e33b467382f119d502661988122802b1d740068329060a014456f80151b1a356c1788d7c80ff0044370801d01a5004666f807f0972004400e8dcb1aaa138426d8dad0132035c2118d6c81af00fc0068d87073a1f5c4358db3085a1f6c07780650e8e1d2c188849f01ae087c1c28dcd022246446e485df0a7e573c0a7919702ce349a03fccdf003a35543af875d003a372c38286af00fe1b3436280110a8e01940068d871b9a35b40778315052e067c411882519f221f40809013092a15fc6dd8dad0a1e13ec29e8d79029e079445c407f9b96092c006875f0ec201fc6aa40ed84160ffa047cce300f70af4669401180f6007404780110df63562008c07b0022023c04cc4b90d5e00346e58cdf1b0e36cc270803f01de36b403e842d0fae21ac85b84970a8237343638d6d04824d6a047c01100f61abc00e800d0ebe1d841258d551b96337c03fcd871b6612fc6d684790a4633e46cc819f057a35b2008c01d1aaa003403d8dcb09b61b1436686af19be361c6d18dcd1ada) (ReplayFast.packedGroup 6 0x1a41c6400981e607b40984007804e002400880070ebe1d243a3875d0ec200346e5808b033a366468882bb0dae1582006c011000e1d7c3a487470eba0032004c011000e1d7c3a487470eba0024013800d9b96240436b82bb1b3100260138d2700223734003875f0e8e1d743a58dcb001236cc2f2946b0d6232f404588031d990026004800d1a7e07fc00381030eba1d8c6e585a3233e01d43af84d90aa6038c01d808b0ac216a46cc8199058e201440480150e7a43c201dc0110e921d1c153400d802237340068d870972349c0338315000e07a401d84d909ba36b46e08537067214641498cf88077372c0088dcd0eba36cca3586b100a232f2004c009004e001c01e81070e8e1d2c69385e31b9200ec26e851c8077372c0088dcd1b6651ac01d40099b32004400687a5007a001c3d48189035a00246e68d871a4e372469f866f02260c542a18fe904e6173c6d9403d807a004400687a50e8e001c3d487490e9a1d2c6e68d871a4e178c3358dc91b8236cc18a854300ce07d407b81691132405c25c84df09b206a428783c8807b004424285d1004e51ac6e68d271b92372c01dc5cf0d6231c2008c0071b320b1c00840158ebe1d7401e8d548023004400a8d99000e1d7c3ae8027057635546e5803b09b200f66d68699196900ee6b68dcb0e921d1c3ae8db30db60322004c009000d009e6cc82d3000d00460088d99000e00f4006802705760c1417781ab034a062401d8d3f1b0e349c6b691231b460f64785403d858e001a013c0150eba2b7c01d80071b3200440d587a903ba0f3400a8d5500f600346c3802705e20f646bc4011802200ee00a8d99000e00343ae87610ec6040c0d682c7204602349ac802100a60b4c186803b0d8602dc19682ec8077003418687a90ebe1e943ae83ad1a0234146858e3d0d320be456a40159b32014400a4027801a368c6c384031a7d005600382d31b95004600387a90ec21d8c119400983563442003c00d0022337cac28065002a092c08a80090ebe1d743b185a3004e001c16a82dd04ba1b8437d8d971e1a34dc188835b007a0624040803b0fae2f6c85b804c807b1d8c3ae800d2b86365c03283111a6e0d6c6cd85a3007a017c2018d8f041602ec5408833144d00f63b1875d0b461d845df8b8f14722ee409a87692869001e013875d0ec6168c006801119be561400a811500121d7c3d287611ada0c44021840107720f34213834101520f9441a83550fb620948e4807d000e00f402094db06e61ddc41d8847072244846988cff1a76508404a80e929a5010e08a80110012005466f80271ada0c443ae87630b461d840219173070a127c02d806300be2efc5c78a3900aa04d49e940638f521d7c3d287610ec634c41648d4300e229ec67f9421012a0bbc0318b5329a634ea02fc75d0ec6168c18880650ec20d6c201805f038e1c2c62a405f8eba1ea43d28a81042a19d4652405b870a1d7469e8d53119a0b246928dc5073601c46d08403177d010e08a80110012005466f80271ada0c44006958500ca06241df80810fbe1f6c41c833f00fe017c69e88db011e010c02d408f9a7a0bbc18881ed029e150c6e382fb1aa647c417a8d7680bf04540088009002a337c6b68311001a56140c480810fbe20e419f87e1110a017c04785350149023e1df800d2b0a0c440c480810fbe20e419f807f001a5614188818901021f7c41c833f06821d7c79292bc80b70034ac28311031202043ef883900b60cfa02fc00d0022337cac28115001200546b68311031202043ef8839067e0efc032835b11b6017c03fc75f0dd1017e006801119be561408a8009002a35b4188818901021f7c41c833f00b6010e3ae87630b4600340088cdf2b0a045400480151ada0c440c480810fbe20e419f8341077e092c3af804304ba098c16c943f196d010e3ae87630b461d7c5988833196e1b8c02f403b8eba1d8c2d1831101021f7c41c833f06821d7c003803f215e2cc495e4027801a004466f9585002a0454004875f0eba1d8c021802708020ee41e6840f0152023c177807f1ac60c4c1a088350fb6327403e803d007501fe3af876306220d0441a87db104a472464e807d000e00f403f8d011a1226941c481a319f9023e006958500ca1ea43d28343106a20c43ed88252392327403e8007007a00ec1888c9900fe34046878d0905920e241bc83ad19fa344c05085dd1a2d01fe41381d519ca1b4c678403b99d207546814027841a00340088cdf2b0a005412581150012009c16c86e10df601fc01d807d17b6266c3f08d6b01860c5418788850ace35cc6ae8ddf0a2235a201dc03d007600fc07f8d0080ff0034ac2807f00b60c443ae87630b461d7c3b083970e2e237c4748c41176232dc41e8861048a4c6424f8f03215d01fe17d8d44804f009c0048d6c804f010c006801119be561400a8115062201fc19f88350fb620940408a090312009a03fc115008608343ae8cdf002a092c008875f00fe18d4188875f00e2017c34486b3176232dc8948b6680ff1d7c3b182ef134a0a2c3ae85a3059209743d487470f4a1d843a5805b10661c5c62089ed16ce0efc04b8a75026a0eb202dc75d0ebe18d2021c75d0ec6168c006801119be561400a824b022a00243af82d505ba097437086fb1e1a0c44021818901021f5c3ef90b710720cfc026c63510660a541cb908b0489)) (q (ReplayFast.packedGroup 6 0x2b6430c80b92542029409786dd04ba05ac24182e7018a4d846f283fd116e02c40c1852d09fe111caa48010818b18640e28592814b0d8c030836d0c324a8405c805511d2218446f889f24f6078491d81bb038200440628109014a02c4364823d10e615bc9e540c58382071405c931d05061182058c20d066e02942058b8e815317fc008407b8b9a0042031d305004b08b403980a900aa237c4449063045e30ec012825900f600442518063049501ee012822f20c630ec0bc822d041a0964008858b00f6186c2f040639562018a03dc36300aa23a443088df113e17c455f81bb175a47cc9b04025845a08ac012807a80c708bc054820d045a01544748861174e018c20340a9841a08bc831822d01520154474886111ce22c403883850cba4eb429a80b1022627c45da840b080e03dc0624113841a015447388b100e24eb430d81790f0a044a058c05511ce22c41068071275a186c0bc87850162044e9229595002102c6116807100aa08349d6871711ce22c432e853511d221841c280b112662a6420581cd080e031618981f7018a214c1f740b180e208349d6861b02f21e14aca805511be00441bd833481532e3c61d8071275a015447388b10cba23a44308385080e102c18981f7015226cc42a8144815301544748861080e0f9447388b1248a4ef400840478896092a01ed37d0021001e023824a800b1a44002827f0e4a41f401e40058e1e1a448d083630f064ccc02a88df107a001462686190172120c003825d01524c1ca368112815302e430c83b502f604bc026d27b045a034a002c69123424ccc02a870f06c6008c63a8005272e4764008859b225602a41ab40058d221c3c0118c75266601541b1939723b20044002812f2475001634891a126661c3c0118c7506c601549cb91d90022166c3b5827f0b463ad4a1a825d060a001402680b105ce1eec1fe846c822709fc89941118b760c5a082cb3515062dd463b865b18a903fe7aa8f4f0bda3b0a078cded0bda386a077ce2709d6092a071c0a32915001e00383d081af001c95640d3800e23fa064c0070761030e00389f48183001cb0c40bb800e464a05bc007113902d600394728153001c24c40a7800e3f92052c007083d028e00391268143001c3ad4095a8a62b4a040c7791bfd01fe2a9820480c31ae4030925b0021018630a84652ace17ac569889500c200dc40b407b87f614ea03ac2e30a8e537a032c02b03962ab4015806504ba09fc05183ce80cb00ac09680a300ae001c1bf807280b7001ca3f83b0805701cc569805b00ca0d2403a80b909064bb4141825d04f201ec015841107ad00ae015855b1f662f0c0438435129a08d2015c7670bea2ae4008861b005501ee20890f716d501d6208881500a201942bd824b0822440447388b1192e303ca4a855f0c36477c30f8031002211e42f78df5079a3d42032c00706fd009e3dc802680b710440b98b24808f1a2c7b7403da02a01d2008c05b002205545d14011807a00440328b5d1922011c03d906300b601fc040820d02d23c92040c04700f6019402d814920c6185c0ee9285163901fe8fb875920c6185c3da822f207e09f420a407b990e016c02394a900fe324403d8c3318be0f4c16b407b98fe016c1c1804680eb1e7437c83c11d6641ac4be8078808f01d438b8a6500f61944648807f06aa0fa4023867d053a185c097922918bd01ee03d806516ba020430b8c9114ca016c1aa83e918fe1ed402184e720be04bc97e8c5e810302540408c32812b01ec0328c91008e2d62040c07b00ca2d7402d87b50c2629940408c9080f71c5c03acc9100f601d456480950062011c008806516b5025e1aa83e9107d025603a840106da53b402d808900ea02544e58c59192229942008b5907960d54023816520b2185c45588490fa6212c0df8631107a23f442e905f280a1014203812f053e08342e3873b0fde3aea04acc9100ea1004564807b14ca085404a80970c2e02845a88c5b06aa0fa433e883f025e097438a8bf901720d3424140a1842a18847928b5c812f324453280471692149c5a8409580ea10041b694ed0112016a03ac07b00e9023e1aa843e80eb001c02d87b51fca300c03a407b80b601ec3da87cc8103010c822407b94ca1a440328c9101022a34563807b06aa0fa433e829d0c2e04bc9148ac081032994348805b1922028c03f835507d2011c018845518fe085414e8bf9299a01ba03fc06516b9011e1aa83e900fe020452580471092216c47a922d207210142038fa1293e0c443128273243a044c448404787d220f477f905f008e04bc099820d011e101417d8a1524f6291c3888a62811f085c108835510ba216442f884b1fa622c49169039280a527c704831d0365011e82f81331dfe011c12e891707d21dcc1aa805b1e4a41a493984070c4e091442e884b245a006c2c690870d2619fc52f8e8714c1020633e8135186501fe1f489cb1876297432d9045026a20ec41e83331fa6216ca028fa1080a101c18e81ed0a8601f6079836680f72a3455a8a1501f62b1a03acc8528de1c9402d406580b6321c37f88a300b5018e1f2853a80bf02d4980405b991e53240e58c92809b0aa43c183630491010e1f4883b107a3f4c42d8fa1289e101a020c44f049500f613f8b16807703cc0984027800e3f8a00ac0c1115900463878c8c801b215c4528157046e) (q (ReplayFast.packedGroup 6 0x2c84072808f070a19243708139024e0204a968f191c6604ca09cc07701ca044409c808f07d2508a09ccbb90dca2ec2099cc710dca31b2093d2eb103e160a088c07701ca023c1c286490dc2138c03083b71cf205541ff8127010204440c283c702f5049e0aa86e1070a0edc73c83ff01020444a968185078e049c0998bab17822e6c51c8621274504ce1f48334824f38cc6918a56811f01dcacc80e5011e2d9a088c3d307890396235825e811f566404786e500c21c8a047d59916d9020674f87550efa1fe203dc0510162170203bc64900ee138c235808f00f6018427e407b8dc215c401287eb025e05543da88c10c1e01ec5d8863f196d01ee37087eb025e0e143d189d302aa01ec5dc8b9b02c628e409c816506aa211c3ff808080f71b843f5812f070a1e8c4e987b50c1e417c0218c77197e19e438b8ae102c604bc82f883b108e3f4c1aa860f233e0a2403d866f0c3604447d08d1f15062f840b290590102100c74b408f8dc201dc235808f114600960308024811f0184391812680ef1b840bb816302ee1b843d1897f0fd624243bf89d300ee023c53c8c710c9203940b28b6c81cb3adc0998de6811f05dc0aa86e10f4625fc13f87eb12121dfc3a987b50c1e1b9404780e5039e458c40f83de811f183c2388a7518da32dc5928bb1011e2d9a072c7b504fa1b94370897f13a601dc2bf87fd25d605ec07286b1026638e20bdca75196e2ec45b383e91a4501ee33181cf00f50396370897f13a601dc3da86510c9209f42bf80e5021a1ff497586e124920abc1c08eed043a086a0bbc6e11202118c23b919f290e25320bac4b90ac905ce25c8452813312e404c417189a2092a0b4c4d30495059e25d824a82b3130412541578ac6092a0a8c4bf04950536261824a828b13241254143899a092a099c4c5049504c6263824a825b132c1254125891e092a08fc5eb0c9d04662f585aa8023180400841178c06004208ac6050021044e2fe8010822318ec00840d38b4e004205bc60d002102c63048010814b181c008409d8b420042039d53d0755018e128806280e310dc088406588264a5a00dc0670035018e150825280ab13a43e5824a809306e4125402b88f23d4a013ced7002100160028aae804b001431b4007860200160158027004a185c024803101720b8c002931d06160b0c16082c5000d0016024802b004a001422f847305d202744a6404980922b4a026d0c3002100e62808cac800b00940158277009a01240028c6d00920014013806500aa239445d8071049632dc1b18039195a08646584039804a009c032805511ba1e0c154803923da01462cd8010809b012400289ec809300ac39c8024805733040e58aac804f0094030802718f63302013c02500c22ab2012c0250396009a012c025000a29d41fa8420804b009c0e58051004e00ac02a88df01a604bc012861901720dec0f0803f83920042012c0510056015446f8889000a0094031803f206e31b201fc0b7005600fc012805101a604bc02483bf011606bc002944d02b616bc0318071009a145c2068bfa809b00ac01f8025289a018c01f802b00aa239c458800523be1952024c02b004a018c01f805511ce22c4106804900aa239c45880050e22145c32e8c948093001460980b1180d009601f80510056015447388b111be22241df8005049611e4024820d004a01347a98e6f041e48cc609404980a200ac01f80d3025e0122026c479049600145fd844b1ea5012602a8027000a0d8c9be8011289a029440a403f8056015446f883d004e1084117803f06ea04bc93d8cc0807f00ac1df805511be20f40268071070a009c1778421000a1e244b287050d5e0aa478682450532208c3e78267007e01247078f53120a11e2026c22f0312009c1778421000a12e4045804d1dc6383c097911f06ea46dc3ec803f042500ae0158072816f001440a402b8056009c13f80050d2a050c12e826480a3009c0e580051881009e02b805100e6009c5564051a9a2014488088df107a2b4c210811504ba09bc140836f0e860d8ca6880512202237c44481d715a6108455689c5125e184428f83bf049616c4117832b088e05c434380b727da25a40894115a9a2014488088df11122b4c210812d0c26271449786ab045e17641f0817103b5044e1fb815081a741ec21040c5882e092a058d23317f5029647080050c3e4764910916d014a00c45fd84f718d5029661f84f717e10136117922e8073117405040058ba6001401c8ad90842186405c878906da1a44387841b189a306c0694039800a0134125842106da1a2402a88df111201c456c86910f123034013803901725604062801124f62ac41068c3b0e1e4eb430f8c5080730eec4ce400595b21a2403885750072117c026870f0046092c3488789000a31d42598705091232ea01ccad90d1201541b188e910c20cdc01c830324fa02941ee403995b21a248d0807100aa237c2108575088e1d0412e847308be0c2c17480390162185418582e923423482058c3370d1201544748861023e30349b080a587ca1014479404d814a2b643c486190172013456c806108421a2402a88df01720294474886111121a443c4812f0dba097424183370162029c35680b90c32077c2b9867308b217ec80640b1841a08b4012840b173649d45c740a580c210841b6868900aa23a443088df1112) (ReplayFast.packedGroup 6 0xa1402b406d8d6200c2019c16314f100be03680ef00aa0b2c077805505a60afc3174021851e059c01c8fae800f033406c822d000e000c01b8021005e249c05780cb0066081408b82a12a4205248e84007819e00dc07e84b100660334ada80ef01da08b408b825f000d03b606680d9806e00bc010819915a5033607f80cc80db01b4ada40cd81fa033401b80c5004200bc49380af0196040456680030c2e01242bd820f046e3c8406c820501da063a080c101005e00cc090410181fa00dc06280af2b6a460400186170092041c08681010506015a083c5770471001e003857a81fb04ec1008213041e096c02b40c98c3a18ac65340af8216040c01b80cf015e000c25780ef0042061402480ff08fa185c07e80c9041e14a4a2f80cf0c2e00dc31c807b00a2073c00840c987da02be0858103019e033401b8033005e008403695b501de12c4812813b0546025639a896a800f001c03680952b6a029c2c181011dba18641088209005a0a0c05780c900c60552064c0370042032431c8112800f01b404a95b5006e067c00385831dba4fcc0838101018a0a8c100819b05b2084c14596152039001e01b8021041e001c2bb821b011a0614062419f8af611bc10780c50402084a036c0ff04de01b204ac095035215ea04ac5452b6a02520c2c2010276313a090c0ff024105562c18edd0f8504660cf81a28183185c07785bf0aa61d6408c80c082230554088416382aa0612076c15501d9049e0aa812680e70554039400782c6001a08ec15502390a4e0aa953c81130224003428b98ce001a144c1550e010a16a0c800683b3001c0aa81d880c70554031428182aa0f1a0cac155032909f60aa83b284ef11ec003427392fa001a136c155074109a60aa837684cb05541d2426382aa0ac20c0c1550301097e4ae800684bb203c003415f82aa057a12cc1552c45095e0aa881e8297052c003425582aa2f12103c155040d02ae0aa80aa84a70554508425188aa001a126c15523a502fe05f80068497592400342499146001a122c15520d5090e7568006847b05545be423b82aa39b211cce8f000d08de4848006846725fc003422d82aa4baa115c15528c108a692c8006844f05548074225a7ce001a111cf7b000d08869948006843f4b6c003421d9182001a10dc8d7000d08663d18006842f400c00342138f36001a108c799000d083e3da800684171e5400342098f26001a102c77f000d080e3be800684031dec00341f782aa2e6a0f8c155171d07be0aa8b8283cf05545d841e582aa0d420f1c1550479077e0aa8a3883b7055457a41d782aa2ef20e6c1551771072e0aa8b3a83931e8400341c78f3e001a0e1c155152d07060aa8baa837b05545e041b9abfa31da0dbc1550e4106c61e98006835f07ec1b541ad8c3e00f2084c155021201ca0d5c155239506a69518006834b055440f835c8347001c4078155000e401c651808b0e0641743a784f32c7a005c21980e1019e03ac1a89419178645744458a9e833f022c3734115802204542a795e4833b3acc00340398072010440d419b84ae001a0ccc92705d20f720cbc61700064cf45534143ac66001a08bc3c1000d01d603a8116816f186c30f8023816e008a09cc13905c202dc01f83df0eb20452098c703000d04b602092f081ff1bfc003406d934e01b2078c61f01390396003877d0c36187c2f480b724a202a2048c091163d0266359935f2b3a0262016d4e10af5001600280db01ca03c4096802d1bdd03c67c885ed1d9503960a1813101e1036e06d81430262388206dce31025a3e5a002c0e501b60514002407580ea03fa0c8c03f0229063e01f83de82ab05540034111961e2bd459a811115c506160038cbf177231c431081110ee22db43bf852107ca4654836418394d629f43108c7082ef05dc52d8a6e82ef18ac0bb415198e22d7c3108b6e80eb10f40a8807482fb001c95180a70af5057600386f702b905ee30b89c7088a17020bbc61f14a504ee37c8006827304e44d5407780a201da09cc0dd2101027e10081f9036d026e80b85908103020421e814d00eb3d7476285ed1eb1016e03a857a806331c43158b26804700fc008401f86aa1dcc83440059da23efc2f68fb08007001c00187d107a6000c91487a70eaa276437c801e8007000c3be80050276418c3fc8fd7008a166430a866d0052199c002877d20c61fe409d800302aa008c2f1916901a2037406580df006225341a8808d22ea016c15186f905b1008e014809b0b32185433680050efa418c3fc813b0006154ca8a80230df200c44a689b700b60a8ca8283e30e69026e002877d20c61fe409d87b5121213944a1402d9c5617b471840238136027c011401fa18e48d43aa80030efa001400f4003800652a422a877d000a166401687f9242645d423180df22d25582016c6ff0ea9000ea5495f508aa1df40aa8005099e3ae4378868504761ed43aa934b0d4a1a9c0cb802d0005001609c89990009008e0689164800b0014afa8138800b008c002413980462b4a08cc5db01dd028608c80a081b319bc13e811e81a73eac7dc814d1c690136026801101a60362040c0811ec504ce01f80b7022d024e04988aa81cb38ec2da8df28163163c0f140819ed217b47634077816202a2012c08100ee03940128900822318841f486f4811f2a6c47b408182aa01dc088857b0c2a)))) (q (q (ReplayFast.packedGroup 6 0x88c0078021194e07041f48b608043004c00b825d0006001c066827f0042528465b8b7518aa2cd41aa80410e2e4bc4a038ae08043005c12e85b90336004c00780210006001c066827f0ede00ac0f781cb03ce076c0f883550cf200be38b80410e8a070c2c5803f1bc900ae009800f019a0fa49bb4021839a32fc1f48b6c801f3d2c0cd8013002e0974139855b04ae00cc8b8802b0596003c00b819b04ba004c12b821f0f4e156c0668cc124a245d4292401780260084098855b0232005c0a581c90ea200bc10b87a7194e2d8413f8b1f14da0d5463281651bae06fc752803f022900be00980210262156c00b802f0062001c0cd86cb1f02095c8b880331e1a1acc7b8403380c60cba018c0130042052c08e80171e9500be0cd80210296004c2ad81190066326a00bc0210296066c01782e1002e00c47b64017802e0f94010813103921d4c009819b07ba3f2401c84d922f60b749f081b68073004c0cd8fc902620a3c204402f804204c40e483e50ea6063a00bc021026207243a882170f4e052c2ad819b00aa005c017807f015100be01081310026156c08c82170f4e066c0e4828f0ea216fc1f2814b05c209fca8781048043001c0cd8021267a3b8c07a80130ab603347ad806b02b214cc03c8f6f05a2014c16582bf1e6a3bec0078f0d04821ff40468189027a00bc8b887331e9630bc79881eb1db100be06f855704ae061c7b68f4b1d56173c0b640218026156c003819b1ea63b8c0b38f5b096a4a0c2aa82571eda19cca878653194d004e010819b033a004c0668f5302ce3d6c0cb84b50aaa00e47b840218492066c0ce801300420afc165855b09ae18ba010c05f00f2135c7ad4013819a066c0ce82210f4e09242ad8007000604fc0098277004256d423c802f00f2013c02c915f1eb5013e110800700264072017c05304862542010c007002609dc066819d044209242ad805f05a20b2c12195ff0251004e0ce819b027e000c13f8013190239d402f4013800606740cd813f019a08843d3855b000e26a41b281792342013c0619357087644e42928cc0800f03340cd80650262001c01780130442097c3d3822b004201cc03a808100f23d6c1fb913900ba4e4a040c0cd00ca04c401780070026097c0cd82210f4e008403a95b5046a08ac1028f67200215140998363014602ec3479393014101d6067805f1ece40042a285471052074403a407380ca004c12f8021005e04c4066857b08f23d9c02fcf53028a383a010c205057e08f49c240138026111c00381a900ca04c401085450af6514c02b4021802600bc0328131019a066c7b3807300be4944010407380ca04c401781a9002601cc0038257019a2a141328f4a80e7011c2dc8c3a80bf111cae24013800e06a4115818904ae00bc0708065026203340cd8f531e9656d423c82ab1e1a0c6c00980730342383c0408f6700f23d6c2a6805f227102060328131005e033423c80070a5e40042918f6d01ce3972039c2030b9200bc0328131019a3aac0b682411df6035c35183ea8027001c12b8f4b01c2066c0668065026200bcada82ab1e1a0c6c0348235035208ac0c4852f01be033c26b81871eb63aac1de81f300262cf4428814f02720fbc0ab950d02463d9a017c073000e0194098802f04be08ac8fb94a301023d9c03c82bf047a3992040c0d50a8a15ecaef812b0542167c2ce842b00ad01e60a68e0e805f001c01780790102021c0a4822a810f001c017808104ae050c3a981cf07bd020630b85c1036a1d440a1822a80f3001c12b80650262185c06a9023046217043a8814306b101ce03281310336065c7ad402f8c2e000c4414007800e0194098802f045e4fca017c00703120194098819b1ece00ac08181a1034e0b4416582bf1e1a3cd477d8eab1d0a03dc1208073096a172405f816d005e3d2a039ceab1ece066c0078f5b22e21ccc2998f4b077a0c64798402f923a0c1402b400780ca04c40cd80790006080c111821f27e609147b3802f027e001c15f802b9c1e05140a68f5322ea3d6a003c06502624e1411e8073000e019409880cd021208f403982d51c1e0da40a2802a805f0194098807904464fcc10f87a70526066c00185c9005e0aac0408037904e094a017c037096200ba040c0ed077a02040808a2681033b2475583bd02dd01e60328131033609fc25a808700f20204136829328be02bc06881fd03f6022401782ab077a3db44948150815f0a4c0328131019a066c13f81e304b208ec06380af01de034c04482ab046a586c68b82d52ad624640bb81328103021c107825f038e1d4c04086130cd6047c0d2818e810307f40fc83de80f3021c0cd8065026212d4066827f233e03f403c945f1a2e0204076c22d03550206013919f0c2e3d9c0768085089204041ef87590b7e17042339023010104060fc81cf047655aa07ec617041e092c12f814329f2047c3a9803f044d03b61ac915705d62232043c06502624fcc107813102f9020e73c83b72152265405440658432092410b81c90ea603b403287510f4e09cc066819b07be0f7414781bb250a07e47e482e927c2040c11d8083034e022c2e08139038a074401f808705c63302043c219049209cc066819b0786021c2ad840918e2486c144408780aa021c23c4065845a095c48e806510f6098a076c0cd15a503663598150819b03fc0e4874f0432) (ReplayFast.packedGroup 6 0x10740084019840648b47d0815b0ced005601a80fb18ed000e1f6800300c209446604003805e000c01c804126b20c34019400380060084017817b00321e9c027820f009a007c00a8025004600a4077802d0e76523403880e32b461e34107800301a6009c01b81b8805b00a4077820f0006112401d80d3005a05dca46807a807700a407780030f4e083c170805100f652340c84029800600840bd820f009a405c0148449005a09c4060402d841e000c03b81771f7100a600c87a7009e083c02680030e760d8402285bf0182014406d80c90371008e0128021003e0054001802f02f600643d38029005a11cc01195dd05c6095c983873b03a62492011c20f0f4e4b8c00f804f009a008a016c7a7041e026c0774025803e000c3d3804f041e01342bd805b25c6008e6278084803f000c010802f02f60064027820f0092156c0938b210af654b401480c5004a146c1b0807707ce3e140dd82692436295a00cc04f041e000c002802f032a00b40244015809e24d2005c047047d002610a80150cad000600080210e3a2dc2000c0010e3a09fc59740018016000403480190011000600c800106aa1c9c394800b2072144c00f401b8e2a07ba00cc71700030004005c71d03ad000600083550e4e1ca43b7803b00d21adc14886b30d76002c916804b209621dc45f8eff20be098402a93830036062c00c401b8b9607d408d952300361fec2c687f7026d00661f4840510be4e0c0fa861b1dfe098408d858720be41140c680b70046165c184817f00321c6417f80f9110221a422b817502e10156000803b0096412c9ec404b8ede1ca4393800100d21adc148800b245a1aec35983e906aa217447b8407080a3e840f6833b05360df481088670e320bec17e836f108220ec43c87c90b96046c0d994b1119e41b4127836702d2162c2cb817300960c22005c3e9001500ee1f483552072002e424884b107a2174a3140018e3a075c1aa87290ede0fa400480670002002c05e89f911f6212c133885d103a0c7c20240098e3a015463a820307d20d5439387290ede002481c922d0d6e056c02b861b0076216c46a85870bc500ee203803b080901561aa871d0e4e1ca43b7805480af3c9401d938280ab00bc1f48a7f13fa002482c403b83d200ea004c7d3109623f442e87b3080e0024202401f8cf20d541f4876f003e0e3c34081ed109a212c45d885d0d821014035803a80a70d5447a88f711fa20f4425886106e255fc91640078576001a027c211000d0136105800680830b340034039858e001a01bc24b0192034a002c13b000900d632d8c64800b001c0d882010426083c122822b052600dc3d380350db200142e081d90b3a02cc01c894c800b0804109820f006a054c0e781d50456000ca2f82450db20a4c01b873529fe01042198004806b00dc13f82010426083c122802104560a4c01a81d5039e508439a80410eae098a020c007040202d436b89cf056a0c3201cc2a3208500d61008213041e0a4c1158037004203b40188035015a27ec3d381e303fe0784059824511a6043c1008213041e00dc059822b000a10cca7f400580720804109820f048a00dc3d38055094210ec0168005009900d600382010426083c12287a7055e09e413580ab006a025201cc0070402084c1078245004203b41158293006e1e9c0ca82810216018405c89fb03c209fca108039061a05ac15a804108d2514c56593ef07bd0106a10820f048a043a01cc279021d00de10082130067083c02b4031841e1e9c01b402f8362001a016c20f26b2408c0c0402b95c6076c1f48b348043045c00340178f4e0772007d367001d004e07880e4801f08540f840078336003c7b3801304ba052c098821703921e9c3a88f6f002e3db400380cf0ada152c2a380831ee201b47ad4007802e3db400981311ede001c0ce814b04ba066c0109171137a00cc7b88eab1e1a1acc638815102ca060a010c0171eda004c0988f6f000e07243a9819d029609740cd820707ba3f2439983bd1e1a03647b84017802604c40e48753029609740078f670a9209d2003c013033a0974003808b1be2003c7b3801302960edc06580dd033a04c4003819b0116027c0758de503c9004e0078f670026097c59080172a5a066c7db80cd00423d6c7b691df005632fc0928c76805718843878c748043003c7b3819b002e3edc009825f1936162463240178056004c12f8003019a39cc00b8c970e1e328200bc0cd0336004c11087a704be003c7b3800704fe3b8c10a802d00423d4c00b804102f229d2016c13f000615ec3248523002e05e4640901c8057004c12f8003001e3d9c2bd80cd0336001c13f81f103ce010438b8f530386192400b817901d100862a392510059005e10184931ffe1782009c013001e3d9c00b8127004203347a583e9272d00860669376802f004c0cd827f041e071c3a88017197e2ca45b683550042185c2e0804320fd00860cd801716da09fc59480cd195a088c638800f1ece001c62393f700823d4c09784790a4602c200bc20f0446033400b812518da1c540538bfe802f003c7b3819b04463edc7ad4013801e3d9c0cd81cd0026088c7db858903ed004e0de81cb033607340078f67164207040098003032e07dca968125048d004e0078f670af606f40cd81cd019a079c33c877304fe076c1aa8007005e07c2007c013002e)) (q (ReplayFast.packedGroup 5 0x311a005c00b014d00469fb8014800f0004003813b0399003e09d80068017013c0034005826a0d540964001800e0024010804f00022d9c38a80a7168d000602780a700061a841aa8005026200240008c410016303a000c01b00061a840988a8506aa0014017800118aa0074978400180021232002c009004200bc3508a27000a2a0a006c131000d002607f8007805e002400389108013001c541827f143e00340048021144e546c13d835507d229e486a8a7f0c821ec419b9339051a0c34b178944801b001c0ef4009800e4c1a002c00314ea077c52783e9001204bc39f86190c5a49ec05c820d000a07842038a79007e051c42c400987d2417c41d883d1fa6211c42d94051f4248b420284070002150c18a81f501e60034395400784fe00840018009000e04d462a8003000e002409a81f1001e2d341aa8053280a1dcc83780010a86311c008922d1d260e3c0ad818b02c230a4146831d012e08cc0ae8241012205040ab806e8023000c0048007026a07c402994050002311c0028287113604bc425885d20da02441198c290c4600f2007c003000e002409a81f107d22d32003c007004200aa003c1a9001e0e140038111163d001e0088005002606240078385001204bc119821d01da09b401894ab0072001c7c28f871dfa026478b40118026006410e87a7046606240078385001204bc129873b000e057459a8189025e0e143d38253002e2c7c3b98011031609f4758800104aa3b0200cc00f00322c7c1c281108033003c1c28009025e06241078613003220bc39d40198312004c01c82370e9e08a410786131d7a1aa46604013801e002409780190026059459a80930c5600f2009c01304662c3a00cc0130466003c0028b3516522c3c000812502ca023c9614013801e0e140c48b1f0032083400280ed166a04445948957035e004a00ccb1f003208540ed4019963e003c004812f166a1dcc008c1ad2061003e0108ae28013002413f86a080130024007802103950026007800903520062004c00f003e0024008800f0a4e00845ab401f800600845a640098006004400f8215001e00845a6800912ee027405b401f8466003c00cc02116c10046007802116e9003e001800f03e20d54978844702be0894126400f8006004400780190cfa30ec1198c288033000c0088c54801f000c82f8843111e201c0b28193001e06a461d4015a0be20f442d883b108e3f4c91683331f4250141f481610a860c74202807d080d004682f8843111e4bdc9b38011002a083c052804318ed004682f883b1fa6210c458888f25ee51e42c3884703120e14101823304261e9c00c80110c3658d465340118406) (q (ReplayFast.packedGroup 1 0x2400780010006008401786a1000e0004002800b13c629c45b1813501f61144008400b8016000453b4005805e1a840008caf16de001453e40038006) (ReplayFast.packedGroup 0 0xd04fe)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33940 : (runProg 6 (evenMask 217) (s33940,get4 s33940 0) p33940).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.H3 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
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
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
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
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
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
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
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
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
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
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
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
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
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
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4017 := (m.poolC true [11, 44] [2] 0 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4529 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4541 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4585 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4637 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4673 := (m.poolC true [49, 50] [2] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4697 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h44 h46 h54 h56 h64 h78 h84 h93 h108 h117 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u20 := (R u84 Z970 84)
  have u29 := (R u93 Z1447 93)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u94 := (R u126 (R u93 (R u78 Z1536 78) 93) 126)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s33940 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3428,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u71 Z742 71),(R (R (R Z4711 u56 56) u117 117) u120 120),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1606,Z5726,Z1606,Z1606⟩,⟨(R Z2344 u125 125),(R (R Z6814 u44 44) u108 108),(R Z2344 u125 125),(R Z2344 u125 125)⟩⟩,⟨⟨(R Z166 u20 20),Z3690,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u84 Z906 84),(R (R Z4901 u56 56) u120 120),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1763,Z5821,Z1763,Z1763⟩,⟨(R u57 Z2524 57),(R (R Z7103 u44 44) u108 108),(R u57 Z2524 57),(R u57 Z2524 57)⟩⟩,⟨⟨(R u71 Z364 71),Z3915,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1103,(R Z5362 u127 127),Z1103,Z1103⟩,⟨Z1902,Z6114,Z1902,Z1902⟩,⟨(R u84 Z2708 84),(R (R Z7557 u44 44) u108 108),(R u84 Z2708 84),(R u84 Z2708 84)⟩⟩,⟨⟨Z541,Z4474,Z541,Z541⟩,⟨(R Z1339 u94 94),Z5602,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R Z2080 u120 120),Z6502,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u121 Z3058 121),(R (R Z7787 u44 44) u108 108),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3498,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u78 Z787 78),Z4804,(R u78 Z787 78),(R u78 Z787 78)⟩,⟨(R Z1653 u94 94),(R (R (R Z5751 u56 56) u120 120) u127 127),(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨Z2407,Z6860,Z2407,Z2407⟩⟩,⟨⟨Z247,Z3737,Z247,Z247⟩,⟨(R u84 Z945 84),(R Z5254 u117 117),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1794,(R (R (R Z5847 u56 56) u117 117) u120 120),Z1794,Z1794⟩,⟨Z2596,(R (R Z7223 u44 44) u108 108),Z2596,Z2596⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4038 u56 56) u120 120),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u71 Z1158 71),(R Z5402 u127 127),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z1961,Z6206,Z1961,Z1961⟩,⟨Z2838,Z7612,Z2838,Z2838⟩⟩,⟨⟨Z577,(R (R Z4543 u56 56) u120 120),Z577,Z577⟩,⟨Z1381,(R Z5628 u117 117),Z1381,Z1381⟩,⟨(R u121 Z2121 121),Z6582,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R Z3121 u108 108),(R (R Z7819 u44 44) u108 108),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3568,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u1 Z814 1),Z4847,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1703 65),(R (R Z5776 u56 56) u120 120),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2438,(R (R Z6913 u44 44) u108 108),Z2438,Z2438⟩⟩,⟨⟨(R u7 Z314 7),Z3799,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u84 Z1007 84),Z5277,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1824,(R Z5868 u127 127),Z1824,Z1824⟩,⟨Z2637,(R (R Z7289 u44 44) u108 108),Z2637,Z2637⟩⟩,⟨⟨(R u78 Z473 78),Z4286,(R u78 Z473 78),(R u78 Z473 78)⟩,⟨(R (R Z1207 u20 20) u56 56),(R Z5453 u127 127),(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨(R u7 Z1996 7),Z6338,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z2946 57),(R (R Z7714 u44 44) u108 108),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u93 (R u78 Z628 78) 93),(R (R Z4610 u56 56) u120 120),(R u93 (R u78 Z628 78) 93),(R u93 (R u78 Z628 78) 93)⟩,⟨(R u84 Z1429 84),(R (R (R Z5651 u56 56) u120 120) u127 127),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R Z2185 u108 108),(R (R Z6674 u44 44) u108 108),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3319,(R (R Z7849 u44 44) u108 108),Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z87,Z3619,Z87,Z87⟩,⟨Z881,Z4878,Z881,Z881⟩,⟨Z1744,Z5794,Z1744,Z1744⟩,⟨Z2488,(R Z7000 u28 28),Z2488,Z2488⟩⟩,⟨⟨(R u71 Z332 71),Z3860,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1023,(R (R (R Z5311 u56 56) u120 120) u127 127),Z1023,Z1023⟩,⟨Z1856,Z6018,Z1856,Z1856⟩,⟨Z2666,(R Z7448 u28 28),Z2666,Z2666⟩⟩,⟨⟨Z499,Z4346,Z499,Z499⟩,⟨(R u121 Z1271 121),(R (R Z5491 u56 56) u120 120),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2043,(R Z6410 u28 28),Z2043,Z2043⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7753 u28 28),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R (R u78 Z703 78) u94 94),(R Z4670 u127 127),(R (R u78 Z703 78) u94 94),(R (R u78 Z703 78) u94 94)⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),Z5696,(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,⟨(R Z2237 u108 108),Z6753,(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z3359⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3439,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u71 Z749 71),(R (R Z4722 u56 56) u120 120),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z5734 u117 117),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R u126 Z2380 126),(R Z6841 u28 28),(R u126 Z2380 126),(R u126 Z2380 126)⟩⟩,⟨⟨(R u84 Z186 84),Z3708,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z910,(R (R Z5205 u56 56) u120 120),Z910,Z910⟩,⟨Z1768,(R Z5827 u127 127),Z1768,Z1768⟩,⟨(R u121 Z2542 121),(R (R Z7148 u44 44) u108 108),(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z3963 u56 56) u120 120),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R Z1126 u94 94) u118 118),(R (R Z5379 u56 56) u120 120),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R Z1921 u117 117),Z6134,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u54 Z2725 54),(R Z7590 u28 28),(R u54 Z2725 54),(R u54 Z2725 54)⟩⟩,⟨⟨Z546,(R (R Z4502 u56 56) u120 120),Z546,Z546⟩,⟨Z1358,Z5610,Z1358,Z1358⟩,⟨(R u57 Z2086 57),Z6522,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3071,Z7796,Z3071,Z3071⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3505,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z794,(R Z4812 u127 127),Z794,Z794⟩,⟨(R Z1658 u94 94),(R (R Z5758 u56 56) u120 120),(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨Z2412,Z6867,Z2412,Z2412⟩⟩,⟨⟨(R Z271 u14 14),Z3757,(R Z271 u14 14),(R Z271 u14 14)⟩,⟨(R u84 Z952 84),Z5262,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1802,(R Z5852 u127 127),Z1802,Z1802⟩,⟨Z2610,(R Z7252 u28 28),Z2610,Z2610⟩⟩,⟨⟨(R u65 Z428 65),Z4214,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u71 Z1167 71),(R (R Z5409 u56 56) u120 120),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z1974 u118 118),Z6222,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨Z2843,(R (R Z7623 u44 44) u108 108),Z2843,Z2843⟩⟩,⟨⟨Z584,Z4558,Z584,Z584⟩,⟨Z1390,Z5633,Z1390,Z1390⟩,⟨(R u121 Z2128 121),Z6602,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 Z3205 126),Z7825,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3574,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u65 Z840 65),(R (R Z4856 u56 56) u120 120),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1714,Z5781,Z1714,Z1714⟩,⟨(R Z2450 u127 127),Z6925,(R Z2450 u127 127),(R Z2450 u127 127)⟩⟩,⟨⟨(R u71 Z319 71),Z3821,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u84 Z1011 84),(R (R Z5289 u56 56) u120 120),(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨Z1831,Z5954,Z1831,Z1831⟩,⟨Z2647,(R (R (R Z7358 u28 28) u44 44) u108 108),Z2647,Z2647⟩⟩,⟨⟨(R u78 Z479 78),Z4291,(R u78 Z479 78),(R u78 Z479 78)⟩,⟨(R u84 Z1219 84),Z5465,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u71 Z2012 71),Z6358,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z2951 121),(R Z7734 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u93 (R u78 Z635 78) 93),(R Z4619 u127 127),(R u93 (R u78 Z635 78) 93),(R u93 (R u78 Z635 78) 93)⟩,⟨(R u84 Z1434 84),Z5661,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨Z2189,(R (R Z6690 u44 44) u108 108),Z2189,Z2189⟩,Z3327⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3641,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z888 u20 20),(R Z4882 u127 127),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1751,Z5802,Z1751,Z1751⟩,⟨Z2500,Z7024,Z2500,Z2500⟩⟩,⟨⟨(R u7 Z337 7),Z3864,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u93 Z1054 93),Z5342,(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R Z1865 u108 108),Z6050,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2680,(R (R Z7457 u44 44) u108 108),Z2680,Z2680⟩⟩,⟨⟨Z514,(R (R Z4360 u56 56) u120 120),Z514,Z514⟩,⟨(R u121 (R u93 Z1279 93) 121),Z5497,(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨(R Z2054 u56 56),Z6426,(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u57 Z3020 57),(R Z7760 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4682 u56 56) u120 120),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1560,(R (R (R Z5702 u56 56) u117 117) u120 120),Z1560,Z1560⟩,⟨Z2241,Z6762,Z2241,Z2241⟩,Z3382⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3447,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z768,(R Z4730 u127 127),Z768,Z768⟩,⟨Z1639,Z5741,Z1639,Z1639⟩,⟨(R u126 Z2388 126),(R Z6845 u28 28),(R u126 Z2388 126),(R u126 Z2388 126)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3715,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z932,(R (R Z5219 u56 56) u120 120),Z932,Z932⟩,⟨Z1779,(R (R (R Z5836 u56 56) u120 120) u127 127),Z1779,Z1779⟩,⟨Z2560,(R (R Z7168 u44 44) u108 108),Z2560,Z2560⟩⟩,⟨⟨Z387,Z4002,Z387,Z387⟩,⟨(R u7 Z1135 7),Z5388,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u54 Z1927 54),(R (R Z6154 u44 44) u108 108),(R u54 Z1927 54),(R u54 Z1927 54)⟩,⟨(R u62 (R u54 Z2780 54) 62),(R Z7595 u28 28),(R u62 (R u54 Z2780 54) 62),(R u62 (R u54 Z2780 54) 62)⟩⟩,⟨⟨Z557,Z4518,Z557,Z557⟩,⟨(R Z1364 u28 28),(R Z5616 u127 127),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u57 Z2095 57),(R Z6538 u28 28),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),Z7803,(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3545,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u78 Z798 78),Z4831,(R u78 Z798 78),(R u78 Z798 78)⟩,⟨(R u1 Z1672 1),(R Z5764 u117 117),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2420,Z6875,Z2420,Z2420⟩⟩,⟨⟨Z289,Z3762,Z289,Z289⟩,⟨(R u84 Z999 84),(R Z5267 u127 127),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1814,(R (R (R Z5857 u56 56) u117 117) u120 120),Z1814,Z1814⟩,⟨Z2619,(R (R Z7261 u44 44) u108 108),Z2619,Z2619⟩⟩,⟨⟨Z443,Z4246,Z443,Z443⟩,⟨(R u71 Z1174 71),(R Z5413 u117 117),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u7 Z1981 7),Z6294,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z7648 u28 28) u44 44) u108 108),(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R Z594 u108 108),Z4582,(R Z594 u108 108),(R Z594 u108 108)⟩,⟨Z1421,(R (R Z5640 u56 56) u120 120),Z1421,Z1421⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),Z6634,(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨(R (R Z3233 u61 61) u64 64),Z7835,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3609,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u65 Z849 65),Z4868,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1729,(R (R Z5785 u117 117) u127 127),Z1729,Z1729⟩,⟨Z2454,(R (R Z6942 u44 44) u108 108),Z2454,Z2454⟩⟩,⟨⟨(R u71 Z324 71),Z3830,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u84 Z1015 84),(R Z5299 u117 117),(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨(R Z1842 u44 44),Z5986,(R Z1842 u44 44),(R Z1842 u44 44)⟩,⟨Z2658,Z7390,Z2658,Z2658⟩⟩,⟨⟨(R u78 Z483 78),Z4306,(R u78 Z483 78),(R u78 Z483 78)⟩,⟨(R Z1232 u120 120),Z5473,(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R u71 Z2019 71),Z6374,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2956 121),(R Z7743 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u78 Z680 78),(R (R Z4639 u56 56) u120 120),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1439,Z5675,Z1439,Z1439⟩,⟨Z2209,Z6706,Z2209,Z2209⟩,Z3337⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3647,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z895,Z4889,Z895,Z895⟩,⟨Z1755,(R (R Z5808 u56 56) u120 120),Z1755,Z1755⟩,⟨Z2504,(R (R Z7032 u44 44) u108 108),Z2504,Z2504⟩⟩,⟨⟨(R u7 Z341 7),Z3880,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1077,Z5346,Z1077,Z1077⟩,⟨(R Z1869 u108 108),Z6066,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2694,(R (R Z7479 u44 44) u108 108),Z2694,Z2694⟩⟩,⟨⟨Z522,Z4434,Z522,Z522⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z5503 u56 56) u117 117) u120 120),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2061,Z6442,Z2061,Z2061⟩,⟨(R u57 Z3030 57),(R (R (R Z7765 u28 28) u44 44) u108 108),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u7 Z719 7),(R Z4689 u127 127),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u93 Z1580 93),Z5711,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R (R Z2318 u46 46) u61 61),(R (R Z6775 u44 44) u108 108),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3388⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3488,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z779 u14 14),Z4782,(R Z779 u14 14),(R Z779 u14 14)⟩,⟨Z1649,(R (R (R Z5747 u56 56) u117 117) u120 120),Z1649,Z1649⟩,⟨(R u126 (R u78 Z2394 78) 126),Z6856,(R u126 (R u78 Z2394 78) 126),(R u126 (R u78 Z2394 78) 126)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3722,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z941 u20 20),(R Z5246 u127 127),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1790,(R Z5842 u127 127),Z1790,Z1790⟩,⟨Z2576,(R (R Z7198 u44 44) u108 108),Z2576,Z2576⟩⟩,⟨⟨(R u1 Z401 1),Z4018,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u7 Z1143 7),(R Z5396 u127 127),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1937,Z6182,Z1937,Z1937⟩,⟨(R u62 (R u54 Z2792 54) 62),Z7602,(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),Z4532,(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨Z1372,(R Z5621 u117 117),Z1372,Z1372⟩,⟨(R u121 Z2112 121),(R (R (R Z6554 u28 28) u44 44) u108 108),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3115,Z7810,Z3115,Z3115⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3550,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z802,(R (R Z4835 u56 56) u120 120),Z802,Z802⟩,⟨(R u65 Z1695 65),(R Z5770 u117 117),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2429,(R (R Z6880 u44 44) u108 108),Z2429,Z2429⟩⟩,⟨⟨(R u78 Z293 78),Z3780,(R u78 Z293 78),(R u78 Z293 78)⟩,⟨(R u84 Z1003 84),(R Z5273 u117 117),(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨Z1818,(R Z5862 u127 127),Z1818,Z1818⟩,⟨Z2629,Z7275,Z2629,Z2629⟩⟩,⟨⟨(R u78 Z467 78),Z4266,(R u78 Z467 78),(R u78 Z467 78)⟩,⟨Z1184,(R Z5439 u117 117),Z1184,Z1184⟩,⟨(R u7 Z1990 7),Z6314,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z2939 57),(R Z7695 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R Z598 u108 108),Z4594,(R Z598 u108 108),(R Z598 u108 108)⟩,⟨(R u84 Z1425 84),(R (R Z5644 u56 56) u120 120),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z6650,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨(R u126 Z3306 126),(R (R Z7843 u44 44) u108 108),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3614,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u65 Z856 65),Z4874,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1739,Z5789,Z1739,Z1739⟩,⟨(R (R Z2478 u46 46) u64 64),Z6980,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩⟩,⟨⟨(R u71 Z328 71),Z3840,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u84 Z1019 84),(R (R (R Z5307 u56 56) u117 117) u120 120),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1848,Z6002,Z1848,Z1848⟩,⟨Z2662,Z7420,Z2662,Z2662⟩⟩,⟨⟨Z490,Z4330,Z490,Z490⟩,⟨(R u57 Z1245 57),Z5481,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2024,Z6394,Z2024,Z2024⟩,⟨(R u121 Z2963 121),(R Z7748 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u78 Z696 78),(R Z4658 u117 117),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R u93 Z1487 93),Z5691,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R Z2214 u44 44),(R (R Z6744 u44 44) u108 108),(R Z2214 u44 44),(R Z2214 u44 44)⟩,Z3352⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3656,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u84 Z902 84),(R (R Z4895 u56 56) u120 120),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1759,(R Z5816 u127 127),Z1759,Z1759⟩,⟨(R u57 Z2509 57),(R Z7072 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨Z360,Z3884,Z360,Z360⟩,⟨Z1088,Z5357,Z1088,Z1088⟩,⟨Z1893,(R (R Z6086 u44 44) u108 108),Z1893,Z1893⟩,⟨(R u84 Z2701 84),Z7520,(R u84 Z2701 84),(R u84 Z2701 84)⟩⟩,⟨⟨Z529,(R (R Z4458 u56 56) u120 120),Z529,Z529⟩,⟨Z1328,Z5593,Z1328,Z1328⟩,⟨Z2074,(R (R Z6478 u44 44) u108 108),Z2074,Z2074⟩,⟨(R u57 Z3034 57),(R (R Z7778 u44 44) u108 108),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u71 Z733 71),Z4702,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1585,Z5717,Z1585,Z1585⟩,⟨Z2332,Z6790,Z2332,Z2332⟩,Z3422⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3430,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u71 Z745 71),(R (R (R Z4712 u56 56) u117 117) u120 120),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1614,(R Z5728 u117 117),Z1614,Z1614⟩,⟨(R Z2345 u125 125),(R (R Z6835 u44 44) u108 108),(R Z2345 u125 125),(R Z2345 u125 125)⟩⟩,⟨⟨(R u84 Z181 84),Z3691,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z907,(R (R (R Z4902 u56 56) u120 120) u127 127),Z907,Z907⟩,⟨Z1764,(R Z5822 u127 127),Z1764,Z1764⟩,⟨(R u57 Z2525 57),(R (R Z7124 u44 44) u108 108),(R u57 Z2525 57),(R u57 Z2525 57)⟩⟩,⟨⟨(R u71 Z365 71),Z3923,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1105,Z5367,Z1105,Z1105⟩,⟨Z1908,Z6118,Z1908,Z1908⟩,⟨(R u84 Z2712 84),(R (R Z7561 u44 44) u108 108),(R u84 Z2712 84),(R u84 Z2712 84)⟩⟩,⟨⟨Z543,Z4478,Z543,Z543⟩,⟨(R Z1340 u94 94),(R (R Z5605 u56 56) u120 120),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R Z2081 u120 120),Z6506,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u121 Z3059 121),(R (R Z7791 u44 44) u108 108),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3500,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u78 Z788 78),Z4806,(R u78 Z788 78),(R u78 Z788 78)⟩,⟨(R Z1654 u94 94),Z5753,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨Z2408,Z6861,Z2408,Z2408⟩⟩,⟨⟨(R Z268 u14 14),Z3739,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R u84 Z947 84),(R (R Z5255 u56 56) u120 120),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1796,(R Z5848 u117 117),Z1796,Z1796⟩,⟨Z2602,(R (R Z7244 u44 44) u108 108),Z2602,Z2602⟩⟩,⟨⟨(R u65 Z422 65),Z4042,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u71 Z1161 71),Z5403,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z1963,Z6210,Z1963,Z1963⟩,⟨Z2839,(R (R Z7614 u44 44) u108 108),Z2839,Z2839⟩⟩,⟨⟨Z578,(R (R Z4544 u56 56) u120 120),Z578,Z578⟩,⟨Z1384,(R (R Z5629 u56 56) u120 120),Z1384,Z1384⟩,⟨(R u121 Z2123 121),(R (R Z6586 u44 44) u108 108),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R Z3123 u108 108),Z7821,(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3569,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u1 Z817 1),(R Z4848 u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u65 Z1704 65),Z5777,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2440,Z6920,Z2440,Z2440⟩⟩,⟨⟨(R u7 Z316 7),Z3800,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u84 Z1008 84),Z5279,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1825,(R (R (R Z5869 u56 56) u117 117) u120 120),Z1825,Z1825⟩,⟨Z2644,(R Z7354 u28 28),Z2644,Z2644⟩⟩,⟨⟨Z476,Z4288,Z476,Z476⟩,⟨(R (R Z1208 u20 20) u56 56),Z5458,(R (R Z1208 u20 20) u56 56),(R (R Z1208 u20 20) u56 56)⟩,⟨(R u7 Z1997 7),Z6342,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z2947 57),(R (R Z7723 u44 44) u108 108),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u78 Z629 78),(R (R Z4611 u56 56) u120 120),(R u78 Z629 78),(R u78 Z629 78)⟩,⟨Z1430,(R Z5652 u127 127),Z1430,Z1430⟩,⟨(R Z2186 u108 108),Z6678,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3321,(R (R Z7850 u44 44) u108 108),Z3321,Z3321⟩⟩⟩,⟨⟨⟨Z88,Z3620,Z88,Z88⟩,⟨Z882,(R Z4879 u117 117),Z882,Z882⟩,⟨Z1746,Z5796,Z1746,Z1746⟩,⟨Z2489,Z7003,Z2489,Z2489⟩⟩,⟨⟨(R u71 Z333 71),Z3861,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R Z1044 u29 29),(R (R Z5324 u56 56) u120 120),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨Z1857,Z6022,Z1857,Z1857⟩,⟨Z2668,(R (R (R Z7449 u28 28) u44 44) u108 108),Z2668,Z2668⟩⟩,⟨⟨Z500,Z4350,Z500,Z500⟩,⟨(R u121 (R u93 Z1274 93) 121),Z5494,(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨Z2048,Z6414,Z2048,Z2048⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z7754 u28 28),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R (R u78 Z704 78) u94 94),Z4673,(R (R u78 Z704 78) u94 94),(R (R u78 Z704 78) u94 94)⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),(R Z5697 u127 127),(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,⟨(R Z2238 u108 108),(R Z6754 u28 28),(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3372⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3441,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u71 Z751 71),(R (R Z4723 u56 56) u120 120),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z5735 u56 56) u120 120),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u126 Z2382 126),(R Z6842 u28 28),(R u126 Z2382 126),(R u126 Z2382 126)⟩⟩,⟨⟨(R u84 Z187 84),Z3710,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z915,Z5206,Z915,Z915⟩,⟨Z1770,(R (R Z5829 u56 56) u120 120),Z1770,Z1770⟩,⟨(R u121 Z2547 121),(R (R Z7154 u44 44) u108 108),(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u71 Z369 71),Z3967,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R (R Z1127 u94 94) u118 118),Z5382,(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R Z1922 u117 117),Z6138,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨Z2735,(R Z7592 u28 28),Z2735,Z2735⟩⟩,⟨⟨Z547,(R (R Z4504 u56 56) u120 120),Z547,Z547⟩,⟨Z1361,Z5611,Z1361,Z1361⟩,⟨(R u57 Z2089 57),Z6526,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R (R Z3092 u44 44) u58 58) u64 64),Z7798,(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R Z3092 u44 44) u58 58) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3506,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u78 Z795 78),Z4826,(R u78 Z795 78),(R u78 Z795 78)⟩,⟨Z1659,Z5759,Z1659,Z1659⟩,⟨Z2413,Z6869,Z2413,Z2413⟩⟩,⟨⟨(R Z272 u14 14),Z3758,(R Z272 u14 14),(R Z272 u14 14)⟩,⟨Z969,(R Z5264 u117 117),Z969,Z969⟩,⟨Z1805,(R Z5853 u117 117),Z1805,Z1805⟩,⟨(R Z2611 u118 118),(R (R (R Z7253 u28 28) u44 44) u108 108),(R Z2611 u118 118),(R Z2611 u118 118)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4242 u56 56) u120 120),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u71 Z1169 71),Z5410,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z1975 u118 118),Z6226,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R Z2848 u56 56),(R (R Z7627 u44 44) u108 108),(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨Z586,Z4566,Z586,Z586⟩,⟨Z1391,(R (R Z5635 u56 56) u120 120),Z1391,Z1391⟩,⟨Z2131,Z6610,Z2131,Z2131⟩,⟨(R u126 (R (R (R Z3210 u94 94) u118 118) u125 125) 126),(R (R Z7827 u44 44) u108 108),(R u126 (R (R (R Z3210 u94 94) u118 118) u125 125) 126),(R u126 (R (R (R Z3210 u94 94) u118 118) u125 125) 126)⟩⟩⟩,⟨⟨⟨Z61,Z3575,Z61,Z61⟩,⟨(R u65 Z843 65),Z4860,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1723,(R Z5782 u127 127),Z1723,Z1723⟩,⟨(R Z2451 u127 127),Z6926,(R Z2451 u127 127),(R Z2451 u127 127)⟩⟩,⟨⟨(R u71 Z320 71),Z3823,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u84 Z1012 84),(R Z5294 u117 117),(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨Z1834,Z5962,Z1834,Z1834⟩,⟨Z2648,Z7372,Z2648,Z2648⟩⟩,⟨⟨Z480,(R (R Z4301 u56 56) u120 120),Z480,Z480⟩,⟨(R u84 Z1220 84),(R Z5469 u117 117),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u71 Z2013 71),(R Z6362 u28 28),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z2952 121),(R (R (R Z7737 u28 28) u44 44) u108 108),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u93 Z641 93),Z4621,(R u93 Z641 93),(R u93 Z641 93)⟩,⟨(R u84 Z1435 84),(R (R Z5669 u56 56) u120 120),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2202,(R (R Z6694 u44 44) u108 108),Z2202,Z2202⟩,Z3328⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3642,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z891 84),Z4884,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1752,(R Z5803 u117 117),Z1752,Z1752⟩,⟨(R Z2501 u108 108),Z7026,(R Z2501 u108 108),(R Z2501 u108 108)⟩⟩,⟨⟨(R u7 Z338 7),Z3866,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u93 Z1060 93),Z5343,(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨(R Z1866 u108 108),Z6054,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R (R Z2689 u20 20) u56 56),(R (R Z7464 u44 44) u108 108),(R (R Z2689 u20 20) u56 56),(R (R Z2689 u20 20) u56 56)⟩⟩,⟨⟨Z515,Z4362,Z515,Z515⟩,⟨(R u121 (R u93 Z1280 93) 121),(R Z5498 u127 127),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨(R Z2055 u56 56),Z6430,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u57 Z3021 57),(R Z7761 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z4683 u56 56) u120 120),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1562,(R (R Z5705 u56 56) u120 120),Z1562,Z1562⟩,⟨Z2295,(R Z6769 u28 28),Z2295,Z2295⟩,Z3384⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3469,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z775,Z4775,Z775,Z775⟩,⟨Z1640,(R Z5742 u127 127),Z1640,Z1640⟩,⟨(R u126 (R u78 Z2390 78) 126),(R Z6846 u28 28),(R u126 (R u78 Z2390 78) 126),(R u126 (R u78 Z2390 78) 126)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3716,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z935,Z5238,Z935,Z935⟩,⟨Z1782,(R Z5837 u127 127),Z1782,Z1782⟩,⟨(R u54 Z2567 54),(R (R Z7169 u44 44) u108 108),(R u54 Z2567 54),(R u54 Z2567 54)⟩⟩,⟨⟨(R u1 Z389 1),Z4010,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u7 Z1137 7),(R Z5389 u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1928,Z6158,Z1928,Z1928⟩,⟨(R u62 (R u54 Z2781 54) 62),(R Z7596 u28 28),(R u62 (R u54 Z2781 54) 62),(R u62 (R u54 Z2781 54) 62)⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z4529,(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨(R Z1365 u28 28),Z5618,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u57 Z2097 57),(R Z6542 u28 28),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3102,Z7806,Z3102,Z3102⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3546,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u78 Z799 78),Z4832,(R u78 Z799 78),(R u78 Z799 78)⟩,⟨(R u65 Z1689 65),(R (R Z5765 u56 56) u120 120),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2423,Z6876,Z2423,Z2423⟩⟩,⟨⟨(R u78 Z290 78),Z3763,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R u84 Z1000 84),Z5268,(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨Z1815,(R (R Z5859 u117 117) u127 127),Z1815,Z1815⟩,⟨Z2620,Z7262,Z2620,Z2620⟩⟩,⟨⟨Z450,(R Z4249 u127 127),Z450,Z450⟩,⟨(R u71 Z1175 71),(R (R Z5415 u56 56) u120 120),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u7 Z1984 7),Z6298,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R Z2874 u117 117) u120 120),(R (R Z7669 u44 44) u108 108),(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩⟩,⟨⟨(R Z595 u108 108),(R Z4585 u127 127),(R Z595 u108 108),(R Z595 u108 108)⟩,⟨(R u84 Z1422 84),Z5641,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R Z6638 u44 44) u108 108),(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨(R (R Z3234 u61 61) u64 64),(R (R Z7837 u44 44) u108 108),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3610,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u65 Z851 65),Z4869,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1733,(R (R Z5786 u56 56) u120 120),Z1733,Z1733⟩,⟨Z2463,Z6957,Z2463,Z2463⟩⟩,⟨⟨(R u71 Z325 71),Z3833,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u84 Z1016 84),(R (R Z5300 u56 56) u120 120),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R Z1843 u44 44),(R Z5990 u28 28),(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨Z2659,(R (R Z7393 u44 44) u108 108),Z2659,Z2659⟩⟩,⟨⟨(R u78 Z484 78),(R Z4310 u127 127),(R u78 Z484 78),(R u78 Z484 78)⟩,⟨Z1235,Z5474,Z1235,Z1235⟩,⟨(R u71 Z2021 71),Z6382,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z2957 121),(R (R (R Z7744 u28 28) u44 44) u108 108),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u78 Z683 78),Z4642,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u84 Z1440 84),(R (R Z5677 u56 56) u120 120),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R Z2210 u44 44),Z6710,(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3339⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3649,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z897,(R Z4890 u117 117),Z897,Z897⟩,⟨Z1756,(R Z5810 u127 127),Z1756,Z1756⟩,⟨(R Z2505 u108 108),(R Z7043 u28 28),(R Z2505 u108 108),(R Z2505 u108 108)⟩⟩,⟨⟨(R u7 Z342 7),Z3881,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1079,Z5347,Z1079,Z1079⟩,⟨(R Z1870 u108 108),Z6070,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2695,(R (R Z7483 u44 44) u108 108),Z2695,Z2695⟩⟩,⟨⟨Z523,Z4450,Z523,Z523⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R Z5506 u56 56) u120 120),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2067,Z6446,Z2067,Z2067⟩,⟨(R u57 Z3031 57),(R Z7766 u28 28),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4697 u56 56) u120 120),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u93 Z1581 93),(R Z5713 u117 117),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6777,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3390⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3489,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z780 u14 14),Z4786,(R Z780 u14 14),(R Z780 u14 14)⟩,⟨Z1650,(R Z5748 u117 117),Z1650,Z1650⟩,⟨Z2401,Z6857,Z2401,Z2401⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3724,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z942 u20 20),Z5247,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1791,(R (R Z5844 u56 56) u120 120),Z1791,Z1791⟩,⟨(R u54 Z2579 54),Z7200,(R u54 Z2579 54),(R u54 Z2579 54)⟩⟩,⟨⟨(R u1 Z402 1),Z4022,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u7 Z1146 7),Z5398,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1951,Z6190,Z1951,Z1951⟩,⟨Z2825,Z7603,Z2825,Z2825⟩⟩,⟨⟨Z573,Z4534,Z573,Z573⟩,⟨Z1373,(R (R Z5622 u56 56) u120 120),Z1373,Z1373⟩,⟨(R u121 Z2115 121),(R Z6558 u28 28),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R Z3118 u108 108),(R (R Z7812 u44 44) u108 108),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3563,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z803,Z4843,Z803,Z803⟩,⟨(R u65 Z1698 65),(R (R Z5771 u56 56) u120 120),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2431,Z6881,Z2431,Z2431⟩⟩,⟨⟨Z296,Z3789,Z296,Z296⟩,⟨(R u84 Z1004 84),(R (R Z5274 u56 56) u120 120),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1819,(R (R (R Z5863 u56 56) u117 117) u120 120),Z1819,Z1819⟩,⟨Z2632,(R (R Z7283 u44 44) u108 108),Z2632,Z2632⟩⟩,⟨⟨Z469,Z4270,Z469,Z469⟩,⟨Z1196,(R (R Z5440 u56 56) u120 120),Z1196,Z1196⟩,⟨(R u7 Z1992 7),Z6318,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2940 57),(R Z7696 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z599,Z4598,Z599,Z599⟩,⟨Z1426,(R Z5646 u127 127),Z1426,Z1426⟩,⟨Z2171,(R (R Z6658 u44 44) u108 108),Z2171,Z2171⟩,⟨(R (R Z3315 u120 120) u127 127),(R (R Z7844 u44 44) u108 108),(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3615,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z859,(R Z4875 u127 127),Z859,Z859⟩,⟨Z1740,Z5790,Z1740,Z1740⟩,⟨(R (R Z2479 u44 44) u64 64),Z6990,(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩⟩,⟨⟨(R u71 Z329 71),Z3854,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u84 Z1020 84),(R Z5308 u117 117),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1850,Z6006,Z1850,Z1850⟩,⟨Z2663,(R (R Z7440 u44 44) u108 108),Z2663,Z2663⟩⟩,⟨⟨Z493,Z4334,Z493,Z493⟩,⟨(R u121 Z1265 121),Z5482,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2030,Z6398,Z2030,Z2030⟩,⟨(R (R u121 Z2964 121) u125 125),(R (R (R Z7750 u28 28) u44 44) u108 108),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R (R u78 Z699 78) u94 94),(R (R Z4662 u56 56) u120 120),(R (R u78 Z699 78) u94 94),(R (R u78 Z699 78) u94 94)⟩,⟨(R u93 Z1490 93),Z5693,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2226,Z6746,Z2226,Z2226⟩,Z3353⟩⟩,⟨⟨⟨Z163,Z3661,Z163,Z163⟩,⟨(R u84 Z903 84),Z4896,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1760,Z5817,Z1760,Z1760⟩,⟨(R u57 Z2512 57),(R (R Z7078 u44 44) u108 108),(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨(R u71 Z361 71),Z3885,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u54 Z1089 54),Z5358,(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨Z1894,Z6094,Z1894,Z1894⟩,⟨(R u84 Z2702 84),(R (R (R Z7527 u28 28) u44 44) u108 108),(R u84 Z2702 84),(R u84 Z2702 84)⟩⟩,⟨⟨Z535,(R (R Z4459 u56 56) u120 120),Z535,Z535⟩,⟨(R Z1336 u94 94),(R (R Z5595 u56 56) u120 120),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R Z2077 u120 120),Z6486,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u121 Z3046 121),Z7779,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z736 71),(R Z4706 u127 127),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u93 Z1590 93),Z5719,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2336,Z6791,Z2336,Z2336⟩,Z3424⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3433,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u71 Z746 71),(R Z4714 u117 117),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5729 u56 56) u120 120),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R Z2346 u125 125),(R Z6839 u28 28),(R Z2346 u125 125),(R Z2346 u125 125)⟩⟩,⟨⟨(R u84 Z183 84),Z3696,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z908,Z5197,Z908,Z908⟩,⟨Z1765,(R Z5824 u117 117),Z1765,Z1765⟩,⟨(R u121 Z2535 121),(R (R (R Z7133 u28 28) u44 44) u108 108),(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u71 Z366 71),Z3939,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R Z1124 u94 94) u118 118),(R Z5369 u117 117),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨Z1919,Z6126,Z1919,Z1919⟩,⟨(R Z2713 u120 120),(R (R Z7562 u44 44) u108 108),(R Z2713 u120 120),(R Z2713 u120 120)⟩⟩,⟨⟨Z544,Z4482,Z544,Z544⟩,⟨Z1341,(R Z5607 u127 127),Z1341,Z1341⟩,⟨(R Z2082 u120 120),Z6514,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u121 Z3060 121),(R (R Z7792 u44 44) u108 108),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3501,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z790,(R Z4809 u117 117),Z790,Z790⟩,⟨(R Z1655 u94 94),Z5754,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨Z2409,Z6864,Z2409,Z2409⟩⟩,⟨⟨(R Z269 u14 14),Z3754,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R u84 Z948 84),Z5258,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1797,(R (R Z5850 u56 56) u120 120),Z1797,Z1797⟩,⟨(R Z2607 u118 118),(R Z7248 u28 28),(R Z2607 u118 118),(R Z2607 u118 118)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4046 u127 127),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u71 Z1163 71),(R (R Z5405 u56 56) u120 120),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z1971 u118 118),Z6214,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨Z2840,Z7621,Z2840,Z2840⟩⟩,⟨⟨Z580,Z4546,Z580,Z580⟩,⟨Z1388,(R Z5631 u127 127),Z1388,Z1388⟩,⟨(R u121 Z2125 121),Z6590,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u126 Z3200 126),Z7822,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3570,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u1 Z825 1),Z4850,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1706,(R Z5778 u127 127),Z1706,Z1706⟩,⟨(R Z2448 u127 127),(R Z6922 u28 28),(R Z2448 u127 127),(R Z2448 u127 127)⟩⟩,⟨⟨(R u7 Z317 7),Z3803,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u84 Z1009 84),(R (R Z5282 u56 56) u120 120),(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨Z1828,(R (R (R (R Z5870 u56 56) u117 117) u120 120) u127 127),Z1828,Z1828⟩,⟨Z2645,(R Z7355 u28 28),Z2645,Z2645⟩⟩,⟨⟨(R u78 Z477 78),Z4289,(R u78 Z477 78),(R u78 Z477 78)⟩,⟨(R u84 Z1209 84),Z5459,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u71 Z2007 71),Z6350,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z7727 u44 44) u108 108),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u93 (R u78 Z631 78) 93),Z4614,(R u93 (R u78 Z631 78) 93),(R u93 (R u78 Z631 78) 93)⟩,⟨(R u84 Z1431 84),(R Z5659 u117 117),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2187,Z6682,Z2187,Z2187⟩,⟨Z3323,(R (R Z7851 u44 44) u108 108),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3633,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z885 u20 20),(R (R Z4880 u56 56) u120 120),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1749,(R (R Z5799 u56 56) u120 120),Z1749,Z1749⟩,⟨Z2490,(R (R Z7018 u44 44) u108 108),Z2490,Z2490⟩⟩,⟨⟨Z334,Z3862,Z334,Z334⟩,⟨Z1046,(R Z5326 u127 127),Z1046,Z1046⟩,⟨Z1860,Z6034,Z1860,Z1860⟩,⟨Z2669,(R Z7450 u28 28),Z2669,Z2669⟩⟩,⟨⟨Z503,(R (R Z4358 u56 56) u120 120),Z503,Z503⟩,⟨(R u121 Z1276 121),(R Z5495 u117 117),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2051 u56 56),Z6418,(R Z2051 u56 56),(R Z2051 u56 56)⟩,⟨Z3018,(R (R (R Z7755 u28 28) u44 44) u108 108),Z3018,Z3018⟩⟩,⟨⟨Z705,Z4674,Z705,Z705⟩,⟨Z1553,(R Z5698 u117 117),Z1553,Z1553⟩,⟨(R Z2239 u108 108),Z6756,(R Z2239 u108 108),(R Z2239 u108 108)⟩,Z3373⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3443,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z758,(R (R (R Z4726 u56 56) u120 120) u127 127),Z758,Z758⟩,⟨Z1637,(R Z5739 u117 117),Z1637,Z1637⟩,⟨(R u126 (R u78 Z2384 78) 126),(R Z6843 u28 28),(R u126 (R u78 Z2384 78) 126),(R u126 (R u78 Z2384 78) 126)⟩⟩,⟨⟨Z189,Z3712,Z189,Z189⟩,⟨Z917,Z5214,Z917,Z917⟩,⟨Z1771,(R (R (R Z5832 u56 56) u117 117) u120 120),Z1771,Z1771⟩,⟨(R u121 Z2548 121),(R (R Z7163 u44 44) u108 108),(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u71 Z370 71),Z3986,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R Z1128 u94 94) u118 118),Z5383,(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R Z1923 u117 117),Z6142,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R Z2745 u61 61),(R (R (R Z7593 u28 28) u44 44) u108 108),(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨Z548,Z4506,Z548,Z548⟩,⟨(R Z1362 u28 28),(R Z5613 u117 117),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u57 Z2091 57),Z6530,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R Z7799 u44 44) u108 108),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3519,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u78 Z796 78),Z4828,(R u78 Z796 78),(R u78 Z796 78)⟩,⟨(R u1 Z1663 1),(R Z5760 u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2415,Z6872,Z2415,Z2415⟩⟩,⟨⟨(R u78 Z287 78),Z3759,(R u78 Z287 78),(R u78 Z287 78)⟩,⟨(R u84 Z997 84),(R (R Z5265 u56 56) u120 120),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1808,(R (R Z5854 u56 56) u120 120),Z1808,Z1808⟩,⟨(R Z2612 u118 118),(R Z7254 u28 28),(R Z2612 u118 118),(R Z2612 u118 118)⟩⟩,⟨⟨Z436,(R (R Z4243 u56 56) u120 120),Z436,Z436⟩,⟨(R u71 Z1171 71),(R Z5411 u127 127),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z1976 u118 118),(R Z6254 u28 28),(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R Z2850 u56 56),(R (R Z7628 u44 44) u108 108),(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨Z589,(R (R Z4578 u56 56) u120 120),Z589,Z589⟩,⟨Z1392,(R Z5637 u127 127),Z1392,Z1392⟩,⟨Z2136,(R (R Z6614 u44 44) u108 108),Z2136,Z2136⟩,⟨Z3231,(R (R Z7828 u44 44) u108 108),Z3231,Z3231⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3577,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u65 Z845 65),(R Z4864 u117 117),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1724,(R (R (R Z5783 u56 56) u117 117) u120 120),Z1724,Z1724⟩,⟨(R Z2452 u127 127),Z6929,(R Z2452 u127 127),(R Z2452 u127 127)⟩⟩,⟨⟨(R u71 Z321 71),Z3824,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u84 Z1013 84),(R (R Z5295 u56 56) u120 120),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1837,Z5974,Z1837,Z1837⟩,⟨Z2649,Z7375,Z2649,Z2649⟩⟩,⟨⟨Z481,(R (R Z4302 u56 56) u120 120),Z481,Z481⟩,⟨Z1222,(R (R Z5470 u56 56) u120 120),Z1222,Z1222⟩,⟨(R u71 Z2016 71),Z6366,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2953 121),(R Z7739 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u93 Z644 93),(R (R Z4637 u56 56) u120 120),(R u93 Z644 93),(R u93 Z644 93)⟩,⟨(R u84 Z1437 84),Z5670,(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨Z2204,(R (R Z6698 u44 44) u108 108),Z2204,Z2204⟩,Z3333⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3644,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z892 84),(R (R Z4886 u56 56) u120 120),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1753,(R (R Z5804 u56 56) u120 120),Z1753,Z1753⟩,⟨(R Z2502 u108 108),(R (R Z7027 u44 44) u108 108),(R Z2502 u108 108),(R Z2502 u108 108)⟩⟩,⟨⟨(R u7 Z339 7),Z3868,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1072 u117 117),Z5344,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1867,Z6058,Z1867,Z1867⟩,⟨(R (R Z2691 u20 20) u56 56),(R (R Z7470 u44 44) u108 108),(R (R Z2691 u20 20) u56 56),(R (R Z2691 u20 20) u56 56)⟩⟩,⟨⟨Z518,(R Z4366 u127 127),Z518,Z518⟩,⟨Z1288,(R (R Z5500 u56 56) u120 120),Z1288,Z1288⟩,⟨Z2057,(R (R Z6434 u44 44) u108 108),Z2057,Z2057⟩,⟨(R u57 Z3022 57),(R (R (R Z7763 u28 28) u44 44) u108 108),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4684 u56 56) u120 120),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1574 u29 29),(R (R (R Z5706 u56 56) u120 120) u127 127),(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨Z2310,Z6771,Z2310,Z2310⟩,Z3385⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3471,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z777,Z4776,Z777,Z777⟩,⟨Z1641,(R Z5743 u117 117),Z1641,Z1641⟩,⟨(R u126 Z2391 126),(R (R Z6852 u44 44) u108 108),(R u126 Z2391 126),(R u126 Z2391 126)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3718,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z938 u20 20),Z5241,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1787,(R Z5839 u117 117),Z1787,Z1787⟩,⟨(R u54 Z2572 54),(R Z7192 u28 28),(R u54 Z2572 54),(R u54 Z2572 54)⟩⟩,⟨⟨(R u1 Z392 1),Z4014,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u7 Z1139 7),Z5390,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1931,Z6162,Z1931,Z1931⟩,⟨(R u62 (R u54 Z2789 54) 62),Z7598,(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩⟩,⟨⟨(R (R Z570 u28 28) u44 44),Z4530,(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,⟨(R Z1366 u28 28),Z5619,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u57 Z2099 57),(R Z6546 u28 28),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3104,(R (R Z7808 u44 44) u108 108),Z3104,Z3104⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3547,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u78 Z800 78),Z4833,(R u78 Z800 78),(R u78 Z800 78)⟩,⟨(R u65 Z1692 65),(R Z5767 u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2426,(R (R Z6878 u44 44) u108 108),Z2426,Z2426⟩⟩,⟨⟨(R u78 Z291 78),Z3764,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨(R u84 Z1001 84),Z5269,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1816,(R (R Z5860 u56 56) u120 120),Z1816,Z1816⟩,⟨Z2623,(R (R Z7268 u44 44) u108 108),Z2623,Z2623⟩⟩,⟨⟨Z456,Z4254,Z456,Z456⟩,⟨Z1177,(R (R (R Z5416 u56 56) u120 120) u127 127),Z1177,Z1177⟩,⟨(R u7 Z1986 7),Z6306,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z7693 u28 28) u44 44) u108 108),(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R Z596 u108 108),(R Z4586 u127 127),(R Z596 u108 108),(R Z596 u108 108)⟩,⟨Z1423,(R Z5642 u127 127),Z1423,Z1423⟩,⟨(R (R Z2160 u44 44) u58 58),Z6642,(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,⟨(R u126 Z3302 126),(R (R Z7838 u44 44) u108 108),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3611,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u65 Z853 65),Z4870,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1735,(R (R (R Z5787 u56 56) u120 120) u127 127),Z1735,Z1735⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),Z6976,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩⟩,⟨⟨(R u71 Z326 71),Z3835,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u84 Z1017 84),Z5301,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1845,Z5994,Z1845,Z1845⟩,⟨Z2660,(R Z7413 u28 28),Z2660,Z2660⟩⟩,⟨⟨(R u78 Z485 78),Z4322,(R u78 Z485 78),(R u78 Z485 78)⟩,⟨(R u57 Z1239 57),Z5476,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u71 Z2022 71),(R (R Z6386 u44 44) u108 108),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2961 121),(R Z7745 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u78 Z689 78),(R Z4646 u127 127),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1443,(R (R Z5684 u56 56) u120 120),Z1443,Z1443⟩,⟨(R Z2212 u44 44),(R (R Z6727 u44 44) u108 108),(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3341⟩⟩,⟨⟨⟨Z141,Z3651,Z141,Z141⟩,⟨Z899,(R (R Z4891 u56 56) u120 120),Z899,Z899⟩,⟨Z1757,(R (R (R Z5811 u56 56) u117 117) u120 120),Z1757,Z1757⟩,⟨(R Z2506 u108 108),(R (R Z7049 u44 44) u108 108),(R Z2506 u108 108),(R Z2506 u108 108)⟩⟩,⟨⟨(R u7 Z343 7),Z3882,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u54 Z1080 54),(R (R Z5349 u56 56) u120 120),(R u54 Z1080 54),(R u54 Z1080 54)⟩,⟨Z1871,Z6074,Z1871,Z1871⟩,⟨(R u84 Z2696 84),(R (R Z7484 u44 44) u108 108),(R u84 Z2696 84),(R u84 Z2696 84)⟩⟩,⟨⟨Z525,(R Z4454 u117 117),Z525,Z525⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z5507 u56 56) u120 120) u127 127),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2069,Z6450,Z2069,Z2069⟩,⟨(R u57 Z3032 57),(R Z7768 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4698 u56 56) u120 120),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u93 Z1582 93),(R (R Z5714 u56 56) u120 120),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z6783 u28 28),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3397⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3491,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z782 u14 14),Z4794,(R Z782 u14 14),(R Z782 u14 14)⟩,⟨Z1651,(R (R Z5749 u117 117) u127 127),Z1651,Z1651⟩,⟨Z2402,Z6858,Z2402,Z2402⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3733,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z943,Z5248,Z943,Z943⟩,⟨Z1792,Z5845,Z1792,Z1792⟩,⟨(R Z2584 u58 58),(R (R Z7211 u44 44) u108 108),(R Z2584 u58 58),(R Z2584 u58 58)⟩⟩,⟨⟨(R u65 Z415 65),Z4026,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u7 Z1148 7),(R Z5399 u117 117),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1954,(R Z6194 u28 28),Z1954,Z1954⟩,⟨Z2836,Z7604,Z2836,Z2836⟩⟩,⟨⟨Z574,(R (R Z4541 u56 56) u120 120),Z574,Z574⟩,⟨Z1374,(R Z5624 u127 127),Z1374,Z1374⟩,⟨(R u121 Z2117 121),(R Z6562 u28 28),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3119,(R (R Z7813 u44 44) u108 108),Z3119,Z3119⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3564,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z809,Z4844,Z809,Z809⟩,⟨(R u65 Z1700 65),(R Z5773 u127 127),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2432,(R (R Z6897 u44 44) u108 108),Z2432,Z2432⟩⟩,⟨⟨(R u7 Z303 7),Z3793,(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R u84 Z1005 84),Z5275,(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨Z1821,(R (R Z5866 u56 56) u120 120),Z1821,Z1821⟩,⟨Z2633,(R (R Z7287 u44 44) u108 108),Z2633,Z2633⟩⟩,⟨⟨Z470,Z4274,Z470,Z470⟩,⟨(R Z1203 u20 20),Z5447,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u7 Z1993 7),Z6330,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z2941 57),(R (R Z7701 u44 44) u108 108),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R (R Z620 u14 14) u29 29),Z4602,(R (R Z620 u14 14) u29 29),(R (R Z620 u14 14) u29 29)⟩,⟨Z1427,(R (R (R Z5647 u56 56) u117 117) u120 120),Z1427,Z1427⟩,⟨Z2180,Z6662,Z2180,Z2180⟩,⟨Z3317,(R (R Z7845 u44 44) u108 108),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3616,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z864,Z4876,Z864,Z864⟩,⟨Z1741,(R Z5792 u117 117),Z1741,Z1741⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z6997 u28 28) u44 44) u108 108),(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩⟩,⟨⟨(R u71 Z330 71),Z3858,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u84 Z1021 84),(R (R Z5309 u117 117) u127 127),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1851,Z6010,Z1851,Z1851⟩,⟨Z2664,(R Z7444 u28 28),Z2664,Z2664⟩⟩,⟨⟨Z496,Z4338,Z496,Z496⟩,⟨(R u121 (R u93 Z1268 93) 121),(R (R Z5485 u56 56) u120 120),(R u121 (R u93 Z1268 93) 121),(R u121 (R u93 Z1268 93) 121)⟩,⟨Z2035,Z6402,Z2035,Z2035⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7751 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R (R u78 Z701 78) u94 94),(R (R Z4663 u56 56) u120 120),(R (R u78 Z701 78) u94 94),(R (R u78 Z701 78) u94 94)⟩,⟨(R (R (R u93 Z1495 93) u94 94) u125 125),(R Z5694 u117 117),(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R (R u93 Z1495 93) u94 94) u125 125)⟩,⟨Z2233,Z6750,Z2233,Z2233⟩,Z3355⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3663,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u84 Z904 84),(R Z4897 u127 127),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1761,(R Z5819 u117 117),Z1761,Z1761⟩,⟨(R u57 Z2518 57),Z7080,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R u71 Z362 71),Z3886,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u54 Z1092 54),(R (R Z5360 u56 56) u120 120),(R u54 Z1092 54),(R u54 Z1092 54)⟩,⟨Z1898,Z6102,Z1898,Z1898⟩,⟨Z2706,(R (R Z7535 u44 44) u108 108),Z2706,Z2706⟩⟩,⟨⟨Z538,Z4462,Z538,Z538⟩,⟨(R Z1337 u94 94),(R Z5597 u127 127),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2078,Z6490,Z2078,Z2078⟩,⟨(R u121 Z3047 121),Z7780,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u71 Z739 71),(R (R (R Z4709 u56 56) u117 117) u120 120),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u93 Z1591 93),(R Z5721 u117 117),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2339,(R (R Z6802 u44 44) u108 108),Z2339,Z2339⟩,Z3425⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3437,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u71 Z748 71),(R (R Z4721 u56 56) u120 120),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5732,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u126 Z2377 126),(R Z6840 u28 28),(R u126 Z2377 126),(R u126 Z2377 126)⟩⟩,⟨⟨(R u84 Z184 84),Z3707,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z909,(R Z5204 u117 117),Z909,Z909⟩,⟨Z1767,(R (R Z5825 u56 56) u120 120),Z1767,Z1767⟩,⟨(R u121 Z2541 121),(R (R Z7141 u44 44) u108 108),(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u71 Z367 71),Z3947,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R Z1125 u118 118),(R (R Z5370 u56 56) u120 120),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R Z1920 u117 117),(R Z6130 u28 28),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u54 Z2723 54),(R (R Z7584 u44 44) u108 108),(R u54 Z2723 54),(R u54 Z2723 54)⟩⟩,⟨⟨Z545,Z4494,Z545,Z545⟩,⟨Z1355,Z5608,Z1355,Z1355⟩,⟨Z2083,(R (R Z6518 u44 44) u108 108),Z2083,Z2083⟩,⟨(R Z3069 u127 127),(R (R Z7793 u44 44) u108 108),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3503,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z791,(R (R Z4810 u56 56) u120 120),Z791,Z791⟩,⟨(R Z1656 u94 94),(R Z5757 u117 117),(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨Z2411,(R (R Z6865 u44 44) u108 108),Z2411,Z2411⟩⟩,⟨⟨Z270,Z3756,Z270,Z270⟩,⟨(R u84 Z950 84),Z5261,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1799,(R (R (R Z5851 u56 56) u120 120) u127 127),Z1799,Z1799⟩,⟨(R Z2608 u118 118),(R Z7250 u28 28),(R Z2608 u118 118),(R Z2608 u118 118)⟩⟩,⟨⟨(R u65 Z427 65),Z4194,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u71 Z1165 71),(R Z5407 u127 127),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z1973 u118 118),(R (R Z6218 u44 44) u108 108),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨Z2842,Z7622,Z2842,Z2842⟩⟩,⟨⟨Z583,Z4554,Z583,Z583⟩,⟨Z1389,Z5632,Z1389,Z1389⟩,⟨(R u121 Z2126 121),Z6594,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 Z3202 126),(R (R Z7823 u44 44) u108 108),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3572,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u1 Z827 1),Z4851,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1712,(R (R Z5780 u56 56) u120 120),Z1712,Z1712⟩,⟨Z2449,Z6923,Z2449,Z2449⟩⟩,⟨⟨(R u71 Z318 71),Z3805,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u84 Z1010 84),Z5285,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1830,(R (R (R Z5872 u56 56) u120 120) u127 127),Z1830,Z1830⟩,⟨Z2646,(R Z7357 u28 28),Z2646,Z2646⟩⟩,⟨⟨(R u78 Z478 78),Z4290,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R u84 Z1213 84),(R (R Z5461 u56 56) u120 120),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u71 Z2010 71),Z6354,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u121 Z2949 121),(R (R Z7729 u44 44) u108 108),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u78 Z632 78),(R Z4618 u127 127),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1433,(R (R Z5660 u56 56) u120 120),Z1433,Z1433⟩,⟨(R Z2188 u108 108),Z6686,(R Z2188 u108 108),(R Z2188 u108 108)⟩,Z3326⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3635,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z887 u20 20),Z4881,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1750,Z5800,Z1750,Z1750⟩,⟨Z2495,(R (R Z7023 u44 44) u108 108),Z2495,Z2495⟩⟩,⟨⟨(R u7 Z335 7),Z3863,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u93 Z1051 93),Z5340,(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨Z1863,Z6046,Z1863,Z1863⟩,⟨Z2674,(R Z7451 u28 28),Z2674,Z2674⟩⟩,⟨⟨Z512,(R (R Z4359 u56 56) u120 120),Z512,Z512⟩,⟨(R u121 Z1277 121),(R (R Z5496 u56 56) u120 120),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2053 u56 56),Z6422,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u57 Z3019 57),(R (R (R Z7759 u28 28) u44 44) u108 108),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4681 u56 56) u120 120),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1558,(R (R Z5699 u56 56) u120 120),Z1558,Z1558⟩,⟨(R Z2240 u108 108),(R (R Z6760 u44 44) u108 108),(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z3375⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3445,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z765,(R (R (R Z4727 u56 56) u120 120) u127 127),Z765,Z765⟩,⟨Z1638,(R (R Z5740 u56 56) u120 120),Z1638,Z1638⟩,⟨(R u126 Z2386 126),(R (R (R Z6844 u28 28) u44 44) u108 108),(R u126 Z2386 126),(R u126 Z2386 126)⟩⟩,⟨⟨Z194,Z3713,Z194,Z194⟩,⟨Z928,(R Z5218 u117 117),Z928,Z928⟩,⟨Z1773,(R (R Z5835 u56 56) u120 120),Z1773,Z1773⟩,⟨(R Z2556 u117 117),(R (R Z7167 u44 44) u108 108),(R Z2556 u117 117),(R Z2556 u117 117)⟩⟩,⟨⟨Z386,Z3990,Z386,Z386⟩,⟨(R u7 Z1132 7),(R (R Z5387 u56 56) u120 120),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1924,Z6150,Z1924,Z1924⟩,⟨(R u62 (R u54 Z2777 54) 62),(R Z7594 u28 28),(R u62 (R u54 Z2777 54) 62),(R u62 (R u54 Z2777 54) 62)⟩⟩,⟨⟨Z551,(R Z4510 u127 127),Z551,Z551⟩,⟨(R Z1363 u28 28),(R (R Z5614 u56 56) u120 120),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u57 Z2093 57),(R Z6534 u28 28),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z7801,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3521,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u78 Z797 78),Z4829,(R u78 Z797 78),(R u78 Z797 78)⟩,⟨(R u1 Z1666 1),Z5761,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2417,(R (R Z6874 u44 44) u108 108),Z2417,Z2417⟩⟩,⟨⟨(R u78 Z288 78),Z3760,(R u78 Z288 78),(R u78 Z288 78)⟩,⟨(R u84 Z998 84),Z5266,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1813,(R Z5856 u127 127),Z1813,Z1813⟩,⟨Z2613,(R Z7255 u28 28),Z2613,Z2613⟩⟩,⟨⟨Z440,(R (R Z4244 u56 56) u120 120),Z440,Z440⟩,⟨(R u71 Z1172 71),(R (R (R Z5412 u56 56) u117 117) u120 120),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z1977,Z6282,Z1977,Z1977⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),Z7641,(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩⟩,⟨⟨Z593,(R (R Z4579 u56 56) u120 120),Z593,Z593⟩,⟨Z1393,Z5638,Z1393,Z1393⟩,⟨Z2145,Z6622,Z2145,Z2145⟩,⟨(R (R Z3232 u61 61) u64 64),(R (R Z7829 u44 44) u108 108),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3579,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u65 Z847 65),(R (R Z4865 u56 56) u120 120),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1726,(R Z5784 u117 117),Z1726,Z1726⟩,⟨(R Z2453 u127 127),Z6931,(R Z2453 u127 127),(R Z2453 u127 127)⟩⟩,⟨⟨(R u71 Z322 71),Z3825,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u84 Z1014 84),Z5298,(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨(R Z1839 u44 44),Z5978,(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨Z2655,(R (R Z7379 u44 44) u108 108),Z2655,Z2655⟩⟩,⟨⟨Z482,(R (R Z4303 u56 56) u120 120),Z482,Z482⟩,⟨(R u84 Z1225 84),(R Z5472 u127 127),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u71 Z2018 71),Z6370,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2955 121),(R Z7742 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u78 Z679 78),(R (R Z4638 u56 56) u120 120),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R u84 Z1438 84),(R Z5671 u127 127),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2207,Z6702,Z2207,Z2207⟩,Z3334⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3645,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z894 84),(R Z4888 u127 127),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1754,(R Z5806 u127 127),Z1754,Z1754⟩,⟨(R Z2503 u108 108),(R (R Z7031 u44 44) u108 108),(R Z2503 u108 108),(R Z2503 u108 108)⟩⟩,⟨⟨(R u7 Z340 7),Z3875,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1076,Z5345,Z1076,Z1076⟩,⟨(R Z1868 u108 108),(R Z6062 u28 28),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R (R Z2692 u20 20) u56 56),Z7471,(R (R Z2692 u20 20) u56 56),(R (R Z2692 u20 20) u56 56)⟩⟩,⟨⟨Z519,(R Z4367 u127 127),Z519,Z519⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5502 u127 127),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2058,Z6438,Z2058,Z2058⟩,⟨(R u57 Z3029 57),(R (R (R Z7764 u28 28) u44 44) u108 108),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u7 Z716 7),Z4686,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1579 u29 29),Z5710,(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6774,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3386⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3472,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z778,(R (R Z4781 u56 56) u120 120),Z778,Z778⟩,⟨Z1642,(R (R Z5744 u56 56) u120 120),Z1642,Z1642⟩,⟨(R u126 (R u78 Z2393 78) 126),Z6853,(R u126 (R u78 Z2393 78) 126),(R u126 (R u78 Z2393 78) 126)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3719,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z940 u20 20),(R (R Z5244 u56 56) u120 120),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1788,(R (R Z5840 u56 56) u120 120),Z1788,Z1788⟩,⟨(R u54 Z2573 54),Z7195,(R u54 Z2573 54),(R u54 Z2573 54)⟩⟩,⟨⟨(R u1 Z398 1),Z4017,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u7 Z1141 7),(R (R Z5394 u56 56) u120 120),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u54 Z1936 54),Z6174,(R u54 Z1936 54),(R u54 Z1936 54)⟩,⟨(R u62 (R u54 Z2790 54) 62),(R (R Z7601 u44 44) u108 108),(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩⟩,⟨⟨(R (R Z571 u28 28) u44 44),Z4531,(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,⟨Z1370,Z5620,Z1370,Z1370⟩,⟨(R u57 Z2100 57),(R Z6550 u28 28),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3106,Z7809,Z3106,Z3106⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3548,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z801,(R Z4834 u117 117),Z801,Z801⟩,⟨(R u65 Z1694 65),Z5768,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2428,(R (R Z6879 u44 44) u108 108),Z2428,Z2428⟩⟩,⟨⟨Z292,Z3776,Z292,Z292⟩,⟨(R u84 Z1002 84),Z5272,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1817,(R (R (R Z5861 u56 56) u120 120) u127 127),Z1817,Z1817⟩,⟨Z2626,(R (R Z7274 u44 44) u108 108),Z2626,Z2626⟩⟩,⟨⟨(R Z462 u14 14),Z4264,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1182,Z5434,Z1182,Z1182⟩,⟨(R u7 Z1987 7),(R Z6310 u28 28),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R Z2876 u120 120) u127 127),(R Z7694 u28 28),(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨(R Z597 u108 108),Z4590,(R Z597 u108 108),(R Z597 u108 108)⟩,⟨Z1424,(R Z5643 u117 117),Z1424,Z1424⟩,⟨(R (R Z2161 u46 46) u58 58),Z6646,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u126 Z3303 126),Z7842,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3613,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u65 Z854 65),(R (R Z4873 u56 56) u120 120),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1737,(R Z5788 u127 127),Z1737,Z1737⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R Z6978 u44 44) u108 108),(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩⟩,⟨⟨(R u71 Z327 71),Z3837,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u84 Z1018 84),(R (R Z5304 u56 56) u120 120),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1847,Z5998,Z1847,Z1847⟩,⟨Z2661,(R (R Z7419 u44 44) u108 108),Z2661,Z2661⟩⟩,⟨⟨Z486,Z4326,Z486,Z486⟩,⟨(R u57 Z1244 57),(R (R Z5478 u56 56) u120 120),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u71 Z2023 71),Z6390,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2962 121),(R Z7746 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u78 Z691 78),Z4654,(R u78 Z691 78),(R u78 Z691 78)⟩,⟨(R u93 Z1485 93),(R (R Z5690 u56 56) u120 120),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R Z2213 u44 44),(R Z6738 u28 28),(R Z2213 u44 44),(R Z2213 u44 44)⟩,Z3351⟩⟩,⟨⟨⟨Z156,Z3654,Z156,Z156⟩,⟨(R u84 Z901 84),(R Z4893 u127 127),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1758,(R (R (R Z5815 u56 56) u120 120) u127 127),Z1758,Z1758⟩,⟨Z2507,Z7051,Z2507,Z2507⟩⟩,⟨⟨(R u7 Z344 7),Z3883,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1082,Z5350,Z1082,Z1082⟩,⟨Z1879,Z6082,Z1879,Z1879⟩,⟨Z2700,Z7510,Z2700,Z2700⟩⟩,⟨⟨Z526,(R Z4456 u117 117),Z526,Z526⟩,⟨Z1317,Z5591,Z1317,Z1317⟩,⟨Z2071,Z6474,Z2071,Z2071⟩,⟨(R u57 Z3033 57),Z7777,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4699 u56 56) u120 120),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1584,Z5715,Z1584,Z1584⟩,⟨(R Z2321 u61 61),(R (R Z6789 u44 44) u108 108),(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3413⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3495,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u78 Z785 78),(R (R Z4796 u56 56) u120 120),(R u78 Z785 78),(R u78 Z785 78)⟩,⟨Z1652,(R (R Z5750 u56 56) u120 120),Z1652,Z1652⟩,⟨Z2404,(R (R Z6859 u44 44) u108 108),Z2404,Z2404⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3735,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u84 Z944 84),Z5252,(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1793,(R Z5846 u127 127),Z1793,Z1793⟩,⟨Z2589,(R Z7217 u28 28),Z2589,Z2589⟩⟩,⟨⟨(R u65 Z418 65),Z4030,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u7 Z1149 7),(R (R Z5400 u56 56) u120 120),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z1957,Z6198,Z1957,Z1957⟩,⟨Z2837,(R (R Z7608 u44 44) u108 108),Z2837,Z2837⟩⟩,⟨⟨Z575,(R (R Z4542 u56 56) u120 120),Z575,Z575⟩,⟨Z1375,Z5625,Z1375,Z1375⟩,⟨(R u121 Z2119 121),(R Z6566 u28 28),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R Z3120 u108 108),Z7815,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3566,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z811,(R (R Z4846 u56 56) u120 120),Z811,Z811⟩,⟨(R u65 Z1701 65),(R Z5775 u117 117),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2434,Z6901,Z2434,Z2434⟩⟩,⟨⟨(R u7 Z304 7),Z3795,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u84 Z1006 84),(R Z5276 u127 127),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z1822,(R (R (R Z5867 u56 56) u120 120) u127 127),Z1822,Z1822⟩,⟨Z2634,(R (R Z7288 u44 44) u108 108),Z2634,Z2634⟩⟩,⟨⟨(R u78 Z472 78),Z4278,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R (R Z1205 u20 20) u56 56),(R (R Z5451 u56 56) u120 120),(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨(R u7 Z1995 7),(R (R Z6334 u44 44) u108 108),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z2945 57),(R (R Z7708 u44 44) u108 108),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u78 Z626 78),(R Z4608 u117 117),(R u78 Z626 78),(R u78 Z626 78)⟩,⟨(R u84 Z1428 84),(R (R Z5650 u56 56) u120 120),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R Z2183 u108 108),Z6666,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3318,Z7846,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3618,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z869,Z4877,Z869,Z869⟩,⟨Z1743,(R (R Z5793 u56 56) u120 120),Z1743,Z1743⟩,⟨Z2482,(R Z6999 u28 28),Z2482,Z2482⟩⟩,⟨⟨(R u71 Z331 71),Z3859,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u84 Z1022 84),(R (R Z5310 u56 56) u120 120),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1854,(R (R Z6014 u44 44) u108 108),Z1854,Z1854⟩,⟨Z2665,(R Z7446 u28 28),Z2665,Z2665⟩⟩,⟨⟨Z497,Z4342,Z497,Z497⟩,⟨(R u121 Z1270 121),Z5489,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2041,Z6406,Z2041,Z2041⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7752 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R (R u78 Z702 78) u94 94),Z4666,(R (R u78 Z702 78) u94 94),(R (R u78 Z702 78) u94 94)⟩,⟨(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R Z5695 u56 56) u120 120),(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R (R u93 Z1496 93) u94 94) u125 125)⟩,⟨(R Z2236 u108 108),Z6751,(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z3357⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3689,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u84 Z905 84),(R (R (R Z4898 u56 56) u117 117) u120 120),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1762,(R (R Z5820 u56 56) u120 120),Z1762,Z1762⟩,⟨(R u57 Z2521 57),(R (R Z7091 u44 44) u108 108),(R u57 Z2521 57),(R u57 Z2521 57)⟩⟩,⟨⟨(R u71 Z363 71),Z3895,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u54 Z1095 54),Z5361,(R u54 Z1095 54),(R u54 Z1095 54)⟩,⟨Z1899,Z6110,Z1899,Z1899⟩,⟨(R u84 Z2707 84),(R (R Z7548 u44 44) u108 108),(R u84 Z2707 84),(R u84 Z2707 84)⟩⟩,⟨⟨Z540,(R Z4466 u127 127),Z540,Z540⟩,⟨Z1338,Z5601,Z1338,Z1338⟩,⟨(R Z2079 u120 120),(R Z6494 u28 28),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u121 Z3048 121),Z7781,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u71 Z740 71),(R (R (R Z4710 u56 56) u117 117) u120 120),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R Z1604 u127 127),(R (R Z5722 u56 56) u120 120),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R Z2342 u125 125),(R Z6808 u28 28),(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3427⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33940 ok33940)
