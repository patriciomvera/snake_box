import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1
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
private def s32422 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3424567) (lf 57349) (lf 57349)) (node (lf 1286289) (lf 117657073123414) (lf 1286289) (lf 1286289)) (node (lf 12819325087) (lf 918836585276473402) (lf 12819325087) (lf 12819325087)) (node (lf 12913153249393756520526) (lf 1103503965637296166) (lf 12913153249393756520526) (lf 12913153249393756520526))) (node (node (lf 13490004101) (lf 3359091) (lf 13490004101) (lf 13490004101)) (node (lf 12416589961) (lf 9150404801462079504412) (lf 12416589961) (lf 12416589961)) (node (lf 5436416071) (lf 7896161336625625464904) (lf 5436416071) (lf 5436416071)) (node (lf 62129454243941) (lf 7453160220494521352200) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 9731940489) (lf 1116987274916986924) (lf 9731940489) (lf 9731940489)) (node (lf 11745452199) (lf 8265105209906579554348) (lf 11745452199) (lf 11745452199)) (node (lf 990906280989769924) (lf 9150593983432754987092) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 1666396739890462770) (lf 1044936278015803404) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 12416376969) (lf 102263910334522) (lf 12416376969) (lf 12416376969)) (node (lf 9076653869361651925142) (lf 9150566944242804670516) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1098995421161226388) (lf 1103478674856214536) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3227907) (lf 828759099599880230) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1335429) (lf 3522881) (lf 1335429) (lf 1335429)) (node (lf 12013838499) (lf 1117012563684425818) (lf 12013838499) (lf 12013838499)) (node (lf 12953559217) (lf 1008908577824047162) (lf 12953559217) (lf 12953559217)) (node (lf 8265145767599913156766) (lf 1103496269726875696) (lf 8265145767599913156766) (lf 8265145767599913156766))) (node (node (lf 81000833945388945089052676) (lf 3383707) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 129204361732267) (lf 900805694897848348) (lf 129204361732267) (lf 129204361732267)) (node (lf 128107132035269) (lf 1008916275210747976) (lf 128107132035269) (lf 128107132035269)) (node (lf 1925227) (lf 936849886690279432) (lf 1925227) (lf 1925227))) (node (node (lf 14161191059) (lf 981883680853491723) (lf 14161191059) (lf 14161191059)) (node (lf 11879686289) (lf 9150638997438796218412) (lf 11879686289) (lf 11879686289)) (node (lf 14027448523) (lf 8486511197877514797142) (lf 14027448523) (lf 14027448523)) (node (lf 8121147495) (lf 855785094202769428) (lf 8121147495) (lf 8121147495))) (node (node (lf 120409073901723) (lf 105559827677195) (lf 120409073901723) (lf 120409073901723)) (node (lf 16711622837) (lf 9150422830154240180278) (lf 16711622837) (lf 16711622837)) (node (lf 135254830145686) (lf 134699570216972) (lf 135254830145686) (lf 135254830145686)) (node (lf 3326221) (lf 101166478835754) (lf 3326221) (lf 3326221)))) (node (node (node (lf 4630585349) (lf 3244369) (lf 4630585349) (lf 4630585349)) (node (lf 810742502000967812) (lf 136348502524004) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1017928978064244931) (lf 9150485886046581620800) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 15504007363) (lf 1103509465208782916) (lf 15504007363) (lf 15504007363))) (node (node (lf 253969) (lf 981870486713761803) (lf 253969) (lf 253969)) (node (lf 26941055082509) (lf 9150593952646429409308) (lf 26941055082509) (lf 26941055082509)) (node (lf 120410416455883) (lf 963882477154910284) (lf 120410416455883) (lf 120410416455883)) (node (lf 876621) (lf 5682263784414951669772) (lf 876621) (lf 876621))) (node (node (lf 14295408787) (lf 900819990092513334) (lf 14295408787) (lf 14295408787)) (node (lf 12550824099) (lf 9150422829054728552500) (lf 12550824099) (lf 12550824099)) (node (lf 123709085556937) (lf 9150593986731289870426) (lf 123709085556937) (lf 123709085556937)) (node (lf 1153058410315284712) (lf 855766397270605846) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 86322065875085) (lf 954875276826345483) (lf 86322065875085) (lf 86322065875085)) (node (lf 855787295844221098) (lf 954863184077553718) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 1794139) (lf 1103509461987557396) (lf 1794139) (lf 1794139)) (node (lf 3162395) (lf 127555697705030) (lf 3162395) (lf 3162395)))) (node (node (node (lf 7231862348606289805445) (lf 3342687) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 11879637157) (lf 774704905331245084) (lf 11879637157) (lf 11879637157)) (node (lf 7822338331541218279556) (lf 981890278594658368) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 65428391780423) (lf 630578719320277000) (lf 65428391780423) (lf 65428391780423))) (node (node (lf 1433739) (lf 918828891312324652) (lf 1433739) (lf 1433739)) (node (lf 846773498580074636) (lf 837764096207568940) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 44535388921869) (lf 9150621000632472748108) (lf 44535388921869) (lf 44535388921869)) (node (lf 16040943823) (lf 6272586616372495335436) (lf 16040943823) (lf 16040943823))) (node (node (lf 10256632915856606773254) (lf 100064887177270) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 30239992635415) (lf 918833286741590068) (lf 30239992635415) (lf 30239992635415)) (node (lf 14430150867) (lf 1053968763756265572) (lf 14430150867) (lf 14430150867)) (node (lf 16577716415) (lf 936849887898239002) (lf 16577716415) (lf 16577716415))) (node (node (lf 6375858207) (lf 1008922873824018516) (lf 6375858207) (lf 6375858207)) (node (lf 1564735) (lf 1053942375477182518) (lf 1564735) (lf 1564735)) (node (lf 990912328639266970) (lf 1103486373316771876) (lf 990912328639266970) (lf 990912328639266970)) (lf 3162411)))) (node (node (node (node (lf 548869) (lf 3440955) (lf 548869) (lf 548869)) (node (lf 15100780689) (lf 117657073221718) (lf 15100780689) (lf 15100780689)) (node (lf 1581121) (lf 7896161328929044070458) (lf 1581121) (lf 1581121)) (node (lf 123710025195727) (lf 134702523826218) (lf 123710025195727) (lf 123710025195727))) (node (node (lf 1138699) (lf 3539315) (lf 1138699) (lf 1138699)) (node (lf 828759099600830600) (lf 8264979100320919928860) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 4899528713) (lf 8634031099575349706824) (lf 4899528713) (lf 4899528713)) (node (lf 62129454243913) (lf 693629114103578632) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 1187977) (lf 837768495797583924) (lf 1187977) (lf 1187977)) (node (lf 16040452263) (lf 981879284283686956) (lf 16040452263) (lf 16040452263)) (node (lf 990906280989720716) (lf 1117009263874310228) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 2007219) (lf 1044912086343794700) (lf 2007219) (lf 2007219))) (node (node (lf 101165137297544) (lf 1116994971229945914) (lf 101165137297544) (lf 101165137297544)) (node (lf 106115288719541) (lf 1035926877187637300) (lf 106115288719541) (lf 106115288719541)) (node (lf 5839151175) (lf 134699301781512) (lf 5839151175) (lf 5839151175)) (node (lf 3449251) (lf 101166210400294) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1597575) (lf 3227973) (lf 1597575) (lf 1597575)) (node (lf 15235113123) (lf 123154631360608) (lf 15235113123) (lf 15235113123)) (node (lf 9445602264933595545776) (lf 1053944574500438074) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 123710025212113) (lf 134703329247300) (lf 123710025212113) (lf 123710025212113))) (node (node (lf 112710479126669) (lf 774704907143184412) (lf 112710479126669) (lf 112710479126669)) (node (lf 129204361715875) (lf 8265096193911231774748) (lf 129204361715875) (lf 129204361715875)) (node (lf 127557309112516) (lf 109958679789640) (lf 127557309112516) (lf 127557309112516)) (node (lf 61030076604459) (lf 882780298453483528) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 12013756563) (lf 98962757812235) (lf 12013756563) (lf 12013756563)) (node (lf 1466419) (lf 7822239241346715402292) (lf 1466419) (lf 1466419)) (node (lf 16040714443) (lf 1035945568885309526) (lf 16040714443) (lf 16040714443)) (node (lf 7986798647) (lf 999880487445512212) (lf 7986798647) (lf 7986798647))) (node (node (lf 8043618172539944263818) (lf 105560632983563) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 2039993) (lf 7822320307239519846454) (lf 2039993) (lf 2039993)) (node (lf 8120885333) (lf 1103512759985618956) (lf 8120885333) (lf 8120885333)) (node (lf 3260687) (lf 882802288686039088) (lf 3260687) (lf 3260687)))) (node (node (node (lf 2483200005) (lf 3539285) (lf 2483200005) (lf 2483200005)) (node (lf 10847144907794593103878) (lf 126451354222603) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 97926681115943860034904130) (lf 8043735284817523802176) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 7047258211) (lf 134705744511046) (lf 7047258211) (lf 7047258211))) (node (node (lf 385035) (lf 1035913685262712860) (lf 385035) (lf 385035)) (node (lf 97318390292621) (lf 1116978477548732444) (lf 97318390292621) (lf 97318390292621)) (node (lf 129207314784459) (lf 981896875664425036) (lf 129207314784459) (lf 129207314784459)) (node (lf 925741) (lf 6493920523659648335884) (lf 925741) (lf 925741))) (node (node (lf 10537312389) (lf 954863185889493046) (lf 10537312389) (lf 10537312389)) (node (lf 29140480991253) (lf 8265006135112823734324) (lf 29140480991253) (lf 29140480991253)) (node (lf 1008921229322191048) (lf 1117012562409193562) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 2105565) (lf 1044917583901933590) (lf 2105565) (lf 2105565))) (node (node (lf 10537312397) (lf 112159514984524) (lf 10537312397) (lf 10537312397)) (node (lf 855786745484361882) (lf 8486466144289054965814) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1558297154224209946) (lf 134702523662358) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3391773) (lf 1071984267011932264) (lf 3391773) (lf 3391773)))) (node (node (node (lf 319495) (lf 3539297) (lf 319495) (lf 319495)) (node (lf 12416589991) (lf 7822230220953321111580) (lf 12416589991) (lf 12416589991)) (node (lf 954875284611965060) (lf 8634085138372831739968) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 128108608643239) (lf 6124985639985762959368) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 1695879) (lf 963864887317676076) (lf 1695879) (lf 1695879)) (node (lf 4228259887) (lf 9150449846254446313516) (lf 4228259887) (lf 4228259887)) (node (lf 44535388872717) (lf 8265105231896812109908) (lf 44535388872717) (lf 44535388872717)) (node (lf 1076488969238724782) (lf 7453223273088327909388) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 84023517546408279781031942) (lf 900822189384204346) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 11437512784544503578646) (lf 8043735278220454035508) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 14698602707) (lf 1117021358502264932) (lf 14698602707) (lf 14698602707)) (node (lf 140753998954686) (lf 828753601907441700) (lf 140753998954686) (lf 140753998954686))) (node (node (lf 1826975) (lf 116554944118795) (lf 1826975) (lf 1826975)) (node (lf 34638576148527) (lf 1053942375879884854) (lf 34638576148527) (lf 34638576148527)) (node (lf 14832853197) (lf 1103496268921569316) (lf 14832853197) (lf 14832853197)) (lf 3178801)))) (node (node (node (node (lf 548875) (lf 3244351) (lf 548875) (lf 548875)) (node (lf 15101075601) (lf 119853479051275) (lf 15101075601) (lf 15101075601)) (node (lf 175926223028272) (lf 9150539925943575281722) (lf 175926223028272) (lf 175926223028272)) (node (lf 123710025162911) (lf 1103503965905731626) (lf 123710025162911) (lf 123710025162911))) (node (node (lf 614411) (lf 3424633) (lf 614411) (lf 614411)) (node (lf 1044936280432214152) (lf 8265006121918684200988) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 44535120437257) (lf 963880278131654728) (lf 44535120437257) (lf 44535120437257)) (node (lf 66527500738633) (lf 747672309632122888) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 14027202705) (lf 918833289090400308) (lf 14027202705) (lf 14027202705)) (node (lf 62126769446929) (lf 9150593961442522431532) (lf 62126769446929) (lf 62126769446929)) (node (lf 6376005711) (lf 9150639019429028773972) (lf 6376005711) (lf 6376005711)) (node (lf 1859795) (lf 7453178241490100633620) (lf 1859795) (lf 1859795))) (node (node (lf 85231410240267290920763402) (lf 954868683447631936) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12953526455) (lf 1035926877858742324) (lf 12953526455) (lf 12953526455)) (node (lf 5839052823) (lf 1103509461182251016) (lf 5839052823) (lf 5839052823)) (node (lf 3211529) (lf 1044936279760633894) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1335443) (lf 3227975) (lf 1335443) (lf 1335443)) (node (lf 10773348923200854310916) (lf 126450683117579) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 5033746499) (lf 1053944574903140410) (lf 5033746499) (lf 5033746499)) (node (lf 17248821471) (lf 134705074077790) (lf 17248821471) (lf 17248821471))) (node (node (lf 112711552835717) (lf 864776894657298443) (lf 112711552835717) (lf 112711552835717)) (node (lf 8633859947400709554314) (lf 8265105201110486532124) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 127557309112456) (lf 1053952271484534856) (lf 127557309112456) (lf 127557309112456)) (node (lf 129207851638955) (lf 936823494653034504) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 29139004465171) (lf 98965107114036) (lf 29139004465171) (lf 29139004465171)) (node (lf 3959873587) (lf 9150404814656219037748) (lf 3959873587) (lf 3959873587)) (node (lf 62128917192781) (lf 1035945569556414550) (lf 62128917192781) (lf 62128917192781)) (node (lf 2023655) (lf 8191048005539336503318) (lf 2023655) (lf 2023655))) (node (node (lf 15944730714125) (lf 954873081225707592) (lf 15944730714125) (lf 15944730714125)) (node (lf 1414164371814629418) (lf 900819988549009462) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 6510256201) (lf 1103475377126588436) (lf 6510256201) (lf 6510256201)) (node (lf 3195157) (lf 909831590682116158) (lf 3195157) (lf 3195157)))) (node (node (node (lf 11074084997) (lf 3359067) (lf 11074084997) (lf 11074084997)) (node (lf 11745419427) (lf 128650377510923) (lf 11745419427) (lf 11745419427)) (node (lf 112713432342723) (lf 954868681635692608) (lf 112713432342723) (lf 112713432342723)) (node (lf 6778560549) (lf 1103509465611436106) (lf 6778560549) (lf 6778560549))) (node (node (lf 647215) (lf 810742494416699403) (lf 647215) (lf 647215)) (node (lf 103915728511141) (lf 7527082324569524437036) (lf 103915728511141) (lf 103915728511141)) (node (lf 129207314768067) (lf 1008918473428697164) (lf 129207314768067) (lf 129207314768067)) (node (lf 1957999) (lf 666609715362562060) (lf 1957999) (lf 1957999))) (node (node (lf 14295408773) (lf 981884783653765174) (lf 14295408773) (lf 14295408773)) (node (lf 169328347742228) (lf 7822320306140008218676) (lf 169328347742228) (lf 169328347742228)) (node (lf 1008921229322158224) (lf 1117012562409291866) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 1810621) (lf 828753601236353050) (lf 1810621) (lf 1810621))) (node (node (lf 121506572181645) (lf 1117004866834595916) (lf 121506572181645) (lf 121506572181645)) (node (lf 12685107357) (lf 8486484158687564480566) (lf 12685107357) (lf 12685107357)) (node (lf 122610379350171) (lf 1103512760656707606) (lf 122610379350171) (lf 122610379350171)) (node (lf 3195173) (lf 999906875724578884) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1368199) (lf 3228009) (lf 1368199) (lf 1368199)) (node (lf 15637880999) (lf 9150395794262824747036) (lf 15637880999) (lf 15637880999)) (node (lf 98531217821732469624815622) (lf 1053947873035321408) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 135805726941351) (lf 666607516339306504) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 7600842271574581133446) (lf 1008900883859898412) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 7449468971) (lf 7822338316140471222316) (lf 7449468971) (lf 7449468971)) (node (lf 121510062301387) (lf 9150548947436481200212) (lf 121510062301387) (lf 121510062301387)) (node (lf 7584161873) (lf 747674508655378444) (lf 7584161873) (lf 7584161873))) (node (node (lf 14429708439) (lf 954865381221548043) (lf 14429708439) (lf 14429708439)) (node (lf 101717107859607) (lf 9150539922645040398388) (lf 101717107859607) (lf 101717107859607)) (node (lf 14698569875) (lf 1117021358502314090) (lf 14698569875) (lf 14698569875)) (node (lf 2105569) (lf 8560054952304818077732) (lf 2105569) (lf 2105569))) (node (node (lf 12819095703) (lf 116557561593940) (lf 12819095703) (lf 12819095703)) (node (lf 106115691405495) (lf 7822284280641524072506) (lf 106115691405495) (lf 106115691405495)) (node (lf 15101304989) (lf 1103475378334548006) (lf 15101304989) (lf 15101304989)) (lf 3326257)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375425) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 2885984291) (lf 1053962168632688730) (lf 2885984291) (lf 2885984291)) (node (lf 12953575609) (lf 9150548933142830039098) (lf 12953575609) (lf 12953575609)) (node (lf 14967070927) (lf 1103486374122078256) (lf 14967070927) (lf 14967070927))) (node (node (lf 1663115) (lf 3539321) (lf 1663115) (lf 1663115)) (node (lf 90067113590792198824411146) (lf 7822320292945868685340) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 7047094345) (lf 981894676641169480) (lf 7047094345) (lf 7047094345)) (node (lf 16712016103) (lf 792708305905909768) (lf 16712016103) (lf 16712016103))) (node (node (lf 1812127763) (lf 963869285364187188) (lf 1812127763) (lf 1812127763)) (node (lf 11879702701) (lf 1116987273641754668) (lf 11879702701) (lf 11879702701)) (node (lf 7449731147) (lf 8634058128869695373398) (lf 7449731147) (lf 7449731147)) (node (lf 2040053) (lf 747678906701889556) (lf 2040053) (lf 2040053))) (node (node (lf 120407194837147) (lf 981890281211904064) (lf 120407194837147) (lf 120407194837147)) (node (lf 12953526453) (lf 1116991671688364084) (lf 12953526453) (lf 12953526453)) (node (lf 135254830145746) (lf 1103475376589717516) (lf 135254830145746) (lf 135254830145746)) (node (lf 3326217) (lf 1044926379994955814) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1089541) (lf 3162443) (lf 1089541) (lf 1089541)) (node (lf 12148121765) (lf 128652189450340) (lf 12148121765) (lf 12148121765)) (node (lf 14161584323) (lf 8043681241621995257920) (lf 14161584323) (lf 14161584323)) (node (lf 6913040483) (lf 1103509464806129726) (lf 6913040483) (lf 6913040483))) (node (node (lf 7527046280383705464964) (lf 954848891969896476) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 26941055131685) (lf 9150548916650155622428) (lf 26941055131685) (lf 26941055131685)) (node (lf 99739700883462732043010058) (lf 954875277900152908) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 129207784521898) (lf 7674755336560062316552) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 10182836931262867980292) (lf 1116991672963498036) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 12148170899) (lf 7822257255745224917044) (lf 12148170899) (lf 12148170899)) (node (lf 101553901350691461164236816) (lf 1008926170010091610) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 16577781943) (lf 855785094336987158) (lf 16577781943) (lf 16577781943))) (node (node (lf 156132597465100) (lf 109960491728968) (lf 156132597465100) (lf 156132597465100)) (node (lf 105016045559963) (lf 7896161326730020814902) (lf 105016045559963) (lf 105016045559963)) (node (lf 1549291054145634376) (lf 1103489670777962516) (lf 1549291054145634376) (lf 1549291054145634376)) (node (lf 3227927) (lf 936856486981271620) (lf 3227927) (lf 3227927)))) (node (node (node (lf 13221601413) (lf 3539291) (lf 13221601413) (lf 13221601413)) (node (lf 15503581351) (lf 136348502524016) (lf 15503581351) (lf 15503581351)) (node (lf 112713432342661) (lf 8634040102376557953088) (lf 112713432342661) (lf 112713432342661)) (node (lf 61029942616135) (lf 1103509466953613406) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 1302673) (lf 837764092583575563) (lf 1302673) (lf 1302673)) (node (lf 846773498580123812) (lf 9150395803058917769260) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 8634058124478159274122) (lf 1053954470105088076) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 13503521126143666798638) (lf 8559955859918876213260) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 117110136348821) (lf 100064887078966) (lf 117110136348821) (lf 117110136348821)) (node (lf 9002839869819446395028) (lf 900818888232075316) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 6107603027) (lf 1117015860944076896) (lf 6107603027) (lf 6107603027)) (node (lf 17248936127) (lf 792718201510559770) (lf 17248936127) (lf 17248936127))) (node (node (lf 4228112411) (lf 981901276059746388) (lf 4228112411) (lf 4228112411)) (node (lf 12685058221) (lf 8486511180285328752694) (lf 12685058221) (lf 12685058221)) (node (lf 122610245001371) (lf 1103473179177041956) (lf 122610245001371) (lf 122610245001371)) (node (lf 3227943) (lf 1044949469739221062) (lf 3227943) (lf 3227943)))) (node (node (node (lf 9740205138888510980100) (lf 3244399) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 15637815461) (lf 7822239228152575868956) (lf 15637815461) (lf 15637815461)) (node (lf 44535120453701) (lf 1053947873438023744) (lf 44535120453701) (lf 44535120453701)) (node (lf 1108013067185963174) (lf 5682272789415183171592) (lf 1108013067185963174) (lf 1108013067185963174))) (node (node (lf 5435957261) (lf 1053936880133685292) (lf 5435957261) (lf 5435957261)) (node (lf 11879702699) (lf 9150503889449974857772) (lf 11879702699) (lf 11879702699)) (node (lf 121510062301381) (lf 9150566961834990714964) (lf 121510062301381) (lf 121510062301381)) (node (lf 974931) (lf 8560081960708442816524) (lf 974931) (lf 974931))) (node (node (lf 10134659209) (lf 981886979388424203) (lf 10134659209) (lf 10134659209)) (node (lf 135802505322663) (lf 9150548929844295155764) (lf 135802505322663) (lf 135802505322663)) (node (lf 5704818709) (lf 1103466580228128776) (lf 5704818709) (lf 5704818709)) (node (lf 17248821441) (lf 101166076182564) (lf 17248821441) (lf 17248821441))) (node (node (lf 15100797085) (lf 1008923973335646294) (lf 15100797085) (lf 15100797085)) (node (lf 12953575583) (lf 7822320309438543102010) (lf 12953575583) (lf 12953575583)) (node (lf 8265136760400524181660) (lf 1103489671985922086) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 3506485))))) (node (node (node (node (node (lf 90117) (lf 3522871) (lf 90117) (lf 90117)) (node (lf 1581213) (lf 1035945571099918422) (lf 1581213) (lf 1581213)) (node (lf 12819292335) (lf 8633995063081749282874) (lf 12819292335) (lf 12819292335)) (node (lf 105784551419033653416149022) (lf 1103509463195516966) (lf 105784551419033653416149022) (lf 105784551419033653416149022))) (node (node (lf 1187977) (lf 3391859) (lf 1187977) (lf 1187977)) (node (lf 15637881009) (lf 7084387479601361141788) (lf 15637881009) (lf 15637881009)) (node (lf 57729796874311) (lf 8043735289215570313288) (lf 57729796874311) (lf 57729796874311)) (node (lf 66527500755045) (lf 7674521149379438624776) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1187981) (lf 819754097288069172) (lf 1187981) (lf 1187981)) (node (lf 12819226795) (lf 963864884968865836) (lf 12819226795) (lf 12819226795)) (node (lf 936861435992506508) (lf 1035944469373681748) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 2023669) (lf 909804095509413900) (lf 2023669) (lf 2023669))) (node (node (lf 1220745) (lf 1053944574500093963) (lf 1220745) (lf 1220745)) (node (lf 9076626847213796245654) (lf 1008905279289163828) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9003002017000365523092) (lf 134702523547656) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3252619) (lf 792724798580326438) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1597573) (lf 3547567) (lf 1597573) (lf 1597573)) (node (lf 15235063971) (lf 123154362826848) (lf 15235063971) (lf 15235063971)) (node (lf 12953526449) (lf 1008908578629353530) (lf 12953526449) (lf 12953526449)) (node (lf 1843297) (lf 1103503966308384816) (lf 1843297) (lf 1843297))) (node (node (lf 81000834017446539126980612) (lf 116557561364487) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 102815948431523) (lf 918820092602056732) (lf 102815948431523) (lf 102815948431523)) (node (lf 114912455598217) (lf 9150593976835685220424) (lf 114912455598217) (lf 114912455598217)) (node (lf 7449960523) (lf 999900281473581064) (lf 7449960523) (lf 7449960523))) (node (node (lf 10403111059) (lf 981883684142137396) (lf 10403111059) (lf 10403111059)) (node (lf 106114751766673) (lf 1116987273641852972) (lf 106114751766673) (lf 106114751766673)) (node (lf 14966989007) (lf 8634085150467459645526) (lf 14966989007) (lf 14966989007)) (node (lf 8121147479) (lf 101165002440724) (lf 8121147479) (lf 8121147479))) (node (node (lf 120409073868947) (lf 105562445217856) (lf 120409073868947) (lf 120409073868947)) (node (lf 1581241) (lf 7822284278442500816950) (lf 1581241) (lf 1581241)) (node (lf 1108007568553951382) (lf 1103492968776024076) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3162383) (lf 1044928579018211370) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1409392645) (lf 3342673) (lf 1409392645) (lf 1409392645)) (node (lf 1368103) (lf 136347495727115) (lf 1368103) (lf 1368103)) (node (lf 1613893) (lf 918839883811356736) (lf 1613893) (lf 1613893)) (node (lf 15504007331) (lf 134703730999366) (lf 15504007331) (lf 15504007331))) (node (node (lf 385041) (lf 1008892087766876188) (lf 385041) (lf 385041)) (node (lf 3288703013) (lf 1035913683048103964) (lf 3288703013) (lf 3288703013)) (node (lf 129206509478091) (lf 8634040108973627719756) (lf 129206509478091) (lf 129206509478091)) (node (lf 876589) (lf 6051198665889813790732) (lf 876589) (lf 876589))) (node (node (lf 99516339626131) (lf 918834388602028086) (lf 99516339626131) (lf 99516339626131)) (node (lf 12550824083) (lf 7379562419573154644020) (lf 12550824083) (lf 12550824083)) (node (lf 114912724066449) (lf 1035947767908565082) (lf 114912724066449) (lf 114912724066449)) (node (lf 1153058410315284664) (lf 8191210135125922136086) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 103914386186389) (lf 963882479503720524) (lf 103914386186389) (lf 103914386186389)) (node (lf 855787295844221082) (lf 9150539923744552026166) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 52232909840411) (lf 1103512760522489876) (lf 52232909840411) (lf 52232909840411)) (node (lf 3195163) (lf 130854232637510) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1105927) (lf 3408225) (lf 1105927) (lf 1105927)) (node (lf 12416508069) (lf 9150359765465805717532) (lf 12416508069) (lf 12416508069)) (node (lf 918844288368394372) (lf 981890279399964736) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 61029808136231) (lf 7674476113383164837896) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1695883) (lf 954857688062918700) (lf 1695883) (lf 1695883)) (node (lf 1433647) (lf 9150422824656682041388) (lf 1433647) (lf 1433647)) (node (lf 5167996997) (lf 1053954470507790412) (lf 5167996997) (lf 5167996997)) (node (lf 16040943791) (lf 828747003226963980) (lf 16040943791) (lf 16040943791))) (node (node (lf 10256777031044682629126) (lf 1116992772206690358) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 34638307581975) (lf 918833287546896436) (lf 34638307581975) (lf 34638307581975)) (node (lf 14698586323) (lf 126451354222692) (lf 14698586323) (lf 14698586323)) (node (lf 16040845503) (lf 1044936278955327514) (lf 16040845503) (lf 16040845503))) (node (node (lf 1302683) (lf 1008922871206674443) (lf 1302683) (lf 1302683)) (node (lf 35738356244535) (lf 100063075139638) (lf 35738356244535) (lf 35738356244535)) (node (lf 999919527894007962) (lf 1103489671851704356) (lf 999919527894007962) (lf 999919527894007962)) (lf 3195179)))) (node (node (node (node (lf 155655) (lf 3506491) (lf 155655) (lf 155655)) (node (lf 1581201) (lf 1117010364392734806) (lf 1581201) (lf 1581201)) (node (lf 175926223028272) (lf 8265096210403906191418) (lf 175926223028272) (lf 175926223028272)) (node (lf 15101321435) (lf 1103489672254357546) (lf 15101321435) (lf 15101321435))) (node (node (lf 106507) (lf 3252619) (lf 106507) (lf 106507)) (node (lf 1044931881714614408) (lf 837755299309240348) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 57729259986953) (lf 954873079682203720) (lf 57729259986953) (lf 57729259986953)) (node (lf 66527500755017) (lf 7674539163777948139528) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 14026940553) (lf 837768490630152203) (lf 14026940553) (lf 14026940553)) (node (lf 16040583343) (lf 1008900881242652716) (lf 16040583343) (lf 16040583343)) (node (lf 1695823) (lf 1035944470044786772) (lf 1695823) (lf 1695823)) (node (lf 2023651) (lf 8560199054298754662412) (lf 2023651) (lf 2023651))) (node (node (lf 1269787) (lf 1116994971498381370) (lf 1269787) (lf 1269787)) (node (lf 12416639157) (lf 1053941275965554740) (lf 12416639157) (lf 12416639157)) (node (lf 6376054855) (lf 1103492968507588616) (lf 6376054855) (lf 6376054855)) (node (lf 3547567) (lf 909828290939273254) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1204363) (lf 3342661) (lf 1204363) (lf 1204363)) (node (lf 8338730055520019054755) (lf 1117015861950873696) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1597507) (lf 102262098395194) (lf 1597507) (lf 1597507)) (node (lf 15101321437) (lf 16443179078) (lf 15101321437) (lf 15101321437))) (node (node (lf 112711552868493) (lf 810733703893778460) (lf 112711552868493) (lf 112711552868493)) (node (lf 129205167055019) (lf 954848889621086236) (lf 129205167055019) (lf 129205167055019)) (node (lf 114362699776136) (lf 1117002666804543560) (lf 114362699776136) (lf 114362699776136)) (node (lf 58830516477995) (lf 7674728314962298044424) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 14161240211) (lf 98965375451188) (lf 14161240211) (lf 14161240211)) (node (lf 3691421747) (lf 8264961099116549947444) (lf 3691421747) (lf 3691421747)) (node (lf 16040845519) (lf 1053959967663226966) (lf 16040845519) (lf 16040845519)) (node (lf 7986667575) (lf 1044916484390305812) (lf 7986667575) (lf 7986667575))) (node (node (lf 8043618171440365453450) (lf 1116998269764829248) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1531963) (lf 8043681236124437119030) (lf 1531963) (lf 1531963)) (node (lf 6510272585) (lf 1103464382010146836) (lf 6510272585) (lf 6510272585)) (node (lf 3293455) (lf 936845484885590064) (lf 3293455) (lf 3293455)))) (node (node (node (lf 4630683653) (lf 3178841) (lf 4630683653) (lf 4630683653)) (node (lf 10847144912192639614982) (lf 126453166243942) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 97926090784102505085681668) (lf 8265096213702441074752) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 6778806309) (lf 134706147213382) (lf 6778806309) (lf 6778806309))) (node (node (lf 385031) (lf 85770967580700) (lf 385031) (lf 385031)) (node (lf 103915460059301) (lf 1035913683719208988) (lf 103915460059301) (lf 103915460059301)) (node (lf 120410416439491) (lf 8486484170782192386124) (lf 120410416439491) (lf 120410416439491)) (node (lf 827469) (lf 828743704692031500) (lf 827469) (lf 827469))) (node (node (lf 12147990677) (lf 963870384875814966) (lf 12147990677) (lf 12147990677)) (node (lf 169328347856932) (lf 864790091213045812) (lf 169328347856932) (lf 169328347856932)) (node (lf 8265082710607389065360) (lf 8634112174264247173210) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 2105533) (lf 828752501724708890) (lf 2105533) (lf 2105533))) (node (node (lf 12684861589) (lf 112159246647372) (lf 12684861589) (lf 12684861589)) (node (lf 12953559227) (lf 963870383332311094) (lf 12953559227) (lf 12953559227)) (node (lf 1558295504352788506) (lf 1103489670912180246) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3440925) (lf 882809985267433534) (lf 3440925) (lf 3440925)))) (node (node (node (lf 581639) (lf 3391845) (lf 581639) (lf 581639)) (node (lf 11879637129) (lf 8264952078723155656732) (lf 11879637129) (lf 11879637129)) (node (lf 56630687899719) (lf 1008911877164236864) (lf 56630687899719) (lf 56630687899719)) (node (lf 131407277777063) (lf 6493920521460625080328) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 1433759) (lf 963864884028997643) (lf 1433759) (lf 1433759)) (node (lf 7449485359) (lf 900814490185564204) (lf 7449485359) (lf 7449485359)) (node (lf 5436448781) (lf 963886875201421396) (lf 5436448781) (lf 5436448781)) (node (lf 62129856913489) (lf 8560027917512914272268) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 12282159251) (lf 918836583665713163) (lf 12282159251) (lf 12282159251)) (node (lf 11437512780695877238806) (lf 8265096207105371308084) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 14430134467) (lf 136347495825508) (lf 14430134467) (lf 14430134467)) (node (lf 140753462083774) (lf 747687702794911780) (lf 140753462083774) (lf 140753462083774))) (node (node (lf 10671579287) (lf 116557561495636) (lf 10671579287) (lf 10671579287)) (node (lf 34638576148511) (lf 1116992771199991862) (lf 34638576148511) (lf 34638576148511)) (node (lf 14832853149) (lf 1103503965503078436) (lf 14832853149) (lf 14832853149)) (lf 3211569)))) (node (node (node (node (lf 286739) (lf 3309887) (lf 286739) (lf 286739)) (node (lf 1008911880251736208) (lf 119856096378970) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 21475369008) (lf 8265105217603160948794) (lf 21475369008) (lf 21475369008)) (node (lf 15101321423) (lf 1103509463463952426) (lf 15101321423) (lf 15101321423))) (node (node (lf 1155211) (lf 3449251) (lf 1155211) (lf 1155211)) (node (lf 1400875) (lf 864776897073512476) (lf 1400875) (lf 1400875)) (node (lf 7047028805) (lf 8634040106774604464200) (lf 7047028805) (lf 7047028805)) (node (lf 66528037642313) (lf 6494019600652427411464) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 1204243) (lf 918833285130780683) (lf 1204243) (lf 1204243)) (node (lf 11215908654132681342992) (lf 1035922479141126188) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 7449747535) (lf 1117009263874408532) (lf 7449747535) (lf 7449747535)) (node (lf 1859763) (lf 6272631656766815633428) (lf 1859763) (lf 1859763))) (node (node (lf 85232590831888008332066826) (lf 963875882433953856) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1515703) (lf 9150620987438333214772) (lf 1515703) (lf 1515703)) (node (lf 52232641470535) (lf 1103512759717183496) (lf 52232641470535) (lf 52232641470535)) (node (lf 3227913) (lf 1071957877524906022) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1597587) (lf 3260743) (lf 1597587) (lf 1597587)) (node (lf 11611185315) (lf 126453166162020) (lf 11611185315) (lf 11611185315)) (node (lf 5570617411) (lf 9150639005135377612858) (lf 5570617411) (lf 5570617411)) (node (lf 15101305041) (lf 134705745166440) (lf 15101305041) (lf 15101305041))) (node (node (lf 112711552966797) (lf 864776899690758172) (lf 112711552966797) (lf 112711552966797)) (node (lf 8633913990596238000266) (lf 963856088875843612) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1044949476249731208) (lf 1117002666804641864) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 130857656139978) (lf 999873890375745544) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 46732801122323) (lf 98963563118603) (lf 46732801122323) (lf 46732801122323)) (node (lf 12282405043) (lf 7084387492795500675124) (lf 12282405043) (lf 12282405043)) (node (lf 101553310987325458780586000) (lf 1053959968065929302) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2023639) (lf 738672806958759958) (lf 2023639) (lf 2023639))) (node (node (lf 156132597514260) (lf 963880280480464968) (lf 156132597514260) (lf 156132597514260)) (node (lf 1414164371814629402) (lf 9150485880549023481910) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 8120967253) (lf 1103478675661520916) (lf 8120967253) (lf 8120967253)) (node (lf 3227925) (lf 936853188446388286) (lf 3227925) (lf 3227925)))) (node (node (node (lf 13221568645) (lf 3391835) (lf 13221568645) (lf 13221568645)) (node (lf 12282290339) (lf 128652189499498) (lf 12282290339) (lf 12282290339)) (node (lf 117111478853827) (lf 9150539929242110165056) (lf 117111478853827) (lf 117111478853827)) (node (lf 13134550210374361710628) (lf 1103512764146368586) (lf 13134550210374361710628) (lf 13134550210374361710628))) (node (node (lf 81605370723245044590002182) (lf 819749699241558060) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 97318390243469) (lf 7822230229749414133804) (lf 97318390243469) (lf 97318390243469)) (node (lf 8043708269824413548682) (lf 8634085144969901506636) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 62129856929895) (lf 7453151215494289850380) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 14295670933) (lf 1008906381418037302) (lf 14295670933) (lf 14295670933)) (node (lf 103915996881045) (lf 7896107282434980642868) (lf 103915996881045) (lf 103915996881045)) (node (lf 1008921229187940496) (lf 1035951066443448416) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 140753864720572) (lf 828755800259641370) (lf 140753864720572) (lf 140753864720572))) (node (node (lf 8117414155484147122316) (lf 1117004867103031372) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12953559221) (lf 8634058111277509328950) (lf 12953559221) (lf 12953559221)) (node (lf 121510733373595) (lf 134702523695130) (lf 121510733373595) (lf 121510733373595)) (node (lf 3227941) (lf 1044942872669372484) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1122313) (lf 3309929) (lf 1122313) (lf 1122313)) (node (lf 15637733513) (lf 6863008536317934354460) (lf 15637733513) (lf 15637733513)) (node (lf 98531217821735768226848774) (lf 105560633278528) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1108016365787996386) (lf 7674512142180183867400) (lf 1108016365787996386) (lf 1108016365787996386))) (node (node (lf 1187857) (lf 94567060504620) (lf 1187857) (lf 1187857)) (node (lf 4228243495) (lf 7896125292435443646508) (lf 4228243495) (lf 4228243495)) (node (lf 114912724082829) (lf 8265123246295321624660) (lf 114912724082829) (lf 114912724082829)) (node (lf 7584161841) (lf 828755799320117260) (lf 7584161841) (lf 7584161841))) (node (node (lf 14429905047) (lf 954865384912748602) (lf 14429905047) (lf 14429905047)) (node (lf 135802102669479) (lf 8265105214304626065460) (lf 135802102669479) (lf 135802102669479)) (node (lf 8043744303020015894674) (lf 1103458883646619656) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2105537) (lf 792723699068698660) (lf 2105537) (lf 2105537))) (node (node (lf 14966579351) (lf 1117009264881107028) (lf 14966579351) (lf 14966579351)) (node (lf 12953575611) (lf 864793389747929146) (lf 12953575611) (lf 12953575611)) (node (lf 14832804045) (lf 1103478676869480486) (lf 14832804045) (lf 14832804045)) (lf 3375413)))) (node (node (node (node (lf 1106053) (lf 3408193) (lf 1106053) (lf 1106053)) (node (lf 2886000675) (lf 1053962168901124186) (lf 2886000675) (lf 2886000675)) (node (lf 12953575601) (lf 981886980059775034) (lf 12953575601) (lf 12953575601)) (node (lf 14967070879) (lf 1103489672657010736) (lf 14967070879) (lf 14967070879))) (node (node (lf 1155085) (lf 3187075) (lf 1155085) (lf 1155085)) (node (lf 90068884478223274941366282) (lf 7896107269240841109532) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5436416009) (lf 981894677446475848) (lf 5436416009) (lf 5436416009)) (node (lf 15638257865) (lf 855785093397463048) (lf 15638257865) (lf 15638257865))) (node (node (lf 10134659219) (lf 963869282075574283) (lf 10134659219) (lf 10134659219)) (node (lf 106114751783085) (lf 1035922479812231212) (lf 106114751783085) (lf 106114751783085)) (node (lf 6375989319) (lf 981902374027870294) (lf 6375989319) (lf 6375989319)) (node (lf 2007253) (lf 6494019607249497178132) (lf 2007253) (lf 2007253))) (node (node (lf 102814874558611) (lf 1008911876090232843) (lf 102814874558611) (lf 102814874558611)) (node (lf 12953526453) (lf 7822257256844736544822) (lf 12953526453) (lf 12953526453)) (node (lf 122060220809366) (lf 1103478675124649996) (lf 122060220809366) (lf 122060220809366)) (node (lf 3178765) (lf 792726997603581994) (lf 3178765) (lf 3178765)))) (node (node (node (lf 872488965) (lf 3195211) (lf 872488965) (lf 872488965)) (node (lf 11611185285) (lf 9060614244) (lf 11611185285) (lf 11611185285)) (node (lf 15235326147) (lf 8265042170506912530496) (lf 15235326147) (lf 15235326147)) (node (lf 7181492323) (lf 134703328313412) (lf 7181492323) (lf 7181492323))) (node (node (lf 7527046286980976582794) (lf 954848892238331932) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 26941055131661) (lf 981870488190664732) (lf 26941055131661) (lf 26941055131661)) (node (lf 99740291179273090748661770) (lf 954875278705459276) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1071985919098699946) (lf 8191291192222633558024) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 10182981046450943836164) (lf 837769590141796363) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 12550856883) (lf 8264979113515059462196) (lf 12550856883) (lf 12550856883)) (node (lf 114912858317001) (lf 8486511200076538052698) (lf 114912858317001) (lf 114912858317001)) (node (lf 16577650871) (lf 101165136658454) (lf 16577650871) (lf 16577650871))) (node (node (lf 10537361557) (lf 109960223391816) (lf 10537361557) (lf 10537361557)) (node (lf 105015911276715) (lf 8265096208204882935862) (lf 105015911276715) (lf 105015911276715)) (node (lf 1549304248285167688) (lf 134700107087892) (lf 1549304248285167688) (lf 1549304248285167688)) (node (lf 3277079) (lf 1044942878038360132) (lf 3277079) (lf 3277079)))) (node (node (node (lf 11074183301) (lf 3162463) (lf 11074183301) (lf 11074183301)) (node (lf 15503646887) (lf 136347495825419) (lf 15503646887) (lf 15503646887)) (node (lf 117111478853765) (lf 963875880890449984) (lf 117111478853765) (lf 117111478853765)) (node (lf 61029942616103) (lf 1103512766159634536) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 1433745) (lf 864785690750451723) (lf 1433745) (lf 1433745)) (node (lf 792728653582860428) (lf 819749697698054188) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1679437) (lf 112157703045196) (lf 1679437) (lf 1679437)) (node (lf 13503521126143398363182) (lf 8781316788803793485836) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 117110136283269) (lf 1035927978913873974) (lf 117110136283269) (lf 117110136283269)) (node (lf 9002857884217955877012) (lf 900818889037381684) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 6107619411) (lf 1035951067114553440) (lf 6107619411) (lf 6107619411)) (node (lf 17248805055) (lf 855785094605422618) (lf 17248805055) (lf 17248805055))) (node (node (lf 6375596059) (lf 981901273039798283) (lf 6375596059) (lf 6375596059)) (node (lf 12685058205) (lf 1008906379606097974) (lf 12685058205) (lf 12685058205)) (node (lf 999920078253867210) (lf 1103475378200330276) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3260711) (lf 1044957166320730182) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1188989884648439812) (lf 3285391) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 12416491657) (lf 8264961085922410414108) (lf 12416491657) (lf 12416491657)) (node (lf 4899528773) (lf 1116998268758130752) (lf 4899528773) (lf 4899528773)) (node (lf 1108016365787996326) (lf 828744803935240200) (lf 1108016365787996326) (lf 1108016365787996326))) (node (node (lf 3288473609) (lf 94565516541963) (lf 3288473609) (lf 3288473609)) (node (lf 11879702695) (lf 954857685714108460) (lf 11879702695) (lf 11879702695)) (node (lf 114912724033677) (lf 1008922871475208276) (lf 114912724033677) (lf 114912724033677)) (node (lf 974899) (lf 855785093665898508) (lf 974899) (lf 974899))) (node (node (lf 12416376981) (lf 1008908580441292858) (lf 12416376981) (lf 12416376981)) (node (lf 135801968320663) (lf 8265123228703135580212) (lf 135801968320663) (lf 135801968320663)) (node (lf 1531270608053633044) (lf 1103472077786349576) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3162371) (lf 855774093852000292) (lf 3162371) (lf 3162371))) (node (node (lf 1581215) (lf 1008923973604081750) (lf 1581215) (lf 1581215)) (node (lf 105015911309487) (lf 8265042167208377647162) (lf 105015911309487) (lf 105015911309487)) (node (lf 1826911) (lf 134701315047462) (lf 1826911) (lf 1826911)) (lf 3522869))))) (node (node (node (node (node (lf 155653) (lf 3359035) (lf 155653) (lf 155653)) (node (lf 1843357) (lf 1053959969609433174) (lf 1843357) (lf 1843357)) (node (lf 12819292319) (lf 918836586081779770) (lf 12819292319) (lf 12819292319)) (node (lf 12913148743045081579550) (lf 1103512761730449446) (lf 12913148743045081579550) (lf 12913148743045081579550))) (node (node (lf 13490069641) (lf 3424627) (lf 13490069641) (lf 13490069641)) (node (lf 15637815433) (lf 7379535384781250838556) (lf 15637815433) (lf 15637815433)) (node (lf 44535120453641) (lf 8265096218100487585864) (lf 44535120453641) (lf 44535120453641)) (node (lf 57731273498697) (lf 8191029983444245594120) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 11879456909) (lf 819754091852234763) (lf 11879456909) (lf 11879456909)) (node (lf 16040452267) (lf 963864885774172204) (lf 16040452267) (lf 16040452267)) (node (lf 990906280989769868) (lf 1053958868151599188) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 2007267) (lf 936825693676290060) (lf 2007267) (lf 2007267))) (node (node (lf 1515669) (lf 102262098051083) (lf 1515669) (lf 1515669)) (node (lf 9076653869361651826838) (lf 1008905280094470196) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1098999269653250196) (lf 1103486371437723656) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 3260675) (lf 855785095410728998) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1204359) (lf 3178821) (lf 1204359) (lf 1204359)) (node (lf 11476983971) (lf 123152013983755) (lf 11476983971) (lf 11476983971)) (node (lf 17248559289) (lf 9150593969139103825978) (lf 17248559289) (lf 17248559289)) (node (lf 6510338129) (lf 1103509463866605616) (lf 6510338129) (lf 6510338129))) (node (node (lf 81000834017453136196747268) (lf 117656804573195) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 129204227498147) (lf 918820093407363100) (lf 129204227498147) (lf 129204227498147)) (node (lf 128106595131529) (lf 1035937872303915080) (lf 128106595131529) (lf 128106595131529)) (node (lf 7181459499) (lf 1044936277747367944) (lf 7181459499) (lf 7181459499))) (node (node (lf 12013723795) (lf 1008905281906409524) (lf 12013723795) (lf 12013723795)) (node (lf 12953460881) (lf 6863008549512073887796) (lf 12953460881) (lf 12953460881)) (node (lf 16040730831) (lf 1008923971792142422) (lf 16040730831) (lf 16040730831)) (node (lf 8121147447) (lf 882786895523250196) (lf 8121147447) (lf 8121147447))) (node (node (lf 6862900449933387776138) (lf 1053947873035026443) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 16711688377) (lf 864791190724673590) (lf 16711688377) (lf 16711688377)) (node (lf 6510272597) (lf 1103496267310956556) (lf 6510272597) (lf 6510272597)) (node (lf 3211535) (lf 101166881488944) (lf 3211535) (lf 3211535)))) (node (node (node (lf 2483134469) (lf 3391829) (lf 2483134469) (lf 2483134469)) (node (lf 56628540203047) (lf 136348770959460) (lf 56628540203047) (lf 56628540203047)) (node (lf 55531042054213) (lf 918839884616663104) (lf 55531042054213) (lf 55531042054213)) (node (lf 15772442819) (lf 134704133701702) (lf 15772442819) (lf 15772442819))) (node (node (lf 647185) (lf 85768618082315) (lf 647185) (lf 647185)) (node (lf 97318390292645) (lf 1053928081826021404) (lf 97318390292645) (lf 97318390292645)) (node (lf 120410282221763) (lf 963882477960216652) (lf 120410282221763) (lf 120410282221763)) (node (lf 925797) (lf 6124985642184786214924) (lf 925797) (lf 925797))) (node (node (lf 117108525670547) (lf 918834384642424843) (lf 117108525670547) (lf 117108525670547)) (node (lf 6863008549520194945170) (lf 7527136372163099492404) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 123709085556881) (lf 1053962166686482522) (lf 123709085556881) (lf 123709085556881)) (node (lf 1121531563521933496) (lf 882787995034877974) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 121506572230805) (lf 981896874993221643) (lf 121506572230805) (lf 121506572230805)) (node (lf 855787295844155546) (lf 8265105215404137693238) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 1558297154224275530) (lf 1103472078725873686) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3244315) (lf 1044949475108126800) (lf 3244315) (lf 3244315)))) (node (node (node (lf 73735) (lf 3490145) (lf 73735) (lf 73735)) (node (lf 11208532105) (lf 7379508363183486566428) (lf 11208532105) (lf 11208532105)) (node (lf 954873085387358340) (lf 9150566950839874437184) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 108203214782563847118798918) (lf 5534689829625983565832) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 1302663) (lf 954857684640038923) (lf 1302663) (lf 1302663)) (node (lf 3288719403) (lf 864785693166534700) (lf 3288719403) (lf 3288719403)) (node (lf 42336231399437) (lf 9150639015030982262860) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040911055) (lf 6272631652368769122316) (lf 16040911055) (lf 16040911055))) (node (node (lf 10256777044238822162438) (lf 1116992772475125814) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 65424633159703) (lf 9150503893848021368884) (lf 65424633159703) (lf 65424633159703)) (node (lf 14295916739) (lf 1117019159478976612) (lf 14295916739) (lf 14295916739)) (node (lf 140753999085790) (lf 8191210137324945391642) (lf 140753999085790) (lf 140753999085790))) (node (node (lf 1302679) (lf 1008922874092453972) (lf 1302679) (lf 1302679)) (node (lf 35738356244527) (lf 1116992771199893558) (lf 35738356244527) (lf 35738356244527)) (node (lf 15101305051) (lf 134701180829732) (lf 15101305051) (lf 15101305051)) (lf 3244331)))) (node (node (node (node (lf 155659) (lf 3522875) (lf 155659) (lf 155659)) (node (lf 1843345) (lf 1117010364661170262) (lf 1843345) (lf 1843345)) (node (lf 175926223028272) (lf 954865382295502906) (lf 175926223028272) (lf 175926223028272)) (node (lf 123710025162959) (lf 134701583482922) (lf 123710025162959) (lf 123710025162959))) (node (node (lf 221195) (lf 3375481) (lf 221195) (lf 221195)) (node (lf 1044936279761125512) (lf 837755300114546716) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 5436416069) (lf 9150539933640156676168) (lf 5436416069) (lf 5436416069)) (node (lf 66528037642341) (lf 738665110377365512) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 1450129) (lf 864790088797028363) (lf 1450129) (lf 1450129)) (node (lf 1450033) (lf 8634085127377715462188) (lf 1450033) (lf 1450033)) (node (lf 5436465227) (lf 9150621005030519259220) (lf 5436465227) (lf 5436465227)) (node (lf 2023635) (lf 675621312663830548) (lf 2023635) (lf 2023635))) (node (node (lf 32437673631771) (lf 954868683179196480) (lf 32437673631771) (lf 32437673631771)) (node (lf 12416639157) (lf 98963563511860) (lf 12416639157) (lf 12416639157)) (node (lf 6376054807) (lf 1103496267042521096) (lf 6376054807) (lf 6376054807)) (node (lf 3383707) (lf 936849888703545382) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1335435) (lf 3162439) (lf 1335435) (lf 1335435)) (node (lf 1351717) (lf 1117015862219309152) (lf 1351717) (lf 1351717)) (node (lf 4765294659) (lf 1116994970223149114) (lf 4765294659) (lf 4765294659)) (node (lf 141302345490641) (lf 134703731900490) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 95118293049477) (lf 837755296490422283) (lf 95118293049477) (lf 95118293049477)) (node (lf 129205167022243) (lf 954848890426392604) (lf 129205167022243) (lf 129205167022243)) (node (lf 1044949476249731208) (lf 1035937872975020104) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 131407411962059) (lf 8560172030501967134728) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 7748434236364146507923) (lf 1035926879402246196) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3959857203) (lf 819754094939258932) (lf 3959857203) (lf 3959857203)) (node (lf 1712209) (lf 117655261184086) (lf 1712209) (lf 1712209)) (node (lf 2040055) (lf 828747003898052630) (lf 2040055) (lf 2040055))) (node (node (lf 8043618172539877081226) (lf 1116998270033264704) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 34638576115755) (lf 8265042165009354391606) (lf 34638576115755) (lf 34638576115755)) (node (lf 8120967255) (lf 1103472078591655956) (lf 8120967255) (lf 8120967255)) (node (lf 3326223) (lf 1044931877553094704) (lf 3326223) (lf 3326223)))) (node (node (node (lf 4630814725) (lf 3277145) (lf 4630814725) (lf 4630814725)) (node (lf 10847144912193109417990) (lf 1117019160485757030) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 97926681079912863791333380) (lf 954868680830386240) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7047258149) (lf 1103496271471706186) (lf 7047258149) (lf 7047258149))) (node (node (lf 385055) (lf 1116978478555529244) (lf 385055) (lf 385055)) (node (lf 95119232770189) (lf 1053928082228723740) (lf 95119232770189) (lf 95119232770189)) (node (lf 129206509461699) (lf 8634058123372137234508) (lf 129206509461699) (lf 129206509461699)) (node (lf 827437) (lf 7010429357724455305228) (lf 827437) (lf 827437))) (node (node (lf 14295474325) (lf 963870381587218443) (lf 14295474325) (lf 14295474325)) (node (lf 169328347856916) (lf 864790092018352180) (lf 169328347856916) (lf 169328347856916)) (node (lf 941365585509941392) (lf 1035947768579670106) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 2007261) (lf 738675005982015514) (lf 2007261) (lf 2007261))) (node (node (lf 12684861581) (lf 112157702848523) (lf 12684861581) (lf 12684861581)) (node (lf 12685107381) (lf 9150548930943806783542) (lf 12685107381) (lf 12685107381)) (node (lf 12765570287405265141786) (lf 134700241305622) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3490077) (lf 1044939574134489150) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1122439) (lf 3359079) (lf 1122439) (lf 1122439)) (node (lf 15637815463) (lf 810733701544968220) (lf 15637815463) (lf 15637815463)) (node (lf 98530627489893313900199942) (lf 9150593972437638709312) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 135805324288167) (lf 828743704423596040) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 1695903) (lf 963864887586111532) (lf 1695903) (lf 1695903)) (node (lf 3154468903) (lf 900814490990870572) (lf 3154468903) (lf 3154468903)) (node (lf 5167947789) (lf 8634040113371674230868) (lf 5167947789) (lf 5167947789)) (node (lf 62129856913457) (lf 8781388846397831544844) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 14429642899) (lf 918836587893719098) (lf 14429642899) (lf 14429642899)) (node (lf 101717107957927) (lf 954862083760619572) (lf 101717107957927) (lf 101717107957927)) (node (lf 14430134419) (lf 1053968764158951526) (lf 14430134419) (lf 14430134419)) (node (lf 135255903944894) (lf 765702101304426532) (lf 135255903944894) (lf 135255903944894))) (node (node (lf 12819095707) (lf 1053958870097805396) (lf 12819095707) (lf 12819095707)) (node (lf 11732417495893935505438) (lf 7379562422871689527354) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 15101305045) (lf 1103509463061299236) (lf 15101305045) (lf 15101305045)) (lf 3244337)))) (node (node (node (node (lf 548883) (lf 3326271) (lf 548883) (lf 548883)) (node (lf 1335331) (lf 1035947770123173978) (lf 1335331) (lf 1335331)) (node (lf 12953575613) (lf 963872581550260282) (lf 12953575613) (lf 12953575613)) (node (lf 15101321375) (lf 1103512761998884906) (lf 15101321375) (lf 15101321375))) (node (node (lf 1269899) (lf 3473785) (lf 1269899) (lf 1269899)) (node (lf 58826892337187) (lf 864776897878818844) (lf 58826892337187) (lf 58826892337187)) (node (lf 4899512329) (lf 963880278936961096) (lf 4899512329) (lf 4899512329)) (node (lf 13282160193960349040712) (lf 765686708141637640) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 1543675923) (lf 954862086109429812) (lf 1543675923) (lf 1543675923)) (node (lf 11216124826914795126800) (lf 1053936877919043628) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 5302214727) (lf 981902373222563926) (lf 5302214727) (lf 5302214727)) (node (lf 1728691) (lf 6493992585651732906004) (lf 1728691) (lf 1728691))) (node (node (lf 85232590957989897410068490) (lf 963875879145439243) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 16711622839) (lf 1053941276368257076) (lf 16711622839) (lf 16711622839)) (node (lf 65427317907527) (lf 1103463281961631756) (lf 65427317907527) (lf 65427317907527)) (node (lf 3260681) (lf 882796791127900198) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1597603) (lf 3293511) (lf 1597603) (lf 1597603)) (node (lf 12148056227) (lf 128651921014884) (lf 12148056227) (lf 12148056227)) (node (lf 6644359235) (lf 1116994970223247418) (lf 6644359235) (lf 6644359235)) (node (lf 17248821457) (lf 134706147819630) (lf 17248821457) (lf 17248821457))) (node (node (lf 6346382602072256233604) (lf 918820090991050763) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 8633913991695749628042) (lf 8634040082585348653084) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1663051) (lf 7896161338824648720460) (lf 1663051) (lf 1663051)) (node (lf 130857656139946) (lf 1044909887320539144) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 29139004465157) (lf 98965375549492) (lf 29139004465157) (lf 29139004465157)) (node (lf 12550840499) (lf 7379535397975390371892) (lf 12550840499) (lf 12550840499)) (node (lf 101553901283135817486237712) (lf 9150639020528540401750) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 2023607) (lf 828753600967917590) (lf 2023607) (lf 2023607))) (node (node (lf 156132597514252) (lf 1008916276754251848) (lf 156132597514252) (lf 156132597514252)) (node (lf 1414162721943142426) (lf 918834386253217846) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 8120868937) (lf 134702523645972) (lf 8120868937) (lf 8120868937)) (node (lf 3162391) (lf 999903583229689918) (lf 3162391) (lf 3162391)))) (node (node (node (lf 10000375941) (lf 3440987) (lf 10000375941) (lf 10000375941)) (node (lf 15503515811) (lf 1117021359777448042) (lf 15503515811) (lf 15503515811)) (node (lf 117111747289283) (lf 8265105220901695832128) (lf 117111747289283) (lf 117111747289283)) (node (lf 1892455) (lf 1103509466014089296) (lf 1892455) (lf 1892455))) (node (node (lf 1187979) (lf 819749693805658123) (lf 1187979) (lf 1187979)) (node (lf 103915728511117) (lf 810742497637990444) (lf 103915728511117) (lf 103915728511117)) (node (lf 8634004080183119200394) (lf 1008918474234003532) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 62129856897071) (lf 7674512144379207122956) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 99516339626117) (lf 100064618643510) (lf 99516339626117) (lf 99516339626117)) (node (lf 9002857885867424759972) (lf 8043681235024925491252) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1728595) (lf 1053965465221365856) (lf 1728595) (lf 1728595)) (node (lf 17249001711) (lf 7453250302382673575962) (lf 17249001711) (lf 17249001711))) (node (node (lf 1302559) (lf 963886877550231636) (lf 1302559) (lf 1302559)) (node (lf 12953559213) (lf 981884781841825846) (lf 12953559213) (lf 12953559213)) (node (lf 122610245066955) (lf 1103496268250480666) (lf 122610245066955) (lf 122610245066955)) (node (lf 3162407) (lf 8560226106682844512324) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1188959098322862084) (lf 3342697) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 12416589989) (lf 7379517370382741323804) (lf 12416589989) (lf 12416589989)) (node (lf 98531217821735768159698950) (lf 1116998268758032448) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 9076870068535266394278) (lf 8191020976244990836744) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 1140957193) (lf 94564711235595) (lf 1140957193) (lf 1140957193)) (node (lf 7449468967) (lf 918828888695078956) (lf 7449468967) (lf 7449468967)) (node (lf 121509793849541) (lf 981901273710936148) (lf 121509793849541) (lf 121509793849541)) (node (lf 7583965233) (lf 8560054939110678544396) (lf 7583965233) (lf 7583965233))) (node (node (lf 7896026205551422750854) (lf 963872583899070522) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 105015642841255) (lf 963869283015376948) (lf 105015642841255) (lf 105015642841255)) (node (lf 1744981) (lf 1103463281693196296) (lf 1744981) (lf 1744981)) (node (lf 17249018081) (lf 8560081973902582349860) (lf 17249018081) (lf 17249018081))) (node (node (lf 14966841503) (lf 1117009265149542484) (lf 14966841503) (lf 14966841503)) (node (lf 12953575607) (lf 864793390553235514) (lf 12953575607) (lf 12953575607)) (node (lf 14832803997) (lf 134702523793446) (lf 14832803997) (lf 14832803997)) (lf 3391797)))) (node (node (node (node (lf 1138821) (lf 3440961) (lf 1138821) (lf 1138821)) (node (lf 11208532131) (lf 119856096477274) (lf 11208532131) (lf 11208532131)) (node (lf 17248559295) (lf 981886980865081402) (lf 17248559295) (lf 17248559295)) (node (lf 14967038159) (lf 134701986136112) (lf 14967038159) (lf 14967038159))) (node (node (lf 42334217805837) (lf 3219847) (lf 42334217805837) (lf 42334217805837)) (node (lf 90068884532267569981440010) (lf 8265042150715703230492) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 57729796874249) (lf 1008916274405441608) (lf 57729796874249) (lf 57729796874249)) (node (lf 16712016073) (lf 882806691161735176) (lf 16712016073) (lf 16712016073))) (node (node (lf 10403094675) (lf 963869285632622644) (lf 10403094675) (lf 10403094675)) (node (lf 12953460911) (lf 9150620983040286703660) (lf 12953460911) (lf 12953460911)) (node (lf 7449731143) (lf 9150566962934502342742) (lf 7449731143) (lf 7449731143)) (node (lf 2007221) (lf 7453250299084138692628) (lf 2007221) (lf 2007221))) (node (node (lf 120407060603027) (lf 1008911878976176192) (lf 120407060603027) (lf 120407060603027)) (node (lf 1515701) (lf 837769592960401462) (lf 1515701) (lf 1515701)) (node (lf 1108007568553951382) (lf 134702523580428) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3195149) (lf 8560081977201117233194) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1409359877) (lf 3244363) (lf 1409359877) (lf 1409359877)) (node (lf 12148056197) (lf 7517011979) (lf 12148056197) (lf 12148056197)) (node (lf 14161633475) (lf 900825485301841984) (lf 14161633475) (lf 14161633475)) (node (lf 6913024035) (lf 1103492972534120516) (lf 6913024035) (lf 6913024035))) (node (node (lf 139275) (lf 963856091224653852) (lf 139275) (lf 139275)) (node (lf 3288703019) (lf 1008892085149630492) (lf 3288703019) (lf 3288703019)) (node (lf 99740291233317385788735498) (lf 9150539935839179931724) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 925803) (lf 8560226073697495678984) (lf 925803) (lf 925803))) (node (node (lf 10182981059645083369476) (lf 864791188308672523) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 12282388643) (lf 837768493448773684) (lf 12282388643) (lf 12282388643)) (node (lf 123709085573325) (lf 8634085152666482901082) (lf 123709085573325) (lf 123709085573325)) (node (lf 2039929) (lf 936849887629803542) (lf 2039929) (lf 2039929))) (node (node (lf 10537361549) (lf 109960491827272) (lf 10537361549) (lf 10537361549)) (node (lf 105015911276699) (lf 954863183272247350) (lf 105015911276699) (lf 105015911276699)) (node (lf 1549304248956272712) (lf 1103492969312894996) (lf 1549304248956272712) (lf 1549304248956272712)) (node (lf 3293463) (lf 114361557975110) (lf 3293463) (lf 3293463)))) (node (node (node (lf 13221666949) (lf 3211615) (lf 13221666949) (lf 13221666949)) (node (lf 127005875298467) (lf 136348770959472) (lf 127005875298467) (lf 127005875298467)) (node (lf 117111747289221) (lf 9150548936441364922432) (lf 117111747289221) (lf 117111747289221)) (node (lf 57731273252903) (lf 5460866824533992112136) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1695889) (lf 900814492802809900) (lf 1695889) (lf 1695889)) (node (lf 846773498580123788) (lf 7527109346167288709164) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 44535388921925) (lf 1117004865827799116) (lf 44535388921925) (lf 44535388921925)) (node (lf 16040943847) (lf 675616914617319436) (lf 16040943847) (lf 16040943847))) (node (node (lf 7822230220957683957892) (lf 1053942375476805643) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 9002857885867424645268) (lf 9150485879449511854132) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 6107586627) (lf 1053965465624068192) (lf 6107586627) (lf 6107586627)) (node (lf 16577847519) (lf 101165405093914) (lf 16577847519) (lf 16577847519))) (node (node (lf 4228112407) (lf 981901276328181844) (lf 4228112407) (lf 4228112407)) (node (lf 12684992669) (lf 9150593966940080570422) (lf 12684992669) (lf 12684992669)) (node (lf 999920078253867162) (lf 1103478676735262756) (lf 999920078253867162) (lf 999920078253867162)) (lf 3309863))) (node (node (node (lf 1188989885118226438) (lf 3342703) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 15637880997) (lf 819740900799725596) (lf 15637880997) (lf 15637880997)) (node (lf 57729259987013) (lf 918844281857867848) (lf 57729259987013) (lf 57729259987013)) (node (lf 1108016365720846502) (lf 7231799291609604079624) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 5435957257) (lf 94567329038380) (lf 5435957257) (lf 5435957257)) (node (lf 12819243183) (lf 954857686519414828) (lf 12819243183) (lf 12819243183)) (node (lf 121510062301325) (lf 8634085149367948017748) (lf 121510062301325) (lf 121510062301325)) (node (lf 811059) (lf 101164465569804) (lf 811059) (lf 811059))) (node (node (lf 1237129) (lf 102263641899066) (lf 1237129) (lf 1237129)) (node (lf 7010591510958326464662) (lf 981883681524891700) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1098999269653364932) (lf 1103473177297993736) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 3187075) (lf 936838887815823396) (lf 3187075) (lf 3187075))) (node (node (lf 1843359) (lf 117656804687958) (lf 1843359) (lf 1843359)) (node (lf 12819325111) (lf 900822186766958650) (lf 12819325111) (lf 12819325111)) (node (lf 53332690034775) (lf 1103492970520854566) (lf 53332690034775) (lf 53332690034775)) (lf 3359031))))) (node (node (node (node (node (lf 286725) (lf 3391803) (lf 286725) (lf 286725)) (node (lf 12953297041) (lf 117656804786262) (lf 12953297041) (lf 12953297041)) (node (lf 7084410014100092207262) (lf 9150503897146556252218) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 123710025195735) (lf 1103478677137915946) (lf 123710025195735) (lf 123710025195735))) (node (node (lf 1646729) (lf 3473779) (lf 1646729) (lf 1646729)) (node (lf 15637880969) (lf 7527109337371195686940) (lf 15637880969) (lf 15637880969)) (node (lf 7047028807) (lf 954873078876897352) (lf 7047028807) (lf 7047028807)) (node (lf 66528037642343) (lf 828747002958528520) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 14026940557) (lf 819754097556504628) (lf 14026940557) (lf 14026940557)) (node (lf 12819226791) (lf 981879283478380588) (lf 12819226791) (lf 12819226791)) (node (lf 990904631520952460) (lf 116555749556308) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 2007251) (lf 999876089399001100) (lf 2007251) (lf 2007251))) (node (node (lf 1515657) (lf 102263910432826) (lf 1515657) (lf 1515657)) (node (lf 9076653868811560468630) (lf 9150593965840568942644) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1761367) (lf 1103489669972656136) (lf 1761367) (lf 1761367)) (node (lf 3318163) (lf 882806693175001126) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1335431) (lf 3195205) (lf 1335431) (lf 1335431)) (node (lf 12013887651) (lf 123154362925152) (lf 12013887651) (lf 12013887651)) (node (lf 17248559281) (lf 1035930175722520634) (lf 17248559281) (lf 17248559281)) (node (lf 193520556818512) (lf 134702926594110) (lf 193520556818512) (lf 193520556818512))) (node (node (lf 95118293082253) (lf 774704900767711243) (lf 95118293082253) (lf 95118293082253)) (node (lf 129205167038635) (lf 7896161312436369653788) (lf 129205167038635) (lf 129205167038635)) (node (lf 128107132035209) (lf 1053952271081832520) (lf 128107132035209) (lf 128107132035209)) (node (lf 7181262891) (lf 855758700689211400) (lf 7181262891) (lf 7181262891))) (node (node (lf 14161207443) (lf 98965107015732) (lf 14161207443) (lf 14161207443)) (node (lf 864788446912544912) (lf 7084369478396991160372) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14966972619) (lf 9150593984532266614870) (lf 14966972619) (lf 14966972619)) (node (lf 7986798679) (lf 936830091722801172) (lf 7986798679) (lf 7986798679))) (node (node (lf 8043492070650799079562) (lf 105562176880704) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 16711688377) (lf 864791191529979958) (lf 16711688377) (lf 16711688377)) (node (lf 5839167561) (lf 1103509461450686476) (lf 5839167561) (lf 5839167561)) (node (lf 3244303) (lf 855780690921766960) (lf 3244303) (lf 3244303)))) (node (node (node (lf 4630618117) (lf 3424597) (lf 4630618117) (lf 4630618117)) (node (lf 10846928735012479320070) (lf 126452897808486) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 55531042086981) (lf 7896161332227578953792) (lf 55531042086981) (lf 55531042086981)) (node (lf 15772442787) (lf 134705073340486) (lf 15772442787) (lf 15772442787))) (node (node (lf 253963) (lf 85771235917852) (lf 253963) (lf 253963)) (node (lf 103915728511147) (lf 85769423978524) (lf 103915728511147) (lf 103915728511147)) (node (lf 129206375243971) (lf 9150548943038434689100) (lf 129206375243971) (lf 129206375243971)) (node (lf 925773) (lf 6272559594774731063308) (lf 925773) (lf 925773))) (node (node (lf 117110136283283) (lf 954863185621057590) (lf 117110136283283) (lf 117110136283283)) (node (lf 1482805) (lf 7822284277342989189172) (lf 1482805) (lf 1482805)) (node (lf 123709085524113) (lf 119854284439642) (lf 123709085524113) (lf 123709085524113)) (node (lf 2105589) (lf 936831191234428950) (lf 2105589) (lf 2105589))) (node (node (lf 121506572230797) (lf 112159246549068) (lf 121506572230797) (lf 121506572230797)) (node (lf 846779546229620890) (lf 963870382527004726) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 1558297154224275482) (lf 1103478675795738646) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3375389) (lf 1071971072872398928) (lf 3375389) (lf 3375389)))) (node (node (node (lf 188423) (lf 3514795) (lf 188423) (lf 188423)) (node (lf 15637733541) (lf 7527082315773431414812) (lf 15637733541) (lf 15637733541)) (node (lf 954875284410613892) (lf 1008911876358930496) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 108203214782563847118798886) (lf 6051198663690790535176) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 1433735) (lf 954857688331354156) (lf 1433735) (lf 1433735)) (node (lf 3288719399) (lf 864785693971841068) (lf 3288719399) (lf 3288719399)) (node (lf 5167996941) (lf 1117004865827897420) (lf 5167996941) (lf 5167996941)) (node (lf 16040911023) (lf 7010501415318493364236) (lf 16040911023) (lf 16040911023))) (node (node (lf 10256777044239291965446) (lf 864793387331960843) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 11437512784544503578662) (lf 7896161325630509187124) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 14295916691) (lf 128650377511012) (lf 14295916691) (lf 14295916691)) (node (lf 140753999085758) (lf 882790194058133530) (lf 140753999085758) (lf 140753999085758))) (node (node (lf 1564831) (lf 116557293060180) (lf 1564831) (lf 1564831)) (node (lf 35738356244511) (lf 1035927977370370102) (lf 35738356244511) (lf 35738356244511)) (node (lf 14832853205) (lf 1103492970386636836) (lf 14832853205) (lf 14832853205)) (lf 3309867)))) (node (node (node (node (lf 286731) (lf 3162431) (lf 286731) (lf 286731)) (node (lf 1843393) (lf 1008926172627337306) (lf 1843393) (lf 1843393)) (node (lf 21475369022) (lf 954865383100809274) (lf 21475369022) (lf 21475369022)) (node (lf 15101321431) (lf 1103496269324222506) (lf 15101321431) (lf 15101321431))) (node (node (lf 352267) (lf 3408249) (lf 352267) (lf 352267)) (node (lf 1044936280432230536) (lf 7379562406379015110684) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 57729796874309) (lf 8265105225299742343240) (lf 57729796874309) (lf 57729796874309)) (node (lf 62129454227529) (lf 828753600028393480) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 1712273) (lf 900818890580885556) (lf 1712273) (lf 1712273)) (node (lf 62126769446957) (lf 1008900882047959084) (lf 62126769446957) (lf 62126769446957)) (node (lf 5436465223) (lf 1053958868554301524) (lf 5436465223) (lf 5436465223)) (node (lf 2023603) (lf 828747003763834900) (lf 2023603) (lf 2023603))) (node (node (lf 50031738724379) (lf 954868679756480523) (lf 50031738724379) (lf 50031738724379)) (node (lf 12953526455) (lf 1116991671688265780) (lf 12953526455) (lf 12953526455)) (node (lf 7986667591) (lf 1103503963624030216) (lf 7986667591) (lf 7986667591)) (node (lf 3178761) (lf 999900283486847014) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1597579) (lf 3211591) (lf 1597579) (lf 1597579)) (node (lf 55528894341157) (lf 126452897726564) (lf 55528894341157) (lf 55528894341157)) (node (lf 5033730115) (lf 1035930176393625658) (lf 5033730115) (lf 5033730115)) (node (lf 15101321425) (lf 134704134553680) (lf 15101321425) (lf 15101321425))) (node (node (lf 112710479093893) (lf 837755301926486044) (lf 112710479093893) (lf 112710479093893)) (node (lf 6862972516324592599178) (lf 9150539909450900865052) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 127556839309448) (lf 9150620998433449492552) (lf 127556839309448) (lf 127556839309448)) (node (lf 131407411765419) (lf 909801896486158344) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 1220629) (lf 98963563118599) (lf 1220629) (lf 1220629)) (node (lf 3557187619) (lf 819754095744565300) (lf 3557187619) (lf 3557187619)) (node (lf 62127843418185) (lf 1117010363385938006) (lf 62127843418185) (lf 62127843418185)) (node (lf 16712130775) (lf 7010456384819777716246) (lf 16712130775) (lf 16712130775))) (node (node (lf 1286173) (lf 954873077803057159) (lf 1286173) (lf 1286173)) (node (lf 34638576050203) (lf 900819987743703094) (lf 34638576050203) (lf 34638576050203)) (node (lf 8120885321) (lf 1103473178103300116) (lf 8120885321) (lf 8120885321)) (node (lf 3178773) (lf 104465953243198) (lf 3178773) (lf 3178773)))) (node (node (node (lf 9463472261) (lf 3342681) (lf 9463472261) (lf 9463472261)) (node (lf 88859811120685952352403462) (lf 128651921064042) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 97926681115941660810297348) (lf 8634031095177303195712) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 57731139018789) (lf 1103503968053215306) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 647199) (lf 1116978478823964700) (lf 647199) (lf 647199)) (node (lf 103915460059277) (lf 1116978477548830748) (lf 103915460059277) (lf 103915460059277)) (node (lf 129207314800843) (lf 981896876469731404) (lf 129207314800843) (lf 129207314800843)) (node (lf 630829) (lf 7231790286609372577804) (lf 630829) (lf 630829))) (node (node (lf 12147925125) (lf 981884780365135883) (lf 12147925125) (lf 12147925125)) (node (lf 1387137825643986964) (lf 9150449850652492824628) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1008921229322190992) (lf 1053962167089184858) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 2007229) (lf 7453223280784909303834) (lf 2007229) (lf 2007229))) (node (node (lf 14832345229) (lf 112159515082828) (lf 14832345229) (lf 14832345229)) (node (lf 12685107373) (lf 981884781036519478) (lf 12685107373) (lf 12685107373)) (node (lf 122610379350219) (lf 1103509462121775126) (lf 122610379350219) (lf 122610379350219)) (node (lf 3522845) (lf 936856480001867844) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1237127) (lf 3457383) (lf 1237127) (lf 1237127)) (node (lf 12416508041) (lf 810733702350274588) (lf 12416508041) (lf 12416508041)) (node (lf 98531217785703672605851654) (lf 1035933474257403968) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 131407143526567) (lf 7231790284410349322248) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 1695919) (lf 981879282806915083) (lf 1695919) (lf 1695919)) (node (lf 4228243499) (lf 9150485875051465343020) (lf 4228243499) (lf 4228243499)) (node (lf 114912724082885) (lf 963886876006727764) (lf 114912724082885) (lf 114912724082885)) (node (lf 62129856716849) (lf 828753600296828940) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 12282224791) (lf 954865384644313146) (lf 12282224791) (lf 12282224791)) (node (lf 105015777091751) (lf 954862084565925940) (lf 105015777091751) (lf 105015777091751)) (node (lf 14698569923) (lf 1117019159479058534) (lf 14698569923) (lf 14698569923)) (node (lf 2105593) (lf 7453250307880231714852) (lf 2105593) (lf 2105593))) (node (node (lf 14966579355) (lf 116557293158484) (lf 14966579355) (lf 14966579355)) (node (lf 11732412989545260630046) (lf 7527136375461634375738) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 15101305037) (lf 1103512761596231716) (lf 15101305037) (lf 15101305037)) (lf 3309873)))) (node (node (node (node (lf 548899) (lf 3350935) (lf 548899) (lf 548899)) (node (lf 2617548835) (lf 1035947770391609434) (lf 2617548835) (lf 2617548835)) (node (lf 106115691389105) (lf 963872582355566650) (lf 106115691389105) (lf 106115691389105)) (node (lf 14967070935) (lf 134702523875376) (lf 14967070935) (lf 14967070935))) (node (node (lf 1400971) (lf 3506553) (lf 1400971) (lf 1400971)) (node (lf 58827831877675) (lf 9150449837458353291292) (lf 58827831877675) (lf 58827831877675)) (node (lf 57729259970569) (lf 9150548940839411433544) (lf 57729259970569) (lf 57729259970569)) (node (lf 13282196226605860044872) (lf 828759097586614280) (lf 13282196226605860044872) (lf 13282196226605860044872))) (node (node (lf 1812111379) (lf 954862082686615563) (lf 1812111379) (lf 1812111379)) (node (lf 11216124835161333678096) (lf 94565517000748) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 6375989323) (lf 8486484176279750525014) (lf 6375989323) (lf 6375989323)) (node (lf 1108019663920054450) (lf 828753600833699860) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 102815008792731) (lf 981890277923356683) (lf 102815008792731) (lf 102815008792731)) (node (lf 16711622839) (lf 9150639001836842729524) (lf 16711622839) (lf 16711622839)) (node (lf 52232641372183) (lf 1103472078054785036) (lf 52232641372183) (lf 52232641372183)) (node (lf 3293449) (lf 936839987327451174) (lf 3293449) (lf 3293449)))) (node (node (node (lf 7158066364012550996100) (lf 3342663) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 99517413499043) (lf 128649974808587) (lf 99517413499043) (lf 99517413499043)) (node (lf 13624713411) (lf 7822320312737077985344) (lf 13624713411) (lf 13624713411)) (node (lf 1153045214564942032) (lf 134702925660222) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 7526974222789667537028) (lf 918820095219302428) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1417261) (lf 963856089681149980) (lf 1417261) (lf 1417261)) (node (lf 58829979623499) (lf 8265096220299510841420) (lf 58829979623499) (lf 58829979623499)) (node (lf 130857655943338) (lf 1071931485487415304) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 46732801187861) (lf 1116991672695062580) (lf 46732801187861) (lf 46732801187861)) (node (lf 12148170915) (lf 7527109350565335220276) (lf 12148170915) (lf 12148170915)) (node (lf 101553901350691461298454544) (lf 1117010363386036310) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 16577781975) (lf 792716002487304214) (lf 16577781975) (lf 16577781975))) (node (node (lf 1279038238836817932) (lf 109960223293512) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 105016045559979) (lf 918834387058524214) (lf 105016045559979) (lf 105016045559979)) (node (lf 8120967241) (lf 1103486372243030036) (lf 8120967241) (lf 8120967241)) (node (lf 3211543) (lf 107764488126532) (lf 3211543) (lf 3211543)))) (node (node (node (lf 11074117765) (lf 3490139) (lf 11074117765) (lf 11074117765)) (node (lf 12282355879) (lf 136347495825415) (lf 12282355879) (lf 12282355879)) (node (lf 117111747322053) (lf 963875880085143616) (lf 117111747322053) (lf 117111747322053)) (node (lf 57731273482279) (lf 1103512764549021776) (lf 57731273482279) (lf 57731273482279))) (node (node (lf 1187975) (lf 819749699509993516) (lf 1187975) (lf 1187975)) (node (lf 103915460010125) (lf 810742498443296812) (lf 103915460010125) (lf 103915460010125)) (node (lf 8634058124478226456714) (lf 1035940071327170636) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 110620845065368920025317422) (lf 8191020978444014092300) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 117108525670533) (lf 100062269456395) (lf 117108525670533) (lf 117108525670533)) (node (lf 9002857885867424759956) (lf 8265042163909842763828) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 5839167571) (lf 123152819322976) (lf 5839167571) (lf 5839167571)) (node (lf 17248936159) (lf 828759098794573850) (lf 17248936159) (lf 17248936159))) (node (node (lf 2080595991) (lf 963886877818667092) (lf 2080595991) (lf 2080595991)) (node (lf 12953559197) (lf 1008906378800791606) (lf 12953559197) (lf 12953559197)) (node (lf 122610245066907) (lf 1103509462390210586) (lf 122610245066907) (lf 122610245066907)) (node (lf 3211559) (lf 1044946171204288582) (lf 3211559) (lf 3211559)))) (node (node (node (lf 9740205138888510980100) (lf 3162479) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 11879620745) (lf 7527091322972686172188) (lf 11879620745) (lf 11879620745)) (node (lf 1646665) (lf 1035933474928508992) (lf 1646665) (lf 1646665)) (node (lf 1071984270166999206) (lf 8559955857719852957704) (lf 1071984270166999206) (lf 1071984270166999206))) (node (node (lf 3288473613) (lf 94567328940076) (lf 3288473613) (lf 3288473613)) (node (lf 7449600047) (lf 918828889500385324) (lf 7449600047) (lf 7449600047)) (node (lf 112713566560397) (lf 981901274516242516) (lf 112713566560397) (lf 112713566560397)) (node (lf 62129454063665) (lf 792710504929165324) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1237141) (lf 963872580610506763) (lf 1237141) (lf 1237141)) (node (lf 105015642742935) (lf 963869283820683316) (lf 105015642742935) (lf 105015642742935)) (node (lf 5704933397) (lf 1103464381204840456) (lf 5704933397) (lf 5704933397)) (node (lf 17249018049) (lf 855785095276511268) (lf 17249018049) (lf 17249018049))) (node (node (lf 1302685) (lf 981902375571374166) (lf 1302685) (lf 1302685)) (node (lf 12953575599) (lf 9150449853951027707962) (lf 12953575599) (lf 12953575599)) (node (lf 14832738461) (lf 1103486373450989606) (lf 14832738461) (lf 14832738461)) (lf 3424565)))) (node (node (node (node (lf 1204357) (lf 3506497) (lf 1204357) (lf 1204357)) (node (lf 11476967587) (lf 1117012563415990362) (lf 11476967587) (lf 11476967587)) (node (lf 12953559225) (lf 9150566947541339553850) (lf 12953559225) (lf 12953559225)) (node (lf 14967038111) (lf 1103492971191943216) (lf 14967038111) (lf 14967038111))) (node (node (lf 80999653353768227677749252) (lf 3416479) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 102816082665643) (lf 900805694092541980) (lf 102816082665643) (lf 102816082665643)) (node (lf 7047028745) (lf 8634085142770878251080) (lf 7047028745) (lf 7047028745)) (node (lf 136355080093896) (lf 101164197134344) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 12013707411) (lf 981883683873701940) (lf 12013707411) (lf 12013707411)) (node (lf 12953460909) (lf 1053936878321745964) (lf 12953460909) (lf 12953460909)) (node (lf 7449862223) (lf 1008923970986836054) (lf 7449862223) (lf 7449862223)) (node (lf 2023543) (lf 792714902975676436) (lf 2023543) (lf 2023543))) (node (node (lf 120409073885339) (lf 105562176782400) (lf 120409073885339) (lf 120409073885339)) (node (lf 16711622837) (lf 837769593765707830) (lf 16711622837) (lf 16711622837)) (node (lf 135254360342678) (lf 1103489670241091596) (lf 135254360342678) (lf 135254360342678)) (node (lf 3244301) (lf 855785095679164458) (lf 3244301) (lf 3244301)))) (node (node (node (lf 2483101701) (lf 3178833) (lf 2483101701) (lf 2483101701)) (node (lf 99517413499013) (lf 9329049700) (lf 99517413499013) (lf 99517413499013)) (node (lf 15235375299) (lf 900825486107148352) (lf 15235375299) (lf 15235375299)) (node (lf 15772475619) (lf 1103503967650562116) (lf 15772475619) (lf 15772475619))) (node (node (lf 139271) (lf 963856091493089308) (lf 139271) (lf 139271)) (node (lf 24741897609229) (lf 1008892085954936860) (lf 24741897609229) (lf 24741897609229)) (node (lf 113813212455107) (lf 8265105227498765598796) (lf 113813212455107) (lf 113813212455107)) (node (lf 876645) (lf 5534689831825006821388) (lf 876645) (lf 876645))) (node (node (lf 12147925139) (lf 864791193341919286) (lf 12147925139) (lf 12147925139)) (node (lf 12282388627) (lf 837768494254080052) (lf 12282388627) (lf 12282388627)) (node (lf 123709085573321) (lf 1008926170815397978) (lf 123709085573321) (lf 123709085573321)) (node (lf 206716307161192) (lf 999900282413105174) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 12684861595) (lf 1117002667811340360) (lf 12684861595) (lf 12684861595)) (node (lf 105015911211163) (lf 8486457137089800208438) (lf 105015911211163) (lf 105015911211163)) (node (lf 1549304248956256328) (lf 1103496267847827476) (lf 1549304248956256328) (lf 1549304248956256328)) (node (lf 3326231) (lf 122058139484230) (lf 3326231) (lf 3326231)))) (node (node (node (lf 13221798021) (lf 3318163) (lf 13221798021) (lf 13221798021)) (node (lf 8486322024707295297670) (lf 7822194192156302082076) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 954875284611965122) (lf 8265123235300205346880) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 56631493189671) (lf 828739306377019400) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 1302667) (lf 918828887084204043) (lf 1302667) (lf 1302667)) (node (lf 846771849111306380) (lf 837764095402262572) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 5436448843) (lf 1035940071998275660) (lf 5436448843) (lf 5436448843)) (node (lf 131407411994831) (lf 6051225687487578062860) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 1237015) (lf 100064618741814) (lf 1237015) (lf 1237015)) (node (lf 1499191) (lf 8043699249423435006004) (lf 1499191) (lf 1499191)) (node (lf 6107586579) (lf 1117015860944175200) (lf 6107586579) (lf 6107586579)) (node (lf 16577847487) (lf 909828290133966874) (lf 16577847487) (lf 16577847487))) (node (node (lf 6375596055) (lf 1008922871206674439) (lf 6375596055) (lf 6375596055)) (node (lf 7084401006900703232156) (lf 1035927976699265078) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 999920078253801626) (lf 134702523777060) (lf 999920078253801626) (lf 999920078253801626)) (lf 3326247))) (node (node (node (lf 1122437) (lf 3482023) (lf 1122437) (lf 1122437)) (node (lf 15637717129) (lf 819740901605031964) (lf 15637717129) (lf 15637717129)) (node (lf 40136939708425) (lf 918844282663174216) (lf 40136939708425) (lf 40136939708425)) (node (lf 1908841) (lf 675614715594063880) (lf 1908841) (lf 1908841))) (node (node (lf 5436219409) (lf 1116987274648551468) (lf 5436219409) (lf 5436219409)) (node (lf 16040468655) (lf 9150539918246993887276) (lf 16040468655) (lf 16040468655)) (node (lf 121509793800333) (lf 1008922872280514644) (lf 121509793800333) (lf 121509793800333)) (node (lf 679987) (lf 909828289194442764) (lf 679987) (lf 679987))) (node (node (lf 1515671) (lf 102261292744715) (lf 1515671) (lf 1515671)) (node (lf 9076653869361651925158) (lf 981883682330198068) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1098999269653364884) (lf 1103475376321282056) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 3195139) (lf 828755801064947750) (lf 3195139) (lf 3195139))) (node (node (lf 15101075615) (lf 117654455762955) (lf 15101075615) (lf 15101075615)) (node (lf 12819325103) (lf 900822187572265018) (lf 12819325103) (lf 12819325103)) (node (lf 53332690034767) (lf 1103496269055787046) (lf 53332690034767) (lf 53332690034767)) (lf 3408183))))))
set_option maxRecDepth 524288 in
private def p32422 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2de04980b6816b024c05a40bb812602ea2c2c71b0b09160638d85808afb1c6c2be45838e36160a1abc71d06ad0d7638e835c86ab1c741aa47438e321d0a7f4c0951fd1069e04a81a6834b02540d241ab812a06aa80dc71d20353f860388fe0a2471dc43a951218616431a3c9c645006d0c5e3c9888b0fda0c4c3648316a17703ec85d511f8e5e1d0286bc1d900d20d8c86b500f8c5e403a03ac06500e920463dc8810a23b043c2a6481390be204a3e0c89b0f81446e04580f70582011404f51198066119a88bc09503de442288ac11d006d444e0f280f0a22300d4233510f82d604b2886c1710b3d442e857824980d20922884c111220f148c078509ba136028a882c31d01e1440e3778534a203023c86150ff905a1e3a87ec7c3105d43ee1c9837ea1cb1144256509d88624392069d09d01a542061769080a13f136c2a7483b905e20c644e883a8f4f025c17c80f089af026426b47a381a6427c0b1407981a61e8c3d3889b11161e3c418807908d9136604c84d8a1f301c417d80f0a1ef12442994079801201e287ac3630fb943ce1b190c2a1e300ec05150efa18a1f92876c0fb0a2a4382874c50d00ca10c487450eb80ca43a6242846ea1cf20fc29a47ad8f5a034a872c6a90979438e8628840a1c3122c3c1c0650f05437e3d180d2a107420c1244883913e220c380508d80ca4232854d0c50fd901f6032807ca11b00fc03a47dd80ca42a442f87dd048e004c003908ca15301943cb87bd2151427684e824ca1bb1ee43e247e790be1f9a847c097211d20a64458828906f205c41b509ba136034a3d2c7a501a5436e03280f5013e01dc86cd0c50f3d435e08c816085330ebc14c50d58ab617f42e350d3811e0a62403c89f100d434642188170f4142de049810505a642da83ec8911039416e069907d00ed214e44f8852900b416c4024891912622423d5c7ab01a5211644f8844a19f0cb41a650cd881a1e363c68804a19709841bf506ba0d60d2a864c32d0695426608190988f631ec444e8790a18f1494078478782021e1a83dc0d901be41ea860c32d21811f8644d87e08fb3222c3ec50c591161e4a85dc0692175430e03380d3213e05a2860c34b20a60eca85fc8a1100942f61a590a5a0d61cfa3f1c7e3214a0c5285dc03d00e942e6196906da0da1cfa3cec89d0f3941fe83f8314a16f015c05a50b5913a1f8a84ed09d0fb142b603490aca1371e8c44d879a8fab03dc16083148f0f024c02780b48efb1f543ee877d0f0e1e3c41a909aa1671e9c069478381a61e8c3d3877d0f061e3c418909ba13601e2858c88b106142be3ee885f106942b610d8248a15710c42cb8474a15301d40028160a14f1e74852c89d0fd5428e04c90a18a4203c23d4c7a901a51ee644587b8a13f1ee484ec88b0f4d1ea63d4901d02c11fbe3c387eea137002423750998126072483d47b591361ed284bc075212b034c83ed07d0f1d422684487d4a127075c0b0509191361f523e1c89d0f85423e10f82b4905b226c41641a9812a06a23ddc7bb10f61f6a846c16100ea422e3da908991361e3a843c89d0f61406604c9018a10b1e1c3ee50838fba034c3c387aa835b02540d650818436091a0d6c123035941fe06987e920fb226c3d1507b80aa02d283cc6bd164541de04a81aca0eb1cec1c88173067a0e02401c71b08ae17cc2be478b8f16200a829d053100941ce38d8742a0e305cc1c1506f831e06ca836c34d20d7223c3fac89f0fe9419e38e9066a0d30c34206506786660d5a832c12f0699418e37f834ca0c3088401b478d8f1a206282fc81f081d41762ac85c6a0b71e3440c840ea0b3103c1b4905790321ff645087fca0ab156c2e350518e3615842fa814d0afd1fde1e690508f131fdc20787891039414e45087f2a0a30e74825504f86560d32826c0870961412e38d833502a60d5a824c5e90ea522164428700908f224c423485190a222843e350478e5a1d9a822c8a110a1410e42888a1111941063c4880106d140fe3e5903d91261fda81dc229060a0ac281cc303055d157e18082b08aa715642af844b0032209444d877a8a93152406e8552a06f0f0c1e38097043e0c0c15842cb843e0b2c157503587e60f0a819c71d07320f4c1aa5031a062338681986810d1a3382819cce70d06337a818ccdd19b61a1c66b4c079802301c3468c04a05f001c00082e704920c54816c7d511361fa2815c3cf078d1d163968744901f226c40750298ee6409e1ea8752a04b12642408eb4a0474034111859ea043002400280010a1e12042c8846d02c6407e419901d90f61eea80dc3cd066a0d52111c7332019088611082230e2d406629384d8a02f2c8c1e78c34a02b14ac0784573824215ca809c5ef0a09404638587110b39403e291900d83d2188242dc89b10b5402e2f78508a013035c072821297ef2ba41e78bf6a00f1c643968742a00b18bc801c5230aa1400607582129fff10842d0c10d064d166e2d0870d0b3518b631a86330ea518a631686290ea53ff604c843709de14842694ffb8e0e3fe62fb8ff787ba1d4a7fac70707ae3fce2fb87529fe30894157486b913e21aa7f7c7070bde1d4a7f6c7150e1a0e4c12d83829fd714fc2a380f09fd304ac0d34fe79fce33fc2d48d249fcf16b42d98cee9fcb15942b380369fc70cc41f183b09fc30894180825e9fbf17f47eec55b0b89) (ReplayFast.packedGroup 6 0x152c0d79168a26f012c89b522d812e0c0c07847b1892a15e43d88076a457045408c8ec08f631ec409d52298c56073c10952278efe1e423d1c0670f45437608a81b103ae064486e8162a44b017c01b52238ee21d92910c32307aa02ac16e521f85ca086415c829aa43b147432c846ea43707ac0918174a4330ccc1ed8356a42f07b41df8303080d48561df9038a427041405c5211a07a2072907c14b06ad483611c8354a417054c1cd8356a4131ddc3a952078bda1d4a902c5ed0af9480e2b485dca40304740d251ff8ac6200a8fec5630af947ee083854e88d302cc170445f88be008c23451f9820e02e28fbc05909ee10dc23051f58bce158c2bf51f3866a0f1a8f8c5630b0547be1cd835ca3db1cec2d151eb8ac216028f4c5610afd479e1998358a3cb202481e90cea3c71cec0b98380a3c30a9c81551df8bd213242ed51dd8e7605cc2ce4a49833e1772259c087096528c65248a30a3b7158c2ed51d9879e1d4a8ebd07d081d07e610481f901e147560a6857ea3a70c2c37451d1826e06da8e7c3e1081d473626487050d65472e85f87c6a3930a9c35a4a498d8a29228e3c2a70781471619683b4a387087c15851c1863e10a28dfc5290dd146f62ac85caa37701a441a90b1210a42cc0078248a373024c08180f0a36f1d442804f658bd21782440c66710de22027a1c059016d3cc626b84d9086e402a797cf2f03ae3d0a797cf311e5e077c7b24f3183ba07640f08f30a2cb043c8b24f4383b607647a151b58f3a20ba8d9c431091646a2883c1e9021e441a8d8c0670b2e221c80f8168a35f010407d849700ed46b631f86b2a357010423f91a988de469e87f80769f53122424a8fa8a34b013c05b51a3812a184c30580f1004a069a8d0c5690bb5467e0f58123034946762eb8fe8a3371bac32c86d6a33304a419a81a4a32f07741b18160a32b15a42f286070bb5464e08e81e3037606928c8c1a5035204ac2ed47e3857208643f1518f839a1d4a8c6c03f00ed1e4e3238792a31714dc3638532a31317d43a951878c1e18da8c2c3db06a9435e1b190d70f76091a213c363022a42043dd81608843109c2108752a30715842be51818b1a058a8bfc5590b8945f610b908d2112091a8bdc33306a945e603781f101e145de39987710c1e1da28bac03b092213a48b9c07722e34364050516f80be119a8b6c6e10ec945ae20b8406a22701bc889516989b602828a2c0f52289459e17890b2a2cb18bc10951638ee61d9a8b0c5f30ea5457e1d782ef0f821f848ae8013053945761d781d90321456e17e81f5221140560fa90148fa7086414d87d30461456631f86b8a2af15844015155885a11b2890c1f100de44828a9c43b08c9405618590148e03156438051518f82064a8a7c32d0761453686490530761452e27480a0a2930d7c20351478be615fa8a2c03b00e9450e80984608033058c80e8018a283040c1c2513f9016215c2e242d785ae1d4a0e8c10703a213f405b513d893601f289dc49f00f944e60b187b50f5d439e2cb8168901b219c8734701901a1c0289bc579027543de87b8406a26b1ae43238240a267086c84887e1048e0a741af91318756101a897c221048144b603b912ba1124202894d0c500ed42ae07d849b2155449e3c287f2a24b1cb43a0511f880e1ccc87bc30b0ec91f8e17287e3053543c602b810305ae073405a50ef8756102420350eda18a01f23c5c3670f161c02875d0ef00ed10ee21d84390e2d437e0ed8866a1b701d48459092a1571bbc2898534a13b1dbc803509b8ee21ccc3078764a1071ff43f95025a18a01d23e9c7d30fc9228615b8240870b18b42a8437d86fa1c3c1c2489fa15e11ba44ec08b2135226e034908281a701a406945538aba154a449c09121d91df6035877c8533023c14c488b81fa43da444c0912139221e28b90aa910b022c86d47458e321d1243fc50f21d521f604590f090f7126c812407b80ca01ea03bc06500ed06460468190848f01a412340a38116028a052c08b01490a6e047829a832702340c94195811a0652238c06b08e111be035846e813f022c04f44bb812212ea236c06b08d911d6035847488e701ac239424b80d2092a127c069049d0936034824c82d3019c0b4416380ce058a0b2c06702c9059e033816682c3019c0b044b9812212e2050c08b01410a76047829c897b024425e48778e32447a43ac8931109200644988008f93227c3e4478191161e02438c88b10e11f4e44587d28f67222c3d948679136437a3bdc89b0ef520e644d88769047226c41c482190462082406c82310191fee41187fa8f9f208c3e7486590ce219242bc86710ad1f3643387cc90df21fc437478591421e12436c8a110d9205e40b887c90e7205c43a4861902e2182427c817109d210e40b88429057205c415485f90be21ca426c87b10991dfe44e877e904f227441347d1913a1f42380c8890e01220644387008f0b220438040198f0a00623c0c78100311dfe3bf80188ef71dec00c508180d24202849c11900ce424a839c72f20e5412e1e6904aa077025c81d455f812e157a81cc09720710b2e04b82caa00b043c80244d38132134a05cc09301710d6638e835886b71c741ad44d58132135212fc07104bd0ad604b82b4855f025c15742b1812e0ac27f8c0971fe10ace04b82b28e831c643a0457f8e3615fa0bac06f02e9)) (q (ReplayFast.packedGroup 6 0x282450380f10152305a7cfca09140e1dc438f87650dca3e7a89fd1ad0d6a12d4149913f076102a669986c1198a02a41d9926da4da202a937c7230e3e1c846988a09140e1dc43b487670c2a184c3738f9f8dba03c469986c1198a151469985c10d862c140558f31202502a62a285c1031e2adc0548f311f3d49b642b85c6a433171c8d9c851036945661e58752a2331cc43b250958ac21cec38b50278ef2409a841c38d243122be39a83f5115d41662b1862f0bba464c8fa504183ce48b27d8c3dd01660b727cfc5ef0a8a02a42824f5f803e44627adc099012e45627a9ce8f1f0e11fc7c44f219efe3e2c3548f929e1f22cc0498097063e08e416d4a2984720d7246ec5fb0c4d22ce46e877711662402510c3d306a9267604c80950bd6177a3bbc7770746401a4ccc0e301aa02640498f9e927f158430787330b3923c604c8093005e007451448ed8bee1412473c6cf1331237649f88dd11ce16cc10788f091c317944ce48dd841e23c446e85ad11da28842b0880311c128e651088e09453141c282854108c9288636588f693bb1cdc2cf49ad8bda47a24cec099012a182c2ef49998d9a27224a4c099012a179c4a449918e361d4a424c7fb1091254e049809705b925262b185e087d3024c04b82de857b0fa415e48af8ee61da215ec949057a254c457802b01be05d4070840702fe49c44678095118628840c78f5a91470f644514949857a22bc01580df02ea0fa44a489658ede25461d48742929325941f189ac87d31dcc06f802b02ea0af41f48a5d124a1b24480492587aa024c04b88ba91671b2452e43e9874e1d0a15ec3e9057a22cc06f802b02ea0f848bb8925127f1b243668a3e924b23f447885b31292239a46ec8f10b6e2372491c03b11af14548d948b387d20af41f0895301be00ac0ba917701aa084c454c09701261d4445d42bd87d2254c15e88b30ea2024c04b88d7117622a246bc6cd118d22ce1f488af0056037c0ba815f116604bc46188d7124a248c4a84925924a24fc4a4c5f3120d24fe8418948924b04bc4b08a2913ba24d40a985b313e1235e46185ed0bde241c4b08a1d0662063c1d9880b0f9a215c0db890711ae2872483c6c70d8a272246bc9f1139e139c8de48c38132025493748b387d20af4459841b07461d4407080990126007404b802d05ba230c0be86b90c7e1c4c12f8357226a0a22461c8c314a61b2447c48c38d7a1b0c47e48bb863e0b72459c17702fe024c04a8f2086d30da436286bf14a50da651c86bd147d0af61f488af057a0da449f48a384720b7a1b4c7510126025c7d888d705ba0b7c186822d081a206c3fa90c90472241a15ec3e90ea2254c457815f0126025c1988725114622cc1b487ff1002201c40e8fe3081a0c3415e82dd1151228e06f8953115e00ac0ba80d5013222ec4519195042522ee392833102be41621f4c0df005605d4507817723d20fa4451820f1339228e457895102be26044cc43eb900e1ffa1f4c0df005605d40bb91e9115e03841f4840707d645dc4a443eb8056037c0ba815f130245dc4c843e9841e037c015817502ee47a44a988af129200ac06f817523d205fc45d818f07d2249404a80971ea6024c77183d306ba1c7411c88f1057610847ab43e98e4a0cc40c7815f20820254015817d02fe037c0ba91e90132024c04483e907d616cc2db88a31d0e3d7c7718f0f1eba00f407a80770a2a425245dc8bb1185249604a88c313ca24940c781371e1d420e392833120b3063c820c3b320822022491c9dd1246054c4ce4fb18d9a25627cfc5510a093dde015801d0e3a1c6c0ae4a0f813202542b485e0917716cc45d4973807601dc86c887c92a722bc01580df02ea057c4a9897293bb1c94198834d21060da24cec9dd0b66283a4a9c2031eed25264a485b312a526464c885b313393dde8288f77130226442d9820513393dde82889490b6608144a949818e4a0cc44bdc3e320b125ce01580df02fe22bc0ba80e112e61d2c1ee83d707b6101c04c8093003a025c3a18965135a24041f18f9f1df60a5c15f8a55226a3dda4b9c02b01be05d445780e10132024c04a820302ee05fc20381d30e9217dc3a189d312ca26b41f18efb09ce3ec2457c1770056037c4c088af02ea41444b9817f040a25ec939874b24d949ce049809503a61d24936c5b313161d0e39787429303037c015817524e649b493a898b041e05dc4bd85b70b66260293ac72f0eee1d0a939c3a324d926064b9896923d6115c4b6c96d0d962602938c72f0ede1d0a937c5690c2e178a936c1af01be00ac0ba80e1080e03548bb82129e433d6c77d81b11e4149ae39987688453016405c4227844e08a438b5269811e0b943d551f9a3f20f7405b52678a2a10c423a883b09794996088854ea4c71464218866308e9498608c87a28a2f024428b8866a4bf0bcc0f090b2a4bb053c1ae525b83da0efc0d25259821a495e0f380f0a4ab0434929c1e901e1494617c82c5043e0aba927cfa51f5e49360f382fd0836101a925c6910d1a32b2924c6870d161a0c65452478ee218da922c06f0b3529262b48a48a48748b40788095078d49062f89122a47f469c236523d821e040c76a523b8a1e12148d38472a4730ae48695237807648d627080a0a4671dd43a9419183ae04640c85025a04a1e7a918d0d9013d48be00f8240a2d303d401d91650c5e) (ReplayFast.packedGroup 6 0x11dc07480d70aa20c441688e7501ce0394038806f00da12247918fa51e763e2471580fb03be0b9c3ee90f505120d7c7d7820f080e18b41e791ac86230b4473a85fb248a11dc07480d700e201bc03687791d2e3a7c7478e7b0a36162c23d82e703be3a74968854d140e13ec72f84db114a018c1078993061e0c4444e80050f451de60c287789ccb121c2498ea88ef30b4473a85fb248a11dc07480d700e201bc03680631cd639c47368d751cca39a428d81df0b2e0b9c243847b1cee39bc3bc89930a9a281c26d84fb06220c3c72e889d04fa0114733477981d2035c2a88779083e1d4a168c06d05a23a8c7388e6d090e0a0c73b4ea385a21224791849f05063caa739ce7309123c9a739c06d1ce639c2168ce7525ea0b4475192ec85a30c34073807100de41640c28fff058e0f3c16882d52326122479d8f891ef23e8477e8f5d007e085c17680f521b6435c1af924ea0b306142fd924508ee03a407380d700de01b4012801b1d3e39ec2cb855103963ffc45e83d9079e057482c919312ea27dc0c78e86a5eb11dc07480d700da061497692f51b060e1297ad2ed08ee03a406b8551091238ac31652eda5da122424d8fbca5e7125424f8fd2a5e3125471d4ea3861a01b4141887b1d464bc47584ea3890e122475e4e759d46122473a52b78436226a8d6c01b004e0d4c1204e759cea3a8c8d6849b030a3ef2856c2ed215946b695b8e750c5e4bca4c6c98d061e27ba812c5af0b4e27ca4d5ca59061e26aa7b5c6dd23593bc607d80711ed63bc401f82c1204a21f2979c1851f7d4bc6794828309363eaa751ce751d46061497652ef8bde1182976c06d1d3e12047504ea39cea4adc3178ea2a5d73ad423d8eaca5d3121c6c452e78e4a4b96852904ea5c3281c4c9830f11d14a96014801b0e361192751c06d030a3a8a513c735254926ee4dd8a26a5af4b5c9558a2b0b6a278295bd2d7255628ac2da85af13c24b044fc4f9780e24adc7cb4f7d89363df2794c49b093e3f6273ace7500da39c47948f2789363c9a794ce751e5218bc9684e75891239d2950c0e901ae153273ac06d1cea4b8423b92a11ce54b8603692e0a5c71e1444652e18c5e39ce2408e72a5bf20cc858901d216600340b152dd88fa3aaa96dc7110e16167a7f9c71d1fe54b6617990f4a5af4aac2db85b10b5627cc9608a0a8cf71fd41a846778cf61c2c33b52d58be647a2969c4891f813ee623f8fb8a5a311dc95052cf8052006c23252cd802211d2965c4c90d654b26038806d1d220bd41798eb70ec63a9a963c0b30a114a6e10b929aa58b10c425c52c383ae4982960c733255d4afe3fa834aa57b4ae474f4395872a1d128d4c017000e46a295dc4db08cd288e413879093771b1451149b7936e1b144dd52b9890a12447db51b5a36a02828d5c42d23554ade038806d0902126c74852b5a56a16942d889b2a56b26d42d389f8a567449c1a552b1a1520c52957c06f255b15842cf52ab87524272954c24f0f7605a2953c22d061a0a2a7f9c3db1fe54a96038806f07fa0cec1c352a380e201bc1998382a54303a406b8550a53f1e54419848508da002403b529d8d5e1ac4339529b85ce226a3bec77d04914a6615a82b106764a5e1e783c2a52b10b423d846ca5272acc2d68abca523085c947c2f504914a362fa857ca51711bc0688248a51314cc894d129108120a6414883ca50f1b7c31f8672a50b13dc941c43709a54a0639a8766a4ff1e043f2829aa4fb0bac07b90b28baf175c83b527b816a02e493cc3d11fe549de2e18194a4e7078417b83eea4e3075c08c8168a4df040c0de80b4a32b15ac21fc43f0e2d35b6176824e99bf01742588462941317040d783ab031e06a474549f183ba05a2054c7210e4a1dc405491772136183c18589f119be24fc6b68987173e303c2028a090b6a2ffa6b6c0a90e4a1c848bb909b13e2183c66f893f07fa2f043b8830b12c2100450485b51761337e2f78cdf07fa49bc3608bb699bf30bc60286dd0d8230c2504c637248a3faa4f8c0a922ee426c185872113e246545258a471ada1b8450481f915952826054917721360c2c390919514961c944f8926f080a291c6b686e101e228246a683e10df61be40c783b310161f3442b85cb096a49c49398cdea32b02a48bb87250e42426c4f8926f080a28241f086fb0df21b9436e8d4f232a2b340c783b310161f3442b85cb096a45dc84d830b149e294c078927119c649ce2a291b9202549c627381b4a32b45dc84d830b0dca1b745278a5303f127c61d580a922ee426c18587210e4a27c45f3896112be1b940f38407042203c24f8c9f10bde283e36086bf19b527c6054909b0c1e1dc44f885250c6d27c6054893f0c1e1dc450789f10d82273c31b85410b6a26f2507c771015245dc307909b061610145078637015245dc84d830b232a043c07851958d82272a507c6370a8a49140784a09875602a484d860f0e3e17945078569240646542948a08a4df2f9c36e8be8a27f337c3658d629f3f14a4356843f09a928268bb909b0616183c2ce924503f2467a49fc9ad02ee24fa054c7710e421c8c392871f1796281c5048d310152346c30587690eca100c20286e50dba03c469985e50e461b0466285450c6d02a639087231a621c945e586fb0df249bc1f08403080a0ff460b8f9f0bf6184c3b180a90c7e1bec37c913e8153))) (q (q (ReplayFast.packedGroup 6 0x1b409cc12f0311018e09c82d108ee03a406b82c7070a018c24d849f1f563eb42a684271dee03d401e84db03221e4403a419181ea01bc79b80711f0600f4012879d0142028c13e81af03623dcc7ac82bf03223e6c8be925b06c63e9a031c477070a4a94168813900c60fbc2138f9705ce42ec3c7909104fa3df410b82490caa0ea434f43ef88ee03a406b801b083e3ca42a591f90c59018e24b811501f604bc23b80e901ca035c038806307de3ca428b887b093e3e647eb82e721761e3c3c887b50f3a465c7e6841922d213f47ed487b8052006c3bac4ef1ffa47d42304517893e3c221f7c49701f600f423b85171f2e42ec3c787910f6a1e7413e83ef09363c121f7c02900360fbc26d84628a2f03a406b854d09de136c07d803d00ea1e3c3c887b50f3a09f477882e707de401428b43ef804e028405181b106ca0adc15d83ef1e9a48547b6451780c63c1c78184fd83be145a24bc0fb007a11dc037849b093e3d1c03a8f490f221e742138edd2542136c05182c104fa3cca213d2a501d2035c00d914109f647e21f7c06f1e663dec08a9196870b04e416883ef07091096187841287df0b1c7d492f108ee03a406b807100de12547a28f95022a42ec3c787b50aa201bc7a280711f2a465c7e5862d0c5e39cc7e88f6703b64602163c2c705060fba211c4230922125c7ec44239f9e12747e94385893612547e742c78506108c23b80e701ca01c403780251e520e1421291651ffe0b1c1e78393034a101c797849f1f323d247d184271f9910961ee8424870b03a406b8384884b108c07380d7064d107e79484fb25e50fbe23b92a51c920e9e24b8e3a8743077496c43118bd214120c8c02505ce0bcc1768fa724b63e6a09cc06d05a23a7c0c88138837f023c10d877e827301b423b80e501ae00a400d83110aea16c42bc85b51d5211840df81390bde084c1d38a2a827301b46c481390ea6109480486310eea4914505413980da01bc73f811500e23a440728025083e39d40b187bd102604e474481a51ce60eac75382f306c60fba09cc06d00de39fc08a81630f6e421c3ce80290036118426d80711d22035c04681391cc247dc27d80b51d5e3ac416782d50a1a3a641d080ff24c104e608a804321ba06c4052813907560adc1a383de837f11dc18885750052006c03685791d52118426d85b50b6201bc73f8115025e039c01381af0bee13f47308043037e3a240e981d707a20f740b182af0f6e3a543ce80a1014a03dc72f41bf80da36240df875310f617ec9228205256921ee0368eb30c6239a227ec4770052006c230807100da3a440378e7f23ee13ec0598eaf1d62024443d850d05063a6417380ff0f46075c9378e88862301b409780e5004a0a641888e6109fa3a240de81a689fb01b40378e7f025e0a641888e61022a362423b80e901ae006c0eb81630f6e1f0c73380b7016a22e427e89d913aa27dc2c2818f250a25d475783cf24ee1d4c759863120192766037859b25aa27640c7896f079e1d4c2128631201113f603684fd09fe3ac42468ea8917322f496a88b89ccf01b40378e7f022a075c0b187b7210e1f0c1888e61025e03a40d7813b0326012c0248ea91d1a4a1475785c31cce3aca735c5f523d1399e0368d8901d20394014801b039e07343a984250c6209d43108e9923d2263423080b311c50c46036806f1cfe04541888e8903ae44e47494311808601b40378e7f022a01c474880e5004a069c83b81af02761ebc3d987b50f3e465c0b18ea701820efc04f8e671d290a6603791f513aa166c30392ab13c216dc4f9419185a201b40378e7f022a01c47488e9f1b1204bc23b80e501ae00a4012801b1cd639b4758858d0b5e169c2468eb31d5218c473781911d4e465c3db90871cee0a647448311034a47d42ec83cf24f6450a14cc06d00de39fc08a80711d22465c3db90871cee42d417980d700363a4c73090f1016a0b3c74682b71d2a085c14c4e93808606c409d4e7780da01bc73f8115035e073409d80431cc1064673a841f00da01bc73f811501ce03940318e731d1202340c8840706be182c96487631d6e39dc28981cd0f5203e47304e77872e287c466818f13110646036806f1cfe04546c480d700360eac1e7927b1cc2010c0d8819102761ecc3e24e7381ca00947394e7580da01bc73f80e5004a07740eb8ea71d1239ce0df83b9034939be738806d1cdd39c6014801b0bda4bba737cd890ea539b6735806d00de39fc317858d1d6539ae2d585af1cd34aac5154e678576397e15f8e9904ea3a323bcc7370cf10e8617383a089f3120c96e43a185da3a4a1b2c2c101450d8630188610f7d0c46072802520ee0f440d342d188ee03a406b802900360b44188836106ca13e423085ed0a950d9603683651d3e12547db4365891211ec74e436185a239d42fd924508ee00a400d83610bde17c42f68461004a006c1b2815d074240944ea85b514150d9603683651ce212547924365891211ec737436186220b4473a85fb248a11dc07480d70a9617cc2fb8361074e40221b0c477256a40944ea42d185a20c4697681851ce50b4618884890ef201c416881851e310b463bc806f05a2061478642d185a21de41b081851e3d0d86173831101f639d40ef87790bf649143ee836506c2127c2c683a9073a282c8368918914b03ec17388670f461e3c00280748ef3) (ReplayFast.packedGroup 6 0x40c05a529f8e061c14339528f87e63a220d0c1a108021774386876890db21b444652898c721ca4841527d86561ca43c2506987c241a293dc25b21f549de3968764a4d3498457f51f98e4247e2930c22f24bf0cac1a5443f887a10fa92cc5a90b66347a927c7070ea5492e29480f0a47f1ce47424b0d8d9a2c3291dc057016d483e195920ea4670c3416c52318a4218da208c7cf10420f3c81583c103160f840da841101360c3416e4cd3a46235543658cd2a4631b0435f8cd0a4531b0435f8cdca41f08b41a5520b8522280c17052098e1e3ae28fcc6830e7d418e831857aa363169469751ad8e6e19ca744ce890ed146962d48ab0936b018c4da51a38d7a28f28cec1770b35466e3998716a32f433c1a6832b17393e961ea8fa4a3031a343488b5aa087410c2e55115813215f42bf843722293f5e1ea8fd6a2fb45f435f86bd195145f665886c5194d348e2db85af1a4531e663c8a4ea2eb1dbc7bd516980c626fa8b2c18b2389458e35f8d46a2971bfc2e551438a8603c28a0c719246544e62b58036a24f07dc07850f187fa43c2892c7730ec943c639a876ca1af14a418290d6a1bb1cd41bf50db8e6219f286bc2b5006a13622b6c56d006d42ee2d985b5193d42562d985b51941420e1959127209d41f61c0905983d6048c0d35047821e154281dc789209d3e0e1f98f82a06f16b42db8c80a06b04dc812d04f1fff48442094ff1882641f439f4fef8e061d4a7edc6bf17053e0e3b98f829faf1c6490449ed8d7a27b27e8d1c520a64322332c46b0cc93e9618f82e0985330c43628c2898f31afc7d24c7198e231e27e6c6bf0d7a34b27e5cd2b0d8a34ca7dbcacf026e344a7d6c1e301e13eae3458d529f5335543628d5c9f4f201c7f1490f80c6243a7d2c6bd1ad53e8e2d885b319553e8649386c512613e6e03189b09f331b146874f978d3619da7cac22506020ad27c1c76b0ed21cc47374c718d8a31c27bec0db01b20ad401881a49ef71cb43b44c978b6216cc2d28c969ef334dc7b9c6c51a5d3db635f86bd18e53d9e0f182129eb30c841704f4d8d7a1afc5634f498d7a1afc6ab4acd8d7a1afc6834ac5958a1b145664a4f9ae21b146b44a35946a1af435f8a3a946b28d43628a4e972f2e3c35f8b969e8f16cc2d28b78972b16c42d98b5c97172e545c586bd17192e5636286bf17293d1607e92889e6f03f494f4f33811649f2797c06924bd3cae07e923a9e53077c8d84f278a3a466a792c1ef23453c8e17990d69cf31c4c73c4e638a5a398a749c1171d250d960228364837f01a40df44f9891613e278fc48925e53c660ed92769e1b1c6c84a4f098d06492a783c0f922953c160f492289e070bf492c4efd81f245d2444c5151111221e0358886910b00ec4424e918bd63a4225cc50d0971145e0f785169def0f6c9074ef18bee4b1a478c5ef11e13b761e9920a949317ac5244ebb83d2459243ec0f510f93ae61e590349d071dcc7414e81866a3a022ebc1ef0bad0b2e18182ca9d6f1dbc8924eb38296420a757c1ef2339074602a81d09d4f1dbc8234ea386023fc274cc05704813a5e746897e9d2b198c3be4e91833e177a746c08d011e4712745c52b060a03c2744c70f07813a1619d837e8d331a643a24e8387ea4a02740c3cd078139fe03c8003002248fa73ec73322c539e61e183c9079e40ea73bc715070539d619a83cd078539ce21684709ce3041c05d4e6f8a520c1435786e88efb46a43be4d6d843635b2736c7330ad2185c2cc4d618c2e480a671c7710ed1336602d815c941f1a343438c2693a71a343438d60927324e44e986c70d8a33624e9c9391ace1b2c67149398d7a283a467c939148a233c4e98137088e36e2734c5ed0afd399e34786890d263592731c485084539861e382c5206d397e5ac8c87026e2a7a657c6810d1e1a346574a099956492465249e1807627822ebc12b0bad281610b82f3048d280e08091a493f307bc90049f78c8600da25cc42f09ba12e22afc2250abd278607a923100e9276632284c70d65264e10e825e91730a9c16c487b80b202d21f7c3ef13c2107e2d689d487df16cc2d489f8870b18e4168c68325c61cfa14cc663251d018e1688063070a0fbc244806f00da04bc23b848108f63a0c73e887b1d024b4431792451d0a162c20f806f00da039401285b5053227dc2e18205034e39e231ac5f30b0518ce0de80b68a2f17640d342cb876e0b2a24bd0d30fce49a2213c35f242d0fbe031848900c60b44097806d090211ec2c884271d56125c1f789f90b6e145a1f7c4770052006c1f792c108c1145e20f8384892f018c23d848100da109c75582d10b220e1423b8497075239c40368d8d025e03940378a0b040a166c4d686070c6223344f98a1f0ea6282409b8989079a24da24bc47700c611ec240806d084e3aac73882d10b2204bc03785b50532125c27ec60f0b35125e09780e901ca035c0368025003627544fb82050afe22f40d38a091d1625d486e8e63250a02d405b8eb9079e170c7f786311d75109e1688063090e16441c2812f084e18d4319862f041e49144c983a9141616d44ea857f0e1a125c20783e10ed1125e40e88910e7e1c8450187650dba281435e8a06884f11dc07480d70a960fbc4fc85b7083f0ea450543efa5aa4b5a1c2c2d1025e0b1e037806d031106460ef859702c5018e168806f00c6)) (q (ReplayFast.packedGroup 6 0x4f1e083852109e602dc01184d2a7674ecc40d53c58e3646229e1c45712214f061f08d3ca77f03ec03b43958d3a0e529dec22d0cfe0a324dfc63f23910fbe39689bb07de26fc804870d0e66282c8ea8a2aa7770f8c9d653b980de166c4a553b792aa1b144af53b58d5e13529d9c80727594ec636289fca1ab063c86a49bf937626fc1f7c7330b5a0fba9d7c137209d0fbe03189b30e1a0fbc4e1c80313854eb619683b29387270c36589fca7571a8437453a980de0d8c79f4fc78d8a29024dfc733137e1cb45158a0a9f6711fc7ea49bf8e5a0e8c03189bf0e1a200c39a89630e62293452c89bb01d2035c038806f13a2153c2988fbd1f1a3cf41b186631f661d7c7e353a78be615f29d2c9430d962552488c9110d96249a9d1c06f0b3d4e86399806f0ad2168e30b85a2a73f0cb43c2539d8d3619e29cdc5e70ea54e6619883e306cd4e5e05b82e0a38f0f3c8e35395a3920a9c9784a2b8b0e0fbc4f985a514554e4e182822725313cde2878f36a6b702cc9ad4c4187b631029a9c5eb26a547562fa91d4a67f1a6c99f50d78d5e435a45cc3cf11710d9607b83649e0b040c782419d8bd606725fdc3cd17f51ea603387a8a2670bb489952df80ce4b7a44fc663113e0a62248c491008201da961c08d25853ffe7ff90ce86370c8c18d80f093231dc44c8520d87b248329c8c7310dce1d9a9c7c22d05260b6a9c6c137219d401e3b89006a7170f643a9446180ba11829c4c1e7061618dc9c3c10f218d216642a88591122208439f86f308254e168379383a07e433a9c0c767060a4c141e28129034d4dfe5f486c517c1475e8eb873e898313042ed52078ee2481a9bec42926f70bfc92a522987f20fdc07850bb810e05cc0c44c89a17632242db8cfc99cb48a46b886c719c94de635a8ea30cf94dde04980990a0d4dd604a80990bc10e1e1c08263070d4dce0b58382a6e31c34387812ca6df1ce412d8678a6db040405c536b8e261c2c1c04ba984a608aa338c6710e2d2e565d48b94a6d317d40a6930a9f37078c83b49b5936a3e6a9abc14d23e94c8e04a8097078d205e04c8816878707d41e14f0787c60eca0cec19d26ad34d617c82ff0d6934760238f0697f70cd41ab44b79a3a12dc69a4bf9866a4c8a40bc437006d205640a8bfb0b6a302a40ac5b317f11b6636c881710294d3608a8162994710f42694ba9994616dc5d447898f120d2a963c14b03112ece2cd85a6975b4d349638cf8833306642ee4ba997522eb42d98bb2a6cf1ce49b0871697f316dc5fc5365824e1c5a74fc483093a3a7a0a1c143006d4d8e19b8339006d4d8619e936095df2bbc58885b115fd4d8619f80368a97148c2a548a580d222929afc5f51fca00dc0a2857e83ef074c0fb9076a0e31cec83848ed816623b2636c17306f931060a5835c98771c541bf4b95972a2f0a5abcb571882314c2d88c6c96af2d5c2da85b3187539fe0358e7e823f047c0908716a6bb0cfc1bf51278402449a9adc5f70a0d4d662f585daa6af15c42ee4029803600a40368467095d4d565bb85af16b52e46341868d17214d4e0cf85e0998f0b044f046858d0a35ba25bc4b7198d4d469a083548ccb1b4c33251878ee2461a9a7cb23045e2e629a6c5590ab633c2982c3ff260a0f029a5c5450a7a03c29a3d34720a2347a9a3c5af268d4d262fa857ea68f4ccc64e53458b5a33aa9a1c6cb16bd27de32089f6a06f190c81b4b4588aa160a5a1cb4522ae2d0a9a0c235047a00da99fc73904b6190433c52e38ad61904971533d810e12ba58fc6cd0d8a1afc58f533b8c3a1d9224bc2e5092d2126424857aa63f4c7c3f95339840e03c299bc5230c414ace19592b2962b2c5435e86c30d7e2c5a057c149015e074a99ac40f242348441a647458d3a1d127bdc76f1d4e14ac7bd533388ae4be2998c61d0b35450e29d9142a65f1a7475b48778d3a21da996c52b0c414cae3988766a65303b42a753278ad6466a992c56b08813bde1ce8ef6a6470e6c77b5321a10e20ba98fd0450b8d4c7602c81d2a637149c26a5319912a21bc333503784aa19e269ec5fb0ed1349e3878766986f1ccc9814a498c2e29224dac5b313692e565ee85b117652d76195872506cd2d5e61b8c4a96a32d445ae8b870b622dc25a8cb57172a16dc5a84b5796ae16d45b54c378b6e30da651cbbb0b6a2eb264bc6bd1a79169e2d38c97206e4c62647d30d0781169e6518c8f0b4d328e6748d010b5e3212647c5a90b6a323a2d3cca30b4e349a98cccf10b56323298bc5f50b094c561e183c5012e4c32989c095012e0f12988c52b20194c3e2b0919aa61b0d041a18036a617025404981d2a41348249815309935623fa983c2f905614c161828766a6071dcc1f98768a60310dc26a528fa51e1b0c83c52f98bea4be2832c5550dfe419293dc73924f541968328582a5ff0cec1fe83c2a5fb0cec1fe83c0a3fb179c8fe528f9ae21b2459052778ede49da7c1c3cb1f061dcc9474b15a5fa1b143648b14a5fb359c3668b1ea5f7015405a52f9829a1612649c5ad0b6e324a97bc3c707860c0c15852f5a0a23242979c33b1e19126624c8493090e3f3a978c71307814bbe2d78d1ea5db017423152e38e6e1c5a96ec393247d417e3e6905ea5af179c2b1805f00b6160a968c33b07914b261868412a58f155c68e52b580be119291fc25b247d4a962d98bd6a543) (q (ReplayFast.packedGroup 6 0x38a424482871b0d460623d84951c560a1c6c44f7996f21c6438d8cf1026e2ae26b2c72523ad2bbe38e87190e362d44577822f1a2334247d18d58958716d45614d0d8d7e3442347cc9d1f46321a099c1330d1d2b0e2db8cfa8d1f2b0c3478719191b32ac3c5c6c519651a3e561878b0e321c742d8868f171e356409b820515911a3e3c587190e3a1a3c5cc8d5f026e0814567478b8e321c6c3c54ac38e36323456186910d26341a646c5b50b6651fc38e91810d1a04dc550820519412b0e38d8c8712f71a34645478b9a12344c3478c8c88171c6438d82599a12344c3408d0c826719fc3828703291604cc12c867882671c64099840b1ade1c6432bc6c51ac9102e38c871b0e3a52442d9840b28262e2409b82051585102ea48871d0d1a2e446ad8137040a2b2a099c12f1ef25264a4580870e32525432b8681290e2fac043948b025e3de4a4c86570d021c645678087291604bc7bc94990cae1a0438c871d173204bc04382030e52522c7bc94990cae18e433f87090e9e1c6438d832b12f6483c0998d7d0cb6364c182830b0f160f046c287f30f0a15dc62983e3182104ce1018477007a01ec3ca884d0b7615dc099840aa41f1c143a7830905f60c0413186b51ba30b6458a497b8e061d1c4bd440b810e522c3818747081625ee4bd8df506120c1c3b3497b8cfe090c32d828f05fe38d2205c087291604bc7bc94990cae1a0431c840b06561ca423b8087291604bc7bc94990cae1a0431c874f0e321e1444187f30ffe25ec9fc901d0f2a01ec6be82fb0602098c6c08d7f05b235ec15c8b2292f719fc121865b06c605fc6e8878b85fe483ca2e440b86561ca43c5832b0e5219fc38c82430f0a31ec3f9881924be4a9c2054657825e1c0c384874f0e8e1c6438d871d1a122e3c5f28577026e0cac3948ac912f60e8c63a9305185a0f8c207881b103a220c4008657273125ee38c8be50e521c745c7832b0e061c243a787470312057c1018c75260a25ec6165499872642eaa4bc15f031152563418687292216cca4a8d57040a2b1aa4ac71d026e2e32a45d48b1ef1524638d949129271a1c3468d02a9231c6ca47cd070d06342aa46c7030e0e4432a45c67f010e4e8c38187070b3e166425881732906441aa44c7030e0e166429184b0a9071c243a79482a7471c0c38393a2a90f1c6438d871d290e1a0468981371731521e38c871b0e3a343409b8b92a90b1d3438d801d013214142335483a6460af2a40c6c517313de638c8f79290216cc38e8ab70d1a49645ba82051a4b04dc5594ab79a4a2ddc1028137156d520638d8ceb0d1a33ba080c107020212c2a3fc71b0e3a32741028e5ea8fb1c6438d8a0d0b66275aa3dc04b279133a638c871b19d151e63a6870701c64dd43104ce99fce34da558c71b0e3a2ac45b9813719d151de38d871d13aa22f409b8918a6fb16442c68e46a41318fc35a4f7b83d2078c9044ea787e63dec8ba8ea707961dcc9be54758c7e1b7435a523387c63f8c20682932465462638d83dd23114536196914c887b10f42ea84d8a8e71dcc1ea83f5238151c61f9842893f33d944fc85daa8df18fca36c6dd28d71a6c8d654698dba19caa33c0fb211951960c790c0a8c71b747415461825e47a29bdc52b26f53a462648e90a8bf1ccc30f8768a8bb021c14543c383de0f0aa2dc7310dba19d2344c569194519963448664a15342a484654598d1a2b0aa2bc5610e7605cc2cf539b8e364e6aa2ac5e50be2069a9f7c5f527dd20a621784bb105211329b6c04f26d9514e0bd91e8a8a315848ee544f80ba15f2a26c2a7078a0f0438981290a2e1ae2a25c11d024217728bdc5f50b050e2e1c5917aa893025c1829386849b0bcc1264c3b8e1a30ea74ac51d1d29511e07a8076a88b1ba42958768a8870c1415a50cd9fc60f8c86654418ee648a43b4543f8be61612a1ec10f0c6d50ee28e8217085a11ec44f409f8076027aa1cc11902c550de11382aea86b07b41df9190a867149c94154318b82069a854d0a9062550be2c88162a85b14842a6542b8b2216e2a14c4310a2a11baa13c6c90d8a2baaa12c12702e9508e2909300a83b007ca0e542186620ecaa0fc1ef03493b86047808d1dc150760198462a83700d4019834508755066277854ca82f3e241b18faea82b20ac3d054139aa6340c2d98d648daf004400b889a8d871b2436186d6a82313247b2540f8bca182c2ee52318c1248c42ed503fa07e41baa06c5e71ac1502e0a9835ca81303ec9588076a80f017c8888240a80b432456e4af99d6e2be457b868d15e9500e2868534a803017c1204eb78cfe3ada9ffd363006e04fc1ab53fd879a0d6a9fdc1530b014fe61b3836b03ba058a9fbc52709a54fd638a870f0b39217630181930f8621729f9c5f30a114fc6186828ea7df3f942be53ed8526453a9f3c3d327cd4fae26885daa7d30f2c1e281e3270d4f9e1c4917aa7cb017c40b51fb89e647ea9f1c6630cb63f029f0cc670b66313214fc2ab053e2c52850c1e3012a043c85053df83c606928c7c1cf231d440e07f9102a7bb07040d3505b80ca416a9edc0ff062a14d442187f0a7b3077c2c6934ca7af146c94a53d58a1e164494a53d38f6e421c09e53d1812e0c0407853cf8a2a10c42365173892a13948b953cd8246145a3d8c03d0f614f2e20e84150ea5439e0ef90e6a79310b423d85790895) (ReplayFast.packedGroup 6 0x19f434f50af890a3922795cb9117121a1c5c64e4f90d64afc37e86529c7f03f407d8e2082cb04540b2424b842e092a674c725214a497a640c82d10952d4e03d8ab5a1fe4f3a558c4f3020e50b254dc0ff062522fea408b8e88e31c6438d88be826745dc84d918707ee0fe49c3400188e200041d1812f0266021c10781890406520c85d947d156111c600083a304064fe4105874f0e8e11c4077831d245210a245fcd090d8a344a238c133010e04bc000820307460624107820b27f2079407887030e0e11c430e859888e31c6c6748ab1156a16cc45f413380020e8c09987030e321c6c3838e331c561a7c32a847121f6360c1078f2b0b4e38bc802859888e31c0c38c871b0e0e083c0be859f0b4d0006238800100fe2a6c38d8465086e061c215871916a61a7c13f8273050a19546ef8df51c2e38ac716821705ce145412490af08e92d4e0998471030e38ca54dc471030e2a6c714847b1c552a6e2388133153639041438e289537000438d8579290911c6000910b1c7e2a6c87d871916a601ec3c78791105a42444138c810d3e09c413e82830caa11c46fd8de51c3a391e10b8c8585ce0922238ce7308e611c46fc80d1002e0922640c1330e363904724857927921b2c6434b53a3023c7a54dd0fb08862d4c0bf9005224e2a6c3c784890f6a37349ec8e4696a7321424d8a9b8e061c6438d871d0e0e05fc2cf85a719022d4c10281371535321687d8443224e1e3c0998e451caa12247274a9d990a04dc54e4e3fa216000487d813328ee38fa893c71b00f601d424d848901ea391471d91271b41393e848882d0e321a7c32a8f2b279e11cc23880d10a36147400b82491c9e395c3358dfe9c9f1c6c22f84ef200a393a71fc7190e3638cc714869f08be195471584891e5601ec717878f09de38faa3bd10b00021c6c2bc84952909442e00094772216360c6bd87190266364434f865504e20a0c6be8d8105ce085c12487df106e51faa43c17f1aed521664586c5190d51fe6c38d89230239ca885d4771af6000438c81331b221a7c32a871b08be136c6c18271050635f46c082e7042e09243eb87df0f3a20dc1b28d7300b2442c6c4547782664e8e6c891b584fa360a885c71b221611ec2408d871b1a449e27d845ea2171c6c73984711b0e10ac23250fb82661c6438d8007007a010c02580491b22361c6b98d7b0d3e117c8fb826704f2195427d8d891b1635f46c08d8d0a2a0b9c240910b08e53de687f807a9d271b146af4e7f9baa375e66886c71aad375636586c519a935e6311854e9a4b20b44124a23a792288c03d4ab789ee119a080c4af0962040444fc4fb1e850fee31c927c8003021c23b812f0e061c1c1fd8ab727465264a468d250b3e520c0b6817f000238ac6c1803d00f61e3c3c8882d210e4f3c7168527113e36747498dd31bae4f3244fc527020647ec73f84aa800334940438ab7291a0fec23b81330af2375400080030012001c01e8043009236446c48d871ae635ec250810304ce09e46c682131afa360428781bd05ce227c07f846d1af2364c8588763216607646c24dd5956e1c1c381859f02fe021c6ea8d829baf375c8934e3d81f24f3c27091b49baf1d3c3a681d30e061c243a385d9260a07da6eac5791a4a0fec043847700f61e3c3c8882d0f3a37542558e3b021e148c75d854f279e06bc26d8e3d23f6367c07a80a09bab2adc692861d156e1c1c381859f02fe38ac099808707f62adc2bc847700f61e3c4168dd709421a6c3cc88430f221e7438387030b3e05fc097949929063494a4693a30e9a1c6c73f80db01e6040c08682011ef243ec23384db0a0a4f34a3b8da51baa06c405054778a1e14cc29a85b30d8a4a9e38c871d171e04dc56450fba79e10ac21b846d0a1e39327bcc02100be097c1444e7f8f1e20b423b93cf025e084c0788e7f1c5a3dce3a6874f0e3610dc94184670bb24c7273fc4770e9a1c0c384874f0e8e38fc27b81d30bb24c140d64e3f905a4f3c7164dd788ee3904a4484b11c92043c2a793cf09de39426e7c1dd2699372e67f86c519f5349655b87030e0e166255bc3fb19d21c6c45f83fb0e3233a455b85b31ee52ade3628d1e923b021c255449181fa12421fdc2050c461c6c1fd8ab7123a22fa55ac7190e3a3de21fdcab5109a021c1fd862f0e061c1c2cf817f1c5638bc79b8d82956b0fec31782050c4611dc3a685b9230e247655b86c50e3a34945ba460d8d8a1b1c66043fb8c1a0b8c102820d010e11dc099874d0e061d1c38386370a8224742508f431b2239246d38e590b32146c07a8e7f03b6077c0f08dd71b9e38e48cf83fb243524763a687470c6e150430680ef040a021c23b87030e0e24742bc8d871c7e00f42cc8e3b00f6146c3c7882d0f6a4f3c23693d91c7a10ac6e584d30bba467c90d83fb21f5247631187030e361c1c2cc8ab7117f1b14675460d840a07f430688bf010e18bc255460d840a4fe40fe820d0e0a1c6c45f92a723723d0c27b860d0a561acc48e8ceb0d7e33b248ec91d15661afc55a491d8e3a04dc5c548bfa7f21d3438187470e361c7438386370b323fac48e88bf026e275a953c20d03fa08149fc874d0e0a18bc95380f10a4e14ac28286b3127133be2708f44956f1c6c38e8ab719dd4fe69d19476a54f00bca4250fb8e061c2412b90faa41f1c243a780e12646101a8c0d1811c76))))) (q (q (q (ReplayFast.packedGroup 6 0x53c21bdc67102d1032e06482e3022600c406585250a5614a476a8ed11dae3b4c337825f06be12041bd8ebf0b2e439c338d01f279d0dee01880c905c619bc12f8d950246049c1bd83771d9a4e4ca80466f8dca032e06482e3004a00ac0188a0501e2032c15a8ec70dd221e4a7040cb80560b8c01280c90066007c6ca930d01961ba41e4c66f0ce1032e019802b004a007c98683ab01920b8c0898031024e15c40958ebf09b23b0476980cb0caa3b441e48a5321dd0f2694b855f0791032e12f83fd25324b42064c02500563b1417982e71d9a3b247818ec505ea3b6c2948ed31da210c42958ed705da3b1c1738ec905e63b3406580c905c6044c01886e105620ad416283ab077e3b0c76082171e321f143c0803f28cd541e3b2870b0d6554160ef95038db63afaa66c10d01e101a60338069299a3afaa80c2ef1d8d53fe32a887f1da1431e17f90c680131f7c84888370f1e11bc004807aa9f7023c15c907ea5bf4b7c23654f38ec63b32915d0851ad944ee07e9466a12711e48aa4a05940a519a791c5911d7d0a1e1438e5c940b53ec915913b1d8a0d8c84987bd210a44ec76283631e463b640ea92d9140a03ec76182791d913c8e89d8ec503ca078c0f38ebf1d823b341b190931e464074003879529e553f611382b4a9f7079c76654f981f6519ea678e5ca27744ec915c1e51d7d44ee0f48ed7049e1ed40f1922b03223b42127c78f049e44ec76c826d04ce3b24a338ec2a27753c407d913aa9e753cc03d509383ca078c75f90931d815316a628ecca9ef39cc76754f58b2e11ca127c24f1cb953ce2458ed0a9e353b476454efa9763b62a76c2691d953de632c848b1ef211ca21ec6b5087953ae0f88174a9d3143421784baa9cf09b476452a984d609cc76486c31db1093e1378eca80270a0c765400f83ba019c1b1800f2166430c3ec8013049d003e006800f255140b637780ff05c60c1c1818ec51d8e530476190ad205a5322938c2e305f60bf47628ecd04360d8c12787bb24e1523675f936586ee3b3243cc879043208b4768866b1db2195407980dd007e122c03b88d70f1e1e443cb8ed30fc204343e887ef1d920b9415c921f04620c54350948d0dee10dc76a84ef09a943be3b18ed6a1a70ddc0ba812526c942268448076a1530b9415c90a921de434aa69c5870b2e534aa72c1df1d7e05f4a6cd4d91cb9538e41694c51fc23b4432a866b08e6122c76c516ba2d63b2aa70cecb04c63b0a13dc27b1d85537e00a801702c61eec12454dd906620d480e908502c6004c1245225811e0bbc859443b88764892a6dcecb06e23afaa66c3771d89532e17380ff0a5614a476b8ed30122143c0358481299a42c485981df299553662408ec901fe00fc03b878f105a3c9c76d852b0a523b5c769858b279d535e084923d1cba1204a6ac03f29a1534e0ba8ebea99b53349e754d181fa01daa67c1871d9553362c894cb82fa3afaa64c2b90629531e293843c82df05bc1c054c586de3b2a95bc08f256d5306a6094c381fe0bd42428e94a84713bca1154c19cba09ee13d8ecaa97f424487ac78f00f921e60848e5c90e343d475f483983aa36543b18ecd03b207747608ebf0bb24f3409190770eae49e236dc17f1d951b0e37782eb01fe1b6c18a86590a1e20e443c86c290731bbc17580ff0db60c5432c848310e21b3434a46db8cb20bac377850f0fd220e436d4f279d920bac07f84851d2a3b1479394bd84c63b2a793cec9297a3b6424282eb0a1e03fc761803f00ee1e3c3cc883910863c9c3609102a97b0bac07f84851d2a3b14a5dc2711d9552e63b18eda850f0a1c76554b78cc610b428e8474a96b47949d643b7876e0f7481c54b3829a4802a55c5610b39264e4c98290a0570f3c8154b498b662d242d981371521314e6298a97026e2d3a0ccc5eb033137166e28de5295636b2a58c42d243952be0e494a8a95b396c72486631c0552ae2c8800092e703d44b954a980aa057255bc0590e362adaa01c05d02b92ade21b8ab6a6fb1374a0151118e360084888512981fa126c89485369b9b37346dd937d0001392ea54865b0cba392aa54ce050cb237ea868d0d10a69529e3d192df294b0054236502ba05607b41e0543382520692959d34106b13ab624284791d5913d627a85cf28653ade39292b293f7096c14749e582964c2a4ebc9d70b5216cc4fd49d793ae16b44f24a4b8132025c04a83c507921d4438a85e094670da475b8a4b147e1a1c5194a4b94963ada451c093012e228a525c6830d1a292aa51c7110d713c5615f82bb1e2952861e5932286d33d6c1b4549f8e1e1c4c3394eb79d6e5252a4ec22d05b5108e33f848b0845526e04b8095067640aaa4aca450d8a2972a46cec30c9e3b3aa45c097012a0ff496854898132025c35c54818e72520245dc093012e22cc1ea88baa907025c04a91f2a3830f548e0548184b619e4389837ea8ff025c04a83cf078947ce1e583c4a1fb025c04a83cd23e5294e44390fd1e3123f647e8a53052e261aa34c7310c7e51a2a3ec03500660d12a3bc239188150b60a0816d0311507e019856f1eca507c2ed53f9879e0b2417e83c703da03c298ac3cf262a0a8c6475315806e068c98a53c9854e0f3c45c92bf85be041405b518787b208e416c51818e0a1c0c38c869f04da19f2893cd91215e3952885d0d910f943ee26186b2a177) (ReplayFast.packedGroup 6 0x3b547648f1905fe0be40b48edb1d8e1edc4188246850f0a1c76c424781a63b0476885c10bb2222476941958db63afc7688591048e0bec76494f90db63afc1838ecd03ba0c04763808f01920652123c0cd1dae034c760812b02521b6c75f80c9022600c46ca81250c0a091c76d83c904f6097c1af90c303ba53ca123c247082e397476894ed1e4d181676886db1e45105e9548ed0848f033476b8025005604b68838ed4824b00940158a0501e644ec07885231da903360968ec5019a53e4a7840cd81a63b042fd8247024a0d7c018812d1d8a0c1c12f8d95025604a41e484171d8e023c76d86550db63afc0ef8ed100ce032401287ad019a20dc76a888721423b4a20bd2170ee64462092c12d1d8a091c18386db1d7e077c768859701a63b0409581290192044c0188d9521ce1efc41b81252186023c04880111d8e3b4c23a83bf0caa3e5412f86b106f21c5a092ced129f204947948ec90c0a3b6a123c12d1d8a3b44012802b140a105c12380f3227653e476a8ec9218e0bec76d8f290c0b19641368ed8848f3b341238ed102261b6c75f841721ce1efc41b87b9025a3b140ef859701a63b040948067019200c4861922500223b1c23a83010caa097c39a8380848f105c76881130db63afc87387bf106e04b476281df0b2e032413482471d9211b4a7c80112185105e0968ec50db63afc0ef8ed10b2e03241af94ed1d923b2ca7c826f04c6091c72e8ec3007e01dc3cc887920b620dc32a92cc848f09c41378ed909163972096c2471d923b4420b8edb0cc619c436d8ebf140a18140968f2906be0d8c8b58ecc8ce33b4436d8ebf02260be417e8ec71d9a0d8c3dd90e68c0b105c76d82471d923b4436d8ebf02260eac30282fd1d9a0d8c939881121cd181676884171db6198c36d8ebf03be165c0698ec101920094096913b1daa428476994dd110d105e1238ec90db63afc0ef8ed10b2e032408982ff024a1e8c13dc0d31d8200cc018808f01223b1c13d8ed2853b1abca214247a9f204b636d8ebf03be3b442cb80d31d8203240198031025a198c76d8247011e02447638ed3060a09ee29486af056a068c26c42478db63afc06481df1da2165c0cac1130f4504b68dd86d708e9034e09680d31db600940158a0505fe0494a6680d31db61b6c75f81d7011a3b4403380c90a1614a429585250f5a3b4c76b8ed5106e0652096c0d31db61b6c75f81d7011a3b4403380c91d9253e413d87ad106e04b4294852b0a4a3b4c76b8ed5032b10c42cb848108d904b676494f90db63afc0eb80c9011a019c13d87ad10c21e9485a812d1d8a091c76583631d9a0d7c0ca80d31db61d8c76b84171d8e04b4762821b1da21b6c75f859703ae03240198a050c0a17042e18ed309b21a8414e83ab0832101a20bced10db63afc0698edb1d92091c0968ec506c63b343b18ed70b2e53e40eb80c9011a019c13d87ad10c200cc30285c10b863b4c35784d884f71b6c75f812d1d8a091c1b18ecd01a63b6c768851b21dd091e764819529f24a6c7688025005628143384195a9f2034c76d812d1d8a1b6c75f81d71da20324089803301de0c2c1828ecd1d8e0d8c1d782472536065428a85c11da61b8c26c40d3825a3b1436d8ebf03ae3b4406486630a3a09ec20b8ec929f2034c1b1915b1d99105e13d8ed1025a3b1433186db1d7e0be4763859124e109ee768812d1d8a198c36d8ebf022600940158a0521c209ec079913b29f23ca40788ed51d920d8c29185211d9a3b2c76b8ed3082e44c4529427b9da214740968ec50db63afc0eb808d00ce03243d5908521f23b2413d82990f06397287cc6db1d7e04b47628ecb1da214740eb80c9011a019c3d590850cc609d49488ec281a73b4428e86db1d7e075c064808d025a3b1433180d2a1c33b4428e812d1d8a198c36d8ebf03ae0234064835f01a63ca676886db1d7e044c012802b140a03cc89d80f11daa148c2908ed71e523b4a096ced10db63afc0898025005600c4502812d21c203cc89d94f91daa3b2417d90f9218e442412f85211db63b5c1af826d1da63b6432c8f28a1c34b4436d8ebf03ae023476880c925323b6c765827104de3b6472e865921c14a6604686db1d7e075c064812d25a23b4408980310612097c1af9298a5a33b44012802b140a14742878edb1daa0c249c352b7a9ea43ba096c12d29dd4a6e76886db1d7e02340eb811301924a662c890c2825b062c76886db004a00ac502867f025a0c2494c86718a16143c33852998db6062c33f812d0612049432a86db1d7e075c0468ed101923b2c13790e11cb904b69b8949f0ce61c44096515b85fa0c0c7648ec729f24ada78cc6db1d7e00940158a0522b6044476690f906c63b126b6c6ef297121e60648fe11d8e023c82d47bb8f7635b23e2d4ed1d89091e3e287d904360d8c123427ba9f2198c94d827a8f07001c84b475d89123a5236fc4811d2a3972338d23d01e119be356875d0e2d0496012802b140a03cc89d80f10a4a3b52066c51d25523974793848504da1e0c32c8ed88197099c76140c98062365417180c90cde3b6c338825f01963afc09281270791032e76880cd022650bc01582e3004a2814065866f1db600c4064867104be1b7c078866b1db2195476880d10f7e20dc91e84830b2211ca338c0c929da3b2417494c48cdf19bc06440cb8192032c76d866f85d6)) (q (ReplayFast.packedGroup 6 0x30c24582990a363b5c2c894f306c609343ed9091203a1e3c4f88005277d032ea678e5d0012004c76282e729f21d7203cc00900263b1417394cf1cba53e403280791db6198c28e8a310f06226a03cc0691daa00240098ec505ce533c72e94f90186197424588931da639bc76394bf215901a600480131d8a0b9ca678e5d29f22814a61827b090a143c76d877d0caa01a47638097060a03c40378ebf0196033403c40cb83ba04ac766406980263b14a678e5d0012530c76d827b00d23b3418580cb02563afc8bc80951d82076c877412b83be43ba069c5d1034d032e0098ec5011e143ca678e5d090a002417394f900f3019403c406980263b14047850f299e3974242800905ce53e4032806900f3219c87a406983ba540a009c009061a533c72e801306123b6c0348ed51e4e3b42034c01306023b1c1848edb001253e4a678e5d29763b6437694bd1d861f8c03986a10d521fb476990c5284646bc767401380e228140098ed521463b4c76880131daa01c450280691dae148c9e880f11d8e28cc0618edb0d5228cc0618edb1db2148c00494cf1cba122409580ca80d3533c72e84890a2a02440098ed500e20024a7c94cf1cba01e476c80c31db60bac034905b007e032a034d4cf1cba0784766806921e901e600494cf1cba281451980f10a4a3b6c32c82eb2a0a224a009c0710012533c72e8a0529763b64519849d01e201e476886c31db6091c295852904be3b5c769835f032a536c2cb837b279e001441b8799002501e676c8ed10caa533c72e849d001253e43618edb0a523b4c03c90e880e70b94a64400980123b2200bc4a12831004e24294d08013004c3e280090cba3b42004d4cf1cba002403780711d7e01cc7628ed10916034c125895b06c63b3476582751d86085c01f80770f1e20b4848801704923b6c06892b684970024a678e5d1da2122c0388ec500de01cc1af824b1d8609d4765424b849600fc84440d380120984038867f0cee533c72e8ed1091601bc75f87631dae146c06994f484c3533c72e80711d8a01bc0398ecd05e604b2004c7c504c23b6c51994cf1cba281417a828701e20024768851d05310a1e17a94cf1cba142c1438ed10533122c3be4287a99e397436d807284c328cca678e5d140a019c17f8ed501e244ec28585290a563b447698ed721d2024441a90b1210a235c01f8ec304c23b1479790ad1d9a3b1c370925105960efc1dd8e6084f73b4476282991d8609ec76d94c30d860a1a14cd13b29823b6c294852b1da63b5c24094cf0b16397403c93ce84f70c34a6594d8848f0c3476d85291da614ac76b84810862024410a806b2276142c0078a05048608741128ec31d8e0b9415c94e529f61eac85984970dee1f9c858921f08da11bc35594d30b2a164c2cb88811d7e0eb49b2419583be0784a464169801e28142c385911d7e0ddc0ba4017a12220b414c8017243904b675f81dd10e104ae01f82eb29f23a5403b8ec50f1e01c43f08a0505d6487c74a8ec727a23b12066ce6f01223b4a061ced900263b24765810f29f21494066812d1d8e1e3c3f0812b1d8a0c24061412da99e397403e84891da104ae5029091215a420432a817f1d7e0d8c766830b08321ba43509132819b533c72e810f0a4a281404b83052892444c0318ebf1da2164403e90ff279e3b4c73786af0caa508ca7b40c3940a01c433593d104ce1ba47638ec30d42487a009c0131db101ce7688ebf0b223afc51994f91d9244ec76a8a0500e60024768848b018a030406180cd1dae44240388ec50cba537ca6e846e819b3afc03980091da2122c06280d3019a53d4038865d1d89034e2458833106e40743cc8191000a01ea004ce5d29f23b2406282ff05f60be476d8ec51d8e196c8568ed109160022066ca0501e644ec76a8a3329f23b248638edb01e23b4429080c908623b4a034c7e100d2033476340698a32539c11280970122003c18694f901a6099c7f0837700d23afc43381d71d82049692d9215076e0b82069c30700e220b45028d950caa19a43368ed1086211d4237858721a63afc4438ed7090204b2066c6a929ce487c06540c989164872033c111218d003e6ca80331da2034c76081290256003c285851d0a36145476d8ed71da6176433784d8801f00940158a05019a3b5c00781691db614ac078923d001e033476b81251da2533c2408e5d00ce01e641b879900f9019e768848102d23b6c0668ed7299e397436d8ebf0192019c302800f024a09ec03c852b01a63b0401993cf1da6176441c84d282d3003c0668ed7004a034c76081691d92445c76a8ed1032a3b1409280c9299e1b7a0b4ced1032a3b140668ed7001e009401594cf220e3974a618ed4801f18140ca8ec51da21b6c75f80c9048e05a41e48edb0cc6003c76682fd06063b24763902d215a3b543ef883724c652dc7698ffd1d9d05a60778605032a3b140668ed71da21b6c75f8113018244eca7c8ed51d923c6417f82f902d23b6c76387bd0cc648aa1e4c605032a3b1436d8ebf0192044c18583051d9a3b1c0ee83632201091e30281951d8a033476b80d31d821b6c75f80c9022617647698091048e0f2476d830b1d9a077487943c9848e034c76080cd1dae176476985c10c0a06547628ed10db63afc0648663001e499c76686a906063b1a123c0ef0c0a033476b86db1d7e044c060913b29f2) (ReplayFast.packedGroup 6 0x12347584bd39f9e126c7544bd1a57a3ef254ac15323d1294e34d904c94370e3c3ef4a198bd240a23efc7730fbd285e10f9442942b054422d858084bb09741154a098752401a502c4530af927e612b825b0dd127c62f7912292b71cd497f833b07fa41f2452c5ef23b1226e8fe942323b5224e2f68636911314940074887a2ee003c84d48818fd23f841e04879826e06ca438c5250aa1091607a803b00ea1e3c3da882d011601940ef851b0322165c84b801502ce091423a47d78fae1f643ce87ed06ca1b1c3ea486795261b1454a486181e2186437088610e92541a430c5df0bb646443868711260643c43b692170d7520e630c86e1224920d6156822a869f0cb41a7481185121fa6183825e8fcf063c1f1906f239650823f1c18f28410dce1fa83728fbf1b5c3b447dda0ae0d9a3edc3f30dae4c0a3e2c3e128410dee1f0837a8f571dcc1e594708f531ea42d987ab0f8a1b1458c47c58d3a509a3ddc6170f5b15a48ef47ab8b621ea63628afa8f4b192c4414783808e112ca0a80a08e87031c3889410872f0e5c3a1477d8ac613244fc85828ebb1cc430986df8dca1d9236dc6830e4242f236bc77308524dec3b346c3834a06ac0f785da8d6301748a946ab8e621da2354d0f70ed11a160f88307080d19c608b87b08cdf11fc336d1a7279d19a60f3821301b6101a31ac0d501be084a302c25320e1175e09091388ba30e742f681530afe1c542b285672565165608e81a68b2704740f181a68a5f040c28cc055016d125e35c82df0a524a12003c0071cce125c348868b1ac5125e73384971ad5142e043869b052113663819026892f399c34242b3806a0abc159830513b1109e1df85d6882f0a9c1e782de87935154891436d82aa0db21ddc45d0c690ede1e991ee875b0ccc1c6814f06b10e2e199838d23c50b2e3628d3885330b2c14c8d3886f70a4c1d842cb8e460b2c84d8d1505331b1414c437984b63e5a028c05b00a206221bac333071a41c218bc3d904720e2a179c2db05c21d441e790d70a090b2e179829905960c5c64b437387a60ccc9f38389219610a21b6c23f00090c5e18b85ef0d7a1b1c66643178ee21b9437387230e4a1af450d8a191a322f4c3079177080a50f407842f385961c846a586bd05310b2e39187210e4a1b7437186e1142e35345e88d3b142a345c307877122ee101407882cb0d8e332c2f7863685971c842a286c719950a660548d3e850f02640388309249509ee29084f309ad098604c852724a500260048ef91dd60ae477a424f8a82402a126cccf0d96351a125c6c70d8a3322124c6c72061091e38687150701032e03880ca832b1e6c3c787e910fa511c297831482d3044480141618e3a4e2a096c457287d04ae26886b2824b0a9c35c40cd806e191c15680c789921ae2061c0371fca11548bd40798e9214042838069820e02d201cc3d12789003e1859256801b04749ee400980123e7415f8f7480130b0415d8f70800f28247848caf1965000e0018009021a3b241748ecd05ca3b1c1758edb05ce3b1406894cf1cba3b44095878f02d2538a001c0031da20024287923c800b0cd49fe4003800604ac3cb87ef0f1e20b436d8ebf03be3b5c0eb8ec100f2001c76280691d920024007923d000a0dd41bc8ed1001a3b0c01c8ec7044a049201cc00901e635b4039400d801248f436d8ebf01ae03540078d9501964f5476740058012000c095878f0fc21b6c75f81d71d8201e40038ec500d23b2407980db299e39740078a05001a3b1c00294e0801b496c1039216800b0864854400380f2001c762800300d23b2436d8ebf001203cca678e5d00ca425c01c8005008200fc3d48ecf1d860d7c06140038db63afc00480f301b6533c72e800f140a36540478091011a031c001800d1d8e3b4c7608075077e1e3c83b87b50ba605849e59148800f002407980691d92001c20483170255001e0348ec900f21b6c75f8009299e3974066800703be3b5c91e8ed1298652e2095c009247a03cca67913d1cb9001e0348ec90db63afc00480f3299e397403288672166425c452878f0fb2001c03e824908d63b42066c6db1d7e002407994cf1cba023c04680c71d8e3b0421387dc80f3002407994cf1cba1b6c75f8ecd03ba01e496c8ec48187087400480db01ae533c72e800f04be195440b8ed304ce3b444498ed880f31b6c75f8ecd03ba533c72e8065001203cc03c8867049d01e636d8ecd001203cca678e5d00f204b47624079801201e491e94cf1cba023c7638011000603cc7f08ecb04e23b6424e80770f1e20b4a7f40799d9a030c7628079019a3b3c007808f1d8e08940488ed30012035c9f28ec3001a0d7c36d8ebf03ba03cca678e5d02c2422c84640cd80f2003436d8ebf03ba002491e835f0db63afc06687b502c10336a678e5d0f1e124203cc6db1d7e077400480f3299e397403288670f1e01e406684911d9d033636d8ebf03ba533c72e8065001203cc433878f01ae03540078d951d960db41b980cb1d86535c76840cb843a10ea061c6db1d7e3b340ee800901e6533c96c8e5c80f33b54087800880d3043400440138b5a16cc62340099da2002406786db00f100260098ec500d23b54061800905ce533c72e94f909121df200bc521002d030e331865d01863b6a03cc0691daa00240098ec505ce533c72e94f91d7e01e432a80cb1db6))) (q (q (ReplayFast.packedGroup 6 0x26c399814107b20f3c3a7941b1a323b5c11382da8f9f1f2c81e8891069a0d4437d873f0c9a465a176d0e107b20f3c1768b3b0b662ce42db8b3522ae2cdc3658b3c85db43841ec82ed0f8b2e143628b828d4b417c83742ed9e320f6417686a50f8a16dc5aa47c5a2ae2d7c3658b7c8d4b3c641ec82ed21c2225a176c2ed07b20f54098874b031e41bc3e387cf0f9a411485f8869103e16cc3528b47101a17eca288b270e661f143b4480d8b92189c2db84df16851a960c7840f08260f841f383e524d617ec2db85c90c4e024426f850d01fe1bd4497880c85db43841ec83dd14d616dc2d98a6514d2455c352421b900e0d9a098c2ed21c20f64098873d04362d424d7cee1035207b48f1497b8d8a29ba10dd0190435225e5bd85b316d1218e3628b2e843704c410d83d905da2ca487085b3165520569b080370c8e3c32352ca6d0d96299a098c12f0ea247a487083d50262086c097873d0d4a2e8ca4c8b568fa74f042e346a587aa0f7409890e107b22d221bdcc4d0d8a3142098c37b025e086c3a891e9026e04c42aecbbd0d8a2f02098c12f293204c21bdc3dd0ea204bc09891e904360deca4c8a7886f743841ee812f0262086c2d9949914f50d9e3a586dd25020dec90441318ea204bc8f4836721c23c641ee86a5153a16d46798aa9031e19a43528751025e47a41ee90e1153a16d45548131026a0d9c10d873d172a1cec3a583e107ca4a0415b8f1921c20f7467989df13c62aa40c7874b0ed217ec3e9832d036a026c40a841310361fd440388530ab92056186874b0ed217ec1ee90e115523c64679818f079e1d3c40a91c51fa22024405822d1122215c16d85c7060a155437c94fd0e7e1b74379868b1ab52056186829305b608b486487f30ff6411444c85c70df21cfc3798cfe8fa70cb43e587c7207a411485f855da192171c2e483b50aba1a9c10c927e8d4b086c39e90e10ea204bc8f48b950e763c641ee8367065a1d2c15b85b30b6e2a6464189af026a063c33483e107ca0f9c3b485fb0d4a104c40a81b524321f2c3e386f9207a224482290bf0e7e43242e483b512f61a9c3e94815861a17ec1ee8a991e32320c0c7832d0136205431388630fea201c864938f0769205637a8c8a8d4b206c40f87c910a621940da85c90c4e03e482b4669a766103a2bbc73b0ed10d9e3a883cf07b20f74870821b025e47a453994991029086e87083dd07b20f3c10d83670b662a2409b8b3a86cf1d441ea83cf07ba086c392835f025e43843a591e9181615dc39f83670cd2517a1b3c35f079e0f543a583670bf6447c93543678ea20f541e783d907ba086c1b386a50c4e21a441090c708251a961ee83d9079e1bc47ce4577843643841e7874b07aa0f641ee875106ce302c1af889711322194410840f08260f84a2f87330d5217ec31386f51f390d9e0978a83166604dc8f48bf0843743841ee83d907aa086c5a48367043604bc3a883d523d21b146264367a1c20f541ee821b025e0f643a891e916923142176c75128c1086e1f183310e4a04bc2c38751056e47a486588071fc650842078981103a206468b88010f6e0d9c85a82ed04360a6c35e86a50f0a15dc78c90e7031e33da873c3dd1559432e1f190caa1c30f3c1ea874b09fa42f286bc52909a5434e1f183312669432e40d840ea18f1bcc7ce50bd8e66183c3b481e70d5113f60b984fc986330c43608c04a1531b144c350978066008c0ae5093980a1b2c615508d8d8a1b1c600507d80360094036907ca1171b2c6225089988642163638c729f3f0a648364c39831e04dc7cf487790ee30e2840c87717d92e6e0c7931f219d2c96936942094e72c945398137173541f60ae8188a0e308cc11d8036a0c31584902505789d6143444e502d83ce517a80cc12f2931314e81e8c52a0170f841c04c5398a6433c5a7500787c650827bac7510e96185c6b087330ed23f347ba4a8f951e16c45484fcf8d8a2d8a188c4c906213c8e36286bd1e453f362b487510c2e35848cf91ec9f3f4e0c43c4f9d981e2a3409b8b3e9e1315a430b8f091ac13e5e60693af15153e565f186bf17d13dd60f686a89ee31cbc83994530b3d3ca61f792ae9e4f3e7c2ed4f198c2e3c62791cd551ad216cc6824f198ad21d441ee83cf0e9e480c8cf901127ea466a784c733233e167277ccc0d184216cc6164eeb8e261c3c38a82271f2a510c33a46c38d861782770c12903553b6e7e68fca9db3458c6a74ed78282054401b489b8bce226a444c10f11113ab62418eac898b1314a0f4ed5879e5132769c0fb00f93b462f292309d9f144c8814ecd8a2a4b12765c4dd29d13b2624e94d489b317bc26c4ec78a1e424a342c3770d092d162f98b449d8b0e74a3b40df81be483a761c38f28e53b0631f945a881752442054ebf81be51e2755c03b288d39de29091fa9ccf162c9eb475d8ee21d72730c5e723b514be0e4852e8b2706ec2c94e5d81163b820d6c1eb0359227e083889e9b2b17b42c24d6d87fe4e02467c71d119d0e1639083849a9703ec46b40af8bee02ba0d0c61b03410d861b0934c9327264c1474d3b82063d0a319c1030c65346602d90609a2f075ca1c409f8576027a666c059086e13dc23141c58a425062069c1ef023a07140694ccb8bb24062657c3050d5e470a64bc47d2961311e3868e7697a72f4c244848108f63aaa5e9cbd3092a) (ReplayFast.packedGroup 6 0x19fc9f84a35965228d259cc0710b22505a59bc06f166e164479c4b2b96562ce42da85af13a92ce64d985a913612cde038806f166d1d163a28063136d2cdea0b8f40966b01bc0388c470c1e4772599c7352545269e31c9318933f269c362899e9657183c9224b2980e218fc593c6dd21b52c7602e931c95f30a9c8f083c50e121c4c3a9875923911f6e1e583f326261f6a55fc7230e4a252a54ecb170d9e336a54bd2290fbd2a2e5458ebd1f663f62544c15307360b1c0a983b71dba1c542c0857f0be60e6c825833915121c6c9f288b70e261c3c38a8a8f12712a4613390ba951f1acc35c8305286d2a2e7318ead1d692a2619b8edc900320049cc4a878e66167a542c0951f592a0e6af909519fd29ee89284068023529c00892de94f31c5c2eac5d50a4e328a53bc51d08e5160e7f2858294eb1af46b44a6d9dae1602533ca670c41113e2bc804b089d29ae3b893908adf1c5c2b6c5710add15ae4ee856b0ad915be2b7803694d32fac63d83e31869299e3b8876694cb010c0d892348a6f144c37785369453043420d832693c707a431b49df8ee24e2467149af88ae25b62a084aa89ff13fc7a14969824a14a48e449519fce357c69b85a51a25237632382a50d69231e1e782a705b922de1ec8a2890f714a49da4877812e3a2a42ac08d21bd211e2c68d16877b07b41de9432907703ec95891ae905319143238ed6903f1c6c8b0481587e60f2c1e0480586ee1fa23fdcb190d8a2c8a3eecf1500051f4e2c88f888f9f2c74591868116311f1e3b3937b0ed11e8e2c893ce8daf407c68b469d811e0b9485945c99d9a20ec9e74389915e0fd41c486d68a0b141443d85008aef1b343658af889c708b486443e78a524a0a1f2c2a50c8e2ea21a7c7350c16338a0d5c3dd03550bb620193908533062c334422b867e443a0cac2a502cf191c11541318ff60f740988167159e04c43fd83dd02ce1b145644167a1c204c478c87fb0f9e0f3c0b38c250ea20654271812f0531065661c8d4082cf3c643fd813102ce35240988f190ff61a740b3c167031e1fec09883cf185a1b1461a41678f9e059c09b85c902623c643fd83cf0e9621e43e587c70f9a40f44239045217e207c827840f07c2065482e85fb05da15dc5d042ed869e0bb48e24195a71a307a0b3c1311e321fec1e787a319f230440c783cf07ba3c6409887fb07aa172460887d3072626bc0b9835f0f9e43842c3874b056e19a479683e707ca40b410981090206043c0b380f306423a1c7718f610f6a3d5c01d81948fa706dc5e147a38ea215848f4873302ee167a3a0c0f70f451cbe6a4869d8d8a35422ffc7dd081d172687083d50b92319c3628c6a8b933c641ea81310ea21d2c2e48c650fa631242d888768b9304c41ea85ff18f60f5409885c90bff17fc3a587510fa60f541bd45ffa1c20f541ee87cf079e1d2c2d885ff0e5e1d048408c390d3a2a3a2ffc3d502620adc5fb87cf07ba2a5c0c7857507b217fc9d683e10e961ccc69e905d18a621523e7c7cf0ff71d2c4a847d38ac23dc23e7c13107b222fa353c1ef035117fe40587cd10f117263628c7489c74e146a04367a09e414c80342ed8ab241748de857b0b6217fc35384e30ca201344144299a3d234020dbc3e3100a401a0d5cac90d8a2b3a098d0e107ba0f540db8131035616dc54841ab836e16dc09881b70f9e438478c83dd079e0f5462f818f0ea21cf4399847716ae15848f481410356167ca2981791eba12247434131836e0bb43e7832d02623c643a590cf0fe6411485f83670b6e172414c906c8b9306dc2db90e10d261a446ab42998df21c7c14c818f0fa60eca1b3c1b721c20f741b385b70b6a2aa21b3c2ed02621f3c86990e107ba0d9ca2b8a7a86cf16dc0dbc2ed0f9e04c48708f1907ba1d440db836721a617243fd88dd230647a48ab8969102a231c36588b692d329dc3658a7c902b3ca48ab845308b6050440a893891bb515c53a47fba19e1fd440d87f910ca1f34207906f03720f843fd945717551fee3a5915711ba2f3c39d87fa91bb1b1412647fb99921da427588dc8b930bb409887cf06ce433c3fc87cd036e3c642e4906f0ff5172609882ed036e3c641ee85b30f9e172455547fb8e9616cc86787f510361fe4432840f1ffe0f8439987690bf6189c37a8cf68b93433c3fc87cd0d8a2ab48378cf686cf06dc1ea85b309ce0d9c1bd44e7987a1b1461f436785da04c43e78f1922ae433c3fc87cd07ba0f541b38a9320de31821b3c6c5211506de17687cf065a04c48708f1907ba0f543a5836718ce2af464e8d39031e433c3f987f9208a42fc3e683b3200e06dc1f08bd70e761da42fd85c70b9215642738cfb22ae33421b3d0e107aa1b1463586c505da1f3c09890e1219e1fec44c91f91ab60bb409887cf219e1fcc85f86bf0d8a438478c83dd157e0d9c0c78d3e86cf0cb49dd8bdb06ce35723eac365214e1f523e7c3cf21c21f3c497cc230d8a30823e7c3cf0f9e43842d9873d1df21b1460748979fda27723e7c3cf07aa1f3c2db8bed22ae2fbc3658bf28f9f0f3c1ee87cf0b6e2a148ab8a870d962a2a406d15712711f3e2db880d079e16dc17681310f9e0c34209881b103a1fd4448834d06a21bec39f864d17fa455c434d08d18551f3e8708f290f9d20361e7896922ae25b23e7c5610ea215f48f483cf05da04c4a2b87cf0372)) (q (ReplayFast.packedGroup 6 0x45a44dd857b0b6626c22bdc06d0af516fe1d180248af74b3c5e9435b86fa0d6a234c71b240d0916012807100da0c7c1224413841e00921f7c33510290ea62fc875286fb1c5473441398bce47c2072c50f08d900a64aa86cd11a5009609c839300c626dc012822d00520df409c839d075203944f389f3122a27bc3468ce881cb009409c827d00da12bc22b837d045a0e741d48a35083e03942bd86c50d0e33a449340e5948e1b14517402587de0df409c80e501ae0614109846923ea04b4734871501ca00940d38139075216fc20f899f00e201b4313867f05160c34209881d1122197c523868d145d197e34391f91475189e392899f1aca1cfc1f083e3113220842bd899f084a1b14479929712f916fe388870d00e24e72234c02906fa04e44f783a913e6189c4f98725133e27bc6b2873f07c622644b7882108260c342df88b913d90fbe09c83a9083e0fbc014837d133e03a406b806d0e4a11a499982050a9e12c433f8ff088d31c944f784690e7e189e34689e688d3267c44c882108250fbe01484690b7e4144970820513760fbc2d693088b7f26344714469861a039c2bd86c508d115ee51d86cb139511a636389c681cf0f74234402981ce00a41028139075215d4515452d8d3612ba073c0e707de107e7e38a5881cf2ca49d88a06805304e41ce837d01ce15d4392899f01ca035c109852d005219fc39f8d65111e0f843fa904f083d00a603680288a5b15d4036852d0b7e04dc2bd892c8b7f01b4464857b8d3600a62588541005114b64cf852d11961a1c6b283e122ee16a445e452d933e04dc49886871aca0f8420fd1770b522462073c37d0272107c1d480e6886b030403b40e78272267c46680e7073a40d449b40e7919a195409c830d135623fc1ce8937026e413c3fc87f50f9a206c4cf88cd01d2039c07280d7042606e40d9840f0ee2026c0c583e107c6262446392970dd2349a20fc57500da0fbc526869b005212c42a0900887931dc4995437d87920df44a583ef12c6257c20f85410869107e03684ab0b52251c22b843487df0ea409c437d8792161c1be43c993760f244a592c1128e4aac2d98962879326ec2d692ab12c50df65a4894a858f238c36689e6848b08e41444139879209144dd813906fa107c122837d13760f2409c890f01ca035c038806f00da166c16385fb042604bc0a5891507de167c62389470e4a0cac827906d0ff219fc43284b10a5a189a1bec0e501ae0b1c0a68212848b243c038806f06fa09142bd8c4728ae270a2bdc3c906fa091432f890f058e04bc2df8abf0af516fe102806f00da455c956859b0e3e3aec2df84b08cbf243c16381531232455c488424586fa0f2409c89d5166a09121bec06f040a0b1c097899f07920394038874510fe054c455865f1286240c1be8c47144e0f84a598909281e1a9448f4943921e267c0368b3907c235942c8858d0cfe3efc75d84b08cbf21fc487806d0cbe3aec9e184aa90ff04e44cf80e701ae2454599894710fe2cdc59c83e30cbe2d544b7487f8e3a243c4cf80e701ca0f842038d65079a19fc5a3474587921c8c0378205058e04bc1a3857b20f9197e0378f3b0b163cfa2dfc67f20da0cac9d2457b933e01c4037857b06fa1cd41f08383081e0ca4908457b936a243c2bd806d0956115c9d2457b921e15049d244358d8e250a1e4c139121e11dc3a2807100de01b44f982c7025e054c0a689372012188c1e48a0b0af6258c195872b209e1fcc4ba83e116723cec73d8f350b1616242df93a90f0a212c75d865f086a20b443f8f3c92eb04bc4cf87452076258a2bdc14d119a054c49b812f01ca01c40378c47144e52cc4c4940f219e40fc50f43c9858e053449f90088273243c3a2899f00de04e44ba893707922cac163812f0af615642ab8a1f1416181c2cd457b881e01b440d88450af6110c255854113a2111c5204b2b8e8a25d409c893700de01b4963900887931c74072807100de0f841be896307c626245fd83cd1cea052c2ca93a114160f242d289ba8793039401283c892eb16cc4dd8575168616a4122c2c71656052c037899f01ca009412283e116a2166c9dc83e312ea1dc4671876b0d5639d4740870d28aa165473785da96a30f844cf80e701ae2d444a583e312ea2d567928e7496a30f848bb4245921e267c038806f00da2d5479c8faf1f0a3a6c5a8867f020212c477d8ebb048a3ed25a8c40f103a22445a84b55933e103c40e88910e3a243c07380e5080e0f345a3867f16a31cfc6b28abf1693183c9dc4b4780da18b42584b438b6626ec2ba8b3316552cee1f1840e827301bc0368139068e15d459d85b313762cae0378b2a96772cec3a283470aea01bc505907d040a28aa59dc99f0e8a0d1c2ba807100de49142fd8b2920fa08144dd83ef0b3e311c4b1904f0ff21fd4432881b0c4e104c37a8a58965349142d9860f137526d64cf807100da2ca24a0c1cb2245243e4cf874522d2018c038806f12820df462383e1136a515c4d98723121e16b44dd490f80e201b4734812f02a6243c207881b103a1fd44488351277a1cfa4dac745128201bc4da91689657081483e49b5966626d483e494180c625043a2916900de01b40c48b3b165626d610289b49657018c4a0806f00da062459d874522d22cac8044b3b825e1d148b48725133e01c40368153121e2ca6195906d204a) (q (ReplayFast.packedGroup 6 0x274600d8ea6910f006c4434889803622223efc01b0fbd174600d85d084c3006c13045d78036175a4e5c01b13ed271e00d90a28877006c21d49c380364f92033c01b00cd003e00d800e8187006c06149bf80364fe24dec01b267126ee00d9314936f006c9b349b5803644124d9c01b288126c600d93ee9357006ca24499f8036323a18dc01b0635263600d92289313006c850497d80364ffa4bac01b26f525be00d93e8902f006c40b496380364d7a4afc01b26c5255600d934a9297006c9b049478036450a4a1c01b268124de00d930c9263006c88a492d803641023d3c01b0f4d249e00d9254923f006c91649198036490a466c01b1e0521e600d91b883f3006c0fc47cb8036441a1cbc01b202903c600d80f08607006c7f54037803600da0dcc01b1fc904cea4284e702661dbc38c80c70606247c0dc8ca915422d6c09b88f3122223341e79049054e0b1c64d92fd195a15649448bb083731b14181891f123204cc3b780c7193a2a7c5ac8e5f072e1f2c43c81b9284e1af40c5809b079e329c46392ff061a40d45d74397a07a413c2d28baf072e324248fc8c9026524665048132860704cc3b78719018e49e446683029157191499343038e32031c3b79279115504ce181878b02664254362830382660c0a487c335073a4832099c8650266183c84d8733003617bc48786c5137a277a487c01b0bde243a48ac5712391243e4dc89de919b1b2c4664133921e04ca488c6bf0d8a32c2487c8cb0d8a16a465948e98c16477a465c6c5192904ce65585a91921031ea42813310ca17a406388cb1fae23a409980c710ca232c2f48fd7284d232e43280c70ede1c6409988cb121e244465085e90ea63dd42d28c9492231b144658c9d121e04cc43285e9018e1dbc38c87531eea1694648490f90ca031c3b787191ff223a4063876f0e3221947fc94269197219406381330bd21cb420f481da322177a063c0c70f16232c40e81331916243c84a440d881a0a4c1868fb0921f17a42d4841f0e663252484c7351211240e3868ed0903b232c40e8c7e91971b14063ccab190e232c09988ab018e32a2471c3e31ac9031e3b8860b0bd21af4a138ca70992189c8ef85df018e1c347fd943519c522ae40e8c7c86073e8c64e42b5856a510c1818766866318fc9bc4133a90a04cc43288e311560cc2474c8e9195122ae455876f0e323fe4464890316b630e455049038e321dbc4648ff90d8a243c5ac4331866223ce36288e98d9a2bb2198d427195104cea42833110ca23cc646867f120623a434681330d1a4252474cc99195223a44888b589213006c48449118406243e61c8a9e91d3509c1cc831f047223a2481cbfd0d1a2ffa479c8f30f16219419888f30d8a4254099c5ef003626f42d4813319290dce39a837291e7006c198886517fa26e46558ca9284e0f544798b59065a240c5d7873512130fd450d490396b21c9483682031cbd23ce38e89f1119716cc64e4331866252121d9c0b305bd0cc619883b311961afc65848cb866221fe36283b399521af4653433190ca0cc443f88650662232c3628c3f076622f633f9469000d0ece3628cb30d9a2bb42ac82d117620ecc6568f6b0dba482426182a1062e2d6c1969095003626f4054906d026e07e455043b38d8a1b345768559070a2d6c38e83d913e242521c2c32d07090b461688725195a1cfc36e9209111e0a4c7d34331987a0cc465286dd11e50e3612d8ec0866332645fe8331175e32a4655865524921a7c4798cab0e42509c1c68fa30b5222f21c6cbfd19320f843ac840507622d647f98a9f0352063c1c68f6287630cb41d8873e866332a465583310e4a0f8c3648aeb07621cfc47986dd000d0ec64478899100e20841d983b1081a063c149830d1f622a7a168c7210c720cc416848ffa11e0b72479ccab1f4616a464e909b19210e2600d8735071123a645b81830521238e4658bfc91a71c3465185d522d923363628c7e91971b145ff48c9873e427245ecc9122ee3272455cc9910ff1b1464d4865903a31fc3628c7c903b1b1c3658ca88ff31b1455047cd879e2be23c9c2a725e204923a2cd35020a0c9a356c6ad077e5042356c4c90ec61ada352d1df1d221c44332c5e90992031ca1a85de8cbf006c2b693eb006d189e2f2860b0e221c2c2ed86ad0489033600d84632822068c06645f987fa4b722dfc5710e2d15ee10a92268ae3006c3c9441f8036182c47089df0489104e09f8142858f1b744df42458c16488a0a1c01b26a103a600d8235268219142b740d787fe01c6371876680df1b7488c406d8ece1c2c96540638bd213248ef85df1fea15c40d2402988aa4e9a012c01b02aa050a00dc02500360e9484e801a804f18ec332401b8036009418f84131376009c20f85ad11d21b344fe4027804a083c960801b004a009c18f82c6804f26ec2d9841e80370094101806f00c600a401280e901ae01c4036801b004e16fc144841304820f543b9881f0a9d01be0318025074601bc83e40638052018c01283d30e3a18b2014c4130052018e20f8025151200941cc8245137616cc16340299f42018c01480251d864eda014c0250af60e3c014457b80e201b400d802704820a22031c41f00c61c942bd888f0fea0cac1a5822d004a01c403683a3051115ee036873f0cfe12c2031c41322d215ec96089bb00c616b44d9457b8826) (ReplayFast.packedGroup 6 0x3d9a585d23b05b92be606e80ed04252bae39a84050c2a1da255fcafb0d9e32e2550c6911f55155e2ab939e953f1b3c6604a9788a6258a536cc93193d27ee38885da8d871d4436149cb8e36158c38b49af8bb61d3438b4931a68a33ea372c40301e11346268893082b7056c37247398be616842bf857d08aa27522d0c5f30aca06e44ea845d0b09160e64885a9190d1346a27857e87070cb4116906a8103158c1c1407189a201c4519858280e3020403884d10e7a001c341868d0e7a1684685915713f5168634686830b66356a268c0710d1a1344341873d000e29b404385a11a161cf44d789fa8b431344038868d0d0616a469844d1952e29b4038868d0d2213442d08c9489a301c4346869114da096c39c8a330cfe0e4c19f85a10b52322c2688e6902a2272c9b74a97841e29b2542c5551cd129b6038868d0d0602046ad85ad1a6127ee3658ce093a722bc2958e8292231b3458d408180e21a440408038910f16a45b746e78d9a2982040c73904b60e4c19f8a33267e19fc043828d13ce0e3458a4071946602042c180708c1f16d4683458382e6083499888868493183c4dc4071849234b4488824901021cd439e8583000e1dc40438a330bda26bc4dc90310c261b041c28d67080601c2372c147006d160e040820f049234b44e986e48493020434385831a521b9c39e8007010e26bc12449df837227547344583810228cc3ae8a0b13be22bc30a858293bf1a4c01c89d38102168650585a0870b07f41c2441f8bca107a2d0c739146619fc12d933f0726021c19f89fb051a279c2d0433f867e4dca4dcc771137124462d48d068dcf16a468146e58b5e32a21f8c6e70dca03c21c1c71b25ae44ba18cc3f1071e48fa040c0810632355c3438d5286331cf4040800712220c641bcc6bd13a5020648880811aae0c642db8ca8863329044ef893881031a4c01c891107264cfc12d8739146619fc1bc808113f60a3458a83190642279c078840526b902061bc933f04b61ce4040808512960dfc1c1840322f10de6372837894d7082c07843ad847a0eb2488c73d0cfe24441c6800694b332743498d56949b1b245814a478d922bea513cd570d922c2a4efd157140d24464ef8911148e1cf433f838d144e0922523c91113be515c5034a418b66341a51dcec11d4651d2513d157140e1a1c2d68d288c1b18346964a078b5a34b24efc67f13bd2446488873d0cfe341c3438d0304b63b0479149118cfe24442d989df9aae1a1c1c68d5292231cf479188f38b66355a45ec3cf272921fe097917a90cb413c5c547f98bda409a1b6c36d01660fba3fbc13720d9031e8d985ca807300e406341618746470201cc03911e60f540b0478ba88a1d9a063c0c71951139e39887da85a3082c4f740c78072031c38d8865284e086e2f9902882c300e43b980c7103e219201cc4e7255605841688b5b196632a401c821b000e1b3457682c71221086e3668aed079e244415382c725fa32b45d88721043633a2168c6c505a10e1610680f085a30584655803910fe509c15383cf058e4bf40038ca5144e1c8410dc22d1fe20c3445c416180721fdc063403989ce4aac10d878b043600e40b080c70ff20b443628bff070a326c1d8c5e71e110e16063818f036e515c5d842d18d8a281a10dc03902c2031c5fe8a9f195632742d68c9104362ebc0db818b031e503464c421ba8ae031a0b0c0c70e361dc42f6893f146a0ec45ff8ca9196602a464a8c9b0ab623cc488912302c22d6c45e832d12221cfc1688385111e2ec410d8cac87631b141d849b993be1d921d8c0c7146a00e45fe89b9153e32ac64c818f14762d64432887f284e22f419680c7127e32442ad8723137217b43b8873f20da0ec4447812f07c20f8c429857f175e171c38692810bf6277a51dc5d1018d28d62b191f5145f464ca074a2b86320c840784a2799562d646748bae93fb036c800476d8e621b743b649f78e3640a23b7c19706351b7e30e80f087df17d48fa857f0ace07da1d2c7330c3a1b7a1c4c3d712110db62fa91f50afe16142b385651f3627f2061c76926221d9a01cc389018e030c3b780388187031c828838907a20e940618ca113ee32ca061c0c707120f441d290510d8a0fba002c3d10bea02cc0e9819b26160db400282370185286e92f8991845a27421d2c5f513210e2650d83890ede0e940634a1fa836118a50dc3890ede32a40639189284d282e2018a6a940f32844fbc5ad19290e2606385f5071227da4fecb1d08c521862648f6a871305348ea91f5262e159c43080c70aca159c0a685f508c601641c481f693ef08140638cab193a16b497a49d1a592039a430c8f307ba02cc0fb43b387ba0eca1f7c3ef19551346388936e874b4624479438987ba23ca099c0ed0dd1031e063813307e6520c1c483a513a10fbe64e85ad19210e26063813313ee0b142d342f9a65a1d9a028c3f329060f2c1cd80510e661f7a162c73307461f6a028c3f329060f2c19a838907de39d41cd903324361eac5fd82c500a2087c17c81fb041604fc2c980370562134443049b5864a26d24fbc20f0265160e10880f08037006c2c14877803621da4f9c01b150927be00d8a968adf006c2b7456d803615b23edc01b0fb5277e00d89de93db006c536456b803615aa414c01b10511f1e00d87c693cf006c83849d580363b5a430c01b10c1)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x17dc1ee80b303a64c2c0cd8bfb053e23b40bf85230b35219643285b31f51219667685ad19f9052e097814b10c92a5610280df152a414462785b318d12a5606f8c590b5a0814634435b98e2037e58a893906b604c406f871d152a27c456685b31e91037e06f89390e4a3db419c873f111e1fd41ad8b3b167a17bc5668c9d1715037e06f890f167b2cf439283390e7e223c3fa8f4d275e2e2a06fc90f12720d6c19c8ca10bde04c44f8917701be0922650c7250e7e223c3fa8acd0ac217cc2bf8ca122ae32c62db8038967b24e47b68ec506721c9439f88991042223c3fa8a1b17152cee39e8b3b0d7e238c77c4b3b8e4a1cfc44c8821111e1fd42b085f30afe04bc82786bf16762cf25d1d19917452a562f98a9496af15849d347f786561fda1adcb5712720d6c21dc6bf0d7a30221adccb102a61afc58a8e690ace1c54386943f025a1c741ec835b007208dc21d85af140132c65dd8153025a32a2002c153025a0f6c002836c995b32dc2d68cb497771af47f34b738ab649f25abc339195a2d5c35f8b7516d716a45b64b6796e62d9c2d68b6a96af1c9439f888f0fea1afc4988205159a4ebc5dd458396ae160a656c6bf17161c9419c873f111e1fd4827812f0d7a24e46968cab825a3292151c14d079e4c8c15189d499531afc653cca51a3e16dc6484ca58b5e00e227cc4f90e2d0a8e1a082a3078e40ac2ca48938ee2115c449881e994304bc8278fda993f1c3467148ed9de2205c4764c9da8c2413a64dc5f10491302e12480e318151b7e30f86de99333e646824c958fa208c2649cfe105110bee17d825e91271504902874b236e531c4494c878aaa15fa235c46b1f812fe635f937e919f03d464344138e32233a0adc71502b5056619a8412800b056400242498e660922532c0f914c914de07f8536813f03d404f443d8a4e10f227cc70f09f101465fc80508f270f3c3c94c8f8ee60dca514c2fd145113162f484c495d71dc45754b458aca2d123ebc2e70fad125e24b86b492df520c4b74c8d8a3a3de24dfc093137d32260758d6c990f011c8b9485d83b62172467cf77119d19be020866e8efb17a43be4c83893a42ba17ac2f51d2931fe2938f72937751fc4dd499fa626267a013c727004d0de67ca86c506f131f61e7846895533eec7e084791f892a9e55485b30b5a2a9a632c71d162a0f6411c839d281622dc0a78939114625f44f88c7d18ca00e263ec69b08a24cf2632cc65191131de49886c51fcd31962da8acc98bf02ac7ac44f98e2a13e4a0749438e2a159c2b2894306b12a0e39e8a8298ab1dcc1d282d082b70cdc0ad83bb12bd246620083ff12310f0e20083c30d5525f61ce895f12f930961cc83d30e2a159c2b2814297db06e47344be19cfa18744c64b7b87e61e2a503cc2f0d0630aa1bcc6bd17c10ce61bc8c550671123e2f883db22450de61bc8c55091e281c49c8459a6662fb422c8c24940f315419c8a0718aa123c038867f010e0e7462f8a8916f6036c086899298bf3154612cc250b66523a4bec97d0062050a168c73305a13156247867f127215048264c5385a6484a625cc730d0631da624cd2d0d0634c261fc773187b207c49c4413873a0f342098bfa8673281c2478339010e0e74519867f12722c541ec920d116e0cdc0a790e512f90ce62478339140d0ede11e814f076d0ce61ce871d146619fc49c8b1507b208e4487920d116e1c54389833706723bac0a7803705be114473b844095972b2c3439458977716a45594a07940e123c33f904c97731cc420f4bb197722ec45dd4bb98b6616b45dc4c259aae1a0c6ad4acb95961a0c5634bef80e22f8c3418be696e716cc2d48b7297d32f6c2d98bc088b31cdc22c4a7b8a46149453d4a07940e2fbc2474a07984a24e4503848f22ae1a3435e8d550b5a34aa503c071091e455c5c58a0710061afc324864d0aaa3adc5f44a07940e355a612c48f127215042b5c73d1e46309222cca330cfe4cf481b845108b200dc0b6856a984b2fcc35f8c1f9a1e16cc6ae4c0ba2ee474c84d4c099a0e16a46964bff970a2dbe2d98b6e97fb1c8c3928bc697ef1c8c3928bca8d8333143608d3297e729046ab4bf186562e7a5f7c54112712fb67f3868d12612f66173940897a7116c02d8584940b15fc50289d4853f39d47408197053e03c20f8c1f10ed12f26392872117bd2f16864925f17392efe7f082d8976316a45e24baf804208cc9cb4931a4b224c25a8c72116a12dee1ce8b7a97572f642d98bbe877b0ef40f68ba3a4020d5a0aac155047a08d4012415587b646141ae815512bd00961ed802512be0d5a5bdc08702a606240f282128a170e8c2854b518e461c945e44a598bca2962585cb0b05b129663858b508c1f040c16e448f8072183c3488693091e16bc49f8d2c89f3182c1de8ce2891f1a442db8a588847108c27c8ea9091e3ac25b4ce9f1d42122c7de4b5f8ac217cc0148b5993aa47a25abc5af0b6a33aa307c0390d221a4c3074b558ee6058410583a513190cfe0b5833f04ca06225a8c7110c163c9c12240838642020c148416f880a05ba1c2c3850c2626e21b7c29106de0a2a5a4c61723412d1e3678b629687356c2d98d0a9673036c077854e950716dc5414b37821e153a59ac08707260a42599c5b30b5232fa595cc090b5a302a009c01318aa16a46254aa9a34a2aa2594c1890106) (ReplayFast.packedGroup 6 0x1a4280434f8d8a244214fc505069e2bac305829f0bca100c8df881c8ad30eb4199871d1f9a22ac461897c8a0b1cd4199871d15d6182c14f88e10c4e179440e856f1cde08d45d4448f891e23a423c448f941e1c742478051000a283c28285d102a6025c04c94a31cd114160288005141e0cc43b884790cca17bc85e8b5113ca23b42b485831812150410686370a0a21642fd84b50b8a3f742ac8cea93cb01445078771217a1b143668afd0b522c121edc70d145d05561ed85f713ca0552507ca0f144d2b965f1868717bd289e5668a270b662bec56fc6c91a0d2b3636285030d9a16cc57e4ac395861b143668ae08b2b401c2ca8fe295872b7c3648c2a8d532cac2d485b3182507c639087251755052e30b87331e12052c3a481f10d512a3e625868d0d0e31ba507c4790be60e740a9812d1332250c2bf4a07941e281a474c051000a1c741e689f1151d0cc639886dd06611996305862711d2199464f4abf8c8a1cc436e90db04ce19ca547c39d0e3a0cd487e81591156412c63b4a39951e1b2451c4a8f95ce1b145724a898c7e46b22cac29303161d0a158d2f7056216524e5c57113950f1e1e386e70b2929ee22b93f2856303ac15886e694731b3463946578cae35ba510c6c50d9a1a0c58d498b96261b246b1490180ba015412748e7800a31e2373c3c103da0f1a358c6cd15f91a3e58c86c91ad5154651385038d9a1b1458743279a6a0c9a265c6c50dcd12fe478839889331c5459d42b38216153a0aac1550c8a0acc4c943d38d1e2b0c68843b789320edc7ea84811fa50ef655f86cb0d9a2bc21dbc48d08f63f621d4d2bf05b10dce88685a686bb280c6494147828e08f462c88f106ba25f411a864506f90beea478d12828f054c0a3423d847a4972146c29105f60a321aec35d06aa053c38a870f0e260dca1ccc8e714710df635c82af0d650a5e480829713150dce38e8c59151d0d5e2a882238d8e1b1466e41fb8d961b145db414786fa0d5a028c77306e6083c1018051076e0f4c787897d00f2082c54481470732088c11c80b5075211441de870f0e620d5c0fd80ef0d6107ee3b9898d08520c740fd43bd8fbe27bc1fb83f914f612fc28143a980f22a24028877307a6082c1db897d044600d41cc871d075215b41de80ed1746132a1dec7730416021c59b898d085209e425842238ee60f4c03c83990e3a40cc38a870f0e261f7c4f783bd0996088c1d444cb8c32132a35dcb3714411ac607684bf0d6107ee3b9898d01e22b340f4876a828f3c3c3b983d300f20e641db8051041625f43228c8f0e1e483481981fb0852051c928899283f700d463841478ee6082c21481fb063a494413c80f1028e1b8435d4c8f8c8a27bc626c6e1189931c63af9039131a133435d4c558e661b8499d495f8e26264c4af4a9d99aa16cc65d46b188a21ac2516c9d713ea28b42d28a0c95171ae458a4a21895209fc2554993898e1ae2440c453095d1aee32286ba8ff71b2c6ac46b1928e4264281455199ce1b2c6b54447888e344a23cc4790d921b1c3628af488f32a7436586cd15ed108e3fd86c907371b346b5422388a212fc22041699ad61afc6b84147886e13342a784a880f30e6403c839b07a6051c1ab87150e1e05f42cf4147830601e6101820f07320e6c93a8c8f1e1e3154638839907360f4c2a8835706aa016c11a869f12fa01e423c828f1326220407784c50446326203cc3d3073231c40a38f0f18aa15441aa835700b61a7c4be839b046a175c906871d0d6216648ca8079151605a4211455187320f4c19b869f08f21dcc5454479876e0f4c5108239064a11e42a88b1488f30e6434f847894430e6464e831d144131561cd839907a631520a3cc7107323c3c0a34a218d3e2884146833704bd32761cc869f052131c654485490732117c6384c99a33a0d5c38a870f0b31322e78f8e6516d1321e08a93d3269932160198464964341e4590439b95120e6a627cc4f1d1d31c60ad803888f311e401c4c698be6141a62cc099098e25f22a8c55101c614944ec897c8cb7316432d865d1f8531667c486591f25313e7c484851f19313626686b2855f0c141574c298d6a1adc04c85708847108c01c45e380ba1192265c4cb0bc530967b48eef057e3dfa5e8c71d21fa0cd42b74a8b851e1fa4214442388462a2a408c81108512da678f92ea967b4b4c752447996d22cf20adcbd108f23ee475041478be60f4c61293a70afe11540a3815b02851f5e10b87d719092cf67528fc5090a3f0259dc71308810e6e10785a70736427223cd2b908f23a72566c2ff0dd12b167e18f930cba3f22541d0951506322a54ac735083d21b6436873e8b47168c626496d810e25b2476c9a3189a09242d1c5a918ad15a6509835b99ea09242d48d14853f1cd4122423f958e063c6a3423786121d9a002c00506f1037e9528bbc800b2c5406f835b000a0ce46b283e31851001648780df17160cac00289390e4a0ce48368237158a04dc64c42378e4a0ce439f888f17160cac836812f19d217cc09691e9046e39a42aa88830072192c2d78d2a846f2e2c653833919d217cc195872520da04bc39f888f0c96321c44142018bca448a0a5c5690e66168a002c0df0e4a0ce41ee8a950e7e223c44c87f5100e20840a589390bee02cc50d81d3171608140c58005200e27446b28237047e0f844328c290402)) (q (ReplayFast.packedGroup 6 0x1b140fd87e3227e0cac9728639025e2a1444147f78e7a1b2c8188051053f1b140fd87e301522a943fb8cba82b3257c4088731128e1dcc028820f08f224e43fc8f6b063e22e436e806f0e3605649fb947d053d2046408895f9d8611e2408c4790ee6082c1d18810928f251c1078479063e142c01c85b71ba9251e39e84791d860e8c4a3869f010e257a1b5c32b209e0dac097949692fb01c4572495f863e0e8c14483d5177d251e1ea831f241523a63f188e892871bbc9ed49118d9a1b2c568490f8dba426a41ac0871069204618f83d51f4a2ebc501881091db24fc5a848e9971a23263638b60906b042c2a646438c8e20d212ec64304b9230e38d930e887b1c4421e48b78c8a264a014c56500510b461d182d08b4f47542d3436d87ba0db2356c051225d197e3ef865e8d4b1ab43524105820a26fa451c70d26b121663638cd68ad30a9c76a8e8887931b741e443ad854e4f242b48147003e008c09c88490e260eb48f04849824a25a4269481d8d961b1454e47f99bae290436385b319711f9e38d87f88edf0a9c3c991f3117a14a43b747e38d963f3a3efc0950132177a3a8c371052119063208c308e8b348c53647178ac227b2380c25310691b0636086c70d7a330a358c5f5003e055c0fb425d867a0972354c617115d1a661fa87350fbd190635e86408cfb0ab44b146418d8e300a2e7c5cf168e2b5a313c617186d185609b8849275d174657e93af14c1173e36386c915a1171683692e5065a2e7a2b9cb850b6e2d6a2b7c18f16fd125e1e782a7092d15b688591448ad34f2402c8416898b06240f28174897f2c3c2db8aec85670acc581436183be0d82254c6cb15e50e2e1c58add0d8e2b8206cc0d9265112662568038891f0a9424b44478846154456684470b662b7a223c4230aa22b342d98afa887f1d443a5943c880f251c25843f7895e0fda075c73501d610143c543f7991600e21edcfe907b341642ce43cd815613dc1cf86b6875b40ac0d3439f8dc61b84078439d80ae314a1c5c6cf0d92301215ac22705690df63b983f727210dd636386c518850dce3b987310dba3dac03787670a4e0fe4310415982b240a21acc28d00090d5626485e92822177c388875725950cd686a8bca862f1b2c3628c0485671b3454f42b187b6107a11ecac1155e169455c41598b9e4492065c4a9095e1484159405180a21cc40658335079a43f41ce890f02b23bdc11e901b17f600d43208abf17a20ac2065c05101960e7c34c40cb80a20e74065831707b208f41ab8c7918b23daa18bc0cb251e0cc4028428d8ee21b74904806f07920a84146429f8e6218fc0378a791ed508e636286b080a32324028417192aa404a0aac2a7078d0146028890f06a901460288ec501964a3c0288ec502e201441ce815482df1cd40b74051873a05c4065805106aa0c5c1ec920d116e0ca409788a3047208f44be84c5053e1b146b78d1317d635441ac86390e521c021aec5ef11e209221accacf186a29a45f587e31aa10d56065842286a742742d3433f984631ac1f18bda866f308c6358f0717b508e61ec823928150cce6978d090b4a3562193c44719cd0996294876482e3099484e817086232bfc65e809d155d08de12f87e9046d0a7e5648c7517ca35243f38c2c851b1854203426d880e1e2a132c39f02e3032c1ab415b8d6a1adc32284d2829f06a40f681ef0ed1032e0658051062e00140a794690196014418b8005029e18fc36e815b04da436a0adc0cb0472014418b8005029e1a6c01c83d902e21b747b5863f0e620b845588ccd0cfa09cc0ad41718196014418b8005029e51a431f87310dba09c433e414f8196014418b800511460f6411c873d0e3a05c462f89f1073a0d5445b87150e1e1c4c19b814f02a625f462c895f189a0a840788265051a021c1b942658d3e114424c4171819608e41ce8c4104ca032c1ec8239073a0d5438988b700a20c5c00288a3053e053c4be8c4d1456187c0b893f4853f032c028831704720f641ce88b704ca0c8428c82df05260c3480d829f02a62ec400990cd0d510a7e065826507b208e41ce83550e2622dc0288317000a228c0a7897d189a07f45154265873a032c18b83d904720b841ae91868333186c0cc42358dc21aca0a3d3c900aa105a0a1cd570d96335209fc7dd1e2504ae61480970ae204ac01b40cb891e0e740658333075a054c83383590ea208d42c2857f0e22159c4a18817012e2a2a065c48f01963194088c63f04b62c9a074c7350806095c1bf40cb962a123c0388333073a1c7407490fd079a406c5fd873507fa4bfc742811d01960992074c48f06660e7439e80510e3a3acc1d680e9062208d414f8353027e04444558143028e18d2088c39d091e0eb439e80e9062208d414f813f06a60ccc38e811113ae051e0a3847882231cd4088426584ca099c5b484af00710a7e39a83330e3a0cfc0888097013230a435c829f0e220e2c3b191dc86230eb439a83330e3a479c09f831107160dd40b982531d46044461480990ec6404435c43118e6a0a7c2b881110e2e00d42b9429f897e275a088c571006e10fc1be40e9875a3acc39a833300a21c7414f85690b4e28b4088823501d215b409f816b1652443a088c087075a0ccc028871d23ce04fc2b8856f006a094c1448745064e0444255831108cd141639187211a5114064a489ca80d3) (ReplayFast.packedGroup 6 0xd9c0978137025a0bea19ac66523fe171a14fc0a90d2200e4346867f040200145f7863f147651b41ac86a4836f02a4346867f040200140f68a6f165e1c945c88b4d167e06dc760880904862002054c6c503da0804002829f066a02a4674822d047e1c9439f888f0fea4b9c09786cd0ba204b42f9803923d216bc582429f8d8a02a4392873f111e0cfc19a92e7026e33a4195820103da0cdc3d2812f079a238c7ce8c1d0be60a7a1e6cc6318a2156c2f991e918b50cde05487250e7e223c19a8ce925ce0cfc10081ed000a1eec33285e9100e08b409b832b0e4a192c441855523be50449ba861b0c32062c19b83cd11c616b460b43cd94722fd46288a2b238a1df414983cd05b50cfe05482010d8a219c4718a8c866b02a439282010e7e22640f68005066a25ec36286cd126a2d3456b82a7047e22dc208834313cd0cd610080a9000a07b44bd87250e7e223c40386c5036f2d3459f85950ade401a054c863036e02a211fc3cf054e105c05880ab116e024c49b899f0dce24641cf84c30d6d06de10086cd0bfe07b400286c5174e2b6c1e782c717ce47e444788990fea211441085770c862f0409785f308d22f6c8f486508153218c11f86c512c2080400281ed0e6e2f540db872101522fdc5f38bdb0dba16cc46e8b5f178106de5cf8a7f031e06dc10081ed0e7e41b4447888d025e04dc3fa880710a615749d685f30fee47a419a833e8e6f19943dd86a597b619462d68bca8c870d341a88329045a19322ffc6c514fd142e20b864d016224da100c201067219fc0f6850b07aa083c3b9881f28d2171e341868d1685142e100867f067251a4510421b86721a343dd8fe68403014435f82010e36142c10d81ec8403142c2e38201041e17163628c1e84030f543b985ff041e1b14100872517d108061ea87730d8a1cfc2e2888f1f3a1fd440390c9045a0c7c0b0820105b117fe1f985688b8f083c3628bfe8a17142c27c8b150d9a07b43b9871b0be6456439e86c515b61c94972812f025a47a41d1803906622c1458d869f08d5142e1078acc89f31b1421fc6cd15ad0d061d18087063e0f5416c850b19250b4626481250f261c44352429f8ab647a460b423f8d9a1b1456d41ed80a20a7c365873d047e0ce4346869119c2335401c85ad03da331214fc6cb020a1cf411f83390d1a1a441078ce10072204465d85ed17a60a7c1468240853f087ca3a423f91d204141168ce903f507b6043867f151212c42928b36836f0cb45f841598ee6315416841438e361584440942d0e6e088450a8036820b01440828143036e334414f810502862d840ac81b719a216cca2b8cb882b307b40828159047e001214fc5ad198107b6082814302b2310c0db8cd1176a1c9400285b3197233a46b28ff107c630041d682c315e906de02881b7127204140a187711392083414f41b7828604140ac8c4315462d840028bb5036e33042d48cb903da08fe33f873d28d240c20f6c4690e4a1dc439f92e7111e04bc4038e6923ea1c4446986b908f2336c14983cf1fc642320dbc73d036e243c81892e6836f04bc09b89ad197104d61a08642820b014408281b7026a24e40a18479075a24c209ac143020a1b1c09a81b700e223a456381ed0e461cfc44787f510a6302461590cf025e375c86a91f5049908061f093ec83db050c69641b7826a06dc0f68938836f050c36381351856041449c8071028606dc3b884690e6a02a451f8d2d09f21cfc14f823f1a8e223c2ad88530b8e17ec21f41b78286302209ac051103a056400286cf020a08040db87f902864a4c2ff865111da04d42d68dd691db2f1c2d68bd68ca32dd42d68b828bff30842d68c14836f08040ac881d000a1b1c3fc814317c6424c51a823f036d08060a181050d8e3022082c0511272207447481050d8e1b3ca2b85870286251c23c83ad17c604d4615410592721b1c0828200831b0cec3264105820a01c43638143128e23a423c8d070ca204dc849832d015241b2082c81d0d8e1b3c0828200826b434c09a832b0e4a0f8c0db89810bfe1e240c6934d042e32543db420182862fca082c143128e257c09888e91a0e2f8c09b90d31856041447687090401257e0a18b16928f050c56348ed820a4f243898023109120760ac814321091b963b8829e8c1304c41ef43858ee21cd41c280db053f2bac39a839f0eca4a0430986e48287014436286cb103a182414f81430b5a515c66248b9828616b4662481d927218243fc829f0d8a23a403880a90e7e223c44687f5062e1fde3fb90ce8ff30eb423c47f7a19204bc3258a85273d1826028881d0c1224e2328c33b02091826365829f0ca207b619d8479020b105c9e491e1238e22e4082801f03da069ca2a89690c12133c4fd465180e21b1455288e9197630140548137217119368e39069117115de09b83510ca2418a27cc71b0ac6296427c438d8c7e26da1bac69b07190a36163828c853f0a7c0288159000a1cf436583750d1a33546228bb716c616cc65d832b0aee19341d6878907c6301a1bac6cb053e0564002837503f61c9439f889910421b1423c881d075a103c1f18c0486eb05641ba8c44853f1fdc365829f0d1a056400288110ff232ea408c5a9121e331214fc7f7053e1fe63fc8478853f0144365829e8ff3056400283ad06b11fde39e86cb206201443fb88ed0e7e223c476873d2062))) (q (q (ReplayFast.packedGroup 6 0x11242a488cb1f0e249c7c5842f089215d40848477029a1464777804709ca112c412882b105a1e647558e8f02f23e243d18f34926f1f4c79a49278892246608489189197112408488cb123314842a748cb9196128c747844902123e247c589191f1e148c2a749198b16243e44089018a5e3bba469cc810b75232e224854891031224431487b9a2e3d42433c4890b22218e55a8eaa8893218c7c38b5723fa219c23b93a7029a136c2ba8f89085a05dc79a8c470b22403c7c78691104a212c22480a90b75219e7c4847b05ae16442c58f351f1e07cc99b486388ae060c7478f89091200e2422c2ff0a52444a40ec0f921a202823c1c5130a223e4c4ba8f8e8d5b0adc15d881c8a6f13a43c1412380be1ab2084c881108a3e1c29b80d501ba048c06d89271f0204247478863021e3e3475589730f1e1e6415b82c10576208c4218f691efe42ac8e18f930d421abc7658f8a908b14dc06a80dd0246036c4938f8102123a3c4318973056e0b0415d8f691efe017c358469d8a1a3e2a29bc10f09d63e32091c10f1f1a3e3c3128f8f1f12040c77781090246219c7c5412382123a3c01d8537021e3e3428888631e8a04347c081091d1e043c7c6851110c6037426d84e9108a3e1c7bf843709aa1a8409188d30fc9048e15d82e500d60a6c90f82151ed2270c469869d03b6077c7a881231e69211626d84e910f610dc7c345379f26232c0878f8d10c614dc42090c51089234e8628eaa919704347c048459d562112440c1031ddd219e747803b021e3e342888cef10c7043c7c6849b108b0424747481d8d623dfa408c7631f09200628b8f508ffb25cc1b282b705763da46578f7e8ff30efc7bf47f79b821d4a3e6c1d3052645920cfc19f0f991f76073830d1ffd1e961f18298833b0f7417082d9015a06723c9c0e7142e3ec23becfb717311016202894b21b91dbe2ac8137210510362f9801a85330a6409790cf0fe61fd485f881b081a453a14cc5f701660f7414c81d28edb1e4c76a8f828adf24ac2b78b830bde09243b68b750fce2daa2b7c5ad0b6616dc5ba856f16d91db649585ef04921dc45ba85a90b5e2db401c871b23b20652212c42515a91cee2ec93f68bff17fc5c745858e42269c8fc413f8b0a04fa39bc08f22cd18863108ad88db30f2c19d94a11211147e17b851f0db249ca2bbc73322490b3e1679146887b21143fa857685af232c64842cf8ace1c44a1f845d066d072e3ae8aeb141603c20cac5ed0e361dc422b88030a82224c0968753049e1c5431b89e3120246dc0e583df02060b5c16781b9087a0a1c0ca423d954e08f2380c06b0122145485946e7853e0012358c21f00a209021acc3cf0ee60fcc1ac85688d4b478438981248d3b03dc34e46998a1a137444546918f6a20b42cb851b294a0642332c4f10ea5197e00f8c8482af17cc0ab4651a14a0d42324c6c51819190e7c4851b1f1d0a5e14b8a548c1f0f5420d860f1615171e11085c68c432bfc09b8a628c0b0f5434c458580061f741608f1a899b063c5c0444193a6188445743e5867a0f92113c4cd08a611020b3c33d04a60884113816682af00a44b1845d02ae1612231d14708c616022ffcb990d022e4a2ebc33b238d17465c38f4716e1116639a84588b8f089c1d445a186760ff48e343e584660f92034c5f300d231a22cac61901e115be8ab80388abb2ccc656454380b60902263c5ef049105260b9873b293205242eb859e89830cf4302448f8a8612aa234c33b0e010676152819c88b717b421f41f78bea05341ee92f926ae475422d84530e22159c0dc81f7091d01fe05686b080c301fc03040b180765022017c01d005e11949bb40618162054422e806088ab1154263844088b30ff47424451952e26c221fc1b91409004e0098411840a02a21f5c647091d0d56120821f2269004e054805100261a4401c868d08b107c686c8eaa8027136c14f800501520d5405983eb00260534999836c802702a414f800503e21cfc20887bb002507c639e872503e22ec4a378b9488230a7c054873f111e223444c87f510421b145ff8be924be286c3258c6317ea31442ac939e87d70adc463841704ea09e413b83ea80272264410888f0fea004c5b38a1b17610d560548acd20a24ccc01c85af0b6e1b3458043358bee0f441aa924f06690fae752856d1e010d560cf8354833b17ac0ce865e879b131c228864526490f2630c84c084cb098413243598ede231a19bc9d90d6a0ab401b433589924d4a0fbc84903ee0b3435c86b50a52328a14fc2030151086e1ea831f12a60562100c39f21f507b600781b7925a1ad2054c051015105562218652815302a4348803904021a340db8683146600140f6821b053e0cd419b83cf054e0b1c11f88b71a9a08b44f3834302aa04b43248d0b0ab23ada19bc335053e07b41008005015206dc348803904361a34519867f144251d4398863f1d8251b4156928704860cdc58285a915fa0cfe2f985a114090cde93087f30ffa2d741f0876d0792403219ac201000a02a40db868d17220b1c21f429f8402001405481b70d1a2fbc36682c715b5086e33291ff043506de0db829f0e4a02a434880390d1a19fc0f68201000a0cd4a3a863f14763b04a36829306b2090c19b833f1fc60fac9cc433f982e16b4611433798b616b463543358d061a3439e8a8f159630bc19a8d4d031e) (ReplayFast.packedGroup 6 0x3a3c0ec801500be313c35688848017071474780151f1a002c24e82791f21002e0e281c1056e3a3c0ec801500be003478b8121022e3d4404a81151e6a002c0898f8d01f2010c08485d11d56136c27090c51f1610dc40b873b043e3e3c7bf8511108a28a47c98f8503c21cda00ac015038b003478b8121022a070e0be8f34802b00540e0c9e11d1d00560e08e8f001a3c5c09081151e6a045c7a881eb002a07647c680f90086026c0848c250f4e01d43c78791105a1e7491b8f8b0386149c7c48f8f0b160392090cf8d001a3c5c02180d30242071474741219f1a13ac7c68f890a1e07640ed80d301f2003478b80430212028440e879f0f4242c43d98843027614cc2ba86250b4a3e3c2398261024212947c886f70cb60bfc7c0412182420b5a0edcf8d01f2003478b80431f161384050879f0f6604ec069800d1e2e010c7c68f8b09c203e405087a11086143429985a51c7a3e220eccf8d1f0e12347c68f87001a3c5c68e879f0f6603e42bc9137002a14da0e2c4eb0ba1070e23b8109038a313a0e0ce8f1ed2331c7c0415f89ee04247a1800d1cd613dc21b805908cd04868fb8eef01f2034c21b8f890a1e05f42c38f890132042479a859b25b6149c13082e300224b0c0ee8f511f0a07b466540d389023e2204fc00d1e2e06c408b878f0f221f043ce8193001a3c5c0d8810903b607647c78f850a4e24b4466809e818b10dc02984a30ee901e62e08ffc80bb003478b81170a36162c42e85c11ffa3e1c02dce67264244da023c49121c61a62006cf8900ba3e1c03c80470c4611ec00685750bda15f409081771e6a1644a15884b105a1ed434893cf1a2e3e3c4008f8a801b01e402d8eef001a164c79a400d81a6011c02e8f8708f6164400682d70a822402006c59102be042403c805b1dde4bec02e8f87008e37d42cd86070c2204c400686291ea211847c6405b81a601747c3847b008e03147c6854100b63cd42c882d70c5e166a069c10900f2146477780c51f1a011c02d8f3501a618bc321405b818a3e3402e8f8708f6011c0bc8e8f1d561e3c4168e6700b5034e03c805d1f0e11ec02386230b224554419901d109a345c2de8f51020a04742e440c580ba3e1c23d8079008e188c287835301f2034c2998e8f108205e485893d51e69017603c80471f1203147c6889f1dde01747c581831d1e22042c5805a80bb03147c68f89021207047478489021203147c681c11d1e10dc2778079113e3bbc7c4805d1d561e5442681c30aea119a0e1c0470c4650ac46541c189460712062cf8900f2042424080c5108243140e08f8b038620ac77741c389ee1462062cf89018a070c240850f00ba011c31181831d1e03f495d8532838701e40289096838312048588927279d031603c8109018a10dc0148f8b1e863bbc27081c3104903162ba8f890902060c74780fd038203f4240850f008e188c06285331dde136c2dc41c389363aac3cc88430f221e7407a80470c4614cc289850d1f263e2c04c87fd0f063e02062c079113e3e340848519008e188c07e849b01890706274884081a701e4023862306a61244871888a818b136c27b869d0a65027e7bf809f1f0101e602385f11bea250202dc62f1f1d011e6fa807908ee034c0e08f8708da016c0d7844909b613cc77780470ba23a3c25381791f223e2479a842d0b220314050879f0f3642c43dc8691243a345c7c78f931ea2070c3ab8664818b01e4069847700b606bc22484db08da13cc77781c11f0e011c2e88e8f1f1205e479a8591018a4a5441981bb203a21ea2e8ceab01ea45c2224c0d3123211b20aecb670ba1016e23680d30212016c279851880b701e402d80871d1d016e0e08f8700f2034c7c484771dde3aac3c7882d1cce3e3c3c8879d08da1484084805b1ed2153c26d897306ca30947c081e90f4d016e03c80d308da1484224810900b611dc028815d0a9e00c426d88a112e517260288cd88b27046c02894a888db05dc7c580d300f211dc0848f350b26129c7c48e8f0b2211b443193cf1dde20cc28c901d09b6345c2e48f510b82078c006459383060704257807888db07047c381af119e072477741c181a601e423b84a31d1e3e240bb8f350b2211b47c58863279e3bbc419889f203a070443d446d9d1e3e2479a85910f462462069cf8d02ee3cd4069850f1f11034e3e985931f1e04246fa8f8908da07740eb8f851ea206ec7b380d3279511b67c6807908ee40840b1878f030653447474163905a1ed4236801502c5164e7c685110c4a01e40bb8f350b26209423b85e28b2716340ef87b510b6211c3018f510b82164a2f1c0fd21e913a68768e8e88c31b5c76343538212136c27485191ddd01e603c8f8706a63a3c24a803886a7112484e810902f20d4c7c6900317650d4e03c8f87091a00e203cc44906a6161c32f8f89089204240c18e8f0912118426d87a31f1a143c07e85e3216220dc42087990a663aac3128eef1f1e0724a5781e900f2084a2f1cf89089211b421585e28f4713ec2778eef11023e2a230cf890892118421b890f1f15197e32f844988923e343d18039093620923d1c7a3089224060c184aa8f471e8c23b84491f1a15d422b8453094a3a3c7c489010b7316e4493c591119705dc79a45b99e6e220480e884d1f1616e43128f8f0e763d440bb8d171e6920ae755882583063a3a3d1d04d0893)) (q (ReplayFast.packedGroup 6 0x3a3c2448f88803307a40088f8b0a2a124407e878f0f3246ac41188431d9612e49be86d30b824cb47c94015801a3c5c79a811500223e2c7c485150212136c00c8f8d00463e1c2728eef00963d4c00a8f8f0a4601d2027c833106e40743cc84352699012e0068f17022a00447c58515009e280c31981af1ea2075c23d8591226e058c3d740239e6a00647c684db1f1204240118eef00963a3c251805b1f1e077c02b405b8c5e152a02bc04b1d1e1644251800d1e2e00447c5851500d604249a687bf0f7220dc9e784871f220a147c0854d1e6614947c9404b8022219c7c540239e6a00647c684db001a37d444f81cd0c5a152425181888033136c0068f17022a00447c58f89086201ac048810909c213747778f8700b234ec1148633035e3d440eb802301fe3e0416482d31efe3da42c8902104320062011c1d7001a3c5c08a8f8900223e2c01187b70f721f0c380819305c6170c7c781e910f214ac7c982eb05e23e041648f7e8047075c0068f171f1216449a64017812a042417180f10a4a3e4c17b82f10ff23e1200ac1910b2e1efc41b9154802300447778015009e008c7c7800d1e2e04247c4858b002e02dc26d84f309ee3e347c38ec71a4a51ea00bc0231f1e3e242c58643002a003478b80171ea2045c0088eef035e016c7c3815f09ee03147c680d30c4a0b5c42e84a50b823e441f3865b0cee0814690401580463e3c00b8f5100223bbc25a81091d1e005403c80fb1f1a3e0429084f3073a3e24244804b035e35e402e404b8b16003478b889f020a3e1c2bc88d31ccd008e0068f1700223bbc01184db09e613dc7c68f870096008c0088eef09ee3e1c2798f8d091a021c01c404b9d1e12443c8882728f63e22011c527001a3c5c00b8f51022e00447778109017a3e1c02580bb01724db40d780231d1e44dc33884d30f5e03042e091508097003478b80bd1f0e012c00b8f51022e02340088eef02120adc05f8023009e015c98d8e8f1ed21a84032826105c60a847bf821905361f943c0842d1f1102fe05e8f870a4e003478b80171ea2045c0088eef021202dc0d791370f5e1f040e780bf09ae17040c980c103ae1ec479a80c782fa3a3a05fc6a107ba06bc7a881091bea1d4c13082a11efe457c3ad8f84817b17540088eef001a016421b84f50afe119a03ac62f0a9d005e0088eef0132042403a8f8d002e3e3c29385d903de03c494282e31f0e123405e81af0a2e06a400f8033025202dc05a8ccb238e136c15b839705fa3e4c7c08513128502f603a8f8d00223bbc00b8f8f0a4e17649428f87001a3c5c05e8f35022a44dc3d7882d27aa3e2205ec0171f1e004477781bd2799027e1cf8914802f004477781bd002e004477784b500ea3e3403c800d1e2e280c27b8f87287e15e424680871531005e0088eef096a01d47c680790c4a14440d78a0309b613dc7c3848d013e14cc42090b1002d027e03a8f8d00223bbc0d784b500f2280c27b8f87091a003478b804b09b61e1c3128511031602fc05e80ff1f0205f416490b71e6a3dfc7b4858d04320d842a980c680f33a3c07e801480eb004477784b5021237d427980751f1e01e42e9809f035e280c7388e8f002a03ec7c0842105aa18b47b3409f83c601e42e9800d23ea04240088eef00ea3e3c2798521096a3c5c04f8a03016e39c444f923b1d1e005400f8f87020a03ec0d28579155e3e041e7914124c9027e00881bd1ddd01e60088eef037a4f1a03ac4f3013217640f7873b04f600cc011864520ee02e41cf91c8802302640068f17019e3a3c07a8f8909123aac0088f51036219c404f800b00f23e1a008c0cf1d1e3e242448eab0f2a21343c888270f1e20b425a80751f1e003478b85d900223ff48078f870b0e15e421692951ce616ec227851d0d061612008c4b5019e01d47c785d91d1e3e2424481e90a4e03d47c6800b035e3fa49e6902300223cd2067c00d1f12033c7c380c51f1a120407240cf9f12033c0be8f35001a3c5c23d812101ca40147c740cf801a11dc07280c5094e3e1c7c881c31f1210b40068f170af201ac021808b021204542c881211f1e07a40e092951ce6033c32d934d190e006443b87b70f7e0cbc7bf8827109e086422786db0b7507062bc8043105e209c276844a82434f6480f8e6681cb3e240068f171f1a002c07c81af03623d440be8f35002204847c7862501c904862ec85271d5e408a008c5910a1e04246fa862301ca3e3c2ec82610c6218ac35382e3002207743a983b91f0903962878691107e462a03ace8f01ea00567c5800d1e2e3a3c01e8065002a3e3424d86250a2201dc894878f0f2a20b442680e500ea0482072c85b105a14443128f8b0a523e247c9858b0dd629dc33080e50b7a1b5439f8601086621548214075802a3e343128e8f093614440068f17007a01dc3cc88430a66136c94185c11d1e3e3424d800d1e2e00f403b878f10b618942888f890b16180200ace8f0212148400a854f0a42003478b803d021237d426d84f309e213bc7778f87092a01dc2e8878f035e06c440787b51ea24f644f98f671e6a0b8c20493cb233e3e141d581e107d900560068f171d1e00f403a878f105a1ed442d93d91e6a0054090cf87002f399c7c440158c463a3c7fe85c10bf602640068f17007a042400b8f911f12190c2c58c8d0c063e4c0f091211f09002e0058f81038a) (q (ReplayFast.packedGroup 6 0x1c34a079217017a03bc18383ff21360914386940f2436062c2f2860b0bb61c2c93b80bb041e1dc48fa820527be00cc00f81870c6e1ad400284d50cae150434f800c803f007c1028051248e062405f83f70d3e09f42a08105016e0b6c060813f15d22b643348ae281831df43648620817f13bc7af40bd848a1c3447087711da203c205dc8e10ee2003c46680bb1206091205dc8e10c161dc42f280b9911218da007c10d0c161dc42f28ce30ed61c3417f85db0a52238430589f3001e327ca0740a58db20a7a050c72b0edd01e615583de80eb1d4c38483c080bb08440ff837d0eba03c202dc05d16ee016c443405d971a01745c289350d96131c5b1405d96de016e5c687e300ba01d48c4805a80bb01745c680a928ae115c9aa405d971a02a402e8b8528ae25b49aa40758ee22e1402e877117fd017631185ad0ae6455c5bb405b89f22e32027c04f0d7a1b1402d805d1a0a27ac49885ef07090176362804f00b61af449885a90bde28041c28d2a80b72ef42d48bc6809f0144362835f00b6001402785a30b0624c42f788f10a8207f410687710ade0e7c31b832b00ba184c43c82a10d6e13dc4b6405d8a8217bc80984c3099203c415086b50e0a1c2c8ec8a6707c24934a4e878880b71b1402bc20f1261013e36486c515f623dc2d985a90aa2131c581404b8bee0f7405987cd07650126390886d0ccd011e344859880873cac2ff402b81f6487c01f90ea804b17ac0cf40238bde17c4082401983f2005e30582450616338a00ad12b1d5500465f08576801b002c9f18ac4801700540be8f891d1e12240068f17007a002c0088f8b16a63e22005c01503ca3e24008800d0212161c005858b1f1e008c10980171f1a148c80791f5213a28b411e898d003205ac22c890918761b0a00cc1e50022003478b8109284a05d490d801f1ea23d940d880b71ddd005e7c480150016008c0be8e8f0912003478b803d02120794109858b1f1e16242c7858700223e2c218851500d6024400c80fd002e3e1c03b85ad0b4a1e3c3c8882d0f3a421ca14802502ea486c00f81131ea21dec09e8a650c7a0cbc7778785110634ec27f92a10fe61ffc7eb836b178650948a340259f120054005802302fa3a3c244800d1e2e00f407e80770f1e1e443ce88230b163e3c2c380191f0e04240f282131bea05ac0128eef09fe016481492a0804b00540f28f8900223e2c0068f1714ca13847a894311d99008e7c4858b1f1e002c00a80111f161454311862f1f1a1204063801780223e2c0068f17007a03f402380771f0e1e64421853309b6138469d8eee8017008c74781af0b0e3e2400684890b163e3c00b801f098a0814101800b1876010a005c01d1f12002c0248eef1f1a016400c8f86802f3e242c58f8f00463a3c2c38017040a3e24244801503ca0094a128015024e003478b803d035e00447c58f89086201ac0488c3b00163bbc04981bd00923d447c6811701fa006403b8f870f1e10e43bd8215006d009684e85a6802f080c2c380231f12162c7c78017035e00540f28011001a012ca12817524364d24018802b0066044c012804f0bd61782027c58b1f1e16242c78e8f0912003478b803d0b0e00447c5843100d60244807909d1f1a057407e80770f1e1e44416877b210e50a431e832f02761e1444185a50b521fcc3ff836b17b9012e00a858700463e242c58f8f002e3a3c244800d1e2e00f40d780111f1610c4035809102d6010c61d800b1dde024c0de8f51022e01247c684ab01fa10e403b857b006d012620187ca801700447c58f8908621454084800b1d56148c807878f125a17043b188231e4212f2021cf890b163e3c0118e8f0912003478b803d035e04240218eef00161744291909e808700347c4858b1f1e008c74784891e2e00f40d7858700223e2c28a81bd1e0a3d442f08117201e42747c680fd00ee1e443cc9087108604ec2d285a90ff614ca00bc1af1bea18bc3188016804705f400a40178016463c77740159f123cd42c88023002a003478b8f35022a00447c58f89086214540358091009e4f3c02487b710621e7476684bb0b821a840258f8f0b863d4400b81af037a3bbc02180a101ee02943bf8f81056e085414a93071efd005e0f181df001a3c5c08a80111f16145404881a9024212042438f871f1a3e44142889f002e3e043a08eee80973e240088f8b1e6a005402780490f6e20c476685c10f7a204c3ce87c3279e04240f4805710ee3dfc02d804b0ec63e1402e8f51034e1a9c00f80330796267a02ec2ef0812075c1d783ec80b706bc02e805b1ea101760d7800d1e2e02540de89751dde3e0402180f70141016e0f4810910ee3dfc0068f17022a457440840579f1200447c584310a2a005402487b7106212ec3518f9280973aec2408f8c809300447c58f891e6a005402784310a2a11d4011800d1e2e04540358091021237d49a681650322345c6e781d506be3e3c7a88f85012a0e5c32d8f9104fe3da4024804b097620f43c0821504323dfc90b892d077e485420d8415083a18640d4918f05c1012e0848095072e00446fa86a10095013e0068f17022a00447c584310a2a04246fa882f106620c480e84bb02ca064468b8dcf0d420d7c7c78f511f0a02541cb804b9e42109c90b83bf083a1d8415a40239e6a3e240088f8b001a3c5c747803d126e008c02793ce8047) (ReplayFast.packedGroup 6 0x253449d83f31cfa1b7435e895c82cb07140ad87211462064c18c819302ca056c390946314610716746880b10ae071436286f9014a064c0468091142222bc2fd85cc838b3a34405885702b61c9437c80a502bf023404885cb129d02960af81930c4e056c0c980a5053e27fc2d6820f1449057e0ad8193014a0a7c028892902b6064c052829f001a25fc512815f0b6604bc8fa89e8814b056c038807503260294a31873f0e4228c2052c6a9024101d60c9888f100e01d405241c3900e1f24046808b1d1a070a0dec95724be24a20d0ce971251045e4298807011a02440cf81171d1a068208bc853100e25c4746819e814b056c39e8a3d014a26147468116834346f44bc419f811a02440d04075911e201c0c9815b033e0a7c0de86bd0ee601441ea8089146e24a4746897f07e60d64153856923e6071c03a41c3a3a222b20dec15b053e1b2447a41a1922e46f4490419f83261b14447880700a224a474686d912fd064e4d481c500a206840e18967033e22c40ad819300e224340de815f101204dc448898f0e7e515c3918994838716840c9419f8386223c4038193135201440de85a1033d070e0ad819300e2022439f8723132a326ca2b899b0b66263a0c9c1931352070c0e2c6c911b5070e1a389a102b624f439280051352023404880a90d1a1cfc447880710a606f40128997237a172c4c7855b001e26520e0c05111a106f64868e8d12cd06ce0d989448377014448b41b38d96255a0add2ab02b506c60d888df0d8e23ea0d8c6c90d9e27320d2c8791cb906864d4819f8d7a26920ced1e1054e0d0c1e28401013d064e028890c83231b2c36289cc8313401c482416d82da23d20c1c6c902fb1b3451e416d8d9228f20a5c14b11a1059635e898282bf4794746415b94861b1452d414b8d9224ca08dc017007216dc08d41478e22159c2b18565006a212403f8036827f004c73f85b30d96004c3628cba802f1b2c05486e70026005c36686c515ee273c0fb40178d96005a092c19d0542029c30d8594802f005c009855c8237004c6ea40178d961b9c009811b002e1cf4a379031053e004c02886c5197631140fd87e306561c94362801301520f74674873f045a192c4478899100e220c4109233180a15645248cce8237004c23c40fd8366214482a40e59b7e36cc3778dc281b303f43e2400fa0a21c6c2b081310e66039409f81250762052c06c9457028e046c007414b84420faa007c00f00a20d140af92db2335051e06c871b28ae0394092800f002e1584231413fa8ae0394092871b001e04fc46180d90e660144098856116ae47ac2e3811b068904fe3238717057a4b6a06cc021003a2d7c4b280d906ad003e028800e827b039438d816520510496072893f0e66005c2b0871b024a17cc11f822113322d7a092d0510e361ccc2b080e5075a088409285e7281a13445a4412581ca0a9c00b81310ac2011c3a4857f0afa0f1c9768713086e0492023c2a70e6604c462a856902b610043b183db008e1a92072c96528ae31e40028131187d036611d8104819713345a040bf919202da00bc80d002e47f48ab80bf006b00d40a540bf802e460c06c88a90e2e03641d1801723d6460c06c88a9105202fc83091570d76032a06cc01720c204c409f801723fa455c2b080d9029627b206cc087002e41848ab91eb105202fc8c1856127f6515c25581d124ca231ca3e88c28197005c8c1874920e647ac0a0856127f6418450a905122ae515c098871b028e0fa41d4882905420a9438b834525c64c947f080cb01ca021c144832101b2271a00bc561142a41448ab945708a620340be813d0bda179c0a5815f002e2be4811415f82da416401b88170d4a0af20a5c64702bd04f68f481410e3604c4406875302fa114c2b08a1520a2455ca2b818310522d6415288dd027a1d644dd814a8307515c04a809701321a9461482bd0eae005a0bec9f7101a05964548011841600420b1c0970279057e152813c82bb28ac170413fa6d218d209ec6b521ae1ae206ec3f5071e5202008c0dd0e6626cc00886e30dbd04a6232805905c1047e36386cb17c5046e08d92db023d049e46687c682433b6c2d78109024245f44498938824304842d481271f321afc093c1210b5210ec682412188763f2a084c10917762192084c05106720424097814d024204a45c58fcb0b5a1c8c093906d045a0ca41968105125e355401491ff05462c32094c6bf0d7a34b42d68f48824f16b439186510f890486654874482130484669812d021104862db85ad05ae04b436041098e8a1afc084411780a202da084d2ef007103f6867892e81f30beca49825881df432449740e5923a1a7a06ec0dd01c61b8400840d385ca086491c40cf8df6031e038873e818b00ec2e840c181f248da05fc565044d01fe1ee807e817b191c23440bb8bd20f2205cc393098102de02d8b988067025c33e401f927e0d7200cc1370ab2063c5cd93c12969005e39994aa801f51f4455400d9772238430587710bca003400782090376503c2ef870d002e099400c400f801a0ac400680510bca182ca25818311c21dc40d0841f0e1a176ca078637287a06144c483ff0ed6003c1cf828711363364144400d952a0034106860b22ea083c3b8876b19c61c34a0781e311c20e7c473400d8c161dc42f2943d11c2182c3b885e50172079c1f0820f048a))))) (q (q (q (ReplayFast.packedGroup 6 0x3363b98160816b0bcc08240a58d7a3512024c3f300921db204ec08b0139012e025878d13a102763628d4881231b14047c6c9160d023602886c516f9022e99780388113022415f82c11c0d02266ed82bb1bb901d60008db480ab07944d5404987e60f5c3b98359054e3a2445e80a7078a07bc1cf4035a8ea195a012c12f0095006e5b28a71013a2b62001c15b0006223c00d80c70e4228c408880a48037012401a815b0036000c44787250e7e1a1c518868d004a029416388f480931b2401ac15b0006223c01a8a3123f228f201ac025014a0b1c0be88fa804b00944c2815b004a24ec001888f0e4a1cfc346897e804b000c44787ff014a056c03a801b0e4a4e6439f82430cfe00940288ec112661a1c5184025811e056c03a801b011a3f441168003111e1c9439f867f219a0c343ff93990486029439e8ec128ba001a00dc19f0365000e028808b014a01242d080a5003608b40458049082e0244001815b0e7a022402a8105004a02b405a80350e7e0b1c003845101f1015611f80a48093201c03a808d009201540c4890a80ab012400d822d0122022c40387f5014a056c0448e8d12e224ec827812f0342004c05481472691012600d822d0122022c001880702b6031c39180491d1a25c400789768093245ca2b891a8037006c02480550fea056c05481bc8037012402a87f5040a006a05ac85302b61be4392815e80ab022c2d080a48093000c0ad8049100e1fd403a808d00a9012602480c6812302d4048808d10a646f40458807014a056c08281930d96244c4e28e8d004a25aa05ac5750116029411f80e7022d022e04581430d96071a045c0510006201c052815b011602d446888fb11ea3a3434691f911b21cfc51887250e4618fc46a92f311d502d63648933045e28f2045c18300061fd40ad88d124be0d2c06788d480ab01548038e8d03890156485925f1275012640387f5011a023c37d83b50696242a00dc15b023606f2001c0510036000c0a5401b8036000c0a7815b00a231f43e2800f0b5a246a00dc051100e059400181c102b5000e0018347100e068400188071d1a1b144c24003800606440d840038322056c1a3814f0fea0294045808f000608b492f801b08ba115c1aa86b1033e33340388ef504fa3bca00dc14f0fea000c1168351025e0d2c37f81910272006a001c14f0be602940c887f50006117483280490992006e429808d0122006a024c5f30fea11748328853011a024463480550272006e0c686cd0b9623ba001c14f005202240a7815b0be606444038e8d10a621ac05286a1011a0244045816d0dfa1bfc1958049055a06e405a801b033e110c22b8071019a047400183490ca63ba476f88f514221abc1df86c90b9a3bb428f8ee6823b17cc04480a500920ab400d808d012249bc27b8f1106923d3a05ac0490112029415689d480930cac37e8089026a051405a8e5d023a00dc024819e828b0294044808d0122023c7aa86b9023a15c205ac0a50112130c0cf8049006e051408e80b520f6036c0d2419f8346056a09ac32b0dfa17cc0ad8089026a067c27b801b0092068e0098956833f02440478f6f06923c7209ac08b011e3b941a480028093056c03880a5011200c409a864704ba0cdc1218a310da201220b6c191029e0294044819f037202f40ad801302d9067e0a787f5069a04bc8a3419180ea226441087f5014a02241538191116e142c0528075045a0d2c19491cf238d064605287f5029e056c1e78089032200949cd8105045a4b5c1a5832923c2068c28087551229064603a815b029e226441087f5014a0644116864d020a1c541948713069a125c43f41918fea214c1a586ff0322063604680910b9628420a7c807014a053c0a1819f138206ec4b882d1031a27a20ddce8d037506360cf814f1382050c44c882113b606ec42987f5011a02440c6822d22960d2a0cfc14f0286226441088530f9202940ad808d0122022c04791bd039e07440e18a1100a2067c08b91d1054e004c460807101663ec477a82831de5070e11681c300a207320e1c0a505a2132440387f510d6056c1a3834b0386068400986fd26b601c40aa41d18122023442991bd100e1f24052808b138a01444898e8d23a225ac01288b4839f02440468853237a201c052815b039e04144e2802512d63a340288912839f02440468853237a039c508818d00a2067a0c6c0a502b601d41a38117031a004a073c807014a056c048808b09920b4402881a1039a070c00980b301ce01c478582831dfd07360ad892903831b1402d414382da050c0b686cd11be0704048808d10a646f447788070f9202940458e8d23a2236419a88a6829f1b2c0a781c78d9e23d20c9c0a502b60414508802502cb01440d0414f829e0144494414f93d202440468853237a201c3e480a501160d1c8e88a110342009446241438d9a2392052c0a50d7e294436280a5a34628da03ac075045a029203ac07502b6064c51e829f00a224cc046808f1fa21b644c240a580ea056c0c98a3d053e014449987350ee60294044808d071e3b0c1c487db11f6053c1178f4a80eb056c0c9807502ca031c14f80890e7e19fc3438693146200e41d180870d9223d41078a250b5a16cc4ff89e902860d020b2c15b03261c943908a3102ca0714028946317150716028890482cb056c3908a310e461c940c981c502ca) (ReplayFast.packedGroup 6 0x1c2c381805100f20d5a061c20f00d90286396873501d61cc432b80c300da00343998bad00461c7c38180cd020604744f881ab026e02848418bf881432f9469780a11a910476396873501d64a3a081c0eb00a22e5a066c735019a03ae008800480471cb40118d09020603ac68641038e5a1cc4011865700da003467c873517861ccc678805116e2342431c8b730fe649a2075c0510e5a1ccc036800d00462eb438f8b710e6a2f0c1958cf91a121cc432b863910ea20243b88703017630440738aaf031e401c107837a81cf17c47fb40238046037403687710e6a02a42f887031fee0ef2011c0dd0e6a01b43b8870300a22ef45b680e719d208b41de80231fee0412073c7310e5a03e206ec0110e6a0014036870b0e06014403cc8f113e207f41068201040a0e7c07886b5054201e2067c05100b502ee385870f017503363968ce4818718e431d8d688177471c3af91c8816b1b144a8406d8e661cb44a8806d0d8a0cca036c7330e6a04fc4984063855230a202ec0b7186a519456740118406018c39e805d002201b41078ec3071e111c45783f528ae200c22081f3048d01b600880c7111e01b40288105045a02763fa805700df23a4864831680af041411687f511d24324434401180ae11e4008877300c60174107806f103e200c20a870d018501be0088057041e0a7c2a8804f1481004603780571166004202bc29f00de02743b983d5103e086c02b409d8ee601b4037820f053e01440b0821b07c2183c1498105045a039c2d6860c80df01bc02e8b15067201445c58379023a33a2037c09d00de01b403187730e6a0fd4075878b088203840ad409d927201bc2f78c0b024101be03783f90ee604841d2837d06d229aa037c77300de07a4355406f962a0f5439887730ece1aac1be806d00c60c7c45d83f102061f2c47f80b480db0b14090806d07e6520c031805107461eac3ed8325063a1c3c3858f7b01e2205475c8201055a069c917810480db0fcc1e580630ee615a4036873319122dec0368c370c3a0fcca41861f06360f2c3b980630e66322436f81031cfa027405a805d0fb615a40378fe920b22772037ce7904c61a6c3bc406d8ee60f2c1f985690241017602e80cf00dd0176037805d1d060a7c05d813d00d902ee39e858321360f4a036c5830fce329a02ec06d00ba02ec066877300de01740828ec30476014422f871b143e1d7c0b040cd876e00e205dc52522390176037831f00de0f544a9805d200a1494087904709b226ca02ec06f1d860174037877307aa207c39e800700da03341ea803900a21d7c20c8e331552506c95a8128813b0fcc4b78f7b135501be107806d00ba01bc14f80390e7a01441e98ca70b6e1ccc2b08aa10246041496a8a8702f605e459e406f841e01bc4e9904680df01b40388039071e3f042408fc480bb0da402e806300de027405d83731eb62d5205dc773053e0f5439e8c3d07a5027604e83f300da28ec58a409d8ee61cc43b386dd02c22c52037c0dd00db01bc036820f06d202741d184e706622c5204ec29f16aa329a037c06d07ea3a0c1c894630cd631b4090406d8e7a1a7a031c06f00a2018c04a802d012e00744928241020a1d0c58a406380c6186404e806308f201b458a409d87461dcc1ea816104161d844f7406d8c32186c3b9820b131a0e7c036406f80c6185c09085eb07ae018c30d8619040e01bc3b989251fde0e7c4c6876680df018c23c85eb07ae186c30c8617001a1dcc04e87530dc63afc4de40638176018c103806f133a1dcc4c689b30ed61c340cc839e80df133c451883880c71dcc05d818d03221da41fc806308f21dcc0c680bb03221da41fc8063020a08b400688af053e0144037873d07aa4e6c4748e7f0b66037c07c8ce883231dcc457829f001a1ccc0c883d50325064605d870d0321064e9cd8930823f047c5da40bb831a2c5449c87730bd240a43ef87070e0602ec2ee8769224a263419192210f263df20c6c18d0c4e04820c6c0cf07961dcc0c6809d08f106361f98a4b031906468ef8478831b1b847bd83a3136a1eaa088c1110b9d0626393855681df03bc3e2418389f205f656a86c900b50446864838a818f031c0be81830a0a05f40888120830705f409080c70e421c8c36281111a6105f6a2b8173112e05f20b6c73d02da0f4a0bec4fd018e1c8439e94130d8a2d0a0b6c6c5150505962db8dca82bf05cc44b415b93a63a0c1fa839102e641d43028c6d26d6082c15789f9050e1ae2091c71b0442048c2a18580829f1c1485d40038006416a0a5c0031e5d0516001877a8287000c8614139800641fa073c7c5229a24ba04ed1cd2091022e04e80e701163542073c0e7007228741268139041e34fc2d98cf722ae04b41c88739005211040a88253080904e614f8d4681cf0934073803900a22dfc6a38c1d143a04d4009832d00e204e467b8143157616cc2d48d3f1936346a0a1c5b3026e3e7a09cc051143a003c0ca8d1b0b5a34fa073c135049a351c00985a101cd04d658486cd1a8d039e35f8d4e813b024404e80e7007204e43628143026a284c02885ef032a0d6a0a1ca130ee20f3c09a85ef103e0d6a09cc6c51a7204e400785ad1a2904e669c85b319e904d63638cc881cf023401c8ec307aa045c073811d845a0d0208bc67f06721a3434394691a85039e67486c5142624245e740cf87e6)) (q (ReplayFast.packedGroup 6 0x99c00580151c2e03ec71a87050e061c645488e2b08ee0bd200ec015003a0a3c38187091c2e360c0058e2b01f6010423f842d00724efc34d878f0f2220b47338e310ec60dfc71380671cde382489681bf06c6044c6e481f302ea161c0bb807480cf360c00a8e1701f61d343838e2d0cde161c2c88dc924361784807401d8a4a1c1438e8267043a0c2400e8e99059a01bc35c80670dd101be22184af15610076184821d04ce005400e806f195e385c6c18e331b3a382415d82e50de620ea037c0150e121d3c3a3871b056e0b74737829d003e19541e18e33138e03cc221801501aa385c6c18d9d235e01043c887970f3a217c05186c70d2d007600e825f00cf195471980151c2e360c7158e2d0082352a00ec4430e9a141c38c825b1c66367471684e52061005600e80930cfe005438287030e3201ba00ec01d00cd024e00e809280cf09ac1348d82803b039c1418e2b01ce0a0c00a8039090a38bc00a80e7003a4604066806681d738a427d8d9c819b007406640e7802a00e407384891c91039e00a849f0071038e24f84951c810376020803f1bc5035606a83a71b11035623e848b1b0d02766d38da1091635ca049c0dd1b220a04719406f8cf2001a00ec0150e361d34017839901c6005438d874d005e28cc06a80390e9e0fa42a6827904ee449a00ac74f00de28cc00a801d013a0fa200ec01500de025c38280990d721d3c384932301260074016871d048238246ce8ddf057e23f435e88f8802b01bc04b870501321ae43a78709264628cc04984770e3209a4140828304ea380c6c88e131b4e37b41f48297057e005447b835f0dcd037e498833280df043438287030e8e1c6438d801f024e01bc132823518f1037614182851b050336381874701da049a05fc71918f102ee0368422815b08bc95340a7874236da04fc719185a0f8c63a409d84f238ca037c7030e8e0bf417f876680db1c6c00f404f9afa36243318d92809738bc2428e2a804b04bc025401f80de007c012804f0b42289a02dc09d016d0096012806d003e014404f8011003e0094054806d1792013c028805b01be03742d993e11a0e2db47f88ce9061e08b411f8afa813b10945a5405b80a2009403680a90e7a02fc082822d01521cf404e8ce9023d013e008802500da007c028804f00b6027e05487c51b962f5c6ab8abd1aa604dc34392e680b71cf402d809d8b6603e202dc05b01522f2439f888f11321fd44038821178a465c116809f1262182406f8a2724664f8202dc0a90b662db2027c02500a2013c082822d018e0274447404f802200940368051015a0dec02d80cd018e223c3e480250d8a33d455580a7181a41bc01c9019009d016e26d80c71132208444787f50f922234038805b1a16341c5568c0f0e4218e420790c91fe24e7c17487d50aaa06d40c5818f282233da056c0c7111e1fd4012801f0e7a014403c85b300721f1406c8137025e526411e406d803e01b40b640ab80a20702053c01f00f1027e7cb8a7280db007c04f806d013e03ac00f815f1261027e1ba801f004a02a4a378930804b02ac012801f144e03ac04ac2a707a2029c16f88c7064208ec04a86a50132067204ac2a707a2029c16f823b118e0c8404a809e814f0f4404980a7015a067404fc19b032e027a055c0bb003e009409f801100a21cf407580df12620f4c9f0872528de037439f888f11321fd441080ef0b6602ac6838c0d01ce32e2077c7c5143639fa06ec73d282603e434388f28177007c513402580de007c39e80250b42111a012c0bb0022031c44c8821111e0144012837b01ba03bc32480e78fea1b140738b6c81df031c44c8821111e1fd402d8c0f01cf264486440dd81ba2bf43668d0681bb1b145234025804a007c02885b30f8903363dd804e804b02ec063888f100e1fd400f8051019a08b42d98551125e009406c40d7812204d2066c0c7111e1fd42d980ee817702ec00f85b31cfd030e1ee82d9024a0b8205dc0ab19761b1465c40ab8d961b1c68340798b6a0592037c01f0ad501b635f85c4803f081400f4047845a044200fc01f00de031c447806d00a2011c02781831812132c366843d15f9007e00f806c80df01b42f788f1049201b4054807880db11e4023c06d008e0144063888f0b4202ac06180bb020a08b43fa890700de3022061c04700da23c405dc20d0dc902ae1ae804700da16840828051018e223c3fa88e9045a01448648351211a3e72036c047018e223c3fa805100da04841ae8105045a2e2c864864081431d743b882ed15d600340e5895501563cc40b8406d808e1dc40068023079e0ff419d8c890ece49eca224047801a0144008873d0ee203ac1468023008e01b433f8a3301f2001c5658f2b08ee022c2ac80190c2a281c22180d7079e15a42598401060501b605480510e7a028405b86c716c2007c03640a1815233a41168105003e01e60278c08808f02a400680510ee203ac0118b2d177a2f3c53e85a900322f1c5ce801f008d008e011807900a223a203cc02301ba1cb402888be80db013c05b402380da028403c80230e6a1cc4399801301762f1c1028ab3026e4b9c0278c48817701e42d48022814301e401187330b52028405d86cd095102ee2d482b2814301e401185a90022028403687710e6a1ccc38180bb01ce02a455985a3178e305409b90d280f3030c036872d0142) (q (ReplayFast.packedGroup 6 0x364c32a86a106121ba2032c02f0cfe007401c806709b6124c03584fb013a0194974406b893e361a033c02f0cfe00e438d845f1915019600a848b0ada38741608de4809f35ec3278d86809b094412b8040808b00bc33f801d012500be02287050a4200bc29286b30a7624e2022c04f005e11dc022801d00f202fc250804d00ca02d403d80150e9e0b64416909101aa01ac38c871b01f64efc72380670f2e37e46f887ef1ce6399c01582b900e6161c70086a10f5218bc0908b1081ab37648568dda80d738746f98e1b085a01aa032c01d005e01140278079017e128402680b500ca01ee3c7807a80cb128423b882d01aa01947058e0d1cce10b4708846f0a3a1d8c70a40d588ee37946f1842d1cce11bc6f5851d0ec637ba032c82d0fc2019423b80150432035470e8e1b085a39cc0a285870b22044c6e3837729d5035623b87030e321c1c07d802b05ca034c15c80770d420eac3cb87ef06261024342869b0b3e048432b40bf88ee00547128ded095e392407d803f00ee1e3c41694291ca2508c06a80b5821e24b203cc02f00f2007432a8045095e00541b7828b0fd20c1c016911103ce101a03cc7190e36038403c801d008a00bc2508655016a1c1438187070b0e167c000806d01ce201405f82250d69039e00a828902f636ec6d68db91b5e50ec6e140e1803a011401784a1016a151c07081f5123e1c1435a80150e9e3742070c7030e8e1d9205ac74d0e061c6438d87070ec6007c2cc80b50a8226e4102841313e902d638c871b00f302d406f404f808a1c0c38c871b0e0e36240278763003e363c2cc858b141a2222027cd9100f2036c02740dd9b121c1438187090e321c1c29085250a4614ec29f8d8b0d66363c2cc89af0212162c25b4079805e364438c871b0d36007c32b402f808a007438c803901ce1a7c32a80dd005e361c23d8d88805f35ec00a8d810e9a1d3c38d845f09f6136c01782e11ae601e41b2853d0a8a1e7c0fe87d901e2391c1838d7c81bb007401c80e101b9039e6c880e11bd9038e6c880db84e2360a033c0151c3a391c6fd404580ce007402280db0d3637b206dc04500ce036c34d8d9081b7011403380db0d36392206dc03f00ce011423b8655002a1c1438180e30942389471c8679253e03ec174830900ee036c087878f1cb220b413094291ca1038e033852d0089036e0f080da80f711dc03d406b842e4a2a022c01d0072037401c80150e3603846c08d851b120ba4035847b1b0e117c27784fb09b6362c6b98515008a03dc160889d03c240146c740e18072005438d8495091238ec70e845f09f6136c6d082c10ad903766bd84891bc901e601c871b00f22bba033c7030e8e019c3b440d581aa384a06dc4890a36000a06ac6a10055033600a80fb012e3874297858b000236ca04dc1f106c902666b9802b1b31025e00a80fb01ea366a049c0150515019e38287030e8e019c04b809901c21ae43c540678a46007400a8067009a024c7208d911c4a37b407d810f200a1f2c317854f08ee136c03b87910f3a209c1b28da71cee3944217844b002a1d343a787470af21fdc0e489fd030a10a2049c7190d3e11dc00e8067009a00543a387cb0c5e2ce426d80931c3638746c08a231b6603546cd8eab21b2026a049c01d00ce013406680931bc9033600e8067009a1c6434f847701b603ec03b87910f3a1f2c3178b3909b61d1c1b280dd019a368206ec01d00ce013404940db803a019c02680931b11013606e8d87009a35ea049c7cb0c5e2ce426d87190d3e11dc033801d0e8e024c6bd8de301f601dc3c8879d104e51ec6d6809b1b2e035606a909881371f2c00a887d01120c040c2828881271f2c3178b3900ce00743a380930136033606680d58c5e1f2c059816113f90336317871b0e32111a04dc4db0e321a7c23b801d002a1d3c38e82e11b3e35cc21680fb00ee1e44413844d01361b149a7409b802e0e4c6ce40938e361c6400a874f01360b8422340678e32019c250869e80cf007400a8d911c4a37b407d803f200a1f2c3178477167201dc26d84fb0f22369c3ce8364803b1c1438187470e3a019c02f8055012652241aa86b90542033400e827d04c61c0c382867900da1c6432b809f0126522444440cd8f961da2049c01d04fa098c38c87030e0a19e40368657013e1494384874f0e8e1ba41859305019a035432e80931c6d035600e82630e0609f438286790e3203340368657013e1c243a787470a4a1ba4982830b1bee024e1d18393012503363a3801d00ce098c381827d0e0a19e438c806d0cae027c29286e906161da43a7830501b600547128e130c5e153c27d8da705ba0aec590409f9c9652b2049c71914d21a0404f8be480df161c000406780ce12bc13e801c80cf007413e803900ce038c6c8406780ce124c01c4067803a09f401c80e31b0d015638d843709de119a00ec01d002a1d3c38e8d831c52019c133821d1c665004715848b00de195432c8e350a4a0c243748055156e39bc16e40559b06005470b80fb0e0a38b435c82cd1b3a00ec336859100aa3722037ce291c56122c00a8e170e3601bc8b784371c5a50a441b80758f323b4a037c0151c2e03ec71484ef01d6248c7164067803a38a46c18015051e128401c84891c5501063818747046d007600e80151c2e360c71a80411c6646bc3c7882d192e38aa020cd83003a) (ReplayFast.packedGroup 6 0x10dc8888c7f22de388c04485110296485470c402f8e36007c238401d802a36cc38c871b0e3a01b400e802e80771c6438e871b005f1df4015c6c50e321c6c9538d08803b01b400180151c42360471f8205003a1c6474980151c2e06bc01e913d0f22421c0bf8dc7022a04ec2d28000803b1c646b58d590a6233740598422803716a400040098012000c00a87190e3a006c710801d1caa010c036802f007600ac11782b91ad6383c1878fe1071e31d2015c0150006002400d801d1caa00bc131874f008a00ac16c402f8006006c717401d84e238ba00dc01b056e1c6405d401b808209c401780150006006c71f80090e9e0074204838f1fc20b640228e251bda384c01f82e515361fb4862912700ed00760208009003a00ae1c98fe0803b0104138802f002a000c004874f05b20114893804104e20054004874f005e0b640228e251c260b9400d8ded007e000c71f87030e8e4634015878f0d4250243f086ef003a396c12b836f2889011638c806d0f9d007600a87030e8e38946f68e13243e007406986a11cb60eac184813304d9010600a802f0012006c0018e3f052201b438c869f1bbe005470b84770082005437a8e16808346343cc8843007e1c6438e80b71ad608bca0480d10d9614d2017c01b0012000c00a8263005e385c13182671c6601b4641821d002a38fc37b804b056e010402282cd1c4e367417480b080971c646b5874d0e361c74a008e991c521424193404585261c7438c8043045a0f841fe914d1869010613182671c661bdc38c806d0cae102c38e804304ae08741168e0905ca01041f088051b921c646b5863906be1d343a792fd186a432486087f30316075c08c9045031234dc0a18d610a1a14448bf808a8083382438287030e121d3c3a3871907820e1c7138c35075e374c3c58769035a176435c402f843a0024020401b8036098c6c1401b8012036c6c8806d0e3200546c080031b1a1bdc6b58a570e3a010c07f874f052235ec027934f045e0b8416c8ab71fc2362c1b783710a1a36146bb82e903ba04e2004c01b01c6000c025801500060024017801b0caa1d3c72a8e49224e013471982630089007601f86ef05d60b0ca044009802a000c02a8e3f04aa00bc00d86550e3a012c72a8e49253e449c026850f280246a46f6803f277e1e3c3c8882d0fa250a47288ab7003a384c004802b0d7e08c2025c69b04e2012c01c40558036038a026d127093101161708ded156e00fc9df8e5121fe43a2017c01b000600547128e211b023874242869b0071006e01780150036098c70b402f805e005400d8d810006388424e86551bba3b243cb825b10be0132017c0150036000c3788e20803b1abc2af401b8caa000c00e802f0dda1bdc72b8e2f000619fc722848b007212b400a8e3f0e9e098c01d803f231a235c3c88e4d0f3a14a421b8ab71b4a0b841b2911b09b606bc66f801b260100be32a801d000600bc12d8477008a013634b86950e3602a4102813e808b21cc03a403b9bd2098c717402f8072122c24e8e44803b000c6c6801d0072120c6c4401d8cfe12c4001c02f0cfe019400184ae8037041403c4003805e01140268a33002a019c00d80032222007402a87cb019a388a00ec01d007600bc33f80650202041c00191110036019c022804d146601ac01f8059039201cc6e6801502fe0a42039c52300f501ae0268de500b200f40e48dac8077000c888801b00ce00740178065008a013404b805500d637946cb803b00b101ae00a874f05c21c6c7af9111009a11dc38c871d007e4efc3c8879d00b23684160911b035e500c08286211b75016633f801500e6352a02ac01d005e0114026806508ee19fc00a8e1d1bba00fc33688d70b2219546e3875104bd000e00d8067003a00bc0328045009a11dc519867f002a1c6438d84db0a8214ec27d8407012e07540018e1d1bba00fc33688d70b0e254434080de8007025c02a8de51b2e145401d80030cda0bac174858b1bde37843b18dea80ab00fc9df878f0f22208c3ce83651b42352c28a84310caa196425d93ab1b51006e033806508ee007400a801b09b613bc27d8de71c3e026c6d1401b80ce00740178065008a013423b8a330cfe005438d801b020e040455b80591c86379c70f8467007e4efc215878f105a0324729852500f5006e38d8f5f00ce00740178065008a013423b80150e9e1c6438e82e100aa500c082806b2846024c6ee8d9b1b660c4400d80ad0c41024e350801d002a1d3c170804500ca11dc017867f0e06024c6cb8099166a4a747f04093805e0074082806508ee19fc00a829100f205fc6e240798d4219fc38187190e361c7401582c10c421f3c94e8db080d700543a782e10e321c6c38e8de71c3e368c6de82c10c41015604b8015035e01546f38e1f1b46463486c911a80ab1d343a7807900a9019e00e802f008a01343a6874f00ce362c55b84ef00aa01ac03cc9891639013633f87050e060c24339804c80cf019c017806501ba28cc33f8079020e040403dc1f90a9d01e6033911100ca362400e8d7b002a36040228477005e19fc6b9806b035e446c3cf90b1285201ce32a8b3504bd01ae6bd80151b0235cc160874f05c21c6c7af87190e3a500c08286211ae9019e0328d890862145406e801d1af600546c0804508ee00bc26d84fb1ae60d943cf879b2162208c90e94290976)))) (q (q (ReplayFast.packedGroup 6 0x17cc2be8555065a0d3436287f3273e192c534805c805f2b245c793851859009622b92050e220092015d333004f006c8ab802b004e00b60088017802e000c476402b8002115c09689f1049e0f3c84c4027a3fe17cc22b857d0e2a00a409682a30845009644994890011006e8ab80250242115c97c801a804b009422b8027072a17cc9bb815707ca108a013c025003717cc22b9377072604b441481510e7215f400d825307ca30ec62392fb00d229ec2619121036d00961ca8c788037115c042848e800f001c208811a800f007c01c8007003624fc2d78bc68037001c01c85b717ad001e0088007003e000c8288ca6800f00441028002800b4aac0028ed900360016012813500a200945bf800518c61cbc6a38007004e031c2d0888f183a1fd4196834b045a00843658cce804f1cbc0128d4700260932012c6c5004a0144002800718c22df40138c1b012200841254027800e025404740258e5e045c116808d0e5e33a43628bcf018e223c3fa90c9183616840474021804a1f7200ec3930bde1cd4575820d0e7226e419e861301d203c2003c0070e5e282400e4007803e014400e80070152031c038888f0042041411693430fea21ac33d834b025e1bf40aa8d948043001c3628021143a1ce2010c02d003a001c35f80091a9d001e06b80071426007401080c7112a21bca2b8d15011600246a38d450142009c6a1402199921b1c1264007800e000c0548bce803b007401092ab1aa216cc67b8d470152515c68d85ab0115008600e86c5011616dc9558d48803b0b2c69f401b8d8a029200ad4570241002e00088a4800f1ddc002c0110e5d000e002835f0152000c844400586be02a4001800718ae00142d68c66800b0d7c00180a9000e315c2d4837b13460014004c7390c8e00c401081fd041a08041cf806301e1001e1af80a900062a4c6398725000e0dec0288b4b065616cc09b8c6720da16d4343803918de1504529400798e617cc8ab80390d2600540288b4a80070d7c05487250e7a000c028801f000e17cc004873f11322084005800f00b60056a3092e680171c941af80a90006001c004873f111e007c028800b12562dd400a812d025e007c02887f523fe00a4401871503060a8c0ca85ad01b100560548ca516e9002e1af80a9000a000c003800919d208b40058d2d11c6305411f8a4c8017001c0018009003e4b9c0978caa8013007c33f868b001200e2003c01f08f2003c082822d06be014400180a9000e33a447440078caa28cc3439249189208ec11985ad08b6355a001c0030cfe0d7c002946906be02a400f867f0e7a358c00388590013115c99e400386be02a4002800319d208b4082800911c6309c11f898a80130d7c0028ce9045a0414973812f0e4a02a439f888f10a6201c00f947510c23dac2f98293096a3f8c0048c1b23d22b0c60a828d1fbe24ba004c6dd1eb60b3a001c35f00a202a45c480050dba18fc00187c50b5a16dc5ba946b0071000e002828d02f9000600080870006000438187190e361c1c0058009002a014c22f84650302276494f859f04de048404f8656802b002c00180010e0a1c0c38c800900360054003401b8072390423d8e48802b09bc33a400b801638bc00187030e8e40143b2400b801600e2004c00300021c0c38c8273029d000e00181870001000e0048003000200547158e2f090200e200ac10b10e1000e0048039000638bc005c4811c55002604380008007000400185410a4a20d2001c5250002042c00a8e170e3200e42a6800304fe1a7c6ef8e2b04e6195400587d708f603aa001c0391c66121c71540018e061c6438d8707003a00bc0bf801b0002167401e4001805e05fc0c2801d00060004004802b00de007400d871b0e3200f636280de80371c6c00f801a8057005471f8daf01ca36ac3b180a68037000c102802f003600740c286f5005636fa017c0030036007437a8e2e803b00bc00a8003000238fc00e803900360024021828b0d36010401e807717b250243cc8dff01a20bac17288430a6a38146f88e6f09be37f201ec03d007e06146d6404180da0102021c02f04fa000c00e84b10071010638c839a805f1c6400a8003000238fc00e801b00121c6c00582e700fa1e5c3f78315003e0e6a000c0011aea06146c14001805e00046c387190e3615e401dc01f1a2500be00d80030dea3632000c0031b1a006c00086f700763642000c01b0002017c0178d73008200246be82e70006363407f801d0e360c543f88843008608cc02284db09c23d7c4e18d8a808b1d3c00a802f003a000c6c6801b01fe00046b9805f008200246be82e7062a1fac3ce87f11086010c16e93db01463b3c286902f1b26362c32a8e6e80871c6438e871b280e2bf459184db0b6614e2020c2b705761ac46bf402f80024e8c01780031b1a2adc6c5801b001235f417380ff003a1bdc18a87ed2162362432e9428807746d4000402f956e000402f871d056e0d548da80031b1a006c38c8d910dee0ce40b44001801200546c48289005e00040c28d74805f1644a43401d800600746c684811b110076001849b0912391200dc003002a38846c0801b090a387200dc0150036061470b401b800600547108d81001237cc71f801d008236cc017801b0075010600a8d9b227a1e443ce90c50e9a1d3c38d81af03a6278477e80c501820adc70d84db1c3e) (ReplayFast.packedGroup 6 0x2a00dc01d007200ea001c0030035003e955800e807f1b14012400f801e00ba01cc5b1007100f605b80378d8a0002002c7290edd000e30b80048003000c00040358006195a019c003292900c60018356805f000c211402d800606aa014c003202d009e0018a5c804b000c69b4021800631ea00fc003159d00760018d5e802b000c61a401380062faa008c003149d00362d58038800f31e4001c007001a00440018b15003e00cc0134011800601440c1801f001a009c11680c7111e1fd42f98015000e0d440978011002647a41c9833b12b60ff439a816f0e960be43b44013803e0034013800729160072008c01f001a009c02880030e6a0202006c00308f1001e001801f000e009c23c40078022007c003801700720054001805107be00ac00185b70aa1001e063888f0fea000c00a80348007005402880130042001c00180c700ae223a001c01500220084001802e800f004c00a8011000600940068006804b526c4ac400d80520a9c1e78011003e0054007800300261d2497e82c70ad200345fe897d07c2475a003c007003e008400a8105047608cc21f40078042001c01289388053008449c4007800e031c44787f5002a0084028802d11d1008600f802728ae0084119801f002e00e400985af14021ce2010c021003e00a4013801728ae00e400985af0242329c50083e513bd0086030801e802b0054010803700622c52010c013002a007c9a38021196100c601880210e6a001a018c205003e008401885610026329a018c015003e0084003803d00620f749b48156806f0f740154031803e0084003803d002a055c00988f70d9228fa00ac01f0042001c39a8939018e223c3fa805108f200941ee801526d24a34a0e803700fe00c419488e9069a04bc1b640378042007c49c8479002a4a34a0e83dd26d2001c1f285f5007e066401b8e610c321d5c515812b0476030a01bcccd099e270c0ae4021803e005c49c801f00420f749b4801703ed0086010801e806b01440238104805f004c08f402d820a138c0098868804f005c00340258b42001a00dc7ad000900562b185650e22058c0a340138d961b1400f8025002617b43b8801b004e0052009c0270026301408d8013004a168449c4027819e009c00980a9020a0e0c0634027804a004c00f800f07ba00b445c4015980a004e00f8013002a00bc012823b00260f94013803900e2031c44780ab045a393c22284430cf604bc3fa90c9006a1b146078987081900d600985a1004900be00980250b420044055802f003e004c0128027018e223c40387f50e7a0f941c98061008600d40a090a9006e15c40dc8454806b01841c983e5168a01145f68037037208ac01a869f01063d9a022c5f3291226643888e688087433c0978045291225243888042808b2d1401b894b037205ac115818b0e6a402c9d64043968a17cc1dd8e69133200dc4a5822b02de06a2017c01f004a0f741d983e9054a055a013c017003d009600886cd004e188c1028024804f007c3628479002e12fa012c0250a0601441ef802b00a21b2c0548105045a031c44787f5004a1b34a028910804b009411c802701522c7c01781050067522c05e8738805f1b340178027015211e42fc86c5004e02a41c980710e7a005ca2b8039069e1a7c2358b04805f014401380a9045a031c44780250d9a2b4c52f867b0d8a010a013c027004a08e2013c2050236053458a83d123aa4c5c2b292fd0066117423c40258aea007a010c01708f1003605480031749002e05c814880030d5c000877100160094347400b80020034002877115920084026800b185900860008a45001231e2005c00b084500066ac80010042005c01c85ab1cda34ba010cd591a1235ac35e8d690f7646c2000c0210002012c63c4001804e037c6b58001008a29d2013c021004e34bc0078422804f009c01c85ab1ab100860028d5900a22e3c6168021159200bc61c812f1a1217cc00b91e9007216ac6974021985a00040288b8f18ea29140d785f718f2108c0d587a5053202cc5f283e10e6a0124010818b01be0f4c05781d302e60f344a581850701012605981af035605341f7400188460004522804918f10136028804f171d0006026800106ad01360288b8f185a0f543b98005009a2b241ab881f009f34240118018809b1dcc01283568097025434740218166008411690c91fa21fd4149881b25920b72022c6c91632011402587bb0445012e5648051171e003c684813702621ccc002802f054e3b548e383c50e2a0f62022cac900a22e3c63a86c91632003c684813707c2103c111881b0f761fd4002904f005e0ff45f2404395ae04dc57e4041801a0012000c001143100fe0008ff6807b00040b3403580020e32018c0010b7d00b60009240805700044f8402580023fe200dc00123b1005e997801b004a005c99991570059005e21180010be6115c2be8555025a04bc0a98025266600ac8ff80050036455c8148017006a00c401f803d17421cac60c403f95021cac55c403d831e00f45e68bdd0bfa03f201ec72b06ce317201ac0050f8a29c45a78b4116622de406583e30bfa2c92018c00123fe00140159333004a04b40a9812f0be6115c9bb833f2052455c00d8017005e15f42aa803117421afc8418c330c720a9401a4031a3fe00140159333004a04b40a9812f08ae455c00d8017005e)) (q (ReplayFast.packedGroup 2 0x1694012400580561dc4020802d003200a2001c02f0262002c01b8013007600cc00086bf0022014401e800302b251bc2ac8021006a0fec31c87f31032001450d801e8017002c019802f02622422005c051006e0084017803b00021afc008803d0016007c21e881b081e007c1f085d7002a30e4001400b8066) (q (ReplayFast.packedGroup 1 0x9c018800900050016006801c800700c400180010d9a00dc0288023007a00ec01780050035000e01b805100021b34011803d007600bc002801d0006) (ReplayFast.packedGroup 0 0x4aac0008003001e00fc00080310006005c3628005000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32422 : (runProg 6 (evenMask 217) (s32422,get4 s32422 0) p32422).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1.H3 := by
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
  have Z141 := (m.sepC 3 (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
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
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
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
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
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
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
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
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3934 := (m.poolC true [41] [2, 4] 0 1 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 39] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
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
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6482 := (m.poolC false [20, 46] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  intro h28 h30 h44 h46 h54 h64 h76 h80 h84 h99 h108 h114 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u16 := (R u80 Z758 80)
  have u20 := (R u84 Z970 84)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u63 := (R u127 Z3211 127)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s32422 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3575,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u80 (R u76 Z795 76) 80),(R Z4600 u114 114),(R u80 (R u76 Z795 76) 80),(R u80 (R u76 Z795 76) 80)⟩,⟨(R u127 Z1595 127),(R Z5536 u114 114),(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨(R Z2422 u63 63),Z6438,(R Z2422 u63 63),(R Z2422 u63 63)⟩⟩,⟨⟨(R u84 Z183 84),Z3833,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u84 Z1013 84),Z4964,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u44 Z1823 44),Z5663,(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨Z2667,Z6758,Z2667,Z2667⟩⟩,⟨⟨(R u71 Z361 71),Z4248,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u71 Z1167 71),Z5278,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z1971 u118 118),Z5772,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z6999 u28 28),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u76 Z580 76),(R Z4400 u114 114),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1390,Z5395,Z1390,Z1390⟩,⟨(R Z2186 u108 108),Z5986,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3321,(R Z7578 u28 28),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3619,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z845 65),Z4644,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u80 Z1646 80),(R Z5566 u114 114),(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨Z2449,Z6514,Z2449,Z2449⟩⟩,⟨⟨Z269,Z3881,Z269,Z269⟩,⟨Z1053,(R Z4999 u120 120),Z1053,Z1053⟩,⟨Z1856,(R Z5690 u120 120),Z1856,Z1856⟩,⟨Z2719,(R Z6843 u28 28),Z2719,Z2719⟩⟩,⟨⟨(R u65 Z422 65),Z4283,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u84 Z1220 84),Z5308,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u71 Z2007 71),Z5797,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z3020 57),(R Z7128 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z641,(R Z4447 u114 114),Z641,Z641⟩,⟨(R u76 Z1436 76),Z5429,(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨(R (R Z2240 u99 99) u108 108),(R Z6074 u99 99),(R (R Z2240 u99 99) u108 108),(R (R Z2240 u99 99) u108 108)⟩,⟨Z3380,(R (R Z7645 u28 28) u99 99),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3691,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z915 u114 114),(R Z4686 u114 114),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨(R Z1706 u99 99),Z5596,(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨(R u121 Z2547 121),Z6622,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u7 Z304 7),Z4091,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1088,Z5040,Z1088,Z1088⟩,⟨Z1899,(R Z5719 u114 114),Z1899,Z1899⟩,⟨(R u62 (R u54 Z2780 54) 62),Z6885,(R u62 (R u54 Z2780 54) 62),(R u62 (R u54 Z2780 54) 62)⟩⟩,⟨⟨(R u76 Z470 76),Z4322,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u121 Z1279 121),Z5338,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2067,Z5821,Z2067,Z2067⟩,⟨(R Z3118 u108 108),(R Z7258 u99 99),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨Z683,Z4515,Z683,Z683⟩,⟨(R Z1495 u125 125),(R Z5470 u120 120),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2295,Z6162,Z2295,Z2295⟩,⟨Z3441,(R (R Z7752 u28 28) u99 99),Z3441,Z3441⟩⟩⟩,⟨⟨⟨Z87,Z3757,Z87,Z87⟩,⟨(R u84 Z997 84),(R Z4934 u120 120),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1760,(R Z5626 u114 114),Z1760,Z1760⟩,⟨Z2630,(R Z6724 u99 99),Z2630,Z2630⟩⟩,⟨⟨(R u71 Z325 71),Z4212,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1128 u118 118),(R Z5232 u120 120),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z1928,Z5745,Z1928,Z1928⟩,⟨(R u127 Z2865 127),Z6920,(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨(R Z514 u12 12),(R Z4360 u120 120),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1355,(R Z5367 u114 114),Z1355,Z1355⟩,⟨(R u121 Z2112 121),(R Z5853 u114 114),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u127 Z3256 127),(R Z7357 u28 28),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u7 Z725 7),Z4562,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1553,(R Z5495 u114 114),Z1553,Z1553⟩,⟨(R Z2346 u125 125),Z6366,(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3517⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3593,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u80 Z799 80),(R Z4612 u120 120),(R u80 Z799 80),(R u80 Z799 80)⟩,⟨Z1606,Z5542,Z1606,Z1606⟩,⟨Z2429,(R Z6454 u28 28),Z2429,Z2429⟩⟩,⟨⟨Z194,Z3841,Z194,Z194⟩,⟨(R u84 Z1017 84),Z4972,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u44 Z1827 44),Z5668,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨Z2672,(R Z6772 u99 99),Z2672,Z2672⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),Z4258,(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨(R u71 Z1174 71),(R Z5289 u120 120),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z1976 u118 118),(R Z5777 u114 114),(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u121 Z2953 121),(R Z7020 u99 99),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R (R u76 Z596 76) u108 108),Z4414,(R (R u76 Z596 76) u108 108),(R (R u76 Z596 76) u108 108)⟩,⟨Z1421,(R Z5403 u114 114),Z1421,Z1421⟩,⟨(R u44 Z2191 44),(R Z6002 u99 99),(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨Z3333,(R (R Z7590 u28 28) u99 99),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3635,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u65 Z856 65),(R Z4664 u120 120),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1654,(R Z5573 u114 114),Z1654,Z1654⟩,⟨Z2482,(R Z6538 u28 28),Z2482,Z2482⟩⟩,⟨⟨Z288,Z4056,Z288,Z288⟩,⟨Z1062,Z5014,Z1062,Z1062⟩,⟨(R (R Z1865 u99 99) u108 108),(R (R Z5695 u114 114) u120 120),(R (R Z1865 u99 99) u108 108),(R (R Z1865 u99 99) u108 108)⟩,⟨Z2735,(R Z6856 u99 99),Z2735,Z2735⟩⟩,⟨⟨(R u65 Z430 65),(R Z4291 u114 114),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1235,Z5317,Z1235,Z1235⟩,⟨(R u71 Z2019 71),(R Z5802 u114 114),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z3033 57),(R Z7155 u99 99),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z649,(R Z4459 u120 120),Z649,Z649⟩,⟨(R u84 (R u76 Z1440 76) 84),Z5444,(R u84 (R u76 Z1440 76) 84),(R u84 (R u76 Z1440 76) 84)⟩,⟨(R u44 Z2245 44),Z6098,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨Z3386,(R Z7705 u99 99),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3715,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z940 u20 20),(R Z4699 u120 120),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1733,Z5609,Z1733,Z1733⟩,⟨(R u54 Z2561 54),(R Z6646 u99 99),(R u54 Z2561 54),(R u54 Z2561 54)⟩⟩,⟨⟨(R u7 Z309 7),Z4102,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1105,(R Z5045 u114 114),Z1105,Z1105⟩,⟨Z1905,(R Z5726 u114 114),Z1905,Z1905⟩,⟨(R u62 (R u54 Z2787 54) 62),Z6890,(R u62 (R u54 Z2787 54) 62),(R u62 (R u54 Z2787 54) 62)⟩⟩,⟨⟨(R u76 Z477 76),Z4332,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1296,Z5345,Z1296,Z1296⟩,⟨(R Z2077 u120 120),(R Z5826 u114 114),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u126 Z3202 126),(R Z7276 u99 99),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u80 Z689 80),(R Z4532 u114 114),(R u80 Z689 80),(R u80 Z689 80)⟩,⟨(R Z1499 u125 125),Z5476,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z6194 u28 28),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3452,(R Z7768 u28 28),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3764,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z1001 84),Z4942,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R Z1764 u114 114),Z5634,(R Z1764 u114 114),(R Z1764 u114 114)⟩,⟨Z2643,Z6735,Z2643,Z2643⟩⟩,⟨⟨(R u71 Z329 71),Z4218,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1137 7),Z5245,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1937,Z5754,Z1937,Z1937⟩,⟨(R Z2874 u120 120),Z6953,(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩,⟨⟨Z519,Z4376,Z519,Z519⟩,⟨(R Z1364 u28 28),Z5374,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u121 Z2121 121),(R Z5858 u114 114),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u127 (R Z3260 u125 125) 127),(R Z7491 u28 28),(R u127 (R Z3260 u125 125) 127),(R u127 (R Z3260 u125 125) 127)⟩⟩,⟨⟨(R u80 (R u71 Z740 71) 80),(R Z4567 u114 114),(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨Z1564,(R Z5503 u120 120),Z1564,Z1564⟩,⟨(R u126 Z2382 126),Z6382,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3545⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3609,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u80 Z804 80),(R Z4627 u114 114),(R u80 Z804 80),(R u80 Z804 80)⟩,⟨(R (R (R Z1630 u16 16) u30 30) u64 64),Z5549,(R (R (R Z1630 u16 16) u30 30) u64 64),(R (R (R Z1630 u16 16) u30 30) u64 64)⟩,⟨Z2434,Z6482,Z2434,Z2434⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3860,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z1022 84),Z4984,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1831,(R Z5674 u114 114),Z1831,Z1831⟩,⟨Z2680,(R Z6811 u99 99),Z2680,Z2680⟩⟩,⟨⟨(R u71 Z370 71),Z4270,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1202,Z5296,Z1202,Z1202⟩,⟨(R u7 Z1986 7),Z5784,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2961 121),Z7062,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z620,Z4432,Z620,Z620⟩,⟨(R u76 Z1426 76),(R Z5409 u120 120),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u44 Z2198 44),Z6022,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨Z3352,(R Z7595 u28 28),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3645,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z887 u20 20),(R Z4675 u114 114),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u1 Z1672 1),(R Z5581 u120 120),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u80 Z2490 80),(R Z6558 u28 28),(R u80 Z2490 80),(R u80 Z2490 80)⟩⟩,⟨⟨Z292,Z4071,Z292,Z292⟩,⟨Z1072,Z5022,Z1072,Z1072⟩,⟨(R (R Z1869 u99 99) u108 108),(R Z5702 u120 120),(R (R Z1869 u99 99) u108 108),(R (R Z1869 u99 99) u108 108)⟩,⟨Z2764,(R Z6864 u99 99),Z2764,Z2764⟩⟩,⟨⟨Z446,(R Z4302 u120 120),Z446,Z446⟩,⟨(R u57 Z1248 57),Z5325,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2044,(R Z5808 u120 120),Z2044,Z2044⟩,⟨(R u127 (R u121 Z3055 121) 127),Z7185,(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨Z657,Z4474,Z657,Z657⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5451 u120 120),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u44 Z2253 44),Z6122,(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨Z3413,(R Z7735 u28 28),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3733,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z944 84),(R Z4711 u120 120),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1739,(R Z5614 u120 120),Z1739,Z1739⟩,⟨(R u54 Z2579 54),Z6666,(R u54 Z2579 54),(R u54 Z2579 54)⟩⟩,⟨⟨(R u7 Z316 7),Z4191,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1113,Z5197,Z1113,Z1113⟩,⟨Z1914,(R Z5732 u114 114),Z1914,Z1914⟩,⟨Z2825,(R Z6894 u99 99),Z2825,Z2825⟩⟩,⟨⟨(R u76 Z481 76),Z4340,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5353,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R Z2081 u120 120),(R Z5835 u120 120),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u126 Z3209 126),(R Z7322 u28 28),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z696,Z4546,Z696,Z696⟩,⟨(R u126 Z1536 126),Z5483,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2325,Z6230,Z2325,Z2325⟩,⟨Z3489,(R Z7800 u99 99),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3795,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z1005 84),Z4950,(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨Z1789,(R Z5639 u114 114),Z1789,Z1789⟩,⟨Z2657,(R Z6741 u99 99),Z2657,Z2657⟩⟩,⟨⟨(R u71 Z333 71),Z4228,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u7 Z1145 7),Z5258,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1952,Z5759,Z1952,Z1952⟩,⟨(R u54 Z2890 54),(R Z6964 u99 99),(R u54 Z2890 54),(R u54 Z2890 54)⟩⟩,⟨⟨(R u76 Z526 76),Z4383,(R u76 Z526 76),(R u76 Z526 76)⟩,⟨Z1375,Z5380,Z1375,Z1375⟩,⟨(R u121 Z2128 121),(R Z5869 u120 120),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u127 (R u126 Z3293 126) 127),Z7510,(R u127 (R u126 Z3293 126) 127),(R u127 (R u126 Z3293 126) 127)⟩⟩,⟨⟨(R u71 Z748 71),(R Z4580 u120 120),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1580,Z5511,Z1580,Z1580⟩,⟨(R u126 Z2390 126),Z6402,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3551⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3614,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u1 Z817 1),Z4634,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u80 Z1638 80),Z5557,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u127 Z2441 127),Z6498,(R u127 Z2441 127),(R u127 Z2441 127)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3864,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1044,Z4992,Z1044,Z1044⟩,⟨(R u44 Z1835 44),(R Z5681 u114 114),(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨(R u84 Z2701 84),(R Z6832 u99 99),(R u84 Z2701 84),(R u84 Z2701 84)⟩⟩,⟨⟨(R u1 Z398 1),Z4278,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u84 Z1209 84),(R Z5301 u114 114),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u7 Z1993 7),Z5792,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7100 u99 99),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z629,Z4440,Z629,Z629⟩,⟨(R u84 Z1431 84),(R Z5415 u120 120),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R (R Z2236 u99 99) u108 108),Z6054,(R (R Z2236 u99 99) u108 108),(R (R Z2236 u99 99) u108 108)⟩,⟨Z3359,(R Z7616 u99 99),Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z35,Z3661,Z35,Z35⟩,⟨(R u84 Z901 84),(R Z4680 u114 114),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u65 Z1694 65),Z5590,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u57 Z2509 57),Z6594,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨Z296,Z4082,Z296,Z296⟩,⟨Z1077,Z5027,Z1077,Z1077⟩,⟨Z1893,(R Z5711 u114 114),Z1893,Z1893⟩,⟨(R (R Z2770 u118 118) u125 125),Z6869,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨(R Z461 u12 12),Z4308,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u121 Z1271 121),Z5330,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2056,(R Z5817 u114 114),Z2056,Z2056⟩,⟨(R u121 Z3059 121),(R Z7248 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R (R (R Z678 u16 16) u30 30) u46 46),(R Z4492 u114 114),(R (R (R Z678 u16 16) u30 30) u46 46),(R (R (R Z678 u16 16) u30 30) u46 46)⟩,⟨Z1476,Z5464,Z1476,Z1476⟩,⟨(R u44 (R Z2264 u12 12) 44),Z6138,(R u44 (R Z2264 u12 12) 44),(R u44 (R Z2264 u12 12) 44)⟩,⟨Z3425,(R Z7743 u28 28),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3741,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z950 84),(R Z4722 u120 120),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1751,Z5621,Z1751,Z1751⟩,⟨Z2619,Z6702,Z2619,Z2619⟩⟩,⟨⟨(R u71 Z320 71),Z4199,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1124 u118 118),Z5206,(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z1923,(R Z5739 u114 114),Z1923,Z1923⟩,⟨(R Z2849 u63 63),Z6899,(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨Z485,(R Z4348 u114 114),Z485,Z485⟩,⟨Z1338,(R Z5357 u114 114),Z1338,Z1338⟩,⟨(R u57 Z2089 57),(R Z5841 u114 114),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u127 Z3246 127),(R Z7346 u99 99),(R u127 Z3246 127),(R u127 Z3246 127)⟩⟩,⟨⟨(R u7 Z719 7),Z4558,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u126 Z1544 126),Z5489,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2336,Z6350,Z2336,Z2336⟩,⟨Z3501,(R Z7825 u99 99),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3821,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u84 Z1009 84),Z4956,(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨Z1819,(R Z5647 u120 120),Z1819,Z1819⟩,⟨(R Z2663 u99 99),Z6748,(R Z2663 u99 99),(R Z2663 u99 99)⟩⟩,⟨⟨(R u7 Z338 7),Z4240,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u71 Z1158 71),Z5266,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z1961,Z5766,Z1961,Z1961⟩,⟨(R u57 Z2940 57),Z6990,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u76 Z574 76),Z4391,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1385,Z5388,Z1385,Z1385⟩,⟨(R u44 Z2151 44),Z5966,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u126 Z3306 126),(R (R Z7524 u28 28) u99 99),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u80 Z788 80),Z4594,(R u80 Z788 80),(R u80 Z788 80)⟩,⟨(R u127 Z1589 127),Z5522,(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨Z2396,Z6418,Z2396,Z2396⟩,Z3569⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3579,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u80 (R u76 Z796 76) 80),Z4602,(R u80 (R u76 Z796 76) 80),(R u80 (R u76 Z796 76) 80)⟩,⟨(R u127 Z1597 127),Z5538,(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨Z2423,Z6442,Z2423,Z2423⟩⟩,⟨⟨(R u84 (R u76 Z184 76) 84),Z3835,(R u84 (R u76 Z184 76) 84),(R u84 (R u76 Z184 76) 84)⟩,⟨(R u84 Z1014 84),Z4966,(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨Z1824,Z5664,Z1824,Z1824⟩,⟨Z2668,Z6759,Z2668,Z2668⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),Z4254,(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨(R u71 Z1169 71),(R Z5279 u114 114),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z1973 u118 118),(R Z5774 u114 114),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u121 Z2949 121),(R Z7016 u99 99),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u80 (R u76 Z583 76) 80),Z4407,(R u80 (R u76 Z583 76) 80),(R u80 (R u76 Z583 76) 80)⟩,⟨Z1391,(R Z5397 u114 114),Z1391,Z1391⟩,⟨Z2187,(R Z5990 u28 28),Z2187,Z2187⟩,⟨Z3322,(R Z7581 u99 99),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3620,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z847 65),(R Z4650 u114 114),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u80 Z1649 80),(R Z5569 u120 120),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨Z2454,Z6522,Z2454,Z2454⟩⟩,⟨⟨Z270,Z3934,Z270,Z270⟩,⟨Z1054,(R Z5006 u114 114),Z1054,Z1054⟩,⟨Z1857,Z5691,Z1857,Z1857⟩,⟨(R u54 Z2722 54),(R Z6845 u28 28),(R u54 Z2722 54),(R u54 Z2722 54)⟩⟩,⟨⟨(R u65 Z424 65),Z4284,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1222,(R Z5310 u120 120),Z1222,Z1222⟩,⟨(R u71 Z2012 71),Z5798,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z3021 57),(R (R Z7130 u28 28) u99 99),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z644,(R Z4448 u114 114),Z644,Z644⟩,⟨(R u84 (R u76 Z1437 76) 84),Z5433,(R u84 (R u76 Z1437 76) 84),(R u84 (R u76 Z1437 76) 84)⟩,⟨(R Z2241 u99 99),Z6078,(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨Z3382,(R Z7671 u99 99),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3696,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z917,(R Z4687 u114 114),Z917,Z917⟩,⟨Z1712,(R Z5602 u114 114),Z1712,Z1712⟩,⟨(R u121 Z2548 121),(R Z6630 u99 99),(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u7 Z305 7),Z4096,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u54 Z1089 54),(R Z5042 u114 114),(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨Z1900,Z5721,Z1900,Z1900⟩,⟨(R u62 (R u54 Z2781 54) 62),Z6887,(R u62 (R u54 Z2781 54) 62),(R u62 (R u54 Z2781 54) 62)⟩⟩,⟨⟨Z472,Z4326,Z472,Z472⟩,⟨(R u121 Z1280 121),Z5340,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2069,(R Z5823 u114 114),Z2069,Z2069⟩,⟨(R Z3120 u108 108),Z7262,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨Z684,Z4518,Z684,Z684⟩,⟨(R Z1496 u125 125),Z5471,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2310,Z6166,Z2310,Z2310⟩,⟨Z3443,(R (R Z7753 u28 28) u99 99),Z3443,Z3443⟩⟩⟩,⟨⟨⟨Z88,Z3759,Z88,Z88⟩,⟨(R u84 Z998 84),Z4935,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R Z1761 u114 114),(R Z5629 u120 120),(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨Z2632,Z6726,Z2632,Z2632⟩⟩,⟨⟨(R u71 Z326 71),Z4214,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1129,Z5233,Z1129,Z1129⟩,⟨(R u54 Z1930 54),(R Z5747 u120 120),(R u54 Z1930 54),(R u54 Z1930 54)⟩,⟨(R u127 Z2866 127),(R Z6922 u28 28),(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨(R Z515 u12 12),Z4362,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1358,(R Z5370 u120 120),Z1358,Z1358⟩,⟨(R u121 Z2115 121),(R (R Z5854 u114 114) u120 120),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u127 Z3257 127),(R Z7360 u28 28),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u80 (R u71 Z733 71) 80),Z4563,(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨Z1554,(R (R Z5496 u114 114) u120 120),Z1554,Z1554⟩,⟨(R Z2347 u125 125),Z6370,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3519⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3595,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u80 (R u76 Z801 76) 80),Z4614,(R u80 (R u76 Z801 76) 80),(R u80 (R u76 Z801 76) 80)⟩,⟨(R (R (R Z1627 u16 16) u28 28) u30 30),Z5544,(R (R (R Z1627 u16 16) u28 28) u30 30),(R (R (R Z1627 u16 16) u28 28) u30 30)⟩,⟨(R u127 Z2430 127),Z6462,(R u127 Z2430 127),(R u127 Z2430 127)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3854,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z1019 84),(R Z4973 u114 114),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1828,(R Z5669 u120 120),Z1828,Z1828⟩,⟨Z2674,Z6774,Z2674,Z2674⟩⟩,⟨⟨(R u71 Z367 71),Z4259,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u71 Z1175 71),(R Z5292 u114 114),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z1977,(R Z5780 u120 120),Z1977,Z1977⟩,⟨(R u121 Z2955 121),Z7025,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z599,Z4416,Z599,Z599⟩,⟨(R u84 Z1422 84),(R Z5404 u114 114),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u44 Z2194 44),Z6006,(R u44 Z2194 44),(R u44 Z2194 44)⟩,⟨Z3339,(R Z7591 u28 28),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3641,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z859,Z4666,Z859,Z859⟩,⟨Z1659,(R (R Z5574 u114 114) u120 120),Z1659,Z1659⟩,⟨(R u80 Z2484 80),(R (R Z6542 u28 28) u99 99),(R u80 Z2484 80),(R u80 Z2484 80)⟩⟩,⟨⟨Z289,Z4058,Z289,Z289⟩,⟨Z1064,(R Z5015 u114 114),Z1064,Z1064⟩,⟨(R (R Z1866 u99 99) u108 108),(R Z5696 u114 114),(R (R Z1866 u99 99) u108 108),(R (R Z1866 u99 99) u108 108)⟩,⟨Z2738,Z6858,Z2738,Z2738⟩⟩,⟨⟨(R u65 Z431 65),(R Z4292 u114 114),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u57 Z1239 57),Z5320,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u71 Z2023 71),(R Z5803 u114 114),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z3034 57),(R Z7156 u99 99),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z650,Z4462,Z650,Z650⟩,⟨Z1447,Z5446,Z1447,Z1447⟩,⟨(R u44 Z2247 44),Z6102,(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨Z3388,(R Z7713 u99 99),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3725,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z941 u20 20),(R Z4700 u120 120),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1734,Z5610,Z1734,Z1734⟩,⟨(R u54 Z2567 54),(R Z6650 u99 99),(R u54 Z2567 54),(R u54 Z2567 54)⟩⟩,⟨⟨(R u7 Z312 7),(R Z4110 u120 120),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1107,(R Z5048 u120 120),Z1107,Z1107⟩,⟨Z1908,Z5727,Z1908,Z1908⟩,⟨(R u62 (R u54 Z2789 54) 62),(R Z6891 u28 28),(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩⟩,⟨⟨(R u76 Z478 76),Z4334,(R u76 Z478 76),(R u76 Z478 76)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5346 u114 114),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2078,Z5828,Z2078,Z2078⟩,⟨(R u126 Z3203 126),(R Z7310 u28 28),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u80 Z690 80),(R Z4542 u120 120),(R u80 Z690 80),(R u80 Z690 80)⟩,⟨(R u126 Z1530 126),(R Z5478 u120 120),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6202,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3454,(R Z7769 u99 99),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3776,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z1002 84),Z4945,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1773,(R Z5635 u120 120),Z1773,Z1773⟩,⟨Z2646,Z6737,Z2646,Z2646⟩⟩,⟨⟨(R u71 Z330 71),Z4219,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1139 7),(R Z5252 u114 114),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u54 Z1940 54),(R Z5755 u114 114),(R u54 Z1940 54),(R u54 Z1940 54)⟩,⟨Z2884,Z6957,Z2884,Z2884⟩⟩,⟨⟨(R u76 Z522 76),Z4379,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R Z1365 u28 28),Z5375,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u121 Z2123 121),(R (R Z5860 u114 114) u120 120),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u127 (R Z3261 u125 125) 127),(R Z7494 u99 99),(R u127 (R Z3261 u125 125) 127),(R u127 (R Z3261 u125 125) 127)⟩⟩,⟨⟨(R u71 Z742 71),(R Z4568 u114 114),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1565,(R Z5506 u120 120),Z1565,Z1565⟩,⟨(R u126 Z2384 126),Z6390,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3546⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3611,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u80 Z808 80),(R Z4628 u114 114),(R u80 Z808 80),(R u80 Z808 80)⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),Z5552,(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u127 Z2435 127),Z6486,(R u127 Z2435 127),(R u127 Z2435 127)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3861,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1023,(R Z4985 u114 114),Z1023,Z1023⟩,⟨(R u44 Z1832 44),Z5676,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨Z2683,Z6818,Z2683,Z2683⟩⟩,⟨⟨Z387,Z4271,Z387,Z387⟩,⟨(R Z1203 u20 20),(R Z5298 u114 114),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u7 Z1987 7),(R Z5786 u120 120),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2962 121),Z7083,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z621,Z4434,Z621,Z621⟩,⟨(R u84 (R u76 Z1428 76) 84),Z5410,(R u84 (R u76 Z1428 76) 84),(R u84 (R u76 Z1428 76) 84)⟩,⟨Z2200,Z6026,Z2200,Z2200⟩,⟨Z3353,(R Z7596 u28 28),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3647,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z891 84),(R Z4676 u114 114),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u1 Z1674 1),Z5582,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u80 Z2495 80),(R Z6562 u28 28),(R u80 Z2495 80),(R u80 Z2495 80)⟩⟩,⟨⟨Z293,Z4072,Z293,Z293⟩,⟨Z1074,(R Z5023 u114 114),Z1074,Z1074⟩,⟨(R Z1870 u108 108),(R Z5705 u120 120),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R (R Z2766 u118 118) u125 125),(R Z6866 u99 99),(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨Z450,(R Z4303 u120 120),Z450,Z450⟩,⟨(R u121 Z1265 121),Z5327,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2052,(R Z5811 u120 120),Z2052,Z2052⟩,⟨(R u127 (R u121 Z3056 121) 127),(R Z7208 u99 99),(R u127 (R u121 Z3056 121) 127),(R u127 (R u121 Z3056 121) 127)⟩⟩,⟨⟨(R (R (R Z675 u16 16) u30 30) u46 46),Z4478,(R (R (R Z675 u16 16) u30 30) u46 46),(R (R (R Z675 u16 16) u30 30) u46 46)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5452,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u44 Z2254 44),Z6126,(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨Z3415,(R Z7736 u28 28),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3735,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z945 84),(R Z4712 u120 120),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1740,Z5615,Z1740,Z1740⟩,⟨(R Z2584 u58 58),Z6670,(R Z2584 u58 58),(R Z2584 u58 58)⟩⟩,⟨⟨(R u7 Z317 7),Z4194,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1114,Z5198,Z1114,Z1114⟩,⟨Z1919,Z5734,Z1919,Z1919⟩,⟨Z2826,Z6895,Z2826,Z2826⟩⟩,⟨⟨(R u76 Z482 76),Z4344,(R u76 Z482 76),(R u76 Z482 76)⟩,⟨Z1331,Z5354,Z1331,Z1331⟩,⟨(R Z2082 u120 120),(R Z5838 u114 114),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u126 (R (R Z3210 u118 118) u125 125) 126),(R Z7333 u28 28),(R u126 (R (R Z3210 u118 118) u125 125) 126),(R u126 (R (R Z3210 u118 118) u125 125) 126)⟩⟩,⟨⟨Z703,Z4548,Z703,Z703⟩,⟨(R u126 Z1539 126),Z5484,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2330,(R Z6254 u28 28),Z2330,Z2330⟩,⟨Z3491,(R Z7801 u99 99),Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z141,Z3799,Z141,Z141⟩,⟨(R u84 Z1006 84),Z4952,(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z1790,(R (R Z5640 u114 114) u120 120),Z1790,Z1790⟩,⟨(R Z2660 u99 99),Z6743,(R Z2660 u99 99),(R Z2660 u99 99)⟩⟩,⟨⟨Z334,(R Z4230 u114 114),Z334,Z334⟩,⟨(R u7 Z1146 7),Z5259,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1954,Z5761,Z1954,Z1954⟩,⟨(R u54 Z2891 54),(R Z6972 u28 28),(R u54 Z2891 54),(R u54 Z2891 54)⟩⟩,⟨⟨(R u76 Z529 76),Z4384,(R u76 Z529 76),(R u76 Z529 76)⟩,⟨Z1376,Z5383,Z1376,Z1376⟩,⟨Z2131,Z5954,Z2131,Z2131⟩,⟨(R u127 (R u126 Z3294 126) 127),(R Z7515 u99 99),(R u127 (R u126 Z3294 126) 127),(R u127 (R u126 Z3294 126) 127)⟩⟩,⟨⟨(R u71 Z749 71),Z4582,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u127 Z1583 127),(R Z5515 u114 114),(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨(R u126 Z2391 126),Z6406,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3563⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3615,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u1 Z823 1),Z4636,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u80 Z1640 80),(R Z5560 u114 114),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u127 Z2443 127),Z6502,(R u127 Z2443 127),(R u127 Z2443 127)⟩⟩,⟨⟨Z247,Z3866,Z247,Z247⟩,⟨Z1046,Z4993,Z1046,Z1046⟩,⟨(R u44 Z1836 44),(R Z5684 u120 120),(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨(R u84 Z2702 84),(R Z6839 u28 28),(R u84 Z2702 84),(R u84 Z2702 84)⟩⟩,⟨⟨(R u65 Z415 65),Z4279,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1210,(R Z5304 u120 120),Z1210,Z1210⟩,⟨(R u7 Z1995 7),(R Z5793 u120 120),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7107,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z631,Z4443,Z631,Z631⟩,⟨(R u76 Z1432 76),Z5421,(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨(R (R Z2237 u99 99) u108 108),Z6058,(R (R Z2237 u99 99) u108 108),(R (R Z2237 u99 99) u108 108)⟩,⟨Z3372,(R Z7636 u99 99),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3663,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z902 84),(R (R Z4682 u114 114) u120 120),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u65 Z1695 65),Z5591,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u57 Z2518 57),(R Z6602 u99 99),(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨Z297,Z4084,Z297,Z297⟩,⟨Z1079,(R Z5033 u120 120),Z1079,Z1079⟩,⟨Z1894,(R Z5714 u120 120),Z1894,Z1894⟩,⟨(R Z2771 u125 125),Z6875,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R Z462 u12 12),Z4315,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u121 Z1274 121),Z5333,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2057,Z5818,Z2057,Z2057⟩,⟨(R u121 Z3060 121),(R (R Z7250 u28 28) u99 99),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u80 Z679 80),(R Z4502 u120 120),(R u80 Z679 80),(R u80 Z679 80)⟩,⟨Z1484,Z5466,Z1484,Z1484⟩,⟨(R u44 (R Z2266 u12 12) 44),(R Z6142 u99 99),(R u44 (R Z2266 u12 12) 44),(R u44 (R Z2266 u12 12) 44)⟩,⟨Z3427,(R Z7746 u28 28),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3750,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z952 84),(R Z4723 u120 120),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1753,(R Z5622 u120 120),Z1753,Z1753⟩,⟨Z2620,Z6710,Z2620,Z2620⟩⟩,⟨⟨(R u71 Z321 71),Z4203,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1125 u118 118),(R Z5219 u120 120),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z1924,(R (R Z5740 u114 114) u120 120),Z1924,Z1924⟩,⟨(R Z2850 u63 63),Z6900,(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨Z486,Z4350,Z486,Z486⟩,⟨Z1339,(R Z5360 u120 120),Z1339,Z1339⟩,⟨(R u57 Z2095 57),(R Z5844 u120 120),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u127 Z3247 127),(R Z7353 u28 28),(R u127 Z3247 127),(R u127 Z3247 127)⟩⟩,⟨⟨(R u7 Z720 7),Z4559,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u126 Z1545 126),(R Z5491 u120 120),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R Z2342 u125 125),Z6354,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3503,(R Z7830 u99 99),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z3823,(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨(R u84 Z1010 84),Z4959,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u44 Z1820 44),(R Z5650 u120 120),(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R Z2664 u99 99),(R Z6754 u28 28),(R Z2664 u99 99),(R Z2664 u99 99)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4243 u120 120),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1161 71),(R Z5271 u114 114),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z1963,(R Z5768 u114 114),Z1963,Z1963⟩,⟨(R u57 Z2941 57),(R Z6992 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u76 Z575 76),Z4396,(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1387,Z5390,Z1387,Z1387⟩,⟨(R (R Z2161 u46 46) u58 58),Z5974,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3317,(R Z7532 u99 99),Z3317,Z3317⟩⟩,⟨⟨(R u80 (R u76 Z790 76) 80),Z4596,(R u80 (R u76 Z790 76) 80),(R u80 (R u76 Z790 76) 80)⟩,⟨Z1590,Z5525,Z1590,Z1590⟩,⟨Z2401,(R Z6422 u99 99),Z2401,Z2401⟩,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3589,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u80 (R u76 Z797 76) 80),Z4606,(R u80 (R u76 Z797 76) 80),(R u80 (R u76 Z797 76) 80)⟩,⟨(R u127 Z1598 127),(R Z5539 u120 120),(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨(R Z2427 u63 63),Z6446,(R Z2427 u63 63),(R Z2427 u63 63)⟩⟩,⟨⟨(R u84 Z186 84),Z3837,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u84 Z1015 84),Z4967,(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨Z1825,Z5665,Z1825,Z1825⟩,⟨Z2669,Z6761,Z2669,Z2669⟩⟩,⟨⟨(R u71 Z363 71),Z4255,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z1171 71),(R Z5282 u120 120),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z1974 u118 118),(R Z5775 u114 114),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u121 Z2951 121),(R Z7017 u99 99),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u80 (R u76 Z584 76) 80),(R Z4411 u120 120),(R u80 (R u76 Z584 76) 80),(R u80 (R u76 Z584 76) 80)⟩,⟨Z1392,(R Z5400 u120 120),Z1392,Z1392⟩,⟨(R Z2188 u108 108),Z5994,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3323,(R Z7588 u28 28),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3632,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z849 65),(R Z4651 u114 114),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u80 Z1651 80),Z5570,(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R u44 Z2459 44),Z6526,(R u44 Z2459 44),(R u44 Z2459 44)⟩⟩,⟨⟨Z272,Z3939,Z272,Z272⟩,⟨Z1056,(R Z5009 u120 120),Z1056,Z1056⟩,⟨Z1860,(R Z5693 u114 114),Z1860,Z1860⟩,⟨(R u54 Z2726 54),(R Z6846 u28 28),(R u54 Z2726 54),(R u54 Z2726 54)⟩⟩,⟨⟨(R u65 Z427 65),Z4288,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u84 Z1225 84),Z5313,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u71 Z2013 71),(R Z5799 u120 120),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z3022 57),(R Z7145 u99 99),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z646,Z4455,Z646,Z646⟩,⟨(R u84 Z1438 84),(R Z5437 u114 114),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u44 Z2243 44),Z6082,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z3384,(R (R Z7690 u28 28) u99 99),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3708,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z935,(R Z4688 u114 114),Z935,Z935⟩,⟨Z1726,(R Z5605 u120 120),Z1726,Z1726⟩,⟨(R u121 Z2550 121),(R Z6634 u99 99),(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4099 u114 114),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1103,(R Z5043 u114 114),Z1103,Z1103⟩,⟨Z1902,(R Z5722 u120 120),Z1902,Z1902⟩,⟨(R u62 (R u54 Z2783 54) 62),Z6888,(R u62 (R u54 Z2783 54) 62),(R u62 (R u54 Z2783 54) 62)⟩⟩,⟨⟨Z473,Z4327,Z473,Z473⟩,⟨Z1282,Z5341,Z1282,Z1282⟩,⟨Z2071,(R Z5824 u114 114),Z2071,Z2071⟩,⟨(R Z3121 u108 108),(R Z7265 u99 99),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨Z685,Z4523,Z685,Z685⟩,⟨(R Z1497 u125 125),Z5474,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6178,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3445,(R Z7761 u28 28),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3762,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z999 84),Z4940,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R Z1762 u114 114),Z5630,(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨Z2634,Z6731,Z2634,Z2634⟩⟩,⟨⟨(R u71 Z327 71),Z4215,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u7 Z1132 7),(R Z5241 u114 114),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1931,Z5748,Z1931,Z1931⟩,⟨(R u127 Z2868 127),Z6947,(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨(R Z517 u12 12),Z4364,(R Z517 u12 12),(R Z517 u12 12)⟩,⟨Z1361,Z5371,Z1361,Z1361⟩,⟨(R u121 Z2117 121),(R Z5855 u114 114),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u127 (R Z3258 u125 125) 127),Z7367,(R u127 (R Z3258 u125 125) 127),(R u127 (R Z3258 u125 125) 127)⟩⟩,⟨⟨(R u80 (R u71 Z736 71) 80),Z4564,(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨Z1555,(R Z5497 u114 114),Z1555,Z1555⟩,⟨(R u126 Z2377 126),(R Z6374 u99 99),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3521⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3596,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u80 (R u76 Z802 76) 80),Z4616,(R u80 (R u76 Z802 76) 80),(R u80 (R u76 Z802 76) 80)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5545 u114 114),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2432,(R Z6466 u99 99),Z2432,Z2432⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3858,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z1020 84),(R Z4976 u120 120),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R u44 Z1829 44),Z5670,(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨Z2677,(R Z6799 u99 99),Z2677,Z2677⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),Z4263,(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨Z1182,Z5294,Z1182,Z1182⟩,⟨(R u7 Z1981 7),Z5781,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2956 121),(R Z7046 u99 99),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z602,Z4430,Z602,Z602⟩,⟨(R u76 Z1423 76),(R (R Z5405 u114 114) u120 120),(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨(R u44 Z2196 44),Z6010,(R u44 Z2196 44),(R u44 Z2196 44)⟩,⟨Z3341,(R Z7592 u28 28),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3642,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z864,Z4668,Z864,Z864⟩,⟨(R u1 Z1663 1),(R Z5575 u114 114),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2488,(R Z6546 u28 28),Z2488,Z2488⟩⟩,⟨⟨Z290,Z4067,Z290,Z290⟩,⟨Z1067,(R Z5018 u120 120),Z1067,Z1067⟩,⟨(R Z1867 u99 99),(R Z5699 u120 120),(R Z1867 u99 99),(R Z1867 u99 99)⟩,⟨Z2757,Z6861,Z2757,Z2757⟩⟩,⟨⟨Z436,Z4294,Z436,Z436⟩,⟨(R u57 Z1242 57),(R Z5321 u114 114),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2030,(R (R Z5804 u114 114) u120 120),Z2030,Z2030⟩,⟨(R u127 (R u121 Z3045 121) 127),(R Z7178 u28 28),(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩,⟨⟨Z651,Z4464,Z651,Z651⟩,⟨Z1458,Z5447,Z1458,Z1458⟩,⟨(R u44 Z2248 44),Z6114,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨Z3390,(R Z7716 u99 99),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3729,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z942 u20 20),Z4702,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1735,(R Z5611 u114 114),Z1735,Z1735⟩,⟨(R u54 Z2573 54),Z6654,(R u54 Z2573 54),(R u54 Z2573 54)⟩⟩,⟨⟨(R u7 Z314 7),Z4114,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1108,(R Z5051 u120 120),Z1108,Z1108⟩,⟨Z1909,Z5728,Z1909,Z1909⟩,⟨(R u62 (R u54 Z2790 54) 62),Z6892,(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩⟩,⟨⟨(R u76 Z479 76),Z4335,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5349 u120 120),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R Z2079 u120 120),(R Z5829 u120 120),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u126 Z3205 126),(R Z7313 u99 99),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u80 Z692 80),(R Z4543 u120 120),(R u80 Z692 80),(R u80 Z692 80)⟩,⟨(R u126 Z1533 126),Z5479,(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R Z2321 u61 61),(R Z6206 u99 99),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3456,(R Z7780 u99 99),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3784,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z1003 84),(R Z4946 u114 114),(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨Z1787,Z5636,Z1787,Z1787⟩,⟨Z2648,(R Z6738 u28 28),Z2648,Z2648⟩⟩,⟨⟨(R u71 Z331 71),Z4220,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1141 7),(R Z5255 u120 120),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u54 Z1943 54),Z5757,(R u54 Z1943 54),(R u54 Z1943 54)⟩,⟨Z2885,Z6958,Z2885,Z2885⟩⟩,⟨⟨(R u76 Z523 76),Z4380,(R u76 Z523 76),(R u76 Z523 76)⟩,⟨Z1369,(R Z5376 u114 114),Z1369,Z1369⟩,⟨(R u121 Z2125 121),(R Z5863 u120 120),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u127 (R Z3263 u125 125) 127),(R Z7505 u99 99),(R u127 (R Z3263 u125 125) 127),(R u127 (R Z3263 u125 125) 127)⟩⟩,⟨⟨(R u71 Z745 71),Z4574,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1577 u63 63),Z5509,(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R u126 Z2386 126),Z6394,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3547⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3612,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z811,Z4630,Z811,Z811⟩,⟨(R u80 Z1635 80),(R Z5553 u114 114),(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨(R u127 Z2437 127),Z6490,(R u127 Z2437 127),(R u127 Z2437 127)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3862,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1030,(R Z4988 u120 120),Z1030,Z1030⟩,⟨(R u44 Z1833 44),(R Z5677 u120 120),(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R Z2689 u20 20),(R Z6822 u99 99),(R Z2689 u20 20),(R Z2689 u20 20)⟩⟩,⟨⟨(R u1 Z389 1),Z4274,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1205 u20 20),(R Z5299 u114 114),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u7 Z1990 7),(R Z5790 u114 114),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2963 121),Z7084,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z625,Z4435,Z625,Z625⟩,⟨(R u84 Z1429 84),(R Z5412 u120 120),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2206,Z6030,Z2206,Z2206⟩,⟨Z3355,(R Z7605 u99 99),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3649,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z892 84),(R Z4678 u114 114),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u1 Z1675 1),(R Z5584 u120 120),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u80 Z2500 80),(R Z6566 u28 28),(R u80 Z2500 80),(R u80 Z2500 80)⟩⟩,⟨⟨Z294,Z4079,Z294,Z294⟩,⟨Z1075,Z5025,Z1075,Z1075⟩,⟨Z1871,Z5708,Z1871,Z1871⟩,⟨(R (R Z2767 u118 118) u125 125),(R Z6867 u99 99),(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨Z457,(R Z4304 u120 120),Z457,Z457⟩,⟨(R u121 Z1268 121),Z5328,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2053,Z5812,Z2053,Z2053⟩,⟨(R u127 (R u121 Z3057 121) 127),(R Z7217 u28 28),(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩,⟨⟨(R (R (R Z676 u16 16) u30 30) u46 46),Z4486,(R (R (R Z676 u16 16) u30 30) u46 46),(R (R (R Z676 u16 16) u30 30) u46 46)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5458 u114 114),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u44 Z2256 44),(R Z6130 u28 28),(R u44 Z2256 44),(R u44 Z2256 44)⟩,⟨Z3422,(R Z7738 u28 28),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3737,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z947 84),Z4716,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1743,Z5618,Z1743,Z1743⟩,⟨Z2613,Z6682,Z2613,Z2613⟩⟩,⟨⟨(R u71 Z318 71),Z4195,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1116,(R Z5202 u114 114),Z1116,Z1116⟩,⟨Z1920,(R Z5735 u120 120),Z1920,Z1920⟩,⟨Z2832,Z6896,Z2832,Z2832⟩⟩,⟨⟨Z483,(R Z4346 u114 114),Z483,Z483⟩,⟨Z1336,Z5355,Z1336,Z1336⟩,⟨Z2083,(R Z5839 u114 114),Z2083,Z2083⟩,⟨(R u127 Z3242 127),Z7337,(R u127 Z3242 127),(R u127 Z3242 127)⟩⟩,⟨⟨Z705,Z4554,Z705,Z705⟩,⟨(R u126 Z1541 126),(R Z5485 u120 120),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2332,Z6274,Z2332,Z2332⟩,⟨Z3498,Z7810,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z3800,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨(R u84 Z1007 84),Z4954,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1791,(R Z5641 u114 114),Z1791,Z1791⟩,⟨Z2661,Z6745,Z2661,Z2661⟩⟩,⟨⟨(R u7 Z335 7),(R Z4231 u114 114),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1148 7),(R Z5262 u114 114),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1955,(R Z5762 u114 114),Z1955,Z1955⟩,⟨(R u54 Z2894 54),Z6980,(R u54 Z2894 54),(R u54 Z2894 54)⟩⟩,⟨⟨Z545,Z4386,Z545,Z545⟩,⟨Z1378,(R Z5384 u114 114),Z1378,Z1378⟩,⟨Z2136,Z5958,Z2136,Z2136⟩,⟨(R u126 Z3302 126),Z7520,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u71 Z751 71),Z4584,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u127 Z1586 127),(R Z5518 u120 120),(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨(R u126 Z2393 126),(R Z6410 u28 28),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3564⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3616,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u65 Z840 65),(R Z4640 u120 120),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u80 Z1642 80),(R Z5563 u120 120),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u127 Z2444 127),(R Z6506 u99 99),(R u127 Z2444 127),(R u127 Z2444 127)⟩⟩,⟨⟨Z267,Z3868,Z267,Z267⟩,⟨Z1049,Z4995,Z1049,Z1049⟩,⟨Z1837,(R Z5687 u114 114),Z1837,Z1837⟩,⟨(R u84 Z2712 84),(R Z6840 u28 28),(R u84 Z2712 84),(R u84 Z2712 84)⟩⟩,⟨⟨(R u65 Z418 65),Z4280,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u84 Z1213 84),Z5305,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u7 Z1996 7),Z5794,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7112,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z632,Z4444,Z632,Z632⟩,⟨(R u84 (R u76 Z1434 76) 84),(R Z5425 u114 114),(R u84 (R u76 Z1434 76) 84),(R u84 (R u76 Z1434 76) 84)⟩,⟨(R Z2238 u108 108),(R Z6062 u28 28),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3373,Z7641,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3665,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z904 84),(R (R Z4683 u114 114) u120 120),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u65 Z1703 65),(R Z5592 u114 114),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u57 Z2522 57),Z6606,(R u57 Z2522 57),(R u57 Z2522 57)⟩⟩,⟨⟨(R u7 Z302 7),Z4086,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u54 Z1080 54),(R Z5036 u114 114),(R u54 Z1080 54),(R u54 Z1080 54)⟩,⟨Z1897,Z5715,Z1897,Z1897⟩,⟨(R u62 (R u54 Z2774 54) 62),Z6876,(R u62 (R u54 Z2774 54) 62),(R u62 (R u54 Z2774 54) 62)⟩⟩,⟨⟨(R Z464 u12 12),Z4319,(R Z464 u12 12),(R Z464 u12 12)⟩,⟨(R u121 Z1276 121),(R Z5334 u114 114),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2058,Z5819,Z2058,Z2058⟩,⟨Z3071,(R Z7252 u28 28),Z3071,Z3071⟩⟩,⟨⟨(R u80 Z680 80),(R Z4504 u120 120),(R u80 Z680 80),(R u80 Z680 80)⟩,⟨Z1485,(R Z5467 u114 114),Z1485,Z1485⟩,⟨(R u44 (R Z2267 u12 12) 44),Z6146,(R u44 (R Z2267 u12 12) 44),(R u44 (R Z2267 u12 12) 44)⟩,⟨Z3428,(R (R Z7749 u28 28) u99 99),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3752,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z958,(R Z4724 u120 120),Z958,Z958⟩,⟨Z1756,Z5623,Z1756,Z1756⟩,⟨Z2623,Z6713,Z2623,Z2623⟩⟩,⟨⟨(R u71 Z322 71),Z4208,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1126 u118 118),Z5224,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z1925,(R Z5741 u114 114),Z1925,Z1925⟩,⟨(R u127 Z2862 127),(R Z6910 u99 99),(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨Z491,Z4355,Z491,Z491⟩,⟨Z1340,Z5361,Z1340,Z1340⟩,⟨(R u57 Z2100 57),(R Z5847 u120 120),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u127 Z3254 127),(R (R Z7355 u28 28) u99 99),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u7 Z722 7),Z4560,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u126 Z1546 126),Z5492,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R Z2344 u125 125),Z6358,(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3505⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),Z3825,(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨(R u84 Z1011 84),(R Z4960 u114 114),(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨Z1821,(R Z5657 u114 114),Z1821,Z1821⟩,⟨(R Z2665 u99 99),Z6756,(R Z2665 u99 99),(R Z2665 u99 99)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4244 u120 120),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u71 Z1163 71),(R Z5274 u120 120),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z1965,Z5770,Z1965,Z1965⟩,⟨(R u57 Z2946 57),(R (R Z6994 u28 28) u99 99),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u80 (R u76 Z577 76) 80),(R Z4398 u114 114),(R u80 (R u76 Z577 76) 80),(R u80 (R u76 Z577 76) 80)⟩,⟨Z1388,(R Z5391 u114 114),Z1388,Z1388⟩,⟨(R Z2183 u108 108),Z5978,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3318,(R Z7547 u99 99),Z3318,Z3318⟩⟩,⟨⟨(R u80 (R u76 Z791 76) 80),(R Z4598 u114 114),(R u80 (R u76 Z791 76) 80),(R u80 (R u76 Z791 76) 80)⟩,⟨(R u127 Z1592 127),(R Z5526 u114 114),(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨Z2402,Z6426,Z2402,Z2402⟩,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3591,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u80 Z798 80),(R Z4610 u120 120),(R u80 Z798 80),(R u80 Z798 80)⟩,⟨Z1600,Z5540,Z1600,Z1600⟩,⟨Z2428,Z6450,Z2428,Z2428⟩⟩,⟨⟨(R u84 (R u76 Z187 76) 84),Z3839,(R u84 (R u76 Z187 76) 84),(R u84 (R u76 Z187 76) 84)⟩,⟨(R u84 Z1016 84),Z4968,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R u44 Z1826 44),(R Z5666 u114 114),(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨Z2671,(R Z6769 u28 28),Z2671,Z2671⟩⟩,⟨⟨(R u71 Z364 71),Z4256,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u71 Z1172 71),(R Z5286 u114 114),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z1975 u118 118),(R (R Z5776 u114 114) u120 120),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u121 Z2952 121),(R Z7019 u99 99),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u80 (R u76 Z589 76) 80),(R Z4412 u120 120),(R u80 (R u76 Z589 76) 80),(R u80 (R u76 Z589 76) 80)⟩,⟨Z1393,Z5401,Z1393,Z1393⟩,⟨Z2189,Z5998,Z2189,Z2189⟩,⟨Z3326,(R Z7589 u28 28),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3633,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u65 Z854 65),(R Z4662 u120 120),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u80 Z1652 80),(R Z5572 u114 114),(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨(R (R (R Z2478 u16 16) u46 46) u64 64),(R Z6534 u28 28),(R (R (R Z2478 u16 16) u46 46) u64 64),(R (R (R Z2478 u16 16) u46 46) u64 64)⟩⟩,⟨⟨Z287,Z4055,Z287,Z287⟩,⟨Z1058,Z5012,Z1058,Z1058⟩,⟨Z1863,(R Z5694 u114 114),Z1863,Z1863⟩,⟨(R u54 Z2729 54),(R Z6849 u99 99),(R u54 Z2729 54),(R u54 Z2729 54)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4290 u114 114),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1232 u120 120),Z5314,(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R u71 Z2018 71),Z5800,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z3032 57),(R Z7153 u99 99),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z647,(R Z4458 u120 120),Z647,Z647⟩,⟨(R u76 Z1439 76),(R Z5440 u120 120),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u44 Z2244 44),Z6094,(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨Z3385,(R Z7698 u99 99),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3710,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z938 u20 20),(R Z4698 u120 120),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1729,Z5608,Z1729,Z1729⟩,⟨(R u121 Z2551 121),(R Z6642 u99 99),(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4100 u114 114),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1104,(R (R Z5044 u114 114) u120 120),Z1104,Z1104⟩,⟨Z1903,Z5723,Z1903,Z1903⟩,⟨(R u62 (R u54 Z2786 54) 62),Z6889,(R u62 (R u54 Z2786 54) 62),(R u62 (R u54 Z2786 54) 62)⟩⟩,⟨⟨Z476,Z4330,Z476,Z476⟩,⟨Z1288,Z5342,Z1288,Z1288⟩,⟨Z2074,(R (R Z5825 u114 114) u120 120),Z2074,Z2074⟩,⟨(R u126 Z3200 126),(R Z7273 u99 99),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z687,(R Z4530 u114 114),Z687,Z687⟩,⟨(R Z1498 u125 125),(R Z5475 u114 114),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6190,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3451,(R Z7762 u28 28),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3763,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z1000 84),Z4941,(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨(R Z1763 u114 114),(R Z5632 u114 114),(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨Z2635,Z6734,Z2635,Z2635⟩⟩,⟨⟨(R u71 Z328 71),Z4216,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u7 Z1135 7),(R Z5244 u120 120),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u54 Z1934 54),(R Z5750 u120 120),(R u54 Z1934 54),(R u54 Z1934 54)⟩,⟨(R u127 Z2869 127),Z6950,(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨(R Z518 u12 12),Z4371,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R Z1363 u28 28),Z5373,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u121 Z2119 121),(R (R Z5857 u114 114) u120 120),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u127 (R Z3259 u125 125) 127),(R Z7370 u99 99),(R u127 (R Z3259 u125 125) 127),(R u127 (R Z3259 u125 125) 127)⟩⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R Z4566 u114 114),(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨Z1556,(R Z5500 u120 120),Z1556,Z1556⟩,⟨(R u126 Z2380 126),Z6378,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3524⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3606,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u80 (R u76 Z803 76) 80),Z4624,(R u80 (R u76 Z803 76) 80),(R u80 (R u76 Z803 76) 80)⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R Z5548 u120 120),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u127 Z2433 127),Z6474,(R u127 Z2433 127),(R u127 Z2433 127)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3859,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z1021 84),Z4979,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1830,Z5673,Z1830,Z1830⟩,⟨Z2678,(R Z6808 u28 28),Z2678,Z2678⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),Z4266,(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨Z1197,(R Z5295 u120 120),Z1197,Z1197⟩,⟨(R u7 Z1984 7),(R Z5783 u120 120),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2957 121),(R Z7058 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z609,Z4431,Z609,Z609⟩,⟨(R u84 Z1425 84),(R Z5406 u114 114),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u44 Z2197 44),Z6018,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨Z3351,(R Z7594 u28 28),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3644,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z882,(R Z4674 u114 114),Z882,Z882⟩,⟨(R u1 Z1666 1),(R Z5578 u120 120),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u80 Z2489 80),(R Z6550 u28 28),(R u80 Z2489 80),(R u80 Z2489 80)⟩⟩,⟨⟨Z291,Z4068,Z291,Z291⟩,⟨Z1070,Z5019,Z1070,Z1070⟩,⟨(R (R Z1868 u99 99) u108 108),Z5700,(R (R Z1868 u99 99) u108 108),(R (R Z1868 u99 99) u108 108)⟩,⟨Z2761,(R Z6863 u99 99),Z2761,Z2761⟩⟩,⟨⟨Z440,(R Z4301 u120 120),Z440,Z440⟩,⟨(R u57 Z1244 57),(R Z5324 u120 120),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2042,(R Z5805 u114 114),Z2042,Z2042⟩,⟨(R u121 Z3047 121),Z7179,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z652,Z4473,Z652,Z652⟩,⟨Z1461,(R Z5448 u114 114),Z1461,Z1461⟩,⟨(R u44 Z2250 44),Z6118,(R u44 Z2250 44),(R u44 Z2250 44)⟩,⟨Z3412,(R (R Z7734 u28 28) u99 99),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3732,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z943,(R Z4710 u120 120),Z943,Z943⟩,⟨Z1736,Z5613,Z1736,Z1736⟩,⟨Z2576,Z6662,Z2576,Z2576⟩⟩,⟨⟨(R u7 Z315 7),Z4116,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1110,(R Z5054 u120 120),Z1110,Z1110⟩,⟨Z1911,(R Z5729 u120 120),Z1911,Z1911⟩,⟨(R u62 (R u54 Z2792 54) 62),Z6893,(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩⟩,⟨⟨(R u76 Z480 76),Z4339,(R u76 Z480 76),(R u76 Z480 76)⟩,⟨(R (R Z1312 u28 28) u58 58),Z5350,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R Z2080 u120 120),(R Z5832 u120 120),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u126 Z3206 126),Z7314,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u80 Z693 80),(R Z4544 u120 120),(R u80 Z693 80),(R u80 Z693 80)⟩,⟨(R u126 Z1535 126),(R Z5482 u114 114),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2323,Z6226,Z2323,Z2323⟩,⟨Z3458,(R Z7798 u99 99),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3789,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z1004 84),(R Z4949 u120 120),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1788,(R Z5638 u114 114),Z1788,Z1788⟩,⟨Z2652,Z6740,Z2652,Z2652⟩⟩,⟨⟨(R u71 Z332 71),Z4223,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1143 7),Z5256,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1951,(R Z5758 u120 120),Z1951,Z1951⟩,⟨Z2888,(R Z6961 u28 28),Z2888,Z2888⟩⟩,⟨⟨(R u76 Z525 76),Z4382,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1372,(R Z5379 u120 120),Z1372,Z1372⟩,⟨(R u121 Z2126 121),(R Z5866 u120 120),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u127 (R u126 Z3291 126) 127),Z7506,(R u127 (R u126 Z3291 126) 127),(R u127 (R u126 Z3291 126) 127)⟩⟩,⟨⟨(R u71 Z746 71),(R Z4578 u120 120),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1579 u63 63),Z5510,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R u126 Z2388 126),Z6398,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3550⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3613,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u1 Z814 1),Z4632,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1637,(R Z5556 u120 120),Z1637,Z1637⟩,⟨(R u127 Z2439 127),(R Z6494 u28 28),(R u127 Z2439 127),(R u127 Z2439 127)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3863,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1032,Z4989,Z1032,Z1032⟩,⟨Z1834,Z5678,Z1834,Z1834⟩,⟨(R Z2691 u20 20),(R Z6829 u28 28),(R Z2691 u20 20),(R Z2691 u20 20)⟩⟩,⟨⟨(R u1 Z392 1),Z4275,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1207 u20 20),(R (R Z5300 u114 114) u120 120),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u7 Z1992 7),Z5791,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z7097 u28 28),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z628,Z4439,Z628,Z628⟩,⟨(R u76 Z1430 76),Z5413,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2207,Z6046,Z2207,Z2207⟩,⟨Z3357,(R Z7613 u99 99),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3651,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z895,(R Z4679 u114 114),Z895,Z895⟩,⟨(R u65 Z1692 65),Z5588,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2501 u108 108),(R Z6574 u99 99),(R Z2501 u108 108),(R Z2501 u108 108)⟩⟩,⟨⟨Z295,Z4080,Z295,Z295⟩,⟨Z1076,(R Z5026 u120 120),Z1076,Z1076⟩,⟨Z1879,Z5710,Z1879,Z1879⟩,⟨(R (R Z2769 u118 118) u125 125),(R Z6868 u99 99),(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨Z459,Z4306,Z459,Z459⟩,⟨(R u121 Z1270 121),Z5329,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2055,(R Z5814 u120 120),Z2055,Z2055⟩,⟨(R u121 Z3058 121),(R Z7241 u99 99),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4490 u114 114),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1475,(R Z5461 u120 120),Z1475,Z1475⟩,⟨(R u44 Z2259 44),Z6134,(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨Z3424,(R (R Z7741 u28 28) u99 99),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3739,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z948 84),(R Z4721 u120 120),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1749,(R Z5619 u114 114),Z1749,Z1749⟩,⟨Z2617,Z6686,Z2617,Z2617⟩⟩,⟨⟨(R u71 Z319 71),Z4196,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1119,(R Z5205 u120 120),Z1119,Z1119⟩,⟨Z1921,(R Z5738 u114 114),Z1921,Z1921⟩,⟨Z2848,Z6898,Z2848,Z2848⟩⟩,⟨⟨Z484,(R Z4347 u114 114),Z484,Z484⟩,⟨Z1337,Z5356,Z1337,Z1337⟩,⟨(R u57 Z2086 57),(R (R Z5840 u114 114) u120 120),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u127 Z3245 127),(R Z7343 u28 28),(R u127 Z3245 127),(R u127 Z3245 127)⟩⟩,⟨⟨(R u7 Z716 7),Z4556,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u126 Z1542 126),(R Z5488 u114 114),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2334,Z6286,Z2334,Z2334⟩,⟨Z3500,(R Z7821 u99 99),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3818,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u84 Z1008 84),Z4955,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1818,(R Z5644 u120 120),Z1818,Z1818⟩,⟨(R Z2662 u99 99),Z6746,(R Z2662 u99 99),(R Z2662 u99 99)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4232 u114 114),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1149 7),(R Z5265 u120 120),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z1957,(R Z5765 u120 120),Z1957,Z1957⟩,⟨Z2897,(R Z6985 u99 99),Z2897,Z2897⟩⟩,⟨⟨(R u80 (R u76 Z573 76) 80),Z4387,(R u80 (R u76 Z573 76) 80),(R u80 (R u76 Z573 76) 80)⟩,⟨Z1384,(R Z5387 u120 120),Z1384,Z1384⟩,⟨(R u44 Z2140 44),Z5962,(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨(R u126 Z3303 126),(R Z7522 u28 28),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u80 (R u76 Z785 76) 80),Z4590,(R u80 (R u76 Z785 76) 80),(R u80 (R u76 Z785 76) 80)⟩,⟨(R u127 Z1588 127),Z5519,(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨(R u126 Z2394 126),Z6414,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3566⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3618,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z843 65),Z4642,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u80 Z1644 80),Z5564,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u127 Z2446 127),Z6510,(R u127 Z2446 127),(R u127 Z2446 127)⟩⟩,⟨⟨Z268,Z3875,Z268,Z268⟩,⟨Z1051,(R Z4996 u114 114),Z1051,Z1051⟩,⟨(R u44 Z1838 44),Z5689,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R (R Z2713 u114 114) u120 120),(R (R Z6841 u28 28) u99 99),(R (R Z2713 u114 114) u120 120),(R (R Z2713 u114 114) u120 120)⟩⟩,⟨⟨(R u65 Z421 65),Z4282,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u84 Z1219 84),(R Z5307 u120 120),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u7 Z1997 7),(R Z5796 u114 114),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3018,(R Z7121 u99 99),Z3018,Z3018⟩⟩,⟨⟨Z635,(R Z4446 u114 114),Z635,Z635⟩,⟨(R u84 Z1435 84),(R Z5428 u120 120),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R (R Z2239 u99 99) u108 108),Z6070,(R (R Z2239 u99 99) u108 108),(R (R Z2239 u99 99) u108 108)⟩,⟨Z3375,(R Z7643 u28 28),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3689,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z907,(R (R Z4684 u114 114) u120 120),Z907,Z907⟩,⟨(R u65 Z1704 65),(R Z5595 u120 120),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2544 121),Z6618,(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨(R u7 Z303 7),Z4088,(R u7 Z303 7),(R u7 Z303 7)⟩,⟨Z1082,(R Z5039 u120 120),Z1082,Z1082⟩,⟨Z1898,Z5718,Z1898,Z1898⟩,⟨(R u62 (R u54 Z2777 54) 62),Z6884,(R u62 (R u54 Z2777 54) 62),(R u62 (R u54 Z2777 54) 62)⟩⟩,⟨⟨(R u76 Z469 76),Z4320,(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R u121 Z1277 121),(R Z5337 u120 120),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2061,(R Z5820 u120 120),Z2061,Z2061⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z7254 u28 28),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u80 Z681 80),Z4506,(R u80 Z681 80),(R u80 Z681 80)⟩,⟨Z1487,Z5468,Z1487,Z1487⟩,⟨(R u44 (R Z2268 u12 12) 44),Z6150,(R u44 (R Z2268 u12 12) 44),(R u44 (R Z2268 u12 12) 44)⟩,⟨Z3430,(R (R Z7751 u28 28) u99 99),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3756,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z969,Z4927,Z969,Z969⟩,⟨(R Z1759 u114 114),Z5625,(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨Z2629,(R Z6721 u28 28),Z2629,Z2629⟩⟩,⟨⟨(R u71 Z324 71),Z4211,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1127 u118 118),(R Z5229 u114 114),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u54 Z1927 54),(R Z5744 u120 120),(R u54 Z1927 54),(R u54 Z1927 54)⟩,⟨Z2863,Z6918,Z2863,Z2863⟩⟩,⟨⟨Z493,(R Z4358 u120 120),Z493,Z493⟩,⟨Z1341,Z5365,Z1341,Z1341⟩,⟨(R u57 Z2102 57),(R Z5850 u120 120),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u127 Z3255 127),(R Z7356 u28 28),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u7 Z723 7),Z4561,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1547,(R Z5494 u114 114),Z1547,Z1547⟩,⟨(R Z2345 u125 125),(R Z6362 u28 28),(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3506⟩⟩,⟨⟨⟨(R u84 (R u76 Z181 76) 84),Z3830,(R u84 (R u76 Z181 76) 84),(R u84 (R u76 Z181 76) 84)⟩,⟨(R u84 Z1012 84),(R Z4963 u120 120),(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨Z1822,(R Z5660 u120 120),Z1822,Z1822⟩,⟨Z2666,(R Z6757 u99 99),Z2666,Z2666⟩⟩,⟨⟨(R u7 Z344 7),Z4246,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u71 Z1165 71),Z5275,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z1968,(R Z5771 u120 120),Z1968,Z1968⟩,⟨(R u57 Z2947 57),(R Z6995 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u80 (R u76 Z578 76) 80),(R Z4399 u114 114),(R u80 (R u76 Z578 76) 80),(R u80 (R u76 Z578 76) 80)⟩,⟨Z1389,(R Z5394 u120 120),Z1389,Z1389⟩,⟨(R Z2185 u108 108),Z5982,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3319,(R Z7568 u28 28),Z3319,Z3319⟩⟩,⟨⟨(R u80 Z794 80),(R Z4599 u114 114),(R u80 Z794 80),(R u80 Z794 80)⟩,⟨(R u127 Z1594 127),(R Z5529 u120 120),(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨Z2403,Z6430,Z2403,Z2403⟩,Z3574⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32422 ok32422)
