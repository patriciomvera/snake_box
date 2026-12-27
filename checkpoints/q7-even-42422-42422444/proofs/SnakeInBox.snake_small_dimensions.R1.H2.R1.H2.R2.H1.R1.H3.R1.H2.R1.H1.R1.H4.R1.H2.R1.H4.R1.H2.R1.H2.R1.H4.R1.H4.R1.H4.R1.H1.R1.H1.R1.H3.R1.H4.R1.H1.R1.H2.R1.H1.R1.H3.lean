import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1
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
private def s15486 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 981884780365381686) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 96768634421388) (lf 14967038159) (lf 9060679738)) (node (node (lf 1695879) (lf 119852807913536) (lf 1695879) (lf 1695879)) (lf 1414164371814629418) (lf 16040943791) (lf 98961684070424)) (node (node (lf 10330573015638421454856) (lf 125352379449428) (lf 10330573015638421454856) (lf 10330573015638421454856)) (lf 44535120453641) (lf 3293455) (lf 810733702350274588)) (node (node (lf 10773348923200854310916) (lf 12349243412) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 5973385237) (lf 3375461) (lf 900814491527741484))) (node (node (node (lf 2483200005) (lf 100063075106870) (lf 2483200005) (lf 2483200005)) (lf 1450033) (lf 15772475619) (lf 125353386082388)) (node (node (lf 14027202705) (lf 125351037239360) (lf 14027202705) (lf 14027202705)) (lf 1597507) (lf 1859763) (lf 109955995140120)) (node (node (lf 87971467575444) (lf 117655798153302) (lf 87971467575444) (lf 87971467575444)) (lf 972891882211819656) (lf 3211559) (lf 900805693824106524)) (node (node (lf 125906229436549) (lf 7969714100451206758426) (lf 125906229436549) (lf 125906229436549)) (lf 1777753) (lf 3408241) (lf 981879284820557868))) (node (node (node (lf 1368199) (lf 119852807913530) (lf 1368199) (lf 1368199)) (lf 3959840787) (lf 1892455) (lf 128649974775815)) (node (node (lf 46730922074131) (lf 1035937872303784008) (lf 46730922074131) (lf 46730922074131)) (lf 55530236715075) (lf 25233924214) (lf 125351037141016)) (node (node (lf 14966579351) (lf 128650914381920) (lf 14966579351) (lf 14966579351)) (lf 1695823) (lf 3424565) (lf 1053928081825988636)) (node (node (lf 12416589989) (lf 13289062470) (lf 12416589989) (lf 12416589989)) (lf 53332287234073) (lf 3187075) (lf 900818887963639860))) (node (node (node (lf 9887652997285959254020) (lf 128649974775866) (lf 9887652997285959254020) (lf 9887652997285959254020)) (lf 1499191) (lf 1630361895557480490) (lf 85768349646872)) (node (node (lf 118209782145171) (lf 117655261069396) (lf 118209782145171) (lf 118209782145171)) (lf 56630687883331) (lf 3326211) (lf 1035953265466703896)) (node (node (lf 3422855203) (lf 972878683709308936) (lf 3422855203) (lf 3422855203)) (lf 114912791167120) (lf 3227973) (lf 8633895976193365557292)) (node (lf 129204361715875) (lf 120410617757850) (lf 128651921014808) (lf 100062001053750)))) (node (node (node (node (lf 1597573) (lf 1053942375477051446) (lf 1597573) (lf 1597573)) (lf 4228259887) (lf 6510288977) (lf 109960223162440)) (node (node (lf 7600842271574581133446) (lf 128649974677568) (lf 7600842271574581133446) (lf 7600842271574581133446)) (lf 35738356244535) (lf 202317723713584) (lf 100061195714584)) (node (node (lf 120407060603027) (lf 128650914381908) (lf 120407060603027) (lf 120407060603027)) (lf 48933166948361) (lf 3490073) (lf 8412535038512355262492)) (node (node (lf 15369281699) (lf 87970996813846) (lf 15369281699) (lf 15369281699)) (lf 48934106488855) (lf 3539301) (lf 1026915279752036396))) (node (node (node (lf 10000343173) (lf 1026920778115612726) (lf 10000343173) (lf 10000343173)) (lf 62125695672337) (lf 15772442787) (lf 126453166162004)) (node (node (lf 1812127763) (lf 8053850176) (lf 1812127763) (lf 1812127763)) (lf 5033746499) (lf 8121147479) (lf 125351036977176)) (node (node (lf 1302559) (lf 119854284406874) (lf 1302559) (lf 1302559)) (lf 14698537163) (lf 3326247) (lf 1026906483659014172)) (node (node (lf 10846928735012479320070) (lf 12349341728) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 48934106603545) (lf 3539313) (lf 94565516967980))) (node (node (node (lf 9740205138888510980100) (lf 128649974677562) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 12282388643) (lf 13208400238163494748198) (lf 125351842578443)) (node (node (lf 46732801155093) (lf 8634040106774604464200) (lf 46732801155093) (lf 46732801155093)) (lf 55531042021381) (lf 1958079) (lf 8053751832)) (node (node (lf 35736342732825) (lf 1053967665184194660) (lf 35736342732825) (lf 35736342732825)) (lf 5302214727) (lf 3522871) (lf 810742494819418156)) (node (node (lf 101166882275492) (lf 114362363281476) (lf 101166882275492) (lf 101166882275492)) (lf 1777878) (lf 9060679691) (lf 1026919677798547508))) (node (node (node (lf 10537246853) (lf 1053967664244621370) (lf 10537246853) (lf 10537246853)) (lf 11437512784544503578646) (lf 129207784521898) (lf 85769423388696)) (node (node (lf 963870385950048390) (lf 1035947767908483156) (lf 963870385950048390) (lf 963870385950048390)) (lf 127007083520195) (lf 3547567) (lf 128650377510936)) (node (node (lf 11476967587) (lf 8191327221019652587528) (lf 11476967587) (lf 11476967587)) (lf 5839151123) (lf 3342667) (lf 94563637608492)) (node (lf 1053936882281627786) (lf 745501) (lf 94563637493767) (lf 100061195796534)))) (node (node (node (node (lf 1335443) (lf 8412679167994082541622) (lf 1335443) (lf 1335443)) (lf 7449468967) (lf 6913040483) (lf 109957605818379)) (node (node (lf 5435957257) (lf 1026938369496236096) (lf 5435957257) (lf 5435957257)) (lf 35738356211743) (lf 974899) (lf 5637619736)) (node (node (lf 981871590588432522) (lf 117655798022230) (lf 981871590588432522) (lf 981871590588432522)) (lf 114912455614601) (lf 3293467) (lf 963856087936090140)) (node (node (lf 11611185285) (lf 7969786155846221561878) (lf 11611185285) (lf 11611185285)) (lf 103367511405016791359471638) (lf 3391851) (lf 94566053740588))) (node (node (node (lf 13221798021) (lf 5637668922) (lf 13221798021) (lf 13221798021)) (lf 11879686289) (lf 195719848542244) (lf 9329115220)) (node (node (lf 12013707411) (lf 125352379449408) (lf 12013707411) (lf 12013707411)) (lf 15235326147) (lf 7986667575) (lf 8053587992)) (node (node (lf 4228112411) (lf 1053962167626055770) (lf 4228112411) (lf 4228112411)) (lf 15772377291) (lf 3309867) (lf 85769960718364)) (node (node (lf 12282290339) (lf 118758262374436) (lf 12282290339) (lf 12282290339)) (lf 66526426882073) (lf 3252619) (lf 819754094670823476))) (node (node (node (lf 352267) (lf 1035945568885194810) (lf 352267) (lf 352267)) (lf 169328347856916) (lf 1108016365720846502) (lf 128650377510923)) (node (node (lf 99516339626117) (lf 1035937872303882312) (lf 99516339626117) (lf 99516339626117)) (lf 15369543875) (lf 16040845503) (lf 1053959967663112216)) (node (node (lf 53330676293657) (lf 828744803935240200) (lf 53330676293657) (lf 53330676293657)) (lf 16040730831) (lf 3309887) (lf 8486313016404165951532)) (node (node (lf 101166882259080) (lf 122059079008326) (lf 101166882259080) (lf 101166882259080)) (lf 6107586635) (lf 6442647559) (lf 98964100251700))) (node (node (node (lf 1187979) (lf 128650377510970) (lf 1187979) (lf 1187979)) (lf 9076653869361651925158) (lf 62129856929839) (lf 94561892663320)) (node (node (lf 13745439023113) (lf 125351037239380) (lf 13745439023113) (lf 13745439023113)) (lf 7896134315035445444742) (lf 3227913) (lf 6715389547731715719196)) (node (node (lf 8338730055520019054755) (lf 7969687071156861091852) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 14430134419) (lf 3391829) (lf 94566053527596)) (node (lf 1351106279510458404) (lf 1567305452923551772) (lf 98965107179572) (lf 1053942375476887606)))) (node (node (node (node (lf 872488965) (lf 981884780768084022) (lf 872488965) (lf 872488965)) (lf 11745452199) (lf 15504023779) (lf 109960223457352)) (node (node (lf 9731940489) (lf 117655797940288) (lf 9731940489) (lf 9731940489)) (lf 35738356162593) (lf 2023651) (lf 126450682773528)) (node (node (lf 2214830107) (lf 1026938370838528086) (lf 2214830107) (lf 2214830107)) (lf 972891882211819716) (lf 3195173) (lf 85768349941788)) (node (node (lf 15369281669) (lf 7969903249436533407766) (lf 15369281669) (lf 15369281669)) (lf 9076798002144061571222) (lf 3285391) (lf 8634040091381441675308))) (node (node (node (lf 319495) (lf 109957605818426) (lf 319495) (lf 319495)) (lf 3959857203) (lf 15369781412) (lf 117656804786262)) (node (node (lf 14161207443) (lf 963880277192114248) (lf 14161207443) (lf 14161207443)) (lf 15235375299) (lf 16577781975) (lf 1053952271081603096)) (node (node (lf 14966595743) (lf 125351842578528) (lf 14966595743) (lf 14966595743)) (lf 13960298692) (lf 3522861) (lf 963856089681149980)) (node (node (lf 127005875298467) (lf 7969885243834116915238) (lf 127005875298467) (lf 127005875298467)) (lf 66526426865737) (lf 3449251) (lf 963869282075672628))) (node (node (node (lf 1400971) (lf 1026940568519524410) (lf 1400971) (lf 1400971)) (lf 101167217918100) (lf 9076870067985174806694) (lf 819740897712504856)) (node (node (lf 98966516703364) (lf 117654187327572) (lf 98966516703364) (lf 98966516703364)) (lf 15369543813) (lf 3227907) (lf 126450683084824)) (node (node (lf 10805805200) (lf 7969714090555602108424) (lf 10805805200) (lf 10805805200)) (lf 62127843434569) (lf 3440961) (lf 7896026213243641315372)) (node (node (lf 90067113590792198824411146) (lf 130856380121176) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 122610245001371) (lf 125353386082328) (lf 1035926877187604532))) (node (node (node (lf 1302667) (lf 963880277192015936) (lf 1302667) (lf 1302667)) (lf 9076653868811560468630) (lf 13503521126143398363182) (lf 94564442800152)) (node (node (lf 18143619751945) (lf 8053850196) (lf 18143619751945) (lf 18143619751945)) (lf 1646665) (lf 3293453) (lf 810733699129049116)) (node (node (lf 55528894341157) (lf 7969669061156398088212) (lf 55528894341157) (lf 55528894341157)) (lf 5973385299) (lf 3162463) (lf 94566053576748)) (node (lf 96768634470564) (lf 14967070935) (lf 100064618807350) (lf 8486403093894271664182))))) (node (node (node (node (node (lf 1138821) (lf 100062001266742) (lf 1138821) (lf 1138821)) (lf 1433647) (lf 14967038111) (lf 5637668871)) (node (node (lf 1433759) (lf 6443139136) (lf 1433759) (lf 1433759)) (lf 1414164371814629402) (lf 16040911023) (lf 98962489376792)) (node (node (lf 1269787) (lf 1053968763756265556) (lf 1269787) (lf 1269787)) (lf 48933166964745) (lf 3326223) (lf 819740899725983772)) (node (node (lf 10773348927598900822020) (lf 118757188632596) (lf 10773348927598900822020) (lf 10773348927598900822020)) (lf 5704818709) (lf 3391845) (lf 963864884029325356))) (node (node (node (lf 4630683653) (lf 100063611977782) (lf 4630683653) (lf 4630683653)) (lf 62126769446959) (lf 15504007363) (lf 125353654517844)) (node (node (lf 1543675923) (lf 126450683084864) (lf 1543675923) (lf 1543675923)) (lf 4765294659) (lf 1728691) (lf 5637668888)) (node (node (lf 87971467575436) (lf 1026940568519573594) (lf 87971467575436) (lf 87971467575436)) (lf 972891882211803272) (lf 3227943) (lf 963856087936303132)) (node (node (lf 1368103) (lf 118757591285786) (lf 1368103) (lf 1368103)) (lf 53332287348821) (lf 3441009) (lf 1026915279752134700))) (node (node (node (lf 1630343) (lf 6443139130) (lf 1630343) (lf 1630343)) (lf 12282405043) (lf 61029808136231) (lf 9060614240)) (node (node (lf 29139004497941) (lf 109958679658568) (lf 29139004497941) (lf 29139004497941)) (lf 55531042021443) (lf 206716307161176) (lf 126450682986520)) (node (node (lf 8191210140627843104918) (lf 8053981280) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 5436465227) (lf 3473717) (lf 85769423945756)) (node (node (lf 12416491657) (lf 14497022040) (lf 12416491657) (lf 12416491657)) (lf 66526963769369) (lf 3219847) (lf 963869282075836468))) (node (node (node (lf 9731940485) (lf 7516979258) (lf 9731940485) (lf 9731940485)) (lf 30239992635415) (lf 130857656139978) (lf 1026906483658555416)) (node (node (lf 118209782210711) (lf 117655797940308) (lf 118209782210711) (lf 118209782210711)) (lf 56630687948871) (lf 3449251) (lf 1053967664244621336)) (node (node (lf 2886000675) (lf 107761266884616) (lf 2886000675) (lf 2886000675)) (lf 1728595) (lf 3293511) (lf 819749697698054188)) (node (lf 783720904639398026) (lf 999919527894007962) (lf 9060614168) (lf 1053942375476838454)))) (node (node (node (node (lf 1204359) (lf 100063075008566) (lf 1204359) (lf 1204359)) (lf 3154468903) (lf 6510288929) (lf 963880280480464968)) (node (node (lf 1140957193) (lf 7516880960) (lf 1140957193) (lf 1140957193)) (lf 35738356244527) (lf 202317723467824) (lf 100062001020952)) (node (node (lf 711654513434574986) (lf 8053981268) (lf 711654513434574986) (lf 711654513434574986)) (lf 48933703852041) (lf 3162395) (lf 8486322014807327686684)) (node (node (lf 99517413499043) (lf 7969732112650693017622) (lf 99517413499043) (lf 99517413499043)) (lf 52232641372183) (lf 3408231) (lf 1035922479140995116))) (node (node (node (lf 10000375941) (lf 1026920778652483638) (lf 10000375941) (lf 10000375941)) (lf 62126769446929) (lf 8634112179769926238370) (lf 9060614228)) (node (node (lf 5570256915) (lf 1035953265466703936) (lf 5570256915) (lf 5570256915)) (lf 13356277955) (lf 8121147447) (lf 126450682822680)) (node (node (lf 2214846487) (lf 119854821277786) (lf 2214846487) (lf 2214846487)) (lf 15772278987) (lf 3195179) (lf 1035913683047972892)) (node (node (lf 10847144907794593103878) (lf 7969885240535582031904) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 66526963769431) (lf 3359091) (lf 94566053838892))) (node (node (node (lf 900799099506311300) (lf 7516880954) (lf 900799099506311300) (lf 900799099506311300)) (lf 12282388627) (lf 131407143526599) (lf 125353386246244)) (node (node (lf 46732801187861) (lf 963880279473832008) (lf 46732801187861) (lf 46732801187861)) (lf 11953868501719538221060) (lf 1827007) (lf 117654187327512)) (node (node (lf 53328528777241) (lf 125352379547748) (lf 53328528777241) (lf 53328528777241)) (lf 7449731147) (lf 3359035) (lf 810742496564248620)) (node (node (lf 96768164659336) (lf 118760409858116) (lf 96768164659336) (lf 96768164659336)) (lf 14564376776) (lf 109960223064088) (lf 1035926877187506228))) (node (node (node (lf 11610988677) (lf 125351842578490) (lf 11610988677) (lf 11610988677)) (lf 11437512780695877238806) (lf 1957999) (lf 85769960259608)) (node (node (lf 963870386419851398) (lf 1053962166686400596) (lf 963870386419851398) (lf 963870386419851398)) (lf 127007486189767) (lf 3383707) (lf 128650914381848)) (node (node (lf 11476983971) (lf 118756383326216) (lf 11476983971) (lf 11476983971)) (lf 102157552558725185994768402) (lf 3342673) (lf 963864884029112364)) (node (lf 1053937981793255562) (lf 794709) (lf 94563637493771) (lf 963870381587300406)))) (node (node (node (node (lf 1597587) (lf 8486466144289054965814) (lf 1597587) (lf 1597587)) (lf 7449600047) (lf 7181475939) (lf 1026930675263766600)) (node (node (lf 3288604689) (lf 1035945568885194816) (lf 3288604689) (lf 3288604689)) (lf 11732417495893667069982) (lf 811059) (lf 117653516009496)) (node (node (lf 1286173) (lf 8486529212276024311894) (lf 1286173) (lf 1286173)) (lf 119311039013061) (lf 3178785) (lf 85768349892636)) (node (node (lf 15369347237) (lf 972878684648833046) (lf 15369347237) (lf 15369347237)) (lf 118211661586583) (lf 3441003) (lf 963864884700430380))) (node (node (node (lf 7231862348606289805445) (lf 6442975290) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 97318457409680) (lf 1603336999258325028) (lf 117656804655190)) (node (node (lf 14161191059) (lf 1053968763756265536) (lf 14161191059) (lf 14161191059)) (lf 13624729795) (lf 2023655) (lf 109956800512024)) (node (node (lf 6375596055) (lf 119854821408858) (lf 6375596055) (lf 6375596055)) (lf 129206509461699) (lf 3375405) (lf 963856088607408156)) (node (node (lf 15503515811) (lf 7969759143044550311974) (lf 15503515811) (lf 15503515811)) (lf 53332287332425) (lf 3375481) (lf 98961684119604))) (node (node (node (lf 614411) (lf 1053959967663112250) (lf 614411) (lf 614411)) (lf 101716973740181) (lf 1071983720075411622) (lf 9060679792)) (node (node (lf 85771907383428) (lf 1053952271081799752) (lf 85771907383428) (lf 85771907383428)) (lf 15369576645) (lf 135255903944894) (lf 117655797940248)) (node (node (lf 87046200935750735069642768) (lf 7969669054559328321544) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 13893198023) (lf 3350935) (lf 819749694074175532)) (node (node (lf 1400875) (lf 118760812511306) (lf 1400875) (lf 1400875)) (lf 6107586587) (lf 9060483096) (lf 963869282746941492))) (node (node (node (lf 1187975) (lf 128650914381882) (lf 1187975) (lf 1187975)) (lf 9076653869361651925142) (lf 62129856897071) (lf 900814488306286616)) (node (node (lf 18143619768329) (lf 126450683084884) (lf 18143619768329) (lf 18143619768329)) (lf 8486430125394151096454) (lf 3178765) (lf 774704903452196892)) (node (node (lf 1351717) (lf 7969714092754625363980) (lf 1351717) (lf 1351717)) (lf 14698569923) (lf 3490133) (lf 94563637657644)) (node (lf 1351106279510458380) (lf 1826911) (lf 963870384875814966) (lf 100063074844726)))) (node (node (node (node (lf 1409359877) (lf 1026920777310273590) (lf 1409359877) (lf 1409359877)) (lf 12819226795) (lf 15772459235) (lf 117656804573268)) (node (node (lf 10805715085) (lf 119853210615872) (lf 10805715085) (lf 10805715085)) (lf 175926223028272) (lf 2023635) (lf 128649974464536)) (node (node (lf 15944730714125) (lf 8634112172065223917654) (lf 15944730714125) (lf 15944730714125)) (lf 7969930299079227113608) (lf 3227941) (lf 1026906483658850332)) (node (node (lf 99517413499013) (lf 8191327228716233981974) (lf 99517413499013) (lf 99517413499013)) (lf 9076770979996205891734) (lf 3309935) (lf 963864885774172204))) (node (node (node (lf 581639) (lf 1035937872303685690) (lf 581639) (lf 581639)) (lf 3959873587) (lf 125909249589412) (lf 117656804851798)) (node (node (lf 12013756563) (lf 981894675970031688) (lf 12013756563) (lf 12013756563)) (lf 8338874188302428700867) (lf 16577781943) (lf 109959216431128)) (node (node (lf 10671579287) (lf 125352379449440) (lf 10671579287) (lf 10671579287)) (lf 13960298636) (lf 3211569) (lf 981870487116922908)) (node (node (lf 8486322024707295297670) (lf 118758396592166) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 48933972287513) (lf 3473785) (lf 98962489475124))) (node (node (node (lf 1663115) (lf 119854821228602) (lf 1663115) (lf 1663115)) (lf 828761849185206420) (lf 1925227) (lf 85765799510040)) (node (node (lf 47830433718291) (lf 1026938369496236116) (lf 47830433718291) (lf 47830433718291)) (lf 1026930679425286276) (lf 3260675) (lf 128649974775832)) (node (node (lf 1335331) (lf 87970057289736) (lf 1335331) (lf 1335331)) (lf 62128917192777) (lf 3522881) (lf 819749696624312364)) (node (lf 90068884478223274941366282) (lf 122060489244874) (lf 125353654517784) (lf 1053941275965521972))) (node (node (node (lf 1695883) (lf 109957605818432) (lf 1695883) (lf 1695883)) (lf 12416639157) (lf 13503516619794991923246) (lf 1035922479140667416)) (node (node (lf 48930482233353) (lf 1035953265466703956) (lf 48930482233353) (lf 48930482233353)) (lf 44535120453701) (lf 3162383) (lf 810733700471226396)) (node (node (lf 55528894275589) (lf 7969687075554907602964) (lf 55528894275589) (lf 55528894275589)) (lf 5704933445) (lf 3277151) (lf 900814489111822380)) (node (lf 792728653582860428) (lf 122610245099679) (lf 9060483130) (lf 900819988549009462))))) (node (node (node (node (node (lf 1204357) (lf 1026920777310175286) (lf 1204357) (lf 1204357)) (lf 3288719403) (lf 53332690018385) (lf 9060384832)) (node (node (lf 1695903) (lf 125351037141056) (lf 1695903) (lf 1695903)) (lf 1414162721943142426) (lf 1076488969238724782) (lf 1026919677798285336)) (node (node (lf 85232590831888008332066826) (lf 126451891093588) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (lf 48933703852101) (lf 3227925) (lf 7896026204447548293148)) (node (node (lf 11611185315) (lf 828750302432985110) (lf 11611185315) (lf 11611185315)) (lf 12544182333624451366932) (lf 3424613) (lf 981879282807242796))) (node (node (node (lf 4630814725) (lf 8486529194683838267446) (lf 4630814725) (lf 4630814725)) (lf 35737416605713) (lf 15504007331) (lf 126452897726548)) (node (node (lf 1812111379) (lf 128649974775872) (lf 1812111379) (lf 1812111379)) (lf 5033730115) (lf 135255098540210) (lf 117653516058648)) (node (node (lf 86321998758028) (lf 1035947767908532314) (lf 86321998758028) (lf 86321998758028)) (lf 1663051) (lf 3260711) (lf 981870486714220572)) (node (node (lf 56628540137507) (lf 7969741125347505913888) (lf 56628540137507) (lf 56628540137507)) (lf 48934106603593) (lf 3457393) (lf 1035922479141093420))) (node (node (node (lf 9739988966106397196292) (lf 125351037141050) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 12148170915) (lf 13208400242012121219142) (lf 9060679776)) (node (node (lf 46731190542357) (lf 109959216529480) (lf 46731190542357) (lf 46731190542357)) (lf 55531042054213) (lf 25233924184) (lf 128649974677528)) (node (node (lf 1318945) (lf 1035953266674679908) (lf 1318945) (lf 1318945)) (lf 5436465223) (lf 3522869) (lf 85769960816668)) (node (node (lf 12416589961) (lf 118760007204926) (lf 12416589961) (lf 12416589961)) (lf 66526426767385) (lf 3416479) (lf 981883680853753908))) (node (node (node (lf 10537279629) (lf 8053850170) (lf 10537279629) (lf 10537279629)) (lf 34638307581975) (lf 130857656139946) (lf 1035913683047514136)) (node (node (lf 819742003734659206) (lf 119853210615892) (lf 819742003734659206) (lf 819742003734659206)) (lf 98531217821735768226848774) (lf 3482023) (lf 125352379449368)) (node (node (lf 3422871587) (lf 7969930263337716285448) (lf 3422871587) (lf 3422871587)) (lf 5839167571) (lf 3244363) (lf 819749698234925100)) (node (lf 8633859947400709554314) (lf 794715) (lf 9060679704) (lf 100063074795574)))) (node (node (node (node (lf 1335431) (lf 100063611879478) (lf 1335431) (lf 1335431)) (lf 7449468971) (lf 6510223393) (lf 981894678989979720)) (node (node (lf 2214731785) (lf 8053751872) (lf 2214731785) (lf 2214731785)) (lf 35738356244511) (lf 974947) (lf 1053942375476805656)) (node (node (lf 981871590655615114) (lf 1053959967663194198) (lf 981871590655615114) (lf 981871590655615114)) (lf 119310502125765) (lf 3195163) (lf 819740901605031964)) (node (node (lf 125905692565667) (lf 7969741119849947774998) (lf 125905692565667) (lf 125905692565667)) (lf 103367511432038939215151174) (lf 3457383) (lf 1053936877918912556))) (node (node (node (lf 11074183301) (lf 1053942376416755766) (lf 11074183301) (lf 11074183301)) (lf 11215908654132681342992) (lf 1876069) (lf 7516880907)) (node (node (lf 10134659219) (lf 1053967664244621376) (lf 10134659219) (lf 10134659219)) (lf 13624713411) (lf 7986798679) (lf 128649974513688)) (node (node (lf 4228128799) (lf 8634112174264247173210) (lf 4228128799) (lf 4228128799)) (lf 14698504387) (lf 3244331) (lf 1053928081825890332)) (node (node (lf 10847144912192639614982) (lf 8191327234213792120864) (lf 10847144912192639614982) (lf 10847144912192639614982)) (lf 53332287348761) (lf 3391859) (lf 1026915280557473836))) (node (node (node (lf 106507) (lf 8053751866) (lf 106507) (lf 106507)) (lf 1482805) (lf 135805726941383) (lf 126452897874022)) (node (node (lf 83418980840616371454885892) (lf 981894676372734024) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 13490495683) (lf 16577847519) (lf 1026938369496236056)) (node (node (lf 53330676293661) (lf 7969660047360073564168) (lf 53330676293661) (lf 53330676293661)) (lf 6375989319) (lf 3391803) (lf 7896017206044386557996)) (node (node (lf 101166211170440) (lf 114362497499206) (lf 101166211170440) (lf 101166211170440)) (lf 1777864) (lf 9060384792) (lf 1053941275965423668))) (node (node (node (lf 11611119757) (lf 125352379449402) (lf 11611119757) (lf 11611119757)) (lf 105015777091735) (lf 62129856929895) (lf 810742494416699416)) (node (node (lf 7896026205551422750854) (lf 119854284357716) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 127008023060679) (lf 3178761) (lf 8053981208)) (node (node (lf 12013887651) (lf 122054918258696) (lf 12013887651) (lf 12013887651)) (lf 14698602707) (lf 3277139) (lf 94564442914860)) (node (lf 1417261) (lf 794653) (lf 94567060668460) (lf 100062001102902)))) (node (node (node (node (lf 1597603) (lf 8634040096878999814198) (lf 1597603) (lf 1597603)) (lf 11879702699) (lf 7181492323) (lf 1053952273028038728)) (node (node (lf 5436088337) (lf 1053959967663112256) (lf 5436088337) (lf 5436088337)) (lf 12819292335) (lf 679987) (lf 6442926104)) (node (node (lf 18143888236565) (lf 8634103164865969160278) (lf 18143888236565) (lf 18143888236565)) (lf 119310502109321) (lf 3277089) (lf 1053928081825677340)) (node (node (lf 12148056197) (lf 7969849206241004863510) (lf 12148056197) (lf 12148056197)) (lf 9076798002144061571270) (lf 3457387) (lf 8412679162496524402732))) (node (node (node (lf 73735) (lf 128649974513722) (lf 73735) (lf 73735)) (lf 1466419) (lf 195719848296484) (lf 1026938371845161046)) (node (node (lf 10403111059) (lf 128650914381888) (lf 10403111059) (lf 10403111059)) (lf 14161600707) (lf 2023639) (lf 963880277192015896)) (node (node (lf 10805829787) (lf 1035953265466703968) (lf 10805829787) (lf 10805829787)) (lf 129207314768067) (lf 3391789) (lf 8412679153700431380508)) (node (node (lf 12282355879) (lf 12349390886) (lf 12282355879) (lf 12282355879)) (lf 66526963769429) (lf 3408249) (lf 98962489425972))) (node (node (node (lf 1155211) (lf 117655261069370) (lf 1155211) (lf 1155211)) (lf 101716973625493) (lf 1108012517094375590) (lf 774704900767711256)) (node (node (lf 98966516703378) (lf 109958679756872) (lf 98966516703378) (lf 98966516703378)) (lf 13490495621) (lf 3162371) (lf 119853210615832)) (node (node (lf 10805821596) (lf 828750301493461000) (lf 10805821596) (lf 10805821596)) (lf 16040714439) (lf 3375425) (lf 7379517379178834346028)) (node (node (lf 58827831877675) (lf 118761215164496) (lf 58827831877675) (lf 58827831877675)) (lf 6107521051) (lf 6442647563) (lf 981883681256456244))) (node (node (node (lf 1302673) (lf 8053981242) (lf 1302673) (lf 1302673)) (lf 9076626847213796245654) (lf 61030076833871) (lf 94563637493784)) (node (node (lf 48930482233367) (lf 128649974775892) (lf 48930482233367) (lf 48930482233367)) (lf 8486466157489772093574) (lf 3195149) (lf 7895981168451274506268)) (node (node (lf 55528357404707) (lf 7969741114352389636108) (lf 55528357404707) (lf 55528357404707)) (lf 14698569875) (lf 3359063) (lf 94564442964012)) (node (lf 1351106279510409228) (lf 12913153249393756454942) (lf 100064618610742) (lf 900819986669961270)))) (node (node (node (node (lf 2483101701) (lf 1035927976699232310) (lf 2483101701) (lf 2483101701)) (lf 16040452267) (lf 15369789635) (lf 119855827861588)) (node (node (lf 11879587985) (lf 1026940568519524416) (lf 11879587985) (lf 11879587985)) (lf 175926223028256) (lf 2023603) (lf 7516667928)) (node (node (lf 18143888187405) (lf 1053959968065929302) (lf 18143888187405) (lf 18143888187405)) (lf 936859236700815496) (lf 3309861) (lf 1053928081825726492)) (node (node (lf 125906229502117) (lf 118757322850326) (lf 125906229502117) (lf 125906229502117)) (lf 9076798002144061472918) (lf 3342703) (lf 963864886311043116))) (node (node (node (lf 1122439) (lf 109958679560250) (lf 1122439) (lf 1122439)) (lf 3691405347) (lf 125909249589412) (lf 119855827910746)) (node (node (lf 14161240211) (lf 109957605916744) (lf 14161240211) (lf 14161240211)) (lf 1613893) (lf 16577650871) (lf 117653516222488)) (node (node (lf 14966579355) (lf 126451891093600) (lf 14966579355) (lf 14966579355)) (lf 13557596300) (lf 3375413) (lf 1026906483659112476)) (node (node (lf 12416508069) (lf 118758665027626) (lf 12416508069) (lf 12416508069)) (lf 66526426865689) (lf 3506553) (lf 1026919677798383668))) (node (node (node (lf 1155085) (lf 125351037239354) (lf 1155085) (lf 1155085)) (lf 99517749035156) (lf 1630363545429098570) (lf 85766202163224)) (node (node (lf 47830836387863) (lf 1035945568885194836) (lf 47830836387863) (lf 47830836387863)) (lf 1630279) (lf 3293443) (lf 7516979224)) (node (node (lf 2617548835) (lf 7969741112153366380552) (lf 2617548835) (lf 2617548835)) (lf 12396644407632502259728) (lf 3547567) (lf 8412535047308448284716)) (node (lf 129204361732267) (lf 122060489244826) (lf 126452897726488) (lf 98963563479092))) (node (node (node (lf 1302663) (lf 1053952271081603136) (lf 1302663) (lf 1302663)) (lf 12416630964) (lf 16040943847) (lf 1053936877918584856)) (node (node (lf 10330573015638421454868) (lf 1053967664244621396) (lf 10330573015638421454868) (lf 10330573015638421454868)) (lf 40136939708425) (lf 3211535) (lf 810733701276532764)) (node (node (lf 10773132750418740527108) (lf 7969714097152671875092) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 5704933397) (lf 3318163) (lf 7896107278036934131756)) (node (lf 96768634470540) (lf 14967070927) (lf 9328918586) (lf 900819989085880374))))) (node (node (node (node (node (lf 1335429) (lf 1035927976699134006) (lf 1335429) (lf 1335429)) (lf 3288719399) (lf 53332689952801) (lf 9060483136)) (node (node (lf 1695919) (lf 126450682986560) (lf 1695919) (lf 1695919)) (lf 1564735) (lf 202317723713616) (lf 98963563118616)) (node (node (lf 120407194837147) (lf 128650377510996) (lf 120407194837147) (lf 120407194837147)) (lf 44535120437257) (lf 3277077) (lf 819740900531290140)) (node (node (lf 12148056227) (lf 7969714098252183502870) (lf 12148056227) (lf 12148056227)) (lf 1761367) (lf 3457381) (lf 94564443127852))) (node (node (node (lf 9463472261) (lf 8634103147273783115830) (lf 9463472261) (lf 9463472261)) (lf 62126769446957) (lf 15772442819) (lf 126450682986507)) (node (node (lf 5570207763) (lf 7516979264) (lf 5570207763) (lf 5570207763)) (lf 5570601027) (lf 8121147495) (lf 6442975256)) (node (node (lf 87971467526284) (lf 1053962166686449754) (lf 87971467526284) (lf 87971467526284)) (lf 12175256455500754599946) (lf 3309863) (lf 85768350105628)) (node (node (lf 56628540203047) (lf 972878685319921696) (lf 56628540203047) (lf 56628540203047)) (lf 66526426882133) (lf 3482023) (lf 1053936877919010860))) (node (node (node (lf 79791760533807327459983364) (lf 126450682986554) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 12148170899) (lf 13208400242012121219110) (lf 125353386180708)) (node (node (lf 46730922074117) (lf 963880277863219272) (lf 46730922074117) (lf 46730922074117)) (lf 55530236715013) (lf 1958111) (lf 7516880920)) (node (node (lf 35736342749209) (lf 1053967664647323748) (lf 35736342749209) (lf 35736342749209)) (lf 7449747535) (lf 3359031) (lf 6715425585324827770924)) (node (node (lf 828759099600830600) (lf 108864805060676) (lf 828759099600830600) (lf 828759099600830600)) (lf 14564376776) (lf 3383707) (lf 98962489638964))) (node (node (node (lf 11611021453) (lf 1035953265466703930) (lf 11611021453) (lf 11611021453)) (lf 11437512784544503578662) (lf 130857655943338) (lf 1053928081825431576)) (node (node (lf 963857191810515078) (lf 1026940568519524436) (lf 963857191810515078) (lf 963857191810515078)) (lf 118210990497987) (lf 3514795) (lf 1053968763756265496)) (node (node (lf 3422904355) (lf 114358336749576) (lf 3422904355) (lf 3422904355)) (lf 5839151171) (lf 3260747) (lf 900814488306401324)) (node (lf 1053937981860438154) (lf 745557) (lf 900814492534374444) (lf 900819985864589366)))) (node (node (node (node (lf 1335435) (lf 963870382258569270) (lf 1335435) (lf 1335435)) (lf 4228243495) (lf 1859683) (lf 109957605818375)) (node (node (lf 3288473609) (lf 117654187327552) (lf 3288473609) (lf 3288473609)) (lf 35738356211759) (lf 974931) (lf 100063611633688)) (node (node (lf 981870491076804746) (lf 117655261151318) (lf 981870491076804746) (lf 981870491076804746)) (lf 119311039013063) (lf 3244315) (lf 85767544586268)) (node (node (lf 12148121765) (lf 91269531746326) (lf 12148121765) (lf 12148121765)) (lf 103367511432038939215151126) (lf 3359083) (lf 94565516869676))) (node (node (node (lf 13221666949) (lf 100063612108854) (lf 13221666949) (lf 13221666949)) (lf 11879702701) (lf 195719848542276) (lf 9060679764)) (node (node (lf 10403094675) (lf 125351842578496) (lf 10403094675) (lf 10403094675)) (lf 14161584323) (lf 7986798647) (lf 7516717080)) (node (node (lf 2080595991) (lf 1035947769116541018) (lf 2080595991) (lf 2080595991)) (lf 15772246211) (lf 3260715) (lf 85769423847452)) (node (node (lf 88859811120685952352403462) (lf 118757993938976) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 66526426882121) (lf 3539315) (lf 1026915281094344748))) (node (node (node (lf 221195) (lf 117654187327546) (lf 221195) (lf 221195)) (lf 169328347856932) (lf 1108016365720846534) (lf 128651921064042)) (node (node (lf 99516339626131) (lf 1026930672914923592) (lf 99516339626131) (lf 99516339626131)) (lf 125907571876035) (lf 16577847487) (lf 1035945568885194776)) (node (node (lf 35736342700049) (lf 6493929528659879837704) (lf 35736342700049) (lf 35736342700049)) (lf 14027448519) (lf 3473723) (lf 810742497369554988)) (node (node (lf 101166882275464) (lf 118760544075846) (lf 101166882275464) (lf 101166882275464)) (lf 1794139) (lf 117656804573208) (lf 98963563380788))) (node (node (node (lf 81605370723245044590002182) (lf 1053968763756265530) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (lf 7010591510958326464662) (lf 62129856929871) (lf 819749693805658136)) (node (node (lf 18143619768341) (lf 119854821228628) (lf 18143619768341) (lf 18143619768341)) (lf 127008023044291) (lf 3211529) (lf 6641602571436743295004)) (node (node (lf 15235113123) (lf 7969660049559096819724) (lf 15235113123) (lf 15235113123)) (lf 14430134467) (lf 3342675) (lf 1053936877918699564)) (node (lf 26941055131685) (lf 696349) (lf 98965106982964) (lf 1035927976698970166)))) (node (node (node (node (lf 7158066364012550996100) (lf 963870383332311094) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 11879702695) (lf 7181459523) (lf 109960223391816)) (node (node (lf 5436219409) (lf 117655261069376) (lf 5436219409) (lf 5436219409)) (lf 12819292319) (lf 1666396739890462770) (lf 125351036928024)) (node (node (lf 18143888236557) (lf 1026938370301657174) (lf 18143888236557) (lf 18143888236557)) (lf 119311039013001) (lf 3178789) (lf 85767544635420)) (node (node (lf 15369412773) (lf 7969885235038023893014) (lf 15369412773) (lf 15369412773)) (lf 8191327264458147414166) (lf 3539307) (lf 8486466138791496826924))) (node (node (node (lf 188423) (lf 109956800512058) (lf 188423) (lf 188423)) (lf 3691421747) (lf 15369781444) (lf 1053959969609433174)) (node (node (lf 12013723795) (lf 8053981248) (lf 12013723795) (lf 12013723795)) (lf 15235342531) (lf 2023607) (lf 109957605818392)) (node (node (lf 10805829783) (lf 1053967664244621408) (lf 10805829783) (lf 10805829783)) (lf 14027415749) (lf 3457325) (lf 8486466129995403804700)) (node (node (lf 15503646887) (lf 7969876236634862157862) (lf 15503646887) (lf 15503646887)) (lf 53332287332377) (lf 3424633) (lf 98961684168756))) (node (node (node (lf 1269899) (lf 119853210615866) (lf 1269899) (lf 1269899)) (lf 101167217918116) (lf 1108016365720617126) (lf 810733698323546136)) (node (node (lf 98966046916740) (lf 109959216627784) (lf 98966046916740) (lf 98966046916740)) (lf 125907571875973) (lf 3195139) (lf 125351037239320)) (node (node (lf 10805821584) (lf 7305631303900850290696) (lf 10805821584) (lf 10805821584)) (lf 1712209) (lf 3408193) (lf 819749695819005996)) (node (node (lf 58827831861283) (lf 122060286967896) (lf 58827831861283) (lf 58827831861283)) (lf 122610245066907) (lf 9328918552) (lf 1026919677798645812))) (node (node (node (lf 1695889) (lf 109956800512064) (lf 1695889) (lf 1695889)) (lf 9076653869361651826838) (lf 61030076833839) (lf 963864884028997656)) (node (node (lf 48929945346057) (lf 7516979284) (lf 48929945346057) (lf 48929945346057)) (lf 8486466157489704943750) (lf 3244301) (lf 774704904257503260)) (node (node (lf 55528894275619) (lf 118756651761676) (lf 55528894275619) (lf 55528894275619)) (lf 981902380672499858) (lf 3277149) (lf 1053936877918748716)) (node (lf 97318390292621) (lf 122610245099727) (lf 100063074762759) (lf 900819987475267638)))) (node (node (node (node (lf 2483134469) (lf 1053942375477149750) (lf 2483134469) (lf 2483134469)) (lf 8781505959783715651750) (lf 15369789603) (lf 9060483156)) (node (node (lf 14027071633) (lf 119854821228608) (lf 14027071633) (lf 14027071633)) (lf 175926222913568) (lf 1859795) (lf 8053538840)) (node (node (lf 86322065875085) (lf 1053959968602800214) (lf 86322065875085) (lf 86322065875085)) (lf 972888033719779464) (lf 3162407) (lf 900805693018800156)) (node (node (lf 125905692565637) (lf 122055857782806) (lf 125905692565637) (lf 125905692565637)) (lf 9076798001593970114710) (lf 3375473) (lf 981879283209945132))) (node (node (node (lf 1237127) (lf 117653516222522) (lf 1237127) (lf 1237127)) (lf 3691405331) (lf 15369535652) (lf 126450683084811)) (node (node (lf 1220629) (lf 1026930672914825288) (lf 1220629) (lf 1220629)) (lf 46734143692867) (lf 206716307161176) (lf 6443139096)) (node (node (lf 12819095703) (lf 128650377511008) (lf 12819095703) (lf 12819095703)) (lf 13960249484) (lf 3391797) (lf 1035913683048071196)) (node (node (lf 12416589991) (lf 118759067680816) (lf 12416589991) (lf 12416589991)) (lf 66526963769417) (lf 3539321) (lf 900818887158333492))) (node (node (node (lf 9887652990688889487364) (lf 126450683084858) (lf 9887652990688889487364) (lf 9887652990688889487364)) (lf 101167217803412) (lf 1630363545429098538) (lf 85767544340504)) (node (node (lf 47832447000599) (lf 1053959967663112276) (lf 47832447000599) (lf 47832447000599)) (lf 56630687899719) (lf 3318163) (lf 8053850136)) (node (node (lf 2885984291) (lf 7969786148149640167432) (lf 2885984291) (lf 2885984291)) (lf 14027399313) (lf 3178821) (lf 8486322023603420708908)) (node (lf 129204227498147) (lf 122060489179290) (lf 126453166161944) (lf 98964100350004))) (node (node (node (lf 1433735) (lf 117653516222528) (lf 1433735) (lf 1433735)) (lf 34638576050203) (lf 16040943823) (lf 94566053412888)) (node (node (lf 10330573011789929414664) (lf 125351842578516) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 48933703852103) (lf 3244303) (lf 8412526031313100505116)) (node (node (lf 10773348927599370608674) (lf 87970862596116) (lf 10773348927599370608674) (lf 10773348927599370608674)) (lf 5973385285) (lf 3342687) (lf 900814489917128748)) (node (lf 95119165653132) (lf 14967070879) (lf 128649974464523) (lf 963870381587464246))))))
set_option maxRecDepth 524288 in
private def p15486 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x2636021803f0602265c07989aa92c3010401f803d12ba263407989a492a3258407a895094b314fc1284a578442072a4ffc5d30b9b0fac2e645618086010420c8454842327fc14e409982ba08440d54027804e026402542cb86860c9c16585610ac90f5e1eb8110835f082c0d743f786520fda52ac1510dff170426246858d0a1bfc33180c90e511bfe06180cb0d811a1634286ff018a1f22529c5b50b0610ba191c4bd09490bde18f82f7064529461628a4f882610ba526c3310679292e20c8436949312f41ca42d788da105422e41fd80da07f2167c2cf05ae005a2c2c5850b45291e2098431143f287c2c4419d80aa01640ce81fe948b063c12f4a43832e10e2520c5b50a7e152a51fc3bd0192281a2b7c57f0a85140611b80c304a111e61a584790ade140251ec413086127ee25889fa8a9f16342a743e384d20f8c26044e9831e07fa1f1c4e90b7d01361b0833a808f016c02b83e280330064026804692e7015402b81228237046c4b943e386da0fe41f1416d82da05bc2524a3b80a208142804a3982ba05f251bc16903c524ce1f38932888727644dd8443139d28d620989e89467279c26042e785ce005a518c5a708bd28be2448a2d89ca16ea2b4c5c113c515662b4800089eb135c277404d89de13d402640318062005a295c423097612921a9c205045a14ac0ec40ed827602d407642b386a60aca2a0c5410ab128ae0368126945310442184a27882215b2512c18f04ad0bce1b683dc81b302bc08540d581b2001406a42b385660bca50fc545049d18fe0ce825c8c4f12f41cf45c786620f822e2c33107b5170e20f80168b5716ac31f45c194360a722dcc22703e516c611c82848b5f014c028859c8b570fac31345a78b6e164a2cec41308c1166e210846287ef0fdc2c8c36d07b5141609d80b50215136605d810a821b042c08680bd07b5060e282851b09b2060c066444d80da048a225c4290b210ade225844d09490ad615b82b509490b9617281ac8b33090c12b4595807e04fc044458f828203922aec0d301b202c412b452784ee0b6a289c41b08d1060e161818285cb149c172450384720a0224bc55d0a250bde1a782f6855f13a424b427785620abc25240d784aa00b406b426f84de127413b44df8072137a1cbc397073101360268502809300d40244045806a0112023c035008d06a601c81a880bf013402f4061809a01820edc05103b50416027810485cb00ec17241ad807206b20d7c039035d0c9e02983268b0b16e42c245358b8a14d226cc5b109b1146e2d8851a8a0b16c4282455d8b82287a26ac5c109a9156e2ae855a8a8b15742a245398aba14e22c6c5a70b29161e2d3858c8aff169c2c3456d8b8e15b22a9c5c70b1d0dae2a9836a8afb154c2ce45778aa615fa2b5c5530ad515be2be859a8a3b15f428e43f18b320fc2270c59909c114562cc851489af170c26b45198b86146224bc5af092d15b62d5849687e315dc1f8436b8ade0daa270c56d06d50006270800089bb137400044db89b6000226cc4d90001135e26b800089ab135400041e580b207924fac05913e906ee02081ba83d701640f541e380b2078a0f3c05903cd27ae02c89ea83d301640f442f380860bca072c03f01c903ae01f80ea81db00fc076404b807a012a074c03f01d1039e01f80e68217015c085410f80ae043a17ac04305e90bc602182f093bb01044ee45a5807e16922c8c427002d14de2d385368a57164429542f780860bda2a8c57d0aa115a62a985688a17170428549ed80b227b22bdc5990af60fd20d5c0390355141e2cc85068b5316a42ae855b053d162e22285ad0b15288e02c82150111288602e833a8a07006402f406f8a0601ba27dc06f09f617042768048943f13ec03744df89be06aa2d6c5c50b5a125a27ec00100de13f426b45318afa14c22b0c5b10ac128560568a14943b286c14f41d980a207622a6c5c50a99286e2db85588ae715cc06180c90e5915ce36280cb0ccd139e27385728b6f16e42db45018a0201ba2b8c5c50ae1152e11c825089d70a6c275854a9407280c1274a198472093a50bc54b0b8e16cc2604a15807e04fc13680e48a4716c429144f18b6213c2509c5c70a95284650184c0940b281426044f58b8613d22b1c039142113fe27f806e8a4f149c2be85629423058c0d545918b8614ea28fc5910a3d283e2e0851e8a1b170c28644fd8b8613f2289c51302a5043602b810c8b4b02b407245918b8213b22a4c5c50b21137e293806f09be1402272c4e50b49044602b811089d313a42a449f993f21e8a273c4e70b792836032833e9417129c25f49f793ee152a504c239140f130c502c251140716d429fc5c50a7d138e2db84e30ab20a6a500c4ad05be0e322aac24304b113ae275855493ff15542a3c5c70a8d27f611b825093f7037c13449f987d61e22284c4e70a1127de2e385b28aeb171c2ba45418b7215024fac21b03c527ce115814f053d079610c81e48abf0b2c000855f0b8213524f8c33106710e5e25c839700860d4c17945798932127c1cc41598b8215e20aac15900ea05521cec39d09360e5a4f7c197087d27b610e81e693d705ac0f149e9898210c44f3c5b50b0717142c149e589520ec4261490f93ca23dc1d3890e93cb0eac1da88e093c712ac26149e1844e122a4efc23b05120a024eec16b043206ea4edc22703e1) (q (ReplayFast.packedGroup 6 0x22641d486b096132c241dc83bd0ce52c263bd83c50ce919de58483a7077a19da584c783076219d2583c8df07621b12582c7910f3a0ea433f453b8a76093a1cac39b0b1e0e523f8c7f10d5a037c44a45e78102179a581c1d3064a118222ec41308b92c0657b825695ff0af45294a8388da2a0a57ec2bd063d287e50f8430836710940d94afb938e10c2474c3eb11d12be611389e1081a0a7a57bc187032a005a295c4bb036e108c174845486df0dbc2954af592760fac4804343868613f229cc53913b5271e2bf89c695e712240f78ae095e3065412e4aed95da131208ec20502392af62558abc95df12fc576c9e714792ba61de83a70d9524a6574892895d70bb42294ae987ce23da3cfc79f07ce1e1a573c069024d094611b80c904a12b962c28a4e95c7089c53d478587ca0fac3c24ae18826117a29cca3d0a721622473c3eb11cd101e1f5840695bf05e452345a98b52122a3e6c3eb0f992b761fe832907bd239e1f288e695b7201436080df11b51ad625486b491d723ac47a43c187822312273c0bf09cd10ee0cb843a95b30dbc25241a181a2068412e4ad7862a073256ac2270911139e15e84e695a7106456841b383661152568c2ed153d2b3e25d82ed08a929ee0a8829e9463089c27143bb877601c2506c3b507720ef435b49cd94621302495c3e707d62062477c92b11dd23b62538415139a282a465c06914f50eee1db83bb11ad1f5641183b30ff9139e27383848d77200c1dc87f680f70fac1f3889a80e31b7c35d83b30d91013602a805b00e201ec02647c5959e1f541f287c48d6b10542368ab88b9702042e5440787ca23b21d7c9d5135e101c4eb43a5874a232c35a86c914d2238a1d2c3af141a0e921d7c8d911f20ebc45e4a0d874e0ee4463409f813e2832567c7d50f8d18761f2861c874b235c1d2891092e71054236845e8d6b0f0c1d583bf0d6901e6038807902ae25ca566c4ab09521faa04dc121024a026c0ab4acb895212ac4074ac9897606dc20c845086ab1154228835505e11cb656483eb07da1cb2564c8f507de1d02563cac711d70fac1f288ea958f249c47a4a4186ae0c62249c9e90b6a124c5204a1f8922287a562c0e5073d2b0e25d842509492b0615e8a3291cb279c25f480190020f9440147258e4a0f941f487268e4b23941f6872489c7138c2604a339466293a554c22115512a6654c888091df23bc1f288f8957f239c1f288f0913f0f9c44f471b87de1c6a39dc3ef0e75249e1f383eb124d1cee1f383eb0e752af611b8a6292570fac1f3892a8fab0f9c1f587d495730b7c1d78ab895770fac3834ab9898616ec2c38444956f104425389e8956b0fb447c45c3887e10e416c85c295670fb43e34ab1897609d2557c3eb11512ab61f589408e8b0fac3a24a039406278a38cc3eb0e312aae1f586fc9553051414f4aa7829a05243414aa5894e1302551c179154308dc127451b8a3605f2215c22103f10ae615c842a953f12e42274a03846e280a333c14d0ccd15a61448568953b020430c46158102185254dc54d020616c254cc3e511052a5e1ab8a6e952b0dbc00b4a1d943a130a2cfc5530b3d2a4e25584c0947710542538a3a952312cc22c4a75894e29d416b4a8f876a0ee446a4499893e12641ca4a8d85a6292a545ca03098913be277829e95130dc42524a878196032432e45418a820a7a491c3e712452a1617689a0801b003403f81ea95070b7c2224a27895a289a540c35f05aa0cfa53fc54504a1067e16c819f087929f609a808894f70b6419f4a798a9a277a52ac193087d195e0c984388c130204304421982a2195a0b5c16b043207aa465c3b3076a0e8c46546bd87561af2508c23104010b2e1e18a54854b0a94165411b8952046a2b1c03914210c0e18185629473007451c4a77826e039a05ec13d017927ae10c89ea809f013c02885b094eb169c2614a7389421152538c41b087129be2458a2d098906be0b181ae934312d41b683f907290f5e1fc82f282370e9c1b28390822b045408d89a0817b02f41eb4a6d82ba083c0d440d9827a03620f2c16b03c929ae213832f08c5060e28c85208047008c0c14a6987520eb41d888f894a7129c2088a530981186e534861f0756186a534c3b5074e18ca51dc9cd0981286e29081aa92e3138c262411d83b214c451d4115823a04544b8449b8936128c13c44ef94361312022c4ef0089299e113829e94cb0f6419d4a1180a2058c26b49cf945a121a4e3c5bb098926360ea89de89cf139c262456f8952130a2b1c9c70612273a181c2fd0606272a29dc56f0869115e10585628603146429d42ff895628444fe4081931a0bfc322803d0c3e0ee44b582ff0c8a187c1dc8a6505f20204039830108ad299617f864505f2187c1dc83cd0086273a531c4bf139b15b42d942ff939a0be4040807306c20bfa4b2c4190871255e24f849907350bfe17f803d131a255c4b249cd85fe298c17c8043139a0204039836094c70c0c17f82f9010201cc1e6845786c22752229c4570932114a4c6c2f9079917362098a5285ff0bfc18582f90b9a29841e6898c94c301f4039815694bf0cc42314957877e0ecc31742ff80860bfc01e807d00e610340ab895694bb01b419f42ff86020bfc17c803d079a25aa52dc2a9064d290629f824e934b1044217498994821312321c03f131118ae31583eb0c85) (ReplayFast.packedGroup 6 0x9ec0c7868b085612ac50b447b8ba21754549868304f61a2c35384ab044e13042dd85bf09ca156c53389e109120a6c0968095068e0a3c23d43b98dba1b7c05586a7077209ec34584ab098216fc2ad85450cf2089c35d454592f21b5c20986df01560ee413d868b095627a40b986a7098216d42a685bf0ab61a54215c28913be0a6c0e9842a877325e436b84130dbe02ac341827d161606dc33c86950aa615fc2a2842f077216d429f854b07061afa1dcc4c509820ee425486b715d61b2a2a9c5430add151627286dd12f21b5c235847d09121b6c218c2210c8902ae05586de868302c400b40ab81561b6c23e842108ca074c1a0868b143e16d42a6869513be1a9a1a0c0ab0db60b960db81c988fa10842cc40ab92f21b5c209869501561a0c11c81c90d16287c25585b3146615b41bd86be839302ac34186950aa619e44bc86d708261b7425984410bae09842a2843102e605dc0db86a70ac6168413a8271050e0a542d186b7039226d4110823109c61654254834105d60b944e045a1882606dc21881730942168422845a394a21afa2d0c46b091208840e445638b42168c29f85b70ac5166625984508a8b02ac34186950b1215fc2a2856f8b76158e2a584c507021afa055c5530cf202ac3458243144902ae34a89790dae104c220856f0afe293c2188173004a095c353823b09560a2426085b50b6616fc2a685ad0a8e156c4ef8283054e099c4c9820502c602ac2b1456f895616ec26045538ade25e436b84130d2a075454f8a03092212ac254868b0d96154c2c0843102e605e42cc86828aa7284c2a986d4953f0dfc35f4a03857a25e436b84130dba12fc2da85bb0a921394230832506720d5c4f086a68dab0754142846102060f541eb86d48adf25e436b8a4f0afe16ec2c0855308261a540ea8461064a1afc1f386d50c7a1b2c501856e81b30f8406c83da952705e42494a89884228b6176847d153d280e57486de92f3106421b86bf12ca05cc16c82d1151a065c34186df0bae05645068a0307ce1a2c36a8979083d287e549868a9327090c34586bb8d761a524c8ca89002d0ee61dc86be92fb09f40e4497b896611f4228496f94a20ee447243dd815e02cc1ee495f84f616624a8c12d012a01ba1a7c21d03d50bd61a782f48a3b277c14484ea822f25bc4bd811712f9073e0e7848a89f3147427c40fb92a203ec0798992929f253c07d80f31321253e4af894e8a1b1434082495f81ea257a1a9c16d03c50a0e11d8282821704f40854141828203aa090c15f03de0d4a04dc09b026e048203ac0eb01d201d4002804a943700dc01c826a8ac7158c50d41c7804e071a503c0ad01d1279609f80ea935b032452c44938926123450f4493892613024d5c42305de11521cfc0b5073d254e4a98679076a19d24adc7910f560edc33f495387860ef43c348a18cee2c122c2c585085d1ff62a28a188c8b104c2bf858d163e10c231ec3f90b2118ce45083eb110913ee01a84fa82df079c0f1816f08c517ee2fd85568c5f055c0a8838b808600fc4c3838b1355187e07981571359181e1f28158834f069c223460582b20fac30245fb8a9a08e4141431b857a0d5c18d45f582b20fac31745ef87d605660ac86330c3e17bc2e9c4b5008600fc1b685d28bdf0f9c31e45d387f20e7a0e7ca2d098105660ac85f5039e19142e989e50b6a14fc13d85ef00e601f40ab8159007a09bc2a585fa84df03c4077895a839f19142548041007e00f40e7826f04420a1c27186068beb174c06f85f482b3056430dc387079105663228043007e05644cb84ed870e186a0accb2101021914254803f007a174c1d8895314c2261c4a6808d0ffa0954303898b13ca051c00e85b3009215d4276861f02b20d941f3838f069a0fd23fec03f007a19142e983b114c21ff425485ef140e08e42fd4b218c8a0e1c01f861b132513d627a804884cf08ec1448266963f2b840b981d303f10c7615e835706392c760b681ea8e7701b419e47258e761c9253bc0ad14ed11e602984788a8315042a5457d890e28b44f2447b80de15f423d45c18b82130258dc32907b5290e20c8a429633015402d833c8607015c02d83e084e70c0c4b541bd84e606f413c4a8984962a2235dc2890535107e25d81b706a906c620f8189036205c2313c6bb0c4d063620f818d087104d609a811095b312f456c41f183aa07c258bc1ef05352c561f587aa855b016c1564979849604ea3efc77307d61dd2191c1090fbd04ee1b6832281cb0f3452440b5827602d407242ad855a005a4a6c7fd12fa2534079897892b31a541da86908ffb1ff44a980f9130d1ff607780f112b11aee35d83bf0ff92c4e12183229623041c1ee47fd8fea1fdc1da87fc955f2abc4464b0f8aa6117a05cc0b909492a2625e8a88961b10e4250841d083e09744d1c0cf002d1e061228247002d092e124824a87671e043d583b30f21092e125801687830f0435983c311790f061de83b50d6d09fe4de89c504fe268a1ddcb0d013501c61dd8071078223e21d4c89907510dc625e8371049612923eac06d0675189e3ea880c81c7038c31340b1816202cc252407780ee02140ab4b0d8272048232bc41b0cad1f7e1ba83dc8fa31f441f587de87530ea4446489991320e9c44c83bd0d492c2e209817913d212445234b07960e0e9c1de86d0913321fc1d886a28753))) (q (ReplayFast.packedGroup 6 0xfc020845512ae191413c85f30ac2114c2358255146618d212ac4ed139e130a09cc043007e0104119807f096611544ab84530c8a03ec040860500e600f430c85e50b9218ec18f8321066e0eb4221853b027213444a6896104f209f42fc825501be262c4ca8999132e261c0ae8291051e0d240a784de8a77179403e8073007e00f44cd861f12d1110e2f2860500fa01cc3178158875b0eb40ac431b832e29c2119c07f0c9a1774302807d00e6287a03fc443063618142f2864b046601fc219c15102b108ce01e8043010218641908357063e0af420880410466072c0b9818f0be214ec30042338442194c2c2848a80ff192c208803d00fe01cc02084330466072a219c64b0bda00f402180810c320c7c15e860502e610cc2c4855b14ce194a221c043007a110c54e831b81f60204253831b0c8e13042df855b0c42172c3098a230382064c4a785e69447010401e8a710396288c30a494f8c0a00fc01e8227129e299a310c31b145e17be2f78620945f010c01e8442944708845064a1f82b2055c1e18151135d191e0408043007a185c323844385a60c7a18dc31b088518261448b1713bd110e57f80810c2e010c01e831e86372a942da8583008200f4514817314ae2a942dd84e5094e122418d846b0b96110c1de8608941b129c23684fc93a308844c8c06d04010c6e021803d14a60c6c0e740fb81f627fa30ec08d011e287207dca610bde00fc01e80fb0792174c30e81588887010c0208442931f0d945314389808600fc4eb89d10712267a49bc0430082108423e8a90924b03242a545f3895212ac2f9435388c611a410e835288df05cc25e435988de0d642434687926e075442e405780ae29f22d3c943151e23da1ecc92507ce23ca088c0af07b204421dbcad913210e8e1db83a289b31294214c37506e6005a1dcc4c10b6a152427e81ef08bd0486253846d154a082c55b84fd0b7604842728097090d082e25383b883b7106c506416382c6082c0ed44058852077c23243af9416169c4b94341806e00e44c7410f880a0eba014c03d00520d02065c0c30cd2032c343410b89b2043c03e810b0f01285e13d8554941b064c21e429d82060a722fdc29f143a155c2488a588b3711f42cd429d8bf60a72141c28905051d061f78aaa8df72acc37d459587de16522e8c5d10e330fbc38c450586da0fe41eb84b50a0a0e620a6c14d0afd052e0a588a50e82052436d434f8a0a0bca0b6c4a1093a128c0b6816b069e1142501c47d08c9043e05d810e89ff083c27f410b865a042a09cc13902ad269e1a48a5a814302844d344238972108a4d5c4b9135527d62548ab88e3b0924561406380c62a02333c16913e9052e333814b02a21c72333c6670d5911ce1118473091127de2358ac88fb708841ab848a83730a244da40fd81be03f20b8c1b902e11f363e687da936b08ec4fd451b836a06dc24244fd945e130217dc2fb136913de1698a5481bb146c27b40db81ba036c27e49cd828a27061108a1c936b104422249a786a20d821edc33108d2119c24f84c707b5043608683de87f70fec58840d9884210940f5402b866203641ba80d3005e00ac5264993805e0b6a1cdc39b015a0e52379c3ed0de5261614384d292f708ec2d646cb87f21b2a4bcc661093e171a4adc037006a04024aac01506a9239642683eb10c9054e48583eb128504ae09581528a7708e429d44bd85a610fa173c4bd149203841734745800e00440694731802200542e182da8e2700bc293470183aa25ca36ac0b315291b4e00a81e303d2087453546bf851205242bf46bd8f0209721e2c3c5015515be0a486fe889f0bb40db845281fb131407e85090b79108e21182ef089d100e0c7895e81c70ef405540c58806038a061c0c3018a032438040c38e5e030c3e743b794d20edc1de83c311b1158e2b1856e876f29a44888a69076e238a187c30f067d0e8e35e86df0d920e8c36946bd8d7a2ba435f46bd876a1af207dc0fb0da91c3e23684868cd707543f04661866211a22d1c5a307de2ad20f8c46d082a07c20d6c19312c901260d6801d0091147e20d843c89ff09940d444cd899a129213bc347042613fa05cc08303d502de05b80b88093147c024403184ee00c2048c091009101c603883c1878228341e283bf0d7d197e32f8661076a19aa377c2570aaa00b406946d9877a0f0c47846d5934e255407b89848d9b254c4ad46cb86da171225ec4bd073119b633686cb0de6032437746cb818603143a5466d8cea1954065866c8033022c00c46bb8f621d6c0bc881a8c530754311c2270a3913a64f189f713bd045e02a805909d1045608a81168bbf177c1de86288bb7176c1de86228a671274250844e83e307c40ea8b0f0a651a5602682d31631191624e8a728baf293c5198589092229fa006c1ff0402003451145d58baa1c4c1f5870e8bab0fb41f788428217004c1b983e102160f6a2e8c88307da1c5a2e0c8e5149d168e3a287308b430fb41f587288b33063c0fc41ad82ba06b22cac3ed0d7d027604e82008aff12ac2e0456f91e60f0c3614563876a0ef436c4553876a0ef436e4545877a1b3213cc4bb04f111ee11c81d505090ee620a846d139902ae35383b90db611f422089790dae1b7405586df084211940e9847b0cf21a542a9827b0a8a1a2c53c85568aa70ee436d80ab084209f40db897a8a8b) (q (ReplayFast.packedGroup 6 0x12f2242c0df0235120e2418450888717641da83c30d110e7e1cf85e110050e7e1da83ab0ffd0bce1fc839f05e510ce24283eb07de1cfa097c3b5074e1f4a08cc433088502a622b8269025e0464054850d0a41178e4be89dd03f117861d3880e8bbb211440288fd0f12263444245cf894e173a2ecc68b077a200a2e9c81d076a201a243c6d9090d170e335875a8a67097c0ca818704b10e6e40f83eb10110c8e10d836d06462b121cac39504ba034415b839a872b128c123839484bf095c12f80d104dd108e211853300e6097212cc07304de09622d3c5a70b85015e1228056887f10fc16c828a8b9f12a42558812890b121447945cd900e0fbc38545cb928e20a43d6886b0b4222ba2e4c93f114e20843d485a110c5170e40183ed0e05169e1f78aba8b4307542744591895608dc51f458991fe15f61f58938883b10742be45858f0a1e7a2bec2d1086d0aae15583548af31d0437d4561832e257a2a9c6dd07d61b1a2a2c55311ee0f0c36341998332062400b453b877e169a276c073142d136641f83ab10850ec61d8854511b5130e1f288e8892323741f78736890f1b5c1da86c0890b0fb439544558fb20fac3e543fb91460fac443421b86da0fea0b7c16f08cd036610d80d884db090c13680e7015a0962229c3e707d6215a225c0a50209110e47b83ed0e5d10ce1f583ef0e8510c6192863c885f1f3c1f587dc8853222c1f588a687630ec41d386c087270e4c252439d836e2b3a1cbc5a10e7a0fbc47840af815e034a19ac17313a102d6179836d016a1642177c33508c502d61e680b5073a0e5c17782b287e706e44ef877d03aa23221eac3d50b390ede0a88568875b15641934231845e08c4044407d80fa04921ccc7db14b90e3655089fd02e602fc1bc438b8b7e05cc05f855b06f10e260ea846d12e6167c56a42118512054410889b486f328ac554899086932bb43e64345890a134a04dc0b50135015e3a2825c8017002c02b43218016136218fc00b08510c7600583b685cf002c35e42cf80161cc215bc00b0da90ab600582e68063002c018428b80162c3213cc00b055909be00587808497002c12542558016170a119c00b059d02260058088802f002c00b422380d607fa07ec7fd0b1103ee08183d6809b013446283eb11ad013602688c307d62352072c29b013b074c11081fc809b095407d823300e201341fc809d10ee22f445c84a9063a0fb438f409d87f20fcc1f783eb0e4221ec4638365095212fc2da85b30b7e15342ba855b071a09bc3fb84c7013a1f0411c82230b5a234c2078a5e813b12fc2df855b0b761394308860f063e122c35b834513e60d7450e829b0ad60a2c4a8404d801603ec1198255009a03f443b88bd04f21fd41f6871f06460c7424884a70952230445c836d0d960fdc072871d16220bbc00b8069056e1efc4c48a8b02f202fc0b9877b024e027400642b781ca0bbc38e84b704862c4c03982b7079a15e42aa826d09a50c7613c87f5097e16fc2ad831d0f7e08e44c48a8b02f202fc0b9877b145627344c8431d8d66054453384030ef503f607d823304aa0c741f5887b01fa12a446386cb11a60c843e08989098a0e0c2e643218642131207ec3eb04aa08cc07d84bf01fa0c843e0822311a60cde198859a864316fc2ad85bb09ca12dc18f8489053611ac4c2431f844e100c3bf40fd897e16d42c188d1082203f451485ad02e608e44af87c0863b0fac1f7887b0fee1c844f185b50b7e15342ad826e84f308ec4f1828907da16d42dd85bf0dfe1c7c2a684e50ab61034140829b13c2074c11081fd0ef509be14489df0536074c110822703fa1dfa12ac8bf07d6233a119c83707d620e207dc0fb11760f9445e4223847228cc1c18a0482b301b40ff413989ca10c4244413582e6257a07dc3e701f503f61bd8379134a279c50540fb87d6233207bc365144d035e005844a816f002c580408f8016061c57b842709b101fe1fc839880fb04d40934073801603444d14049816e039a021c415150501061d880fc807f05cc538403d88da2b52005c9ff00fe181407d807d00e6002c0ac815702a2023c06b85f5008600fc1d08605008200f41f58625094e0122047c03d04de25fa040c223141901fe302843300fa01cc0ab8642808717d4047803f0082010c2598455081e15842f783a101020104021845308d618ac26285b50b76160c272807e8103020430585d30c0e1832047c61b007d01fe021803d085e0c7424340499382072a01fc07f0102010c020803f007a08cc229846b126e12cc2b0845512ae04e407b83210b96185c30586150c260ec42548aef133a26ec4b584fd01be023c02440f78272010c01f8041046612cc22a8957126e1584229846b010200f41ab80f704aa09e430586370c6a0c7c24382bd15c909e6021803d095209e42e585e10bb22b0418f427986ae15f212ac07d00e6178c31c82790762055c1c540f784aa08cc2598043007e010422a8957066e00fc01e89d7133e03dc4b643378712173a13cc6050866178a12ac3570272010c01f8041046612cc22a8957126e114c2358645010200f42688279075a095430b831f057a0d2212ac043007e010422a89570c8a09e42f9845308d6020401e8255066e2bf430543ad8be6193c12a86368693010c01f8041046612cc22a89570272191413c85f3066e28cc32343378086) (ReplayFast.packedGroup 6 0x8140b38447012e06a4294856b07d60d720d0c1a1051503b6076817f8132057e13e81418792270a090c6a50b221ee2076c39d07920ecc28680ec821f10540d3820b08da2834387815f0772025c116830102fd03b61e48acd097e16ec27285b507f610a4090820b0e1e037c0e98357133a03ac07689e5028204dc13f89d7021e20ca090c4150d461abc354836502410ece13e89c2874b2b5c4e1439d90fe0fac4474219843212fa090c97b02410d6606f804101fe051c0a784fa85c7105423a82e30889069e20a8477034d0a8e25f85bd0a1216cc2ba80df00820e4407f814f054600d20fdc79711261cdc3678913029228f453381fa869f0af40d542fb8b66151c2da854d0b420fcc33942e98ece00f441e42db8f36263442a42cf89ca161c16080430b950b063ca803d122d0afe2da854d0f2e2634428409d8416027450642ab8dc2244c0dc886685230e343e6426592361b9c0dc886e844b1c3438280430e1507ee0a4856f053e256c148828f044a07bc2ce847915c1071e0a4856f04ca04020d1c415041611b450681d3088e08840fd81a3038d09564148825104e010c408400f88da0bec3874007801e001a06dc41d04a900de01b80da806b00d427a429984861bba003c007059d09d658483b2808712b40214253911226b43564223898a16cc2a38a9303061dda04dca07013508662da85490b06083e2098a4f147a080e15e81eb82e606aa0f2c82715261d820d5c15916061cea0c1c67d0ec21e640dc876e82fb09f4136416d954e086437e416b914a0fac44440d989b20e9c1de869280cf019c50840ab831e291451282450156157403580a9840202a40ff40ab82b22644054c22f03d502660558403031e110404c811701b205ac0be89ab02da12e4176825d036601cc05440d9822e063c06c417d8156100c0c7824d088205ac1e483a3136226ec0ae80a901bb07b4089806d12ee007c06e806082db0ba410140998156063c08b809901b32914512816d04060564004855c8133063c0d681ed049a11040b580d9135607941e083cd137626c44e5818302ba00940be8517141e026426489d8830726ec4e289b113960574107802502fa060c0d5420382da088c13741e585b601ac01781ff02da097206cc403035a01340c781ed049a11041d283cb136226ec0ae81e51396094c012825d02fa281c28b899d141e115c27f81ab013226f44e2820313b203640f584cf12a907960d684b303ca1284155864484a70094126824702da094c07489bd13062674028815f014600dc0be851709aa0afc1608ada82d7063c0b581bf03f102ae52180aa84db0f2c4e1425b82e6096a0f2c71315e2149a071c9af05322712055c0e3048612ec13d81b704e209d409f80ab04da090c13d836f03ca0462193c41314660dec2b642f3804a105a071c0ab01c6243c16ec5c907d60b1e445880b120e1e3c2d0884a81c7038c02680ab05ba17242688406845303c44ce40e38156038c17984070b91038e2a280ab81c60e7405541e989660d3a071c0ab04860dbc13d80e3079a13b40f2c0790a6502ae0f280e3009a110416e81e9073612ac25f85bb0b6613942a380ab07d60d6c44489e1090502ae2fc80aa83d30f141e780a9022607a42f3822907d60d6c3f48a6f044e1d5a114cacb12de200a0f4c4ab097e16d42dd85b30b061524272854706b2170c2d78aef149e294416382c103d2120c2ce8ae102ea0c9c23885650ace148c1f881ab06b6122c4f0822910fe20c4351860301b608ec13545c38c6627e425584bf0b7613942d089e106b621721e2c1e7072a161425584bf0b6a16fc2c1854d0a92156c1e28ac714a20f5441886910a572b8c42143c58c6613a41e244ed8a0a1c920f2c0e300e20f340f289bd03ce13461fc80b4878b21741f2885885bb0efc1e240e385ba038c1cec243097609ec0db834f84e209d409f826c85bb038c12184bb04f606dc138844f09a20e74212852b05ba01e427642dd848612ec13d81b704ea0d3c39240e38bda038c16e43d5847626340ea828507aa220216ec1e507460f244de82dd073613142df855b090a0fac2e1448590061a243f48ae30ead0b761e483a303ca26f425584bf0b6a16ec2d9858309ca151c2ba81e907d602ac2fa85f90be6075416e8485109d17e6452890d037221822fac7750eda06e43c945f38d0e07545278833057a29044f041e9874612ac25f85bf0ab616cc2a385bb09ca120c0f488f511121b1446f82111091120e3b987690f0606e433a41e983aa20c457c884283cf17cc2c241e583ca07a40f38425090517ce2f9892703aa114a2f9c8eb03aa108e42083e51085038e17682f301c60e56495880081c712cc0d984ab01c612fc2da85bb0a9a15242728585072a0fac49383e708a6263444d439580f223ac55f85f302e6108c2358af281c70e84259848700f20e540b985f307d6038a2f9c4ab146a23aa2f8c2270f4d0bce25982ed06da0bca2f7c75707de1bc22f6c4410153169c39285d10baa12ac1e78289047613042bf85b50b6615342a389df050602a413342e985d219122f3c81b07d620122f2c3eb0fae164436b44178a8e037c4fd826b02ba083c0d5852109ae105c1b3856c8bc30fac49a44838966120a03bc82107d6202a005c12500ee002a2ecc6510b5e192221dc3eb0b9108ce2508245048e08cc21d450d832e)))) (q (q (ReplayFast.packedGroup 6 0x20636280811111010e35c86e70dc60b145294037803600d404c85cf097e010c06e803707d6243201bc01b006a02642e784bf0086037401b80eb87d61b6a01bc01b006a02642e784bf008603742d9854703720fbc06f83c90e2a063c0ac8037133903762e784bf0b66151c362808191be01be0dc8848808716d42e78889008322cc44a88ad08220d944bd8834806b006c3e6803510121a3440a80c9095228243f1403584fa09b400d87cd095612fc2da853f154205cc25e801b0f9a00d40f287cd095612fc2da853f044623f412886e2806b006c1cd801b098a16fc2ad85b50a7e1f3411b8253151627f40b980bf06f215ca00dc0430036010401a80990b9e12fc2dd84e500de03ac07f85cf097e16ec272808101ba0fac40e40dd86ca12fc2d985750b76161c20a82e313ea0b7c51d8a0108ee112408d8165026606a41f5852507ce15ea037c101006a02642e784bf0b76161c2da85490082006c03780eb032e0fbc06e822480df1fe43fd8a0d00de25ca080c0350132173c25f85bb0b0e010400d85cf009a09544b780ea81ff1fe43aa803d0ff503ae3fa87ff100e1ad440540b995261d5a020c01b0086278c2da85bb0a9a010401a8099017203ac1f580ff05b60afc272803d0f2503fe4f185b30aea16ec2c380ff10be278c2d985470b4206e433d40ff86ca12ac0b340eb93c616ec27282fb05d220ea05cc0350172065c020804313c616fc2ad85b50ae2153421580c713de10e415e84a10c7e02fc1c2836507de1c4206ec19d087d031e0ce8197087d02e601a80990082010c255801b079601344b780b9018e1b8407c8912818f01344f182cf0b7502e64e1824d13c616ec0c780b9018e03e408040b99362264406e81bf02ba26ea048c9e30b6a153429f823713fa09441be88ed0cf6263434c40418086278c2dd84e500360f2c01a8099008203e4048403781d203ac00880b8806b05f400dc0430036057c04c85cf097e16ec2728121006a00dc1f785cd0bde00f43864037806a04840af80990b9e12fc2dd801b0a1a0fbc2e6870d01da1c2201ac1210086057c04c801b01fe14342e784bf0b7613940408035006d020640b8813007a1d6201bc8290eba00f441240358b9e12fc1f383eb0b7613942c385b50a9216cc17c8aef082617042d782c305920c9c0b08383006a2074171803d0bee1f940ea8241075a118201ac4bf0b7e156c2dd85870cde1d8c3af875313e60b8c0408241006a00da07fc15f0132173c25f85b50a92006c0c7803902b204740e9882912e6209201bc5bf0ab616f428489f3006e03fa090c04302be02642e784bf0b7e156c2dd84e500361a2440381210e06052414f8221101600f4105875703a61662090c8070b9e12fc2dd84e5101600f404e8756823b2bbc20982030b81043e0d6819314aa06341d285e3019b085c0dd401b8036010c4f185bb09ca057c04c8041019a143404c89e30b7e156c2de85090b7613942da85490b0604040fd83ef0e7200f437a410187de1ce439b873501db11b409c40cd8086278c2dd84e50036057c04c80410a1a033201cc197033a00e2066c9e30b76139406689171226027416040cd93c616ec27285b50a9215342d984ab15de104c2e08173057a06ac16d83270476214401e876a8083238446e803d0416283403787828037010c4f185bb09ca057c04c801b0122010428680c793c616ec27284ab07de19a43328663007a082c5068aef0caa074c110817303f101061b2850d13c616d425580c700821b82063c9e30b6a12ac20a897b0d2e10544f185bb09ca16d42a484ab15de170415e81eb0d3a00f433840918d861b1c01e820b141a19d4037c1d304421662020c41312f61a6201cc2330341006e01c815f05f2006c2868043013216ac02089e30b66151c155401b8072057c17c850d003501061b289e30b6a12ac20985c1059216b41c1823f047a0a8a00dc4ab01be010c4f185b30aea0d941c7811b069a00ec2dd85870b6a15240d3801b14760b842ec823f047a01040a3814f02a201bc2bb83e707e9010606f89e30b7a142425580410202031c04840398086057c04c82f90a1a00e44f185b30a8e06e442384ab01be278c2d98575071e0e441a685bd0a1216ec2c381a7003628ec31688ff046a2bbc2e08173004a097405f8358807309344f185b30a8e12ac24a8369143600e42d588fb15de0bcc2e040398956037c4f185b30a8e1254135836706d216f4284801b034a00e431688ff038e2bbc00e80918c3a00d201cc01b11fe12ac06f89e30b66151c24a826b034a16ec2c382e313f60a3c50d836706d216f428485b50a922bbc2e085af004a0d6426d85070199006e06f89e30b66151c0dc85bd0a1216ec2728587095610540d382e3007a082c2368a0d0e1e111c1158039034a04740ec81470a5a010408084f100360242021c0ed0796043c09087e70fd62b3425f85bb0b0e1fbc02187f2821f03b41e5810f024302641d9410f959a12fc2da80ed079616ec27285870b0604dc43c887f112629444488121049a065c44b810f136104de56684bf01da16cc2ba85bb0b0e04dc35186ab0d420d940b3c41514760b7c2248263023504de07683cb01f3037c03ac99d01d6281c03a8137130625ac07c89ae81db05fc07687eb0fd20d9417c8acd097e16ec27285870fde10541718a3b0fe6082c2368a0d0e1e) (q (ReplayFast.packedGroup 6 0x13042da8549001a02441e080390186121a048c00d0122027406080cb8d020ed4341409d8956024426085bf0ab616d429f800d07860ef404e40c7895613042d9854704760a2413480f50afd030e2098a33040627a2060c4ab098216fc2ad85b50a7e0e3204ec38d0f8d0246006803b00871a8c1da86a680770034011c3c3077a220a00dca5d04f21f52007c39913210036007839b001e169c01d8099001e003401184c50b7616fc272855b00820fac3ad8821007a2072006c00f0076006c0c7839500da0fdc033821b001900ee007803b098a16fc2ad804107d61a2c3f087b101922622020c485101500ee00784c50b6a09f401d85490b06083c2f340238fda0fac3f4400f808601040078022808701040078043095612fc2df855b013a02443748871076e24fa04ec6c50f1a241c57188f48123024414483eb0be20a6a048c76f0d362b8c430408190920fac430404380860104007818f095612fc2df855b0b6a15344c8842b04421a6c53d88608087010400784ab097e16fc2ad85b50a7e0a42020c00f02d500961f588a48047052c2b4871507da2182007c00f0132008c040801a801f008c00784ab003609f425f85bb09ca01040128081138603544c080430cda2b542358ad30799020608c84330e4a10c453a40258046003c00d81ad09ee0092021c0cb01861b1a020c4ab097e16d429f802300821a8c3db85010e2d01061f786f9150e27f2011c01b001e008c0208099018e12ac25f85bb09ca16d42a682dd00860fac04085a1050603ec2c2404184fa003c02089c3151a0f32020c041004612ac25f85b50a9a006c02183eb01221ed42d0874e808703041638a75075e0c9431e81e68083003c13e803b821e010a011c4ab097e16d400780230132031c2a4803708760fac3ba88a30e0220ca01bc7731116221c3808830806b0d6c3874023895612fc2da853f006a0fac01187ba806b00d425584bf0b6a152429f800f0ee60b1c3db8831046e093c380817312ca221a01ac27d095612fc2dd8587001e064c0d6810f095600d41f588a7013a228a01ac88b0346221a011c2510d4d003e011800f003600d401d83eb0dae00dc42e403b915e010404c88ab14ea0c941f3863d113900d6011800f0076278c2dd84e50b6a12ac2e08413006a02641f585c906f625ec040c85f007a1db201ac9e30b6a12ac2e0803508260fac1bd897b0f6900ee011800f095600ec04c83eb08262bb42e488a30eea11b41dc403b895612fc1f585b50a7e1eec55187748047008c1cb803b0132008c007857d013a1782037c27d00870f344e1403b8046179400740238076003c02180990046278c03785ba808700d413e802302aa05b44d4403593c616cc25580348077003c01d80410e360264455809d115d010625584bf0b6a14fc35482510f7900ee01d8719001d00ee020818f082612ac01d4041801e008c25584bf0b660fbc37c8035846e0c9a007c04113c616d42a685dd003600d404c8041001e010a012c3cd0e4a2684159863c801f12ac2e089e30b6a16ec27285870a9a0304012804d001e0b1a012c2f915de17040128081058d03063c5898d108d020601e8a750e1e1e1c1f282a48087221425584bf0b6a15242a68773106207542ce843107a9010601a80990082010c4f185bb00de1b0439486bf108901be08c80ed0865010e0208035013212ac44288870e2e12fc2da85bb0b06161c2728a4f008621dc007888a808716d42c18a3d149e00942dd84e5110e0be44458a750e1e0fa41524041806a063c02089e30b7e156c01186c111e205444e8829e8083063c2558885082600ee25f85b50b0615241a78a4e806f168414482cb0f4500d6255801b097e16d429f854d006a00dc2ee84ab097e16cc2a385b50a92153429f8583070e293c51e803b0e9626343d9403b954600ea01bc8850ee62a8c3db4035895612fc2df855b0b6a14fc00d8035006e07b425584bf0b66151c2da85490a9a14fc2c18387149e28f401186fb007700942d78413095608dc4fe8177157a286c15380a709ba136c29884e107a20f4c22e859d050608340ec40378f922a844fe8173017e0de43424035895612fc2da85490a7e160c44287b70d46104c5278a3d0a020af40b981ab0e2d008e25582188037008c00d839a804700d404c85cf003612fc2df855b006e008c3cc86d1112a247453381511219008e01b8035004602642e7801b097e16cc2ba85470b76139401d8041008619f403786b90dd227841ad86da80df00d428680228087037c28683cb00e9010604c87f11166046c16f850d10f900ee362806f111100de01a8023032e02642e7801b097e16fc2ad85b50a9a00dc44a842b10a500de00d80350132173c25f85b30a8e008c04084f7079603e40754023806a02642e7801b097e16fc2ad85b30a8e16d401b8081008200ec01180430796173c25f85b50b7e156c07c803b8a9a246c3cc891508222bec30488528047006c01a80990b9e12fc2da85b30a8e02041b280230dce1b8c208897b0d35008e00d80350132173c25f85b30a8e00dc04082f9008209342e784bf0b66151c0dc88690b9e12fc2d9857501be046c1b2838f069a00ec2da83ef0a8e06e42df855b0b7a14242dd84e50b06060c13288710bfe269455b847314ce089c4f08ad513e60b240ba8359028e0a6c13b80c10045010625f80410b69) (ReplayFast.packedGroup 6 0x23e2017c765033a1eaa014c5a5142a02b42c78083010a0d1200ec69f0dda19fc34786b10c521baa00cc0191161006e43a86ed116e20bc4908211128500660cd893a8007000c0f68403031e003408b801b12ca11f425984210b36101400e8257148a019c535832b028e09bc014806b005e055401882f915a20f241d18a07003100c60268361025d00760018403001a006c23e8405084212cc08b818f14d607240df820100d60b9c05880168037000c00d801d148a100c051401d803a006e0018403001a002e0c78067022e01b44c88159045e077c00580d100e629ac197801b0e75002e0058126803b000c201800d02fe007200cc9af12d626744bb80f3003100760018403001a05540208117031e07b412685cf00ae0f241d184c10b6a153402c81c5037e007401880d305ee0b5400b80af01660482018c25d048e03a401981650216074c0fb8030803b013407889b1135e26ec4b580f5003a28e404680750a32011202cc003080600341d183c9031e019c08b859913ba07740e580a3001a0804035804b04ba0b9c250824705420cbc02c82cd01d2022405081290622025a051c14b0019025e4dd8341136226744c189bf13aa274c0ae82070042028c04b8053068502661ff8b1080b30ccc23f84628083000c201800d031e29c2001c0030ac2000c0cb8a71001900c64a681150cb2196c4ef865c8057035c0b040058236016406b82ef002d000e0a4800305ca0262001c149048601040158003000a002405b402b826a00ac0a482430082057c12b8173034e00c42ef8ab70bb500c60a4802b0486010412b8187142e033c09f84b7074214cc018831d056e0ad424c80c5080201c4044835f0631057e0a4802b02be1c920d3c0d9160e0ec41d488a10092243a0afc13b030e257a09fc4b7052a06d41384135808204d40be81490056061c0ca872502770e841d1807107f20db402382ac826b257c0a4404983aa14e2015c1490486010412b802b097606dc04c82710842199c501402b8092052412180410056095c0b9817d018604d42468afa826b12fc57785b50b0628a449683e7120501260a484b7048601040158257030e285c06880cf00920504047c13b057218f2021c0470085012612b8079011d00ae0a48243008212dc01581b71562026423e8271027e108422c8393009100ae3928149008200ac1fc855507ba0a62015c02b0952129c248402b8292010425f85b50b0600ac09a815e80570e5c1218433145200ac12d418b857a0d5c4f84037806e22220a4c041001a05240bec07902f905fe365872482eb0a0c0c589de82a3129c25585d281bb12cc23e817e808309ec0068041090e030c31985e707b6074c0ba84e900ef0fac42e404184f6003402080230a8a110c4a983a30956089c51886cb039e0a2420484531085010613d800d01ba01dc2a984ab13c616d42df855b03420104274856903a605441ed89288343218c1f5884a81bb003426285b50b7e156c06e814d008212ac56686cb072901062a681a7110601041f2823b11020cc41ed859b03a6221c1428411020606842d641a787d60f9c3f6889b0d960cc4447859b06ca228c208897a829b20cc1f5883081bb13142df855b0b7613942da8535001a069c06e84ab035103761ca833107b6074c0a680dd00810536113814d13c106a6274828903a628c41ed8584834f069c348852b0ed1069e1f584530eda0cc41ed822713c2074c0a6c357144207ca0a4c725001a1b2c198859b0b9e17542e885a702320a240a4814c834b130c1ec41a3880e24a20a4c2cb02921c1c2f783e9146220643658aca82930b2c255857f1462052437b414d946219e4337814d0ca906861b185c6833b1dc433f82110f39066e372882b10da084448c418b83a6040c4bc416d862a05b20c1c7a907d61e3a0bfc42108ca27ac228416d862e0cfa0b0c161002d040643681d50f5d03fe48480ff1099028625181008037005400982b1059a05b40c7801b014226420bec533084e0586369816082eb211444284e9100903360e880cd039905b6234811d08c505ae33a83eb0cf1059e13786d302cb12841378161865e11a20afc39715de1cb20a7c9331215052e0158724828f097c0c5819b04b104be1e6812e8273260c114896a825f04bc09c8309060a259a09cc9630616272209bc06506c104ce40683eb104504be4e589d5060e25aa090c5c70e4901d603a896a823b08740f1411b88ca119c02d80d6821f043c4ae407580ea260a078c9cb12d609cc18382f513a901d6078807481a7004c00480d2821f26dc17e89b88203128415d40ff83aa1e4207dc41508da12b411d836505be162a07cc93f07d6241a07ac02f1326004c06940ed951e14ec46140eb9322056410a8b1c808718f41eb832d0212005a011c0230085037e3ab80dd87d61d6a06ac7a707d61e3203fc36d096a01fa063c3ef0ded015602c805503fd01ee03d8a9881872afc473892281830fb446c409d8e960fac3a74091825e1f0c1d587c6806701ac16a803280771ecc1f587b480730fac3db400d807200ec00686c5076a1b6a01dc00d07860ef447a80398072110c0064039807600e40068091095613042da854d0d9a26344ac40918076010c006403b801a0ef41e1803b018e210a01cc091007200342ca865e812300341e183bd0072220c1de83c30e4e1afc42140398956))) (q (q (ReplayFast.packedGroup 6 0x130450287870bd617a42da80a70a92000426a84d70abe11841b584f30a420be41df81af070e01841e382f1021e009c4ba40358b0a004400f82390052005c19b80d50826124c0bb817b0c7a19dc26289890b6a16cc2c1854d149e013c15e8383067a0ce42f4878300ca12a42b68363014e0a9c018855f05f20d82014c183092605dc0bd80110b0a007c11c8aa5094e104452985bb0b6628142b682bd06f60a9c27280a70f0e17ac2f4855f006a0be401480d480cf037c0ba800c80ab2c543c8405382120dd42e3404b817a048a00ec4530845005e3d283eb0f150046008801d0b45004e20e819901b500462e885a302321c9402583970d2a12dc0088013087210dc16c804500d1004e20d84190e5a283421940118d2a168c08c87250442089c00b8011035a064c0fc872d002610ca025c5d102aa014c1108725009618f41e483a301c6132c14b810c8097168c00185791526005c2498173040201ac0fc81d300ce0464392832506621cb4105859d0866164c0db85b70396131402583a1150a0e8a029c5a3000615e45498017092605cc02a817702321c9403c8433036e0b943968053064a0ca403e846b0912167c22e407d897601f41e6844f079101f603e84d30a0a0a1c1d1897080fb0ffc1fc8231074626fa029c5a30e4a18f403e83c9074612a44e98a6f12e226ec4d784fd00a60d2c04a812d0426137a03ec07d07d60fbc399407d81821c8a03cc725094e28340e78a5303161cb2004c053001101d632b806d03260634054407380e602fc2a5853d0a7e284c2ab80e50a0501ce0368a2b024a051414e4019896e134c09384670032048a037c93d07d6241201cc0390f7501a60c4832080c7124c1a4405f86621cec02f401183b60b4420d819f0021017e20d851f066200ca00dc41b0035016620d866080af106420e841e8093106c52f404780f6089c2c2404585a20b641254041857a2932017caad1211005e00b80c70f0d00a65268041026e27c200dc33106a5005e1f586f2800b000c00e800500da09f40068017066229343ea804700de0c4c4e14017802e0014006801b0091005e037827d001a005c21089c3145a0f2200bc00504fa003400e801702e600a200bc06d02b2077c4e1816d01990016022800d066200bc26285b50a9a1b2c2cd8005002e104422a4005800a124a023c01d001a006c26080490d96011a00dc4ab02a2006c1cf4049898200741ca87c50b7e156c2da853f071a0bfc1c08a98808f16fc2ad85b50a7e2264048838d073d00a655b849308a9005e2da80290b9e00ec00b804707d60dec4bd87b0808f16fc2ad85bb09ca1edc3e78af90f8d001654987df001a116c00e8113085a011c1f586bb000a1db2023c00d0ed205d405c40458b0a2a4c3e24041810e0cac0b7832b06a20ce2018c3fd163500be3668a930057032c1de83c30f8d00a65298454803f1db41f58768803b169c006801d0e49001625584c10b66151c2da854d05fe0a2413389df000a15fc271816301de024c29785150255007625584c10b6a15342e881750ba9006e5448626802b109400a4019827a044200bc7470e921d443a6874b047610441d3898e802b09240b8401383a6082a008c33114be19840ef8017063e0f842e280bb0999002e14a821e80130aa42ac89a6800b12ac11d83e28007000c0028011008e006c121827b036e2ac41b780e1016d0016001801107f2006c02b84b906460bb405a40038016000c121801b036e07a2001c01b09660044005805700f214cc00a801300120dcc001818f000a03aa001c0030039001623e80048023000c477400b8036000c13d84b300ae290c00c809b00f200c4014818f00da26440ac800b01d602a411081bf03a6007c24f8011002a06cc228841306aa0ddc175846b0992131c118845f020e050c2cb81450ab60fac14f88a88053000c13d801d8062006c521801901ba007c00e841307d6208c4888865115212c4024401f90e61bac45a891f105a08444a0401b8006007c00d8029048615844af8187011e23ba014c0570036007c0018041005603440148257048a00ba014c4b5005223bc1eb83f900fe047c05a80590645010602b801b0006061c0ca802f808623ba015c01b00ae000c12e824511de010c10d83f915ce02d40318156803f006c00186cb11dd006e02b824d0056006c0f6818f00da264405581c5037e0f241d189bb136225ac4bb8a39003e022c27c805e803700ac001801b0ac2257c0b9802f00ae006c50b80d112be061c13d813b028100be017889f029e0f9c497885b0f4224c411381f08037000c015801b0082007402283eb127a244443288a910461044257804983720d9411d82ae808b2134406888d0f22242c07f86228037000c015850d003600c41f5893d12222194411894101f6235a020c8b10082153c022402f909a0124446402b80ae002c0be827b00ae01e4001817d0792006c1d1802f01360c6c03480d1019e00ac06b801511de0cc41ed8a5f03c211fc26383df020e047c0448a4d06760d7c4c94031911a00c43644069800601a412e81c3038204e44df82270d6101a6251849d0942091c0b3835300d20cc403e4059861a0c3a024c7911202242c0248908805f00bc3bc40578006168a022c949129625144b9810112910106415894910da26343d7403388d2118c2408a3680632034471884d0422) (ReplayFast.packedGroup 6 0x54a001c00904c2000c061800511dd000e004807b003a0a2400081ed0346011c14d8557000614fc3e2803f1431002e113828909d605d2004c009072a0044099800d000a014c2f3869500250026004800b002a005c0378a8d0832015c34a83710025005e4728001155e005400b817302a629c41c4802e802f23945578001002228642a1853f0a6e1634272855702a6089c4ed870115aa299c14d81f503a6005c0174015800200540058af511ca05e407e8a28802f01742358145050e006200ac00b15ea01bc472800104722b7c4778337005d002600080151526005c26084c5094e0e8c00480c3034a2a3403840098012158a00bc001002a2a4c2da85bb0a7e1534272801b003e0f3c0108017029a07540114021879e004400081ed08b6044c0d08589047228642a581d508f60a040b980bf020604c40528287097a2b741eb810501da0f1c287852314da00844f6851b1365008625b83bb09a5005e008800108b616fc2ad85bb09ca005454984b7007a005c56a8af903aa1a1c2358ac910bd007e00081ed00f6030c0d18047141a2b544fb81a4803716fc2ad85bb09ca16d429a8001002a2a4c25b81ed0022006c03d80c303462b1c34a804715aa2784533841b053611ac1ab8145050e119453584d31196074c12585b9094a0174025401b8b6a15340008015152612dc0f68011079e007c01180170342162407c80210b62140c19880530d96006c4f58103050e0f7c24d83ff01cd008e2dd84e50b6a153429f801102260534214854b0b62140c09880a5020a14442a8829304260824244401f800207b42dd84e50b6a152429f8a9303a6008400f814d0c6628640b981ef12ca12242358049004a00da010c58900b203e200fc1d300a216fc2ad85bb09ca16d429f80010022044c113802915aa2784533829b07b6084c04a8347025a020432088f5124a125a00ac003096e000400887c5007200543e686cb085e0244262801703a60f6a00ac003002200043e2803b007212dc0ea842f044e283422a8017002a131200bc2270b6a16ec2df853509ca156c2dc8ad513c2299c14d805d08d60d5c0a2828702462994269401580120242007c077108900261d08a8500e100060008011001e0fac00a8aaf002e203400187d10012213200bc015001e0fac00080030c622abc477801100da005a00ac00f0002000c016801100da005400f8173092600ac26289e70081007e01683eb002a00444c88221003e10a401184c514de16d41ab858314ba1f5415e8331149e222200fc011132208841f5802700421f3c2a28011006a068200ac01100f61f140d18493066a00a2007c001005a003c557801f128223e4008800311ca1f4411c8a4702e6005406486de803f23e4477802d002201b452688e5057a007c2c080030d960cdc3e8891100de08e407b401f91de269419b806e801f0004007883300f6220c016801100da000c3dd801f114a00c41c1837f131100c62eb8a4f0702271a00fca4d066e0af452988a2801f0004016800f0bfa0074008806d000606843da849302e62644110801f0462041c10d844d024a03640a280bf0bf5007e00e801107ee0ca406c8a970fa9003e000802d002201b4001800f0f8a124c0b9801e801f00040018011005a003c1818099006201140218173156e1f6419b802b00c5010e01880990606010a022c49302e6010e1188990801f0004016801106da003c1d18034801f0db41b1801100da02443ee87c7098a16d42dd85bf0b0613942ad804102e6003c2738378808310d40208062805b004403a863315ea00b442e804300061f5a021c01100ea121c01ac239098a26241c58a8a805b0fac008807515ea18cc0168035098a16fc2ad8379108a02fc4c480030f9100d62438af4805b004403a83eb15ea05cc00187c9090e01d45458239108900a60108027881a1024277402194de102c2d440178fa2239400b801f82b200540e980bf06f2049454d8556802f08e40368173030a064450c831f0a7a02640188a13046207f40e982850206049401680bf096e01cc143844d07ae051453b8541044207f40b4831f037a0f84196824a802b152c29e8a13047205644c881d304420a142a08103028a1132005c0030fa100261448072800300044fc80550006027400f800905a6292c00b84a7098216d429f846f1431002602a87df0b0a007c13a84c50b6a15340338585002201543ef800113f2000c04e801f047209d4545817312ca005c26285bb0b0e16d42a4854d0b66262401083cf022612dc0c18695001210f416c80450642056c0d8818103a6145c14082850a160a342254009894e161400f83cf081e106c2b680d506fa029c10582d708da17a40eb80090889000602a8003013a16140148017066e035400584c50b6a160c0008a4e80170e8413a8a850ced000602a8003013a00d41928585003e08e40148017066e03542098005036e124c0bb817b04c2000400586cd02d613144c480c90b6a15242d6845d095211ac22787828017000c04e8055000a0984249817b02ee00442c2801f047200a400b81b7066e0354209803500020af4194805b064a060c0b9842d04ea01342628989058a16d405f87870a9216b41ad845d08c212a4537846b03a61e0c110800b002a086c0448043013e2b9a000c2bd0b0a0cb419483250022007c11c8055079e044c247837b054e)) (q (ReplayFast.packedGroup 2 0x241308003001a054a000c00300020024130800d11c90006004826100060034557800100060024130800d044e14740ea802e800700040f6801100060cc4002841b0066017c16985130092001c08e40058006002413080010026003c0058633000a2aba007c00904c2003c00288e4802700241308589000a) (ReplayFast.packedGroup 0 0x2)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15486 : (runProg 6 (evenMask 217) (s15486,get4 s15486 0) p15486).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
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
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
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
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4021 := (m.poolC true [11, 47] [2] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4357 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4657 := (m.poolC true [47, 52] [2] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h52 h64 h76 h84 h93 h102 h106 h116 h127 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u38 := (R u102 Z1924 102)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u94 := (R u128 (R u126 Z3203 126) 128)
  have u63 := (R u127 Z3211 127)
  have u124 := (R u128 (R u127 (R u126 Z3291 126) 127) 128)
  have u120 := (R u128 (R u127 (R u126 Z3292 126) 127) 128)
  have u112 := (R u128 (R u127 (R u126 Z3293 126) 127) 128)
  have u96 := (R u128 (R u127 (R u126 Z3294 126) 127) 128)
  have good : Claims4 f s15486 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z5465 u106 106),(R u1 Z18 1),(R u1 Z18 1)⟩,(R (R Z1128 u94 94) u118 118),(R u127 Z2444 127),(R (R Z4414 u93 93) u124 124)⟩,⟨⟨(R u71 Z329 71),(R (R Z5609 u96 96) u106 106),(R u71 Z329 71),(R u71 Z329 71)⟩,(R (R Z1469 u30 30) u61 61),(R u127 Z2866 127),(R (R Z4789 u76 76) u106 106)⟩,⟨⟨(R Z571 u28 28),(R (R Z5777 u106 106) u124 124),(R Z571 u28 28),(R Z571 u28 28)⟩,Z1825,Z3388,(R Z4949 u120 120)⟩,⟨⟨(R Z887 u20 20),(R (R (R Z7135 u28 28) u52 52) u116 116),(R Z887 u20 20),(R Z887 u20 20)⟩,(R u46 Z2149 46),Z3775,(R Z5256 u124 124)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5491 u112 112) u120 120),(R u1 Z43 1),(R u1 Z43 1)⟩,Z1182,(R u121 Z2544 121),(R Z4566 u106 106)⟩,⟨⟨(R u71 Z370 71),(R (R Z5632 u96 96) u112 112),(R u71 Z370 71),(R u71 Z370 71)⟩,Z1659,(R u121 Z2962 121),(R (R Z4826 u76 76) u96 96)⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R (R Z5814 u120 120) u124 124),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,(R Z1869 u116 116),Z3500,(R Z4995 u112 112)⟩,⟨⟨Z910,Z7303,Z910,Z910⟩,Z2242,Z3827,(R Z5290 u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z5543 u93 93) u106 106),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u57 Z1254 57),Z2613,(R Z4657 u112 112)⟩,⟨⟨Z444,(R Z5667 u106 106),Z444,Z444⟩,Z1715,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R Z4862 u76 76) u106 106)⟩,⟨⟨(R u71 Z749 71),(R (R Z5848 u112 112) u124 124),(R u71 Z749 71),(R u71 Z749 71)⟩,Z1977,Z3566,(R Z5038 u112 112)⟩,⟨⟨(R u84 Z1007 84),(R (R (R Z7752 u28 28) u52 52) u116 116),(R u84 Z1007 84),(R u84 Z1007 84)⟩,Z2260,Z3866,(R Z5356 u112 112)⟩⟩,⟨⟨⟨(R Z272 u38 38),(R (R Z5568 u93 93) u112 112),(R Z272 u38 38),(R Z272 u38 38)⟩,Z1341,(R (R Z2744 u54 54) u61 61),(R (R Z4744 u76 76) u112 112)⟩,⟨⟨Z535,(R (R Z5758 u106 106) u120 120),Z535,Z535⟩,Z1779,Z3327,(R Z4889 u76 76)⟩,⟨⟨(R u1 Z819 1),(R Z6844 u28 28),(R u1 Z819 1),(R u1 Z819 1)⟩,(R (R Z2081 u112 112) u120 120),Z3635,Z5218⟩,⟨Z1062,(R (R Z2346 u110 110) u125 125),(R Z4034 u76 76),(R (R Z5424 u93 93) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5469 u106 106),(R u65 Z23 65),(R u65 Z23 65)⟩,(R u7 Z1137 7),(R u46 Z2465 46),(R Z4474 u106 106)⟩,⟨⟨(R u71 Z333 71),(R (R Z5613 u96 96) u106 106),(R u71 Z333 71),(R u71 Z333 71)⟩,Z1554,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R Z4803 u76 76) u106 106)⟩,⟨⟨Z632,(R (R Z5784 u106 106) u124 124),Z632,Z632⟩,Z1833,Z3437,Z4960⟩,⟨⟨(R u84 Z894 84),(R (R Z7200 u52 52) u116 116),(R u84 Z894 84),(R u84 Z894 84)⟩,Z2198,Z3783,(R Z5271 u106 106)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5496 u120 120),(R u65 Z63 65),(R u65 Z63 65)⟩,Z1198,(R u121 Z2551 121),(R Z4572 u106 106)⟩,⟨⟨(R u1 Z398 1),(R (R (R Z5636 u96 96) u112 112) u124 124),(R u1 Z398 1),(R u1 Z398 1)⟩,(R u1 Z1672 1),(R u57 Z3021 57),(R (R Z4832 u76 76) u96 96)⟩,⟨⟨Z705,(R (R Z5820 u112 112) u120 120),Z705,Z705⟩,(R u102 Z1899 102),Z3506,(R Z5015 u106 106)⟩,⟨⟨(R Z938 u20 20),(R (R (R Z7451 u28 28) u52 52) u116 116),(R Z938 u20 20),(R Z938 u20 20)⟩,Z2246,Z3832,(R (R Z5295 u112 112) u120 120)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z5547 u93 93) u106 106),(R Z164 u20 20),(R Z164 u20 20)⟩,(R u121 Z1276 121),(R Z2637 u52 52),(R Z4683 u120 120)⟩,⟨⟨Z456,Z5676,Z456,Z456⟩,Z1732,(R u128 (R u127 Z3246 127) 128),(R (R (R Z4866 u76 76) u106 106) u124 124)⟩,⟨⟨Z770,(R Z5858 u124 124),Z770,Z770⟩,(R u7 Z1990 7),Z3579,(R Z5194 u93 93)⟩,⟨⟨(R (R u84 Z1018 84) u116 116),(R (R Z7810 u52 52) u116 116),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,(R (R (R (R Z2291 u76 76) u106 106) u112 112) u124 124),(R Z3967 u124 124),(R Z5376 u106 106)⟩⟩,⟨⟨⟨(R u102 Z291 102),(R Z5573 u93 93),(R u102 Z291 102),(R u102 Z291 102)⟩,(R Z1364 u28 28),(R (R Z2770 u118 118) u125 125),(R (R Z4748 u76 76) u120 120)⟩,⟨⟨(R Z543 u76 76),(R Z5763 u106 106),(R Z543 u76 76),(R Z543 u76 76)⟩,Z1794,Z3339,(R (R Z4898 u76 76) u120 120)⟩,⟨⟨(R u65 Z843 65),Z6878,(R u65 Z843 65),(R u65 Z843 65)⟩,(R u57 Z2099 57),Z3670,(R (R Z5225 u93 93) u106 106)⟩,⟨(R Z1074 u93 93),(R u62 (R u46 Z2358 46) 62),(R Z4213 u106 106),(R (R Z5433 u96 96) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5475,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u7 Z1148 7),(R u57 Z2509 57),(R Z4487 u112 112)⟩,⟨⟨(R u7 Z341 7),(R Z5619 u96 96),(R u7 Z341 7),(R u7 Z341 7)⟩,Z1559,(R u57 Z2941 57),(R (R (R Z4816 u76 76) u93 93) u106 106)⟩,⟨⟨(R Z651 u93 93),(R (R Z5800 u112 112) u124 124),(R Z651 u93 93),(R Z651 u93 93)⟩,Z1851,Z3447,(R Z4970 u93 93)⟩,⟨⟨(R u84 Z902 84),Z7244,(R u84 Z902 84),(R u84 Z902 84)⟩,Z2213,Z3803,(R (R Z5275 u106 106) u124 124)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z5511 u93 93) u96 96) u106 106),(R u65 Z71 65),(R u65 Z71 65)⟩,(R u84 Z1220 84),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R Z4584 u106 106) u124 124)⟩,⟨⟨(R u65 Z421 65),(R (R Z5641 u96 96) u124 124),(R u65 Z421 65),(R u65 Z421 65)⟩,(R u65 Z1695 65),(R u57 Z3034 57),(R (R (R Z4836 u76 76) u96 96) u124 124)⟩,⟨⟨(R u7 Z719 7),(R Z5833 u124 124),(R u7 Z719 7),(R u7 Z719 7)⟩,(R u102 Z1905 102),Z3524,(R (R Z5019 u106 106) u124 124)⟩,⟨⟨(R u84 Z945 84),(R (R Z7562 u52 52) u116 116),(R u84 Z945 84),(R u84 Z945 84)⟩,Z2252,Z3854,(R Z5320 u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5554 u93 93),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z2661 u116 116),(R Z4711 u120 120)⟩,⟨⟨Z483,(R Z5688 u112 112),Z483,Z483⟩,(R u102 Z1744 102),(R u127 Z3257 127),(R Z4872 u76 76)⟩,⟨⟨Z777,(R Z6754 u28 28),Z777,Z777⟩,(R u71 Z2013 71),Z3611,Z5203⟩,⟨⟨(R (R u84 Z1022 84) u116 116),(R (R Z7830 u52 52) u116 116),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,(R u46 Z2300 46),(R (R Z4021 u76 76) u112 112),(R (R Z5380 u106 106) u124 124)⟩⟩,⟨⟨⟨(R u71 Z318 71),(R (R Z5581 u93 93) u120 120),(R u71 Z318 71),(R u71 Z318 71)⟩,Z1389,Z2829,(R (R Z4770 u76 76) u93 93)⟩,⟨⟨Z548,(R (R Z5768 u106 106) u112 112),Z548,Z548⟩,Z1813,Z3353,Z4922⟩,⟨⟨Z859,Z6928,Z859,Z859⟩,(R u121 Z2125 121),Z3708,(R (R Z5233 u93 93) u124 124)⟩,⟨(R (R Z1098 u30 30) u54 54),(R u46 (R Z2370 u38 38) 46),(R Z4306 u124 124),(R Z5439 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z5481 u112 112),(R u1 Z36 1),(R u1 Z36 1)⟩,(R u71 Z1167 71),(R u121 Z2535 121),(R Z4506 u124 124)⟩,⟨⟨(R u71 Z361 71),(R (R Z5623 u96 96) u124 124),(R u71 Z361 71),(R u71 Z361 71)⟩,Z1614,(R u121 Z2955 121),(R (R Z4821 u76 76) u93 93)⟩,⟨⟨(R u46 Z656 46),(R Z5805 u124 124),(R u46 Z656 46),(R u46 Z656 46)⟩,(R Z1865 u116 116),Z3489,(R (R Z4984 u96 96) u112 112)⟩,⟨⟨(R u84 Z906 84),Z7279,(R u84 Z906 84),(R u84 Z906 84)⟩,Z2238,Z3823,Z5281⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z5525 u93 93) u112 112),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u57 Z1242 57),(R (R (R Z2608 u116 116) u118 118) u122 122),(R Z4610 u120 120)⟩,⟨⟨(R u65 Z428 65),(R Z5663 u106 106),(R u65 Z428 65),(R u65 Z428 65)⟩,(R u65 Z1704 65),(R u121 Z3058 121),(R Z4845 u76 76)⟩,⟨⟨(R u71 Z740 71),(R (R Z5840 u112 112) u120 120),(R u71 Z740 71),(R u71 Z740 71)⟩,(R (R (R u102 Z1971 102) u110 110) u118 118),Z3534,(R Z5026 u120 120)⟩,⟨⟨Z958,Z7614,Z958,Z958⟩,Z2256,Z3861,(R Z5343 u96 96)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z5560 u93 93),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,(R (R Z1337 u94 94) u122 122),Z2665,(R Z4736 u76 76)⟩,⟨⟨(R (R Z492 u76 76) u106 106),(R (R Z5754 u106 106) u112 112),(R (R Z492 u76 76) u106 106),(R (R Z492 u76 76) u106 106)⟩,(R u102 Z1757 102),Z3321,(R (R Z4884 u76 76) u112 112)⟩,⟨⟨(R (R (R Z810 u76 76) u96 96) u112 112),Z6789,(R (R (R Z810 u76 76) u96 96) u112 112),(R (R (R Z810 u76 76) u96 96) u112 112)⟩,Z2036,Z3616,Z5213⟩,⟨⟨Z1044,(R (R Z7851 u52 52) u116 116),Z1044,Z1044⟩,Z2336,(R Z4026 u76 76),(R Z5398 u112 112)⟩⟩,⟨⟨⟨(R u71 Z324 71),(R Z5589 u96 96),(R u71 Z324 71),(R u71 Z324 71)⟩,Z1393,(R Z2850 u63 63),(R (R Z4777 u76 76) u112 112)⟩,⟨⟨Z557,(R (R (R Z5772 u106 106) u112 112) u124 124),Z557,Z557⟩,Z1818,Z3378,(R Z4939 u96 96)⟩,⟨⟨Z882,Z7049,Z882,Z882⟩,(R u46 Z2137 46),Z3750,(R (R Z5245 u96 96) u124 124)⟩,⟨(R (R Z1124 u94 94) u118 118),(R u127 Z2439 127),(R Z4362 u124 124),Z5449⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5466 u106 106) u112 112),(R u65 Z20 65),(R u65 Z20 65)⟩,Z1129,(R u127 Z2446 127),(R (R Z4429 u96 96) u106 106)⟩,⟨⟨(R u71 Z330 71),(R (R (R Z5610 u96 96) u106 106) u112 112),(R u71 Z330 71),(R u71 Z330 71)⟩,(R (R Z1470 u30 30) u61 61),(R u127 Z2869 127),(R (R Z4792 u76 76) u112 112)⟩,⟨⟨Z599,(R Z5779 u106 106),Z599,Z599⟩,Z1827,Z3390,(R Z4956 u106 106)⟩,⟨⟨(R Z888 u20 20),(R (R Z7168 u52 52) u116 116),(R Z888 u20 20),(R Z888 u20 20)⟩,(R u46 Z2154 46),Z3776,(R Z5268 u106 106)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5492 u112 112) u124 124),(R u1 Z44 1),(R u1 Z44 1)⟩,Z1191,(R u121 Z2547 121),(R Z4568 u106 106)⟩,⟨⟨(R u1 Z389 1),(R (R Z5633 u96 96) u112 112),(R u1 Z389 1),(R u1 Z389 1)⟩,(R u1 Z1663 1),(R u121 Z2963 121),(R (R (R Z4828 u76 76) u96 96) u106 106)⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R Z5817 u112 112),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,(R Z1870 u116 116),Z3501,(R Z5012 u106 106)⟩,⟨⟨Z917,(R (R Z7393 u52 52) u116 116),Z917,Z917⟩,Z2243,Z3828,(R Z5292 u112 112)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R Z5544 u93 93) u106 106) u112 112),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u121 Z1265 121),Z2632,(R (R Z4662 u112 112) u120 120)⟩,⟨⟨Z452,(R (R Z5669 u106 106) u120 120),Z452,Z452⟩,Z1720,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R Z4863 u76 76) u106 106)⟩,⟨⟨Z754,(R (R (R Z5850 u112 112) u120 120) u124 124),Z754,Z754⟩,(R u7 Z1981 7),Z3568,(R (R Z5039 u112 112) u120 120)⟩,⟨⟨(R u84 Z1010 84),(R (R (R Z7764 u28 28) u52 52) u116 116),(R u84 Z1010 84),(R u84 Z1010 84)⟩,Z2261,Z3868,(R Z5373 u106 106)⟩⟩,⟨⟨⟨(R u102 Z286 102),(R (R (R Z5569 u93 93) u112 112) u120 120),(R u102 Z286 102),(R u102 Z286 102)⟩,Z1355,(R (R Z2766 u118 118) u125 125),(R Z4745 u76 76)⟩,⟨⟨Z538,(R (R Z5759 u106 106) u124 124),Z538,Z538⟩,Z1782,Z3333,(R Z4890 u76 76)⟩,⟨⟨(R u1 Z823 1),(R (R Z6861 u52 52) u116 116),(R u1 Z823 1),(R u1 Z823 1)⟩,Z2083,Z3649,(R Z5219 u120 120)⟩,⟨(R Z1070 u93 93),(R Z2347 u125 125),(R (R Z4038 u76 76) u120 120),(R Z5427 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5470 u106 106) u120 120),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u7 Z1141 7),(R u46 Z2467 46),Z4478⟩,⟨⟨(R u7 Z335 7),(R (R (R Z5614 u96 96) u106 106) u120 120),(R u7 Z335 7),(R u7 Z335 7)⟩,Z1555,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R Z4806 u76 76) u112 112)⟩,⟨⟨(R Z646 u93 93),(R (R (R Z5786 u106 106) u120 120) u124 124),(R Z646 u93 93),(R Z646 u93 93)⟩,Z1836,Z3441,Z4961⟩,⟨⟨Z895,Z7211,Z895,Z895⟩,Z2207,Z3786,(R Z5272 u106 106)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5497 u124 124),(R u65 Z66 65),(R u65 Z66 65)⟩,Z1202,Z2556,(R (R Z4578 u106 106) u120 120)⟩,⟨⟨(R u1 Z405 1),(R Z5638 u96 96),(R u1 Z405 1),(R u1 Z405 1)⟩,(R u65 Z1689 65),(R u57 Z3022 57),(R (R Z4833 u76 76) u96 96)⟩,⟨⟨(R u7 Z710 7),(R (R Z5821 u112 112) u124 124),(R u7 Z710 7),(R u7 Z710 7)⟩,(R u102 Z1900 102),Z3519,(R Z5016 u106 106)⟩,⟨⟨(R Z940 u20 20),Z7470,(R Z940 u20 20),(R Z940 u20 20)⟩,Z2248,Z3833,(R (R Z5296 u112 112) u124 124)⟩⟩,⟨⟨⟨(R Z189 u76 76),(R (R (R Z5548 u93 93) u106 106) u120 120),(R Z189 u76 76),(R Z189 u76 76)⟩,(R u121 Z1277 121),Z2651,(R Z4686 u124 124)⟩,⟨⟨Z459,(R Z5678 u124 124),Z459,Z459⟩,(R Z1734 u38 38),(R u128 (R u127 Z3247 127) 128),(R (R Z4869 u76 76) u112 112)⟩,⟨⟨Z771,(R (R Z5860 u120 120) u124 124),Z771,Z771⟩,(R u7 Z1993 7),Z3589,(R Z5198 u106 106)⟩,⟨⟨(R (R u84 Z1019 84) u116 116),(R (R Z7813 u52 52) u116 116),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,(R (R (R Z2292 u76 76) u106 106) u124 124),(R Z4002 u76 76),(R Z5377 u106 106)⟩⟩,⟨⟨⟨(R u102 Z292 102),(R (R Z5574 u93 93) u120 120),(R u102 Z292 102),(R u102 Z292 102)⟩,(R Z1365 u28 28),Z2825,(R (R Z4749 u76 76) u124 124)⟩,⟨⟨(R Z544 u76 76),(R Z5764 u106 106),(R Z544 u76 76),(R Z544 u76 76)⟩,Z1797,Z3341,(R (R Z4899 u76 76) u124 124)⟩,⟨⟨(R u65 Z849 65),(R (R Z6879 u52 52) u116 116),(R u65 Z849 65),(R u65 Z849 65)⟩,Z2105,Z3696,(R Z5226 u93 93)⟩,⟨(R Z1075 u93 93),(R u62 (R u46 Z2360 46) 62),(R Z4215 u106 106),(R Z5434 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z5476,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u7 Z1149 7),(R u57 Z2512 57),Z4490⟩,⟨⟨(R u7 Z342 7),(R Z5620 u96 96),(R u7 Z342 7),(R u7 Z342 7)⟩,(R Z1578 u63 63),(R u57 Z2946 57),(R (R Z4817 u76 76) u93 93)⟩,⟨⟨Z652,Z5802,Z652,Z652⟩,Z1855,Z3469,(R (R Z4972 u93 93) u112 112)⟩,⟨⟨(R u84 Z903 84),(R Z7253 u28 28),(R u84 Z903 84),(R u84 Z903 84)⟩,Z2230,Z3805,(R Z5278 u112 112)⟩⟩,⟨⟨⟨Z87,(R (R (R Z5514 u93 93) u96 96) u112 112),Z87,Z87⟩,(R (R Z1232 u96 96) u120 120),(R (R Z2585 u54 54) u58 58),(R Z4594 u112 112)⟩,⟨⟨(R u65 Z422 65),(R Z5643 u96 96),(R u65 Z422 65),(R u65 Z422 65)⟩,(R u65 Z1698 65),(R u127 (R u121 Z3055 121) 127),(R (R Z4839 u76 76) u106 106)⟩,⟨⟨(R u7 Z723 7),(R (R Z5835 u120 120) u124 124),(R u7 Z723 7),(R u7 Z723 7)⟩,Z1909,Z3527,(R Z5022 u112 112)⟩,⟨⟨(R u84 Z947 84),Z7574,(R u84 Z947 84),(R u84 Z947 84)⟩,Z2253,Z3858,(R (R Z5330 u93 93) u106 106)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5555 u93 93),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,Z1317,(R Z2662 u116 116),(R (R Z4722 u120 120) u124 124)⟩,⟨⟨(R (R Z488 u76 76) u106 106),(R Z5689 u112 112),(R (R Z488 u76 76) u106 106),(R (R Z488 u76 76) u106 106)⟩,(R u102 Z1750 102),(R u127 (R Z3263 u125 125) 127),(R (R Z4874 u76 76) u124 124)⟩,⟨⟨Z780,Z6760,Z780,Z780⟩,(R u71 Z2016 71),Z3613,(R Z5208 u93 93)⟩,⟨⟨Z1023,(R (R Z7838 u52 52) u116 116),Z1023,Z1023⟩,(R u46 Z2302 46),(R (R Z4022 u76 76) u112 112),(R Z5383 u112 112)⟩⟩,⟨⟨⟨(R u71 Z319 71),(R (R Z5582 u93 93) u124 124),(R u71 Z319 71),(R u71 Z319 71)⟩,Z1390,Z2832,(R Z4772 u76 76)⟩,⟨⟨Z551,(R (R Z5769 u106 106) u112 112),Z551,Z551⟩,Z1814,Z3372,(R Z4927 u106 106)⟩,⟨⟨Z864,Z6942,Z864,Z864⟩,(R u121 Z2126 121),Z3713,(R (R Z5237 u96 96) u106 106)⟩,⟨(R (R Z1100 u30 30) u54 54),Z2401,Z4334,(R (R Z5440 u96 96) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z5488 u112 112),(R u1 Z37 1),(R u1 Z37 1)⟩,(R u71 Z1169 71),(R u121 Z2538 121),(R Z4554 u106 106)⟩,⟨⟨(R u71 Z362 71),(R (R Z5625 u96 96) u112 112),(R u71 Z362 71),(R u71 Z362 71)⟩,(R (R (R Z1628 u28 28) u30 30) u64 64),(R u121 Z2956 121),(R (R Z4822 u76 76) u93 93)⟩,⟨⟨Z657,Z5807,Z657,Z657⟩,Z1866,Z3491,(R Z4985 u96 96)⟩,⟨⟨Z907,Z7287,Z907,Z907⟩,Z2239,Z3824,(R Z5282 u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5527 u93 93),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u57 Z1248 57),(R (R Z2610 u116 116) u122 122),(R Z4614 u124 124)⟩,⟨⟨(R u65 Z430 65),(R Z5664 u106 106),(R u65 Z430 65),(R u65 Z430 65)⟩,Z1706,(R u121 Z3059 121),(R (R Z4847 u76 76) u124 124)⟩,⟨⟨(R u71 Z742 71),(R (R Z5841 u112 112) u124 124),(R u71 Z742 71),(R u71 Z742 71)⟩,(R (R (R u102 Z1974 102) u110 110) u118 118),Z3546,(R Z5029 u112 112)⟩,⟨⟨Z969,(R (R Z7628 u52 52) u116 116),Z969,Z969⟩,Z2257,Z3862,(R (R Z5345 u96 96) u112 112)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z5564 u93 93) u124 124),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,(R Z1338 u122 122),Z2719,(R (R Z4737 u76 76) u93 93)⟩,⟨⟨Z497,(R Z5755 u106 106),Z497,Z497⟩,(R Z1762 u106 106),Z3323,(R (R Z4885 u76 76) u112 112)⟩,⟨⟨Z811,(R (R Z6791 u52 52) u116 116),Z811,Z811⟩,Z2047,Z3619,(R Z5215 u112 112)⟩,⟨Z1046,(R (R Z2342 u110 110) u125 125),(R Z4028 u76 76),(R Z5399 u112 112)⟩⟩,⟨⟨⟨(R u71 Z326 71),(R (R Z5591 u96 96) u112 112),(R u71 Z326 71),(R u71 Z326 71)⟩,(R u84 Z1422 84),(R Z2851 u63 63),(R Z4779 u76 76)⟩,⟨⟨Z564,(R Z5774 u106 106),Z564,Z564⟩,Z1819,Z3382,(R Z4942 u106 106)⟩,⟨⟨Z884,Z7064,Z884,Z884⟩,(R u46 Z2141 46),Z3754,(R Z5248 u106 106)⟩,⟨(R Z1125 u118 118),Z2440,(R (R Z4394 u93 93) u112 112),(R Z5451 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z5467 u106 106),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u7 Z1132 7),Z2459,(R (R Z4430 u96 96) u106 106)⟩,⟨⟨(R u71 Z331 71),(R (R Z5611 u96 96) u106 106),(R u71 Z331 71),(R u71 Z331 71)⟩,(R (R Z1472 u30 30) u61 61),(R Z2874 u120 120),(R Z4793 u76 76)⟩,⟨⟨Z621,(R (R Z5781 u106 106) u124 124),Z621,Z621⟩,Z1829,Z3415,Z4957⟩,⟨⟨(R u84 Z891 84),(R Z7192 u28 28),(R u84 Z891 84),(R u84 Z891 84)⟩,(R Z2160 u58 58),Z3778,(R Z5269 u106 106)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5494,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1196,(R u121 Z2548 121),(R Z4570 u106 106)⟩,⟨⟨(R u1 Z392 1),(R (R Z5634 u96 96) u112 112),(R u1 Z392 1),(R u1 Z392 1)⟩,(R u1 Z1666 1),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R Z4829 u76 76) u96 96)⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R Z5818 u112 112),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,Z1871,Z3503,(R Z5013 u106 106)⟩,⟨⟨Z932,Z7419,Z932,Z932⟩,Z2244,Z3829,(R Z5293 u112 112)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z5545 u93 93) u106 106),(R Z162 u20 20),(R Z162 u20 20)⟩,(R u121 Z1270 121),(R Z2634 u52 52),(R (R Z4666 u112 112) u124 124)⟩,⟨⟨Z453,(R (R Z5670 u106 106) u124 124),Z453,Z453⟩,Z1726,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R Z4864 u76 76) u106 106)⟩,⟨⟨Z758,(R Z5855 u124 124),Z758,Z758⟩,(R u7 Z1984 7),Z3570,(R (R Z5040 u112 112) u124 124)⟩,⟨⟨(R u84 Z1013 84),(R (R Z7792 u52 52) u116 116),(R u84 Z1013 84),(R u84 Z1013 84)⟩,Z2262,Z3875,(R Z5374 u106 106)⟩⟩,⟨⟨⟨(R u102 Z288 102),(R (R (R Z5570 u93 93) u112 112) u124 124),(R u102 Z288 102),(R u102 Z288 102)⟩,Z1358,(R (R Z2767 u118 118) u125 125),(R Z4746 u76 76)⟩,⟨⟨(R Z540 u76 76),(R (R Z5761 u106 106) u112 112),(R Z540 u76 76),(R Z540 u76 76)⟩,Z1790,Z3335,(R (R Z4892 u76 76) u124 124)⟩,⟨⟨(R u1 Z825 1),Z6874,(R u1 Z825 1),(R u1 Z825 1)⟩,(R u57 Z2086 57),Z3665,(R Z5220 u124 124)⟩,⟨Z1072,(R u62 (R u46 Z2351 46) 62),(R (R Z4042 u76 76) u124 124),(R (R Z5428 u93 93) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z5471 u106 106) u124 124),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u7 Z1145 7),(R u46 Z2469 46),Z4482⟩,⟨⟨(R u7 Z339 7),(R (R (R Z5615 u96 96) u106 106) u124 124),(R u7 Z339 7),(R u7 Z339 7)⟩,Z1556,(R u57 Z2939 57),(R Z4809 u76 76)⟩,⟨⟨(R Z649 u93 93),(R Z5798 u112 112),(R Z649 u93 93),(R Z649 u93 93)⟩,Z1846,Z3443,(R Z4963 u120 120)⟩,⟨⟨Z897,Z7223,Z897,Z897⟩,Z2210,Z3789,(R Z5273 u106 106)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5504 u124 124),(R u65 Z69 65),(R u65 Z69 65)⟩,(R Z1203 u20 20),Z2560,(R (R Z4579 u106 106) u120 120)⟩,⟨⟨(R u65 Z415 65),(R Z5639 u96 96),(R u65 Z415 65),(R u65 Z415 65)⟩,(R u65 Z1692 65),(R u57 Z3032 57),(R (R Z4834 u76 76) u96 96)⟩,⟨⟨(R u7 Z713 7),Z5828,(R u7 Z713 7),(R u7 Z713 7)⟩,(R u102 Z1902 102),Z3521,(R Z5017 u106 106)⟩,⟨⟨(R Z941 u20 20),Z7483,(R Z941 u20 20),(R Z941 u20 20)⟩,Z2249,Z3835,(R Z5300 u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R Z5549 u93 93) u106 106) u124 124),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,Z1288,Z2656,(R Z4702 u124 124)⟩,⟨⟨Z465,(R Z5680 u112 112),Z465,Z465⟩,(R u102 Z1739 102),(R u127 Z3254 127),(R Z4870 u76 76)⟩,⟨⟨Z774,Z6744,Z774,Z774⟩,(R u7 Z1995 7),Z3591,Z5199⟩,⟨⟨(R (R u84 Z1020 84) u116 116),(R (R Z7825 u52 52) u116 116),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,(R (R (R (R Z2294 u76 76) u106 106) u112 112) u124 124),(R (R Z4010 u76 76) u106 106),(R Z5378 u106 106)⟩⟩,⟨⟨⟨(R u102 Z293 102),(R (R Z5575 u93 93) u124 124),(R u102 Z293 102),(R u102 Z293 102)⟩,Z1373,Z2826,(R Z4768 u76 76)⟩,⟨⟨Z545,(R (R Z5765 u106 106) u120 120),Z545,Z545⟩,Z1799,Z3351,(R (R (R Z4901 u76 76) u120 120) u124 124)⟩,⟨⟨(R u65 Z854 65),(R (R Z6881 u52 52) u116 116),(R u65 Z854 65),(R u65 Z854 65)⟩,(R u121 Z2121 121),Z3703,(R (R Z5228 u93 93) u112 112)⟩,⟨Z1076,(R u62 (R u46 Z2364 46) 62),(R Z4246 u124 124),(R (R Z5436 u96 96) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z5477,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u71 Z1158 71),(R u57 Z2518 57),Z4498⟩,⟨⟨(R u7 Z343 7),(R Z5621 u96 96),(R u7 Z343 7),(R u7 Z343 7)⟩,(R u127 Z1597 127),(R u57 Z2947 57),(R (R (R Z4819 u76 76) u93 93) u112 112)⟩,⟨⟨Z653,Z5803,Z653,Z653⟩,Z1859,Z3472,(R Z4975 u93 93)⟩,⟨⟨(R u84 Z904 84),Z7261,(R u84 Z904 84),(R u84 Z904 84)⟩,Z2236,Z3806,Z5279⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z5517 u93 93) u96 96),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1235,(R (R (R Z2586 u52 52) u54 54) u58 58),Z4598⟩,⟨⟨(R u65 Z424 65),(R (R Z5648 u96 96) u124 124),(R u65 Z424 65),(R u65 Z424 65)⟩,(R u65 Z1700 65),(R u127 (R u121 Z3056 121) 127),(R Z4840 u76 76)⟩,⟨⟨(R u71 Z733 71),(R Z5838 u112 112),(R u71 Z733 71),(R u71 Z733 71)⟩,Z1914,Z3528,Z5023⟩,⟨⟨(R u84 Z948 84),(R (R (R Z7595 u28 28) u52 52) u116 116),(R u84 Z948 84),(R u84 Z948 84)⟩,Z2254,Z3859,(R (R Z5333 u93 93) u112 112)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z5556 u93 93) u120 120),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,Z1328,(R Z2663 u116 116),(R Z4734 u76 76)⟩,⟨⟨(R (R Z489 u76 76) u106 106),(R (R Z5690 u112 112) u120 120),(R (R Z489 u76 76) u106 106),(R (R Z489 u76 76) u106 106)⟩,(R u102 Z1751 102),Z3317,(R (R Z4876 u76 76) u112 112)⟩,⟨⟨(R (R (R Z807 u76 76) u96 96) u112 112),(R Z6783 u28 28),(R (R (R Z807 u76 76) u96 96) u112 112),(R (R (R Z807 u76 76) u96 96) u112 112)⟩,(R u71 Z2022 71),Z3614,Z5210⟩,⟨⟨Z1032,(R (R Z7844 u52 52) u116 116),Z1032,Z1032⟩,(R u46 Z2304 46),(R (R Z4023 u76 76) u112 112),(R Z5390 u112 112)⟩⟩,⟨⟨⟨(R u71 Z320 71),(R (R (R Z5584 u93 93) u120 120) u124 124),(R u71 Z320 71),(R u71 Z320 71)⟩,Z1391,Z2837,(R (R Z4774 u76 76) u106 106)⟩,⟨⟨Z553,(R (R Z5770 u106 106) u112 112),Z553,Z553⟩,Z1816,Z3373,Z4928⟩,⟨⟨Z871,Z6967,Z871,Z871⟩,(R u121 Z2128 121),Z3716,(R (R Z5240 u96 96) u112 112)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z2425 u63 63),(R Z4342 u112 112),(R Z5444 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z5489 u112 112),(R u1 Z38 1),(R u1 Z38 1)⟩,(R u71 Z1171 71),(R u121 Z2541 121),(R Z4558 u106 106)⟩,⟨⟨(R u71 Z368 71),(R Z5626 u96 96),(R u71 Z368 71),(R u71 Z368 71)⟩,(R (R (R Z1629 u28 28) u30 30) u64 64),(R u121 Z2957 121),(R (R (R Z4823 u76 76) u93 93) u120 120)⟩,⟨⟨Z663,(R Z5811 u120 120),Z663,Z663⟩,(R Z1867 u116 116),Z3495,(R Z4987 u96 96)⟩,⟨⟨Z908,(R (R Z7288 u52 52) u116 116),Z908,Z908⟩,Z2240,Z3825,(R Z5283 u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z5529 u93 93) u120 120),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u57 Z1250 57),(R (R Z2611 u118 118) u122 122),(R Z4622 u112 112)⟩,⟨⟨(R u65 Z431 65),(R (R Z5665 u106 106) u112 112),(R u65 Z431 65),(R u65 Z431 65)⟩,Z1712,(R u121 Z3060 121),(R (R Z4859 u76 76) u106 106)⟩,⟨⟨(R u71 Z746 71),(R (R Z5845 u112 112) u124 124),(R u71 Z746 71),(R u71 Z746 71)⟩,(R (R (R u102 Z1975 102) u110 110) u118 118),Z3563,(R Z5036 u112 112)⟩,⟨⟨(R u84 Z998 84),(R (R Z7683 u52 52) u116 116),(R u84 Z998 84),(R u84 Z998 84)⟩,Z2258,Z3863,(R Z5346 u96 96)⟩⟩,⟨⟨⟨Z247,(R (R Z5566 u93 93) u112 112),Z247,Z247⟩,(R (R Z1339 u94 94) u122 122),(R (R Z2740 u54 54) u61 61),(R (R Z4738 u76 76) u96 96)⟩,⟨⟨Z500,(R Z5756 u106 106),Z500,Z500⟩,Z1765,Z3325,(R (R (R Z4886 u76 76) u112 112) u120 120)⟩,⟨⟨(R u1 Z814 1),Z6814,(R u1 Z814 1),(R u1 Z814 1)⟩,(R Z2052 u38 38),Z3620,Z5216⟩,⟨Z1053,(R (R Z2344 u110 110) u125 125),(R Z4030 u76 76),(R (R Z5400 u112 112) u120 120)⟩⟩,⟨⟨⟨(R u71 Z327 71),(R Z5594 u96 96),(R u71 Z327 71),(R u71 Z327 71)⟩,(R (R (R Z1443 u76 76) u96 96) u124 124),(R u127 Z2862 127),(R Z4780 u76 76)⟩,⟨⟨(R Z569 u28 28),(R Z5775 u106 106),(R Z569 u28 28),(R Z569 u28 28)⟩,Z1822,Z3384,(R Z4945 u112 112)⟩,⟨⟨(R Z885 u20 20),Z7078,(R Z885 u20 20),(R Z885 u20 20)⟩,(R u46 Z2143 46),Z3756,Z5249⟩,⟨(R (R Z1126 u94 94) u118 118),(R u127 Z2441 127),(R (R Z4396 u93 93) u112 112),(R Z5452 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),(R Z5468 u106 106),(R u65 Z22 65),(R u65 Z22 65)⟩,(R u7 Z1135 7),Z2463,(R (R Z4442 u96 96) u112 112)⟩,⟨⟨(R u71 Z332 71),(R (R Z5612 u96 96) u106 106),(R u71 Z332 71),(R u71 Z332 71)⟩,Z1553,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R Z4796 u76 76) u120 120)⟩,⟨⟨Z629,(R (R Z5783 u106 106) u120 120),Z629,Z629⟩,Z1831,Z3417,(R Z4959 u112 112)⟩,⟨⟨(R u84 Z892 84),Z7198,(R u84 Z892 84),(R u84 Z892 84)⟩,Z2189,Z3780,(R (R Z5270 u106 106) u112 112)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5495,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1197,(R u121 Z2550 121),(R Z4571 u106 106)⟩,⟨⟨(R u1 Z396 1),(R (R (R Z5635 u96 96) u112 112) u120 120),(R u1 Z396 1),(R u1 Z396 1)⟩,(R u1 Z1668 1),(R u57 Z3020 57),(R (R (R Z4831 u76 76) u96 96) u112 112)⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R Z5819 u112 112),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,(R Z1893 u38 38),Z3505,(R (R Z5014 u106 106) u112 112)⟩,⟨⟨Z935,(R Z7449 u28 28),Z935,Z935⟩,Z2245,Z3830,(R Z5294 u112 112)⟩⟩,⟨⟨⟨Z163,(R (R Z5546 u93 93) u106 106),Z163,Z163⟩,(R u121 Z1271 121),(R Z2635 u52 52),(R Z4682 u120 120)⟩,⟨⟨Z455,(R Z5673 u112 112),Z455,Z455⟩,Z1728,(R u128 (R u127 Z3245 127) 128),(R (R (R Z4865 u76 76) u106 106) u120 120)⟩,⟨⟨Z764,(R Z5857 u120 120),Z764,Z764⟩,(R u7 Z1987 7),Z3572,Z5193⟩,⟨⟨(R u84 Z1017 84),(R (R Z7801 u52 52) u116 116),(R u84 Z1017 84),(R u84 Z1017 84)⟩,(R (R (R Z2289 u106 106) u112 112) u124 124),Z3881,(R (R Z5375 u106 106) u112 112)⟩⟩,⟨⟨⟨(R u102 Z289 102),(R Z5572 u93 93),(R u102 Z289 102),(R u102 Z289 102)⟩,(R Z1363 u28 28),(R (R Z2769 u118 118) u125 125),(R Z4747 u76 76)⟩,⟨⟨(R Z541 u76 76),(R Z5762 u106 106),(R Z541 u76 76),(R Z541 u76 76)⟩,Z1793,Z3337,(R Z4894 u76 76)⟩,⟨⟨(R u1 Z828 1),(R (R Z6876 u52 52) u116 116),(R u1 Z828 1),(R u1 Z828 1)⟩,(R u57 Z2097 57),Z3666,(R Z5223 u93 93)⟩,⟨(R Z1073 u93 93),(R u62 (R u46 Z2354 46) 62),Z4206,(R Z5431 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z5474 u112 112),(R u65 Z29 65),(R u65 Z29 65)⟩,(R u7 Z1146 7),Z2507,(R Z4485 u112 112)⟩,⟨⟨(R u7 Z340 7),(R (R Z5618 u96 96) u112 112),(R u7 Z340 7),(R u7 Z340 7)⟩,Z1558,(R u57 Z2940 57),(R (R Z4811 u76 76) u124 124)⟩,⟨⟨(R Z650 u93 93),(R (R Z5799 u112 112) u120 120),(R Z650 u93 93),(R Z650 u93 93)⟩,Z1849,Z3445,(R (R Z4969 u93 93) u106 106)⟩,⟨⟨(R u84 Z901 84),(R (R Z7225 u52 52) u116 116),(R u84 Z901 84),(R u84 Z901 84)⟩,Z2212,Z3801,(R (R Z5274 u106 106) u120 120)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5506 u120 120) u124 124),(R u65 Z70 65),(R u65 Z70 65)⟩,(R u84 Z1209 84),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R Z4582 u106 106) u124 124)⟩,⟨⟨(R u65 Z418 65),(R (R Z5640 u96 96) u120 120),(R u65 Z418 65),(R u65 Z418 65)⟩,(R u65 Z1694 65),(R u57 Z3033 57),(R (R (R Z4835 u76 76) u96 96) u120 120)⟩,⟨⟨(R u7 Z716 7),(R Z5830 u124 124),(R u7 Z716 7),(R u7 Z716 7)⟩,(R u102 Z1903 102),Z3522,(R (R Z5018 u106 106) u120 120)⟩,⟨⟨Z943,(R (R Z7484 u52 52) u116 116),Z943,Z943⟩,Z2250,Z3841,(R Z5301 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z5552 u93 93) u112 112),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z2660 u116 116),(R Z4710 u120 120)⟩,⟨⟨Z472,(R Z5687 u112 112),Z472,Z472⟩,Z1741,(R u127 Z3255 127),(R Z4871 u76 76)⟩,⟨⟨Z775,Z6753,Z775,Z775⟩,(R u71 Z2010 71),Z3594,(R Z5201 u112 112)⟩,⟨⟨(R (R u84 Z1021 84) u116 116),(R (R Z7828 u52 52) u116 116),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,Z2295,(R Z4014 u76 76),(R (R Z5379 u106 106) u120 120)⟩⟩,⟨⟨⟨(R u7 Z317 7),(R Z5577 u93 93),(R u7 Z317 7),(R u7 Z317 7)⟩,Z1388,Z2828,(R Z4769 u76 76)⟩,⟨⟨Z547,(R (R Z5766 u106 106) u124 124),Z547,Z547⟩,Z1805,Z3352,Z4921⟩,⟨⟨(R u65 Z856 65),Z6897,(R u65 Z856 65),(R u65 Z856 65)⟩,(R u121 Z2123 121),Z3706,(R Z5231 u93 93)⟩,⟨Z1077,(R u62 (R u46 Z2367 46) 62),(R Z4286 u112 112),(R Z5438 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R Z5478 u120 120),(R u65 Z34 65),(R u65 Z34 65)⟩,(R u71 Z1161 71),(R u57 Z2524 57),(R Z4502 u120 120)⟩,⟨⟨(R u7 Z344 7),(R (R Z5622 u96 96) u120 120),(R u7 Z344 7),(R u7 Z344 7)⟩,(R u127 Z1598 127),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z4820 u76 76) u93 93)⟩,⟨⟨Z654,(R Z5804 u120 120),Z654,Z654⟩,Z1862,Z3488,(R (R Z4981 u96 96) u106 106)⟩,⟨⟨(R u84 Z905 84),Z7274,(R u84 Z905 84),(R u84 Z905 84)⟩,Z2237,Z3809,Z5280⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z5522 u93 93) u106 106),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u57 Z1239 57),(R (R (R Z2607 u116 116) u118 118) u122 122),Z4606⟩,⟨⟨(R u65 Z427 65),(R (R (R Z5650 u96 96) u120 120) u124 124),(R u65 Z427 65),(R u65 Z427 65)⟩,(R u65 Z1701 65),(R u127 (R u121 Z3057 121) 127),(R (R Z4842 u76 76) u112 112)⟩,⟨⟨(R u71 Z736 71),(R Z5839 u112 112),(R u71 Z736 71),(R u71 Z736 71)⟩,(R u102 Z1951 102),Z3531,Z5024⟩,⟨⟨(R u84 Z952 84),Z7608,(R u84 Z952 84),(R u84 Z952 84)⟩,Z2255,Z3860,(R (R Z5342 u96 96) u106 106)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z5559 u93 93) u112 112),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,(R (R Z1336 u94 94) u122 122),(R Z2664 u116 116),(R Z4735 u76 76)⟩,⟨⟨(R (R Z490 u76 76) u106 106),(R (R Z5691 u112 112) u124 124),(R (R Z490 u76 76) u106 106),(R (R Z490 u76 76) u106 106)⟩,Z1754,Z3319,(R (R Z4883 u76 76) u112 112)⟩,⟨⟨(R (R (R Z809 u76 76) u96 96) u112 112),Z6786,(R (R (R Z809 u76 76) u96 96) u112 112),(R (R (R Z809 u76 76) u96 96) u112 112)⟩,Z2030,Z3615,(R Z5212 u106 106)⟩,⟨⟨Z1041,(R (R Z7849 u52 52) u116 116),Z1041,Z1041⟩,Z2334,(R (R Z4024 u76 76) u112 112),(R Z5397 u112 112)⟩⟩,⟨⟨⟨(R u71 Z322 71),(R (R Z5588 u96 96) u106 106),(R u71 Z322 71),(R u71 Z322 71)⟩,Z1392,Z2838,(R Z4775 u76 76)⟩,⟨⟨Z555,(R (R (R Z5771 u106 106) u112 112) u120 120),Z555,Z555⟩,Z1817,Z3375,(R Z4930 u112 112)⟩,⟨⟨Z873,(R (R Z7032 u52 52) u116 116),Z873,Z873⟩,(R Z2131 u106 106),Z3746,(R Z5243 u96 96)⟩,⟨Z1105,Z2438,(R Z4357 u120 120),(R Z5447 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R Z5490 u112 112),(R u1 Z41 1),(R u1 Z41 1)⟩,Z1177,(R u121 Z2542 121),(R (R Z4562 u106 106) u112 112)⟩,⟨⟨(R u71 Z369 71),(R (R Z5630 u96 96) u124 124),(R u71 Z369 71),(R u71 Z369 71)⟩,(R (R (R Z1632 u28 28) u30 30) u64 64),(R u121 Z2961 121),(R (R (R Z4824 u76 76) u93 93) u124 124)⟩,⟨⟨Z683,(R Z5812 u124 124),Z683,Z683⟩,(R Z1868 u116 116),Z3498,(R Z4992 u106 106)⟩,⟨⟨Z909,(R (R Z7290 u52 52) u116 116),Z909,Z909⟩,Z2241,Z3826,(R Z5285 u112 112)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z5542 u93 93) u106 106),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u57 Z1251 57),(R (R (R Z2612 u116 116) u118 118) u122 122),(R Z4655 u112 112)⟩,⟨⟨Z440,(R Z5666 u106 106),Z440,Z440⟩,Z1714,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z4861 u76 76) u106 106) u112 112)⟩,⟨⟨(R u71 Z748 71),(R (R Z5847 u112 112) u120 120),(R u71 Z748 71),(R u71 Z748 71)⟩,(R (R (R u102 Z1976 102) u110 110) u118 118),Z3564,(R Z5037 u112 112)⟩,⟨⟨(R u84 Z1001 84),(R (R Z7728 u52 52) u116 116),(R u84 Z1001 84),(R u84 Z1001 84)⟩,Z2259,Z3864,(R Z5353 u106 106)⟩⟩,⟨⟨⟨(R Z270 u38 38),(R (R Z5567 u93 93) u112 112),(R Z270 u38 38),(R Z270 u38 38)⟩,(R (R Z1340 u94 94) u122 122),(R (R Z2741 u54 54) u61 61),(R (R Z4741 u76 76) u106 106)⟩,⟨⟨Z503,(R Z5757 u106 106),Z503,Z503⟩,Z1773,Z3326,(R (R (R Z4887 u76 76) u112 112) u124 124)⟩,⟨⟨(R u1 Z817 1),Z6835,(R u1 Z817 1),(R u1 Z817 1)⟩,(R u102 Z2069 102),Z3632,Z5217⟩,⟨Z1056,(R (R Z2345 u110 110) u125 125),(R Z4032 u76 76),(R (R Z5401 u112 112) u124 124)⟩⟩,⟨⟨⟨(R u71 Z328 71),(R (R Z5608 u96 96) u106 106),(R u71 Z328 71),(R u71 Z328 71)⟩,Z1461,(R u127 Z2865 127),(R (R Z4782 u76 76) u124 124)⟩,⟨⟨(R Z570 u28 28),(R (R Z5776 u106 106) u120 120),(R Z570 u28 28),(R Z570 u28 28)⟩,Z1823,Z3385,Z4946⟩,⟨⟨(R Z886 u20 20),(R (R Z7080 u52 52) u116 116),(R Z886 u20 20),(R Z886 u20 20)⟩,(R u46 Z2147 46),Z3757,(R Z5251 u112 112)⟩,⟨(R (R Z1127 u94 94) u118 118),(R u127 Z2443 127),(R Z4407 u93 93),(R Z5464 u106 106)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15486 ok15486)
