import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s30530 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1080947480969527320) (lf 155653) (lf 155653)) (node (lf 10847144912192639614982) (lf 9372062987713613070400) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 7449731143) (lf 972852292208558088) (lf 7449731143) (lf 7449731143)) (lf 2039929)) (node (node (lf 9887797112474236461066) (lf 7084369478396991160372) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 12819226795) (lf 1035944469373567060) (lf 12819226795) (lf 12819226795)) (lf 52232909840411) (lf 3244321)) (node (node (lf 117108525703317) (lf 864791189785149494) (lf 117108525703317) (lf 117108525703317)) (node (lf 12953526453) (lf 1130494775330652172) (lf 12953526453) (lf 12953526453)) (lf 15772442819) (lf 3457383)) (node (node (lf 120956816408724) (lf 1080980466318344250) (lf 120956816408724) (lf 120956816408724)) (node (lf 8338874188302428700867) (lf 138001058660388) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 69826438324271) (lf 1053947873035026443))) (node (node (node (lf 1204363) (lf 819740899860201500) (lf 1204363) (lf 1204363)) (node (lf 1368201) (lf 131955623329876) (lf 1368201) (lf 1368201)) (node (lf 6107603027) (lf 7969741119849947774998) (lf 6107603027) (lf 6107603027)) (lf 1720444884563640382)) (node (node (lf 1695889) (lf 864790090273521716) (lf 1695889) (lf 1695889)) (node (lf 12953460911) (lf 1144046255204073558) (lf 12953460911) (lf 12953460911)) (lf 15101305045) (lf 3260721)) (node (node (lf 84023517438318590189256710) (lf 136351656640566) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 11584834533905444192282) (lf 1130500273425743892) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 13208400242012121219142) (lf 3506547)) (node (node (lf 12819095707) (lf 1053968763756265530) (lf 12819095707) (lf 12819095707)) (node (lf 56630687883331) (lf 1130534359494672422) (lf 56630687883331) (lf 56630687883331)) (lf 9372022478413690945710) (lf 1144034161180262490))) (node (node (node (lf 11074084997) (lf 8486367050803601473564) (lf 11074084997) (lf 11074084997)) (node (lf 90068884532267569981440010) (lf 136354072559706) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 121510599237781) (lf 972881985465417790) (lf 121510599237781) (lf 121510599237781)) (lf 3318163)) (node (node (lf 3288473609) (lf 918833285802065972) (lf 3288473609) (lf 3288473609)) (node (lf 12282405043) (lf 9372063005305799114848) (lf 12282405043) (lf 12282405043)) (lf 123710025195679) (lf 3342663)) (node (node (lf 119307280507029) (lf 9371981917422762115126) (lf 119307280507029) (lf 119307280507029)) (node (lf 96114251527134608856825886) (lf 1130514567211335702) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (lf 58830516477995) (lf 83572212318232)) (node (node (lf 2617548835) (lf 131954281152576) (lf 2617548835) (lf 2617548835)) (node (lf 99740291233317385788735498) (lf 1130522265537675312) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 2007251) (lf 8855247886883911794712))) (node (node (node (lf 9739988966106397196292) (lf 9150503880653881835548) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1433647) (lf 131957099724906) (lf 1433647) (lf 1433647)) (lf 53332287348761) (lf 3162383)) (node (node (lf 12013707411) (lf 864791188308705334) (lf 12013707411) (lf 12013707411)) (node (lf 11437512784544503578662) (lf 1130494775062216712) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 1585320401054597152) (lf 3440987)) (node (node (lf 85232590957989897410068490) (lf 704570) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 106115624272048) (lf 1130525562596212762) (lf 106115624272048) (lf 106115624272048)) (lf 16175177933) (lf 105557411708939)) (node (node (lf 12148056227) (lf 1116998268757917760) (lf 12148056227) (lf 12148056227)) (node (lf 130305886871749) (lf 1103500669115629636) (lf 130305886871749) (lf 130305886871749)) (lf 2023543) (lf 112160387203096)))) (node (node (node (node (lf 286739) (lf 6715425576528734748700) (lf 286739) (lf 286739)) (node (lf 12282355879) (lf 125358016593996) (lf 12282355879) (lf 12282355879)) (node (lf 16040714443) (lf 8781505937789120135176) (lf 16040714443) (lf 16040714443)) (lf 25233924184)) (node (node (lf 10537246853) (lf 8264961099116549947444) (lf 10537246853) (lf 10537246853)) (node (lf 16040583343) (lf 9150593983432754987092) (lf 16040583343) (lf 16040583343)) (lf 1558295504352788506) (lf 3227941)) (node (node (lf 117108525670533) (lf 8633941017687197483062) (lf 117108525670533) (lf 117108525670533)) (node (lf 16711622837) (lf 1130507969470382092) (lf 16711622837) (lf 16711622837)) (lf 55531981545509) (lf 3244399)) (node (node (lf 1302559) (lf 126450683002938) (lf 1302559) (lf 1302559)) (node (lf 125907840311491) (lf 137999715794980) (lf 125907840311491) (lf 125907840311491)) (lf 110621361578709332299202606) (lf 15301959780))) (node (node (node (lf 1597587) (lf 8633895967397272535068) (lf 1597587) (lf 1597587)) (node (lf 1515685) (lf 15033172054) (lf 1515685) (lf 1515685)) (node (lf 14295916739) (lf 7969849206241004863510) (lf 14295916739) (lf 14295916739)) (lf 140203773386943)) (node (node (lf 1302663) (lf 112162266251316) (lf 1302663) (lf 1302663)) (node (lf 1450129) (lf 8855446081551400173658) (lf 1450129) (lf 1450129)) (lf 14832803997) (lf 3359031)) (node (node (lf 711652314142883974) (lf 954863182332723254) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 532533) (lf 137998642053140) (lf 532533) (lf 532533)) (lf 131407143297191) (lf 3424633)) (node (node (lf 14966841503) (lf 1144042956669141050) (lf 14966841503) (lf 14966841503)) (node (lf 12027736550504854511622) (lf 1130511270018580522) (lf 12027736550504854511622) (lf 12027736550504854511622)) (lf 202317723713584) (lf 702645108646051864))) (node (node (node (lf 13221798021) (lf 9371810766343270563868) (lf 13221798021) (lf 13221798021)) (node (lf 11879669925) (lf 128657893703776) (lf 11879669925) (lf 11879669925)) (node (lf 9003002018649834406036) (lf 7969885257028256448574) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3547567)) (node (node (lf 5436219409) (lf 8265096207105371308084) (lf 5436219409) (lf 5436219409)) (node (lf 1482805) (lf 9150666050922397696102) (lf 1482805) (lf 1482805)) (lf 140202699612319) (lf 3211601)) (node (node (lf 828746454143238280) (lf 12885426234) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 140200686117023) (lf 137999044313114) (lf 140200686117023) (lf 140200686117023)) (lf 1630361895557480490) (lf 12080701492)) (node (node (lf 11476967587) (lf 9150503900445091135552) (lf 11476967587) (lf 11476967587)) (node (lf 129207314768067) (lf 138001998348358) (lf 129207314768067) (lf 129207314768067)) (lf 2023603) (lf 918817891968040984))) (node (node (node (lf 106507) (lf 1080949679992782876) (lf 106507) (lf 106507)) (node (lf 7449485359) (lf 139654083887216) (lf 7449485359) (lf 7449485359)) (lf 66526426865689) (lf 3293455)) (node (node (lf 14161240211) (lf 100061329965110) (lf 14161240211) (lf 14161240211)) (node (lf 105015777091735) (lf 1130507969201946632) (lf 105015777091735) (lf 105015777091735)) (lf 15101313240) (lf 3318163)) (node (node (lf 981871590655615114) (lf 15435874362) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 1597507) (lf 138000118136864) (lf 1597507) (lf 1597507)) (lf 1941709) (lf 119855827861562)) (node (node (lf 1876133) (lf 9150566950839874437184) (lf 1876133) (lf 1876133)) (node (lf 1062970472097464460) (lf 138001997496390) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 8121147447) (lf 125354526933016)))) (node (node (node (node (lf 1138821) (lf 8264952078723155656732) (lf 1138821) (lf 1138821)) (node (lf 12416508069) (lf 136353133035596) (lf 12416508069) (lf 12416508069)) (node (lf 1071978770998051014) (lf 7969732111551181389844) (lf 1071978770998051014) (lf 1071978770998051014)) (lf 2056427)) (node (node (lf 253969) (lf 864790088797077556) (lf 253969) (lf 253969)) (node (lf 1369129474381430800) (lf 1080983764853276758) (lf 1369129474381430800) (lf 1369129474381430800)) (lf 9224371956933029675162) (lf 3260711)) (node (node (lf 7822122132367603810436) (lf 116560447045686) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 136902151184537) (lf 1130525561656688652) (lf 136902151184537) (lf 136902151184537)) (lf 195719848296484) (lf 3408241)) (node (node (lf 6375612447) (lf 1008926169741606970) (lf 6375612447) (lf 6375612447)) (node (lf 125907840311429) (lf 1130500274633703462) (lf 125907840311429) (lf 125907840311429)) (lf 140203773485287) (lf 1035940071326973959))) (node (node (node (lf 872488965) (lf 954848888547131420) (lf 872488965) (lf 872488965)) (node (lf 1450121) (lf 16107044950) (lf 1450121) (lf 1450121)) (node (lf 981901281160872082) (lf 104465953177632) (lf 981901281160872082) (lf 981901281160872082)) (lf 1148555359906676926)) (node (node (lf 1695903) (lf 123157382692916) (lf 1695903) (lf 1695903)) (node (lf 16174686353) (lf 8634112174264247173210) (lf 16174686353) (lf 16174686353)) (lf 53332690034775) (lf 3277119)) (node (node (lf 1253401) (lf 1026920777310191670) (lf 1253401) (lf 1253401)) (node (lf 35738356244535) (lf 137998775877654) (lf 35738356244535) (lf 35738356244535)) (lf 16712081639) (lf 3539321)) (node (node (lf 53330676293661) (lf 112163071557696) (lf 53330676293661) (lf 53330676293661)) (node (lf 126457663250566) (lf 1130522265135022122) (lf 126457663250566) (lf 126457663250566)) (lf 974947) (lf 8633778871607937433624))) (node (node (node (lf 581639) (lf 119857237147676) (lf 581639) (lf 581639)) (node (lf 11879620749) (lf 126459138850916) (lf 11879620749) (lf 11879620749)) (node (lf 52232641372183) (lf 8781623061066245931070) (lf 52232641372183) (lf 52232641372183)) (lf 3227913)) (node (node (lf 1204243) (lf 1080962874132316212) (lf 1204243) (lf 1204243)) (node (lf 99517816152213) (lf 9372063010803357253738) (lf 99517816152213) (lf 99517816152213)) (lf 9371954918371161129118) (lf 3391829)) (node (node (lf 50029725442067) (lf 1008911876090232890) (lf 50029725442067) (lf 50029725442067)) (node (lf 1144019871287591070) (lf 1130500273828397082) (lf 1144019871287591070) (lf 1144019871287591070)) (lf 9224444023324234498218) (lf 1116991672963498036)) (node (node (lf 12013887651) (lf 8634031095177303195712) (lf 12013887651) (lf 12013887651)) (node (lf 8634058123378647646346) (lf 138004682702958) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 1859795) (lf 1080947480969297944))) (node (node (node (lf 1155211) (lf 9371927859933582409756) (lf 1155211) (lf 1155211)) (node (lf 4228243495) (lf 8634031101774372962380) (lf 4228243495) (lf 4228243495)) (lf 136903762026649) (lf 3277079)) (node (node (lf 46731190542357) (lf 1035927976698921014) (lf 46731190542357) (lf 46731190542357)) (node (lf 9076626847213796245654) (lf 1130522262853320712) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 7181475939) (lf 3490145)) (node (node (lf 18143888236565) (lf 17046683706) (lf 18143888236565) (lf 18143888236565)) (node (lf 13624713411) (lf 138001997414432) (lf 13624713411) (lf 13624713411)) (lf 62129856929871) (lf 128649974464519)) (node (node (lf 12148056197) (lf 8634103152771341254720) (lf 12148056197) (lf 12148056197)) (node (lf 5436465227) (lf 1130525565817438282) (lf 5436465227) (lf 5436465227)) (lf 7986798647) (lf 136349643374616)))) (node (node (node (node (lf 1138823) (lf 7084369465202851627036) (lf 1138823) (lf 1138823)) (node (lf 11879637129) (lf 123159530176596) (lf 11879637129) (lf 11879637129)) (node (lf 101553901350691461298487312) (lf 7969849205141493235732) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 1941725)) (node (node (lf 81605370723245044590002182) (lf 1053941275965210676) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11216124835161333678096) (lf 1117015860944044118) (lf 11216124835161333678096) (lf 11216124835161333678096)) (lf 15101305051) (lf 3244331)) (node (node (lf 1237015) (lf 125356540198966) (lf 1237015) (lf 1237015)) (node (lf 3959840795) (lf 137998641659924) (lf 3959840795) (lf 3959840795)) (lf 61029808365639) (lf 3359091)) (node (node (lf 4228112407) (lf 1144034160575987770) (lf 4228112407) (lf 4228112407)) (node (lf 1026932878448541828) (lf 1130514568285077542) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 9372026984762366017710) (lf 1008926172627337306))) (node (node (node (lf 2483134469) (lf 1080949679992553500) (lf 2483134469) (lf 2483134469)) (node (lf 58827831894059) (lf 125358956118106) (lf 58827831894059) (lf 58827831894059)) (node (lf 1531272257522401300) (lf 7969849215037097885734) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 3219847)) (node (node (lf 2214731789) (lf 131953475846196) (lf 2214731789) (lf 2214731789)) (node (lf 1466419) (lf 9150639022727563657306) (lf 1466419) (lf 1466419)) (lf 105784551419033653416149022) (lf 3211591)) (node (node (lf 18143619751945) (lf 8855419040162426601526) (lf 18143619751945) (lf 18143619751945)) (node (lf 34638576148527) (lf 1130500273559961622) (lf 34638576148527) (lf 34638576148527)) (lf 2040037) (lf 3359103)) (node (node (lf 87046200935750735069642768) (lf 123158187999296) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 58829979623499) (lf 1130507971886301232) (lf 58829979623499) (lf 58829979623499)) (lf 679987) (lf 98966247473176))) (node (node (node (lf 1630343) (lf 128653330300956) (lf 1630343) (lf 1630343)) (node (lf 129754184630436) (lf 139653278580836) (lf 129754184630436) (lf 129754184630436)) (lf 53332287348821) (lf 3195149)) (node (node (lf 3422773267) (lf 8486511179185817124916) (lf 3422773267) (lf 3422773267)) (node (lf 1098977826827436180) (lf 1130485978969063432) (lf 1098977826827436180) (lf 1098977826827436180)) (lf 53332690018337) (lf 3359063)) (node (node (lf 50031738707987) (lf 1116998268757737530) (lf 50031738707987) (lf 50031738707987)) (node (lf 4362592289) (lf 1130512368456482842) (lf 4362592289) (lf 4362592289)) (lf 15906726117) (lf 918834388870463542)) (node (node (lf 1315079680977813508) (lf 1026926274868330560) (lf 1315079680977813508) (lf 1315079680977813508)) (node (lf 44535388921869) (lf 138001460625470) (lf 44535388921869) (lf 44535388921869)) (lf 2040053) (lf 7822284261949826400280))) (node (node (node (lf 1155085) (lf 9371981903129110954012) (lf 1155085) (lf 1155085)) (node (lf 11879702695) (lf 9371927886321861476428) (lf 11879702695) (lf 11879702695)) (lf 1117015867454554264) (lf 3195163)) (node (node (lf 99516339626131) (lf 1144014369366425654) (lf 99516339626131) (lf 99516339626131)) (node (lf 136901614297269) (lf 1130485979237498892) (lf 136901614297269) (lf 136901614297269)) (lf 15369789603) (lf 3424613)) (node (node (lf 2214830101) (lf 1053954470104891450) (lf 2214830101) (lf 2214830101)) (node (lf 14161600707) (lf 138004682096672) (lf 14161600707) (lf 14161600707)) (lf 69826572574767) (lf 12886007872)) (node (node (lf 1368103) (lf 9150639008433912496192) (lf 1368103) (lf 1368103)) (node (lf 5302214727) (lf 1130534362850115672) (lf 5302214727) (lf 5302214727)) (lf 17114783975) (lf 8486457120597125791768))))) (node (node (node (node (node (lf 286725) (lf 9371927857734559154200) (lf 286725) (lf 286725)) (node (lf 10847144912193109417990) (lf 116561923440716) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 7449862223) (lf 855785093397463048) (lf 7449862223) (lf 7449862223)) (lf 206716307161176)) (node (node (lf 10537279629) (lf 100067638165556) (lf 10537279629) (lf 10537279629)) (node (lf 16040452267) (lf 1053958868151484500) (lf 16040452267) (lf 16040452267)) (lf 50033349713947) (lf 3277089)) (node (node (lf 99516071190661) (lf 8043645207327418089526) (lf 99516071190661) (lf 99516071190661)) (node (lf 106115288703129) (lf 1130496974353940492) (lf 106115288703129) (lf 106115288703129)) (lf 15772442787) (lf 3391851)) (node (node (lf 120956816408716) (lf 1144030862041055290) (lf 120956816408716) (lf 120956816408716)) (node (lf 1613893) (lf 1130507971080994852) (lf 1613893) (lf 1613893)) (lf 69826438291535) (lf 1144019866924613643))) (node (node (node (lf 1335435) (lf 8043600157037493141532) (lf 1335435) (lf 1335435)) (node (lf 12416589989) (lf 136353669906516) (lf 12416589989) (lf 12416589989)) (node (lf 6107619411) (lf 7969786155846221561878) (lf 6107619411) (lf 6107619411)) (lf 1720444884563509310)) (node (node (lf 1302667) (lf 8486367063997741006900) (lf 1302667) (lf 1302667)) (node (lf 16174686383) (lf 1144050653250650198) (lf 16174686383) (lf 16174686383)) (lf 15101305037) (lf 3309873)) (node (node (lf 84023517546408279848181766) (lf 139650191573046) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 532539) (lf 1130507970007253012) (lf 532539) (lf 532539)) (lf 13208400242012121219110) (lf 3252619)) (node (node (lf 14966579355) (lf 1080990361923141690) (lf 14966579355) (lf 14966579355)) (node (lf 12027664488512300269574) (lf 1130500274902138922) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 1974385) (lf 1144034161448697946))) (node (node (node (lf 13221601413) (lf 8633941003393546321948) (lf 13221601413) (lf 13221601413)) (node (lf 15772016811) (lf 139652607492186) (lf 15772016811) (lf 15772016811)) (node (lf 119311307415701) (lf 1071961177267748926) (lf 119311307415701) (lf 119311307415701)) (lf 3350935)) (node (node (lf 5435957257) (lf 8043699249423435006004) (lf 5435957257) (lf 5435957257)) (node (lf 12148170915) (lf 9371999957110039068772) (lf 12148170915) (lf 12148170915)) (lf 140202833862863) (lf 3195211)) (node (node (lf 101715094462601) (lf 9371999931821271629878) (lf 101715094462601) (lf 101715094462601)) (node (lf 96114251527134608588390430) (lf 137998776270870) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (lf 1630363545429098570) (lf 85771235573788)) (node (node (lf 2885984291) (lf 136352327729216) (lf 2885984291) (lf 2885984291)) (node (lf 129206375243971) (lf 1130525564072607792) (lf 129206375243971) (lf 129206375243971)) (lf 2007219) (lf 100065759117336))) (node (node (node (lf 1188959098322862084) (lf 8486457122796149047324) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 3288719403) (lf 136355146301546) (lf 3288719403) (lf 3288719403)) (lf 66526426882073) (lf 3211535)) (node (node (lf 14161191059) (lf 12214288438) (lf 14161191059) (lf 14161191059)) (node (lf 11437512784544503578646) (lf 1130496974085505032) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 123709958095064) (lf 3473755)) (node (node (lf 120407194837147) (lf 14630469690) (lf 120407194837147) (lf 120407194837147)) (node (lf 12953567416) (lf 1130534358689366042) (lf 12953567416) (lf 12953567416)) (lf 1974509) (lf 1105978)) (node (node (lf 15369281699) (lf 8265123235300205346880) (lf 15369281699) (lf 15369281699)) (node (lf 112713566560397) (lf 1130525565414785092) (lf 112713566560397) (lf 112713566560397)) (lf 8523817079) (lf 116558433779736)))) (node (node (node (node (lf 548883) (lf 810733698726395932) (lf 548883) (lf 548883)) (node (lf 15503646887) (lf 126457528238156) (lf 15503646887) (lf 15503646887)) (node (lf 14966972615) (lf 972852292208951304) (lf 14966972615) (lf 14966972615)) (lf 16711884985)) (node (node (lf 13758472325) (lf 8486322028001467220020) (lf 13758472325) (lf 13758472325)) (node (lf 8781505959783715651750) (lf 1008926169741606998) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 122610245066955) (lf 3162407)) (node (node (lf 117110136348821) (lf 9150449851752004452406) (lf 117110136348821) (lf 117110136348821)) (node (lf 136901614280857) (lf 1130512367516958732) (lf 136901614280857) (lf 136901614280857)) (lf 195719848542276) (lf 3285391)) (node (node (lf 2214846491) (lf 128649974693946) (lf 2214846491) (lf 2214846491)) (node (lf 125908377182403) (lf 1130525563267301412) (lf 125908377182403) (lf 125908377182403)) (lf 132507192090855) (lf 15435874315))) (node (node (node (lf 1597603) (lf 864776894657544220) (lf 1597603) (lf 1597603)) (node (lf 1351817) (lf 15301640278) (lf 1351817) (lf 1351817)) (node (lf 14295916691) (lf 972859988790345750) (lf 14295916691) (lf 14295916691)) (lf 1148555360443678942)) (node (node (lf 1433735) (lf 116560312827956) (lf 1433735) (lf 1433735)) (node (lf 1974449) (lf 9150593986731289870426) (lf 1974449) (lf 1974449)) (lf 14832738461) (lf 3522871)) (node (node (lf 819738705199775878) (lf 8412670160794827784246) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 532509) (lf 1130525562193559572) (lf 532509) (lf 532509)) (lf 9076870067985174806694) (lf 3449251)) (node (node (lf 999903581552459926) (lf 1117024657037197370) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 98531217821735768159698950) (lf 1130512369530224682) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 202317723467824) (lf 7084252369413516525592))) (node (node (node (lf 73735) (lf 112160655638556) (lf 73735) (lf 73735)) (node (lf 11879669901) (lf 131956428636256) (lf 11879669901) (lf 11879669901)) (node (lf 9003002017000365523092) (lf 7969903271426765963326) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3383707)) (node (node (lf 9731940489) (lf 8486457135990288580660) (lf 9731940489) (lf 9731940489)) (node (lf 3557187621) (lf 9372026979807314968678) (lf 3557187621) (lf 3557187621)) (lf 1144037465621479630) (lf 3244369)) (node (node (lf 972861642219094152) (lf 954868679756480570) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 864796144030826654) (lf 1130493676758532122) (lf 864796144030826654) (lf 864796144030826654)) (lf 131407411962027) (lf 12080734260)) (node (node (lf 11476983971) (lf 954868679890862144) (lf 11476983971) (lf 11476983971)) (node (lf 8043708269824413548682) (lf 138002266783818) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 2056419) (lf 981868287690752024))) (node (node (node (lf 221195) (lf 1116978477548617756) (lf 221195) (lf 221195)) (node (lf 3154468903) (lf 139654620758136) (lf 3154468903) (lf 3154468903)) (lf 66526963769369) (lf 3326223)) (node (node (lf 7748434236364146507923) (lf 981884780365168694) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105015642742935) (lf 1130512367248523272) (lf 105015642742935) (lf 105015642742935)) (lf 15101296856) (lf 3408225)) (node (node (lf 981870491076804746) (lf 15704342586) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 4765294659) (lf 138000520839200) (lf 4765294659) (lf 4765294659)) (lf 1957999) (lf 119856096297018)) (node (node (lf 12148056197) (lf 9371927879724791709760) (lf 12148056197) (lf 12148056197)) (node (lf 8707854107422429315212) (lf 1130525565549002822) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 8523800679) (lf 126454038577176)))) (node (node (node (node (lf 1204357) (lf 8486313007608072929308) (lf 1204357) (lf 1204357)) (node (lf 11208532105) (lf 139651667968076) (lf 11208532105) (lf 11208532105)) (node (lf 62128917192781) (lf 7969741118750436147220) (lf 62128917192781) (lf 62128917192781)) (lf 2056411)) (node (node (lf 385035) (lf 12080070708) (lf 385035) (lf 385035)) (node (lf 1369155863667154990) (lf 1117012562409111638) (lf 1369155863667154990) (lf 1369155863667154990)) (lf 9224371956933029609626) (lf 3309863)) (node (node (lf 7822230220957885309074) (lf 12214517814) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 9150449853405433594008) (lf 1130534357749841932) (lf 9150449853405433594008) (lf 9150449853405433594008)) (lf 15369789637) (lf 3441009)) (node (node (lf 2080595991) (lf 1035947767908483130) (lf 2080595991) (lf 2080595991)) (node (lf 125908377182341) (lf 138001058676774) (lf 125908377182341) (lf 125908377182341)) (lf 140203773485263) (lf 119855827861590))) (node (node (node (lf 1409359877) (lf 1008892084880883740) (lf 1409359877) (lf 1409359877)) (node (lf 1515657) (lf 16643981398) (lf 1515657) (lf 1515657)) (node (lf 1531272257522516036) (lf 118759604551712) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 3162371)) (node (node (lf 1695919) (lf 125356405981236) (lf 1695919) (lf 1695919)) (node (lf 12953460881) (lf 8855473103149164445786) (lf 12953460881) (lf 12953460881)) (lf 69825498701915) (lf 3350935)) (node (node (lf 18143619768341) (lf 1035927976699150390) (lf 18143619768341) (lf 18143619768341)) (node (lf 69823350956091) (lf 1130493676490096662) (lf 69823350956091) (lf 69823350956091)) (lf 1974503) (lf 3187075)) (node (node (lf 35736342700049) (lf 116561118134336) (lf 35736342700049) (lf 35736342700049)) (node (lf 1035941177349128326) (lf 1130525563669954602) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 974931) (lf 8855139800492854706200))) (node (node (node (lf 1122439) (lf 123155772080156) (lf 1122439) (lf 1122439)) (node (lf 15906250893) (lf 128658162139236) (lf 15906250893) (lf 15906250893)) (node (lf 103367511432038939215151126) (lf 972885277557784644) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3260681)) (node (node (lf 1543675923) (lf 8265123228703135580212) (lf 1543675923) (lf 1543675923)) (node (lf 101716973625493) (lf 9372063014101892137072) (lf 101716973625493) (lf 101716973625493)) (lf 1144037465621381278) (lf 3424597)) (node (node (lf 50031738724379) (lf 1035933474257109050) (lf 50031738724379) (lf 50031738724379)) (node (lf 1144019320927797406) (lf 138001058578458) (lf 1144019320927797406) (lf 1144019320927797406)) (lf 9224435015574619766954) (lf 100064886734902)) (node (node (lf 15235113123) (lf 8855392024062220468288) (lf 15235113123) (lf 15235113123)) (node (lf 8634058124478159274122) (lf 1130511271360757822) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 1859763) (lf 1116976278525132824))) (node (node (node (lf 1269899) (lf 9150593952646429409308) (lf 1269899) (lf 1269899)) (node (lf 7449468967) (lf 981896874993303628) (lf 7449468967) (lf 7449468967)) (lf 136904298930329) (lf 3293463)) (node (node (lf 46732801155093) (lf 1053942375476838454) (lf 46732801155093) (lf 46732801155093)) (node (lf 9076653868811560468630) (lf 1130525561388253192) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 7181492323) (lf 3514795)) (node (node (lf 18143888236557) (lf 954875276826345530) (lf 18143888236557) (lf 18143888236557)) (node (lf 14161584323) (lf 138002265882656) (lf 14161584323) (lf 14161584323)) (lf 62129856929839) (lf 128652189450298)) (node (node (lf 15369412773) (lf 8634112159970596012096) (lf 15369412773) (lf 15369412773)) (node (lf 5436465223) (lf 1130534361910591562) (lf 5436465223) (lf 5436465223)) (lf 7986667575) (lf 139648178307096)))) (node (node (node (node (lf 1204359) (lf 100066027552796) (lf 1204359) (lf 1204359)) (node (lf 1450151) (lf 125358553464916) (lf 1450151) (lf 1450151)) (node (lf 12396716473473078771728) (lf 972858889278717972) (lf 12396716473473078771728) (lf 12396716473473078771728)) (lf 137455329968348)) (node (node (lf 1187979) (lf 1080962874132086836) (lf 1187979) (lf 1187979)) (node (lf 1369155863667154960) (lf 1144037459110920278) (lf 1369155863667154960) (lf 1369155863667154960)) (lf 14832853205) (lf 3178801)) (node (node (lf 47832447000599) (lf 126456051843126) (lf 47832447000599) (lf 47832447000599)) (node (lf 3959775259) (lf 1130493676355878932) (lf 3959775259) (lf 3959775259)) (lf 61029808365607) (lf 3391859)) (node (node (lf 6375596055) (lf 1080987063388209210) (lf 6375596055) (lf 6375596055)) (node (lf 1026937276495052932) (lf 137999850012710) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 8855513644349823500462) (lf 1035947770123173978))) (node (node (node (lf 2483200005) (lf 1144000075715264540) (lf 2483200005) (lf 2483200005)) (node (lf 10994520702000933650442) (lf 126458467762266) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 119311307530389) (lf 8781505954281794551846) (lf 119311307530389) (lf 119311307530389)) (lf 3227907)) (node (node (lf 3288473613) (lf 136351522422836) (lf 3288473613) (lf 3288473613)) (node (lf 3691421747) (lf 9371999951612480929882) (lf 3691421747) (lf 3691421747)) (lf 105785658228184424664121374) (lf 3227975)) (node (node (lf 48930482233353) (lf 9371927874227233570870) (lf 48930482233353) (lf 48930482233353)) (node (lf 69823216705591) (lf 138001058545686) (lf 69823216705591) (lf 69823216705591)) (lf 2040049) (lf 3383707)) (node (node (lf 87046201075363972919820304) (lf 125357211287616) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 58829979639883) (lf 1130512369932877872) (lf 58829979639883) (lf 58829979639883)) (lf 1666396739890462770) (lf 810731501582188568))) (node (node (node (lf 1122313) (lf 131951865233436) (lf 1122313) (lf 1122313)) (node (lf 129754184630412) (lf 128658296356966) (lf 129754184630412) (lf 129754184630412)) (lf 66526426882133) (lf 3244301)) (node (node (lf 5570256915) (lf 8855446060660679245876) (lf 5570256915) (lf 5570256915)) (node (lf 1098979476296204436) (lf 1130488177992351752) (lf 1098979476296204436) (lf 1098979476296204436)) (lf 53332689952801) (lf 3408215)) (node (node (lf 85231410240267290920763402) (lf 1144019866924613690) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 35738356162593) (lf 1130514567479771162) (lf 35738356162593) (lf 35738356162593)) (lf 15906726093) (lf 981884783653765174)) (node (node (lf 1315106070263537698) (lf 1035933474257289280) (lf 1315106070263537698) (lf 1315106070263537698)) (node (lf 1495239061920104516) (lf 1130525565012131902) (lf 1495239061920104516) (lf 1495239061920104516)) (lf 2007269) (lf 864774697110732824))) (node (node (node (lf 9887580933094851559428) (lf 9150638988642703196188) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 12819243183) (lf 8486511192379956658252) (lf 12819243183) (lf 12819243183)) (lf 136354006204568) (lf 3244315)) (node (node (lf 117108525670547) (lf 105565330604086) (lf 117108525670547) (lf 117108525670547)) (node (lf 12953526455) (lf 1130488178260787212) (lf 12953526455) (lf 12953526455)) (lf 15772475619) (lf 3457381)) (node (node (lf 86322065875085) (lf 1144026463994478650) (lf 86322065875085) (lf 86322065875085)) (node (lf 15235342531) (lf 1130494776941264932) (lf 15235342531) (lf 15235342531)) (lf 69826438324327) (lf 12885426187)) (node (node (lf 56628540137507) (lf 9371999937318829768768) (lf 56628540137507) (lf 56628540137507)) (node (lf 6375989323) (lf 1130534363252768862) (lf 6375989323) (lf 6375989323)) (lf 17114783927) (lf 8634031073187070640152))))) (node (node (node (node (node (lf 548869) (lf 8634112137980363456536) (lf 548869) (lf 548869)) (node (lf 88859811120685952352403462) (lf 13690912844) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 13893198023) (lf 972878683709308936) (lf 13893198023) (lf 13893198023)) (lf 25233924214)) (node (node (lf 112710479126669) (lf 7527091336166825705524) (lf 112710479126669) (lf 112710479126669)) (node (lf 12819226791) (lf 1080980466318360660) (lf 12819226791) (lf 12819226791)) (lf 1558297154224275530) (lf 3178789)) (node (node (lf 117110136316053) (lf 8265006136212335362102) (lf 117110136316053) (lf 117110136316053)) (node (lf 136902151184565) (lf 1130500272888872972) (lf 136902151184565) (lf 136902151184565)) (lf 8634112179769926238370) (lf 3441003)) (node (node (lf 990878240020267148) (lf 119852807929914) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 55531042086981) (lf 1130512369127571492) (lf 55531042086981) (lf 55531042086981)) (lf 110620845065368920025317422) (lf 13691347020))) (node (node (node (lf 1597579) (lf 8264961085922410414108) (lf 1597579) (lf 1597579)) (node (lf 11879620745) (lf 139652204838996) (lf 11879620745) (lf 11879620745)) (node (lf 5839151171) (lf 855785094336987158) (lf 5839151171) (lf 5839151171)) (lf 140204310388927)) (node (node (lf 1433739) (lf 8633941016587685855284) (lf 1433739) (lf 1433739)) (node (lf 132504104607919) (lf 8486511200076538052698) (lf 132504104607919) (lf 132504104607919)) (lf 15101304989) (lf 3391797)) (node (node (lf 84023517546408279781031942) (lf 918834385313693750) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 483381) (lf 1130512368053829652) (lf 483381) (lf 483381)) (lf 16040911047) (lf 3375481)) (node (node (lf 12819095703) (lf 1144040757645852730) (lf 12819095703) (lf 12819095703)) (node (lf 12027736546106338197510) (lf 138001058709546) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 62129856716849) (lf 1053968763756265483))) (node (node (node (lf 11074183301) (lf 8855301932278463594524) (lf 11074183301) (lf 11074183301)) (node (lf 15771984035) (lf 125359358771296) (lf 15771984035) (lf 15771984035)) (node (lf 121510330671253) (lf 107764488208452) (lf 121510330671253) (lf 121510330671253)) (lf 3482023)) (node (node (lf 3288604689) (lf 8486421107193269551156) (lf 3288604689) (lf 3288604689)) (node (lf 12148170899) (lf 8855491124144743727206) (lf 12148170899) (lf 12148170899)) (lf 140202833862815) (lf 3391821)) (node (node (lf 119309428007063) (lf 9372026953419035902006) (lf 119309428007063) (lf 119309428007063)) (node (lf 140200686117047) (lf 1130525562327777302) (lf 140200686117047) (lf 140200686117047)) (lf 1630363545429098538) (lf 819754097556504628)) (node (node (lf 2886000675) (lf 139650862661696) (lf 2886000675) (lf 2886000675)) (node (lf 129207314784459) (lf 1130534360165761072) (lf 129207314784459) (lf 129207314784459)) (lf 2056439) (lf 864774695634288664))) (node (node (node (lf 1188963496839159814) (lf 8855392004271011168284) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 3288719399) (lf 139653681234026) (lf 3288719399) (lf 3288719399)) (lf 66526963769429) (lf 3244303)) (node (node (lf 10403111059) (lf 918834384642457654) (lf 10403111059) (lf 10403111059)) (node (lf 11437512780695877238806) (lf 1130500272620437512) (lf 11437512780695877238806) (lf 11437512780695877238806)) (lf 123709958095064) (lf 3490139)) (node (node (lf 120407060603027) (lf 15033172026) (lf 120407060603027) (lf 120407060603027)) (node (lf 12953567408) (lf 137999715434528) (lf 12953567408) (lf 12953567408)) (lf 15906676941) (lf 1138746)) (node (node (lf 125906229436579) (lf 8412697187890150195264) (lf 125906229436579) (lf 125906229436579)) (node (lf 121509793800333) (lf 1130534361507938372) (lf 121509793800333) (lf 121509793800333)) (lf 8121147495) (lf 10201251864)))) (node (node (node (node (lf 548899) (lf 7084360458003596869660) (lf 548899) (lf 548899)) (node (lf 8486322024707295297670) (lf 128656551526476) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 16040714439) (lf 7969669061156398088212) (lf 16040714439) (lf 16040714439)) (lf 1121531563521802424)) (node (node (lf 13758603405) (lf 8633895980591412068404) (lf 13758603405) (lf 13758603405)) (node (lf 1450033) (lf 1035947767908483158) (lf 1450033) (lf 1450033)) (lf 122610245066907) (lf 3211559)) (node (node (lf 117110136283269) (lf 9371810780636921724982) (lf 117110136283269) (lf 117110136283269)) (node (lf 12953526425) (lf 1130514566540247052) (lf 12953526425) (lf 12953526425)) (lf 195719848542244) (lf 3309935)) (node (node (lf 2214846487) (lf 131948912230458) (lf 2214846487) (lf 2214846487)) (node (lf 125908377247941) (lf 1130534359360454692) (lf 125908377247941) (lf 125908377247941)) (lf 140203907735787) (lf 15704612970))) (node (node (node (lf 7158066364012550996100) (lf 10469457948) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12416589961) (lf 15435874390) (lf 12416589961) (lf 12416589961)) (node (lf 14698569923) (lf 7969849208440028119066) (lf 14698569923) (lf 14698569923)) (lf 1148555360443678910)) (node (node (lf 1695879) (lf 12080300084) (lf 1695879) (lf 1695879)) (node (lf 12953460881) (lf 9371954915616207143002) (lf 12953460881) (lf 12953460881)) (lf 8265136760400524181660) (lf 3391803)) (node (node (lf 819742003801809030) (lf 8855392018564662329398) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 434205) (lf 1130534358286712852) (lf 434205) (lf 434205)) (lf 16175128805) (lf 3473785)) (node (node (lf 35736342732825) (lf 1144046255204073530) (lf 35736342732825) (lf 35736342732825)) (node (lf 113263053914246) (lf 1130514568553513002) (lf 113263053914246) (lf 113263053914246)) (lf 16175194289) (lf 85772107743256))) (node (node (node (lf 188423) (lf 116558702215196) (lf 188423) (lf 188423)) (node (lf 11476967565) (lf 136354475212896) (lf 11476967565) (lf 11476967565)) (node (lf 9003002018649834291348) (lf 1071961172301447230) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3178761)) (node (node (lf 11879456909) (lf 8855392017465150701620) (lf 11879456909) (lf 11879456909)) (node (lf 3557072917) (lf 9372063008604333998182) (lf 3557072917) (lf 3557072917)) (lf 1008928926708908190) (lf 3342673)) (node (node (lf 972878684850667668) (lf 105558888153146) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 1144019871287656622) (lf 1130494776270176282) (lf 1144019871287656622) (lf 1144019871287656622)) (lf 131407411765419) (lf 1026919680415924276)) (node (node (lf 12013854883) (lf 8265096213702441074752) (lf 12013854883) (lf 12013854883)) (node (lf 8634004080183119200394) (lf 16845832272) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 2056403) (lf 1008889885857628184))) (node (node (node (lf 352267) (lf 8855419025868775440412) (lf 352267) (lf 352267)) (node (lf 4228243499) (lf 954875276960628812) (lf 4228243499) (lf 4228243499)) (lf 136904298930389) (lf 3162391)) (node (node (lf 1220629) (lf 1008906378532044854) (lf 1220629) (lf 1220629)) (node (lf 9076653869361651925158) (lf 1130514566271811592) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 1859683) (lf 3440993)) (node (node (lf 981871590588432522) (lf 16107044922) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 5033746499) (lf 16845832224) (lf 5033746499) (lf 5033746499)) (lf 62129856929895) (lf 123154631229498)) (node (node (lf 15369412773) (lf 8412724209487914467392) (lf 15369412773) (lf 15369412773)) (node (lf 1062970472097415308) (lf 1130534361642156102) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 8523800663) (lf 128653061865496)))) (node (node (node (node (lf 1335429) (lf 8633886960198017777692) (lf 1335429) (lf 1335429)) (node (lf 1368229) (lf 14227783764) (lf 1368229) (lf 1368229)) (node (lf 12396644407632502292496) (lf 7969786154746709934100) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 2056429)) (node (node (lf 253959) (lf 918833285130829876) (lf 253959) (lf 253959)) (node (lf 1369155862660497424) (lf 1144034160575987798) (lf 1369155862660497424) (lf 1369155862660497424)) (lf 9224362949183415074970) (lf 3162411)) (node (node (lf 7822230218758660702340) (lf 119858981978166) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 4228341803) (lf 1130485979774369812) (lf 4228341803) (lf 4228341803)) (lf 9003074083391570215076) (lf 3457393)) (node (node (lf 4228112411) (lf 1053962166686400570) (lf 4228112411) (lf 4228112411)) (node (lf 1026937276964839618) (lf 1130507971215212582) (lf 1026937276964839618) (lf 1026937276964839618)) (lf 140203773452495) (lf 123151745466379))) (node (node (node (lf 2483101701) (lf 1035913683047759900) (lf 2483101701) (lf 2483101701)) (node (lf 828759099600830600) (lf 17046683734) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 1531272257522515988) (lf 7969849213937586257956) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 3187075)) (node (node (lf 7600842271574581133446) (lf 126455917625396) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 16174817457) (lf 9371981937213971415130) (lf 16174817457) (lf 16174817457)) (lf 69825498701911) (lf 3547567)) (node (node (lf 13745439023113) (lf 1080963973643943990) (lf 13745439023113) (lf 13745439023113)) (node (lf 35738356211759) (lf 1130494776001740822) (lf 35738356211759) (lf 35738356211759)) (lf 2040039) (lf 3219847)) (node (node (lf 53330676293657) (lf 12885606464) (lf 53330676293657) (lf 53330676293657)) (node (lf 1663051) (lf 1130534359763107882) (lf 1663051) (lf 1663051)) (lf 811091) (lf 810731499703140376))) (node (node (node (lf 1237127) (lf 125354795368476) (lf 1237127) (lf 1237127)) (node (lf 15906152589) (lf 131956697071716) (lf 15906152589) (lf 15906152589)) (lf 103367511405016791359471638) (lf 3293449)) (node (node (lf 1812111379) (lf 8486484157588052852788) (lf 1812111379) (lf 1812111379)) (node (lf 1098979476296319140) (lf 1130480481410842632) (lf 1098979476296319140) (lf 1098979476296319140)) (lf 1144036915530023070) (lf 3473749)) (node (node (lf 50029859659795) (lf 1053947873035026490) (lf 50029859659795) (lf 50029859659795)) (node (lf 1581121) (lf 1130507970409906202) (lf 1581121) (lf 1581121)) (lf 9224444022773874507946) (lf 864791188308672523)) (node (node (lf 8338730055520019054755) (lf 9371900858127027437632) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1679437) (lf 1130512370872401982) (lf 1679437) (lf 1679437)) (lf 1728691) (lf 1143997876692008984))) (node (node (node (lf 1400971) (lf 8634112140179386712092) (lf 1400971) (lf 1400971)) (node (lf 7449600047) (lf 8265123241897275113548) (lf 7449600047) (lf 7449600047)) (lf 136354476007636) (lf 3326231)) (node (node (lf 46732801187861) (lf 1080963973643714614) (lf 46732801187861) (lf 46732801187861)) (node (lf 106115288719541) (lf 1130534357481406472) (lf 106115288719541) (lf 106115288719541)) (lf 15772459235) (lf 3375461)) (node (node (lf 2214830107) (lf 981896874993221690) (lf 2214830107) (lf 2214830107)) (node (lf 15235326147) (lf 16844980256) (lf 15235326147) (lf 15235326147)) (lf 69826572574823) (lf 136348770959418)) (node (node (lf 15369281669) (lf 8855473088855513284672) (lf 15369281669) (lf 15369281669)) (node (lf 6376005711) (lf 138003608223824) (lf 6376005711) (lf 6376005711)) (lf 17114800375) (lf 7822338305145354944536)))) (node (node (node (node (lf 1335431) (lf 7527091322972686172188) (lf 1335431) (lf 1335431)) (node (lf 12416508041) (lf 126458065109076) (lf 12416508041) (lf 12416508041)) (node (lf 1728595) (lf 972859988789952534) (lf 1728595) (lf 1728595)) (lf 69826438225983)) (node (node (lf 1302673) (lf 105565196386356) (lf 1302673) (lf 1302673)) (node (lf 1450159) (lf 1053968763756265558) (lf 1450159) (lf 1450159)) (lf 14832853197) (lf 3211569)) (node (node (lf 47832446984211) (lf 128655075131446) (lf 47832446984211) (lf 47832446984211)) (node (lf 34638576050203) (lf 1130494775867523092) (lf 34638576050203) (lf 34638576050203)) (lf 65428391780391) (lf 3424627)) (node (node (lf 6375858207) (lf 1144037459110920250) (lf 6375858207) (lf 6375858207)) (node (lf 1026937276964839556) (lf 1130522264866586662) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 9372026984762365821102) (lf 1053962166686400519))) (node (node (node (lf 9463472261) (lf 105563585773596) (lf 9463472261) (lf 9463472261)) (node (lf 10994736874783047434250) (lf 128657491050586) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 117112149942421) (lf 7969849220534656024624) (lf 117112149942421) (lf 117112149942421)) (lf 3252619)) (node (node (lf 5435957261) (lf 139650057355316) (lf 5435957261) (lf 5435957261)) (node (lf 3959857203) (lf 9372026973210245202010) (lf 3959857203) (lf 3959857203)) (lf 105785658223678075989245982) (lf 3260743)) (node (node (lf 84122774184073) (lf 8855446061760190873654) (lf 84122774184073) (lf 84122774184073)) (node (lf 69823216705583) (lf 1130507970141470742) (lf 69823216705583) (lf 69823216705583)) (lf 136355549855972) (lf 3408255)) (node (node (lf 87046201075363972919787536) (lf 126456722931776) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 58829979607107) (lf 1130514568956166192) (lf 58829979607107) (lf 58829979607107)) (lf 2023669) (lf 8264952076524132401176))) (node (node (node (lf 13745036271621) (lf 136349911810076) (lf 13745036271621) (lf 13745036271621)) (node (lf 129753781928076) (lf 131956831289446) (lf 129753781928076) (lf 129753781928076)) (lf 48934106603545) (lf 3260685)) (node (node (lf 10134659219) (lf 8855473082258443518004) (lf 10134659219) (lf 10134659219)) (node (lf 1499191) (lf 137997836353544) (lf 1499191) (lf 1499191)) (lf 1585320401457315920) (lf 3359067)) (node (node (lf 85232590831888008332066826) (lf 13690830906) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 4362477601) (lf 137999044706330) (lf 4362477601) (lf 4362477601)) (lf 1941739) (lf 1053942377691824182)) (node (node (lf 1315106069256880132) (lf 1053947873035206720) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 1495237412451287052) (lf 1130534361105285182) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 2007253) (lf 8633941001194523066392))) (node (node (node (lf 81000833945388945089052676) (lf 9371999917527620468764) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 16040468655) (lf 9371981929517390020684) (lf 16040468655) (lf 16040468655)) (lf 136354476007576) (lf 3178785)) (node (node (lf 117110136283283) (lf 7527136373262611120182) (lf 117110136283283) (lf 117110136283283)) (node (lf 12416639129) (lf 137998104789004) (lf 12416639129) (lf 12416639129)) (lf 15504007363) (lf 3506533)) (node (node (lf 121506572181645) (lf 1008922871206674490) (lf 121506572181645) (lf 121506572181645)) (node (lf 14161633475) (lf 1130496975964553252) (lf 14161633475) (lf 14161633475)) (lf 61030076833871) (lf 981890277923356679)) (node (node (lf 10846928735012479320070) (lf 9150666030031676768320) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 7449731147) (lf 7969660047360073564168) (lf 7449731147) (lf 7449731147)) (lf 16577781943) (lf 8855392002071987912728))))) (node (node (node (node (node (lf 286731) (lf 9372026936926361485336) (lf 286731) (lf 286731)) (node (lf 15503515811) (lf 119860458373196) (lf 15503515811) (lf 15503515811)) (node (lf 14966972619) (lf 7969849198544423469064) (lf 14966972619) (lf 14966972619)) (lf 206716307161176)) (node (node (lf 13758505101) (lf 8043600170231632674868) (lf 13758505101) (lf 13758505101)) (node (lf 16040452263) (lf 1117009263874195540) (lf 16040452263) (lf 16040452263)) (lf 1558297154224275482) (lf 3195173)) (node (node (lf 99516339626117) (lf 8412580088802280210486) (lf 99516339626117) (lf 99516339626117)) (node (lf 12416622745) (lf 138001058463756) (lf 12416622745) (lf 12416622745)) (lf 1876069) (lf 3457387)) (node (node (lf 120956816359564) (lf 123151745466426) (lf 120956816359564) (lf 120956816359564)) (node (lf 117111747289283) (lf 1130514568150859812) (lf 117111747289283) (lf 117111747289283)) (lf 110621361578709332567638062) (lf 14228217940))) (node (node (node (lf 1335443) (lf 8412535038512355262492) (lf 1335443) (lf 1335443)) (node (lf 12416491657) (lf 14630469718) (lf 12416491657) (lf 12416491657)) (node (lf 14698586323) (lf 972878684648833046) (lf 14698586323) (lf 14698586323)) (lf 140204310257855)) (node (node (lf 1695883) (lf 8855301945472603127860) (lf 1695883) (lf 1695883)) (node (lf 1581233) (lf 8634085152666482901082) (lf 1581233) (lf 1581233)) (lf 14832804045) (lf 3522869)) (node (node (lf 6715326495144419672198) (lf 8043699250522946633782) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 483357) (lf 1130514567077117972) (lf 483357) (lf 483357)) (lf 16040911015) (lf 3408249)) (node (node (lf 14966579351) (lf 1080992560946430010) (lf 14966579351) (lf 14966579351)) (node (lf 12027736550504384708614) (lf 1130507971483648042) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 202317723713616) (lf 1144040757645852683))) (node (node (node (lf 13221666949) (lf 9150449837458353291292) (lf 13221666949) (lf 13221666949)) (node (lf 1053937981793255562) (lf 126458870415456) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 9003002018649834406084) (lf 111063023091786) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3514795)) (node (node (lf 5436088337) (lf 9371864822732938641460) (lf 5436088337) (lf 5436088337)) (node (lf 819754100241744018) (lf 9150639029324633423974) (lf 819754100241744018) (lf 819754100241744018)) (lf 140202699612367) (lf 3178833)) (node (node (lf 119309428007061) (lf 9372062982216054931510) (lf 119309428007061) (lf 119309428007061)) (node (lf 140200686117039) (lf 1130534358420930582) (lf 140200686117039) (lf 140200686117039)) (lf 1630363545428901930) (lf 98965375107124)) (node (node (lf 11208532131) (lf 918839882871832640) (lf 11208532131) (lf 11208532131)) (node (lf 120410416439491) (lf 138001461477438) (lf 120410416439491) (lf 120410416439491)) (lf 2023635) (lf 10201022488))) (node (node (node (lf 684626317392527492) (lf 1035913683047989276) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 4228259887) (lf 136355548954736) (lf 4228259887) (lf 4228259887)) (lf 53332287332377) (lf 3260687)) (node (node (lf 12013756563) (lf 954863182198292534) (lf 12013756563) (lf 12013756563)) (node (lf 105015777091751) (lf 138001058430984) (lf 105015777091751) (lf 105015777091751)) (lf 15101313244) (lf 3277151)) (node (node (lf 711654513434574986) (lf 15301640250) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 12953518256) (lf 137999849668640) (lf 12953518256) (lf 12953518256)) (lf 1941733) (lf 112159514787898)) (node (node (lf 1482917) (lf 8486484164185122619456) (lf 1482917) (lf 1482917)) (node (lf 130305886822541) (lf 1130514570432561222) (lf 130305886822541) (lf 130305886822541)) (lf 8121147479) (lf 123155503644696)))) (node (node (node (node (lf 77978150488493595035746308) (lf 98966515908636) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11879637157) (lf 131955086458956) (lf 11879637157) (lf 11879637157)) (node (lf 16040845519) (lf 972858889278324756) (lf 16040845519) (lf 16040845519)) (lf 2089211)) (node (node (lf 7526974222789667537028) (lf 8855256909476329340980) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 62126769446929) (lf 1053962166686400598) (lf 62126769446929) (lf 62126769446929)) (lf 9224371956933029675210) (lf 3227943)) (node (node (lf 6641530511650192507012) (lf 112162400469046) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 16711688377) (lf 137998105182220) (lf 16711688377) (lf 16711688377)) (lf 1603336999258325028) (lf 3375473)) (node (node (lf 4228128799) (lf 139646433148986) (lf 4228128799) (lf 4228128799)) (node (lf 117111747289221) (lf 1130496976098770982) (lf 117111747289221) (lf 117111747289221)) (lf 140203907735783) (lf 981896878281670732))) (node (node (node (lf 1089541) (lf 918820090991296540) (lf 1089541) (lf 1089541)) (node (lf 1515697) (lf 15704342614) (lf 1515697) (lf 1515697)) (node (lf 14698569875) (lf 972862187813601306) (lf 14698569875) (lf 14698569875)) (lf 1148555360443547838)) (node (node (lf 1433759) (lf 119858847760436) (lf 1433759) (lf 1433759)) (node (lf 16174817457) (lf 8634103167064992415834) (lf 16174817457) (lf 16174817457)) (lf 1826911) (lf 3244351)) (node (node (lf 819742003734659206) (lf 981884780365398070) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1564735) (lf 1130488178931875862) (lf 1564735) (lf 1564735)) (lf 1892581) (lf 3506553)) (node (node (lf 53328528777241) (lf 1144050653250650170) (lf 53328528777241) (lf 53328528777241)) (node (lf 1035941177349128326) (lf 138000118448170) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 132507124990128) (lf 8486204919017992585240))) (node (node (node (lf 319495) (lf 10469687324) (lf 319495) (lf 319495)) (node (lf 15906201741) (lf 139653010145376) (lf 15906201741) (lf 15906201741)) (node (lf 52232775721031) (lf 8191327250706466537534) (lf 52232775721031) (lf 52232775721031)) (lf 3211529)) (node (node (lf 11879456905) (lf 1008905279020646452) (lf 11879456905) (lf 11879456905)) (node (lf 1387137825643986964) (lf 9150666053121420951658) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 1144037465621479582) (lf 3375445)) (node (node (lf 1269787) (lf 981890277923356730) (lf 1269787) (lf 1269787)) (node (lf 1144019871287656606) (lf 1130496975293464602) (lf 1144019871287656606) (lf 1144019871287656606)) (lf 9224444023324234498250) (lf 1053941278180196404)) (node (node (lf 15235080355) (lf 8412670166292385923136) (lf 15235080355) (lf 15235080355)) (node (lf 8634058124478226456714) (lf 138003608961118) (lf 8634058124478226456714) (lf 8634058124478226456714)) (lf 2056371) (lf 1053925882802421784))) (node (node (node (lf 614411) (lf 9150566931048665137180) (lf 614411) (lf 614411)) (node (lf 7449468971) (lf 8486457149184428113996) (lf 7449468971) (lf 7449468971)) (lf 123709622493337) (lf 3227927)) (node (node (lf 29139004497941) (lf 1026920777309962294) (lf 29139004497941) (lf 29139004497941)) (node (lf 9076653869361651925142) (lf 137997836746760) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 6913040483) (lf 3473761)) (node (node (lf 1286173) (lf 16643981370) (lf 1286173) (lf 1286173)) (node (lf 13356277955) (lf 138001460477984) (lf 13356277955) (lf 13356277955)) (lf 69826572574827) (lf 126452897726522)) (node (node (lf 15369281669) (lf 9150593972437638709312) (lf 15369281669) (lf 15369281669)) (node (lf 1695823) (lf 138002265931850) (lf 1695823) (lf 1695823)) (lf 8523800631) (lf 131951596797976)))) (node (node (node (node (lf 1597573) (lf 8855247889082935050268) (lf 1597573) (lf 1597573)) (node (lf 12416589991) (lf 119860995244116) (lf 12416589991) (lf 12416589991)) (node (lf 12396716465226540220432) (lf 972878684514615316) (lf 12396716465226540220432) (lf 12396716465226540220432)) (lf 2056413)) (node (node (lf 385055) (lf 1008905279020417076) (lf 385055) (lf 385055)) (node (lf 11216124835161333678096) (lf 1053965465221333078) (lf 11216124835161333678096) (lf 11216124835161333678096)) (lf 9224371956382669815962) (lf 3195179)) (node (node (lf 7822230220957885309060) (lf 123157516910646) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 4228341787) (lf 1130488178797658132) (lf 4228341787) (lf 4228341787)) (lf 1892455) (lf 3482023)) (node (node (lf 6375596059) (lf 1080983764853276730) (lf 6375596059) (lf 6375596059)) (node (lf 954875284410613892) (lf 1130512369261789222) (lf 954875284410613892) (lf 954875284410613892)) (lf 9372026984762366017742) (lf 126450683002891))) (node (node (node (lf 4630585349) (lf 1053928081825677340) (lf 4630585349) (lf 4630585349)) (node (lf 1400875) (lf 123159932829786) (lf 1400875) (lf 1400875)) (node (lf 1531270608053633044) (lf 8781505953182282924068) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3195139)) (node (node (lf 1140957193) (lf 128654940913716) (lf 1140957193) (lf 1140957193)) (node (lf 132504104607889) (lf 8855491117547673960538) (lf 132504104607889) (lf 132504104607889)) (lf 69825364451415) (lf 3162439)) (node (node (lf 18143619768329) (lf 1144014369366655030) (lf 18143619768329) (lf 18143619768329)) (node (lf 69823350956087) (lf 1130496975025029142) (lf 69823350956087) (lf 69823350956087)) (lf 1974501) (lf 3416479)) (node (node (lf 87045020344130017658339344) (lf 119859653066816) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 50032947060803) (lf 138001058758704) (lf 50032947060803) (lf 50032947060803)) (lf 811059) (lf 7084360455804573614104))) (node (node (node (lf 1368199) (lf 126454307012636) (lf 1368199) (lf 1368199)) (node (lf 96768433094796) (lf 136354743648356) (lf 96768433094796) (lf 96768433094796)) (lf 1777753) (lf 3178765)) (node (node (lf 1812127763) (lf 8855419039062914973748) (lf 1812127763) (lf 1812127763)) (node (lf 1098979476296319124) (lf 1130484879457419272) (lf 1098979476296319124) (lf 1098979476296319124)) (lf 1843297) (lf 3490133)) (node (node (lf 50031738740763) (lf 1080969471201902650) (lf 50031738740763) (lf 50031738740763)) (node (lf 4362592305) (lf 1130511268944838682) (lf 4362592305) (lf 4362592305)) (lf 16175177963) (lf 12214951990)) (node (node (lf 1351717) (lf 1008911876090413120) (lf 1351717) (lf 1351717)) (node (lf 44535388921925) (lf 1130514569895690302) (lf 44535388921925) (lf 44535388921925)) (lf 9224480056518695862450) (lf 105563317338136))) (node (node (node (lf 1663115) (lf 8855473069064303984668) (lf 1663115) (lf 1663115)) (node (lf 11879702699) (lf 8634058123372137234508) (lf 11879702699) (lf 11879702699)) (lf 123159866671256) (lf 3162395)) (node (node (lf 99516071190675) (lf 1116992771199549494) (lf 99516071190675) (lf 99516071190675)) (node (lf 12416639157) (lf 1130484879725854732) (lf 12416639157) (lf 12416639157)) (lf 15369789635) (lf 3391845)) (node (node (lf 1946378261) (lf 1035940071326974010) (lf 1946378261) (lf 1946378261)) (node (lf 13624729795) (lf 138003608223776) (lf 13624729795) (lf 13624729795)) (lf 69826572574799) (lf 12885426183)) (node (node (lf 125906229436549) (lf 8855491103254022799424) (lf 125906229436549) (lf 125906229436549)) (node (lf 7449747535) (lf 138004682096720) (lf 7449747535) (lf 7449747535)) (lf 16712130743) (lf 8412670144302153367576)))) (node (node (node (node (lf 1597575) (lf 7822239228152575868956) (lf 1597575) (lf 1597575)) (node (lf 1515687) (lf 128657088397396) (lf 1515687) (lf 1515687)) (node (lf 5839167571) (lf 7969732112650693017622) (lf 5839167571) (lf 5839167571)) (lf 1720444884563640414)) (node (node (lf 1433745) (lf 7822284277342989189172) (lf 1433745) (lf 1433745)) (node (lf 16174686383) (lf 1144040757645852758) (lf 16174686383) (lf 16174686383)) (lf 14832853149) (lf 3244337)) (node (node (lf 84022336846697872777953286) (lf 131953610063926) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 32439015923739) (lf 1130496974890811412) (lf 32439015923739) (lf 32439015923739)) (lf 61029808136231) (lf 3473779)) (node (node (lf 10671579287) (lf 1053967664244621370) (lf 10671579287) (lf 10671579287)) (node (lf 1630279) (lf 1130525563401519142) (lf 1630279) (lf 1630279)) (lf 9372026984762097385646) (lf 1080983766665396314))) (node (node (node (lf 10000343173) (lf 7822284264148849655836) (lf 10000343173) (lf 10000343173)) (node (lf 10994736881380318601226) (lf 131956025983066) (lf 10994736881380318601226) (lf 10994736881380318601226)) (node (lf 121510599237829) (lf 8781505959779352690736) (lf 121510599237829) (lf 121510599237829)) (lf 3293443)) (node (node (lf 2214731785) (lf 7822338320538517733428) (lf 2214731785) (lf 2214731785)) (node (lf 3959873587) (lf 9372063002007264231514) (lf 3959873587) (lf 3959873587)) (lf 140202833862875) (lf 3293511)) (node (node (lf 101715094462613) (lf 8634112154473037873206) (lf 101715094462613) (lf 101715094462613)) (node (lf 96111964126363120197550110) (lf 1130512368188047382) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 61030076604459) (lf 3441023)) (node (node (lf 1335331) (lf 128655746220096) (lf 1335331) (lf 1335331)) (node (lf 99739700883462732043010058) (lf 138000521101360) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 2007267) (lf 8486313005409049673752))) (node (node (node (lf 9739988966106397196292) (lf 139648446742556) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 129754184581260) (lf 139653412798566) (lf 129754184581260) (lf 129754184581260)) (lf 66526963769431) (lf 3293453)) (node (node (lf 10403094675) (lf 9372026952319524274228) (lf 10403094675) (lf 10403094675)) (node (lf 34638307581975) (lf 1130493675550572552) (lf 34638307581975) (lf 34638307581975)) (lf 1585320401457315872) (lf 3391835)) (node (node (lf 85232590957989897477251082) (lf 14227767354) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 106115691389105) (lf 1130522264061280282) (lf 106115691389105) (lf 106115691389105)) (lf 16175177957) (lf 1144014369366392843)) (node (node (lf 1315106070263537668) (lf 1080969471202082880) (lf 1315106070263537668) (lf 1315106070263537668)) (node (lf 1495239061920055308) (lf 138001863278660) (lf 1495239061920055308) (lf 1495239061920055308)) (lf 2007221) (lf 9150449835259330035736))) (node (node (node (lf 9887797105876965343236) (lf 9372026939125384740892) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 11745452199) (lf 1026937269984608340) (lf 11745452199) (lf 11745452199)) (lf 1117015867454554264) (lf 3211553)) (node (node (lf 99516339658901) (lf 7822284278442500816950) (lf 99516339658901) (lf 99516339658901)) (node (lf 16711622839) (lf 1130493675819008012) (lf 16711622839) (lf 16711622839)) (lf 15504007331) (lf 3408231)) (node (node (lf 86321998758028) (lf 1053958868151468090) (lf 86321998758028) (lf 86321998758028)) (node (lf 15235375299) (lf 1130500274499485732) (lf 15235375299) (lf 15235375299)) (lf 69826438324303) (lf 1053947873035026439)) (node (node (lf 10847144907794593103878) (lf 9372026958916594040896) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 6375989319) (lf 7969669054559328321544) (lf 6375989319) (lf 6375989319)) (lf 1144050661371723958) (lf 9150539907251877609496))))))
set_option maxRecDepth 524288 in
private def p30530 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1a8c04d4d438cde047a6a0c0d101ae33ec5a74d3f96b2324c5ad4d3d80be000408f4d3b852e026269cc7350d3934de69980989a43348404c49f78e4619ba4fac6110c1e27fc4fb857b13e934d62288b3a9a6719bc698c7230cc934863338c8b9916047a351c2151a410a5e33482970c821a8a697cd2d16c2066c5974d2d8326065c5a24d2b800a0e92694c53f1681349e035806d169d349606480c115dd348e5a78193166d348630a828500e21aac12c4d1f809a00d405f81371a3b017c68dc0991997332c3264d1988a2049268bc21f174933e6307809d19811aae3088d16841f1854308820f00e21aac043828519f2096468bc1cb048d33e60438cdb17a133a628b83aa99b7183c1af82e70699021e66d808699cb0b741aa8d14810f1aac5c68ba10382013c1078071010e183c6728bc504f6092c5da806d04d633e4674835306a20b741af81fd0d1e1c8c6618665016a0fbc04c4ce9841e092c5da826b00da013c30781a917f6331c04c86650c7a1a3c66a82dd19d133e66728bc516f2183c05f8af519f2069468b8ce999d20d3268bc5cf0b8a08b41784cf984f6183c153835099cb1aac5c68ba10382083c03886150c220a3412c8281048e009c67d8b6300d6339465b80c516f133961408611041e01c4123801d010e0fbc66380b503522fea65bc265009e183c04c8ccf0cca0d5431e834d0d1e0b740fe46ab841e183c1268251176a2f1403682630d5606240d481a517f62d1c5bc8cc7009a031404c86650c7a1a3c65b8ba1199e336666a835505ba0d3265bc6ab0312083c1268bb500da09445e2826303522fec66381a5168e01345bc80c50132198431a869b0522183c1aa8cb706991aae10782510c1e1aac142835306a20b9c1b346ab96f2083c1288bc51a2e2bd41268bb51742013c131806d0c1e3364355834d06aa3392676cced0d151aae1078251178a09345da81c504c60b7467c86aa9a2f089c5e84d15852232440fe4d138e661a2a33bc35319ce0d42107c20f0146344a107cb1301362de405c80690c2a19dc5da825d1a2606a40d281a117f62d1c5b18173041e04dc68a420f809a331c66c8cfd013209ac1078ba09a27026c13d860f1a2534561128af49a2733a41a846779626026c5bc80b919b209ec03486130c22183c1248247171a009c015803919f62d8c0b9807b0cae18d433b8d1306a202c40d481a507a62fec5a38bf301ae12040ae4d1399d2026e30a861104b6097c03a82810e29021e30a86110c1e026c04e809f06a20ab4043825b1a23097c38ac1c9048d021e04e860f013e0d441568bc506aa1c54050809b0c26184404380cb079e2fdc5bc836715ea2fcc66c82e7009601bc5d0826519910dae1ea86130c22183c64983e317da2f945fb836b1a162fec687c40709a9343639986b69a170fcc02881970132198433286350c7a1b1c35d841509620e8a684c7350cc533f606b804d19f934160628d049a0f183c1a880b506aa0fbc682c1b71a070264665867c9a03184c67fc07302d1330e2e785c500aa015c1788cc299fb198433186650c6a18e431e867d0cf219bc0dc815d0962048267dc1a1197933e602781fd0d1618d432680c119b233dc09b800100bd33de0278137023e33d60fe8cf38ce233c6385869099df047c02f866d19db1ccc3264ceb8e761c62674c35f17a1339e17d836699cb33245fb4ce381661352670c673038a07f4320869299bf1cf4381c7370e05337634980990c8219a2668c61319a1336e5bc8cd98312184c0c5818d16c62d1c66bc07319a1025604b809519ab07140fe4cd389aa2fea355c6ab168d3346072816c999f0a44666c0990d36332e39986609993184c30880c905221a6c31a866101320fc41f98cc4998f184c30883ff07f633165f68c9317e5330e30780a901560d4a38ac60f013a027c1a946458c8a1c52660c36706a132fe06580668c97178c3258620997b184c65dc07302d932e620584d498d7178c6354cb785ce2f42355c2e917a10d3e2f18604869b0d3c057834c8c93184430782890b4202c41a841cf8c921aaa0e6c1cd039e175a65ac43519671b5c30386478c8e1cba658cca70c97192c39c4caf8bca180a656c5e30c451a9639b86a48c97192c39286069957178c3034ca989be107c37686d38da610d2653c5ef0c451aa639d86a8994b046c1714ca38bb20c3c306471d8e3a16ea369c72b0da5328607385d6993f1b3c36ec73b0db9327636e873b0e491b6639d86d8854b0adc15280b48a0b009c0148504993717cc23084538236114a64cc7290e561bb264bc41f086532560098029072d31ee1bb8c7a992701dc202837707a5324634587330d35323e307861a991b01641d64c8b8e1619c2218c059080a0eb2071c0e30861322625183ec990f17642fa860c990b183c30889a899071adc640c7330d8d31fe2fa85f90a7931f613e859e98f701dc20283ca98f32bb42408af2899f01641b783ae8997133c05884ca98ef17a423586068b8315a42e685c118eb12ac30d45478772151a639c6050a1a31c639386f78e6e1bda637c3b9091131b62f1852b0ad631ae302862118d31c94633c73b0e7131962f384630c0d318e2f4860698c33184191832b10713186422832712ad317e214842b005931762b885730131316e0e5827f0419316625884230909315e4da845f13713156489845f122d) (ReplayFast.packedGroup 6 0x1476351851d17251e76019805e8a3b1a8c5b3820f0d4619dc09e8b3507fa01bc134831f831a08cc1148ae11a3e2dea09ec6a31ae604f2149cb990a3e2f9a09ec13d034a352c107867704d21a8c30a86130c22349c3ce831f0a320a4c5cc8c931ad22e5c2008aaf0a3a15b42bd85af0c26183c55e89ad02ae2ae666682948a3b1a8c33b8aaf041e2ae428e4aaf81922e6a28ec20f0d4618443098c93172e10046b4867704d2185414a869b0c6a14745574ab98b4a2e6a149c20f0d4606946a5813d063e14643ce8d270cee35f4107851f038a013c33b82690c1e2ae411e86950d2e18d431c869b0d1a335416e834d06aa0a4c2d28be89573083c28f857d0ada15ec33b86150c26183c2d78be9157a26b40648157196d146e16e8cd48a33184c3088b4d16b6147c6498b58863f1e740d28d4b1a4e19dc351820f0a7e0c7c5a681a51a96071402782690c1e08f434a86970c6a18e434d868d19aa0b741a68355052203046c68ada863f083c3ce81a5027a19dc351832f063e352c693853f15722e7c6b38b970a3235a429f83fd04d21854308860f0a360c6c28e89a90c6a09640f385750d36226419482928a37185428d81d704b12ae630a86130c22183c2408abb0aea2abe2d78ab68a3b198434a823d047e070c0ab8b7b013208ac0608ae0863f083c3ce81a51a96349c09e831f0ced146e30986110c1e2aec2ba8ab70a7614dc55c8aaf0a1a32b463386f489072fa46b38bf4863f146c28e81c5009e14fc13486150c261844307823d0d2a1a5c31a86390d361a3466a82dd069a0d5414985751576321412c81e909060c7c0eb8ac30a1a33ae2dd8ceb0de9363e18d89948f3b06946a58d27027a083c33b82690d46184c308860f171e2d3c027851f1756324c6b38d8f175a2ecc1fe81970902026433086630cca18d431c863d0d361b0c347879d03fa0b741a68355053236462ba856d15751e7630886130a3e2eac6498bad07fa1854307800d078215b42bd85af157904f60d28d4b041e19dc13486a30c26184409e8c931ace1e746b98b8f17662d3c5d6840300de363c02781a51ace2ecc30781970132333c33283550c7a0d3434782dd0405363e0628b689ae735cc6c6c1a50c2a183c115823304b20a04660479d834a04f46b38d4b041e19dc13486a31afa14fc6c58b4d0f3a2e7a6c5c06d009e07146af8d89847a1a3439a86968f3b083c3518677027a35f429f83fd046e01b413486150c2618440cb84810f3a0964114822b1b120264332863d17261a3c6af4d8981822b9a6bec06d034a359c30886131926352c5ad8b9917e2065c0e284031b1134c6698868e9acf102c6a4413d9afa1a8c6b481a51a96083c33b8269027a2d346af868b0c6a1a6c5ae80c91597169414a413d8c2a35f411b8259013601b43518d690b8a172c295820f0cee09a4309860f0b5e362c6c6813d0b4a36045cd8be9038a357c200822b0d1a349431c8cb70d2e055c11e8ac58ade2ad209ec071034a352c13486130c22183c43b8ac51566268c5658083027a02342bf8d25079e02cc6b34d8d80da184c5f78d77173203242d281c5196e2acc0ab89a29b17184429f831b1341362665b80c516e5361e2008be89b0b062c0b9809900fa360e33087330cad35ce6b9809a9afb06943078d7d05020d441a982e906cd3606308860f134a15bc4d048778c262acc4d1815310ed04f602a86171afe019c09e81809aff185c01e803f030935f610786a30b8a172c29586770c2a16bc5d78d7b8b4a29726bcc0310c82018c0ff864d001a18d435b83a49aef0ff42008be69a571b04321c0990c8619aa320c68b0d2618d4320864d0d7e34aa6bac63d0cca02626b9c1a50c1e0a041a9824d05d208d26b8cd2504d2184c6938b4f17562ebc57184010b4a2acc4d181571adf026433086650c6a18f432686bb1a5734ac0314d6d85022e926b3c1a51a96183c1a8835306aa0b7414c869b0c6a198434580990406359a6b5c6930dd21afa6b4c04f00a22e5a6b2c06d04d2184c6b283f70b4a2acc4d182950d3618d4330868b0132357c6b3c15716993596309860f17362fa46af84010d26190435f83a506da343c5f74d6383fe35860df82469abf07140ff4d57818e2daa33bc6771aae2b946adc0bf16d5355e1198bb69aa3183c2e785c505e2351e1b3834c99a30db422883aa8cef083c6a786a3172209cc33b8189034a06845a8806b1a8d19de04d80710d462e441078d5b0cee2e8c6af80ab016635446688d569aa307146a78273009e184c3088d4b16a235840ff85170a3e2eec6498d51177a026429f86630c721b0c6a48bc309020f041b483ae9ac3352c5a88d4f04e6013c347863d0cca02640cb8d491785357e3518b91041e026c33b8ba3038a01c46ad8d4f04e6013c30986110c1e173c2e585c506a20d4c17d82dd198633e417881fd016a352c3478b510c7a199404c81971786102c203852b17762ef428f853f1342055c55846778c1e0a0433b4d5d8a3e0e926adc61100d601b45a88ba3197a0a046acc027048d355e6a782731a8f2edc11482331a8d3556027861103fa33540df8ba31aa70a041234cd180e22dac0c5818d16a2334459c4d518c26183c6a58b51032e13545e14d4f8c2618441fe84011a9b2ef46498bba9a9701cc6684d498c26183c26a4d4796d62dfc5728d1f167135166498bea8d47)) (q (ReplayFast.packedGroup 6 0xa0c5c183cf17ba2f5c03783fd1b57347c6c4cbc704662ba2642c247174d08266a58c851b1236c42e785c50c2a0822642cdb10b9e171430a894304130bcc17782090d5636ba4a1c3550c22250a2c1c3ab0c222d542c18db306aa250e4a18dab190936ce6cb83ab16aa160c6c4c3650f0318446d945838b0602bc6cb8b5107562d5413385cf0b8a183c30882dd04122d34176804f05f636241418b631692063c1ad80c50f0227ec667861d08022d846b38b589b13013c5a78d27038a362466a45839b2e36d42c18b4c9b6b36c4355861504b208445a94db3928625522c1cd97075607e41b285829b63185403a807104b5160e2c18b488c93013c3088cd503fa35845a7458387562d340278d9716a22d54133860f0c22063c1ad80c512aa1e044fd8291199e0cec34f83ef0e461a3c1018d930b062d8a1d5cd97075619245a84daf842209626d4c35f16a5365e6cb8d9b0b9e171430782a7069a0d440d2822f04360bc26cbcd970b9e17146d48b55054e250c117821b05d9250e307861112860cc419d89fa9287183c3088943066624226d4c22f1a960a9c2e785c505de365c30786111b5224244fd833b178d36a62e785c505de365c3078611178e0ccc19889429b2f173c2e28611190a0a9c14e89551b2e36b46a5822f05de36a26cbc60f06a206845a98b491b36184417e822d1afa365c3e74dad845e2d4a6d5c33711e536a64798337178d369e2d185989b2f2cbc09b8ada8757366c0d08d9707562eda311c5ed096a188a6d2caaf17ad368e5eb83fd17b936860d083529a97067c6a54d9d80e6184c6ce4d9f80e6184c018803316122c8c6cec0df02f605aa6cdc2891b3309ec04d4d978342183c146809b051233061d58cc0995b04dc09a8b188e731cec39c8cac9a8f2d3c29f8b5a98f331e456d4d3988260ee45f746499a720a343078d471a721924146809b0512173c2e2860f05e206946604d958a4a16826c9c60f0c2235b26a0c26304ca2e3a324c28d01360d9c3244d19809a2ecc5d58d41033634626c6c36d001d1926307834d0416192218fc3ff07f60c7a6bec60f034a0ba41a94d7b81be33ea69ccd390512183c30883ab1ae702c46b6c5a10a6616721d5c60f0755354630786110b3216842d183ef1a7534e6146809a9a472dcc0c68b4099b335cc597818b166133360c48b69031606345a78d4b166d322e645804f0cce1a4404c8583040932de09b805e9597184c3088bad19262eaa54ec0750502184412381bf196d24fe0e2851f0409201e04c88059a6233523d2cb37163e2b8c3cec135023d1c2634086778e46194231ec04f0f3918d629f8b988a3b184c30883fd08020c7e5cc8c93172d0a3e02680991a66049209ec6130c1e114426a8b9e81370a3c351809b1732083c33b813d1aa214745c7806d0c22184c6498b9708022cd4134831f16cd0a3e09e86a3051e35422c2c0c901310a3e114828e8a3b01dc30986110c1e0a04123802b07a602c41d5c35105f60d4a147c04f051e026c09e820f0cee09a4309861104660eac6498b41170e2bb40e080c1006a147414a856d0b091476027869f0c7a194428e43ab8466083c33b86a30c2a172c2e2852b07562e1428f85af1af62e222c2c1ff0d1618d4326851d80be04dc5b943ab841e19dc09e83ab05fa0a3c30a851d0a3e15b42bd8aeb0b5e183c2c288068a3b19dc69281c1009e083c13481ff0d1618d4326851d15d600d402f8585826e2dc228ec20f08021a2c31a869b0c82083c33b826915962bba1d5c04f04d22ccc56c8b3f03820304200851f0c8207fa147c6a30b8a19dc04d860f07560d342e7813d05e2147410786110c1e20141478bad173201d4140824706a206fc5b98189035206840628bf116b6100c0358cb6851f0134307834d05ba083c13486130c22172c2e28077192614ac49f80b305020f4c5c78bab0052100428f8cfb13e61e941018d230d1e18f4332870901320a3c2c2493f8c22184c64980770c1e0d4405881a907a600ac1238a9d171d201630986110c1e2d0459b80770502091c1a8802b01620f4a1d5c09b027a1a8c30986110c1e33341d58b41166e01dc40243ab999a026c09e86770d46083c30986110c1e172c2e28cd900ee324c29583ab171e20161408247005635441e982fb01620d4a1d5c5cf0b8a0eac1788d6d1a710eae3088613192601dc026826905fa0bec69c80b305020f4c5d58b6900520da4200851f018a063467d893f100a046c1d586bb1a4e35d269cc6110c26324c03b860f06a602c40d483d30056091c54ecbab1766147c2288a9c99b318443078bad173201d41408247004e06fc6a88b7319f60bec062818d16b60d4c03581a9196e100c5f84ccd8d4604f428e8d50955f184c308869599262fa228ec06d013604f4107867704d21a8c30986110a3a2e6459a8b6719260c7c2008b968a3b19dc1198d2500da083c134851c8c73184430789f313ea15d44fd451d838a013c307823d0d2a1a5c31a86390d361a3466c829085fb183c18682fd0699026e5578615199a026c0388d39155e147410783fd00de19dc3088281048e009c0df8cfb1ae632dc06280c104662b726b9c18d03262d2269ccaaf0a3a083c1fe806f027a19dc3088d39166e01d41408247004e06fc5988cfb018a2cbc0c58cb69a73185411b8ccd84520962561cd3905292abe351813d1aa1) (ReplayFast.packedGroup 6 0x36fc6d78d1699d302c405780a90146184c3088bd719260f4c5ea802b06d21144674820c9b5f01b41a1818904da347c10f8b6c838f36fc1a1814f02d206840c4806f038e14fc5d38b6904ea2e941088d1f16f9071e16e8343009636bc0e3851719a2376c2948b8504222f226edcb8d04222f420e3c0b1015e02a43078611041a16840e38b8c9b5f01bc6df83430342062405880af0c1e18446ed85a100de36fc025851719a214a45ea8b711b5e2eaa6edcbdd16f22ed46d7c26d1a3d0d0e049814f02d2068c0d08d4b0312012c59a8b31167a2d146df80bf1ba62cdc036826d0132199439186bb06860b746d78b410a7e1d545a34daf816202bc05480a30096184c3088c9307a62cfc0158369041a145c1d243439a96068c5a28dd303422cf40498b351b7e2cdc1368b31017e0624025806d0132199c38586b10eaa2d1c30e834306b62cec10b8b389ac3136c20d4755816202bc30786110247149c2d04093834606846a581890096024c0918b31167a2d1405f82711ba61d546ed80990cca1c8c347875f815e028c3088cd503fa358459b47559a9606840918b3d04e22cc405f80930b9e17140fc82f300960d9459c835b0eaa377a091c05b0ebe048c05f8d2516d5048e04981a31a960624025812304e233bc6cb813716322ddc6ce8afd00d234f434986e91b5d34f605780a30c2233540fe8cf39ac22da2677c04b0caa1ba434981fd0012000c677475f8126068c0c480af0146012c308812304e233cc3af8b77026e1954374869319aa07f46b08bb28cab012c32a86731a7933ce09182710126062402580bf016e2bf46ce824b16322da409a80d319aa33cc08f475f824609c40498189016202bc025860f0c221d7c38586670d2207f410180070a2e02642d08ddd8806331a3afc12304e2024c6a581a10b9e17140fc82f3029e05a40c480b1015e012c30786111bba37846f5875f055616744a28b790ada3174698cd31040537ae05880af0c1e184430e8de996f2379c2ce4ddd8d0619c409180931a9606842e785c503f20bcc05880af0c26183c308893b1bca187448187610ca70ad42ce8b788247024c6a581a10b9e17140fc82f303460624051804b0c26183c6cf8b6f17b602fc09b805f0c9a194432987330e461c2c33686811bc2047c091893b01a212d46ee4de78b5a2de26f2c6130c1e24ec19988ea9bc72dcc6498b709bc31a0c33881890146012c3098137023e048c06884b11bbb05ac0b781b89baf2da41248b648ec30624051804b0c2604dc08f81b701a2375a049c0930342352c025860f16622cf405f82711bba0d946e8835b1bbe1d8419d87829bbf352c59881a1167a0d6c0d18b451ba606246674ddd9a96068c5a28dd303422cf41388b31017e062405880a30096184c3088ddb0132198439986571bba2be40188ddf1b2e2c5406f816b02de01f41ea83cf16820f645a14ddf9a96377457c803103462d146e981a1167a09c459880bf0312012c6ed8d1c9bbb352c0d18b451ba6068459e8271166202fc0c4804b1bb6026433087330c9a367458a80330272017a6edc06d00d22cdc6ecc24b15f1374e309861107f60ffc5a08c93167d024e0d080af0146012c309861105be367c5b780bf026e017c326864f0e661cd4330866d0cb2374c049826504d62ee45d3824b048e2c24013807b1baf05bc0b54dd383422dbc09b80bf03462f6c0c4804b0c2618446e98b2301a604842288bd519262f5c0378dd587f602626e9c1a116de02fc0d18bdb0312012c6ce8b0900d202646d2c3fb07ea0ffc6d24dd197720b7c59c4da18c1e09ec6d04d09801e026468486368e2b18445bf8ba300ea1c526e7cb63063a2ed2360c6b30d813736307861107de14745d08dcb84fa37262d6859c9b8f360c04c4c818132106c64086609b8b02fc5b34dc381aa034c5a68d4b166937065d1831d177136fe03a8d8a9b7b05cc1288b069b2f04d46cb47098e1206da6ddc04b016e36ea58dc0bf016e2dac5b2825115f92bde018803316362bdc1288b209b7701ec03086770cb536e606b811e9b6f0c7411d4db58c1e068413d835091330ca419188989b1718446c54db19a96173c2e281491af60bba6d7c66901320fd41fd83ff155e2dca356c7370d5927de02580bf031a06dc08f89f70d0136ae65e80df1a9632b458a8d9782722cc2321c6430d99362e0e5827f048d340e374863e99972d1430e8b469587332c03041bb9a0606ea54bc70b0ccd191e32386d68e53326426f46df8c1e0d7c1a646d18e6e1b7a355c72b0e51160e5aa8d4b16790eae6a58b5284131cdc36841698c2618446cb83ab1b62160c6a5820917722cf40268b6f031a05a405780b103462f6c54b8ba7048e1aac01581c9172a0f4c5c1826517ae01bc1fd8daa952f0314307861100da098c54b8bdd0b3a16842d185171572362c1ff8b950a522f5254bc4031b6905a66a58209167a2dbc0c6804d177236c430b86130c2205b40b480270052037c0c38daf174e2b0c54b8bdd1b6a0fbc1fe83d317ad36d6131806d018a02643318bc70e6a1a5c10f823d038a2e5254bcb6f167a185c3088d93081e10345ec8bdb09ce2f5426d8451152d2b0e5dc8ba704c601b4062860f0c2202cc6da8287172a362c0e28517047a165c34b85a3158536d61458db3843e2f1a6d7cd4b167a06343098611048e093404680b304c2))) (q (q (ReplayFast.packedGroup 6 0xda422883ad1791088e0498b5300d604dc05f8189009609246de8ba519fa09ac04c83f507f60ffc5578bca838f012c3aa41ab836204dc05f80930312012c0d581c7196e088c5aa8bb901ae36e44fb866d02e61ccc584864d00c2094401a8b82844706240d581c7026e02fc1388cee838f06ac04981b1026e02fc0c4804b169a2e546dc82230cde2c0439186af06722e3c13681b9863a0cfa0d5c119012606ac0d881b9169a2e540ba81c68673012c125824d17222dec13380350522017c33b869e838f088c5808093169a06c409b80bf031206dc0e3868306720c743858b8f0d42092c1488b908447024c5a6806b036204dc05f818902e606dc341870b0cba00c403d41c781ae01ac33d815a837304dc05f818900960b7c5e381c702de06e40db83650d021c8c3288061006a088c5c141c781260b7c5aa806b0cfe02fc08c8189013a028c0258bd90faa00bc0188035006e2c245c18bd3011e09441f18dd117ae09941f88cce836304dc05f81190126062404e80a30096183c1aa81c705ba0d340d882df16aa01ac0dc867f17b21f540178031006a00dc5848b8317a6023c12883e31ba22f5c13283f11a3601923eac09316aa035c0358137017e02c405480a30096184c30880610c9a1ccc319800f06d20f4c5eb836d075a2f5233fc0af014618440df81c5190906e609b80bf031205bc3ea81b90d021c8c328867e8fab024c30782dd069a04640d58613068519fe09b80bf0096019233dc6130c1e19e439a867f03720d0e26b84ca83630d5430781c705ba0d3409b80bf012606240258617169a2e5403580d706620cdc5c987d5036205bc0c0815b0202051c33d867913062e7439187350cde19fc0908459037106c60498b4d0c2e183c41d817103622c744ce814709d5071e09b80bf01260624025811d169a01ac6dc866d0ce21ccc385864d0cce071c04c834316f61d5601a805e868702fc025805f00622c041288b91049a3502100c0310ea9071e18f8b9f03522e541ad8dcd1721047609b80bf0126062465b811d16a208045a58249038e2d3a100c137017e024c0c480b1015e012c3078611038233bc32a82730dd22d8c3498200823b062465b811d026e02fc0258db90cda1ccc3268343160a00c402f4cb7826e02fc1328cee8687012c09b81891b7219c438586910cda1ccc32680bf016202bc3078611068633bc02f8273000600d4294820184022a6e28b85a08eab05cc03d4529976a09245c64343826e062405f81c784d633ba08ec04b026e062408e8db90cda1ccc32686710e161a4409b80bf031202c4057804b0c1e1844677805f04ca09ac1398003006a1c54100824b0a2e16845da411d826e02fc049818919de09941358b5104962d3a049c189016202bc05186130b9e17143088d4b0342068c0498343023a071c1798dc5172a2e7c5b38b7d196e2e3c1238027005605ac1e9816f173201bc294835b1bca2e446f0824b0e162c0432e807a8a5304dc5be8dc5036e27dc3418dc30e162c7432e8d9d00f62c020e3c343034636fc0e387950eaa14a23cac61700da01bc5b48acb08a2139c5d784db0f2914a60e38dbf023a0d0c0d181a10312012c69b8ba716d202fc09b8529013219946cb87230002350a294cdbf16d202c405786170c1e184413a8bb50b4214a42738baf1756136c2288a9b067a261a6cbc3431b7e2da409b80bf158534de1a181a11a960624051804b0c260e9c69b8d97026e2dbc3b08b1904da00c406f809902d619840b787330cae01ea69bc3a7023a0d0c0d081890096376c0008d9f023e09b469b4deb809634726efc26d04c62ee26edc1c70686053c0b481a30342062405880af0096185c3078611074e2b0c04c826d04de08e45b78bdd0b4214a42738bd917aa347e26d8451130d2b0e0258ac28ec32bf46ce8b18874f02fc108c0c316e9071e6df811d0686068c0d0818900962f6c5bb8bb3017e01b413681c70132198433287330e4619f4337876106b62f3c10b8bc2838f068c30986111bb62fc46498beb07e62fd208ec3430126068c0d08189016202bc05480a30096184c30882dd038e2e7c5ed8b771b7e02fc09b8bb3179e01b41368211171600d40e18d1f00be193439986b70c66376c5f88c9307a62fac0158369041a003c28b811d074d376e05880af0c1e18441fc83fd17d62fec68bc5290b410cd629f8bf0838f0d0c04981a1031202c405780a30096184c30881c71b8a2e545b38137063e2df465b8b8f048e009c015816b07a605bc5cc806f066a1cd432c807b1602092c5c8835b04ce333a19ac6630cfe026419a81b6996f024c5be831f06862d9c09b81a1172a37140c4804b00da09b468e4b7d806200cc5808d9d16390c7e3098611063d071e0e3875588061d5466341c78686068402581c70d6e1ccc3268b7d006a345c65b8b6e9a2f2df401a81c70d6e1ccc3268dbf0686012c68b8b69196f02fc65b4daf84ea2ed268bc1c70d761c8c33281890096016c036826d1b5e026405f8d25042e2daa5bec1c70d761c8c33281a10312012c6ed821116fa2e0c5b2806d04da345a6edc1c70d761c8c3328dbf034206245d2821500da2e0c6d7c04b04da2db468bc0bf013133a61ad8298838f0d0c0e38ce9042a02c4051804b0c2618445c38c9307a62e141b4845107452df66df8ba504222df2674c3430096068416e81c719d2) (ReplayFast.packedGroup 6 0x1ac04c86650e461aec0dc857d0cce1c2c37386610e66193432b81b1034a1b7c30e86af09022eb4125820116191b7e0358ba70496080458446af874e062425d84db175e024c30b86130c1e092c124818310e206bc0b981c715fd19ee18b89988afb02c405780a30096184c30883b507a600ac1b48247171e357456541b988060e9c0c4804b00d60264333870b0d6206c40d286130b96171430881b9192614ac2be465f8a3e357a2bec0a30162184c30881b1034a100c0c4804b00d60264333870b0d6206e41e983691926199439186bb0afa2d9c6ae8b708afb01740d8861709ce18440518613016206942018189009601ac04c86670e161ac40dc83cf07aa198439986c70c1e15f430e831d134a267426d8aaf0a3e2e6a2becbd909b610520dcc1890c2618440dc83410afa2f5a1a0c61d063a0d641a041b98c2618440dc8b6e844714fc4ca41b996e60c7429f8481132906c602e80450126062405780a3009618445978b35168a01ac0d88dd304462cdc123802b03722d1c139865f0672030405b8dd91671197e05880a90a2e147c1d78b3e837301140498b2f00ba2d140588611015e2cd46e981b100d60624025860f0b42167428b81b9067209941558b38867333740ff4223808a01745a28dd3166a06c40498b2f00d6062405880af0096183c308826b06722d1c2d0851703fe1a4c374866904450ce60228b3504d601745a28dd301262cbc309861106722d042bec481067f14fc6c7433981262cbc03581890162028c02586130c22324c1e98b3f06d2147c1d286bb0e461994111c099037302fc59841198c1e18446e4405d808a069c0d48b3d1662017459d835b045e2ce202ec045034e2cd40d88093165e01ac0d48b3d04e22cc405f85cf0b8a0bcc0c480b1015e012c309860f0c2201740ff85170372168459c8b470a3e2cfc6498b4107fa026433086630e661cd432b869702322cdc18e853f048106e60d88093165e01ac59880bf167a0624025828d06ca1e0432e8b470afa18e20d8c0af014618440df81c5048e2cda02ec04b008a069c0d48b3d01262cbc59a8b31017e017403582710b9e17141798189016202bc30786110d261a2c37487330cd21a6c0d88dd106ca0a643c085a318ba16745a341b1834e011459880bf01262cbc0358b3503522cf4138818900961a4c374866901321a3c39186af0d32197c05880af0c1e184408c8b37038a0c741a082410afe37245a341198126069c597806b166202fc125820115f101760358271031202c405780a30c2618443af86930d1e1ba439186690d5e026419f831d166e091c01583d316820fc45a140458312012c2e785c5023201140d8833900ba0cbc13882df05e619ec36f80b7044634f457e868f04961c8c5b486af03711b7e0c482df04e219ec03580b1015e012c3078611044634f434986e90cd202646f486818c2618441fe84011bc5088e16f867b065e18441b2814704462422329c653040519ee0498b4880bb01740228b6e8cdb02c4308860f015e372231cc2730096030404c86610cca1ccc391869b0d1e0a640ff85a30ada145c31c465d84ca02c4057860f0c2216842ce85170b4607fc329cc910531017605780450cda2ddc19c81b1012602c430786111692017432e826504e6194c5b54677855e167232ec0b1015e028c025860f0c222db41af8b6b018219745bc85a10b3a145c2d182990d3e1c8c34781ff1abe33ca339c24716d119762b5809a8673011404983390cda19745a4466d83522dba32ec04506722ddc1aa805d16dd136639b83ad8e3616ea02ec1b1008a02c4057860f0c220d3416e805d04ca09cc6f48b6a80bb012c06b84d916e60fec0358189016202a402d8d3d0d261ba4334863f0ce602646dc81251a4a01742288b71163607041d68369001d13660c480b1015e028c309861119260f4c5b8802b08a2091c0928b690ce209ac6788cd4867306c402281190126173c2e2832f05be0bcc6f2894304462d2217ec22f179d088e16f8271044509460e28db6844701ac1288b7116ea062402580c307e6088a128c06b0312012c309861119262dcc1dd8b750186088e04c86650e461a3c69e41b1808a2d9a0d5c6130c1e379419883371331051e309860f120627ac19d894e823b12dc4a64045836206ac022811d028e0b7436f8b92828f06c40d5804503522e7c0498b4d026e02fc0c4804b1b7219b4399867d037a136c5cd411d835606a40d88045016202bc3078611013616845cf86170a4a2e6c2738b9709b611445144045835204dc05f804b0446197402286810d061c8c38586510cde1a3c350805f026e06240258001024202c405780a90096047438a8bc304d6357c228851707622eea08ec0bf05f9011611181a9026e02fc0c481bd008a19b4399869b05fa2f0c26d8bbe808b062405f8137036e05bc0de865d0c1e047416e834d04460d9c0d480930096011419c869f0e461944032404596962d8426c825116be048406880d3162e01141698147021d1976307811d05ba0d341118367026e02fc04981890096071c32686510e661c8c33686810d3e06f419c82fd16a10ce60d4818901ae04841288bc305fb099414842518c26183c25884b505fa200a111c11d05ba06a409b80bf0126062405880a900961b7c5a98bcf00d6035c1118b81006a07040e3864d0e6618cc336800f0242)) (q (ReplayFast.packedGroup 6 0x35bc5ec4dbd8c2a18442408d9700ee184c20483cf0c2e0f4c1b883ed06d20f5402a8045016a03340428dbd17b235f467c4dbd82a635bc11c88589b2f2f5c1448d969b5f015402286170c2618543088daf00ee10241e78da507a62e9c1b882891afa0fb405a80cd19f136be5d68bd70502365e6be8bca9aef12040ab806b0c220c746bb8cb700ea362c1418247037e365c6d2c0750c220a0c123802b0c2610241e94d978096183c3088be717de2e6420680c307ea09c42d08d8f8a2e0ce26bbc31d02ae35161ff848100d6011430b86130c2a18446a1807708120f3c1e983d500560da41b883ed1a8a35bc5d78283048d35be0358d0b8186342a6a2c61104c2099c05a8247019a2e8a6a1c04b0c222dcc5d680bf00ea362c1418247173207241388b871903026401a8c809a7f1d545f44d3797f611445a34d1b8c26183c5d38b3717662ed4228861d1529345e5a38bdd01ae0c740b04cfd99b62e92679cdbf17490cd630e833499e30c743af4cdd968a12045a04ccb999609b41378bd50eaa2f72665cdbf174e2eac3aa89088c771c8c31d4bd392122f4a662c6130c223312663c6130c222f545ed8c9309022f5a65bcacb09022eca5e9cba704de2f72365c3d30d960dc45e944bd9a4e184c30784bd1332058406b8cca897b373c18e8b371766187422884bc990b0264640c6610e6619340314c5d87aa0f3a5fccb6902e22c7a5cec13500c12e061ea8414837304d40904045808a086c0dc4b5f809600bc0314b1b8c26183c4cc898f090227ee2288b4093ef05a46a38b62928714fc1e048718c26183c30e848110e124261368dae8d9b0264365c6610e66193402586b3806e018a335c6130c221b2c36687230d661aec33583a501320da41b6826d12070f4c5d6483b89b632023eac34308351e0e66d8bce8ebf14fc11f47558c1e184468b471b84da0c74005800d02c20ef4120465d809635ba2bbcc9317e115c6228828e842b183c30885710aee27ea108c13713ed06e60228dbf0c2a085412c41b1826e36e2049cd7717da0fe45f940698006018a02ecddf04ce2e9a022c093031202c4057804b0c1e184402e81b1034a01a42ce85a3037201145a68b67172a2e7c18f806b017e026433087330d3608446748b90842319b40344045815e1844034805d0146012c022821116ee02fc3368bc306b619740df81c5048e2eca108c1b9016202bc307861100d2168428b80930312028c025861304222d2405f82970d5e091c01581bf07a60ce40378b5a8d5f349c5a78673838a0ce214bc6130c220fec1ff8d3e842306e405880af0c1e184403485a10a2e0624025861300d60a5c321821106720fec1ff8de28c8702bc0518611037e07143394297817e01ac02281b90162184430780af00d216742d18189009619b4357864301320d6c14b46af816202bc30786110b42028c1fd83ff0cfe0d6c32e81bf038a091c565467f8a4a2eea321c09300d21c6c035856b0162184430780af0b3a1abc0dc81890096190c33f471b8cda2d42357cde716d519fe05886110c1e02bc034859d0b4619b46b08bbe8c730c744c84045837202c4057860f0c2201a42d085170362069402e80450312012c2c18b6f0cfe2f6c03580bf1b4a0ce20dcc0b10c22183c05780690b3a06c40d281b904e209941558bb8837302c4308860f015e01a42ce81b1034a2e5413382ab172101a60d881a500d204ee09d827304ea2e5209dcba104e22f72034c3a70362069402e8093031202c405780a30096184c308806917422d8c5bc8bdd17f6331c03580990cc2199439987230c9a1a1434781b9176a091c01581bf03920f4c5c68bf3006a071c240833903fa077409d851705ba141c5e88bf90356182c0a3853d04030ad41b241b981262d8c03581890096331c04c86630e6a1a5c1284069874e06c40d2805d0126184c3088069173e2f6c5b081b917660c7410083fd080215f66a28bf0840306e45d981c501262d8403581890162028c02586130c22026433186650e6a1c8c34b86bb048214fc5f88c9307a62fac1b48d5c8373024c5b0806b031202c405780a90146012c3098611048e00ac0df83d317e20ff419c85170a3e0ebc5f54069874e06c40d281890096184c307840300d20d940dc820100d6026433287230d7615f431c8b67172a2e645c8861d0d5d1b7e1ad89ea8c7318e40d28365015e028c309860f0c2206fc0e0867f048e1c5430e8b69175a1abe1ad848113d518e62018189009601ac04c86650e461a3c0d28365067207f428f82dd0dbe1874357863916e612040d546df8a2e02c405780a9014618445ea8ba7048e00ac1d946af8c3a18e41ad86af035518e603584030c26183c4f586390d5f12045de4201836206941b284030126062405780a30c1e18445a68b5516922d445a7861d06b6091c3c181bf0c7106e60d881a500d20d942018093031201b40dc8b4d16aa2d245a881c506b618e2034c403074e024c0c480b10146012c3098611040205a45a680691a4e2d3c6a380990a7e324c1e986650a322d641b487230d760e92034c093031202c405780a90146012c3088247049600ac0df8afb00d20ce428b851f075e2d62100c403074e06c40c480af0152028c025861100d6026433086650e661c8c326868f037208045b38b691bae091c0e380271a7a04c416e812a8403100c1d381890096) (ReplayFast.packedGroup 6 0xd0633780450c1e0d4c16e8d19166e35f45d24081836201dc0aa8ddd032e01ac02586130c220204059826107a60dc41a08dbf04f22ea45d18037018232121a0c081016609841a082771b1a356e0608d5a9b1b05542e286110c2606c464985cb0a5601dc1e98371079e37740cb806b0096026433087330c9a1acc30e88789a1712c44c748798c2e183c30a861107da16bc046887902a626a44d2856d135921e6307861110f11ace02586b317c90d060aa8341176902060aa82b7010221fe6df8baf176a18743078615062e086c2d78d9717450ade06080b701862ebc5df824b161d02060aa832f0276171430886130362324c2e5852b00ee37740cb806b0096183c30a80990cc21ccc32b82b70c3a0d04123802b07a20f540408153135226942b689ad0b5e092c358887d806201fa040c3d50096026433087330cae17142e5852b0c1e185430880810d62092c04685af10f321fc43e856d10f11ac65808b0b06d7147c32e43418c3a05542e286110c2606c464985cb0a56183c65b8b8f0a3e0c5c4d242b780ee01ac02286130c222ed4123802b03920f445c683d506d600d403f8b12836305542408ddd032e01ac0258bef018606c413080990cce1c2c35882b7175a0d046cd8bd6856f2fbc5f9860f0c2a0a0413b8bd70b5e2ef430e85a5062e26b20d8c48117de030c0aa8bf31bba065c03580450096183c15b8c83175a09bc04c86630cca1cd439186970cde1a3c6858d8d17ae0d4c16e82eb19ba06c45b94d8d97e60c7430e8d8c9b2f16944d64d8d97de185c30784e716e6267626d899c9a1709bc022860f1732342c5eb835305ba2f8a685cb99038a09bc0358db69907012c30880751b16091c5cc801d005606fc13983390a2e0ebc14942b789022fbc061815517e637740cb806b008a012c3078411073e0adc5d6826f0132199433387230e161a3c3588341198e0d4c16e8be317320b9c5e54be3809633521a0c48117e6065c137848106822dca15bc0ad014e05542408bf31bba065c03580450096183c3088d8b048e2e6401381bf039209cc5c38099006a198433287330e461934347805f03fa04c416e812706a6337416f8bd682ab184c30882b702aa01dc6498409079e0f4c5f583d506d20dc45f1803717ea01ac02580c307e6320c130828917b606546424c8387e6030c30786110b3a16842d18517082e320c0ac4155856e2fc4035804b0c1e18445fa80c307e20554059826104fa0a1c144828317862e7c5ed8bb3038a065458d4cf98b2e330e2d18ab882ab05546c94c918532324466a46cd87e2012c1b683a482b3012c1d24155856e2fc45fa80a7081a2fac1b686cd17b605545d981591b1a34b2403ccd50d16190411fc7330a2e1a6c685859882b30114307835106a60adc5f8836d07e2030c0ac806b0096184440383a50a2e16642d1823f04c62f0c481c35f179d08fe1f880990cc2198c39987350d8e1a5c11f480785ba2fc41f880c300d6012c35d86bd0e461c2c3328671013209ac5cf82eb16ee06c466e4155808a183c1a982dd06a22fd4061806b009618446c58247173e06fc0e48b8b006a018c32687330c66003c0aa88068d9b0adc2068beb06da029c1f880c302b201ac025860f0c2206543398bb304da026433086630cca1ccc39a87230d8e1a5c35d83a50a2e16642d1823f882e0ee411f4673809618446c58247173e07241388c8117150ade15b828904c202cc05284810c2618443398cc717ae2f641e783d307aa0da46b74673856e0a1c13e826101660294240819700d6012c309860f0c22240c6618c93079e0f4c1ea836906e219cc28b85970b4633e45df8be917be03041ff86cc99f3065c035804b01860fd404c86610e6633de36384168ce7065c0358673177e2fa406083ff0cb919ce0cb806b0096030c1fa8d6f0ce62e5a661c04b0c1e18445f78bbd1732030c1fa81c51637026419c86610a2e1ccc2cb869b0b460a52481c2b7050602ac240819712050ade15b8d92930f0114307835305ba2ef429382631732071467b8b72854b0a941af8cc2856f056415b84810c2e10342048be71b2e337458d84510966139c4c342b79b5e0adc1368481032e0564035804b17de030c1fa80990cc2198c39987350c9a1a5c5f780c300d10ade240819700d6184c30882b719f201dc204801f07a501a6034823a9aef01846a2c131025101a6025806899f312040cb806b056e3694481cd4515950ade5f783f51a8505660ab815302b20adc4818d77051233e45ed4d77968a01143078cf917b60d4c1a882dd06aa08445bb4d0b8b460a62481c90300d6184c3088d7700ee10241e783d307aa0da46de826105122f646858cc69b7b35dc6d7c4091b2535de4818481056e05640a980450c1e33745eb828906a60d4416e835504222dca481c4810c26184418e8d77003a006400f80ab015a091c48142b782b2055c15b8cf917b60a246c6cd7d179d201e5fa806b07e236345d9826b100d36365fa83f100d62a741538bc299f301ac308831d176601d46c582831b4a091c5cf8bf1037e07241388b8b006a2fd4025860f0c22030c1f883390132145c33185a10e6a103431b8d8d17d50ade02a8d771b5e331c14480450c1e0d446be84810c22365c03b8409016a167415b8cf89b5f120402a8d771b5e184c3088d9700ee10241e783d307aa0da46de82610512)))) (q (q (q (ReplayFast.packedGroup 6 0x6c467180750cc21ccc326804b0c22091c0e48b7b006a018a0d8c07500960114309860f0c22147c26a80b3048e06fc19c415180ea01ac02580990102011430882770492092c12381bf02a2359c5f386630e6a18dc33087330cae01ac0258b85161600d40d8415180d6012c04c86630e6a18dc33087330cae2bfc01a8d6317322c041b681509ac7012c32e4aff8cc61cd431b86610e66195c035804b170e2bfc1b6803102a3054403d4d5d84ea01ac0ca804b0132199439186bb008a184c3078bad171e33c465c8baa99e3147c3668bae9703020415b804517022f466b3809297032ed403a8d8b065e04ec0ca806b0096026433087330c9a26960258063006200d4589824d171914a633287230d1e1984399864d176a01d46c58ba1065e04ec022804b0c2214a413b81c1038e091c0fe8131003a009c16e82df024e2d1a4cec99d17ce0fc45f4499d87f20fcc5f7490384ce09c45c843b78c1e18441418d9485fb012c3088b97175601d41418d62856f184c30780450483103c26a415585be0a3a040c6130c220554040824119262fac15b82fd076e2f6c151878397f61e0c137840100d6012c0e2865d8a3e0ce21dbc2fd00d6065418e8bfb04de18443098c9317d610041db8bc30cba2fd43b7c60f0c2a18442d285af135a15ec4d343b78c22184c6498bfb17d61004137804b01321984399864d0cca1c8c35d868f04362fec1378beb0802011402585cb0b8a2e7c29581c50a3e08143b783a505ba0b7c0028b4500c204c409642b782aa02045fd86110c2609046498beb080201dc0358bb31b162e7c139851f056e0edc5ed81950c22184c649865d17d50906040824105fb030417e8bc290fb14ac2c3c51f134109060408bf10482161c5ed4783973e1e0c351458782aa020404d8581808a183c13d890306a10ede03580450096183c30880751b160a045cf824706a609cc0df82dd03fa1a4c374866901320a8e0c58b76848305540408bfb07fa01ac025819504ea026433187350d2e09046df8cf1176509060aa808117f60ff40358195009609d404c86630e6a1a5c5cf82a3176614fc18e81c504810a8e040815517f60ff40358195009609d404c82a317860d5e1ab85a517e90d5e13a80990cc21ccc34d835705310a8e03a86630e6a18dc33087330cae0204035804b0c2209dc1258247162206fc01881b190fa01ec1db815182a2003a040c3a7010205540d882a30b022ea41378ddd032e01ac02580990cc2199433487330e461ba436386bb0e1a26743518bb9198e2f641a0c3410b4a21dc2c3499d82aa37740358197010206c41518581175209bc02580990cca1c8c35d86610e661b1c13c831b134a18443098c930c2e183c6ba89a9133a21de03b804b0c26184432f856d10ed197e03b804b0c26184432f49a597b2263e66d8bcc90ef106c20b84b107aa0e8c1b483d08b03065c035831d0b020304061821b177d16061368ddd0096026433086650e661c8c36386bb0436160430e8877043e2f3243bc60f0c2226a43098c9300ee377402586150b5e26b42b685a51776197e0ac83a906d212c45c083d08b03087c5e842a3810206c40aa865f0546160406080c317b209ec5df458182aa06c4040865f054601dc309861101660f4c1b482611bba065c035804b0132199439186bb1b3205545d4804b198e35745ca42a38c2618446498237065e0c7414585c50b9614ac30786110b0218744d289a90ada0a8c4d6465f874e02040aa88770c22184c0d88c93131e36346ee806b032e2ea4137804b01321994391868f0cbe026c5ca4d8d81362f524c7c1551bba01ac0cb808110ee2ea4137804b01321994391868f0d76198439986c70b8a184430981b11926172c29586170c1e263c6ba831b134a26a42b68d8d133b2dc4273899c9b1b147c6b08b669aeb18443098c93008a183c1a08d6f97aa0d441af8bc8931f263c5f44d0b808a183c43acb9510ea0d425eec2dd06a5263e13780450096183c5cd8bd9038a147c1a982dd040921de0aa85c50c22184c0d88c930b9614ac040819700d6183c18e826d10ee18744d2898f01862f724c7c61d0c1e18444d485c50c26324c2e5852b134a15b44d686150b5e377402580990cc21ccc363898e990b0dc406683ec931f187430786110b8a184c64985cb0a5626946ee8c850a3e263c5cd4c85845e2f224c7c60f0c2226a42b68d0b083521de43b887981862fda43bcba1038a09b46ee804b01321ac633187350d2e08ea1a0c04b068116061178bd0868301dc3098611096e12cc1d1841506d20f541e840818c2205546ee819700d60114307808117520d046df8cb7174e0a141a98351056e0b741758355166e2da406b845104220a3c0a9898b0b02263a1a0c15501022ea46ee819700d60d043588261050209dc6638b951772147c060865c8d630d040aa8081175206c4022860f056e1ac409d826904e60d445c8887586be2e4a358c6130c2201dc123802b07a20f542e28c930b9614ac6ee819700d6012c30a80990cc21ccc32b86c710fa1ac41f1824b011a16bc43c84b310ea21dc20c8bdd9736147c5f448758c2215bc2ba8d8102a621d25d4c20f17b90d0604086110c2606c464981551bba065c035804b176a2e3c5d3827317520adc6ba8340975305545da8b8f04e632dc0d880770c26184405983cf07a60f541b48d6f175d) (ReplayFast.packedGroup 6 0x195c33c86970d860e841df80050e362eac125807f16150e86138806b07b22c2c1258251175504fe034806b0096184c2e585c50c1e18441cf83f3027e365c09d852b07422f6c5ca8ba9032e147c04c8ab515621984332856f0e661c8c36386bb083612d453a43a1827e365c09d83f300d6012c0ca83a101312c064a183d9171e092c5804af7863a258a1e0c61d15690e8602583f3073e365c33287230d7629d433187350d8619e433087330d8e19340ca85c50b9614ac03486130c1e184431c83a100ee0f3c1e983d506d2105c6c881588743185c27383f3073e01a403583a102b20a4c28f83c1173e2d9c2b68d608c73185c27380690c262fec5bc852909b618e21d0c06900d6012c309800500160db41d0806102ba2dcc0d78aa494eb0e7c1d183a906d20db403e829317e504fe1f9839f00d201ac02586130b9617143078611027e2f6c5ca819714ea2ea409d852b0a3e026455a8ab10cc219942b787330e461b1c35d841b096a0ea253ac0b307e601a4035804b0c1e18442048bd706da29d42d686cc94eb1ae435d87350e461b0c33283bf01320f6413584bd9612092c5d3413f87e60e7c146806b0096065453a813b0822026433086630e661cd4326867917f212f40568069008a012c2e785c5160604bc09482ed026204fc030803515ed12f6035819500960264333870b0dce198c39a86790166029c034814f0c2212f469b8673048e11440df8d6316692fe633287230d76198c39a86790cc21ccc363864d032a029c1f9806900d6012c309861107460ea41b4800500160f44030816102ba0f5418e84150a5206bc28f8b6697bb012c33186650e6a1c8c33c86bb15fa0e8a53ac409032a0fcc034806b0096185c309861509ce2f7404c826d04e2350c5cf8b8f16ce092c26d83e916020f6453a4bdd881202cc1f9860f0c22198c33287350e4619e435d8afd02b216b628b85ad0b31051605685cf0b8a2c0c0978129028a0bb2581c1950166029c0358611004e034406e824702c2057418e8bf895fb0654034806b00160db40b0831d1a8501a61d380688cff2ea4329c60f051201146604081808a012c307861105120d441a9859d0b420d5416e85a30a2e149433f8653172d01a604086130c1e011403484d492f7053c307818b19b22dbc43ac2eb06a501f6309861100ee0f4a034c0690102102c207807d17aa026c022860f016601a4040840b1ade01f60348081081e01f45ec809b008a183c059806900fa2f643b7c35106be2f3203ec0690102103c5d484070c2a184403e876f0b5e21d43518bd7177214fc2d2831b134d21d6040840f0c2a1dbc2d78069175201f4137840708160fbc035814f0096172c2e2860f0c2214ac43a853f0faa02640ab86c9135215d44d34875808a012c5de82931ac91f5633287230d76198439986c70c26183c366851f0faa2e423b7c0690102101c3b7887517ae336c5e5487590ea01a4040840f175201f429f861112d521d618d807c8edf01a4040807d080e02cc022860f0ede21d45eb835106be2f2a43ac081081e171420585cb0a5601a45d480b3008a183c308853f1342147c43a476f80d202042078ba900fa09bc20383ef016601ac022804b0c1e055c04c86650e461aec3478d0b038a147c366820517ba2f5a03ec06900fa1dbc6df86a3174d1dbe040840f0c2a01f42d780691752102c1f7814f0b96171429581510362055c364851f0ede2e42364cd81134506c613481b08cb3169455c426984d209cc5c841518096016c5d18b8f0a3e35c203ec06900fa36fc67e8ba680fb01a4040840f1752101c20583ef016601ac022804b0b961714295807d0d9219640a8824b171e09cc6788ccd1a5505460a8818b15f9196630b861500f20f641f486588d93183c1498bd71b020d4415789a28cb3183c308897912f615ec4bb407d80d202041f780b300d60114307815702a6196403e815104962e9c1a8835f174905460348081081e2ea420383ef16060544580465980d202042078ba9080e0fbc5d68b9902a309cc0a8407d80620f6403e86590e6a1b241a14b719ace2dc26e1c2df0a7e23ca6dec40b17d101a61d380689b6f015c13c80b490fb2fbc5fb853f10f936be5b4824b15f92c3e587824b175d1d7e34b875e90fb0e7c2e585c50c2221f45cd4bdf80ee184c308840707a60dc41b48029003e09b4035804500962e6c5ef81c5006e018c32687330c661a2c0078cd501aa035c16e8b291686049c09f8bcc991301dc309861107a60dc400f83cf0c2a09e405a80cd191101a604080450c26183c03483ef09a91d5614387549b330d6c4aa4d978c1e18446e541238c1e1844091411984f204626cac04b1b1d2bfe205840f17d901a657f826d00d6065402580990cc61cd434b86610e66193418e80689b1b012c00280628ebf0c74136806b0ebd048e14381229703103c5fb43438c26183c1a1841495ff02045c08afe97a30fcc5d74b818c26183c0228d0e95ff020402282b717a22e0413a8195010201ac02580990cc21ccc3638aff1aeb36fc309860f04362ebc5d187d58b4a1f525c2c0451a912bfe5c08275032a02046ae815115fe02040ca806b04ea012c04c80450c26183c6718075008a184c3078611048e06fc0e48cb90cc21ccc34d868504ea2eec5c2803503b20ca41484aff84ea06540d8c06b0096026402286130c1e)) (q (ReplayFast.packedGroup 6 0x324c19f8bd68cf7184c307867a8b0300342c081950d7116060068dbf02b22f4c034806b009602642c086630e6a1b0c2948bdb1752101c5eb836d160514a60068dbf02b22f4c035804b0132198c39a86790cc21ccc326858100d214a418e876f82c2000403145299b7e2ecc33087330d8e35d4294458182b200342c086b9842e2f1a1d4ca8f075215ec54a458180d2184c57b887f001905660068dbf00d201ac025840f081a0a8c0ac8bd5175615de18e826d01320efe33187350cf21a5c152c161001208ea151c195032e2f6a0acc06b00960a8c04c8159054a09b45e342a5801a36fc0ac8ba480f7185c26d84e700f50a8e0ac8409081e003413c8dbf0c1e184433080310e66145c36385990b46106c5e78409174a2f1c128c0690c26183c5ee831d096a26620acc217001901ee309860f0c2226445568aa704720cf45d340318cca1c8c35d86630e6a19e4366815915fa2f5a006c045006200341f7807b1b2e083c6ee8401090501ee1f783f31a922fe2006c251001a00c413d80450c1e0d4403486170c2618446a484e700f62d9c5cf84db155a2a9c3cc82a50b3a2aa42b7820e80f701ec13d80450c1e0d44197861105460cd633b8ba8801b0034128c03104f60114307876e801b0114128800d03162dc403d400d84a200c4006820f04f60114307835106be2e4c13d80450c1e0d441af82a31ace2f22151c335008a183c13d835305ba185c27382a30b010cd6022860f04f60d441af8b6c854701ac025827300d2184c307861109b62ab4553857b027d094601880450c1e09ec1a8835f04a2062c5b64251801a00c4107827b008a183c1a8835f17260114307803104f60d4c16e806b009609cc28f813e801b0114307803104f60d441af800d179904fe6988098801b00c4207807b081a09ec022860f06a20d7c0068bc880f7065c151400d806209ec022860f06a20d7c5c9840f006209ec022860f06a20d7c5e78031081209ec022860f06a20d7c035800d04d605745e5836d0d9a09ec022860f06a20d7c034806b0d721cd436183bf07b22e941258b06801b0114307827b06a60b7402580990cc2199439987230d8e1aec347807b02b20034102407b8ad609ec30786110a2e16646f385a31ac100c609f8bd900d20114309860f00620fbc26a83ef0c26184403d8ddd17f610041fe85770f4101ee1f78d96806300c409f8b8500d2184c2e585c50c1e1844205840f170236f45cd852b0a3e2ac44c98ab5066615bc4f382af156500c609f8b9b032a01ac025813f0062365c09d809900d2184c307861100f6324c5fb8251063a265419a899884a318443098c93073e06540358bf504a22b2c13b8c8284a3016403480450c26183c30e87a304a202d413b8bae84a3053c30b80cd161e2dd40c1810f82e621c203dc13b00d2011430985cb0b8a183c308852b0f4201ec28f879b1562264c55a831d0c3a15bc5d98cf1156501ee33187350d2e01ac1284031832a04fc034806b0096184c3078611014e02cc53a813b0132198439986570c9a1a145fa8bf70c3a266418e8baf161e092412380311712005401381bf038e076403d8131059203bc0b7810f16510946128852894eb02cc0ca813f00d6012c204840d17de2e6c5f4836d04e2026433287230d760e940aec60f0c2216b209fc13f02ba0fbc5c2415d82ba2e5409f80450c26183c26a806900d6102c207840717aa2ea45eb851f06da1b3458186b90e6a1b0a0aec15d07de0fcc1fb83f11b2e33120aec13f008a184c307815d09a90e8603b83ce8687012c53a415d832a04fc034806b0096102c20784070276026433086630e661cd436386c302ba2e5c5cc8ba106da2c041a1415d80d6065402580990cc61cd436186970cc21ccc32685c5081e172c205852b080e02b4034815d17ce0e841b5cd8d077d057603581950096026433187350cf21984399864d00d20114309815d063a05844c980d10002035c28f80611a8a2d1a0aec06b032a012c04c836b0a5104fe034806b0096184c308813f02ba2fe45858bdb172a2f540cb805919262f5c6cb813b1752026433187350d862f945814bf98c2618441fa83f10af92c2e0ae813f00d201146cb813b0f4201ac0ca804b161602625f2c369001a363c1d74b0b8c22184c64986630e6a1b0c034806b0c1e2c2c5f2831d133218e44a18cc097cb18443098c930cc61cd4361806900d6183c2948bf917c91e8630985cb0b8a183c3088beb17da14ac30e8ab513322aec3d0856d063a2af45d58cf184ee1c6a589c04b01321984399864d00c6000c19c471b80ea0ac405a415d827e01a4035804b0c2618441f7871b17b62f540cb8c93081a2f5c09d8ba90132198c39a86790d862c0c0058161064e0572581c943077e2e9c1ec824b16111c6e1f7813f00d201ac02581950e3604ec04c8b131605330630e8bf097cb2fc45d983bf04960f64588467b8c3a19ea589c6110c26324c33187350d8601a43078b0b16262f945fcc61d14852f960ca83ef0166029c034806b17f12c4e33187350d8619e40ca83ef0142029c034806b198a14a41df831d07aa0f5c1ec815f17ca2c4c0b78043011d2fe63398bf112862eca585c6610e6619346c64b0380d2184c2e585c50c1e18445f58bed0a56187455d8ab50ada0aac55e471b832a0fbc0358409081a2f9c5cb82710132198433187330e6a) (ReplayFast.packedGroup 6 0x15ec5d986cd080e2eb2005c0d501660114307840f00160a8c43a8d2c8017102420780d51b7e02cc0068069008a012c309860f0c2205141a8835306aa0b7417382eb02be002c13181b1151e08e44c2400b801a01ac02580990cca1c8c35d866f001606c45e7823f13f506c65e184511671057e1cf8bb3175a2cdc1b68d1908a219d436083a2828b102420780a10166029c006806900d6012c3078611028a377c04c86610cc600c439987350a2e193436386790b322d7c2d1841b082e0f540d88bf117b60f6418e8b1102be05bc04741b18cca1c8c35d80690096184c307825117ae0db42c083a2828b102420780d51b7e02cc006806900d6012c309860f0c222e9c5d98ba304ce1b2a06ac39f001a01a42e585c50c2a03542d7852b02a205140ca8ba904d216940d88bb884d3184c3078611157a2adc2bd8ab28363012c5c885770a3e19020a2c00d01aa026c00680d502a2051411b806b009602641cf85c50b9614ac30a85af04d206c45cf8b951742101c18e87d505261b22134c237001a054403481b1172a0cd45d041b180d6012c04c86630e6a19e433087330c9a01a40a78b1300c6147c0008ba91b9e05820a8c13b04d2021a0a2c615001a184405980a7029e03540a882470392097c015839f00d6012c04c86610e66193436381450c7210440d889a48c73184c30883d107aa0f8c20b85a50d6505461cf85c50b9614ac30a85af02a22ed20a2cb910e2a2f140e08d6281ab02cc00680450096183c308840f01aa025c0cb82a3173e2f0c1a8835306aa0b740a088071765050605980a70c22091c0df8d1481ab103c006806b028a03545cf8bc304ca18e206ac00d01aa08dc0a086339a820a6e1358b9082830354022860f016605141a982dd06a20d54204800d00d6012c04c86650e461aec3478141047e2f8c5cc423f80d6012c04c86650e461aec36685171aa10506059804b177a0db41d18bb708a235f459c40d581660114307814506a20d5420480a7001a01ac0258611047e091c01381bf039218e406a826517322dec01a80630c9a194439987230d6e1a7c366829b0a2e369a06ac0b3015a0034035804500962ef438a836d006a018c32687330d6e18cc1d1800f08a2113c06a8b3917822c840a081288c7302cc022860f06a20d5402580990cca1c8c3478ccf0aef011430780b306a60b740538d55172108fe025860f0c222e8c5c7826501322c4c11f8660828b103c05980a700d201ac309814517b619cc31c4145881202cc053800d00d6012c3088577028a091c0e48783172a2ee45c1826519011e0e006806900d6012c309860f0c22240c365c0990cc200c45ee87330a2e1b1c2cc85a30836160625a8a428aef1024059800d00d6012c30786111bbe026433080310e66145c36385990b46106c1288ab917710516204800d00d201ac022804b17462e9c13380990cc62f7439a8451089e19e459b807b828a2ec2006c045001a36fc13c807b07de05642c08d3f1bba1b2c5d483fd0aed1b2e6ee8069008a088c6b38be88b0305641f783f907fe15de309860f17ea2fbc64484d082b30fbc309860f07e60fdc1f88bf9198a13443aa8c8917cd01ee0068279008a056403d43358c26183c18e861d133101ee03d800d131e0cd21d4c40f17e90cd603d800d1b7e01a4025806b17b215dc5d7407b801a09e4022807b02b306544bd411989aa0a8a03dc07b001a0114307827906a60bac16e835119b60cbc0ac8dbf0c22160419a407b82b20034022807b0232048c1d48bdb1ace2f521d4cdbf00d20114309860f067f1354111c6130c222fac5d98bfb19260c741118bf0823301ac0258159001a09e403d8ccb013236fc03486130c2204641d4833e8233056408c800c80f7056403d800d1b7e2e145ed80690c2618e657b8bb280f705640068dbf00d201ac02586130c2201ec5e980990cc61cd436183a9174e2ea40928bd700ee1b2a1d4c6670e161b9c257800d1b7e01a4309860f0c7218744cc84bb063a136c5b4407b82b2003413c8dbf00d201ac025860f0c2216742d183a900f62dba335c3d90f1d01ee257807b10750ea6006827902b2183c30885a10a2e16742d18dbf095e01a4035804b0c2e184c27383a915ee2da21d4c61309b635843cc866a82b3003413c8dbf008a183c0ac832f06a6336c4bd82dd05d60ea4294820f0b0301ac0258ba504de026433287230cde2cec6dc813716d914a62068bc88753056400680450c1e09e41a982eb06a20d54197897b19b636fc034806b0096184c2c0820f075214a4203878304de026433086630e661cd433e86c30996135c0928b73168204dc0de412586da250a005c3a300160db40928b408f07003466d8cf28a531e0c5d943a980d201ac02584af0a5209bc04c86650e461aec69a86130c1e18441d4458182b2003466d840f179e056400680450c1e09e41a982eb081e185c273832f12f636fc034806b0096184c30885290b02026435c823915762a9c25a8a8e8d73184c3078999132212d44c245818812056400680450c1e09e41a982eb065e25ec02586650e4619bc2c08b73168204dc06b84510241160633287230d76056400680450c1e09e41a886110d9a145c15785988a53185c273861316d22cdc26d8451151505662c08159032a0a8c2058bd482b316040068dbf02b201a430986110a520cfe5d38bd51752))) (q (q (ReplayFast.packedGroup 6 0x1140258cd51abe017c16e82230262049c68b40ab800a2f640028b9b00620494035804b023204ec04c86610e661a6c04380690c26183c308815f01b6051405580b30a2e065c1118abb047f15b455c42238c2618442bd8575047e26520cbc3b117d9057e0188119010e003403486130c1e2ed456583b51aba088c30e83650dbe2da20a2c0990cc21ccc34d813f05ba06ac14840db80ea021c30880da8063001408c800d00d200c206dc0db048d00c62e285cb073e14ac309860f0c2a18445cd85af17ee147c0188ab2824b06540c58b6e823304640068ddf010e00145cd8bd9038a06540a24119810e00143088b9b175e2f6413880750506091c0ca80db837e0512043c005001a2efa002c00507e60fdc1f88bf9056e3312032c31d05be23aa005c6130c223532002c00d0016026c0068615001616bc0028069008a184c3078065010e04646df819701b6035419f40db801604646df8bd300d6012c0348005001a18542d78065032e065404c86630e6a19e433087330c9a053c06d4119810e0114309860f0232002c09d806500d6012c0af800b027601ac02580990cc21ccc34d8065001a18542d780690c26183c09285a5157a265c11fc33305310496005813b00d6012c04c86610e6619340328ba100c6000c0a2408780ca003430a800b0b5e001403480871b7e2f4c0cb81950249065e309861117522f545d385a519260942092c06b0096026433187350cf21984399864d1b7e003430a800b0b5e0014034814f024a102c111867b01b504963098bed1756169418e8996810f01940068615001616bc0028069010e102c151800b00ca04ec035804b024a057e32c8ba8824b01a4002800b001a18542d78087081602cc0538611024a091c0df8145174203545cf414580d6012c04c86650e461a3c0348ccf03fa0b740d5412580d6012c04c86630e6a19e433087330c9a003430a800b0b5e0014034814f0446035406dcdcf047d0356309860f0b4a187455e40878b9617145f6852b01a901960068615001616bc00280690c26183c3088bb917762f140af8c93177a021c5c28bc30c3a01940ca806b009609d404c86690dd21c34333870b0dce198c39a86c30cc21ccc32680690c3a12ec2c4841306d5021e00680751b162e4413a819500d201ac02586130c1e1844059840b048e2f0c0df861d0672019655d856d1579002e00280450c1e002c144835300ca048c173852880cb003403280870102350413283b7172d021e022860f05120d4c16e806b0096103c2068b9717d609940cb8a9d013220145d54065977610341db875501020a6c5d1400b800a0034034806b0096002c0328dbf02460174207840d05462f545d58099063a0efa032c00500160114309860f00ca0464002800b00ca01ac025860f0c22021c5ea8b95076e09945d381c501b3365467c4087800a002c2b5806900d6012c309860f0c22099c04c86630e6a19e4043831d132a26640b0800901b60364092899309e617ac29084d90dfd04962928d95172d021e035804b000a002c13380990cca1c8c3478065028a183c3088283076e168428b82fc80cb01ac025860f0c2202cc207840d05462e5c5ea827101321994391868f00ca145c661859880cb2e5c0258d5f05f9002e2b5800d00d201ac02586130c1e18445dc8bbb032a324c20683b7177a1d545d18dc11722240c0e289951332365404c85411326198c2f587350a4219e437f81610e6e036c06c83ac800b003403486130b96171430786150c220e7c00285af00161a8c043852b01aa09a45c8851f00632b14558400b80160114309860f023200140188dbf17a601a400686150b5e057c005806b0096184c30880990cc2198c39987350d8e1b0c0328ba9174e1694092879f082e31745eb4065800a00c46df8bd300d6012c04c86630e6a19e433087330d8e1934034800d0c2a16bc0af800b008a019418e823e80cb184c3078bb50b4a2af420d861d09ae13445d94031801a185400285af00160e7c034806b0096172c2e2813b0a5600c404c8195175203545dc4031873e17142e5852b027618542d780450c26183c33086650e661c8c32686bb0d1e0d0c26a803101aa34dc02a806481ab16941344065808a012c5d08d3700c60194001813103fa0b740964031873e17142e5852b0c26183c5dc8b91178a2f0c30e851f1569001600580690c26183c308856b000a0cbc144859d0b4214c45218c6b148100160058123008a184c30781190016003403580450096183c30880311bbe026433086630cca1ccc39a87230c9a19e435d868f047e0c745ca8b1319aa018c032851705ba001409885a1074602ac08d812d167900c600680d50062240c1328b9480630354005806b0096183c3088099028a36941418a9b00610516035804b01321994391868f0cc61cd433c86610e661a6c32680690c1e18445c78ba71626018c28b80010006165c0b081fd0b460cc414c40d5801a2ee45d18da505060adc3c18bc28017003403486130c2a184406a8dbf00161a8c2d7815f028a06541518ba9174e101c2d2825197ae14fc55b414580d2003406a8dbf00161a8c5e9806b0096026433086630cca1ccc39a87230c9a19e435d8145063608fe034806b00961dba0afc6130c1e18446e08bc5132a26642b78996828b18542d786130c1e18445d38ba3176a169455e8ab70c3a) (ReplayFast.packedGroup 6 0x1c8c33783ff0a7e2e645a083ad164d0ffe0258b47165a0eb45d0426987de02cc053804b00b609a45c78b3700de0b7c04c8d330f49046606183ef000205a402586130c222d645b18c931a8e2d6c124824b00de2d2c57d8099006a0f646c1807e81b7001408c821b00c302cc30880a70c2601140b68027048e037c0688d4b000205a42e785c505e6018420380db078306645a38b4102ab14fc59b40db9212030c1f7800102d2012c0aa82b700da026433287230cde036c025851f168e2cb41d6c2df0f3905561cf85c50b9614ac06183ef0166029c025860f016e2fcc5cc826916822c9c0e2806d02a901866a585cf0b8a0bcc1cf85cb0a5602cc30880a70c2601140b68027048e242406f80d10052030c1f7800102d2012c0a3841107a20f5419e80611a3601b404c86610e661b1c20b841509b60eb42b68b78875b184c3078ab5096a2a3219ec001028e0e7c2e285cb0a562424025860f17f62ecc5cf8b45165601b428f81c502ab0b7c09a8c8b1281018648480c3000205a40258061056e01b404c86610cca1ccc39186c70d76105443b84b1168e05545d042b7976a147c5c74061873e17142e5852b1212030c025827500da018213ac60f176a2e3c59b861d05be250208cc21b00022d8c13a839f01860fbc0b486130b961714307852b169a147c15b8d47080e2d8408c83c0856f0004025824b1af22bea08cc00116c62d3428f839f0b8a172c295827501860fbc025860f028e10445b0861d0f4e018604c86610cca1ccc39186c70d76197a002c001008a185c309827d074e00145aa80731a0205b400d80df023200042c18b550c2601cc022816d01be2c8c09a8d9f00960fbc204840f081a2f5c5ed8bd506da0182002c0051b2d0a6e30b86130c2a01cc038807715f60fa43358b5a800b00141d38001008a184c30780a707de10242078147075a0a6c5ae83a917de352c0b6806f168603442288a95130a0cf415b43ad8002103c0a3840d07de029c1d3827d00960a94036826d01321984399864d07590a6e000840f028e10241f780a7000a0e9c13e80450c26183c14d826916b62fc4036826d1a9605b45a080d108a22a544c282b786760a3a14dc29b1b7e0004207814707de02b405383a704fa01140258613056e352c0b6802701a2037c1ff85170d9a02dc35e826d0e162ecc59b8b1f0ce211440dc43ff8b9e1714106821705dd0ade14d8dbf0002103c0a383ef074e09f43078611169e09b415b429b8002103c0a3840907de029c1d3827d008a184c1ff8b9904d22d6c5f8827100da0a6a1ffc001081e051c1f780a704fa0114309861107fe05b40138247083609b4241c271171d106e1d3827d0c1e184415b43ff8002103c0a383ef074e09f43078611169a09c415bc5ad016d00161d3827d0002011430b8613000a2d540398d0102da006c06f81190002160c5aa861300e601140b680df164604d46cf816900960fbc204840f081a2f5c5ed82b717a90cfe0398d0102da006c06f8119867e02d2002c3a71b2e00042078147081a10241f780a7000a09b4036827d008a012c30980990cc2199439987230c9a19bc1d6811916ba0ea46a5816d1686034406f83bf88a206e459443ad80020114025861316b2352c0b68b3f01be2c941b5c0331739046600080450096184c08c8b5b17e2352c0b68b4101a2037c22881b9164d0bf6000840f028e10241f780a7008a184c08c8b5b17e22e6414dcd4b02da2d04068815985be15c2002c27d0002011430b8613000a0a6c6df8baf169e05640398d0102da037c17e8db7067f03340c342fd80022d3c6a58b370c2601cc022816d01be2c7c09a803302d2012c204840f081a09a45d982a5056f0ef4030c45100c20e8c686864c84a3000402286130c222d545d3807304a10a6e6cb800504fa00040538409081e103414d82a504d2051c138806f07de09f4000804b0132199439186bb02322d741d4815d1a9633445a142a580020114309861116b209445d5429b800201143098611169a09445c7426980020114309861116b62eb4128cd5902d904660008169077204620a3c199033a2d146a58b60823301bc025860f0c2202dc04c85170cc2166439985a319ed02de025806f1a561b32006cb951752184c2e585c50c2214ac5ea851f1561001605b80bf1b5d00061d3800d000a000404d406980963242000c001000a184430783ef051235b2002c001001a01a4309860f0c2204640a38125000a0c744ca89990afe0d945bc822386b6253a002c001028e001430986111b462ea46498d86832f13545ed41478232000400280450c2618445ec814717d2324c5f783fb0905051e00083ef024600141fc83ff17de2f7c5fa41418356051a08cc1190281057e1ad8146828b184c308857c8283000400286130c222fdc20083fd17d2324c5f741259a9e2f1208cc001010e2f4456583fb056e2eca043c3ef1b4a0edc4ce4001801a0004043809a8157012c0a0408780020034329403183560d940a34001800a0494035804b010e00340008dbf00ba026433187350d2e19e40188bd900d201ac18e82a4806336fc5d74001800a0494043806b0096046409d80990cc2198c33287330e6a1c8c326869b0cf21a3c01880ab17b201a4002813b0c26184418e8995155e000406dc63517410006092806b00d20c740b0800101a2184c3b4860f1332)) (q (ReplayFast.packedGroup 6 0x11402c8d44812700c4002800102d202dc6df85211a96356c06c83c10a42184c039804502da037c6a58909073e024c0258119175a2d04593813d80da09a208cc909009601bc04c86610e6619f4326800102d2352c06d861300e601140b680df1a0205bc08c853f195a2de41ad81b681b705545a340d9977a2e8c29f8bc4816f00c40028001027602dc06c81470372018420a40d9800a00c409d80b70c2601cc022816d01be03440138d4b1ab6183c06c84d5006204ec00280b700e6352c6ad8613008a05b401380d101be03641cf809300960a5c04c86650e4619bc09e8031000a04ec05b8d4b052e184c039804502da03446ad839f012606c406d42978b8a0e7c2e5852b00de2fcc5a08bf1052611443cb41b1873e17142e5852b00960d0c6678ab90a3e3604198813e81b72ef46e88b39036201bc14740d98c2202cc1238410816f0e7c049800116c62d6c5a680b7031e2d2205bc51f00de00045a880c100960ce40e08b4b04522d4a018c031024600c40dc8031008a184c30784d5000a00c405b80d900e6352c0228d5b0c2605b406f82970506240c02580db171e2df459a8b1d173e01b409a831f1a39036e0028031016e03640398d4b008a356c309816d0036037c14b82830052240c06d8275075e0a940e2806d0096145c6ca8d5f07f61a4c5a28b2b0dd20b7c09a8654852f240c30786110b4214945cb81b904eb2cfc13a8b2481b72c7c13a8b3681b3240c00080450c26183c5ad8b4d09aa00045ac83b7169e07140378b510182012c3078611028e2d8414b80d8816f00c40918031016e352c0dc80051ab6184c039804502da037c4818d930506036c17ecb99054b2d04593827585be04d467741b980020114309860f09aa051a06dc36d07f201bc481861300e601140b680df01a2352c02580990cc2198c33287330e6a1c8c32686370cde1a3c06d8275027b2cd458e813d037109d63098073008a05b406f80d11a96012c0e2800f00662c5416f8cd481b7184c039804502da037c6a58b1f166e036c5c740b7806200045ad8123000a00045a880450c26183c26a8001169a364c1418b4f038a0fe403782670182012c3078611028e2c6a018c0050002011402586130c22029c05983ef081e10341d38147016e352c0b6802701be091c02e803117ce2cfc592806f04d300cc09a8d1c8063001405980a70c26011405b816d004e352c05680310a4e09a202ecddf00ba2e8a134c5cf0b8a083410f82ee82330e9c0258b1f06d62cda018c0b30c22029c3098045000a02dc0b68027048e037c0688d4b0002103c0a383a707de012c481826900da026433087330c9a00c41d38b9b16862ca406dc1350c7900c600289030002103c0a383a7016618440538613008a02dc0b68027048e352c06880df04d201b42e785c505e60bf401840b78002103c0a383a7081a0fbc059804b0c1e18445a88b5b16ba2d845ac826700de02dc04c85170cc2166439985a30d8e35845a44005800205a4022804b0c26184400280db16aa160c5d4807302da367c01480df164604d408c806d04de14fc5eb83d307de101c1d38bdb0336347208cc0db04a209dc5d340db800a011430b86130c2a184406d81191b7e09e419f852100ee0f3c1e98c851b6d046606d8001008a184c308811904ea01dc64983d316b200a40b642758232001409d80db008a184c2e785c50c1e09d46a5833f05e61354152452980962d1c5da8ba103320b7c67083fe854b09dc3098073008a05b406f80d11a9600040b4804b0c1e051c152833d159605145cc8b41164e071430e82df026a047c338870b053e1a444a2856d04090cf63098073008a05b406f80d11a9600040b4804b00de0ff429f8b8f163e2cdc09a82df023e19c43858667013202fc5b442a58002051c3098073008a05b406f80d11a96012c5da8bfb07fe01b46ee86710e16199c43c809884eb00040228b590a42016403a8277055202d208cc0db008a184c30784d50b8a00142e5839f0a5604ec06d8001008a012c309860f0c22051c08c83b500ee0f4c0148369197a2d8c5b08519080218741d287a70d761c8c33283a7013104662e280050b960e7c295813b01b600040b480450b9e183c049833d054a352c19f82f304ee046403683430a7e0a4c5f88b410c3a09d21a1c61300e601140b680d11a9600040a38b471a6e2e8416f8879051d0cf6002839f012600040a3813b01b605a4022804b0c26173c2e280c30a5201cc6a5816d067e0bcc06880df04ee046419e806d0132199439186bb0cde0d0c1ff84511a5114a6061839f012600045b18b4d16b6147c05b433f8c2e184c19f4521800227da06dc21b01b5106e59b821116d10a960008b5c81b7000406d8415028e02cc0538005008a184c308813b054a2d746a5816d004e034406f82470d2a0e9c20844158166029c0008169008a184c3088b81080e2d745f7816d0a7e009c1238bae854b171400285cb073e14ac06d80010c1e2fdc5ae8b9b17ea147c6a5861d168609d62288a9e823317142e5839f0a562ecc15b827481b7086c00080db054a051c002813b02310a9605980a7000205a40228aff1ace101c152853f17cd046606183ef0166029c022804b0c26184408c8d4b02da009c06880df048e10441da8c9315962e5c59f8b2500da0b7c09a8d2088230fbc0008169009609a403680990cca) (ReplayFast.packedGroup 6 0x25c00280450c1e18442908b4f05120d441a9835505ba01a404a85a30d2616742cc86e9081a145c35f8b5d0d9a2d62018c40f1b2d002e00283a700621a8c002800b074e00c4022860f050a0d4c17582dd06a20d546df80770c26016c680816d016e0cfc0b780d10812106c137820e80b7011400283a700c200c60058077008a184c308800700b605b401483d301660fbc20481510061016e0058007000a00045a68b5104ca024c04d400b874e001400580450c1e0a141a982eb05ce0d446df808106ce184c06a8073008a05b40688d0102de00146bd860f06a60b741a88355000205a402d8617067e36ac6d8841b030e09bc11c820f0f96103c04682af09ce1f243e88d390f99035600280450c1e0d4400081690c2214845a7826304722d4433b8b5d16922cbc30b840f081a2d842738d1f16b10206002800b008a183c142835305ce0d440408367016f184c039804502da0344680816f000a35ec307828506a60bac16e835106aa36fc02b804b067e36ac20d80a107de01b46838099163200cc5614081800a002c02280618c1e0a141a982e700022d4a005c0050b9e171400580611a96356c6da8da106be0bc2030c0bf00022d22005c005008a184c2e785c50c1e1844005826106a20d4c1aa82dd00c201cc6a58d0102da0bc40b7802701a20d7c12386330835018600280450c1e09841a88001169a09946d48b508017001402286130c22002c039816d004e354c0038005013601841f78613001601cc022816d01a234040b780051a96001c3078611051216841a8835306aa0b7420d808107f2261c5a04061800a002c6cd80318c2601cc022816d01a2009c680816f1a960014025860f0c220d441a9824706aa0b746d5841b00da026433086650e661c8c33e866f036e047c598400b800e0014197800116a22d6c5a6800b07fa19fa005c00116b601bc00280450096183c04c8a9d0cca14845a7872305121a3c28d8352800f001400080450b9e1714307827b06a20d4c1af83ab05e1001600080450096184c3088005000e2d545dc858300e6352c0b68d5b004e00a406880df00162f5c64983d307a22f5405983ef0812101c1ea8251048e2f4c5d48bdb00da066c0aa809880170004003858316aa184c039804502da037c5918135000a356c6cf816900de002c5ca8dbf174e017429f8ba9006237ac0cd8bdb006f103c091403187de0fe43aa8bd4801700040038583001606345b7400b800a001c5dc80010b062d543098073008a05b406f8b23026a356c31e864d0e661984132806f0096183c04c83ef07f6065a003c00500020114309860f0062001c02b8dbf00ba02dc03086110c26324c03b83b500020114025860f0c2a00dc662800b16b22b2c060816d00da00a41e983d107de101c1ea809917d216bc0a286610b4a035430e873315421b1c2588418806f18443098077008a012c01b81191a0205b46ad802901a2037c1e983d107de101c1ea813f027a055404c806d166e1e545d941558096198433287330e461b1c337815516860efc5fa41558b4a105a09ec04b176a2d1c09e8b2c827f05bc59c8b21174600cc09a806d1b76023458241198002011402586130c1e2d445978d2716c6030420080990cc2199433487330e461ba436386bb0e1a046403e83690746114426a8b60806f0004022804b1a962d446938b630182100404c86610cca19a439987230dd2193436386bb0e1a046403e802906e22d5c01b8d76823300045b1840116a2030430a840716ba16bc5b0834101a902de2048122800f184c0188001008a183c00380619a1e051a003c005120618443098031192601dc1da8001008a001c0058b59172e03046a5816d01be09d2003c0050062240c04986110c2601dc02285cf0b8a183c0038d4b02da0bcc01483d300c2101c5a18b9b17ee2fd416f861d08a224da003c90301260ed4000804b16c62d445a68519080203045898641000e07fa049c6110c26324c0008045009610246d2807d00520dc465e8b5716a22d6469380370182018c32687330cc202641f98b5c806300040b48031012636fc2908d4b078200c40498dbf0a42184c039804502da037c0028d5b1a962424025860f016e2d045938bad006604d40368ac301320fbc6ee84d517e102de01880931b7e14843098073008a05b406f80051ab6352c484804b0c1e01bc05b809907de0fec1fe8cd2816f00040b48dbf01b6012c33087330c9a02dc29f836b163d02de33087330c9a012c1b58b2c8127024c018800500020114309860f027602dc6a581190332051c65c8b3e823300140188093027602dc3098073008a05b406f8d5b1a960bf4018813b000a024c05b8d4b0b9e17141798119027e0ff41f88bf6827f01bc3098073008a05b406f80d11ab6352c02580990cc2199439987230c9a19bc1ff813f02aa2df459a8b9d16390556037804b01321994391868f0cc21ccc34d8657000205a414a8ccf0ada06ac19c82030772000c0e082df00fe2ccc1268af8827f012c59c8b21075a2e4208cc61300e601140b680df01a2352c19e8528816f00040228b630a422d445ad8b59169a01bc1fe80b71ace051a05bc0c1000205a402580990cc21ccc32680b7165e0b7c11f813e816f030400080b701ba2c5c31e8139169102de02c80750002012c05b81c700be2d2c0178037039200b41b78b56816f))))) (q (q (q (q (ReplayFast.packedGroup 6 0x16845ae851707e20034125824715f606fc02d400d96b62d741f880af0162183c30885a10a2e2d340c4800d018e2d22006c271009e1aba003c0070019016e05e8338800f001c0008aed045a2f2a003c05b0276185c2e785c500ca0bcc00382490496060c118806b0002184c3088ae115b22bd456e8adf15aa013c16f83fd007205cc05c88291b0a0ee441140078b9e171403282f300b6001a032c05b000a069c11880010c2e2bd463c8af315ba0cd4571824b0306043c56a406189020cd4030405b8cda0012018c61709ce00043098c7915e62bbc56e84db132100360008044800f08c40008ae3063a016a002cdad000201140358007000a092c124819504620004576800115ea0ff4570804f0019001e002861100ea09dc123824b0002185c2e785c50c2a0fa4018840f081a001c5b08b5916aa2d6c56d8b4d16ba2bec03283d905e62cbc16f84511249001e0028031081a103c30a861704960fa4308807504ee091c11b80010c26001c5748bd717b212f45ed8bd500ca0f642408b3d08a229ca018c61100ea09dc123801d0c1e1c6c2ce400780d6001c308800500ea09dc123824b049235a4018899d00d2019403d8b9916822f9c5f78b0d17e209c416f80d708a202f4147407b806217142e782f31ad201ac125861100ea09dc12381bf049201ec06b807f09020a9c0a0407f97ea2fac5c58b1106da00e41ec80bd00fe003c31d865a80f7185430b83e90c26183c66e8b4315f20f644ba8a790676249a034c001001a2bb2032c027003a173c2e2822d05da04ba006c00115c22bbc56f8ad504e200e41ec80bd0013371c03f40058b9617143088005000e27dc0ca82a317ae2e545d38ba91ace14fc2958bd5001a147c0ab89a0800f001c5aa8031028d001e01882a2800b0004002800713ee002403480450b9e171417986130c1e0c740328b9916822fcc16f88f90c3a32e45f840658b9e17140324069800201142e280070b9614ac00489f70b9e0014179831d00d22e645a08bf305260b7c47840698012001c4fb85cf0b8a0014032c2f3063a08c402dc0010c222b8456c8dc315e9002600389f70b9e171400282f30c26183c5d38b8f166e2ed416f8009073e32e4309860f176632dc30e893a8013172c2e28bab0a560adc18b88f0800f173c2e2800505e6000430b861504fa001c0b48b5516b62b6c5a68b4f165e2d7402980cf05be002420680b500e2016c14d4009969a2cbc16f803116b22d84228831511d1001e0028009000e01641cf840d1ace09f42e785c505e6185c309861500ca033c05a807107d201a45eb8cc717b219ac58440698c26184418e87530ed61dcc3b38cdd07720b7c5cc40078b9e171417980071a4e00c40328069045a2f1a034c0311b2e0c741f78d690c2e139c0408cdd00f6035c5cc8be717e201a40ac40818c2623ac35c8b9f05be2d1203dc3ef090233745cf8b770752035c16f80c711da026433186650e6a1c8c33c866f02b606bc08f40658b9e171417980010c262b8456c8ae918f20192004c27d0b9e171417980010c2e184c30a861115c62e9c5d68b8f166e014c06782df0012103405a80710eba1d6c02dc3e907721d62004cb370c2600c45d58bb308a2120449740058012001402d89f680c32fec30b84e700c22fda02dc23100b50186309831d066a264426d8b7880b7000430985cb0b8a18445708ae915da2bd418e853f132a31e46b3852b0b0e2baa002c00700b62d745a480c7000a365a02dcd970012001c207800500b601a40308b77018e0ea2034cbef018e2dca030c31d0c2e139c24086b880b72f640638b6e8017000456e80c715dd00260008ae3045a2e92003c00704da09ac5ca400789062e9a002c40d1ad2103c1f78d2700020264002800b000e002456d822d16a500262078001001201161188ae880130b74000814118f208b45e58481179d001e1f7840d1ad2026433287230d1e029c13e80070c922d32003c3ef081a35a404c86650e461a3c20785cf0b8a001c1768cd5172a2e645cf84810281001e1f7840d1ad2026433287230d1e198c39a8679081e0004003831d001208b40fe8ae0801300240e28161173212045cf400b845e0d8a003c001045a2ba2002c6670e161b9c33187350cf20fbc5d38bad169e2eac5d78bb316d2120426d84b9089e01ea000c60f008a00140058001050a0d441a9835505ba0bac003805b19b20184203833e80b700043518004800f001400080450c1e0a141a982e706a20d9c003800500020114307828506a60bac16e835106aa36fc19f809300c2103c1074007800a0004022860f050a0d4c1758dbf001634bc01b85208003001402286130c1e184402d8077000205b401483d30166101c1a8835306aa0b74030400180b601dc003800b0122025c0028001008a184c3078611169a2d440348b4f05020d441a9824706aa0b7401580ab07a501a6003800116a22d3402d80050136002c0488097000a01143078611051210241a883530b3a0d5416e85a300d1016e02d8007000a020404d4093801600040b48ccd0a7e348a040c005008a184c307828906a20d4c1aa82dd048201863098073008a05b40688d0102de352c00580610422066c5bb4061966206445a2405b800e002c0488097000a0004022804b0c1e18445a68b5100b601d4140824706a20d4c0df8ce480b700045ad800b0122) (ReplayFast.packedGroup 6 0x349456e805b06b6362c1798ccf0776057a006cdbf0c2201443bf8b3f001a036a02dc06f1a9600045728d2515b22b74026819906b6016c56b80d3026601840d18af307f6026433086650e661c8c33e866f037a047c09082dd09620502030c0011a962b64026806f0c26183c680816f036e1a0c385866701320fbc1fd84d515e5016e30a8d9d04b501160698133023d001e0008007042e086457340378076003a00ec00115cd001e0008045000a352c2e785c505e608c4003400b809a013c59a4007829e05a46a580730002184c307861115c22bb456e8ad9009e09c4037818f05be001c57a83fd0a7e2b8c124824b04ee091c56f8ad5004e02e401c8009197a0ee40d1893b0c3a2bca003c06f009e0004308827d15de002c1f880990cca1c8c3478007040a06fc0e2824715c5001e13e815c800b0004002800715b608745a94007800e36cc0024007800e0d940028dbf0c1e184400e8bbd16e62eb41ad831d12b62554049803717e615bc2bd89570a66254a018c0c501722c1200ec005000e0d941108dbf00022b94048803700c1001e002800100620014000801d000e00146df8d27043206546df8bd30002184457a8ae307fa14fc18e87710ebe1cd4331800b0131001e00282790c1e1844003840f1b91001e0028001000e00c610c8ae8803b08645764007800a36fc10c8006801b10343aa400780022b8c18e8030800b00145a9800104662b6a002c00500023622002c00d000a240c0ca806b0b9e17143078365000e00745cc8bbd17e62dcc027835b018a019c5f881a705e62d043c082df121a15fc2b78d3a803b001c0028365001a000400e81a700b62b741198b6c80b7173c2e282f30282240c0ca806b0c1e016c1ad80c50f020eec03280b7166a013469d856f062e256a032c0b71741016e2e785c505e62e446e88359010d00760028365001a000403f8ae517222dac0928bc51786013c00e4007800a0d940068903032a01ac00086130c1e001c5768b99177a2fcc5b9804f06b60314032806717e2016c03484d1012a1a0c38586670d42026410a8ce880d30fbc05b405b977a2dcc062806b0c2e184c3078611161a060c02d81730166212442184d10afe135c0dd406780022bb40298b7317e6065403586170c26183c6ee861d013227ac4ad866102a61ccc424867d1afe060c0db80cb00cd01965de8b7306b62fcc1b2860f0c2a18445d6831d12aa256c2b785af12ad001e0028365001a240c0ca806b000e01ec03f806500d22d9c5bc804f0d022dd40648658810f0c5c47040699206065403580010c26183c1ad80c5010e2e84570851d00d2134404a86830e16199c04c8d671ad101a65d085cb0b8a185420585af173614ac0344087818a0d6c0ca806b010e0ff405bc04f199d021e1ad819500d6184c307808709a9025626b80cb007a014c0de80678262019a043c04f19922e0203fc00506ca00343098087012a0d6c03f8ba10a3a2e7c240877d0039025606a8b7680ff0d9403f80c5009e0ff41b2801d07fa013c0ca806b06ad01fe062804f120606540358bfb1bba120404c807f02be199416e87230d1e089c0fe81c11719021e00086130c1e2bd456e8c7915e60d6c30e89ea80f70d94481819500d60004309860f15ca2e445b58125178a013c00e8bc300f61352040c04f03fd01ee0278b6b00ea1844059840b048e2efc5dd81bf018e1972032c6130c1e338c02dc0750c2a1844688401d9206065403586130b9e171430784810c3a01fc0a089eb05e6050c40181b5036612ec04c8a970dcd001e0028365001a240c0ca806b0b96171430a828b003a016c0308053000e01c406580b5081616bc6b4852b00f60c7403280810cc61cd434b823b038a1d7c5d0407b976a2da45d7835b00d316944fa406590fa2fa2030c0010c222bd45718add0a7e0c746cc405b800a00341b2805b120601a40308b9e803b240c307861101b22e445d18dc1178a1dc44d489550c3a0cdc3af8bc30e6a1a346b3893f1775003603d800512060654035800d17322ef45b9804f06b603140438cce801b0014308807b0506183c6b986150c2201d414182470392097c0df801d120606540358001010e003420780b5019602dc572400d86ca240c0ca806b0c2e184c04a80b7019602d420684e71ad201945cd8b67001a2e7a032c06b032a240c03286650e461a3c33087330d36183c30881ff0a2e16642d180bd01ab1204119807e817b2ddc0628ce8816f00045708add1a4a013c055c35b199d025630b86130c1e2dac5e1848109ce2efc26d89e313220ccc556407b80f602c43078611015e35b202dc00506ca016a03dc00500f6025204bc05300cd02565d6831d177a184c307836516e60d6c12080938c26253c307895b023a2fc2048c0010c262b8c5728add18f20c74111407b80f62e3c18e80051722184c307836516ce0d6c4a7848104822e7a040c3f10b0901fe2e785c505da0d840a0407b800a240c309860f06ca0904034c04f032a01ac02d831d038a1ac4032c065177e2dd45fa80c51ba901961f880990192355a02dc61709ce184c5d18b6917662ebc006c35b0902136c4f14007800a185412d4005800a06240038b5516b62d34037804f04e200344fb8b630492092c1fe8b4b15f600e402d800901722d2202dc3d916b900365a68271009e2d6c0378189016202bc051860f0c22)) (q (ReplayFast.packedGroup 6 0x126c30d43d389de142a1e8c49d04750f3e1928762879b042c19f416b8ac205aa1e5c49f0c350f062b381f304c201aa0eac5d10baa0752139c27301010efe1b88126877b17ec08743bb891a32ea1bfc37f0bad0ede0c181ab01be32ea1d8c5e70bd20ec44ef832313190ece09e86e2876324d417dc34505f60d8a1d7c7270dee142a1d6c58f075717e406d43a988520e6217fc5f705fe01a2167c5b7059d0e9e278850a874b129427343a38bf60d1406c439f878a0faa136c4f104da150a1cec2c501fa04921cac4b309090dd62b684f30a85096e2b4808d04b50db6237825086d703b403d4369851a16a21b0c1550e250d7e03880750ace07cc12e433f83ce01ea0cbc47100d1051e0cb804a8147051c05280a306a60d8a19ac36d1a110c76633862085a704fc21941d38abe186a0bfc4ab07d1024606880910aae167a0a3c30f063a051c153807100ea096c12b855d0ace075c180817f0c0a1c9c37b83250e9e0ce43a6417f8bd20cd20a3c30f063a1d4c0a387430602074a0a3c31f067e1db40eb817f01da0b4c3a382bb059e051c3988c77061a1d020bfc07100e605fa1adc33b18d50d661dc848486af108421a434180ee01cc24d834086a317cc6524343883e117421a431d863a1dd20aec07100420044039815d02fd0c76180831c8683109c062433f80e201d4039825d067b18640c1433989e21432171c1e704b9073e17181cf0e610cd61928744863f01c403984a503050c761928750862f16342d741d3865a1d1a0e8c1d103a6175a18ac6d10dd6137a17ec1c103b10bce081807a85df17ac31042eb881a017a173c7390e490b7e210848685bb144416dcc710c090b660df854485af16a416ac6450e59039e0738cba856f067c07280b8800f101400342b5867632c2120c4ab04810a96418832b12950a8e22c8ca8853713bc2864297894a1392149c4a509d50a46188828f854e0d9a145c0ff00fd09ee0f3806a84f3128430d42778942025208bc0df00cd044e08b8013022509d62b7862084e3155c30d426f862201a2003c377000d09b628581550e0909ae308821c84d30e5400b839c84c7010c1f18371072d09862e980aa84a3126c21380d6849b180429e424b84121bdc28585b5086509262ed861a848f07cc0924241811a061a11fc30300f508f61c680aa8477177c30d423988ae138a118c4f5010d08b637584dc844f3264303422388421b4c37042218bbe08762ae861a842f0ad41b342158e4e181a108c4f909ee00b2107c465086a03b40c3420d884e02f2102c5630c35080e085812483ff040406b41fd83da01aa0e3c2af0b5d0716180807a837f1aac38241bd8d56181a0ddc4f10a9106e62108488836f01c40c141b38086023a0d8c4fb010d06ae2528186807b00f404741a98ad20faa0d3c0e700cd05ce2ac81728337019c67f80e901790666254861a832f33b4040419582ae1b84242418f858201aa0c6c59301b5062e0d4834a81c3044408b80e100d50626205805e82e713d406841718bb2186a0b3c167069505b60d2800c82d7129c30d4169881a133a020c041012d059e14480da82c3156c30d40338dba1212018c18b02e200cc018415f86ea0dcc2eb415d822a056e254818280c735ac0ad4001800231e2025c04b00c5013e02781fc80db01b411e415b80a20e920acc41307b5055e395871c82ab1cac37c41538e6e1b120a8c7230d11051e35a86a6828b1bcc37841438de61b9209fc6f30dad04f638b870682771c5c380412f8e2e1bea05fc73b017d04b639a868682571c842dd41298e3e16ea05fc7190b7500c605f804b0061049e03b83ca824b177c16c412380ee0f32090c07707a1047e308855080af015c106411d80ea091a08cc60f0c61043e307862c81b7183c31540d98c1e18ba06bc5dd08910356309849081a318442a940c78c26124a062c613092902f6309848e8177015409340b980aa04ba047c071011d02de02a81288157176c28a40998bba113204ac5dd088d024e2ee844a812318442aa40878c22153a03fc5df05ad01ee2ef82da80d7177c16a40698bb21832033c07302cd0196039816a80c3184c24b405f80b20ec202ec3770861016e02b8c5a809b0004579404580022bc201dc00115d500e60008ad8806f000457440318e12017a00ec0dd001f0154095400d80aa04b2005c56904b1002601e8053197d001e02c83b2800b002c5e5800b178e0014003800b00de053c2e785c51a960bbc0b4836102820eec0048dbf00ba003402e8bb716da06640268060801b01bc6a58b31167201941ad800c801300140058007003a08ac004400b800a001c005800115da08745cc8227170e07045eb89031a962d0402682df03fa1a2c399869b177a2dcc062835b0521002e119805a80130d946a5800b0b9e1714179806f029e05a4481814107760ef41dc80650332003c0048b6b16ce2d9416f86431a7a1a4c37486690c7e026405d876101a600da004c1991206352c00580091b3a0112004c03101562c145bf80390011003e6a5800b12060194039861302da034406f806716ce2d9458c82df038200ec0fe800f1a061a4a033c61300e605b406f81991206352c005804580c2002c5c88b2116fe37440e08cf5008901966a58b311672063c030c0c50155016e037814f02d2352c03980010b9e17145748ae515b2099c026819906ca) (ReplayFast.packedGroup 6 0x35ec023800506fb0dc4016413592ca11944af4121824213dc1b880aa826704cc6078bfd026e3032099c13317fe04e460e4133826604d4600407d8056009c3098cbb19f602c403e8004824f0df409346ed935e0cc44a346e982c6035236ec911122e119449041cf8bc6073c65546bf8d7e1b72373c33311c518d631b86348dcb03e401646e385860b1401646df8716042c36946dd92b20cec48546d7896a2a4a369c39d024a0b0c01646cd821601ea360ca6b0d8228920bfc08d02fd1b2e07f807a8d9312dc4b046c788ca239a362c9c30d8726cc23289b88d831194527465d86462662248c4910cb91afe19b833311ed1af64c1832313a91aee24f816301891ae625281708d6f12a40c346b58346060a0d4c4ab03511ace24f80bc8c17182c62246b18106060a357c0b5010602b2353c42f01a91a8e30886a1894a186a34dc69b08b61a6c23487da85ff115c17f469d88c61ff234dc9cb08c61f6222eca230fe2117451946978d2e11a43f646979506118c3fd4695936a23ec08d87d68d27178c2f489448d230adc0c0468f846e0ed42a4468d89e2150a229c4b708a51a2e210841f15211a2618082168d0f046c61346838ade0b5c65544538846114a340c385142119fe18783668cfb0e1450344fd8952035a218c4fd086119ee36784348cf30e1c04942e78ad6036a133c5e305cd032613380c9199d06f631181bd0e7d19de0f081eb005919d625783b5090919ce18682168ce31b7416f466d8cda18221f7c5e907dd19be301866d98e20ce2335c6f704120ce43358434806700cc37a431d863a1c3a17cc2f90cd905560aa86ec862b118418a8c588cdb042c03f466b81da19a60eb81248a1f0e0c2874667820211c406b466589e215120dcc1b907670ecc2a1466381da10e2330c38500aa153c288465f870a17aa32eca1508c21f8a32dca2908ba1f9a1cac421024a02ac07683948cb315ac2578596816702cc14184cd023108b611684848743101c1d046578826270232ac4131441194e2f48cb300a919462108c6e8c9b104c2b785a6802b005401583968a330e2405542d985b2181217ec8b105fa22aa249c64d0926146451144178c9a124c31b87ff082e2a1a326ca19149a116c51446498bc617a42f2894089f313e40f180aa8c8f104c454464388be22b2320c3a10c7f101c20485968c7b13cc2b685448c7718e43de8463119d18e6235845f0f7518de235845f0fc918d63f38463145118ce0398071030918c62f485e7120117de25485f70129151e2b587030a8d074e2ed81d28c5f15bc1ed462d88262982315c2d7069d12260a784888c4321ec19589f88c3b0cdc311460d896e12cc54c45f78126040423e458998e2180a177c57b0b12337c17741c78ac6071a16dc2db074d16962c48cdf0b4917ae1d382d385a61bf22ddc385141916b619489b08b4b15ec2f5861e87df0aec1f745a1870a092a2c3c5870df9166615d85f1017d0bc62fe82f08b2f17d406d437f86fa0dfa2c4c4f30af6150a0ecc15103b1161e09f84388b0b0ca44204583870a325a2c0c1e904b115fe2e6861a8afb0c9c4074227844e137a0cbc57d032d06f62f181bc8afb0ca41928948845b1b441164577811a15c6232820f0c11157e19489d28aab11943018727041e1bdc2da850d03ae135a2a9c5ef066e18822a8c14f0309083e25587270412083a1f6c4f30bca0fb22a7c13f0df915362fc852a837f17940df83748a83204c19588a28a7f119452445318aea192a290c3830155134629084d08a531c9c30244b98e4e18221cac383086d088e1118394876f0edc25c45278e061c442d34521865a0ca4422451d8ade15ec52e449188ce124228dc56f0af6237228cc45f14290e5621083948a2b0cb440c44ff993a1812275ccb30871136e2708c990c110b9e173860689af0a9c12f40e981d2298226ac56f0c95134640b832b114d133e1c881f583ea02aa25ec57505dd12ee3938caa8907119452b42b589060ad225cc8150656229213fc4591369072e0e5827f0239125e44d8327102d12562fa80d88927119422c8a32892311643f2448f891e0cb41928832891f225c1938810891b0cb4192883689070ca4196832510550ede194832d10850ad615a839f86560c8c40542fd88ca22ea15ac80d064e22420cbc89d0646224a056c4a5076d02a62f782b480b312741cf4053806a0bf2018c1390061013625583d880770c440cb40018152014c02c803b0c2602b4307800109aa0132118c5590461032e0d180ca89030cbc1b2445188261372227c2a706c90d0e0798342889b16ac14683668897171c0344277870609da1dec345077906fe0df860688930c9419187b6854b0a941918327107d0eee0748a5f0ada2992074c5750ade296a065c0e9077500f6065803c888f109c06a443189fe00b21e1c55b0a020f0c043441b894a081220cc5970166166220bc45d08c2118c54443af8bca13bc1d7860487db0fb430242738a3e09ca20ac4a701250ffe2518c8e80ab108421940398b8a186a00fc60908420ffa00dc5d10125000625780ad01520154029801f0036184c01c807d197a11440008792809f070402744118aea0cdc17744058bce181a1ffc64708650ff616a834e87f70b9c1a743f3825a1a721f8c54d02390fbe30183ed817e1c921f4c5df18e90f6e2f1861e87b315a404683ec87ab))) (q (q (ReplayFast.packedGroup 6 0xb62281c3291171047e2ae8503048a047a31ac45b0d39069e0d081a68aa712cc2588a3487af0f5c2a1452b98c631a42a9405d80ba14aa07ac0f30f6603d43e044618c6a293423087f08337196c0cd42f5868a0bd41b145878baa10a42158677040510561c2858708291d4631a8a32878b0f143a847a18dce25c20d8c5910361072e10d81cb04ad1e7e01e82348e33016c02b82870e311e7619982668f2b17242e185cf0baa074224bc497064a0cb441c46b9864e2152032c0650189188e19d862282d717740b546798c1a2afa059c0af016517b625087948b1715a41e844a7894e19e211ec30704790fd630886b8855f0abc1fa420d893608322abc5570b15067e0cf8cd6853f158c14f451f82021ada229c5ed08a502ce1a380b288bb147c22e4733944e290c25a8a3687c7010c1b883e30731138e250846d09c5153e277845b0a9d19a6334851089b70e14232873286bb0d7426d43cb8c260f2a107c41f041d1e6e2b181988f2f0cc43cb4799823630aa298c33b0a611ca639484048a9f153c64b4797857e0d423cac46d01ad1d3e23781fe85af0b5c30246638706198a343c4630d0d153e2a7850a8e03128438044a38946139a2c0c567054e160232dc65b159215ec567465b8ade15d4563419b959a2b4c2b68ad0814f029c60140c78336031a141c5910aba06c2068c0d1010e0a0c2cf431d863a169a28fc51f08c611a450a451f8fc6116c3f244918922196c50c4285850a015a034c06b0b9201a201dc5f50075137e36886eb02f2137a238c5590e9d117e15f84d88897147c238844a817b29ac527845f1469019e2fc84c30b2a036a032c06700ca068c05e418b850a062a3a2c8b311520e1445540ef8e8a03bc07880f50f7d03be3fc80ef11951e4e2c683bc8f1f17e406c416782ce03623c1c965036a2522052c33106762712037c06f0149085e18182168f0315740b8477f861209ea3bec56307a91dd610881f30ebd1dce0f986d28ee3217c19389708ecf07cc130c6190ece098409246e98c1a2b02260c4c10dd11a9618386ca8a1b104c2d342cf8dee1a94167850c84e31844138476f8dc6049220ac3850a150e3e1c784148edb079c0c7476b8ad2097a079c76b01e203cc40b476b90ca03bc466431589620c52128c4270bc6094404984570ed30e0c2c4476787160e4c22286d28ec30b1407c82468ebf159c0554147806a051a3aec3990086061a3adc55d010d073e19d82bf0236118c0e7475988b6160a3aac5c90b8e1d5201cc5bd00711a4634881488eab042c09281d70e460e0c28841f183e20434092417f8ad205fa3a9c04306f91d462ad81b08e9f13d4055454b8aba097a1f8c28307e10fce312854b0bad07761f981dc8e9b030c02547498106061a3a3c32512951bb62b182ab0e751afe35f86ec8dd3127c374444988921f1419487b487370dc41cd47458f5e218c07988128dcf0cdc373474386560c8c41643f9865222d21f5c9bd064625a21d9c10b095218ca1a0c41309c10b8e20f845b086904562b2811482b71084078843480eb01c403a82e280e701c4039815a822b129c1c683ea804312946474019868200640388025004200440118111022a127c353433587720ecc24241378ad231d2053cc31026e3092052c3f90669024605380a500ee01d40484741805600a4163450f883a16d42878722847b079c365401b894e0e3400d823c8e7f211442484bd108116262c483a68493159c124417380ea01dc0b941f58ace0e4c0fa40cd84ba0334047473b83ce096239cc385074d0536675850a8297052c119814c8e6f157427d811e85b313cc2b682d8833317740cc473585660d9a305c60b18a51cce12582148e6316442cb43d58bba184c1ea43db89660f6a019c42109e20e1428583b900650d6621183588e5715bc2a247238952024a0c7c2f7031d162e2c581b08e4310642cd840f01b11c7e141811c8b731c2406c44018b721152031c40100c50b5616a85aa8e3b17a42f389128e3700ac01482c702bd1ae62ae86b88807217c42984b310a1004e006800f013a004c04b43f788060fdc26e47198ab21c6230fc00904690fd62b18258868708241a141bd88be06f217cc5e50af6187a0cec2c105f103261fa819d01911c561e480bc8c5715ac0e3452789e204bc09e87150a1913de2b784f706ca0a3431543d18c260f4221bc5270a850b3637b82090a220b3421b471989ea047a223c49b088d07fe25481fe879f0f3c3a443698c8a0da216ac2d50c091c5e15c80be8e2b19940eb823704b1199e2b3801b015507460e8811c835302340d4451f8952199a0e9c60f03a5133e2b484ce847b159411e427386520e7a02cc55b00b1059624f816480c7147c03182728dff126437f4713808e3254088470f91e60c9444644738bea11cc034470d808e0e5a102c60f04091c2e1b1870986920d1c05a4707868e043c13e83648e0311bc27246ff897e139a29fc53f143d1bee2598ca68b3b02bc058859c836f01cc0db43eb80e201dc1f540eb8b8e172407546df87261b7a36bc427085632ea306c60d0dae2aaa376c6ed14011be6464805511a50a7e12e825f053e0472353c187030603e435346f39366116c4da46f1871610a404946a780e600b21bec07706f905960b286a689ef0cbc63540e5833e039405d407d834232ea000c0010306061c039807d01be) (ReplayFast.packedGroup 6 0xc9419388b310aa04a62ef8136824f00cc0948126825715a4046825c825315a40944127806615a409341298c1e0c8c193819707d220f2093c9490c1e065c1f487428067049c29d8032824f00cc0938a0712ba280c09489b10a66050c2108a091422282c27785e50256283409e856b077a06e44874143857e0af448782f5115104f60ab80bf0e0a1bd4332822d067104ae5088a0b0bca282427784210f26243c22f8727140a116c657412986462572093c033024e050c299812b0cfa04ac0c5814d143e288c50e85e5038e0ef448882bf027a13c41dc815702521c140978549053608b611b81d7055d071e50f84f1077215ac3468705027a09b419a414d829a298c2788421070a0e9c17386f50bc217ec05f82bf1241053621081c70cbe0b9c22d85fb029a28b20e3c38514b6153c517414d870a13bc2f2854f029a0afc489412b9472286c52b84210316294c1dc81c714a2163c1d683bd025612bc48c84850dc21aac63141c78842295c27985e5038e15ac1de812b1232086e22f8214838f0ee419a8543095e1c141d18157057e24620c5c58d038d050e09387fb006614cc0a183850316270c4de854f1369062e191812682871f94093412b94ae116c51541278066259c4af896312de0e142108127025625ac1dc821b12d20eb43e584af00aa327c242412b92be1e4c3e5865311c5049e4b1895f08420e14093896b1292257c30781970e86177c20d81350cbd049e4b1895f0c1e1f2c02a8197027e177c3978caf18c625a447185f909f6155c16081270bad00ce019818b0256281c4ae8a0d064626c45018421141213c4192877f06c622a4643834508ae243c15f8535141617c419f80bf01da19ea019c18b025608b40a18033142e28f42788323064a26dc4578305190e115c20a80ed067d09b60ab84af057e0e8c48840338256050c136803303160ae411643198caa2862136c143031604ac1168a1f0b761e342ec8323064a0c9c4df88b710b20c14643836308ae0d24330805503ae1b54365806b025e039c1e98a5b0d6211da0a1c18b025608b43208a1b14a60f3c51c83b914aa1e241918325064e26ec4598855060a0bd41b1891906920d1c0a18a5104da019c357426d94aa29142098c46828713cc2f88142845b25ac4b3895f12c600ce1c283b900661964136412b831604ac5038a1112ba28345018a09084206ee2788323064a26c445482f5121e17a422f852883730afc1f641438ada10841ba81b90e0a0c640ab412b831608b44af8a17143e286c511832313660c9445582f512220afc2f4812b027b108c50a412b89e20ee4094812b027a050c0dd831b18dd0b9e1dc838505cd08b60c5853d0fc608b41c28547148228f41d386fd027e1d645134547831614f43f1822d0646151c1928327070a17e432883b905cf00cc173826c8ca30f3c2fc878d14c622dc42c85df05ea24742f484db1492019c35887070d5e02740d185b88a8f0e144df83b904da00cc27fc56b095e0eaa116ca3914a60c8c4dd8a5514ae0c9445982f5123217a411684ff0ca108b63c485f9064a22cc17a89190bd2177c1938855077210840a7831b0d6229142098465045a180c25787270a8e036a358c3cf0c1e019c252861b0d620cf4384825306c91f8e4b5896712c625bc21087cb0cbd1e06182880c897320443f1443d8646270217fc5a10971063622d8960824f171c093843d0319086e1c288068317086c29a821b03160bfc4ae477f86460c944d8830511510bfe19185911361062e10d818b12be0ae619185911365062e10d818b05fe0e1415c8a3b07a60c8c37e89b7027e1cd422b8c97144d0ae610d818b05fe0c8c210838505721646187828e857326f40cb84ef0efe1db415c88fb0be2053217fc38512c625a417f83d305721bf409f805508ae1cd43bf81968317062c10d89670c320c8c1928327137622cc42a830503ce135c0be833e8437062c30c853d09f616440d88c7b0a9a087c105821b102d062e3078781031516fe25783a485ff10844b38969070a13bc1e9814d0dfa17c409f88e305fe01520c5c5bf0a7a13ec63d85910a9a082c10f85f900ee1d8c203810f0e16062a40cc96712de238c4b285e909b5205e2fc83ab021e0d9c0c5467d942e290451d867d0a9e289a40ac55d1027183c192823b115520462ef880d864a22ca39ac5f519451c2e1e787350e15202e4b488078a9e25823ffc7ff12b920163fd895e90071f944b347ff864626c23fdc32313651f9619189ba8fc7157464747db864e258a2dfc55d0b7d1f6619288ae8b7f183c0b88c8f0b7e021c2c8853c8e2b288c3408a56885f0f3c217871500591d4624e816088c311843a847d584de1f1a3e8c4bf09c91f2e4b0845b12bd1d8e2c883aa8dcb0f3c08386e4879f0f3c1538762890312041a847c183e6097a1e7c3cf0ec60c041b347bf895e0a5a3dec4510a1a0b9e25782e68f6b1ed409242038216080c2ea87228f77042c10185d501ad1ede2508c8e86d7075c1b547b58baa024a3d9c1e704050b5e2f2856d05ad1dae046876a8ef3042c39185d500fd1d8e3bc83230ec51ebe2b1823a844b08940a44303820a0c0a3d3c5950a791e9614087948f472574209896c86070c0c19f469d895202621ebc56d07ae169a245c0f105c510f62458407024d10be217842d0059038e21e80e28cb70f940d942d98bca)) (q (ReplayFast.packedGroup 6 0x4fc0ba804c827f01340938033027e05e424f8563102504fe0c58157027e049c35c8327045a2174425884f10b20bd420f87590bce13c440d86cf057e02fa0c5c13f031601320abc033009a049c0ab849308ea127c134860f0ac61ebc6478be1064a1d120ddc7af101904fe093813f037105360a689b083730c8c193883c827f00cc093804d03721f9424f860f0ac61ebc30d8269092611d409f8be0837300cc0abc4bf074904fe1c285ad0e8904be2ef8270809b00cc097849d009a183c0b8412f825e0a5c09f804d024e0c3c6438325064e22ac426823d08ed04be14b813f009a049c0198157095e131c0dc830f190e115c09787850e1504be1c281bb1462160c36a812f07a614d452e41bb8b421bac1c284af054606ec36a812f07a614d452341b994aa28245228a2b0372104c22c831109ba1bbc322844c82af096c09f804d092a0d241d18597052e17d4093803304fe09bc188845702ae283c112832710950896502841f0ad6059405c8367051a16a43888209064a10d445480ed044a1b2a0abc15714620a8c5144157870a107c2c1865f0daa04bc0ab83d30546291c3988a4884ff11dc39a425b827e013414b8127052206e623b8781190d05e6193884c827f049c09f843c82af197c1e981b8827f055c0268127006604fc25f81788377160c2288a2882f30c8c4d989b1137209fc151413f82ae013409380330b2e15ac09f85d90c1e0c8c19389b3136226e441e8385093e186c2ae89bf09e2142c1b0850c827f126415e84570bb20c8c64789b3136226d42ae8385083e17ac4df404d824e183c09f804d02f104f619189c2809b04fc0938033009a0c942c588b8825308dc146825a809b04fc09e812700660a5c0dd84930c1e0c94094804d068a0ef42b582af0bce0bd4456404d8e3a180c393824b0706162c026822c852f1bfc01941bb806604fc2c58196827f04f40938033027e06ec5108a0314460a5c50c8493064a0c9c455884d05ea127c48888150bd2287c30184f10b121c9c396872f0e0619140a283d70a1a114427f8a1c852f06ec0938033097e0c9c1d2884c837709a414b81bb1422299c38a8a4d082611d42498c5283770a5c09e81270066124c3078325064e0bfc454884b0bbe127c30d855d141a06ec20f8a04857b12643e84297806612fc09e8127064e0a5c1d2885c852f12fc15e845708b60a5c42742bd897e0bfc1d2884a827f049c3fd813d024e04fc19189b113861b1414d89b8827f00cc09e81270932183c19181971362270c11d83850aba26fc1d386fd027e05363ac89b4827b049c307813d0299072607f824082af1f94093414d824e2034019812714360c8c4dd8a0914ae295417a89190bd2053452281c90c060c9c396872f10aa19140a2849f0a1a114425c856b095e294c1d5856d14a1053601984bf024e0c9c1d28854824f049c29d814c824f05344af89670066183c4b68157024e257424e81718ad205c215cc58b12b9049e2fa812712ca0a8c22b84670fa90a8e1c2824b0dd61c4422886590a19049e1c284990fa2258422b8c970daa04bc1e9812682af05342ec860f1292055c4b68967029a257c019826912ba0a8c4b281970572115c2338c8706161f1a15cc413070a182a151c949097e0e943a1414d80660534151856107a2224c0ba832d10590a8e0198967029a25bc4af895d0546257c1c2896f097e0eb440542a392ca04d414dc38509b616c42d982d30a1505364b78967006625b4151829b029a238c1a283a3077a12fc2b5813512c2179c157c6030e5a0da41b2414d92be17a40a688930ad20cb4416808d055e15544b242af897e128a0a6c95f029a107c4b0429b854625bc4b6895f12ce00cc134895d070a0a6c1d184bf12ca04d423a841318a508562d082148547065c019858b12be00cc4ae876d0537259c1c2896f1032238c25f85e9075e0b6c4b4876312d50a060bb882c84db19cc20b423f864e2172113c325117507262418a4482eb183c09b85bd05561dac12d81c902ea047438f8281021d05d61558561062d050e04681a9030a0ed424440ad865222ca019c0330c1e02b40a140e781ce0602093c53512d102b609380ad0bb200cc307813702ea089c116c3250af9089e0568127060a0a3a0bac60f0bb204dc416817502ef0cb444941758bb215a41ff896512c6183c09b882d060a321c22b8961096205dc1ab82a30d9e05d4338417782ee137c16f421b864a22e20dcca610e6229720abc1370e8502b6019860f015a050e4af8129864a0c9c4558129109902b609380330c1e050c0ab80ad02f30c9419388bb02522172056c033024e050c0ab860f064a0c9c05688af02522142056c327064a00cc307842102f21d2c407808d026e16f40568571116102b61e780ac82f30bd42ef8421064e183c0bc81b90361071e0eb86a4837317a4193860f0ad204dc1ff885910a613c4232821a836304dc40d41798bbe1084193860f0ab60fa41ff881b10a617a423286030e4e1b4422f84ef10ae06c433a876282af25bc1e7896308421d94307814d11260cb4416808d026e15c42de8965015b02b404e80b1098a16e20a6c2f511c617a40a6896b0f960c04337836b1969053617a88e30bd2177c307855b07d20ffc416813512ca32d430180ed01e205e439387c7044e1bdc11f84af03ae1d8c14d8968828700cc3078967027b) (ReplayFast.packedGroup 6 0x67e22b82930db9050e4ae80ed028505c63df83fa814b035c05241438956050a0abc6110ab60fa20a4c91105fe243a052c0a50091051e1a3884c814b0294183803302ae1a9407f8307094a06040cf822b02910296019803b069a117423d8147188100ee01d80a511f5055e2498475069a055c0528c40828f14f4117821f046608a428b8c3d1872301c61a8265038203040a340a5807602944a441579246248447d88e3122a244c25b879c80771e8419886e7124500ce01d853b02ae25bc01d80330c1e1e6c11f415d847e25ba0abc15702ba00ec019877d0fb5057601d81570066183c3be879b10a1055e10382fb02ba00ec0ab80330c1e1e6c116415d840a055c12783270076081c0198205060605c40ab821b10a607340ae884e849f00ec0198207060605c4112c3271035055e112882d02ee08144b28225105a081c01983030f8e11ac0d7815712c1089601d80330c1e1e6a102c0330bba00ec25082048437259c4068967040e00ec0198303043605c435c421b807600cc30784a10f5d081e3078033007607563cd8048839b00ec01981710f5906e61dc8314833b118c4b041718bba183c254810b0c36158423e809482bf2484231891282bb17cc258842319361b6c368845f18b213c427783b510b20a0c42b4085845a0a0201dc03b064e0cb4042889282331c84087403b80760214116882c810b021406bc301051d032e1c182dc813321743d6846b10a5021601d804880fb024c3da842b08520892033c29d055202d2024c7430372252201dc03300ce183c25481710092019c2fa8ca300660124033803b0132042c0ae80fb095210ec065818301ae0d9c1b1807d010a131c3854085855a021206bc049061e019a065c03300ce012430784a90bba186c129867e8133019c024803309520264213842b0302032c03e8494813317d430784a90bba186c391818700860e64129815f06ca0d9c1a283050e8102162fa85dd0c1e165c15e863f0b26165408c85051941019e01984a900ce026407d808501ae171c213825481af31fc30780330bba012403380990212042c2548085030604040ae80fb01ae186c2fb838707c200b40e68119034632ec2638c8d033a043c1b2827d056602d20cec6290a7a0b7c2a6411984b60362042c0330092019c04c80fb01ae042403880850232171c2e8818b033a113c0248207055d067606d87a70579046630784a90bba186c1f385f681af183c25485dd0c36156c06b81830dfe01f465d8119098a1e3a08cc07d197602bc05884c50b3604620aac07d1976131406c40d7863e02141d284c3098a02d415782a106c9026630784a90bba186c04c84a90b8e109c215824f03010266254872307ce061a04ac4a901ae0264214875c80cf31fc019819d084e086c080815500ce0124307847d05f602520cec033043603ec254819d03aa09560c1824f80fa032c06c4207881618a429e82070a99075601981090c1e012425485dd0c3601c412a8253049e062c1b3821f03a90676019821b020205540338049033a12a4307847d012a0e8c1de840f0d6a13320cec03300ce06742fb421b8c1e012401984a90bba186c10d85c70e4606040c3808904a60f8c1cc83650052189c12dc20d00f9086e0aa860f009200cc25485dd0c36086c2138723030e0224129839906ca0d1438d421b8c1e012401984a90bba186c10d8181030e094c1b2834900fa1b5c01483748437019c019821b08fa1a7210dc0330952061c0cec1550c1e012401985dd01120e6417d871a82ab00cc08584a9030e00cc024810b0c1e12a42ee861b04aa0712033c033009205541498067043625b2033c033009205541b0860f0952177430d819d04b6019c454425b88ae183c02480330952177430d855d06c20c944b789610f8e25ac632866d0e4a0b2c35482fb054e120447140678aba0c7c07388ad117622dc2f383ab0b1213c4393872d0e0619141eb88b50bf2019c1d28707097e131412d419d806601240aa8185901a259a0aac31f0c1e12a42ee861b021606ac0c0874904aa094c1ce820306ca0f8c157807d09860832073c8bb0f72118c45640958952177406b809502121c6c1cc4049832e039c01984a90bba183c085819d0c3601240c28803061612bc0c080cb01ae024c22b8383026e15741b48323138226c44dc89bf08a205541d3436992da1f1c4b5895d12ca1e0c1d3815506810c2e2fa849506d2059a0c2c30b0895012608584a908da17b43dd869d085201241cc83e709c6032c0c240e7806601cc0cb80e7006612a4085833501ae08f423e413d827a25ba1d5c8bb080a22b21bec64311610dd608084a90126090428f804307310dae115869081cb03940c040e781ce065a113c22712dd0da60d0818081cf00cc1d284bf098a042c25481e701ce04921b0c4a90e9e040423784e5019606021a3c85d08b6213a19ac3cf0b0d0c6e1e7877286230f3c3b342f5879e1dba173c3cf0ee90b7e1e7843084c30f3c13042d3879e1d4a108c3cf04210af61e785b8855f0f3c38442a3879e0df214bc3cf0d4d0a461e786e284ff0f3c36f426f879e1b4a12dc3cf0d5d08961e78676816b0f3c05a402d879e00b20c5c3cf18bd05e6195885282eb0cac426415789621ca209fc32b10b1049e41e832d113901364e1832b10b900ce026853b0066013409f849d0ac2183c11d8127045a)))) (q (q (q (ReplayFast.packedGroup 6 0x24e195881a80fb04f4017c037005e01f40498095014a02a404c80bd064e259423587c7060605da05ec099005e00dc03e8093012a029405485e9064e115c4b384a10bba09c44b585630c36173413b82da813300bc01b807d0126025405280a9105a02f404c8303045902f619d80bd095e0fea054c03301520c9c01980a90efa32ac39286d912c602fc0a340a9905a02a425780bd0efa100a05ec7010f5a073c42740a5805e01f401b80a5017a0c9c4af84690f8e02fe1968217112502f6426882d08d21eb410b822c814b0254049807d006e00bc0528327005e00dc03e8093012a029465587270412259c4af832d1126085c3e380f102b610e44b1838505710296416833b0c56192a04ac03700661dc2049c037040901f60248037806e00bc01980cb00fa024c22b80bd18aa029431b810103fe02542e6816a814b259409783030285024e25485dd04e20294655872518ce02fc08f833b02ba052437d80930efa1f62049c33b19561c9463386fb0e4e12a42ee82710efa178c51e84f10126117a0a4ccab0bc61c9c52484f108be024c097c3251161024e20e84a902161da4049411f814a32ac3928c6709521774138896512d61df44b184b305f214cc4b440bf8efa245c655872518ce245431583da814b12a42ee8271006625c452c892314ca17a427886070e4e1bdc22f811f02160294287407d819600bc01b826d005e00dc06580bf025e01f4339814882bb0cec655872518ce291437d8a390c26127c0dd4149815200cc0a4849f00d905260548cab0e4a319c03686130f5e050c311814882871f9c0e78a2880fb00bc01b80cb025e0804197807c819700dc017812f0196050c22b817082930c9445641438b7e099a097c03312e21a2408fc325117902fe01b802f017e238a065c32f040102fe1928689110501b639984b3096e28a202cc3b3066900de0178037032e07542e787b2806f00cc01d806d006e016419189b9037a26d202cc037005e00cc1a6805900da200c25282bf0bd2201419181970f5e04bc3098005137e26dc1da84f10842065422f84af047212ea01bc02f00660d3401d806d006e01f64b281bd12c100de0cb84a5025e25ac2b1823b0b8a172c3098005006e0ed464982ef12d231b46df821304320962036c03312e20c8c4e2405d8ac20fa202cc8fb0646238a017c02f12de08fc02c802f12de0c8c19289c31176042c0a4402f805e0214019802f0ee2012405f85e900b20c0c02e8327057e0cec42d835b069e15bc39288590d52157417081f90602079c153861f09ad017602c802f00920c0c3e3819d006600bc3b880bf00b2012418187c712da0d3c39286d912c2114c4b183d509ee15744b5402f817e016401984a9005e017419288bd11720cec036845702e201f445881010c7101b619d85dd09aa09ac45b405d805e065c05f8059006625b44b8806d00b901f604a808d0d6d01b6197844e80bb0d3c3928c67095217a42ee827504d625aa017c059095202fc2f4810b00fa047c02e8323005e115c065402f821600bc0a489c0805f0cec15f83b302160b24655864b04ce13543938579095e1bdc356814302ba109c223820d0e46053c1b883830642144433481c300da0a4434c802f03b105760a489b6828712dc0a1414986020cfa0a1c4a9145e1844110405d80b202fc03e811f021617a4019814908ae32ac0a1872712c61bdc21387550e460e0c1e985110a1625a40eb84ed0b6e01ec02e83010075017665587250d5217a4325826705c215ac25781f900ba08320a4c10b0952032e3dd869d03ae032a0a1c03319561c9436c814300760c0c0a3c7c708a625820a1c6c904cd047e4b3880306061fa40e78a2a80fb01641d9810b095202fc2f4803312e2296419189c500fa0e0c05282dc817f0164471820506460c9447d888306061f0c0af87570952042c03e83830066248c48c8cab0e4e1bdc28880a583ae071202cc0a5044e02940198059045a0c9445e88ab116622e444185e30676047c10a85310c96135405f88a9116a15ac45b83c5115d047e22b817105f902fe21085e3042a099c65a88a9096603b404681ab11610166052803312ce257c4b688e3112625c42f7832d05760d3c41687270e4a02fc4b1818d0e060854125895d070602340d48059076a25ac2b7868c817f1b4421080bf059a14241c1838502860b3a052c11f02ba00cc08f8771040a02940a48327109a216c42a8147067617bc10a84d51096216424e81b08293259c4af87cb05fe0ae208fc0a5023e25bc0a4816508ae0a4a0a4c03314d6248419d85ef14ce295c511849f0c2608ec2c5855d0d02298c125873d04e9047e0528033040e047c22b8149033e0cec0b88165847a105a0a4c45705261b0208fc49f043632ac39386ad02ca05243c3891114420afc19d853109aa192c1338a1d023e287a0a4c5e30c26177c10a8149044a04dc5074225867632ac393824b093e184c2ef84d5036204dc2dd41b18c2608820a4c16f0c2606c40a4416599561c9c356849f0f12295448c82bf067614c426a864b04ce2944529811f8ad612bc39b811f02ca08dc21783210112041c2a8421b8066296451282ff0b16284a103c5df0066259c4af818d11c617a44b8896d19560854393895d04960e0c103861309ee1d444b5420792e200ec26a808d00b225aa102c22511c5073648884690f85) (ReplayFast.packedGroup 6 0x394005846901ba05d4072869b0015039607380e50bbe17a425080f3064618143928c6702ba159c64781d502ce25b44b8841112d103ce00584631369039e005846b01ba05e4005846b1371039615a80dd8c02002c22b80dd00e6117206ec00b01ba180419480e681bb1124005846901ba1d1c44f40dd801611ac2f485dd02ba159c4dc80210a6e18142f4872518ce270401d8275138900be15d802e8193042407d8210817f13cc22f40af8ac6027c158879504b1020606e85151101014e2b7868309aa18bc06485a6809703d407987fc805f0afc44840278c1e1eba009c09b00090036155856303f1002e005891d001600344ee832313150036017800b004e02040f685670c0211ec00687dd06461f3a006c2c90236004c1178233043e1cec0068bff183e308c61080c1006a014c096864f009502060058a2f00161fb4017800b004e075450f860108f6065430180810e4a1aa439382090f2e122c08d885903ce02bc095876b001a08bc61340af933e16844bc40818e4e06544e889f313ba27c4277841f08be2552013c00b0c121c9c45b802f0401002e0ae802703aa065430187270e06002c2b385371236247c16b863d051a08dc39d402780161804189815d0a5e14dc0f486090e5a04ec0ca80e51235002e09c832b005e002c0f8808103aa02bc05f8c630e4e08240a0856703da180423d8233045e087c12c8027046e054443482d9023d054608d81e4817f17a4631872704120c8c38180be828307b403d8663078102fe0f680bf045e1d842b3814304b2022411b82030706325c21985b50a8a26242b6898c817f01ec1e080ed070613aa057c08103aa07c412640818c0204e4189815d0a5e07c463181e90e5a04ec2f481bc808b0e6c0bf400b98c61cb432287270e061bdc017860108f602fc0ea80450016062c08d8013045208cc117821f0a7a009e16485670e7608dc040800d801e003401380af0239020660f8c2318422ffc0e0826500a6030434281511a261a7c04082d90529011605f8139005e079c1558537054a180423d856304be00240228c630e4a319c0a08a1514321874086c033144902fe01781390c020c4c0f88c630e5a04ec2f4815d0a5e07a405f8329021a232a0ffc32b103d07ee33784f10b12075e0eb838303fd002e5428a8109e60b6416b8237051a079c005873b14da159c1eb83a714fd062e3fc87fd09e60b6416b8237051a079c005873b0fea159c1eb83a70fed04e647d81cf136a00bc4d9841f137a18c4301872709e6117c4a440138272004c34341398d0e007409c41418bbe1a8206ec32906562022017c0dd039e0654301872d02761804017891b123a0574031831303d214dc072c10d123d018e0f6818a805f037425481cf032a180c39286a90e5a04ec2ee8601005e26fc4de89b50d2a1f5c27981410626227415d859905ca10940fd82070ac60aac29b80e51376018c293420782ba27040f4810c8283079c0c5815c805f03740e781950c0618040a0802f0e5a04ec0ca860102ba07a40c58313037b0fe40868502828305740f4818b1131039636c86a90c02046c22a81bd08460504350847d01ca1a1a094c2d902520b5a0fcc25904be016c30f40dd81ba07c629b815c833f04cc0f241678ac60aac2ee84a1191e0d340b385ae81bb180406e83130426073c0ca83b709a207a4301872d0276067c086c4f305b215b416b82370a460a3412b81f90c3d037610981e9039e18041af80dd08fa038c1c58393040e0a44222806b0466011412440e3873a080c3af85d303e103760f4835f0ace17742508c8f0bfe04341c583930a26081c14880dd0886038c03585d704660112086c39d040604343da4213839e09320e1c5d50385078e232829a8317078c1d9818a81c70dcc07140018c2e0002037c429094d0146028806e841b183c1f9420786be0c6a102c35f0621080e1af82e684030ca44e887dd06862772072c01d01c907fe095868f035107de02380e083cb07940f7c32b06461ea2039c07302160cd427e41e189e207820f2c7ab064e1f120f1c3b304fd078620f87170cd5076609f8955064e210a045c08b045e1daa01bc601006d07563b681cf8a5e0572045c56903ce0cfc13d82c302460384045825f022e0972091c12b0ed6045e14e811c81bf019409180b1022e037a0e2c1eb008e01ea0e1c2c3017a0e3c14841bd823610041a841bb93b20b8c4e741b18ade14aa0c5c10b04061c8c0fb818a835718d454284691001069e49e84651259068e3458432833f15041968584823f047c4ed41958bca06520cec1a70342045c03f4107820e07ac0f0819c820f01ac03d810705210676372829100fd06562f385e9126500be29b802e831707940c5418f87621a4a0c6c1ed0d4905de1c582c3017905c6447832511e9059e3d786ed1b4a00120b1c1a309a505560aa8163097e059a0b5c59d06a5059625784e882bf015446b415d8c0200ba0adc5cf0835051e215814682931d3c2fb414783de078c01641438ace1f0209ec1ed031d04e66028c17027230ca097c32712a5047e195886681fb126430d40df888e101c032c4270936019406f80c481bb177430984270bad02de16082e9016e037403f40bd821a02f2078c3251299032e1918980817f157c46640bd81fa00b2054c8fb014b0ca44414093812623ea04cc3191405025642b832d1169)) (q (ReplayFast.packedGroup 6 0x4c40a48535083209ec0f380910d9a09a204fc09f0142167a048c5d50ba60e04048810680e70524039818d028d01ce23e814901ae01cc20b80cc826304c411e81488263052403b810700560fc437681e7081204c420c8c7d0aba07e2098c535029201dc08383710782051a08bc25d01cf05f411d40cd869a04c2047c14103ce039c2b380cd04f60b0c2e485cf0baa045c047414981ae0122084c2690aba09ec2e985cf0baa08ec25683c90212021a066c0cd04b1010623a849309960104627414781ae01f20a0c1eb05e504fe20b8c40827706bc0d689ee827318440b040fd8c2603f2093c6bf0336310a067c7df06461f4a057c17703f900fe27383a1015d00262ef803f0012033c04f8126826300ec620409786ae21b2020c60d0dd219e42588aa2807f010404b803f00f5049e12b825f0aba074208dc3bf01a1038e13080e280ff0ecc085807e822b1fc451989210f3204465338a1108262932072c7ef0fc2104c3f3409381ca024a087c0a101a104261758380811f159c04740178052005c08840e181c201ea047c07b0206177c073814304b2023c04f81d081eb0a240b5406d80da1ccc2a98a4e81cb0eec072407f870e01fa078c5d3070103a629c803281cb147453440dd84fa166a057c189070102961e081f303ee01ea049c0e914c9006e27784148017002c00d891c810302bc047829e801703c4052800b0102006c06e809301ca179c09d40938c62024a079c45b01e5024e0498139120103c605280f50101002e04081150036002c078812681530a1c087409391fe116c48040818102029400d800b0392024a040c01b0102241c19188ee81030294040801b0016042405485e701ca18c2054c60505b61c9c37b80a902820cac1c2881c82130294005813f09e2071c63940a991fa1ce447f408180160424005801b022a02a404040e782560d7c0f983c100d6040c0734115814a04c400d800b022a04ac07f8092822b0294098801b0016046c08a814108ca051a08ac115028f2414195823d1049050647f832b047a207a08ac6090e4a1c9c0a08115028e0cac41388210bce07820a3c9070c6207844804115811a15dc10785b3022a24c20a0c8ff125624a419585e7022a207a098c01b0126029407a8130824f049c040413f83aa0652098c131003604fc0a0832b104a207441381e3103d050648288fd120e078c47f413f82360292098c00b047a0296098801b014904c647d801b803604c40ec413b88b604e665980f28263002c11e813100362262098c01b137d04ae0f98569024a04ac2e98518825707cc1af812505ea174c2674129858600da08ac6050e4e1c0c37b84f105b6075c19c41018ace00be2ed83ca8037002c017801b047a1d0a079c1f30262325a01bc5c90e3e1e94087401b8256006c005837d006e22ac22d88ac806f03c415a401b805e03cc0178037003604ac29b84a50bb6159c64788b9036222f200dc02f003603ce095839e803703cc09c801b006e04ac08081290a5e22d2080c8db11a2233420f857681e704e400d8037005e04ac29785e9020218143938209022a325c45488b9027613cc079413b8c0a1cb432287270e060f5c079c0f311b1045646788c101e62342080c8c9117e03cc466401b805e006c00580f104e5006e0958037005e002c09c839f02760e3408a8601020217dc00d806f028d03ce20980f2827717a41918503112e1e8c07941398a6e00da054c101015104ae194802e81e70d7416a4037806e09cc017c02f02ba03cc095800b0bd2181439386f3060e04e2098c2e3070603b4098875e827308240f983c100f60e0c0768439054904c62e982468257002c093c105023f08141af81f301c7038c12386f107260a4208dc00b0213041407dc307067d03ce017812681cf0e2414840a9894a061c04482410e9e11bc1d4869c805f02a400585e90c0a1c9c07380f3031a03c437985e90ace07a44da8209083e325c29084ed005e1362079c9b301e31294080846f03020adc0a540e78bd2181439386d10dee02a400580e701e203cc12080fa81e717a430287270e06082437b80ed03760b8c27883a706720e140eb89c681e3002c05485e90c0a1c9c37b86d11366039e252874f020211bc1b6841d03021a740a78383074e27940b28486815326e407389b3015202342b8841f136902a600580f3031a039c361800b01e626cc0b780a901e22282054c131083e17a4301872f028a1cb432280a9113a14b415d83ed137903d60c6800a81e717a407386c301ea03cc301872701f726ec104814d136503d62f486c30c061c9c4e689d713da107c278845f12a103ce36186030e4e1c0c0fd808d139e276420f857081cf315c073407f838601fa073c9b909521774005860101e614dc073838d0aca15fc0a440f3801603cc08082410bd2180c39386d1095204044da89bb1362271425a825106b226da079c4a90066074c073838d07b1039e2f486030e5e0514396864502de04c4054c7770ef627044d886570682143422885ab03220fdc2b98d04801702a40058697015203cc3ee800b08ae039c19587b081e703d4054813f01e503d6054800b08d2287c00580a908ae01cc45b832901e702a44df40e780e6226206ec1ff11fd02a605480dd0125039619588208153002c06e81cd0016115c06e80730151037607380e501ba07ba073c7d701cb) (ReplayFast.packedGroup 6 0xc00786ed02520492007c0d7004a0bdc1848307000608a409285c9058a0134023800f094a05540c0404d8612047c29e403b845e08a417b80030c1e15742a5804701ce08bc17b80030aba0c5c17b80030aba08a409280470bbe008418482c500760c1c012800f88fe105c0078114808f0c24020c02501ae013201fc70d00ed00ee031853c804b1db40e7876d0006035c005855d004a163415585ae804b180429e80d70eda002c2ae80750006183c03b802507120e44148827b045e050c1f28248804b079c06b876d0016157403b83830a6e01d4001803f008e009403580af0baa172416182c50e320a8c118856b0b2601040c6804f051a019c02e8601032a014401d405d899203640ce806080a3115c24984c509d100ee30187270e5a0824322803a809f079c3cf81428083035c3b6800b000601dc0f3803f004a01ac1618047058a0a8c11885930ad617542ae8075015e0e0c29b86010bbe07e4070828d00ce008420b81950c061c9c39682090c8a1aec01dc5a90081009606b876d001601dc2ae80750006183c183822f02860094122803b0e2601160be8248807f035c3b6800b0aba01dc1c1853700ea000c30085df067e03ec08f8247045e08cc00a8c950baa050c01282d3048608c42c9803f0042020c20b80b50c12003c393872d0412191435d8601023e11fc20b800b046215ac02085a702660392020c9c10346032a01fc11f192a050c0d9809d0176047c300847b08ba067a01dc38b017900a62fe820b05e20bb40d280b680371b1c4764003803614dc0014023836a06b443940078fbe04ec423400380220c2406b8007001601cc06b80110612001c01480d7069a006c0f680110612001c00586bf0046066c20c8c370a0e0b24001822f043e08cc342812d187e30ec6048d130c9e099402780350bde1d3418e40238a5e006a003c0d700220c240038073000e035c02080d70022006c0f6800700ee08bc4e0803f18d615ac1188c6100c60172003c0d700220c2401d801b0a5e01dc2ac81ed0466087c117830700a21afc1a684f50ab2001c308804502861d843b5826301120e5c11880d106e602c420780bb0d6632ec073847b08ba008c61c81c1186901162ac86110bbe050c1318231013e196c30d403b81ae006c29786490c0a1c9c104803b008a018c35e80f31469011600d855900ee0114028c051023d011601d804501ae004400d852f0c9207b43028727041208bc0b984f50ab201dc0a18263008608c406886bd013e02c420781b30cb6031c1c48291072a197201dc0d70022006c0f6822f00ee05cc2ac803b01c6014630885df00a100ee01d8c6b0ad608c402ec2630a95011606b89c501ae004400d852f00ee08bc022806900c6050c131805c80d3047c27a8559028604ac131810f0365011606b8011003614bc32481ed0c0a1c94633822f00ee011c022806301f201a43b5801480d30a8c02ec2310ad600ec6354051888a186a022c03b097a04bc39f4041935a0c8c4ff403f86660cdc47a4029801626bc1918a00800f001c0b48086804b157439d4023980e30e461e8c35183230a46258c2d1892030401a826501a6064c028401b80220c240a3401183ce052400d85df0022056c03540118292006c2528025020e008c0088071052d009619f80d700be01040228539003600fc0a480ff021600ec216805d0052130405c861300560d34252827b03ce01a42e482690012029c012405d80ba06243594025885a009403f83b5078e019c11a81cb02f6035425787ed0fd616943f9403f867e09ec0a4802b008201a400d80450292174c2ea84a5021614e4020805f04d200fa022c05f0082106406b800b069a049a020c01b029201040f3814900360fd40a486cd01ae117423d80cc8083129407f836b0d95006e0a4804500360524006c5330019006e020801b07860524015806983ce048a00dc1490082006c02e836f00be01b403e823d03ce1de423b806880db0dec3ad401b803601040a4805f00fa14e403683cd04d101b6036827b00ff1754078407d81ae002c1a686bf0a7a066c031818d08fe105c628405f8a6a017a001c1db0006077a036c04100da14d40a483710ef2006c06b834d047a124423b803b01263142036c01b0082035c00586bf069a017c0cd81111899006e02085010eb60dc41e4801b02921de406b834d007601b40f386cb092101b6265806d189d006e03e80410a6a0dc403b81490ef20f241da80d7069a115c19f80ed007601fc04887ff1006006c1f54091943a02640868575189901fe5348a3f1496088c510407d86e201dc02f853c80e727f419189aa80bf035c297807c808305240208045820e06dc30c807480830524022805d06de1de402f80730a76035c00586bf06f20d3402040738aae00360f3823d0019017e0228073081a14d402f4073829201141b7877906f2017406b834d00e6002c35f8041818a0102039c04506de01cc03bc1ed08e101ce02285250a79017603b8377020d011606b834d029201cc098800500ba04c40398149012214e40d481c500fe0112048c0d7069a04c4002814900e612ac2ef813907d2002c2ce86bf01220f9c0a48073026212ac0db8107030600a41b980c5197502460a48091051603fc2ea85d30c660e04083409182921de423c813e80e701cc29d8090818b127c35980c5081e058a048c0730a72))) (q (q (ReplayFast.packedGroup 5 0x16c29b8235061a000c2ed80fd0032012c0d5818f0c061c9c104801b065a025c432401b919a0d5c46b4019800601242b384d70b0214bc153803d00b614dc009801b046a0c3411b80190d2e0b6404a4019800614bc0248581046e0a9c2b384d7007a016c11a830d0026176c07e8537003618243938209003222dc16c80ef11960d5c46a401b8bb6159c07e861109ea11c402181b304c60e5c050836504621c6c312811a8027004c29b8003092d004e024852f0b02000c0098017846e005c11b8019864a0cb424682d91069005e45b82d91169004e024856709ae00f4153852f0b02016c29b8011046a0c3430084610bb6000c02485670a5e0a9c26b8079007a160402d8235061a14dc00884f508e207d40388245071600b40d9809d0142004c1c186090e4e1cb439781530c8a051400b80d1076a0cb419283dd105d005e647849b088a10fc1b28cff02da0c9407581330f921ef43e640138c760e0c1aa86090e4e1cbc0a981450026323c24d8445087e123c67f864709c2302c60d8031185d004e06883b507ba231c44288950a622312008c2a70a5e159c2ed827901fa1edc30881210832004a007c1590a1a0ed42b58230801323ac472801b001223ca006c4f30ada0ee4209843680130ee40df400780aa29da001c0070a6a000c11e804080070034003800900060b0401440098012001a006c00705ee017a004c52f0065001e3b680070a7200cc001400780120104003800d03ce08f4045400d8082055c0034009800e01041d9810b00b20e3c03781e704dd001e0078011002e001c00780d70c1e1db40f3827b067e08f400685d50b920b0c0048037004608d408b8253053a04641a581a10679005e0078011000e003c00b800d8eda003200bc0330032005c003800f004a14e40f6813d031a105c23e807b003a045200cc00f0022001c2ef855d0041005e003800f0799001e007800700231db4008400781d2005c00380270206003c0f3827b011e0b0c040853c802f001c01380f7020a040c007827b0aba0b0c03a802d008214e42398108800f1db400380170c1e003c2ef8027008214ec64385f50dfe11dc00c842701be0194015863f06fe008c1688009046a019c06e84c901b5001e01d801701d2035c0128006807700cc00780a50c1e12841244017804e00ec00b803f006500ee307800f0bbe0104643802708820872013c00f067d001e00380ce8047015c14280a8801f0bdc001800f008e08a41178023004e158c0be825e80470c2429e82f7001e011c11780030c1e01140a14007804627e44e489e1000e27bc0dc89e88047008c310832b10de218443581b910e5003e01d822905ee) (ReplayFast.packedGroup 4 0x14bc2c0853709ae08dc03c80150166181439387030036001c3af84ed005e0b643958549005a0ee455a402f916e14fc19283ef12fe10844ca40078a5e0e0c393820902a600bc003401b8bd21814393852f000625b4192801b116d005608e801509f100be16c802d07ba0f7c1dc8413154900b63c5872518ce1cb4322879114fa29ec537846500a500761ee83b91475001e29f8019000e29c200cc5a307be18b452440178ace004c308819908e20e0c01085e90006180401485370c0a1c9c1048017064a04d4011801c802f0bf4007c72704121be400b800f003100ae0098559005d008629b8013094a176c2b380210052009c00581210c36001600280f5054e026a014c1010025009e2ac80130bb61a8a012c4a90ebe032433340238e4e0824011800f12ea01544b94023932201544be401d932e01544c0401b919a235c44d88dd084202fa00cc15f1199003e39686450e4e054c0074017917e0154461400d9112223c442888b116e0034443401380920d5400185070c02159c26b85810a5e0a9c01e805b046a0c3429b80130226006420b847f0036005c0258bfd1836304c60a8c11018600d40e0826503ba0a6200dc5670bb613d42388245008606cc1318c95072e028411882c706e6034410683648033004c024856709ae00f4153852f0b02)) (q (ReplayFast.packedGroup 3 0x23b447c83fd0c99003629b80108013184400980050ab20662002c0070026000c00780050a6e04040b8852f001a0c9400488f0800b004c007800b0bb6129429b80290ace186c64781210009003e00380030c0211c41c18027005614dc00a86dd0c12003c1928022802b24b40d3801f1271001e00980030bb617a40108567002e002c0148007095214dc64786050e4e054c297858109ae028c11b8079004a0e0c00a801905b20074462832512ed006645b8019064a25e200ac5e90c0a1c94633801500360c9446f851b06b5006e4d18997133626b42bd83da802b22dc19289a6800f00a400b800b06aa159c01085e90006) (q (ReplayFast.packedGroup 2 0x89a002c0051376035c0c24005800602b2000c00103d20012000c5670bb612ac04681370b82003401c85cb000207a42ed80ab0c2a175a006c5cf0b8604da005c50702b900260018196800b000c0cb8005000f0a9c67340058026000c2ed8007000a12a4004800b0a6e159c647800d0e1e05c4441832511ca) (ReplayFast.packedGroup 0 0x242c88001001a002c0018007032d00060018085001a0004002400d8006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30530 : (runProg 6 (evenMask 217) (s30530,get4 s30530 0) p30530).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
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
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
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
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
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
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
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
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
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
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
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
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4533 := (m.poolC true [37, 50] [2] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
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
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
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
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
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
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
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
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  intro h28 h30 h36 h64 h80 h84 h86 h93 h100 h104 h107 h116 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u22 := (R u86 Z1076 86)
  have u94 := (R u30 Z1500 30)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have good : Claims4 f s30530 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4873 u107 107),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z941 u20 20),Z5652,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u7 Z1996 7),(R Z6789 u80 80),(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3071⟩,⟨⟨(R Z271 u22 22),Z5314,(R Z271 u22 22),(R Z271 u22 22)⟩,⟨(R u71 Z1169 71),(R Z5756 u107 107),(R u71 Z1169 71),(R u71 Z1169 71)⟩,Z2310,Z3471⟩,⟨⟨Z479,(R Z5434 u107 107),Z479,Z479⟩,⟨(R u84 Z1431 84),Z6052,(R u84 Z1431 84),(R u84 Z1431 84)⟩,(R u121 Z2550 121),Z3789⟩,⟨⟨(R (R Z701 u80 80) u94 94),(R Z5548 u93 93),(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,⟨Z1706,(R Z6364 u28 28),Z1706,Z1706⟩,Z2840,Z4455⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4957 u107 107),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u116 (R u84 Z1006 84) 116),(R (R Z5669 u36 36) u100 100),(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨(R u57 Z2089 57),Z7223,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨(R u71 Z322 71),(R Z5343 u107 107),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u84 Z1213 84),(R Z5815 u107 107),(R u84 Z1213 84),(R u84 Z1213 84)⟩,(R u126 Z2386 126),Z3548⟩,⟨⟨Z515,(R (R Z5452 u36 36) u100 100),Z515,Z515⟩,⟨(R Z1473 u61 61),Z6128,(R Z1473 u61 61),(R Z1473 u61 61)⟩,(R Z2634 u52 52),Z3840⟩,⟨⟨(R u71 Z745 71),(R Z5577 u93 93),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1779,Z6448,Z1779,Z1779⟩,Z2877,Z4646⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4986,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1049,(R (R Z5685 u36 36) u100 100),Z1049,Z1049⟩,⟨Z2175,(R Z7737 u28 28),Z2175,Z2175⟩,Z3326⟩,⟨⟨(R u7 Z340 7),(R Z5364 u107 107),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u121 Z1265 121),Z5852,(R u121 Z1265 121),(R u121 Z1265 121)⟩,Z2431,Z3651⟩,⟨⟨Z576,Z5502,Z576,Z576⟩,⟨Z1577,Z6212,Z1577,Z1577⟩,Z2738,(R Z3996 u93 93)⟩,⟨⟨(R u1 Z814 1),(R (R Z5595 u36 36) u100 100),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1897,Z6520,Z1897,Z1897⟩,(R u121 Z2952 121),Z4796⟩⟩,⟨⟨⟨(R Z163 u36 36),Z5010,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1129,(R (R Z5702 u36 36) u100 100),Z1129,Z1129⟩,Z2249,Z3382⟩,⟨⟨(R u65 Z421 65),(R Z5418 u93 93),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1363 u28 28),Z5980,(R Z1363 u28 28),(R Z1363 u28 28)⟩,(R (R Z2480 u46 46) u64 64),Z3737⟩,⟨⟨Z625,(R (R (R (R Z5523 u36 36) u93 93) u100 100) u107 107),Z625,Z625⟩,⟨(R (R Z1654 u94 94) u128 128),Z6284,(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,(R u126 Z2812 126),(R Z4371 u93 93)⟩,⟨⟨(R u84 Z892 84),(R Z5623 u107 107),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1956,Z6614,Z1956,Z1956⟩,Z3018,(R (R Z4838 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4937,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u84 Z948 84),(R (R Z5657 u36 36) u100 100),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u71 Z2019 71),Z6855,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩,⟨⟨(R u86 Z290 86),Z5320,(R u86 Z290 86),(R u86 Z290 86)⟩,⟨(R u71 Z1175 71),Z5772,(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R (R Z2320 u46 46) u61 61),Z3491⟩,⟨⟨Z484,Z5439,Z484,Z484⟩,⟨(R u84 Z1435 84),Z6068,(R u84 Z1435 84),(R u84 Z1435 84)⟩,Z2570,Z3821⟩,⟨⟨Z705,(R (R Z5554 u93 93) u107 107),Z705,Z705⟩,⟨Z1744,(R Z6384 u104 104),Z1744,Z1744⟩,Z2850,(R (R Z4492 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4962,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u116 (R u84 Z1011 84) 116),(R (R (R Z5673 u36 36) u100 100) u107 107),(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨(R u121 Z2117 121),Z7261,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3257⟩,⟨⟨(R u71 Z327 71),(R (R Z5352 u36 36) u100 100),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u86 (R u84 Z1220 84) 86),Z5820,(R u86 (R u84 Z1220 84) 86),(R u86 (R u84 Z1220 84) 86)⟩,(R u126 Z2393 126),Z3572⟩,⟨⟨(R Z541 u107 107),(R Z5464 u107 107),(R Z541 u107 107),(R Z541 u107 107)⟩,⟨(R u62 (R u30 Z1513 30) 62),(R Z6152 u104 104),(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,Z2658,Z3860⟩,⟨⟨(R u71 Z751 71),(R Z5583 u93 93),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1790 u36 36),Z6464,(R Z1790 u36 36),(R Z1790 u36 36)⟩,(R (R (R Z2900 u52 52) u54 54) u64 64),(R Z4737 u93 93)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4990,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u86 Z1103 86),(R (R Z5689 u36 36) u100 100),(R u86 Z1103 86),(R u86 Z1103 86)⟩,⟨Z2185,Z7778,Z2185,Z2185⟩,Z3339⟩,⟨⟨(R u7 Z344 7),Z5375,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1288,Z5866,Z1288,Z1288⟩,Z2443,Z3690⟩,⟨⟨(R Z593 u80 80),(R (R (R Z5509 u36 36) u93 93) u100 100),(R Z593 u80 80),(R Z593 u80 80)⟩,⟨Z1589,(R Z6236 u80 80),Z1589,Z1589⟩,(R (R Z2744 u54 54) u61 61),(R (R Z4266 u36 36) u100 100)⟩,⟨⟨(R u65 Z843 65),Z5606,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1914,(R Z6544 u28 28),Z1914,Z1914⟩,(R u121 Z2957 121),(R Z4815 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5026 u107 107),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1139 7),(R (R Z5706 u36 36) u100 100),(R u7 Z1139 7),(R u7 Z1139 7)⟩,Z2258,Z3388⟩,⟨⟨(R u65 Z431 65),(R (R Z5422 u93 93) u107 107),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1373,Z5996,Z1373,Z1373⟩,(R (R (R Z2505 u80 80) u104 104) u128 128),Z3756⟩,⟨⟨(R Z649 u93 93),(R (R (R Z5527 u36 36) u93 93) u100 100),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨Z1659,(R Z6304 u80 80),Z1659,Z1659⟩,(R u126 (R u86 Z2818 86) 126),(R Z4390 u93 93)⟩,⟨⟨(R u86 (R u84 Z903 84) 86),Z5630,(R u86 (R u84 Z903 84) 86),(R u86 (R u84 Z903 84) 86)⟩,⟨(R Z1974 u104 104),(R Z6636 u104 104),(R Z1974 u104 104),(R Z1974 u104 104)⟩,(R u57 Z3022 57),(R (R Z4843 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4945,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 Z998 84),(R (R Z5661 u36 36) u100 100),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R Z2024 u104 104),Z7091,(R Z2024 u104 104),(R Z2024 u104 104)⟩,(R u126 (R u121 Z3155 121) 126)⟩,⟨⟨(R u7 Z304 7),(R Z5327 u93 93),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R (R Z1203 u20 20) u22 22),(R Z5793 u107 107),(R (R Z1203 u20 20) u22 22),(R (R Z1203 u20 20) u22 22)⟩,Z2344,Z3503⟩,⟨⟨Z488,(R (R Z5444 u36 36) u100 100),Z488,Z488⟩,⟨Z1439,Z6092,Z1439,Z1439⟩,(R (R (R Z2586 u52 52) u54 54) u58 58),Z3827⟩,⟨⟨(R u7 Z714 7),(R Z5559 u93 93),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1757,Z6408,Z1757,Z1757⟩,Z2862,Z4533⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4969 u93 93),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u116 (R u84 Z1015 84) 116),(R (R (R Z5677 u36 36) u100 100) u107 107),(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨(R Z2131 u107 107),(R (R Z7444 u28 28) u80 80),(R Z2131 u107 107),(R Z2131 u107 107)⟩,(R Z3261 u128 128)⟩,⟨⟨(R u71 Z331 71),(R (R Z5356 u36 36) u100 100),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u86 Z1224 86),Z5828,(R u86 Z1224 86),(R u86 Z1224 86)⟩,Z2402,Z3610⟩,⟨⟨Z546,(R Z5475 u107 107),Z546,Z546⟩,⟨Z1554,(R Z6176 u80 80),Z1554,Z1554⟩,(R u116 Z2697 116),Z3864⟩,⟨⟨Z774,(R (R Z5587 u36 36) u100 100),Z774,Z774⟩,⟨(R (R Z1816 u100 100) u107 107),Z6480,(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,(R u57 Z2939 57),Z4747⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4994 u36 36) u100 100),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u86 Z1114 86),(R (R Z5693 u36 36) u100 100),(R u86 Z1114 86),(R u86 Z1114 86)⟩,⟨Z2207,Z7793,Z2207,Z2207⟩,Z3353⟩,⟨⟨Z387,(R Z5387 u107 107),Z387,Z387⟩,⟨Z1322,Z5871,Z1322,Z1322⟩,Z2451,Z3708⟩,⟨⟨Z606,(R Z5514 u93 93),Z606,Z606⟩,⟨(R Z1603 u93 93),Z6252,(R Z1603 u93 93),(R Z1603 u93 93)⟩,Z2767,Z4308⟩,⟨⟨(R u65 Z854 65),Z5613,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1922,(R Z6568 u28 28),Z1922,Z1922⟩,(R u121 Z2961 121),(R Z4823 u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z5035,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1146 7),Z5713,(R u7 Z1146 7),(R u7 Z1146 7)⟩,Z2284,Z3427⟩,⟨⟨Z453,(R Z5426 u93 93),Z453,Z453⟩,⟨Z1391,Z6016,Z1391,Z1391⟩,(R u57 Z2512 57),Z3762⟩,⟨⟨Z653,(R (R (R Z5531 u36 36) u93 93) u100 100),Z653,Z653⟩,⟨(R u65 Z1692 65),(R Z6324 u80 80),(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2828,(R Z4405 u93 93)⟩,⟨⟨(R u86 Z907 86),Z5639,(R u86 Z907 86),(R u86 Z907 86)⟩,⟨(R u7 Z1981 7),Z6664,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u57 Z3033 57),(R (R Z4847 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4953,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u84 Z1002 84),(R (R Z5665 u36 36) u100 100),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z2054,Z7141,Z2054,Z2054⟩,(R u126 Z3207 126)⟩,⟨⟨(R u7 Z317 7),(R Z5336 u93 93),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1207 u20 20),(R Z5800 u107 107),(R Z1207 u20 20),(R Z1207 u20 20)⟩,(R u126 Z2377 126),Z3521⟩,⟨⟨Z493,(R (R Z5448 u36 36) u100 100),Z493,Z493⟩,⟨(R u30 Z1453 30),(R Z6112 u80 80),(R u30 Z1453 30),(R u30 Z1453 30)⟩,Z2625,Z3833⟩,⟨⟨(R u7 Z722 7),(R Z5565 u93 93),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1761 u100 100),Z6428,(R Z1761 u100 100),(R Z1761 u100 100)⟩,Z2873,Z4624⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4976 u93 93),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1038,(R (R Z5681 u36 36) u100 100),Z1038,Z1038⟩,⟨(R (R Z2162 u46 46) u58 58),Z7601,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,Z3320⟩,⟨⟨(R u7 Z336 7),(R (R Z5360 u36 36) u100 100),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1235,Z5833,Z1235,Z1235⟩,Z2423,Z3644⟩,⟨⟨Z557,Z5485,Z557,Z557⟩,⟨Z1564,Z6192,Z1564,Z1564⟩,(R u116 (R u84 Z2707 84) 116),Z3880⟩,⟨⟨Z780,(R (R Z5591 u36 36) u100 100),Z780,Z780⟩,⟨Z1879,Z6500,Z1879,Z1879⟩,(R u57 Z2947 57),(R (R Z4787 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4998 u36 36) u100 100),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R u86 Z1124 86) u94 94),(R (R Z5697 u36 36) u100 100),(R (R u86 Z1124 86) u94 94),(R (R u86 Z1124 86) u94 94)⟩,Z2243,Z3373⟩,⟨⟨(R u1 Z404 1),Z5398,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R Z1339 u94 94),Z5964,(R Z1339 u94 94),(R Z1339 u94 94)⟩,Z2461,Z3716⟩,⟨⟨Z618,(R Z5519 u93 93),Z618,Z618⟩,⟨(R u30 Z1609 30),Z6268,(R u30 Z1609 30),(R u30 Z1609 30)⟩,(R u126 Z2803 126),Z4328⟩,⟨⟨(R (R Z885 u20 20) u22 22),(R Z5619 u107 107),(R (R Z885 u20 20) u22 22),(R (R Z885 u20 20) u22 22)⟩,⟨Z1928,(R Z6584 u104 104),Z1928,Z1928⟩,(R u126 (R u121 Z2992 121) 126),Z4828⟩⟩,⟨⟨⟨Z247,Z5050,Z247,Z247⟩,⟨(R u71 Z1161 71),Z5731,(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R Z2291 u107 107),Z3443⟩,⟨⟨Z472,(R Z5430 u93 93),Z472,Z472⟩,⟨Z1424,Z6036,Z1424,Z1424⟩,(R u121 Z2542 121),Z3778⟩,⟨⟨(R u30 Z664 30),(R Z5538 u93 93),(R u30 Z664 30),(R u30 Z664 30)⟩,⟨(R u65 Z1700 65),(R Z6348 u80 80),(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2834,(R (R Z4422 u36 36) u100 100)⟩,⟨⟨Z917,Z5648,Z917,Z917⟩,⟨(R u7 Z1990 7),Z6700,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u121 Z3055 121),Z4863⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4882,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z942 u20 20),(R (R Z5653 u36 36) u100 100),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u7 Z1997 7),(R Z6839 u28 28),(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R (R (R Z3092 u52 52) u58 58) u64 64)⟩,⟨⟨(R u86 Z287 86),(R (R Z5315 u36 36) u100 100),(R u86 Z287 86),(R u86 Z287 86)⟩,⟨(R u71 Z1171 71),(R Z5757 u107 107),(R u71 Z1171 71),(R u71 Z1171 71)⟩,Z2313,Z3472⟩,⟨⟨Z480,Z5435,Z480,Z480⟩,⟨Z1432,Z6056,Z1432,Z1432⟩,(R u121 Z2551 121),Z3803⟩,⟨⟨(R (R Z702 u80 80) u94 94),(R Z5550 u93 93),(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨Z1712,Z6368,Z1712,Z1712⟩,Z2842,Z4467⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4958,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z1007 84),(R (R Z5670 u36 36) u100 100),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u57 Z2095 57),Z7244,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R (R Z3234 u61 61) u64 64)⟩,⟨⟨(R u71 Z324 71),Z5347,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u84 Z1215 84),(R Z5816 u107 107),(R u84 Z1215 84),(R u84 Z1215 84)⟩,(R u126 Z2388 126),Z3550⟩,⟨⟨Z518,(R (R Z5453 u36 36) u100 100),Z518,Z518⟩,⟨(R u62 (R u30 Z1504 30) 62),Z6136,(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,(R Z2635 u52 52),Z3854⟩,⟨⟨(R u71 Z746 71),(R Z5578 u93 93),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1787 u36 36),Z6452,(R Z1787 u36 36),(R Z1787 u36 36)⟩,Z2878,Z4648⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4987,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u86 Z1053 86),(R (R Z5686 u36 36) u100 100),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2177,(R Z7740 u28 28),Z2177,Z2177⟩,Z3328⟩,⟨⟨(R u7 Z341 7),Z5365,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u121 Z1270 121),Z5859,(R u121 Z1270 121),(R u121 Z1270 121)⟩,Z2435,Z3663⟩,⟨⟨Z580,Z5505,Z580,Z580⟩,⟨Z1578,(R Z6216 u104 104),Z1578,Z1578⟩,(R (R Z2740 u54 54) u61 61),(R Z4068 u93 93)⟩,⟨⟨(R u1 Z817 1),(R (R Z5596 u36 36) u100 100),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1903,Z6524,Z1903,Z1903⟩,(R u121 Z2953 121),(R (R Z4801 u36 36) u100 100)⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z5016,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R u7 Z1132 7),(R (R Z5703 u36 36) u100 100),(R u7 Z1132 7),(R u7 Z1132 7)⟩,Z2252,Z3384⟩,⟨⟨(R u65 Z422 65),(R (R (R Z5419 u36 36) u93 93) u100 100),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1364 u28 28),Z5984,(R Z1364 u28 28),(R Z1364 u28 28)⟩,(R (R Z2501 u104 104) u128 128),Z3738⟩,⟨⟨Z629,(R (R (R Z5524 u36 36) u93 93) u100 100),Z629,Z629⟩,⟨(R (R (R Z1655 u80 80) u94 94) u128 128),Z6292,(R (R (R Z1655 u80 80) u94 94) u128 128),(R (R (R Z1655 u80 80) u94 94) u128 128)⟩,(R u126 (R u86 Z2813 86) 126),(R (R (R Z4374 u36 36) u93 93) u100 100)⟩,⟨⟨(R u84 Z894 84),Z5625,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1957,Z6620,Z1957,Z1957⟩,(R u57 Z3019 57),(R (R Z4839 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4938 u93 93),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u84 Z952 84),(R (R Z5658 u36 36) u100 100),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u71 Z2021 71),(R Z6874 u104 104),(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u116 Z3117 116)⟩,⟨⟨(R u86 Z292 86),Z5322,(R u86 Z292 86),(R u86 Z292 86)⟩,⟨Z1177,(R Z5789 u107 107),Z1177,Z1177⟩,Z2332,Z3498⟩,⟨⟨Z485,Z5441,Z485,Z485⟩,⟨Z1436,Z6076,Z1436,Z1436⟩,(R (R (R Z2581 u52 52) u54 54) u58 58),Z3823⟩,⟨⟨(R u7 Z707 7),(R (R Z5555 u93 93) u107 107),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1746,Z6392,Z1746,Z1746⟩,Z2852,(R (R Z4495 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4966 u93 93),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u116 (R u84 Z1012 84) 116),(R (R (R Z5674 u36 36) u100 100) u107 107),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨(R u121 Z2119 121),(R Z7283 u104 104),(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R Z3258 u128 128)⟩,⟨⟨(R u71 Z328 71),(R (R Z5353 u36 36) u100 100),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u86 (R u84 Z1221 84) 86),Z5821,(R u86 (R u84 Z1221 84) 86),(R u86 (R u84 Z1221 84) 86)⟩,(R u126 Z2394 126),Z3579⟩,⟨⟨(R Z543 u107 107),Z5467,(R Z543 u107 107),(R Z543 u107 107)⟩,⟨(R u62 (R u30 Z1516 30) 62),Z6160,(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,Z2665,Z3861⟩,⟨⟨(R Z754 u80 80),(R Z5584 u93 93),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨Z1791,Z6468,Z1791,Z1791⟩,(R (R (R Z2904 u52 52) u54 54) u64 64),Z4738⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4991 u36 36) u100 100),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u86 Z1105 86),(R (R Z5690 u36 36) u100 100),(R u86 Z1105 86),(R u86 Z1105 86)⟩,⟨Z2187,Z7783,Z2187,Z2187⟩,Z3341⟩,⟨⟨(R u71 Z361 71),Z5377,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u30 Z1293 30),Z5867,(R u30 Z1293 30),(R u30 Z1293 30)⟩,(R Z2448 u107 107),Z3691⟩,⟨⟨(R Z594 u80 80),(R Z5511 u93 93),(R Z594 u80 80),(R Z594 u80 80)⟩,⟨(R Z1600 u93 93),Z6240,(R Z1600 u93 93),(R Z1600 u93 93)⟩,Z2758,(R (R Z4268 u36 36) u100 100)⟩,⟨⟨(R u65 Z849 65),(R Z5608 u107 107),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1919,(R Z6548 u28 28),Z1919,Z1919⟩,(R u121 Z2958 121),(R Z4818 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5027 u107 107),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1141 7),(R (R Z5707 u36 36) u100 100),(R u7 Z1141 7),(R u7 Z1141 7)⟩,Z2261,Z3390⟩,⟨⟨Z436,(R Z5423 u93 93),Z436,Z436⟩,⟨Z1384,Z6004,Z1384,Z1384⟩,(R (R (R Z2506 u80 80) u104 104) u128 128),Z3759⟩,⟨⟨(R Z650 u93 93),(R (R (R Z5528 u36 36) u93 93) u100 100),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R u1 Z1663 1),(R Z6308 u80 80),(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2825,(R Z4392 u93 93)⟩,⟨⟨(R u84 Z904 84),Z5631,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1975,Z6644,Z1975,Z1975⟩,(R u57 Z3029 57),(R (R Z4844 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4947,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z999 84),(R (R Z5662 u36 36) u100 100),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z2044,Z7103,Z2044,Z2044⟩,(R u126 (R u121 Z3156 121) 126)⟩,⟨⟨(R u7 Z309 7),(R (R (R Z5328 u36 36) u93 93) u100 100),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R (R Z1204 u20 20) u22 22),(R Z5794 u107 107),(R (R Z1204 u20 20) u22 22),(R (R Z1204 u20 20) u22 22)⟩,Z2345,Z3505⟩,⟨⟨Z489,(R (R (R Z5445 u36 36) u100 100) u107 107),Z489,Z489⟩,⟨Z1443,Z6100,Z1443,Z1443⟩,(R u116 Z2589 116),Z3828⟩,⟨⟨(R u7 Z716 7),(R Z5561 u93 93),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1758,(R Z6412 u28 28),Z1758,Z1758⟩,Z2865,(R Z4590 u107 107)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4972 u93 93),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u116 (R u84 Z1016 84) 116),(R (R (R Z5678 u36 36) u100 100) u107 107),(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨(R (R Z2157 u46 46) u58 58),(R (R Z7449 u28 28) u80 80),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,Z3317⟩,⟨⟨(R u71 Z332 71),(R (R Z5357 u36 36) u100 100),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u84 Z1225 84),Z5829,(R u84 Z1225 84),(R u84 Z1225 84)⟩,Z2404,Z3613⟩,⟨⟨Z547,(R Z5476 u107 107),Z547,Z547⟩,⟨Z1557,Z6180,Z1557,Z1557⟩,(R u116 (R u84 Z2699 84) 116),Z3866⟩,⟨⟨Z775,(R (R Z5588 u36 36) u100 100),Z775,Z775⟩,⟨(R Z1817 u107 107),Z6484,(R Z1817 u107 107),(R Z1817 u107 107)⟩,(R u57 Z2940 57),Z4748⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4995 u36 36) u100 100),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u86 Z1118 86),(R (R Z5694 u36 36) u100 100),(R u86 Z1118 86),(R u86 Z1118 86)⟩,⟨Z2212,(R Z7808 u104 104),Z2212,Z2212⟩,Z3355⟩,⟨⟨(R u1 Z389 1),Z5390,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1328,Z5872,Z1328,Z1328⟩,(R Z2452 u107 107),Z3710⟩,⟨⟨Z609,(R Z5516 u93 93),Z609,Z609⟩,⟨(R Z1605 u93 93),(R Z6256 u28 28),(R Z1605 u93 93),(R Z1605 u93 93)⟩,Z2770,(R Z4316 u93 93)⟩,⟨⟨(R u65 Z856 65),Z5614,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1923,Z6572,Z1923,Z1923⟩,(R u121 Z2962 121),(R Z4824 u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z5040,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1148 7),(R Z5717 u107 107),(R u7 Z1148 7),(R u7 Z1148 7)⟩,Z2287,Z3428⟩,⟨⟨Z456,(R Z5427 u93 93),Z456,Z456⟩,⟨Z1393,Z6020,Z1393,Z1393⟩,(R u57 Z2518 57),Z3763⟩,⟨⟨Z654,(R Z5532 u93 93),Z654,Z654⟩,⟨(R u65 Z1694 65),(R Z6328 u80 80),(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2829,(R Z4408 u93 93)⟩,⟨⟨(R u86 Z908 86),Z5643,(R u86 Z908 86),(R u86 Z908 86)⟩,⟨(R u7 Z1984 7),Z6672,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u57 Z3034 57),(R (R Z4848 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4954 u36 36) u100 100),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u116 (R u84 Z1003 84) 116),(R (R Z5666 u36 36) u100 100),(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨(R Z2055 u36 36),(R Z7163 u104 104),(R Z2055 u36 36),(R Z2055 u36 36)⟩,(R (R u126 (R Z3210 u94 94) 126) u128 128)⟩,⟨⟨(R u71 Z318 71),(R Z5337 u93 93),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R Z1208 u20 20) u22 22),(R Z5801 u107 107),(R (R Z1208 u20 20) u22 22),(R (R Z1208 u20 20) u22 22)⟩,(R u126 Z2380 126),Z3545⟩,⟨⟨Z503,(R (R Z5449 u36 36) u100 100),Z503,Z503⟩,⟨(R u30 Z1455 30),Z6116,(R u30 Z1455 30),(R u30 Z1455 30)⟩,Z2626,Z3835⟩,⟨⟨(R u7 Z723 7),(R Z5569 u93 93),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1762 u100 100),(R Z6432 u104 104),(R Z1762 u100 100),(R Z1762 u100 100)⟩,Z2874,Z4630⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4978 u93 93),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1044 u22 22),(R (R Z5682 u36 36) u100 100),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z2166,Z7604,Z2166,Z2166⟩,Z3321⟩,⟨⟨(R u7 Z337 7),(R (R Z5361 u36 36) u100 100),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u57 Z1239 57),Z5834,(R u57 Z1239 57),(R u57 Z1239 57)⟩,Z2425,Z3645⟩,⟨⟨Z564,Z5487,Z564,Z564⟩,⟨Z1566,(R Z6196 u28 28),Z1566,Z1566⟩,(R u116 (R u84 Z2710 84) 116),Z3881⟩,⟨⟨Z782,(R (R Z5592 u36 36) u100 100),Z782,Z782⟩,⟨Z1885,Z6508,Z1885,Z1885⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z4790 u107 107)⟩⟩,⟨⟨⟨Z141,(R (R Z4999 u36 36) u100 100),Z141,Z141⟩,⟨(R (R u86 Z1126 86) u94 94),(R (R Z5698 u36 36) u100 100),(R (R u86 Z1126 86) u94 94),(R (R u86 Z1126 86) u94 94)⟩,Z2245,Z3375⟩,⟨⟨(R u1 Z405 1),Z5400,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R Z1340 u94 94),Z5968,(R Z1340 u94 94),(R Z1340 u94 94)⟩,Z2463,Z3718⟩,⟨⟨Z620,(R Z5520 u93 93),Z620,Z620⟩,⟨Z1614,Z6272,Z1614,Z1614⟩,(R u126 Z2806 126),Z4340⟩,⟨⟨(R (R Z886 u20 20) u22 22),(R Z5620 u107 107),(R (R Z886 u20 20) u22 22),(R (R Z886 u20 20) u22 22)⟩,⟨(R (R Z1945 u46 46) u54 54),Z6592,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,(R u126 (R u121 Z2996 121) 126),(R Z4829 u107 107)⟩⟩,⟨⟨⟨(R Z268 u22 22),Z5052,(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R u71 Z1163 71),Z5733,(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R (R Z2292 u100 100) u107 107),Z3445⟩,⟨⟨Z473,(R (R Z5431 u36 36) u100 100),Z473,Z473⟩,⟨(R u84 Z1425 84),Z6040,(R u84 Z1425 84),(R u84 Z1425 84)⟩,(R u121 Z2544 121),Z3780⟩,⟨⟨Z683,(R Z5541 u93 93),Z683,Z683⟩,⟨(R u65 Z1701 65),Z6352,(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2836,(R (R Z4423 u36 36) u100 100)⟩,⟨⟨Z932,Z5649,Z932,Z932⟩,⟨(R u7 Z1992 7),Z6708,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u121 Z3057 121),Z4864⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4894,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z943,(R (R (R Z5654 u36 36) u100 100) u107 107),Z943,Z943⟩,⟨(R u71 Z2016 71),(R Z6844 u28 28),(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩,⟨⟨Z288,Z5316,Z288,Z288⟩,⟨(R u71 Z1172 71),(R Z5758 u107 107),(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R (R Z2316 u46 46) u61 61),Z3488⟩,⟨⟨Z482,Z5436,Z482,Z482⟩,⟨Z1433,Z6060,Z1433,Z1433⟩,Z2556,Z3805⟩,⟨⟨(R Z703 u94 94),(R (R Z5551 u93 93) u107 107),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1729,Z6376,Z1729,Z1729⟩,Z2848,(R (R Z4472 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4959,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u84 Z1008 84),(R (R Z5671 u36 36) u100 100),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u57 Z2097 57),(R Z7248 u28 28),(R u57 Z2097 57),(R u57 Z2097 57)⟩,Z3255⟩,⟨⟨(R u71 Z325 71),Z5348,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1217,Z5818,Z1217,Z1217⟩,(R u126 Z2390 126),Z3564⟩,⟨⟨Z519,(R Z5455 u107 107),Z519,Z519⟩,⟨(R u62 (R u30 Z1507 30) 62),Z6144,(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,(R u116 Z2645 116),Z3858⟩,⟨⟨(R u71 Z748 71),(R Z5580 u93 93),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1788 u36 36),(R Z6456 u28 28),(R Z1788 u36 36),(R Z1788 u36 36)⟩,Z2888,Z4695⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4988,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u86 Z1056 86),(R (R Z5687 u36 36) u100 100),(R u86 Z1056 86),(R u86 Z1056 86)⟩,⟨Z2180,(R (R Z7743 u28 28) u104 104),Z2180,Z2180⟩,Z3335⟩,⟨⟨(R u7 Z342 7),Z5368,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u121 Z1271 121),Z5863,(R u121 Z1271 121),(R u121 Z1271 121)⟩,Z2437,Z3672⟩,⟨⟨Z582,Z5507,Z582,Z582⟩,⟨Z1586,Z6224,Z1586,Z1586⟩,(R (R Z2741 u54 54) u61 61),Z4256⟩,⟨⟨(R u1 Z823 1),(R (R Z5597 u36 36) u100 100),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1905,Z6532,Z1905,Z1905⟩,(R u121 Z2954 121),(R Z4813 u93 93)⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z5018,(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨(R u7 Z1135 7),(R (R Z5704 u36 36) u100 100),(R u7 Z1135 7),(R u7 Z1135 7)⟩,Z2254,Z3385⟩,⟨⟨(R u65 Z424 65),(R Z5420 u93 93),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1365 u28 28),Z5988,(R Z1365 u28 28),(R Z1365 u28 28)⟩,(R (R Z2503 u80 80) u128 128),Z3739⟩,⟨⟨Z632,(R (R (R Z5525 u36 36) u93 93) u100 100),Z632,Z632⟩,⟨(R (R (R Z1656 u80 80) u94 94) u128 128),(R Z6296 u80 80),(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R (R Z1656 u80 80) u94 94) u128 128)⟩,(R u126 Z2815 126),(R (R (R Z4376 u36 36) u93 93) u100 100)⟩,⟨⟨Z899,Z5626,Z899,Z899⟩,⟨Z1968,Z6628,Z1968,Z1968⟩,(R u57 Z3020 57),(R (R (R Z4840 u36 36) u100 100) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4939,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z969,(R (R Z5659 u36 36) u100 100),Z969,Z969⟩,⟨(R u71 Z2022 71),Z7049,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R Z3120 u128 128)⟩,⟨⟨(R u86 Z293 86),Z5323,(R u86 Z293 86),(R u86 Z293 86)⟩,⟨Z1182,(R Z5791 u107 107),Z1182,Z1182⟩,Z2334,Z3500⟩,⟨⟨Z486,Z5442,Z486,Z486⟩,⟨(R u84 Z1437 84),Z6080,(R u84 Z1437 84),(R u84 Z1437 84)⟩,(R (R (R Z2582 u52 52) u54 54) u58 58),Z3824⟩,⟨⟨(R u7 Z710 7),(R (R Z5556 u93 93) u107 107),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1755,Z6400,Z1755,Z1755⟩,Z2853,(R (R Z4500 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z4967 u36 36) u93 93) u100 100),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u84 Z1013 84),(R (R (R Z5675 u36 36) u100 100) u107 107),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u121 Z2126 121),Z7366,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R Z3259 u128 128)⟩,⟨⟨(R u71 Z329 71),(R (R (R Z5354 u36 36) u100 100) u107 107),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u86 Z1222 86),Z5822,(R u86 Z1222 86),(R u86 Z1222 86)⟩,Z2396,Z3591⟩,⟨⟨(R Z544 u107 107),Z5470,(R Z544 u107 107),(R Z544 u107 107)⟩,⟨(R u62 (R u30 Z1519 30) 62),Z6168,(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,(R u116 Z2693 116),Z3862⟩,⟨⟨Z770,(R Z5585 u93 93),Z770,Z770⟩,⟨(R (R Z1813 u100 100) u107 107),Z6472,(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,(R u116 Z2911 116),(R (R Z4739 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4992 u36 36) u100 100),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u86 Z1108 86),(R (R Z5691 u36 36) u100 100),(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨Z2188,(R Z7790 u104 104),Z2188,Z2188⟩,Z3351⟩,⟨⟨(R u71 Z363 71),Z5379,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u30 Z1305 30),Z5868,(R u30 Z1305 30),(R u30 Z1305 30)⟩,(R Z2449 u107 107),Z3696⟩,⟨⟨(R Z595 u80 80),(R (R Z5512 u93 93) u107 107),(R Z595 u80 80),(R Z595 u80 80)⟩,⟨(R Z1601 u93 93),Z6244,(R Z1601 u93 93),(R Z1601 u93 93)⟩,Z2761,Z4292⟩,⟨⟨(R u65 Z851 65),Z5610,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1920,(R (R Z6552 u28 28) u104 104),Z1920,Z1920⟩,(R u121 Z2959 121),(R Z4819 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z5033,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1143 7),(R Z5708 u107 107),(R u7 Z1143 7),(R u7 Z1143 7)⟩,Z2280,Z3422⟩,⟨⟨Z440,(R Z5424 u93 93),Z440,Z440⟩,⟨Z1389,Z6008,Z1389,Z1389⟩,Z2507,Z3760⟩,⟨⟨(R Z651 u93 93),(R (R (R Z5529 u36 36) u93 93) u100 100),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R u1 Z1672 1),(R (R Z6312 u28 28) u80 80),(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2826,(R Z4396 u93 93)⟩,⟨⟨(R u84 Z905 84),Z5632,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R Z1976 u104 104),Z6652,(R Z1976 u104 104),(R Z1976 u104 104)⟩,(R u57 Z3030 57),(R (R Z4845 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4948,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u116 (R u84 Z1000 84) 116),(R (R (R Z5663 u36 36) u100 100) u107 107),(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨(R Z2052 u36 36),Z7124,(R Z2052 u36 36),(R Z2052 u36 36)⟩,(R u126 Z3197 126)⟩,⟨⟨(R u7 Z311 7),(R Z5329 u93 93),(R u7 Z311 7),(R u7 Z311 7)⟩,⟨(R (R Z1205 u20 20) u22 22),(R Z5795 u107 107),(R (R Z1205 u20 20) u22 22),(R (R Z1205 u20 20) u22 22)⟩,Z2346,Z3517⟩,⟨⟨Z490,(R (R Z5446 u36 36) u100 100),Z490,Z490⟩,⟨(R u30 Z1449 30),Z6104,(R u30 Z1449 30),(R u30 Z1449 30)⟩,Z2611,Z3829⟩,⟨⟨(R u7 Z719 7),(R Z5562 u93 93),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1759 u100 100),Z6416,(R Z1759 u100 100),(R Z1759 u100 100)⟩,Z2868,(R Z4595 u107 107)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4974 u93 93),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z1017 84),(R (R (R Z5679 u36 36) u100 100) u107 107),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R (R Z2159 u46 46) u58 58),Z7535,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,Z3318⟩,⟨⟨(R u71 Z333 71),(R (R Z5358 u36 36) u100 100),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u84 Z1226 84),Z5831,(R u84 Z1226 84),(R u84 Z1226 84)⟩,Z2407,Z3620⟩,⟨⟨Z548,(R Z5478 u107 107),Z548,Z548⟩,⟨Z1558,Z6184,Z1558,Z1558⟩,(R u116 (R u84 Z2701 84) 116),Z3868⟩,⟨⟨Z777,(R (R (R Z5589 u36 36) u100 100) u107 107),Z777,Z777⟩,⟨Z1871,Z6492,Z1871,Z1871⟩,(R u57 Z2945 57),(R Z4785 u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4996 u36 36) u100 100),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u86 Z1121 86),(R (R Z5695 u36 36) u100 100),(R u86 Z1121 86),(R u86 Z1121 86)⟩,Z2213,Z3357⟩,⟨⟨(R u1 Z392 1),Z5392,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1336 u94 94),Z5956,(R Z1336 u94 94),(R Z1336 u94 94)⟩,(R Z2453 u107 107),Z3712⟩,⟨⟨Z612,(R Z5517 u93 93),Z612,Z612⟩,⟨Z1606,Z6260,Z1606,Z1606⟩,Z2771,Z4319⟩,⟨⟨Z859,Z5616,Z859,Z859⟩,⟨Z1924,Z6576,Z1924,Z1924⟩,(R u121 Z2963 121),(R Z4825 u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z5047,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1149 7),Z5725,(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R (R Z2289 u100 100) u107 107),Z3430⟩,⟨⟨Z459,(R Z5428 u93 93),Z459,Z459⟩,⟨Z1421,Z6028,Z1421,Z1421⟩,(R u121 Z2538 121),Z3775⟩,⟨⟨(R u30 Z655 30),(R Z5534 u93 93),(R u30 Z655 30),(R u30 Z655 30)⟩,⟨(R u65 Z1695 65),(R (R Z6332 u80 80) u104 104),(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2830,(R Z4416 u93 93)⟩,⟨⟨(R u86 Z909 86),Z5644,(R u86 Z909 86),(R u86 Z909 86)⟩,⟨(R u7 Z1986 7),(R Z6680 u104 104),(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u121 Z3045 121),Z4849⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4955,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z1004 84),(R (R Z5667 u36 36) u100 100),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z2083,(R Z7198 u80 80),Z2083,Z2083⟩,Z3231⟩,⟨⟨(R u71 Z320 71),(R (R Z5340 u36 36) u100 100),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u86 (R u84 Z1209 84) 86),(R Z5807 u107 107),(R u86 (R u84 Z1209 84) 86),(R u86 (R u84 Z1209 84) 86)⟩,(R u126 Z2382 126),Z3546⟩,⟨⟨Z509,(R (R Z5450 u36 36) u100 100),Z509,Z509⟩,⟨Z1461,Z6120,Z1461,Z1461⟩,Z2631,Z3837⟩,⟨⟨(R u7 Z725 7),(R Z5571 u93 93),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1764 u100 100),Z6436,(R Z1764 u100 100),(R Z1764 u100 100)⟩,Z2875,Z4633⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4979 u36 36) u100 100),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1046 u22 22),(R (R Z5683 u36 36) u100 100),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2171,Z7701,Z2171,Z2171⟩,Z3322⟩,⟨⟨(R u7 Z338 7),(R (R Z5362 u36 36) u100 100),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u57 Z1242 57),Z5836,(R u57 Z1242 57),(R u57 Z1242 57)⟩,Z2427,Z3647⟩,⟨⟨Z574,Z5491,Z574,Z574⟩,⟨Z1568,Z6200,Z1568,Z1568⟩,(R u116 (R Z2713 u100 100) 116),Z3882⟩,⟨⟨Z783,(R (R Z5593 u36 36) u100 100),Z783,Z783⟩,⟨Z1888,Z6512,Z1888,Z1888⟩,(R u121 Z2949 121),Z4792⟩⟩,⟨⟨⟨Z152,(R (R Z5000 u36 36) u100 100),Z152,Z152⟩,⟨(R (R u86 Z1127 86) u94 94),(R (R Z5699 u36 36) u100 100),(R (R u86 Z1127 86) u94 94),(R (R u86 Z1127 86) u94 94)⟩,Z2246,Z3376⟩,⟨⟨(R u65 Z415 65),Z5409,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1341,(R Z5972 u80 80),Z1341,Z1341⟩,(R (R Z2475 u46 46) u64 64),Z3733⟩,⟨⟨Z621,(R (R (R Z5521 u36 36) u93 93) u100 100),Z621,Z621⟩,⟨(R u30 Z1620 30),(R Z6276 u104 104),(R u30 Z1620 30),(R u30 Z1620 30)⟩,(R u126 (R u86 Z2807 86) 126),Z4356⟩,⟨⟨(R (R Z887 u20 20) u22 22),(R Z5621 u107 107),(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨(R (R Z1949 u46 46) u54 54),Z6600,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,(R u126 (R u121 Z2997 121) 126),Z4834⟩⟩,⟨⟨⟨Z269,Z5053,Z269,Z269⟩,⟨(R u71 Z1165 71),Z5746,(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R (R Z2293 u100 100) u107 107),Z3469⟩,⟨⟨Z476,Z5432,Z476,Z476⟩,⟨(R u84 Z1428 84),(R Z6044 u80 80),(R u84 Z1428 84),(R u84 Z1428 84)⟩,(R u121 Z2547 121),Z3782⟩,⟨⟨Z696,(R Z5544 u93 93),Z696,Z696⟩,⟨(R u65 Z1703 65),Z6356,(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2837,Z4437⟩,⟨⟨(R Z938 u20 20),Z5650,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u7 Z1993 7),Z6744,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u121 Z3059 121),Z4865⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z4902,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u84 Z947 84),(R (R Z5655 u36 36) u100 100),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u71 Z2018 71),Z6852,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,⟨⟨(R u86 Z289 86),Z5319,(R u86 Z289 86),(R u86 Z289 86)⟩,⟨(R u71 Z1174 71),(R Z5759 u107 107),(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R (R Z2318 u46 46) u61 61),Z3489⟩,⟨⟨Z483,Z5437,Z483,Z483⟩,⟨(R u84 Z1434 84),(R Z6064 u28 28),(R u84 Z1434 84),(R u84 Z1434 84)⟩,Z2560,Z3806⟩,⟨⟨(R (R Z704 u80 80) u94 94),(R (R Z5552 u93 93) u107 107),(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,⟨Z1743,Z6380,Z1743,Z1743⟩,Z2849,(R (R Z4476 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4960,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z1010 84),(R (R (R Z5672 u36 36) u100 100) u107 107),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u121 Z2115 121),(R Z7253 u28 28),(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3256⟩,⟨⟨(R u71 Z326 71),Z5349,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u86 (R u84 Z1219 84) 86),Z5819,(R u86 (R u84 Z1219 84) 86),(R u86 (R u84 Z1219 84) 86)⟩,(R u126 Z2391 126),Z3570⟩,⟨⟨Z540,Z5456,Z540,Z540⟩,⟨(R u62 (R u30 Z1510 30) 62),Z6148,(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,(R u116 Z2646 116),Z3859⟩,⟨⟨(R u71 Z749 71),(R Z5581 u93 93),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1789 u36 36),Z6460,(R Z1789 u36 36),(R Z1789 u36 36)⟩,(R (R (R Z2899 u52 52) u54 54) u64 64),Z4707⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4989,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1075 u93 93),(R (R Z5688 u36 36) u100 100),(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨Z2183,(R (R Z7754 u28 28) u104 104),Z2183,Z2183⟩,Z3337⟩,⟨⟨(R u7 Z343 7),Z5372,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1282 u93 93),Z5864,(R Z1282 u93 93),(R Z1282 u93 93)⟩,Z2441,Z3689⟩,⟨⟨Z588,Z5508,Z588,Z588⟩,⟨Z1588,Z6232,Z1588,Z1588⟩,(R (R Z2743 u54 54) u61 61),(R Z4260 u93 93)⟩,⟨⟨(R u65 Z840 65),(R Z5599 u107 107),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1908,(R Z6536 u28 28),Z1908,Z1908⟩,(R u121 Z2956 121),(R (R (R Z4814 u36 36) u93 93) u100 100)⟩⟩,⟨⟨⟨(R Z189 u100 100),(R Z5024 u107 107),(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R u7 Z1137 7),(R (R Z5705 u36 36) u100 100),(R u7 Z1137 7),(R u7 Z1137 7)⟩,Z2255,Z3386⟩,⟨⟨(R u65 Z430 65),(R Z5421 u93 93),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1372,(R Z5992 u28 28),Z1372,Z1372⟩,(R (R (R Z2504 u80 80) u104 104) u128 128),Z3754⟩,⟨⟨(R Z646 u93 93),(R (R (R Z5526 u36 36) u93 93) u100 100),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R (R (R Z1658 u80 80) u94 94) u128 128),(R Z6300 u80 80),(R (R (R Z1658 u80 80) u94 94) u128 128),(R (R (R Z1658 u80 80) u94 94) u128 128)⟩,(R u126 (R u86 Z2816 86) 126),(R Z4380 u93 93)⟩,⟨⟨(R u86 (R u84 Z901 84) 86),Z5627,(R u86 (R u84 Z901 84) 86),(R u86 (R u84 Z901 84) 86)⟩,⟨Z1969,Z6632,Z1969,Z1969⟩,(R u57 Z3021 57),(R (R Z4842 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4940 u36 36) u100 100),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z997 84),(R (R Z5660 u36 36) u100 100),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u71 Z2023 71),(R Z7078 u80 80),(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u126 (R u121 Z3151 121) 126)⟩,⟨⟨Z295,Z5324,Z295,Z295⟩,⟨Z1202,(R Z5792 u107 107),Z1202,Z1202⟩,Z2342,Z3501⟩,⟨⟨Z487,(R (R Z5443 u36 36) u100 100),Z487,Z487⟩,⟨(R u84 Z1438 84),(R Z6084 u104 104),(R u84 Z1438 84),(R u84 Z1438 84)⟩,(R (R Z2585 u54 54) u58 58),Z3826⟩,⟨⟨(R u7 Z713 7),(R (R Z5558 u93 93) u107 107),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1756,Z6404,Z1756,Z1756⟩,Z2856,Z4524⟩⟩,⟨⟨⟨Z35,(R Z4968 u93 93),Z35,Z35⟩,⟨(R u116 (R u84 Z1014 84) 116),(R (R (R Z5676 u36 36) u100 100) u107 107),(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨(R u121 Z2128 121),(R Z7388 u104 104),(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R Z3260 u128 128)⟩,⟨⟨(R u71 Z330 71),(R (R Z5355 u36 36) u100 100),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u86 Z1223 86),Z5824,(R u86 Z1223 86),(R u86 Z1223 86)⟩,Z2401,Z3609⟩,⟨⟨(R Z545 u107 107),(R Z5473 u107 107),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1553,Z6172,Z1553,Z1553⟩,(R u116 (R u84 Z2696 84) 116),Z3863⟩,⟨⟨Z771,(R Z5586 u93 93),Z771,Z771⟩,⟨(R Z1814 u100 100),(R Z6476 u104 104),(R Z1814 u100 100),(R Z1814 u100 100)⟩,(R (R Z2928 u104 104) u128 128),Z4746⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z4993 u36 36) u100 100) u107 107),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u86 Z1112 86),(R (R Z5692 u36 36) u100 100),(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨Z2194,Z7791,Z2194,Z2194⟩,Z3352⟩,⟨⟨(R u71 Z366 71),(R Z5383 u107 107),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R Z1312 u28 28) u58 58),Z5869,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,(R Z2450 u107 107),Z3707⟩,⟨⟨Z599,(R Z5513 u93 93),Z599,Z599⟩,⟨(R Z1602 u93 93),Z6248,(R Z1602 u93 93),(R Z1602 u93 93)⟩,Z2766,Z4300⟩,⟨⟨(R u65 Z853 65),Z5611,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1921,(R Z6560 u28 28),Z1921,Z1921⟩,(R u121 Z2960 121),(R Z4822 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z5034,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1145 7),Z5712,(R u7 Z1145 7),(R u7 Z1145 7)⟩,Z2281,Z3425⟩,⟨⟨Z452,(R Z5425 u93 93),Z452,Z452⟩,⟨Z1390,(R Z6012 u104 104),Z1390,Z1390⟩,(R u57 Z2509 57),Z3761⟩,⟨⟨Z652,(R (R (R Z5530 u36 36) u93 93) u100 100),Z652,Z652⟩,⟨(R u65 Z1689 65),(R Z6316 u80 80),(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2827,(R Z4402 u93 93)⟩,⟨⟨(R u84 Z906 84),Z5636,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1977,(R Z6656 u104 104),Z1977,Z1977⟩,(R u57 Z3031 57),(R (R Z4846 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4949,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z1001 84),(R (R Z5664 u36 36) u100 100),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R Z2053 u36 36),(R Z7133 u28 28),(R Z2053 u36 36),(R Z2053 u36 36)⟩,(R u126 Z3198 126)⟩,⟨⟨(R u7 Z314 7),(R Z5333 u93 93),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R Z1206 u22 22),(R Z5798 u107 107),(R Z1206 u22 22),(R Z1206 u22 22)⟩,Z2347,Z3519⟩,⟨⟨Z492,(R (R Z5447 u36 36) u100 100),Z492,Z492⟩,⟨(R u30 Z1450 30),Z6108,(R u30 Z1450 30),(R u30 Z1450 30)⟩,Z2613,Z3830⟩,⟨⟨(R u7 Z720 7),(R Z5563 u93 93),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1760 u100 100),Z6424,(R Z1760 u100 100),(R Z1760 u100 100)⟩,Z2872,(R Z4603 u107 107)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4975 u93 93),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1023,(R (R Z5680 u36 36) u100 100),Z1023,Z1023⟩,⟨(R (R Z2161 u46 46) u58 58),Z7538,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3319⟩,⟨⟨(R u7 Z335 7),(R (R Z5359 u36 36) u100 100),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1228,Z5832,Z1228,Z1228⟩,Z2413,Z3642⟩,⟨⟨Z551,(R Z5480 u107 107),Z551,Z551⟩,⟨Z1560,Z6188,Z1560,Z1560⟩,(R u116 (R u84 Z2705 84) 116),Z3875⟩,⟨⟨Z779,(R (R Z5590 u36 36) u100 100),Z779,Z779⟩,⟨Z1876,(R Z6496 u28 28),Z1876,Z1876⟩,(R u57 Z2946 57),Z4786⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4997 u36 36) u100 100),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R u86 Z1123 86) u94 94),(R (R Z5696 u36 36) u100 100),(R (R u86 Z1123 86) u94 94),(R (R u86 Z1123 86) u94 94)⟩,Z2242,Z3372⟩,⟨⟨(R u1 Z398 1),Z5394,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1337 u94 94),Z5960,(R Z1337 u94 94),(R Z1337 u94 94)⟩,Z2454,Z3713⟩,⟨⟨Z615,(R Z5518 u93 93),Z615,Z615⟩,⟨(R u30 Z1608 30),Z6264,(R u30 Z1608 30),(R u30 Z1608 30)⟩,(R u126 Z2800 126),(R (R Z4324 u36 36) u100 100)⟩,⟨⟨Z864,(R Z5618 u107 107),Z864,Z864⟩,⟨Z1925,Z6580,Z1925,Z1925⟩,(R u121 Z2964 121),(R (R Z4826 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z5048,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1158 71),Z5728,(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R (R Z2290 u100 100) u107 107),Z3441⟩,⟨⟨Z469,(R Z5429 u93 93),Z469,Z469⟩,⟨(R u84 Z1422 84),Z6032,(R u84 Z1422 84),(R u84 Z1422 84)⟩,(R u121 Z2541 121),Z3776⟩,⟨⟨(R u30 Z658 30),(R Z5537 u93 93),(R u30 Z658 30),(R u30 Z658 30)⟩,⟨(R u65 Z1698 65),(R Z6340 u80 80),(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2833,(R (R Z4421 u36 36) u100 100)⟩,⟨⟨Z910,Z5647,Z910,Z910⟩,⟨(R u7 Z1987 7),(R Z6688 u104 104),(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u121 Z3048 121),Z4862⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4956,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u116 (R u84 Z1005 84) 116),(R (R Z5668 u36 36) u100 100),(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨(R u57 Z2086 57),Z7211,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R (R Z3232 u61 61) u64 64)⟩,⟨⟨(R u71 Z321 71),Z5342,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u86 Z1212 86),(R Z5810 u107 107),(R u86 Z1212 86),(R u86 Z1212 86)⟩,(R u126 Z2384 126),Z3547⟩,⟨⟨Z514,(R (R Z5451 u36 36) u100 100),Z514,Z514⟩,⟨Z1464,Z6124,Z1464,Z1464⟩,Z2632,Z3839⟩,⟨⟨(R u71 Z742 71),(R Z5573 u93 93),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1765,Z6440,Z1765,Z1765⟩,Z2876,Z4640⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4981,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1047 u22 22),(R (R Z5684 u36 36) u100 100),(R Z1047 u22 22),(R Z1047 u22 22)⟩,⟨Z2173,Z7704,Z2173,Z2173⟩,Z3325⟩,⟨⟨(R u7 Z339 7),Z5363,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u57 Z1248 57),Z5837,(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z2430,Z3649⟩,⟨⟨Z575,Z5499,Z575,Z575⟩,⟨Z1574,Z6208,Z1574,Z1574⟩,Z2735,Z3883⟩,⟨⟨Z811,(R (R Z5594 u36 36) u100 100),Z811,Z811⟩,⟨Z1893,(R Z6516 u104 104),Z1893,Z1893⟩,(R u121 Z2951 121),Z4794⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z5001 u36 36) u100 100),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R (R u86 Z1128 86) u94 94),(R (R Z5701 u36 36) u100 100),(R (R u86 Z1128 86) u94 94),(R (R u86 Z1128 86) u94 94)⟩,Z2248,Z3378⟩,⟨⟨(R u65 Z418 65),Z5416,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1358,Z5976,Z1358,Z1358⟩,(R (R Z2477 u46 46) u64 64),Z3735⟩,⟨⟨Z623,(R (R (R Z5522 u36 36) u93 93) u100 100),Z623,Z623⟩,⟨Z1637,Z6280,Z1637,Z1637⟩,(R u126 Z2809 126),Z4367⟩,⟨⟨(R (R Z890 u20 20) u22 22),(R Z5622 u107 107),(R (R Z890 u20 20) u22 22),(R (R Z890 u20 20) u22 22)⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z6612 u104 104),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,(R u126 (R u121 Z2998 121) 126),Z4836⟩⟩,⟨⟨⟨(R Z270 u22 22),Z5055,(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R u71 Z1167 71),(R Z5755 u107 107),(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R Z2294 u100 100),Z3470⟩,⟨⟨Z478,Z5433,Z478,Z478⟩,⟨(R u84 Z1429 84),Z6048,(R u84 Z1429 84),(R u84 Z1429 84)⟩,(R u121 Z2548 121),Z3786⟩,⟨⟨(R (R Z699 u80 80) u94 94),(R Z5547 u93 93),(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨(R u65 Z1704 65),Z6360,(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2839,Z4453⟩,⟨⟨(R Z940 u20 20),Z5651,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u7 Z1995 7),Z6760,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R Z3069 u107 107),Z4866⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30530 ok30530)
