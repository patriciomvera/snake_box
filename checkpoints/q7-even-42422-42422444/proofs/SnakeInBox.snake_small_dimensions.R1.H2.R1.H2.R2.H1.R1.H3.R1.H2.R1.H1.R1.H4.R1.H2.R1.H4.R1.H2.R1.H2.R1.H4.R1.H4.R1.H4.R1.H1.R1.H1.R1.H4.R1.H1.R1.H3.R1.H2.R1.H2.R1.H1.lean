import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def s35533 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 864774700399067160) (lf 8560181037701221892104) (lf 155653)) (node (lf 11476983971) (lf 9150404801462079504412) (lf 11476983971) (lf 11476983971)) (node (lf 981897982089117834) (lf 9371954895824997842998) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 15906480301) (lf 1130496974890811412) (lf 15906480301) (lf 15906480301))) (node (node (lf 112710479126669) (lf 1035927979182309430) (lf 6125012668180596998164) (lf 112710479126669)) (node (lf 130303739076749) (lf 1116978477548781596) (lf 130303739076749) (lf 130303739076749)) (node (lf 9002984002601856041108) (lf 1117024657037197370) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 8121147447) (lf 1103500666968145956) (lf 8121147447) (lf 8121147447))) (node (node (lf 954848893111279748) (lf 1144037459715145824) (lf 8191246163922941165590) (lf 954848893111279748)) (node (lf 2040001) (lf 1026915280154820652) (lf 2040001) (lf 2040001)) (node (lf 14832738461) (lf 1144034160575987784) (lf 14832738461) (lf 14832738461)) (node (lf 3195157) (lf 134703462613062) (lf 3195157) (lf 3195157))) (node (node (lf 88521223397525) (lf 8412580072309605793816) (lf 1044926379995037734) (lf 88521223397525)) (node (lf 46734412161093) (lf 1008922871206674484) (lf 46734412161093) (lf 46734412161093)) (node (lf 9003074085041039229092) (lf 8855473108646722584676) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3359067) (lf 7231817306008113594376) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1597579) (lf 85771235573788) (lf 6124985642184786214924) (lf 1597579)) (node (lf 15369347237) (lf 8265006121918684200988) (lf 15369347237) (lf 15369347237)) (node (lf 1062970472097464516) (lf 105560230330426) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 139654084813006) (lf 1130500273559961622) (lf 139654084813006) (lf 139654084813006))) (node (node (lf 1302663) (lf 105562176553024) (lf 720657309608706068) (lf 1302663)) (node (lf 1450033) (lf 1080958476085526572) (lf 1450033) (lf 1450033)) (node (lf 1108007568621060294) (lf 8855355995265201438784) (lf 1108007568621060294) (lf 1108007568621060294)) (node (lf 206716307161176) (lf 1130525563401519142) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 18143619768329) (lf 702645108646051864) (lf 7969876230037792391194) (lf 18143619768329)) (node (lf 434205) (lf 1026920777309929524) (lf 434205) (lf 434205)) (node (lf 17114587355) (lf 136347495776328) (lf 17114587355) (lf 17114587355)) (node (lf 3211553) (lf 1130531064315183192) (lf 3211553) (lf 3211553))) (node (node (lf 12819112095) (lf 918817893981454360) (lf 1044931877553176624) (lf 12819112095)) (node (lf 1026937276495052932) (lf 123152416636980) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 131407277777095) (lf 1130484879457419272) (lf 131407277777095) (lf 131407277777095)) (node (lf 3539297) (lf 6493992579054663139336) (lf 3539297) (lf 3539297)))) (node (node (node (lf 9463472261) (lf 864785695783780396) (lf 7010456379322219577356) (lf 9463472261)) (node (lf 1368201) (lf 8043699236229295472668) (lf 1368201) (lf 1368201)) (node (lf 1513262256791060552) (lf 1026932871938015290) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 132507124990128) (lf 1130507970409906202) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 10134659219) (lf 123154362794056) (lf 7969876226739257507860) (lf 10134659219)) (node (lf 3959857203) (lf 94565114003500) (lf 3959857203) (lf 3959857203)) (node (lf 66526426767385) (lf 9371954901322555981888) (lf 66526426767385) (lf 66526426767385)) (node (lf 1720444884563640414) (lf 1130507971886301232) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 88520954912905) (lf 8855211858086892765208) (lf 7969876233336327274528) (lf 88520954912905)) (node (lf 139650863194294) (lf 136347495383092) (lf 139650863194294) (lf 139650863194294)) (node (lf 123709890961569) (lf 8412724220483030745172) (lf 123709890961569) (lf 123709890961569)) (node (lf 3359031) (lf 8781280757807751200776) (lf 3359031) (lf 3359031))) (node (node (lf 1297089473536073752) (lf 1026904285038542872) (lf 7969885260326791331908) (lf 1297089473536073752)) (node (lf 40136939708425) (lf 1117024657037197364) (lf 40136939708425) (lf 40136939708425)) (node (lf 9076870067985174806694) (lf 1103489669972656136) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3408241) (lf 7231889363602151653384) (lf 3408241) (lf 3408241)))) (node (node (node (lf 1188989885655097348) (lf 123154362794036) (lf 8560081960708442816524) (lf 1188989885655097348)) (node (lf 11544125578) (lf 9150566931048665137180) (lf 11544125578) (lf 11544125578)) (node (lf 48933972369477) (lf 1026943867054456890) (lf 48933972369477) (lf 48933972369477)) (node (lf 2023651) (lf 1103492970118201376) (lf 2023651) (lf 2023651))) (node (node (lf 46732801122309) (lf 1080976070084001868) (lf 720658409120333846) (lf 46732801122309)) (node (lf 12819292327) (lf 1026915279751938092) (lf 12819292327) (lf 12819292327)) (node (lf 122610245066907) (lf 112157300195400) (lf 122610245066907) (lf 122610245066907)) (node (lf 3514795) (lf 1130514569895690302) (lf 3514795) (lf 3514795))) (node (node (lf 120407060603027) (lf 819738698957897752) (lf 891802891542118436) (lf 120407060603027)) (node (lf 5033730115) (lf 123151745351732) (lf 5033730115) (lf 5033730115)) (node (lf 1876069) (lf 8486529214475047567450) (lf 1876069) (lf 1876069)) (node (lf 3490121) (lf 5903633718300100444168) (lf 3490121) (lf 3490121))) (node (node (lf 123708011454609) (lf 819740897712701468) (lf 1044943972181082182) (lf 123708011454609)) (node (lf 57730333745161) (lf 864791191127326774) (lf 57730333745161) (lf 57730333745161)) (node (lf 16175145191) (lf 1103466580496564236) (lf 16175145191) (lf 16175145191)) (node (lf 3539321) (lf 7453340364479616499720) (lf 3539321) (lf 3539321))))) (node (node (node (node (lf 548883) (lf 918817895927611416) (lf 972852292208951304) (lf 548883)) (node (lf 15235113123) (lf 954848888547131420) (lf 15235113123) (lf 15235113123)) (node (lf 42336231399437) (lf 8855473083357955145782) (lf 42336231399437) (lf 42336231399437)) (node (lf 69826572574827) (lf 1103490770289606676) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 112711552835717) (lf 105562444922938) (lf 7305604288900155785236) (lf 112711552835717)) (node (lf 1062944631225090188) (lf 9372062967922403770396) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14564352199) (lf 954868679756546112) (lf 14564352199) (lf 14564352199)) (node (lf 17114800375) (lf 1130496976098770982) (lf 17114800375) (lf 17114800375))) (node (node (lf 152835740336151) (lf 126453166194790) (lf 8560289131788860375062) (lf 152835740336151)) (node (lf 4228341787) (lf 9150620983040286703660) (lf 4228341787) (lf 4228341787)) (node (lf 192422991364191) (lf 1080987063388209224) (lf 192422991364191) (lf 192422991364191)) (node (lf 3227927) (lf 1103509465343000646) (lf 3227927) (lf 3227927))) (node (node (lf 121506572230797) (lf 954846689523990552) (lf 7453367404769078444074) (lf 121506572230797)) (node (lf 55530505150469) (lf 1080980466318344244) (lf 55530505150469) (lf 55530505150469)) (node (lf 1892455) (lf 9150666049822886068324) (lf 1892455) (lf 1892455)) (node (lf 3490139) (lf 8559982879317617229832) (lf 3490139) (lf 3490139)))) (node (node (node (lf 7158066364012550996100) (lf 954848892238331932) (lf 7231790286609372577804) (lf 7158066364012550996100)) (node (lf 1368103) (lf 8855301932278463594524) (lf 1368103) (lf 1368103)) (node (lf 8707854107422429315212) (lf 112155286896698) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 62129856913489) (lf 1130514567211335702) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 9731940489) (lf 1026926277485690944) (lf 7305649324896429572116) (lf 9731940489)) (node (lf 11879686289) (lf 819749695013699628) (lf 11879686289) (lf 11879686289)) (node (lf 1108007568620961942) (lf 8486457142587358347328) (lf 1108007568620961942) (lf 1108007568620961942)) (node (lf 16712016089) (lf 1130534359494672422) (lf 16712016089) (lf 16712016089))) (node (node (lf 48930482233365) (lf 8412417942723020161048) (lf 1044919782925271066) (lf 48930482233365)) (node (lf 4362592315) (lf 1116992771199516724) (lf 4362592315) (lf 4362592315)) (node (lf 17114587295) (lf 1144050653250650184) (lf 17114587295) (lf 17114587295)) (node (lf 3195173) (lf 5534653800828964536328) (lf 3195173) (lf 3195173))) (node (node (lf 14966579355) (lf 8412670144302153367576) (lf 882809985938522174) (lf 14966579355)) (node (lf 56629748359235) (lf 1035953265466703924) (lf 56629748359235) (lf 56629748359235)) (node (lf 131407143526599) (lf 1130488177992351752) (lf 131407143526599) (lf 131407143526599)) (node (lf 3457381) (lf 6494001586253917896712) (lf 3457381) (lf 3457381)))) (node (node (node (lf 10000375941) (lf 94567328989228) (lf 8559982881516640485388) (lf 10000375941)) (node (lf 15637815461) (lf 918820093004709916) (lf 15637815461) (lf 15637815461)) (node (lf 6107603027) (lf 1117004865827602490) (lf 6107603027) (lf 6107603027)) (node (lf 974931) (lf 137999044706330) (lf 974931) (lf 974931))) (node (node (lf 10403111059) (lf 126452897726536) (lf 8191246162823429537812) (lf 10403111059)) (node (lf 100067571941522) (lf 864785691287486508) (lf 100067571941522) (lf 100067571941522)) (node (lf 16711950553) (lf 9371972915721065496640) (lf 16711950553) (lf 16711950553)) (node (lf 1148555360443678942) (lf 1103492971191943216) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 14563877013) (lf 83566776451096) (lf 8560181050895361425440) (lf 14563877013)) (node (lf 1581121) (lf 954868679756480564) (lf 1581121) (lf 1581121)) (node (lf 123709958062240) (lf 9150611997831264501844) (lf 123709958062240) (lf 123709958062240)) (node (lf 3506497) (lf 6051198663690790535176) (lf 3506497) (lf 3506497))) (node (node (lf 106113677910169) (lf 8855473066865280729112) (lf 7969903274725300846660) (lf 106113677910169)) (node (lf 57730333745223) (lf 100060390441014) (lf 57730333745223) (lf 57730333745223)) (node (lf 57731273498697) (lf 1130514566271811592) (lf 57731273498697) (lf 57731273498697)) (node (lf 3506545) (lf 8560054936911655288840) (lf 3506545) (lf 3506545)))) (node (node (node (lf 684626317392527492) (lf 9060565044) (lf 891789697402585100) (lf 684626317392527492)) (node (lf 26941055131685) (lf 8855446047466539712540) (lf 26941055131685) (lf 26941055131685)) (node (lf 1531272257522515988) (lf 1144037459110920250) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 2056403) (lf 1130525562998865952) (lf 2056403) (lf 2056403))) (node (node (lf 86321931657363) (lf 1080980467862077524) (lf 738672807629848598) (lf 86321931657363)) (node (lf 105015642841239) (lf 1116987273641525292) (lf 105015642841239) (lf 105015642841239)) (node (lf 9224371956933029609626) (lf 1008922871206674504) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3211529) (lf 1130522266477199422) (lf 3211529) (lf 3211529))) (node (node (lf 981870491076804746) (lf 864774695634288664) (lf 7305703377987562766374) (lf 981870491076804746)) (node (lf 13624713411) (lf 131948912115764) (lf 13624713411) (lf 13624713411)) (node (lf 1603338648727339044) (lf 1035947768177016922) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3342667) (lf 7010438362724686807048) (lf 3342667) (lf 3342667))) (node (node (lf 8265006124671624773776) (lf 918820090991247388) (lf 8560289158177139441734) (lf 8265006124671624773776)) (node (lf 58829979623499) (lf 981884780365283382) (lf 58829979623499) (lf 58829979623499)) (node (lf 16712016101) (lf 1130494775330652172) (lf 16712016101) (lf 16712016101)) (node (lf 3359103) (lf 8781505937789120135176) (lf 3359103) (lf 3359103))))) (node (node (node (node (lf 1204357) (lf 1008889888743620632) (lf 8191327221019652587528) (lf 1204357)) (node (lf 10773132750418740527108) (lf 1035913683047759900) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1495237412451287052) (lf 9372026953419035902006) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 69826438324327) (lf 1103509461987557396) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 7527046280383705464964) (lf 119856096297018) (lf 6051252713483388846100) (lf 7527046280383705464964)) (node (lf 516145) (lf 94562832252972) (lf 516145) (lf 516145)) (node (lf 14967054487) (lf 1035933474257174592) (lf 14967054487) (lf 14967054487)) (node (lf 2089207) (lf 1103489671985922086) (lf 2089207) (lf 2089207))) (node (node (lf 12282175639) (lf 1117019160754192486) (lf 7231844337501482516506) (lf 12282175639)) (node (lf 532539) (lf 9150666019036560490540) (lf 532539) (lf 532539)) (node (lf 140202833862875) (lf 125351439925320) (lf 140202833862875) (lf 140202833862875)) (node (lf 3490073) (lf 1130534361910591562) (lf 3490073) (lf 3490073))) (node (node (lf 121506572181645) (lf 1035911484024619032) (lf 7305766433879904206896) (lf 121506572181645)) (node (lf 125908377182403) (lf 1026940568519524404) (lf 125908377182403) (lf 125908377182403)) (node (lf 57731273252903) (lf 9150666050922397696102) (lf 57731273252903) (lf 57731273252903)) (node (lf 3277151) (lf 7231844327605877866504) (lf 3277151) (lf 3277151)))) (node (node (node (lf 2483101701) (lf 1035913685262712860) (lf 7969660049559096819724) (lf 2483101701)) (node (lf 15503646887) (lf 954848888547246108) (lf 15503646887) (lf 15503646887)) (node (lf 16040714443) (lf 125351037042746) (lf 16040714443) (lf 16040714443)) (node (lf 1657386792662138960) (lf 1103509462121775126) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 11879456905) (lf 1080969473014235200) (lf 7305676346494193844244) (lf 11879456905)) (node (lf 132503030833297) (lf 864785690750566444) (lf 132503030833297) (lf 132503030833297)) (node (lf 66526963769429) (lf 8412697187890150195264) (lf 66526963769429) (lf 66526963769429)) (node (lf 2056429) (lf 1130511270018580522) (lf 2056429) (lf 2056429))) (node (node (lf 88520954929301) (lf 9371648634557661675544) (lf 747685504442744864) (lf 88520954929301)) (node (lf 8523358271) (lf 112155286782004) (lf 8523358271) (lf 8523358271)) (node (lf 53332690018337) (lf 8265123241897275113548) (lf 53332690018337) (lf 53332690018337)) (node (lf 3260711) (lf 6124949611188743929864) (lf 3260711) (lf 3260711))) (node (node (lf 8191210140627843104918) (lf 9150539907251877609496) (lf 8560181067388035842110) (lf 8191210140627843104918)) (node (lf 179227241013314) (lf 1144039658134208564) (lf 179227241013314) (lf 179227241013314)) (node (lf 135805726941351) (lf 1130493675550572552) (lf 135805726941351) (lf 135805726941351)) (node (lf 3424615) (lf 7453232278088559411208) (lf 3424615) (lf 3424615)))) (node (node (node (lf 13221666949) (lf 100064886702132) (lf 7305631306099873546252) (lf 13221666949)) (node (lf 1450121) (lf 8265096193911231774748) (lf 1450121) (lf 1450121)) (node (lf 14295916739) (lf 116555346772026) (lf 14295916739) (lf 14295916739)) (node (lf 679987) (lf 1103472079396962336) (lf 679987) (lf 679987))) (node (node (lf 14161240211) (lf 136348502523976) (lf 8560199058696801173524) (lf 14161240211)) (node (lf 1499191) (lf 864785693569187884) (lf 1499191) (lf 1499191)) (node (lf 123709622493337) (lf 1144019866924957760) (lf 123709622493337) (lf 123709622493337)) (node (lf 3162371) (lf 1103500667773452336) (lf 3162371) (lf 3162371))) (node (node (lf 14563877001) (lf 954846689523826712) (lf 1044923081460154400) (lf 14563877001)) (node (lf 1441187619047604256) (lf 1035933474257109044) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 7181475939) (lf 9150621005030519259220) (lf 7181475939) (lf 7181475939)) (node (lf 3162439) (lf 7231790284410349322248) (lf 3162439) (lf 3162439))) (node (node (lf 106113677893785) (lf 9150666008041444212760) (lf 1044942872669454404) (lf 106113677893785)) (node (lf 57729796874309) (lf 1008906378532044854) (lf 57729796874309) (lf 57729796874309)) (node (lf 66528037642341) (lf 1130522262853320712) (lf 66528037642341) (lf 66528037642341)) (node (lf 3473779) (lf 7305703361494888349704) (lf 3473779) (lf 3473779)))) (node (node (node (lf 1663115) (lf 136348502523956) (lf 6272568606372032331796) (lf 1663115)) (node (lf 26941055082509) (lf 1026906484061798428) (lf 26941055082509) (lf 26941055082509)) (node (lf 119311307530389) (lf 1144039658134208570) (lf 119311307530389) (lf 119311307530389)) (node (lf 1728691) (lf 1130494776941264932) (lf 1728691) (lf 1728691))) (node (node (lf 117108525703317) (lf 1080983766396960858) (lf 792716003158392854) (lf 117108525703317)) (node (lf 135801968320663) (lf 8265096202707324796972) (lf 135801968320663) (lf 135801968320663)) (node (lf 14832853205) (lf 1080980466318344264) (lf 14832853205) (lf 14832853205)) (node (lf 3326217) (lf 1130534361105285182) (lf 3326217) (lf 3326217))) (node (node (lf 18143888236557) (lf 1026904284635545624) (lf 7305793449980110340134) (lf 18143888236557)) (node (lf 14161600707) (lf 981896874993221684) (lf 14161600707) (lf 14161600707)) (node (lf 128108474425509) (lf 9372026973210245202010) (lf 128108474425509) (lf 128108474425509)) (node (lf 3178833) (lf 675614716265152520) (lf 3178833) (lf 3178833))) (node (node (lf 2617548835) (lf 1026906483658752028) (lf 1071967769371213898) (lf 2617548835)) (node (lf 113813212455107) (lf 1080963973643829302) (lf 113813212455107) (lf 113813212455107)) (node (lf 1630363545429098570) (lf 1130500272888872972) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3506559) (lf 7969876220142187741192) (lf 3506559) (lf 3506559))))) (node (node (node (node (lf 1335431) (lf 1116976279532273688) (lf 5534689831825006821388) (lf 1335431)) (node (lf 11611185315) (lf 1144000075715264540) (lf 11611185315) (lf 11611185315)) (node (lf 112713566560397) (lf 981890277923356730) (lf 112713566560397) (lf 112713566560397)) (node (lf 140203907735759) (lf 1103473178237517846) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 1302673) (lf 131950455947322) (lf 7010483405318030360596) (lf 1302673)) (node (lf 909355) (lf 1008900880973856812) (lf 909355) (lf 909355)) (node (lf 14967005335) (lf 1144019866924679232) (lf 14967005335) (lf 14967005335)) (node (lf 2023607) (lf 1103492970520854566) (lf 2023607) (lf 2023607))) (node (node (lf 1253401) (lf 139647305891946) (lf 7305658335394219212826) (lf 1253401)) (node (lf 532533) (lf 918834384642424884) (lf 532533) (lf 532533)) (node (lf 15101321375) (lf 1080990361923141704) (lf 15101321375) (lf 15101321375)) (node (lf 3244315) (lf 134705744511056) (lf 3244315) (lf 3244315))) (node (node (lf 990878240020267148) (lf 1143997876692123672) (lf 7969876242132420296752) (lf 990878240020267148)) (node (lf 125908377182341) (lf 1117012562409111604) (lf 125908377182341) (lf 125908377182341)) (node (lf 108203214782563847118798886) (lf 1144050653250650218) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3408225) (lf 8191075019440519381000) (lf 3408225) (lf 3408225)))) (node (node (node (lf 4630618117) (lf 1116978478823964700) (lf 5682272791614206427148) (lf 4630618117)) (node (lf 15637733541) (lf 1035913683047874588) (lf 15637733541) (lf 15637733541)) (node (lf 53331750395977) (lf 136347495497786) (lf 53331750395977) (lf 53331750395977)) (node (lf 132507192107185) (lf 1130493676758532122) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1543675923) (lf 116557292929096) (lf 855765298430066708) (lf 1543675923)) (node (lf 132504104607889) (lf 981879282807029804) (lf 132504104607889) (lf 132504104607889)) (node (lf 66526426865689) (lf 8412724209487914467392) (lf 66526426865689) (lf 66526426865689)) (node (lf 1941725) (lf 1130525563669954602) (lf 1941725) (lf 1941725))) (node (node (lf 88520954929289) (lf 774702703623634968) (lf 8191210140623480274976) (lf 88520954929289)) (node (lf 140200686117047) (lf 125351036928052) (lf 140200686117047) (lf 140200686117047)) (node (lf 1585320401457315872) (lf 8855464088253328293964) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3375413) (lf 7305541231908302716936) (lf 3375413) (lf 3375413))) (node (node (lf 53330676293661) (lf 8855446045267516456984) (lf 1044939574134571070) (lf 53330676293661)) (node (lf 1035941177349128326) (lf 1144040757645852724) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 9076870068535266394278) (lf 1103478674856214536) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3441003) (lf 8560036922513145774088) (lf 3441003) (lf 3441003)))) (node (node (node (lf 1368199) (lf 9060286516) (lf 7231862344203410636812) (lf 1368199)) (node (lf 1400875) (lf 9150539909450900865052) (lf 1400875) (lf 1400875)) (node (lf 1728659) (lf 1026940568519524410) (lf 1728659) (lf 1728659)) (node (lf 2007267) (lf 1103478676466827296) (lf 2007267) (lf 2007267))) (node (node (lf 46731190542357) (lf 1008918475777507404) (lf 1071938082557263892) (lf 46731190542357)) (node (lf 11437512780695877238806) (lf 918828887084433452) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1558297154224275530) (lf 981896874993221704) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3252619) (lf 1103512762401538096) (lf 3252619) (lf 3252619))) (node (node (lf 1270046982634954770) (lf 83569997676568) (lf 7453277329477995986980) (lf 1270046982634954770)) (node (lf 12953460897) (lf 1144019866924613684) (lf 12953460897) (lf 12953460897)) (node (lf 15369789603) (lf 9150666041026793046100) (lf 15369789603) (lf 15369789603)) (node (lf 3293511) (lf 7969660047360073564168) (lf 3293511) (lf 3293511))) (node (node (lf 123708011454621) (lf 7084324429206577840156) (lf 8781695121958818873412) (lf 123708011454621)) (node (lf 57729259970569) (lf 1080963973643714614) (lf 57729259970569) (lf 57729259970569)) (node (lf 132506789404901) (lf 1130531058946473992) (lf 132506789404901) (lf 132506789404901)) (node (lf 3424633) (lf 8560081958509419560968) (lf 3424633) (lf 3424633)))) (node (node (node (lf 1207006483456303108) (lf 100064618414134) (lf 7969669061156398088212) (lf 1207006483456303108)) (node (lf 95119232770189) (lf 1035913683316555804) (lf 95119232770189) (lf 95119232770189)) (node (lf 119311307415701) (lf 1144040757645852730) (lf 119311307415701) (lf 119311307415701)) (node (lf 2007253) (lf 1130500274499485732) (lf 2007253) (lf 2007253))) (node (node (lf 7822122132367603810436) (lf 1035951068658057312) (lf 882787995705966614) (lf 7822122132367603810436)) (node (lf 16711688375) (lf 8486484153190006341676) (lf 16711688375) (lf 16711688375)) (node (lf 15101305037) (lf 1026940568519524424) (lf 15101305037) (lf 15101305037)) (node (lf 3260685) (lf 1103503967650562116) (lf 3260685) (lf 3260685))) (node (node (lf 18143888187405) (lf 1143997876692008984) (lf 891803991053746214) (lf 18143888187405)) (node (lf 8338874188302428700867) (lf 112157300195380) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 130307766132933) (lf 9150612004428334268512) (lf 130307766132933) (lf 130307766132933)) (node (lf 3391829) (lf 5903651732698609958920) (lf 3391829) (lf 3391829))) (node (node (lf 11208532131) (lf 1116978477548339228) (lf 1044957166320730192) (lf 11208532131)) (node (lf 8043708269824413548682) (lf 8855392018564662329398) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16175177933) (lf 1103512759985618956) (lf 16175177933) (lf 16175177933)) (node (lf 774702708119928856) (lf 7453376393276635529224) (lf 774702708119928856) (lf 774702708119928856)))))) (node (node (node (node (node (lf 286725) (lf 864774700667502616) (lf 8781541966586139164680) (lf 286725)) (node (lf 12013854883) (lf 864776894657544220) (lf 12013854883) (lf 12013854883)) (node (lf 1679437) (lf 8486529194683838267446) (lf 1679437) (lf 1679437)) (node (lf 1080994217999302828) (lf 1103478675661520916) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 112711552868493) (lf 1080963975187660854) (lf 6272586620770541846548) (lf 112711552868493)) (node (lf 792728653582860428) (lf 1144000075715657756) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 9003002017000365523092) (lf 1144046255204073530) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 8523800679) (lf 1103509463061299236) (lf 8523800679) (lf 8523800679))) (node (node (lf 1237015) (lf 1080989263955099748) (lf 8560181045397803286550) (lf 1237015)) (node (lf 16711688345) (lf 9150611975841031946284) (lf 16711688345) (lf 16711688345)) (node (lf 1826911) (lf 1026943867054456904) (lf 1826911) (lf 1826911)) (node (lf 3227925) (lf 138001997496390) (lf 3227925) (lf 3227925))) (node (node (lf 88521223397517) (lf 9150449835259330035736) (lf 8781623047872106397734) (lf 88521223397517)) (node (lf 55530505183301) (lf 1026937269984591924) (lf 55530505183301) (lf 55530505183301)) (node (lf 9003056068993060733092) (lf 9150621013826612281444) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3391835) (lf 7305604282303086018568) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1335443) (lf 864776899690758172) (lf 6272559594774731063308) (lf 1335443)) (node (lf 15369281669) (lf 8412580074508629049372) (lf 15369281669) (lf 15369281669)) (node (lf 990904631520952460) (lf 1080969471201902650) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1144046262788341966) (lf 1130507970141470742) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 1695879) (lf 105562444988480) (lf 7969714097152671875092) (lf 1695879)) (node (lf 62126769446957) (lf 1116987273641361452) (lf 62126769446957) (lf 62126769446957)) (node (lf 999917878626533526) (lf 9371864829330008408128) (lf 999917878626533526) (lf 999917878626533526)) (node (lf 206716307046488) (lf 1103509463195516966) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 48930482233367) (lf 702645109585575960) (lf 8560172040397571784730) (lf 48930482233367)) (node (lf 368669) (lf 1035927976698888244) (lf 368669) (lf 368669)) (node (lf 14967070879) (lf 139646433312840) (lf 14967070879) (lf 14967070879)) (node (lf 3244321) (lf 1130534363252768862) (lf 3244321) (lf 3244321))) (node (node (lf 14966595743) (lf 8855355973274968883224) (lf 8781623053369664536624) (lf 14966595743)) (node (lf 8412670172895966150788) (lf 1080987063388209204) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 131407277777063) (lf 1103464381204840456) (lf 131407277777063) (lf 131407277777063)) (node (lf 3375461) (lf 7305649318299359805448) (lf 3375461) (lf 3375461)))) (node (node (node (lf 10000343173) (lf 94567328710700) (lf 7231817308207136849932) (lf 10000343173)) (node (lf 1908903) (lf 8265060165114212745244) (lf 1908903) (lf 1908903)) (node (lf 1513271052884082760) (lf 1035940071326974010) (lf 1513271052884082760) (lf 1513271052884082760)) (node (lf 132507124957360) (lf 1103489671180615706) (lf 132507124957360) (lf 132507124957360))) (node (node (lf 10403094675) (lf 123154631229512) (lf 8560172037099036901396) (lf 10403094675)) (node (lf 3959873587) (lf 1080958476085575724) (lf 3959873587) (lf 3959873587)) (node (lf 15101272277) (lf 1026926275271098432) (lf 15101272277) (lf 15101272277)) (node (lf 1720444884563640382) (lf 1103489672657010736) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 10805780629) (lf 9150359763266782461976) (lf 8560172043696106668064) (lf 10805780629)) (node (lf 139650863194270) (lf 139646432919604) (lf 139650863194270) (lf 139650863194270)) (node (lf 123709958095064) (lf 9150593983432754987092) (lf 123709958095064) (lf 123709958095064)) (node (lf 3522871) (lf 5534689829625983565832) (lf 3522871) (lf 3522871))) (node (node (lf 88521357631641) (lf 8855464059666025971736) (lf 8191246189211708604484) (lf 88521357631641)) (node (lf 48933703852103) (lf 1144046255204073524) (lf 48933703852103) (lf 48933703852103)) (node (lf 1908841) (lf 1130511267736879112) (lf 1908841) (lf 1908841)) (node (lf 3441009) (lf 7305676339897124077576) (lf 3441009) (lf 3441009)))) (node (node (node (lf 145140366778372) (lf 125353654517812) (lf 882782498147827724) (lf 145140366778372)) (node (lf 94569476931722) (lf 8412724189696705167388) (lf 94569476931722) (lf 94569476931722)) (node (lf 48933972369429) (lf 123152416636986) (lf 48933972369429) (lf 48933972369429)) (node (lf 2023635) (lf 134700912476192) (lf 2023635) (lf 2023635))) (node (node (lf 83417800140907063963435012) (lf 1117004867103031372) (lf 7969714098252183502870) (lf 83417800140907063963435012)) (node (lf 12819292311) (lf 1035922479140896812) (lf 12819292311) (lf 12819292311)) (node (lf 122610245001371) (lf 1117004865827602504) (lf 122610245001371) (lf 122610245001371)) (node (lf 3547567) (lf 134702925742142) (lf 3547567) (lf 3547567))) (node (node (lf 711654513434574986) (lf 7084369463003828371480) (lf 7969885242734605287460) (lf 711654513434574986)) (node (lf 5570601027) (lf 125351037042740) (lf 5570601027) (lf 5570601027)) (node (lf 55531981545509) (lf 1026940568922259546) (lf 55531981545509) (lf 55531981545509)) (node (lf 3162443) (lf 6124994647185017716744) (lf 3162443) (lf 3162443))) (node (node (lf 7084274890716363292816) (lf 85765799706652) (lf 1071965570347958342) (lf 7084274890716363292816)) (node (lf 99135754527527676485877828) (lf 8855301946572114755638) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16712016103) (lf 1130488178260787212) (lf 16712016103) (lf 16712016103)) (node (lf 3187075) (lf 855758701360300040) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1161964990027153412) (lf 954846692946640920) (lf 999873890375827464) (lf 1161964990027153412)) (node (lf 8338730055520019054755) (lf 981870486714007580) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 44535388872717) (lf 9371981917422762115126) (lf 44535388872717) (lf 44535388872717)) (node (lf 7584211051) (lf 134700107169812) (lf 7584211051) (lf 7584211051))) (node (node (lf 112711552966797) (lf 9060286522) (lf 693635711844433940) (lf 112711552966797)) (node (lf 1062946280693858444) (lf 819749693805723692) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 14564352151) (lf 981890277923422272) (lf 14564352151) (lf 14564352151)) (node (lf 16712130791) (lf 1103478676869480486) (lf 16712130791) (lf 16712130791))) (node (node (lf 152835740327954) (lf 1080990363466727526) (lf 6125039693076896153626) (lf 152835740327954)) (node (lf 3959840795) (lf 1080958476085968940) (lf 3959840795) (lf 3959840795)) (node (lf 192422991355994) (lf 1117015860944044104) (lf 192422991355994) (lf 192422991355994)) (node (lf 3277079) (lf 1103512763877933126) (lf 3277079) (lf 3277079))) (node (node (lf 88521223348365) (lf 981868287690866712) (lf 7969885246033140170794) (lf 88521223348365)) (node (lf 97926090784102505085681668) (lf 1117009263874179124) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 65428391796839) (lf 9372063007504822370404) (lf 65428391796839) (lf 65428391796839)) (node (lf 3162463) (lf 6125039683181291503624) (lf 3162463) (lf 3162463)))) (node (node (node (lf 1089541) (lf 1008892087498440732) (lf 7305577262904345001996) (lf 1089541)) (node (lf 1324114369164140578) (lf 9150449837458353291292) (lf 1324114369164140578) (lf 1324114369164140578)) (node (lf 1062970472097415308) (lf 116553870278714) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 62129856913457) (lf 134700241387542) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 10805715085) (lf 1035933476472012864) (lf 7305658332095684329492) (lf 10805715085)) (node (lf 16174686381) (lf 819749697295401004) (lf 16174686381) (lf 16174686381)) (node (lf 1108007568218308758) (lf 8855392024062220468288) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 1121531563521933528) (lf 1103478677137915946) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 48929945329673) (lf 8486204919017992585240) (lf 8781695098869074690074) (lf 48929945329673)) (node (lf 69823350956091) (lf 1144014369366392884) (lf 69823350956091) (lf 69823350956091)) (node (lf 9371954918371161129118) (lf 8265096220299510841420) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3227941) (lf 5682227753418909384712) (lf 3227941) (lf 3227941))) (node (node (lf 12819095703) (lf 8486457120597125791768) (lf 8560172060188781084734) (lf 12819095703)) (node (lf 179225227747394) (lf 125351439925300) (lf 179225227747394) (lf 179225227747394)) (node (lf 131407143526567) (lf 1103469878763061256) (lf 131407143526567) (lf 131407143526567)) (node (lf 3506533) (lf 7010510420318724866056) (lf 3506533) (lf 3506533)))) (node (node (node (lf 11074117765) (lf 1080958477629521964) (lf 6272613637970259607564) (lf 11074117765)) (node (lf 1351817) (lf 8855355975473992138780) (lf 1351817) (lf 1351817)) (node (lf 6107586579) (lf 1144026463994478650) (lf 6107586579) (lf 6107586579)) (node (lf 974899) (lf 1103509462390210586) (lf 974899) (lf 974899))) (node (node (lf 12013723795) (lf 126453166161992) (lf 8560181044298291658772) (lf 12013723795)) (node (lf 3557187621) (lf 7527136367765052981292) (lf 3557187621) (lf 3557187621)) (node (lf 15101272217) (lf 1035933474525855808) (lf 15101272217) (lf 15101272217)) (node (lf 1148555360443678910) (lf 1130514568956166192) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 10805780617) (lf 864774695634239512) (lf 909815091028377632) (lf 10805780617)) (node (lf 4362592305) (lf 981890277923356724) (lf 4362592305) (lf 4362592305)) (node (lf 123709823844512) (lf 9371972926716181774420) (lf 123709823844512) (lf 123709823844512)) (node (lf 3547567) (lf 6124985639985762959368) (lf 3547567) (lf 3547567))) (node (node (lf 123705863954585) (lf 9150620972045170425880) (lf 8560199085085080240196) (lf 123705863954585)) (node (lf 48933166964745) (lf 918834384642457654) (lf 48933166964745) (lf 48933166964745)) (node (lf 66528037642343) (lf 134699301863432) (lf 66528037642343) (lf 66528037642343)) (node (lf 3359091) (lf 8781415865796572561416) (lf 3359091) (lf 3359091)))) (node (node (node (lf 1155211) (lf 9329000500) (lf 1044912086343876620) (lf 1155211)) (node (lf 26941055131661) (lf 9150593952646429409308) (lf 26941055131661) (lf 26941055131661)) (node (lf 1531270608053633044) (lf 125351439925306) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 2056371) (lf 1103509462792863776) (lf 2056371) (lf 2056371))) (node (node (lf 117108257235091) (lf 1117009264881107028) (lf 7305658333195195957270) (lf 117108257235091)) (node (lf 100617327796375) (lf 7822338316140471222316) (lf 100617327796375) (lf 100617327796375)) (node (lf 9224362949183415074970) (lf 1026937269984591944) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3227913) (lf 1130525565012131902) (lf 3227913) (lf 3227913))) (node (node (lf 981871590588432522) (lf 83567716024344) (lf 7305766428382346068006) (lf 981871590588432522)) (node (lf 14161584323) (lf 136347495497780) (lf 14161584323) (lf 14161584323)) (node (lf 1603336999258325028) (lf 8855473103149164445786) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3375437) (lf 7231799291609604079624) (lf 3375437) (lf 3375437))) (node (node (lf 8265006124671624741008) (lf 954848888547082268) (lf 8781695123058330501190) (lf 8265006124671624741008)) (node (lf 58829979607107) (lf 1008906378532159542) (lf 58829979607107) (lf 58829979607107)) (node (lf 16712081641) (lf 1103475376589717516) (lf 16712081641) (lf 16712081641)) (node (lf 3383707) (lf 7305793433487435923464) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1335429) (lf 1026904286984699928) (lf 8560262102494514708488) (lf 1335429)) (node (lf 10773348923200854310916) (lf 85769020981276) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1495239061920055308) (lf 105557948629050) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 8523735143) (lf 1130531059751780372) (lf 8523735143) (lf 8523735143))) (node (node (lf 7527046286980976582794) (lf 123154631229498) (lf 6125039689778361270292) (lf 7527046286980976582794)) (node (lf 909361) (lf 918828887084269612) (lf 909361) (lf 909361)) (node (lf 16577667271) (lf 105560230395968) (lf 16577667271) (lf 16577667271)) (node (lf 17114783927) (lf 1130511269750145062) (lf 17114783927) (lf 17114783927))) (node (node (lf 12282159251) (lf 1144040758518464614) (lf 7305631313796454940698) (lf 12282159251)) (node (lf 483381) (lf 100059450884148) (lf 483381) (lf 483381)) (node (lf 123710025195679) (lf 1080989262411497544) (lf 123710025195679) (lf 123710025195679)) (node (lf 3522841) (lf 134704670638160) (lf 3522841) (lf 3522841))) (node (node (lf 720662262378037388) (lf 83569997840408) (lf 7969849220534656024624) (lf 720662262378037388)) (node (lf 125908377247941) (lf 1035947767908483124) (lf 125908377247941) (lf 125908377247941)) (node (lf 61029808136231) (lf 9372063008604333998182) (lf 61029808136231) (lf 61029808136231)) (node (lf 3318163) (lf 7305631303900850290696) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4630585349) (lf 1080949681536499740) (lf 8191020978444014092300) (lf 4630585349)) (node (lf 1035927981061849222) (lf 981870486714122268) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 14966972615) (lf 126450682888250) (lf 14966972615) (lf 14966972615)) (node (lf 1657386792662138928) (lf 1130534358420930582) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 11879587985) (lf 1116998270033264704) (lf 7305703368091958116372) (lf 11879587985)) (node (lf 12953460881) (lf 94562832302124) (lf 12953460881) (lf 12953460881)) (node (lf 53332287332377) (lf 8486484164185122619456) (lf 53332287332377) (lf 53332287332377)) (node (lf 2056413) (lf 1130512369530224682) (lf 2056413) (lf 2056413))) (node (node (lf 84122774184073) (lf 774702702281457688) (lf 7305703374689027883040) (lf 84122774184073)) (node (lf 4228341815) (lf 116553870164020) (lf 4228341815) (lf 4228341815)) (node (lf 53332689952801) (lf 8412724216084984234060) (lf 53332689952801) (lf 53332689952801)) (node (lf 3309863) (lf 6272523563778688778248) (lf 3309863) (lf 3309863))) (node (node (lf 1318945) (lf 9371900836136794882072) (lf 909831583702794302) (lf 1318945)) (node (lf 13893165251) (lf 126450951569460) (lf 13893165251) (lf 13893165251)) (node (lf 131407143297191) (lf 1103473177297993736) (lf 131407143297191) (lf 131407143297191)) (node (lf 3457383) (lf 747672310303211528) (lf 3457383) (lf 3457383)))) (node (node (node (lf 13221798021) (lf 9328607284) (lf 7453205258689818394636) (lf 13221798021)) (node (lf 1908913) (lf 8412670146501176623132) (lf 1908913) (lf 1908913)) (node (lf 14295916691) (lf 1080980466318344250) (lf 14295916691) (lf 14295916691)) (node (lf 1666396739890462770) (lf 1103473178908606496) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 7748434236364146507923) (lf 136348770959432) (lf 972858889278717972) (lf 7748434236364146507923)) (node (lf 34638307581975) (lf 8855301941074556616748) (lf 34638307581975) (lf 34638307581975)) (node (lf 1117015867454554264) (lf 9150666030031676768320) (lf 1117015867454554264) (lf 1117015867454554264)) (node (lf 3187075) (lf 1130525564072607792) (lf 3187075) (lf 3187075))) (node (node (lf 7969714099905612644488) (lf 1008889885857579032) (lf 8781695102167609573408) (lf 7969714099905612644488)) (node (lf 12953575601) (lf 105560230330420) (lf 12953575601) (lf 12953575601)) (node (lf 7181492323) (lf 9371981933915436531796) (lf 7181492323) (lf 7181492323)) (node (lf 3211591) (lf 7305577260705321746440) (lf 3211591) (lf 3211591))) (node (node (lf 123705863938201) (lf 9372062965723380514840) (lf 8560262135479863541828) (lf 123705863938201)) (node (lf 44535120437257) (lf 1026920777309962294) (lf 44535120437257) (lf 44535120437257)) (node (lf 62129454227529) (lf 1103503963624030216) (lf 62129454227529) (lf 62129454227529)) (node (lf 3252619) (lf 7453277314084833198088) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1155085) (lf 136348770959412) (lf 7010438369321756573716) (lf 1155085)) (node (lf 3288702989) (lf 8855464061865049227292) (lf 3288702989) (lf 3288702989)) (node (lf 117112149942421) (lf 126450951569466) (lf 117112149942421) (lf 117112149942421)) (node (lf 9224480056518695862450) (lf 1103475378200330276) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 117108257235077) (lf 1117012563684425818) (lf 7305766419586253045782) (lf 117108257235077)) (node (lf 9076653868811560468630) (lf 8855392013067104190508) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14832853197) (lf 1117009263874179144) (lf 14832853197) (lf 14832853197)) (node (lf 3178765) (lf 1103490773510832196) (lf 3178765) (lf 3178765))) (node (node (lf 2214830107) (lf 83569997725720) (lf 882796791798988838) (lf 2214830107)) (node (lf 15235342531) (lf 1008918473160097844) (lf 15235342531) (lf 15235342531)) (node (lf 130307497681093) (lf 8486529217773582450784) (lf 130307497681093) (lf 130307497681093)) (node (lf 3244369) (lf 7969669054559328321544) (lf 3244369) (lf 3244369))) (node (node (lf 2885984291) (lf 1035913683047710748) (lf 8781695125257353756746) (lf 2885984291)) (node (lf 120410416455883) (lf 1116992771199664182) (lf 120410416455883) (lf 120410416455883)) (node (lf 1630363545429098538) (lf 1130507969470382092) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 702645113813434392) (lf 8191237149027105013768) (lf 702645113813434392) (lf 702645113813434392))))) (node (node (node (node (lf 1597575) (lf 1143997877296545816) (lf 5682263784414951669772) (lf 1597575)) (node (lf 15369281699) (lf 864776895194464284) (lf 15369281699) (lf 15369281699)) (node (lf 130305886871693) (lf 1008911876090232890) (lf 130305886871693) (lf 130305886871693)) (node (lf 140203773452495) (lf 1130494776001740822) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 1695889) (lf 131950724382778) (lf 7231844334202947633172) (lf 1695889)) (node (lf 516135) (lf 1026915279751774252) (lf 516135) (lf 516135)) (node (lf 14966907031) (lf 7822338327135587500096) (lf 14966907031) (lf 14966907031)) (node (lf 2039929) (lf 1130514568285077542) (lf 2039929) (lf 2039929))) (node (node (lf 18143619768341) (lf 1117024658043895920) (lf 7305703371390492999706) (lf 18143619768341)) (node (lf 532525) (lf 954863182198259764) (lf 532525) (lf 532525)) (node (lf 140202833862863) (lf 1117019159478976584) (lf 140202833862863) (lf 140202833862863)) (node (lf 3326235) (lf 134706147213392) (lf 3326235) (lf 3326235))) (node (node (lf 990879889489035404) (lf 7822338305145354944536) (lf 891809488611885104) (lf 990879889489035404)) (node (lf 1026937276964839618) (lf 1144034160575987764) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 131407277777123) (lf 9372063014101892137072) (lf 131407277777123) (lf 131407277777123)) (node (lf 3440993) (lf 8560009900915381501960) (lf 3440993) (lf 3440993)))) (node (node (node (lf 2483200005) (lf 94567328546860) (lf 675616915288408076) (lf 2483200005)) (node (lf 1450151) (lf 1080949679992668188) (lf 1450151) (lf 1450151)) (node (lf 62127843418185) (lf 139646433034298) (lf 62127843418185) (lf 62127843418185)) (node (lf 132507192074417) (lf 1130494776270176282) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1812111379) (lf 116557561364552) (lf 7305793440084505690132) (lf 1812111379)) (node (lf 1080969475564863632) (lf 1008900880973905964) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 66526963769417) (lf 8486511185782886891584) (lf 66526963769417) (lf 66526963769417)) (node (lf 137455329968348) (lf 1103509463463952426) (lf 137455329968348) (lf 137455329968348))) (node (node (lf 10805780631) (lf 7822194189957278826520) (lf 8560145022098342395936) (lf 10805780631)) (node (lf 140200686117023) (lf 126450682773556) (lf 140200686117023) (lf 140200686117023)) (node (lf 1585320401054597152) (lf 9150611993433217990732) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3391797) (lf 7453115184498247565320) (lf 3391797) (lf 3391797))) (node (node (lf 53330676293657) (lf 9150593950447406153752) (lf 1071961172301447230) (lf 53330676293657)) (node (lf 44535120453701) (lf 131948912394292) (lf 44535120453701) (lf 44535120453701)) (node (lf 8781695141208057757862) (lf 1130500272620437512) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3457387) (lf 8781397851398063046664) (lf 3457387) (lf 3457387)))) (node (node (node (lf 1630343) (lf 9328721972) (lf 7453223273088327909388) (lf 1630343)) (node (lf 58827831877675) (lf 9371900838335818137628) (lf 58827831877675) (lf 58827831877675)) (node (lf 14698569923) (lf 1080983764853276730) (lf 14698569923) (lf 14698569923)) (node (lf 2007251) (lf 1130500274231050272) (lf 2007251) (lf 2007251))) (node (node (lf 46730922074117) (lf 1026932874287022156) (lf 5903651740395191353366) (lf 46730922074117)) (node (lf 12819292339) (lf 954857684640268332) (lf 12819292339) (lf 12819292339)) (node (lf 1558297154224275482) (lf 1008918473160097864) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3318163) (lf 1130534360165761072) (lf 3318163) (lf 3318163))) (node (node (lf 1270064574820999186) (lf 1080947480969248792) (lf 8560081973902582349860) (lf 1270064574820999186)) (node (lf 106115624206496) (lf 112155286896692) (lf 106115624206496) (lf 106115624206496)) (node (lf 15504007363) (lf 9372026969911710318676) (lf 15504007363) (lf 15504007363)) (node (lf 3342663) (lf 8191020976244990836744) (lf 3342663) (lf 3342663))) (node (node (lf 106113677861009) (lf 7527046286976412385308) (lf 8781560015069509140550) (lf 106113677861009)) (node (lf 57730333810761) (lf 1144014369366425654) (lf 57730333810761) (lf 57730333810761)) (node (lf 136904835916005) (lf 1103512759717183496) (lf 136904835916005) (lf 136904835916005)) (node (lf 3449251) (lf 8781442887394336833544) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1207006484530044932) (lf 100064886849590) (lf 8191029990041315360788) (lf 1207006484530044932)) (node (lf 97318390243469) (lf 8855473069064303984668) (lf 97318390243469) (lf 97318390243469)) (node (lf 121510330671253) (lf 131948912394298) (lf 121510330671253) (lf 121510330671253)) (node (lf 2023543) (lf 1103486373316771876) (lf 2023543) (lf 2023543))) (node (node (lf 954848893111279762) (lf 1080987064931844192) (lf 8560172038198548529174) (lf 954848893111279762)) (node (lf 1499289) (lf 9371927868729675431980) (lf 1499289) (lf 1499289)) (node (lf 15101304989) (lf 1035947767908483144) (lf 15101304989) (lf 15101304989)) (node (lf 3293453) (lf 1130525565414785092) (lf 3293453) (lf 3293453))) (node (node (lf 2214830101) (lf 864774696171208728) (lf 7969885243834116915238) (lf 2214830101)) (node (lf 1613893) (lf 1080976068271767604) (lf 1613893) (lf 1613893)) (node (lf 128108474179749) (lf 9371972933313251541088) (lf 128108474179749) (lf 128108474179749)) (node (lf 3424597) (lf 6125012661583527231496) (lf 3424597) (lf 3424597))) (node (node (lf 11476967587) (lf 1144000075715215388) (lf 1071984262045827152) (lf 11476967587)) (node (lf 927853687049044106) (lf 8855419040162426601526) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 16175177901) (lf 1130534357749841932) (lf 16175177901) (lf 16175177901)) (node (lf 83571943833624) (lf 891787498379329544) (lf 83571943833624) (lf 83571943833624)))))) (node (node (node (node (node (lf 548869) (lf 83571943997464) (lf 909801896888844296) (lf 548869)) (node (lf 15235080355) (lf 85766739279900) (lf 15235080355) (lf 15235080355)) (node (lf 44535388921925) (lf 9150611981338590085174) (lf 44535388921925) (lf 44535388921925)) (node (lf 1957999) (lf 1130507970007253012) (lf 1957999) (lf 1957999))) (node (node (lf 95118293049477) (lf 1116992772206690358) (lf 7010456383720266088468) (lf 95118293049477)) (node (lf 1062946280693907620) (lf 9150666010240467468316) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 9003002018649834291348) (lf 1144050653250650170) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 8523800631) (lf 1103512761596231716) (lf 8523800631) (lf 8523800631))) (node (node (lf 1252030384833749010) (lf 1080989264223535204) (lf 972859988790345750) (lf 1252030384833749010)) (node (lf 2039961) (lf 1035922479409578028) (lf 2039961) (lf 2039961)) (node (lf 69825498701915) (lf 1035951066443415624) (lf 69825498701915) (lf 69825498701915)) (node (lf 3162391) (lf 1103500669249847366) (lf 3162391) (lf 3162391))) (node (node (lf 121506840682651) (lf 9371810764144247308312) (lf 8781695105466144456742) (lf 121506840682651)) (node (lf 55531042054213) (lf 1035944469373550644) (lf 55531042054213) (lf 55531042054213)) (node (lf 9003074083391570215076) (lf 1117018059967381604) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3440987) (lf 7453178234893030866952) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1597587) (lf 85771235688476) (lf 6493920523659648335884) (lf 1597587)) (node (lf 125905692565637) (lf 8486367050803601473564) (lf 125905692565637) (lf 125905692565637)) (node (lf 1062962225558880396) (lf 1116998268757737530) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 139654017630414) (lf 1103489670912180246) (lf 139654017630414) (lf 139654017630414))) (node (node (lf 1695903) (lf 954868683179196480) (lf 8191075026037589147668) (lf 1695903)) (node (lf 1369155863667154988) (lf 1144008871808237612) (lf 1369155863667154988) (lf 1369155863667154988)) (node (lf 1108007568621060246) (lf 8265096213702441074752) (lf 1108007568621060246) (lf 1108007568621060246)) (node (lf 16712130793) (lf 1130531060959739942) (lf 16712130793) (lf 16712130793))) (node (node (lf 48929945346057) (lf 7822122132363240767512) (lf 891797393983979546) (lf 48929945346057)) (node (lf 1564735) (lf 100062672109620) (lf 1564735) (lf 1564735)) (node (lf 140202699612367) (lf 1117024657037197384) (lf 140202699612367) (lf 140202699612367)) (node (lf 3277089) (lf 1103512766159634536) (lf 3277089) (lf 3277089))) (node (node (lf 10671579287) (lf 9150503878454858579992) (lf 8781695110963702595632) (lf 10671579287)) (node (lf 1026937276964839556) (lf 1117015860944044084) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 135805324288199) (lf 1130485978969063432) (lf 135805324288199) (lf 135805324288199)) (node (lf 3391845) (lf 8781388844198808289288) (lf 3391845) (lf 3391845)))) (node (node (node (lf 11074084997) (lf 1026915282369413164) (lf 7305604284502109274124) (lf 11074084997)) (node (lf 1450149) (lf 8412634117704157593628) (lf 1450149) (lf 1450149)) (node (lf 1513271053890756680) (lf 112157300195386) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 132506990739632) (lf 1130512368456482842) (lf 132506990739632) (lf 132506990739632))) (node (node (lf 12013707411) (lf 125353386082376) (lf 891794095449096212) (lf 12013707411)) (node (lf 12282388643) (lf 1116987273641410604) (lf 12282388643) (lf 12282388643)) (node (lf 16711885013) (lf 8855464081656258527296) (lf 16711885013) (lf 16711885013)) (node (lf 1720444884563509310) (lf 1103490772168654896) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 10268876937) (lf 9371720692151699734552) (lf 891800692518862880) (lf 10268876937)) (node (lf 1144019871287656606) (lf 105557948629044) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 1013431976714764448) (lf 9371954912317672259668) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3391803) (lf 5682263782215928414216) (lf 3391803) (lf 3391803))) (node (node (lf 106113677910173) (lf 9150611964845915668504) (lf 8560181070686570725444) (lf 106113677910173)) (node (lf 57729796874311) (lf 1144050653250650164) (lf 57729796874311) (lf 57729796874311)) (node (lf 62129454243941) (lf 1103490769484300296) (lf 62129454243941) (lf 62129454243941)) (node (lf 3457393) (lf 7453250292487068925960) (lf 3457393) (lf 3457393)))) (node (node (node (lf 1188989885655097348) (lf 126452897726516) (lf 7969876222341210996748) (lf 1188989885655097348)) (node (lf 11476942986) (lf 8486511165991677591580) (lf 11476942986) (lf 11476942986)) (node (lf 48933972254741) (lf 1080987063388209210) (lf 48933972254741) (lf 48933972254741)) (node (lf 2023603) (lf 1103500666699710496) (lf 2023603) (lf 2023603))) (node (node (lf 83418980732527781374738436) (lf 1008922873824018516) (lf 8191075027137100775446) (lf 83418980732527781374738436)) (node (lf 12282290327) (lf 94565114118188) (lf 12282290327) (lf 12282290327)) (node (lf 9224371956933029675210) (lf 1144026463994478664) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3383707) (lf 138001460625470) (lf 3383707) (lf 3383707))) (node (node (lf 8043492070650799079562) (lf 8264961083723387158552) (lf 1044925280483409956) (lf 8043492070650799079562)) (node (lf 5033746499) (lf 126450682888244) (lf 5033746499) (lf 5033746499)) (node (lf 57731139018789) (lf 9150612001129799385178) (lf 57731139018789) (lf 57731139018789)) (node (lf 3195211) (lf 6272568599774962565128) (lf 3195211) (lf 3195211))) (node (node (lf 8264866511433774596240) (lf 864776894657495068) (lf 8191327255104513048646) (lf 8264866511433774596240)) (node (lf 99135754527527676485861384) (lf 918834384642572342) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 136905372803301) (lf 1103469879031496716) (lf 136905372803301) (lf 136905372803301)) (node (lf 3219847) (lf 8191210127429340741640) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1106053) (lf 954846693215076376) (lf 1044909887320621064) (lf 1106053)) (node (lf 1351717) (lf 1008892084880883740) (lf 1351717) (lf 1351717)) (node (lf 1495239061920104516) (lf 1080963973644107830) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 69826572574823) (lf 1103500665894404116) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 6346382602072256233604) (lf 9328721978) (lf 7969687075554907602964) (lf 6346382602072256233604)) (node (lf 401451) (lf 94561892728876) (lf 401451) (lf 401451)) (node (lf 14967054535) (lf 1008911876090298432) (lf 14967054535) (lf 14967054535)) (node (lf 2040055) (lf 1130500274633703462) (lf 2040055) (lf 2040055))) (node (node (lf 10268893331) (lf 1080990363735162982) (lf 6272613645666841002010) (lf 10268893331)) (node (lf 34638576050203) (lf 1116987273641803820) (lf 34638576050203) (lf 34638576050203)) (node (lf 15101321435) (lf 1144037459110920264) (lf 15101321435) (lf 15101321435)) (node (lf 3293463) (lf 134703731048522) (lf 3293463) (lf 3293463))) (node (node (lf 121506840682645) (lf 1008889885857742872) (lf 8781541985277836836906) (lf 121506840682645)) (node (lf 117111747289283) (lf 1144030862041055284) (lf 117111747289283) (lf 117111747289283)) (node (lf 61029942616135) (lf 1117019159479009382) (lf 61029942616135) (lf 61029942616135)) (node (lf 3211615) (lf 6493974564656153624584) (lf 3211615) (lf 3211615)))) (node (node (node (lf 872488965) (lf 1008892087766876188) (lf 7453151215494289850380) (lf 872488965)) (node (lf 12282290339) (lf 9371810766343270563868) (lf 12282290339) (lf 12282290339)) (node (lf 13893198023) (lf 119852807815226) (lf 13893198023) (lf 13893198023)) (node (lf 62129856716849) (lf 1103500666028621846) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 11879456909) (lf 1035933476740448320) (lf 747678907372978196) (lf 11879456909)) (node (lf 106114751766673) (lf 9150404810258172526636) (lf 106114751766673) (lf 106114751766673)) (node (lf 1777753) (lf 9150539929242110165056) (lf 1777753) (lf 1777753)) (node (lf 2089211) (lf 1130500274902138922) (lf 2089211) (lf 2089211))) (node (node (lf 48930482233353) (lf 8855139800492854706200) (lf 738678305187987488) (lf 48930482233353)) (node (lf 4362592311) (lf 105557411708980) (lf 4362592311) (lf 4362592311)) (node (lf 1843297) (lf 954875278302806092) (lf 1843297) (lf 1843297)) (node (lf 3309861) (lf 5903588682303826657288) (lf 3309861) (lf 3309861))) (node (node (lf 14966579351) (lf 954846691000483864) (lf 891817185193279550) (lf 14966579351)) (node (lf 1468229558448218178) (lf 1080989262411497524) (lf 1468229558448218178) (lf 1468229558448218178)) (node (lf 127008828350631) (lf 1130491476527284232) (lf 127008828350631) (lf 127008828350631)) (node (lf 3359079) (lf 7231871349203642138632) (lf 3359079) (lf 3359079)))) (node (node (node (lf 13221601413) (lf 1080958477897957420) (lf 7010483400919983849484) (lf 13221601413)) (node (lf 1908901) (lf 9150503880653881835548) (lf 1908901) (lf 1908901)) (node (lf 1745107) (lf 1008922871206674490) (lf 1745107) (lf 1745107)) (node (lf 811091) (lf 1130531060154433562) (lf 811091) (lf 811091))) (node (node (lf 14161207443) (lf 9329000520) (lf 909808493958610964) (lf 14161207443)) (node (lf 3557072917) (lf 7822284272944942678060) (lf 3557072917) (lf 3557072917)) (node (lf 16711884953) (lf 8855473088855513284672) (lf 16711884953) (lf 16711884953)) (node (lf 1148555360443547838) (lf 134701986218032) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 119307817394313) (lf 83567715975192) (lf 8560199065293870940192) (lf 119307817394313)) (node (lf 35738356162593) (lf 1008911876090232884) (lf 35738356162593) (lf 35738356162593)) (node (lf 1859683) (lf 1035944469642133588) (lf 1859683) (lf 1859683)) (node (lf 3178821) (lf 6493920521460625080328) (lf 3178821) (lf 3178821))) (node (node (lf 123708011454623) (lf 1080947480969691160) (lf 972885277557784644) (lf 123708011454623)) (node (lf 57729259986953) (lf 954863182198292534) (lf 57729259986953) (lf 57729259986953)) (node (lf 62129454243913) (lf 137997836746760) (lf 62129454243913) (lf 62129454243913)) (node (lf 3391859) (lf 7010555456314998652936) (lf 3391859) (lf 3391859)))) (node (node (node (lf 1269899) (lf 131950455947316) (lf 8781695091172493295628) (lf 1269899)) (node (lf 24741897609229) (lf 9371954881531346681884) (lf 24741897609229) (lf 24741897609229)) (node (lf 1531272257522401300) (lf 1080989262411497530) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 1859795) (lf 1130534359092019232) (lf 1859795) (lf 1859795))) (node (node (lf 117108525670547) (lf 1117009265149542484) (lf 747680006884605974) (lf 117108525670547)) (node (lf 105015642742935) (lf 918828889097732140) (lf 105015642742935) (lf 105015642742935)) (node (lf 9224371956382669815962) (lf 1035944469373550664) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3260681) (lf 1103509464806129726) (lf 3260681) (lf 3260681))) (node (node (lf 1286173) (lf 954846689523875864) (lf 855775194034716710) (lf 1286173)) (node (lf 15235326147) (lf 139646433034292) (lf 15235326147) (lf 15235326147)) (node (lf 1603338648727093284) (lf 9371981937213971415130) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3391821) (lf 7305586267904576503816) (lf 3391821) (lf 3391821))) (node (node (lf 8265006124671490523280) (lf 981870486713958428) (lf 972888576092667978) (lf 8265006124671490523280)) (node (lf 1486237360156401730) (lf 1026920777310076982) (lf 1486237360156401730) (lf 1486237360156401730)) (node (lf 1117024664621465828) (lf 1130496974353940492) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3408255) (lf 7453367386077380771848) (lf 3408255) (lf 3408255))))) (node (node (node (node (lf 1597573) (lf 1035911486239457304) (lf 8560289124092278980616) (lf 1597573)) (node (lf 10773348927598900822020) (lf 1080949679992553500) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 121509793849541) (lf 918839882200645690) (lf 121509793849541) (lf 121509793849541)) (node (lf 140203907735783) (lf 1130488178931875862) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1187979) (lf 125353654517818) (lf 6272613642368306118676) (lf 1187979)) (node (lf 352295) (lf 954857684640104492) (lf 352295) (lf 352295)) (node (lf 14564253847) (lf 1080969471201968192) (lf 14564253847) (lf 14564253847)) (node (lf 2023655) (lf 1103490771497566246) (lf 2023655) (lf 2023655))) (node (node (lf 12282224791) (lf 131950455947370) (lf 7969714100451206758426) (lf 12282224791)) (node (lf 483373) (lf 864791188308672564) (lf 483373) (lf 483373)) (node (lf 15101321423) (lf 1117018059967332424) (lf 15101321423) (lf 15101321423)) (node (lf 3162395) (lf 134705073340496) (lf 3162395) (lf 3162395))) (node (node (lf 990879889489084564) (lf 1080947480969412632) (lf 7305793455477668479024) (lf 990879889489084564)) (node (lf 117111747289221) (lf 119853881704500) (lf 117111747289221) (lf 117111747289221)) (node (lf 65427854647335) (lf 1117024657037197418) (lf 65427854647335) (lf 65427854647335)) (node (lf 3342687) (lf 720650712538939400) (lf 3342687) (lf 3342687)))) (node (node (node (lf 1409392645) (lf 1080949681804935196) (lf 8559955859918876213260) (lf 1409392645)) (node (lf 11879637157) (lf 1008892084880998428) (lf 11879637157) (lf 11879637157)) (node (lf 16040714439) (lf 7114129466) (lf 16040714439) (lf 16040714439)) (node (lf 1657386792259289136) (lf 1103469879971020826) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 792721505079361672) (lf 112159246352456) (lf 792714903646765076) (lf 792721505079361672)) (node (lf 16174817457) (lf 918828887084318764) (lf 16174817457) (lf 16174817457)) (node (lf 66526426865737) (lf 8855419045659984740416) (lf 66526426865737) (lf 66526426865737)) (node (lf 2007277) (lf 1130514568553513002) (lf 2007277) (lf 2007277))) (node (node (lf 10268893333) (lf 774702702684110872) (lf 855771895499833376) (lf 10268893333)) (node (lf 69823216705591) (lf 119852807700532) (lf 69823216705591) (lf 69823216705591)) (node (lf 53332287299617) (lf 9150593979034708475980) (lf 53332287299617) (lf 53332287299617)) (node (lf 3244337) (lf 6493884492663606050824) (lf 3244337) (lf 3244337))) (node (node (lf 35736342732825) (lf 9150566928849641881624) (lf 972881979022901310) (lf 35736342732825)) (node (lf 15503777987) (lf 1080990361923141684) (lf 15503777987) (lf 15503777987)) (node (lf 135805189808295) (lf 1130494775062216712) (lf 135805189808295) (lf 135805189808295)) (node (lf 3359083) (lf 7969741112153366380552) (lf 3359083) (lf 3359083)))) (node (node (node (lf 1122439) (lf 105562176487476) (lf 7969714092754625363980) (lf 1122439)) (node (lf 1908873) (lf 8486457122796149047324) (lf 1908873) (lf 1908873)) (node (lf 1794259) (lf 1117009263874179130) (lf 1794259) (lf 1794259)) (node (lf 2023669) (lf 1130494776672829472) (lf 2023669) (lf 2023669))) (node (node (lf 1220629) (lf 139647037456456) (lf 999880487445594132) (lf 1220629)) (node (lf 11437512784544503578662) (lf 9150449846254446313516) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1794139) (lf 9372026958916594040896) (lf 1794139) (lf 1794139)) (node (lf 3195139) (lf 1103509463866605616) (lf 3195139) (lf 3195139))) (node (node (lf 1269787) (lf 1026904284635496472) (lf 7453250307880231714852) (lf 1269787)) (node (lf 12953575585) (lf 1080969471201902644) (lf 12953575585) (lf 12953575585)) (node (lf 15504023779) (lf 1080980466318524500) (lf 15504023779) (lf 15504023779)) (node (lf 3227975) (lf 7453151213295266594824) (lf 3227975) (lf 3227975))) (node (node (lf 106113677893777) (lf 774704901304713244) (lf 8781623064364780814404) (lf 106113677893777)) (node (lf 57730333745221) (lf 1035927976698921014) (lf 57730333745221) (lf 57730333745221)) (node (lf 66527500738633) (lf 1130525561388253192) (lf 66527500738633) (lf 66527500738633)) (node (lf 3375481) (lf 792708306576998408) (lf 3375481) (lf 3375481)))) (node (node (node (lf 42334217805837) (lf 100064886734902) (lf 7305586274501646270484) (lf 42334217805837)) (node (lf 97318390292645) (lf 9150611967044938924060) (lf 97318390292645) (lf 97318390292645)) (node (lf 121510599237829) (lf 1080990361923141690) (lf 121510599237829) (lf 121510599237829)) (node (lf 2040053) (lf 1130496975964553252) (lf 2040053) (lf 2040053))) (node (node (lf 117108525670533) (lf 1026943869403299936) (lf 855766397941694486) (lf 117108525670533)) (node (lf 1581239) (lf 9150539918246993887276) (lf 1581239) (lf 1581239)) (node (lf 14832853149) (lf 1144030862041055304) (lf 14832853149) (lf 14832853149)) (node (lf 3195149) (lf 134703328395332) (lf 3195149) (lf 3195149))) (node (node (lf 15944730714125) (lf 1080947480969297944) (lf 7969876236634862157862) (lf 15944730714125)) (node (lf 14161633475) (lf 1026932871938015284) (lf 14161633475) (lf 14161633475)) (node (lf 130307497681061) (lf 1026943867457142880) (lf 130307497681061) (lf 130307497681061)) (node (lf 3342673) (lf 8191029983444245594120) (lf 3342673) (lf 3342673))) (node (node (lf 3422871587) (lf 85769020932124) (lf 1044953867785797712) (lf 3422871587)) (node (lf 120410282221763) (lf 1144014369366540342) (lf 120410282221763) (lf 120410282221763)) (node (lf 1630361895557480490) (lf 134699570298892) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 702645114081869848) (lf 8560172030501967134728) (lf 702645114081869848) (lf 702645114081869848))))) (node (node (node (node (lf 1204363) (lf 85770967089180) (lf 5903624713299868942348) (lf 1204363)) (node (lf 125905692565667) (lf 7527136358968959959068) (lf 125905692565667) (lf 125905692565667)) (node (lf 121509793800333) (lf 1026926274868150330) (lf 121509793800333) (lf 121509793800333)) (node (lf 139654084813030) (lf 1130496975025029142) (lf 139654084813030) (lf 139654084813030))) (node (node (lf 1302667) (lf 136348770959418) (lf 7305631310497920057364) (lf 1302667)) (node (lf 909351) (lf 1035922479140732972) (lf 909351) (lf 909351)) (node (lf 16577716375) (lf 8265060184905422045248) (lf 16577716375) (lf 16577716375)) (node (lf 1693419988264484952) (lf 134701315129382) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 13745439023113) (lf 1117024658312331376) (lf 855768596964950042) (lf 13745439023113)) (node (lf 532509) (lf 981884780365135924) (lf 532509) (lf 532509)) (node (lf 140202833862815) (lf 1144040757645852744) (lf 140202833862815) (lf 140202833862815)) (node (lf 3391773) (lf 1103503968992739416) (lf 3391773) (lf 3391773))) (node (node (lf 10805829787) (lf 8265060162915189489688) (lf 7969885249331675054128) (lf 10805829787)) (node (lf 954875284410613892) (lf 1026943867054456884) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 128108608643271) (lf 1130480481410842632) (lf 128108608643271) (lf 128108608643271)) (node (lf 3490145) (lf 6125057697579801018376) (lf 3490145) (lf 3490145)))) (node (node (node (lf 4630683653) (lf 819749699509993516) (lf 6125012663782550487052) (lf 4630683653)) (node (lf 11879637129) (lf 1116978477548503068) (lf 11879637129) (lf 11879637129)) (node (lf 62128917192781) (lf 954875276826345530) (lf 62128917192781) (lf 62128917192781)) (node (lf 132507124990184) (lf 1130496975293464602) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 1812127763) (lf 119855827861576) (lf 7453367392674450538516) (lf 1812127763)) (node (lf 1466419) (lf 1026915279751823404) (lf 1466419) (lf 1466419)) (node (lf 53332287234073) (lf 8855446067257749012544) (lf 53332287234073) (lf 53332287234073)) (node (lf 2089087) (lf 1130531061228175402) (lf 2089087) (lf 2089087))) (node (node (lf 10268893321) (lf 8264916047727113371672) (lf 7305793446681575456800) (lf 10268893321)) (node (lf 140200551833759) (lf 7114014772) (lf 140200551833759) (lf 140200551833759)) (node (lf 123710025212065) (lf 9371972922318135263308) (lf 123710025212065) (lf 123710025212065)) (node (lf 3473717) (lf 630578719991365640) (lf 3473717) (lf 3473717))) (node (node (lf 1297071879269613592) (lf 9371954879332323426328) (lf 8191327250706466537534) (lf 1297071879269613592)) (node (lf 48933166964805) (lf 136347495776308) (lf 48933166964805) (lf 48933166964805)) (node (lf 9076843046387410583718) (lf 1103486371437723656) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3285391) (lf 6494019600652427411464) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1122313) (lf 116557292929076) (lf 8560027917512914272268) (lf 1122313)) (node (lf 7181131819) (lf 8412697168098940895260) (lf 7181131819) (lf 7181131819)) (node (lf 14698569875) (lf 1117012562409111610) (lf 14698569875) (lf 14698569875)) (node (lf 2007219) (lf 1130507970812559392) (lf 2007219) (lf 2007219))) (node (node (lf 46732801155093) (lf 1026932874555457612) (lf 6125039690877872898070) (lf 46732801155093)) (node (lf 12282388647) (lf 981879282807144492) (lf 12282388647) (lf 12282388647)) (node (lf 1558295504352788506) (lf 1026932871938015304) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3326211) (lf 1103490773108179006) (lf 3326211) (lf 3326211))) (node (node (lf 1270064576834265106) (lf 1116976278525083672) (lf 855774094523088932) (lf 1270064576834265106)) (node (lf 1597507) (lf 116553870278708) (lf 1597507) (lf 1597507)) (node (lf 15504007331) (lf 9372062998708729348180) (lf 15504007331) (lf 15504007331)) (node (lf 3408201) (lf 8559955857719852957704) (lf 3408201) (lf 3408201))) (node (node (lf 123705863905425) (lf 8855211860285916020764) (lf 972886377069412422) (lf 123705863905425)) (node (lf 48933703852041) (lf 7822284278442500816950) (lf 48933703852041) (lf 48933703852041)) (node (lf 15638257893) (lf 1103463281961631756) (lf 15638257893) (lf 15638257893)) (node (lf 3473785) (lf 7231979435594699227144) (lf 3473785) (lf 3473785)))) (node (node (node (lf 95117487743109) (lf 1008906381149601846) (lf 8559964871516177481748) (lf 95117487743109)) (node (lf 130304007577765) (lf 9371981903129110954012) (lf 130304007577765) (lf 130304007577765)) (node (lf 9003002018649834406084) (lf 136347495776314) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 8523817079) (lf 1130507971080994852) (lf 8523817079) (lf 8523817079))) (node (node (lf 954846693886673028) (lf 1117015861950873696) (lf 891795194960723990) (lf 954846693886673028)) (node (lf 2039991) (lf 9150593961442522431532) (lf 2039991) (lf 2039991)) (node (lf 14832804045) (lf 1080983764853276744) (lf 14832804045) (lf 14832804045)) (node (lf 3326221) (lf 1103509465208782916) (lf 3326221) (lf 3326221))) (node (node (lf 1946329101) (lf 7822284261949826400280) (lf 8781559997477323096102) (lf 1946329101)) (node (lf 55530505150531) (lf 1117004865827602484) (lf 55530505150531) (lf 55530505150531)) (node (lf 130307497435301) (lf 9150666047623862812768) (lf 130307497435301) (lf 130307497435301)) (node (lf 3473749) (lf 6272586614173472079880) (lf 3473749) (lf 3473749))) (node (node (lf 12013838499) (lf 819740897981153308) (lf 8781695132953935151192) (lf 12013838499)) (node (lf 981897982156300426) (lf 9371927874227233570870) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 15906676941) (lf 1103472078591655956) (lf 15906676941) (lf 15906676941)) (node (lf 83572212269080) (lf 7969885227341442498568) (lf 83572212269080) (lf 83572212269080)))))) (node (node (node (node (node (lf 286739) (lf 83572212432920) (lf 8560199052099731406856) (lf 286739)) (node (lf 12013887651) (lf 918820090991296540) (lf 12013887651) (lf 12013887651)) (node (lf 44535388921869) (lf 9371972910223507357750) (lf 44535388921869) (lf 44535388921869)) (node (lf 62129856929895) (lf 1103489670777962516) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 112710479093893) (lf 1116992772475125814) (lf 7231817312605183361044) (lf 112710479093893)) (node (lf 1062946280693907596) (lf 9372026939125384740892) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 14967054547) (lf 918839882200711232) (lf 14967054547) (lf 14967054547)) (node (lf 7986798647) (lf 1130534359360454692) (lf 7986798647) (lf 7986798647))) (node (node (lf 152833727062034) (lf 1117018061242564708) (lf 1044917583902015510) (lf 152833727062034)) (node (lf 136352328237208) (lf 8855473077860397006892) (lf 136352328237208) (lf 136352328237208)) (node (lf 192420978090074) (lf 123152416637000) (lf 192420978090074) (lf 192420978090074)) (node (lf 3211543) (lf 1130525565549002822) (lf 3211543) (lf 3211543))) (node (node (lf 86322065875085) (lf 918817891968155672) (lf 8560081977201117233194) (lf 86322065875085)) (node (lf 55531042086981) (lf 116555346772020) (lf 55531042086981) (lf 55531042086981)) (node (lf 9003074085041038983332) (lf 1144039658134257764) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3473755) (lf 693629114774667272) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1597603) (lf 954848891969896476) (lf 7010429357724455305228) (lf 1597603)) (node (lf 1026915284114751620) (lf 864776897476165660) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1062970472097464460) (lf 1144019866924613690) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 1974385) (lf 1103490770423824406) (lf 1974385) (lf 1974385))) (node (node (lf 927828394321723526) (lf 1008911878707740736) (lf 8560009907512451268628) (lf 927828394321723526)) (node (lf 12953460909) (lf 819749694074175532) (lf 12953460909) (lf 12953460909)) (node (lf 1108004269683425430) (lf 8412670166292385923136) (lf 1108004269683425430) (lf 1108004269683425430)) (node (lf 16712130777) (lf 1103512761730449446) (lf 16712130777) (lf 16712130777))) (node (node (lf 18143619751945) (lf 8264843990133075312664) (lf 8560181047596826542106) (lf 18143619751945)) (node (lf 35738356244535) (lf 1080963973643681844) (lf 35738356244535) (lf 35738356244535)) (node (lf 17114587343) (lf 1144046255204073544) (lf 17114587343) (lf 17114587343)) (node (lf 3178789) (lf 5460866824533992112136) (lf 3178789) (lf 3178789))) (node (node (lf 12819095707) (lf 8265096191712208519192) (lf 7305793463174249873470) (lf 12819095707)) (node (lf 1630279) (lf 1144037459110920244) (lf 1630279) (lf 1630279)) (node (lf 128108608413863) (lf 1103466580228128776) (lf 128108608413863) (lf 128108608413863)) (node (lf 3424613) (lf 6272640657369000624136) (lf 3424613) (lf 3424613)))) (node (node (node (lf 13221568645) (lf 1035922481624170540) (lf 7969687071156861091852) (lf 13221568645)) (node (lf 11879620745) (lf 8486421093999130017820) (lf 11879620745) (lf 11879620745)) (node (lf 1728595) (lf 1080976068271767610) (lf 1728595) (lf 1728595)) (node (lf 974947) (lf 1130514567479771162) (lf 974947) (lf 974947))) (node (node (lf 14161191059) (lf 125353654517832) (lf 7969885233938512265236) (lf 14161191059)) (node (lf 12282388627) (lf 1144008871808286764) (lf 12282388627) (lf 12282388627)) (node (lf 14564368537) (lf 9150611986836148224064) (lf 14564368537) (lf 14564368537)) (node (lf 140203773386943) (lf 1130512369932877872) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 119307280490633) (lf 819738698689445912) (lf 7969885240535582031904) (lf 119307280490633)) (node (lf 139650796011678) (lf 918839882200645684) (lf 139650796011678) (lf 139650796011678)) (node (lf 123709958095008) (lf 8855464092651374805076) (lf 123709958095008) (lf 123709958095008)) (node (lf 3350935) (lf 5903624711100845686792) (lf 3350935) (lf 3350935))) (node (node (lf 123705863954589) (lf 9371972893730832941080) (lf 909834882237677636) (lf 123705863954589)) (node (lf 44535120453641) (lf 864791188308705334) (lf 44535120453641) (lf 44535120453641)) (node (lf 66527500755045) (lf 1130512367248523272) (lf 66527500755045) (lf 66527500755045)) (node (lf 3482023) (lf 8191120055436793167880) (lf 3482023) (lf 3482023)))) (node (node (node (lf 145140366901257) (lf 126453166161972) (lf 8560172032700990390284) (lf 145140366901257)) (node (lf 1417261) (lf 1008892085552283676) (lf 1417261) (lf 1417261)) (node (lf 1531272257522516036) (lf 1117015860944044090) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 2056419) (lf 1103503965234642976) (lf 2056419) (lf 2056419))) (node (node (lf 83418980840616371454885892) (lf 1035944471588290644) (lf 8560009908611962896406) (lf 83418980840616371454885892)) (node (lf 16577388695) (lf 1080958476085690412) (lf 16577388695) (lf 16577388695)) (node (lf 9224371956933029675162) (lf 981901273039798344) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3178761) (lf 1103500668712976446) (lf 3178761) (lf 3178761))) (node (node (lf 981871590655615114) (lf 9371765728147973521432) (lf 8781415882289246978086) (lf 981871590655615114)) (node (lf 13356277955) (lf 7114129460) (lf 13356277955) (lf 13356277955)) (node (lf 1603338648727339076) (lf 9371972930014716657754) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3244363) (lf 6493929528659879837704) (lf 3244363) (lf 3244363))) (node (node (lf 8265006124671624773784) (lf 85766739230748) (lf 8560262136579375169606) (lf 8265006124671624773784)) (node (lf 1663051) (lf 954863182198407222) (lf 1663051) (lf 1663051)) (node (lf 16175145189) (lf 1103472078054785036) (lf 16175145189) (lf 16175145189)) (node (lf 3416479) (lf 8560145008904202862600) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 1138821) (lf 1008889888475185176) (lf 1071931485487497224) (lf 1138821)) (node (lf 55528894341157) (lf 1026906483658801180) (lf 55528894341157) (lf 55528894341157)) (node (lf 1495239061920104460) (lf 1144014369366818870) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 8523751535) (lf 1130522263658627092) (lf 8523751535) (lf 8523751535))) (node (node (lf 7526974222789667537028) (lf 116557561364538) (lf 8559982885914686996500) (lf 7526974222789667537028)) (node (lf 401447) (lf 864785690750517292) (lf 401447) (lf 401447)) (node (lf 16577716441) (lf 1026926274868215872) (lf 16577716441) (lf 16577716441)) (node (lf 17114783975) (lf 1130507971215212582) (lf 17114783975) (lf 17114783975))) (node (node (lf 10671562903) (lf 1117019160485757030) (lf 7010483408616565243930) (lf 10671562903)) (node (lf 11584834533905444192282) (lf 1144008871808679980) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 123710025195727) (lf 1035953265466703944) (lf 123710025195727) (lf 123710025195727)) (node (lf 3326231) (lf 1130525565817438282) (lf 3326231) (lf 3326231))) (node (node (lf 121506840682637) (lf 1026904284635660312) (lf 8560262121186212380714) (lf 121506840682637)) (node (lf 125907840311491) (lf 1008926169741606964) (lf 125907840311491) (lf 125907840311491)) (node (lf 61029942616103) (lf 1144040757645885542) (lf 61029942616103) (lf 61029942616103)) (node (lf 3244383) (lf 7010483398720960593928) (lf 3244383) (lf 3244383)))) (node (node (node (lf 1409359877) (lf 1026906486276390940) (lf 666609716033650700) (lf 1409359877)) (node (lf 15503515811) (lf 918820090991411228) (lf 15503515811) (lf 15503515811)) (node (lf 14966972619) (lf 123151745351738) (lf 14966972619) (lf 14966972619)) (node (lf 62129454063665) (lf 1130525562327777302) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10805715081) (lf 1080969472745799744) (lf 7969741118750436147220) (lf 10805715081)) (node (lf 132504104607917) (lf 9371765739143089799212) (lf 132504104607917) (lf 132504104607917)) (node (lf 53332287332425) (lf 9371900858127027437632) (lf 53332287332425) (lf 53332287332425)) (node (lf 2056411) (lf 1130507971483648042) (lf 2056411) (lf 2056411))) (node (node (lf 10330573015638421438472) (lf 9150287705672744402968) (lf 7305658338692754096160) (lf 10330573015638421438472)) (node (lf 69823350956087) (lf 4832313396) (lf 69823350956087) (lf 69823350956087)) (node (lf 53332690018385) (lf 9150539935839179931724) (lf 53332690018385) (lf 53332690018385)) (node (lf 3162407) (lf 6051162634893771505672) (lf 3162407) (lf 3162407))) (node (node (lf 14966841503) (lf 8855392002071987912728) (lf 7969885257028256448574) (lf 14966841503)) (node (lf 179227241021511) (lf 1117018059967332404) (lf 179227241021511) (lf 179227241021511)) (node (lf 135805726941383) (lf 1103472077786349576) (lf 135805726941383) (lf 135805726941383)) (node (lf 3408231) (lf 7305658325498614562824) (lf 3408231) (lf 3408231)))) (node (node (node (lf 11074183301) (lf 1116987274916986924) (lf 7231844329804901122060) (lf 11074183301)) (node (lf 15637717129) (lf 9371864809538799108124) (lf 15637717129) (lf 15637717129)) (node (lf 14698586323) (lf 1026937269984591930) (lf 14698586323) (lf 14698586323)) (node (lf 811059) (lf 1130534358689366042) (lf 811059) (lf 811059))) (node (node (lf 12013756563) (lf 131950724382792) (lf 7969903248337021779988) (lf 12013756563)) (node (lf 1387137825643986964) (lf 8412580083304722071596) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 136904298930389) (lf 1080969471202246720) (lf 136904298930389) (lf 136904298930389)) (node (lf 9408965512754617893054) (lf 138000521101360) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 14563942553) (lf 918817891967991832) (lf 972865486348484640) (lf 14563942553)) (node (lf 4362477601) (lf 1026926274868150324) (lf 4362477601) (lf 4362477601)) (node (lf 6913040483) (lf 8855473099850629562452) (lf 6913040483) (lf 6913040483)) (node (lf 3195205) (lf 7010429355525432049672) (lf 3195205) (lf 3195205))) (node (node (lf 88521223381137) (lf 1116976278525526040) (lf 999906875724660804) (lf 88521223381137)) (node (lf 48933703852101) (lf 981884780365168694) (lf 48933703852101) (lf 48933703852101)) (node (lf 66527500755017) (lf 1103500665089097736) (lf 66527500755017) (lf 66527500755017)) (node (lf 3424627) (lf 7231916385199915925512) (lf 3424627) (lf 3424627)))) (node (node (node (lf 1400971) (lf 131950724382772) (lf 5682272796012252938260) (lf 1400971)) (node (lf 3288703013) (lf 8486529180390187106332) (lf 3288703013) (lf 3288703013)) (node (lf 119311307530437) (lf 1117018059967332410) (lf 119311307530437) (lf 119311307530437)) (node (lf 1859763) (lf 1103473179177041956) (lf 1859763) (lf 1859763))) (node (node (lf 86321931657349) (lf 1026940571136852058) (lf 7305703369191469744150) (lf 86321931657349)) (node (lf 135802505322647) (lf 9371864818334892130348) (lf 135802505322647) (lf 135802505322647)) (node (lf 15101305051) (lf 116555346772040) (lf 15101305051) (lf 15101305051)) (node (lf 3293449) (lf 1130531062570352702) (lf 3293449) (lf 3293449))) (node (node (lf 18143888236565) (lf 1008889885857628184) (lf 7969849215037097885734) (lf 18143888236565)) (node (lf 13624729795) (lf 954875276826345524) (lf 13624729795) (lf 13624729795)) (node (lf 128108474425541) (lf 1080983764853407834) (lf 128108474425541) (lf 128108474425541)) (node (lf 3457357) (lf 7453160220494521352200) (lf 3457357) (lf 3457357))) (node (node (lf 1335331) (lf 1008892084880834588) (lf 1044946171204337738) (lf 1335331)) (node (lf 1486246157188948034) (lf 100062672257078) (lf 1486246157188948034) (lf 1486246157188948034)) (node (lf 61030076604459) (lf 1103478675124649996) (lf 61030076604459) (lf 61030076604459)) (node (lf 3441023) (lf 882780299124572168) (lf 3441023) (lf 3441023))))) (node (node (node (node (lf 1204359) (lf 1080947482513244184) (lf 8781695088973470040072) (lf 1204359)) (node (lf 88255274414894044026257412) (lf 1116978477548388380) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 130305886871749) (lf 954868679756480570) (lf 130305886871749) (lf 130305886871749)) (node (lf 132507192058063) (lf 1103472078725873686) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1187975) (lf 126453166161978) (lf 6493974571253223391252) (lf 1187975)) (node (lf 516139) (lf 981879282806980652) (lf 516139) (lf 516139)) (node (lf 16577667223) (lf 1116998268757803072) (lf 16577667223) (lf 16577667223)) (node (lf 16577781943) (lf 1130512369261789222) (lf 16577781943) (lf 16577781943))) (node (node (lf 6715326495144419672198) (lf 136348770959466) (lf 8560009910810986151962) (lf 6715326495144419672198)) (node (lf 483357) (lf 100060390408244) (lf 483357) (lf 483357)) (node (lf 17114603743) (lf 126450951569480) (lf 17114603743) (lf 17114603743)) (node (lf 3195163) (lf 138003608223824) (lf 3195163) (lf 3195163))) (node (node (lf 990879889489084556) (lf 1116976278525247512) (lf 882802289357127728) (lf 990879889489084556)) (node (lf 125907840311429) (lf 1080983764853276724) (lf 125907840311429) (lf 125907840311429)) (node (lf 108203214782563847118798918) (lf 1144046255204073578) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3375457) (lf 7969714090555602108424) (lf 3375457) (lf 3375457)))) (node (node (node (lf 2483134469) (lf 1116978478555529244) (lf 8781316788803793485836) (lf 2483134469)) (node (lf 1368229) (lf 1026906483658915868) (lf 1368229) (lf 1368229)) (node (lf 16040845519) (lf 131948912115770) (lf 16040845519) (lf 16040845519)) (node (lf 132507192107241) (lf 1130491477735243802) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1204243) (lf 112159514787912) (lf 7969786154746709934100) (lf 1204243)) (node (lf 16174686353) (lf 954857684640153644) (lf 16174686353) (lf 16174686353)) (node (lf 48933972287513) (lf 9371927879724791709760) (lf 48933972287513) (lf 48933972287513)) (node (lf 2007261) (lf 138000118448170) (lf 2007261) (lf 2007261))) (node (node (lf 119307280507029) (lf 7084324427007554584600) (lf 7969849211738563002400) (lf 119307280507029)) (node (lf 8523341879) (lf 123151745237044) (lf 8523341879) (lf 8523341879)) (node (lf 1585320401457315920) (lf 8486529206778466173004) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3309873) (lf 7010393326728413020168) (lf 3309873) (lf 3309873))) (node (node (lf 53328528777241) (lf 8412724187497681911832) (lf 999903577189777470) (lf 53328528777241)) (node (lf 15503843527) (lf 1117019159478976564) (lf 15503843527) (lf 15503843527)) (node (lf 9076870068535266394310) (lf 1130496974085505032) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3391851) (lf 8191102041038283653128) (lf 3391851) (lf 3391851)))) (node (node (node (lf 1237127) (lf 105562444922932) (lf 8560009903114404757516) (lf 1237127)) (node (lf 1044931881714614408) (lf 8855392004271011168284) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 1728707) (lf 1144030862041055290) (lf 1728707) (lf 1728707)) (node (lf 2056437) (lf 1130496975696117792) (lf 2056437) (lf 2056437))) (node (node (lf 29139004497941) (lf 981896878281670732) (lf 1044916484390387732) (lf 29139004497941)) (node (lf 11437512784544503578646) (lf 9371810775139363586092) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 52232909840411) (lf 954875276826345544) (lf 52232909840411) (lf 52232909840411)) (node (lf 3227907) (lf 1130531061630828592) (lf 3227907) (lf 3227907))) (node (node (lf 50031738724379) (lf 1035911484024455192) (lf 8560054952304818077732) (lf 50031738724379)) (node (lf 106115691323553) (lf 1116998268757737524) (lf 106115691323553) (lf 106115691323553)) (node (lf 15369789635) (lf 1144030862041235540) (lf 15369789635) (lf 15369789635)) (node (lf 3260743) (lf 666607517010395144) (lf 3260743) (lf 3260743))) (node (node (lf 123705863938193) (lf 774704901707366428) (lf 8560289157077627813956) (lf 123705863938193)) (node (lf 48933166948361) (lf 100062672142390) (lf 48933166948361) (lf 48933166948361)) (node (lf 66528037642313) (lf 1103509461182251016) (lf 66528037642313) (lf 66528037642313)) (node (lf 3408249) (lf 7969786148149640167432) (lf 3408249) (lf 3408249)))) (node (node (node (lf 1206988891270258692) (lf 864791193073483830) (lf 675621313334919188) (lf 1206988891270258692)) (node (lf 97318390292621) (lf 9371972895929856196636) (lf 97318390292621) (lf 97318390292621)) (node (lf 121510599237781) (lf 1117019159478976570) (lf 121510599237781) (lf 121510599237781)) (node (lf 2007269) (lf 1103478676735262756) (lf 2007269) (lf 2007269))) (node (node (lf 702645114753925252) (lf 1026943869671735392) (lf 7305793441184017317910) (lf 702645114753925252)) (node (lf 12953510041) (lf 9371900847131911159852) (lf 12953510041) (lf 12953510041)) (node (lf 15101305045) (lf 1008926169741606984) (lf 15101305045) (lf 15101305045)) (node (lf 3244301) (lf 1103500669115629636) (lf 3244301) (lf 3244301))) (node (node (lf 1946378261) (lf 1116976278525132824) (lf 7453376409769309945894) (lf 1946378261)) (node (lf 15235375299) (lf 1035940071326974004) (lf 15235375299) (lf 15235375299)) (node (lf 125909316706469) (lf 8855464099248444571744) (lf 125909316706469) (lf 125909316706469)) (node (lf 3375445) (lf 8559964864919107715080) (lf 3375445) (lf 3375445))) (node (node (lf 6644097059) (lf 1080949679992504348) (lf 1071975465952673872) (lf 6644097059)) (node (lf 120410416439491) (lf 8855355989767643299894) (lf 120410416439491) (lf 120410416439491)) (node (lf 16175177957) (lf 1103500665357533196) (lf 16175177957) (lf 16175177957)) (node (lf 774702707851493400) (lf 8781532959386884407304) (lf 774702707851493400) (lf 774702707851493400))))) (node (node (node (node (lf 1335435) (lf 85771235524636) (lf 6051198665889813790732) (lf 1335435)) (node (lf 11611185285) (lf 7822284264148849655836) (lf 11611185285) (lf 11611185285)) (node (lf 130305886822541) (lf 1035933474257109050) (lf 130305886822541) (lf 130305886822541)) (node (lf 131957436235982) (lf 1103478675795738646) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 1695883) (lf 139647305891898) (lf 7453205263087864905748) (lf 1695883)) (node (lf 909375) (lf 94565113954348) (lf 909375) (lf 909375)) (node (lf 16577519767) (lf 8412634137495366893632) (lf 16577519767) (lf 16577519767)) (node (lf 206716307161192) (lf 137999850012710) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 48929945346069) (lf 702645108243398680) (lf 882790194729222170) (lf 48929945346069)) (node (lf 434221) (lf 1008906378532012084) (lf 434221) (lf 434221)) (node (lf 14967070927) (lf 131948912394312) (lf 14967070927) (lf 14967070927)) (node (lf 3178785) (lf 1103509466550960216) (lf 3178785) (lf 3178785))) (node (node (lf 10805829783) (lf 8412634115505134338072) (lf 972874282441506864) (lf 10805829783)) (node (lf 1026932878448541828) (lf 1035951066443415604) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 135805726957799) (lf 1103463281693196296) (lf 135805726957799) (lf 135805726957799)) (node (lf 3514795) (lf 6272631650169745866760) (lf 3514795) (lf 3514795)))) (node (node (node (lf 4630814725) (lf 94567328596012) (lf 6272586616372495335436) (lf 4630814725)) (node (lf 15637815463) (lf 7822338307344378200092) (lf 15637815463) (lf 15637815463)) (node (lf 62128917192777) (lf 1008918473160097850) (lf 62128917192777) (lf 62128917192777)) (node (lf 1085498367919587504) (lf 1130500273828397082) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 5570224147) (lf 119856096297032) (lf 882786896194338836) (lf 5570224147)) (node (lf 3691421747) (lf 1035922479140782124) (lf 3691421747) (lf 3691421747)) (node (lf 66526963769369) (lf 9150593972437638709312) (lf 66526963769369) (lf 66526963769369)) (node (lf 69826438225983) (lf 1130534359763107882) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 14563877015) (lf 774702705905336344) (lf 882793493264105504) (lf 14563877015)) (node (lf 105565935550622) (lf 131948912001076) (lf 105565935550622) (lf 105565935550622)) (node (lf 123710025179297) (lf 9150666036628746534988) (lf 123710025179297) (lf 123710025179297)) (node (lf 3522869) (lf 8559919828922833928200) (lf 3522869) (lf 3522869))) (node (node (lf 1297089471455658008) (lf 8486529178191163850776) (lf 891820483728162884) (lf 1297089471455658008)) (node (lf 57729259987013) (lf 139646433312820) (lf 57729259987013) (lf 57729259987013)) (node (lf 9076870068535266164902) (lf 1130507969201946632) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3375473) (lf 7010528434717234380808) (lf 3375473) (lf 3375473)))) (node (node (node (lf 145137145552900) (lf 116557561364532) (lf 8560054939110678544396) (lf 145137145552900)) (node (lf 94569476931722) (lf 8855419025868775440412) (lf 94569476931722) (lf 94569476931722)) (node (lf 1744981) (lf 1144034160575987770) (lf 1744981) (lf 1744981)) (node (lf 2056439) (lf 1103490771094913056) (lf 2056439) (lf 2056439))) (node (node (lf 46732801187861) (lf 1080976069815566412) (lf 7305631311597431685142) (lf 46732801187861)) (node (lf 12282388631) (lf 1008900880974020652) (lf 12282388631) (lf 12282388631)) (node (lf 122610245066955) (lf 1035940071326974024) (lf 122610245066955) (lf 122610245066955)) (node (lf 3482023) (lf 1130512370872401982) (lf 3482023) (lf 3482023))) (node (node (lf 120407194837147) (lf 1143997876691959832) (lf 7969876235535350530084) (lf 120407194837147)) (node (lf 4765294659) (lf 119852807815220) (lf 4765294659) (lf 4765294659)) (node (lf 1035953273856082082) (lf 8412724223781565628506) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3457353) (lf 5682272789415183171592) (lf 3457353) (lf 3457353))) (node (node (lf 123708011454617) (lf 9150359765465805717532) (lf 999907975236288582) (lf 123708011454617)) (node (lf 57729796874249) (lf 8043645207327418089526) (lf 57729796874249) (lf 57729796874249)) (node (lf 136905372803303) (lf 1130484879725854732) (lf 136905372803303) (lf 136905372803303)) (node (lf 3506553) (lf 7305766411889671651336) (lf 3506553) (lf 3506553)))) (node (node (node (lf 95118293082253) (lf 1026920779927552054) (lf 5903651739295679725588) (lf 95118293082253)) (node (lf 130304007577741) (lf 1080949679992946716) (lf 130304007577741) (lf 130304007577741)) (node (lf 9003002018649834406036) (lf 139646433312826) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 8121147495) (lf 1103490771363348516) (lf 8121147495) (lf 8121147495))) (node (node (lf 954848892909928580) (lf 1117015862219309152) (lf 7969885235038023893014) (lf 954848892909928580)) (node (lf 1581209) (lf 9371954890327439704108) (lf 1581209) (lf 1581209)) (node (lf 14832803997) (lf 1117012562409111624) (lf 14832803997) (lf 14832803997)) (node (lf 3178773) (lf 1130514570432561222) (lf 3178773) (lf 3178773))) (node (node (lf 10477894764999764770828) (lf 8265006119719660945432) (lf 972868784883367974) (lf 10477894764999764770828)) (node (lf 55531042021443) (lf 1144026463994478644) (lf 55531042021443) (lf 55531042021443)) (node (lf 9003074085041039229124) (lf 9372063005305799114848) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3490133) (lf 7010456377123196321800) (lf 3490133) (lf 3490133))) (node (node (lf 15235063971) (lf 8855256896282189807644) (lf 8781695136252470034526) (lf 15235063971)) (node (lf 981896882577490058) (lf 8412724203990356328502) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 15906676909) (lf 1130494775867523092) (lf 15906676909) (lf 15906676909)) (node (lf 83572212318232) (lf 8191246156226359771144) (lf 83572212318232) (lf 83572212318232)))))))
set_option maxRecDepth 524288 in
private def p35533 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4844e0893f139e0aac2e889cc955731cc3568b0b1c822aac15582a7161a2c041958d970cae199c35686b1048a094c17e8e4d0b0236642e88d8696032c2c1298b011c992aae5858e4118e61ab4587832b066a2b4417a8aaa961731cc335865f0d5a4a9c11d82f316162c341538be1961e0cd45554b0d8d5a2c34193833519a12c363568c0f06562f82585c25318e63bbc1888b018cce195c12286b104a61604580823b0cbe1ab45688cc30556333c2e2933919952c061538301056a2c2c58085d1161931ce56082ab054e31ec610932b266e4a9c63d922f0cae19ac333865f0d5a1ac411d824504a60bcc2c08bd718d60cbc77785c518e64ce62dc85bd086a188299bd22f0cae199c3588e41065e2f5c122825305fa39342c08c7d0ba231aa995c6ad0686069c9648e3725fa0944959932b12e54cd61978bd6a6670c5418f8b3ca6630a44720532f83b20d6a996c6270c394cae70a81211b514ca60d392d6a64f01b41305325834e0d1a953c1a5254d4c8603686af26414c8e03686af005a00bc6f98e052643030c0c38168a5c702ac97147e98fd61fa49405227a44e36a298fc6ad0d6210dc3228620a63b199c32f86ad0c4a18842f085bca6370a3498cc28f1d114c5e15086ad0d624bac96b80a5262b189431093138bc21912988c0c3257d4a9604c809d25494c3602b81ab26194c3e15092eaa61b0b8c08b530b82960d5405781e2a613048402f53078d5e3ad492c8eb2a60b1c8c981c7d30dd54c063578dc924b2371a975c6d305264baa97fc0a5068d4bf635682ff05f60d0297dc02f00bd3bfe74d85931dfd4be63f286f4a56f194c95b87a2a5ef012c0464d6d8c1235b297ac3c71d6d29f63048a7ca5e71ab463c860918e54ace0d592b2a5e31f4c3aa52ef86ca0ec2976c02304c94bae36992c1258b0a74746414180860502953c06d254d4b063698299258a4b4c95a92c10da54ba602f800102091cde3e987088db71b6c39b52e785c20d1a972c61115394b8e035818b25494b7e3f18704a58b01ac97086d305324b061498eac8da71ac496086d300d64b1476d92df050a4b861008264a5bf4ae476d52db8b120ec295cc6ad06a64ae276dcea925b63b6c96086d304ee0a5475f52dd86a60d0296dc28f1d514b1636992c104f209ec9628ebea5730b841a0472fa5721cba96cc183258d4b5e356834705ea0d0a369c6d3013a4b5a369d2c125a61ac43698ebf05120a5411a8ea8a5af4b0496992d58d5a37ee1a983428e2f1f9438b46d39bf64b0496992c91cda099c35786ad04ea09947438023004e00dc95f8e4f02e201dc37986d30e2a4b541a180a5035e06ac2008f231c663c4405e84d702b54b56960835325a71ac414392d185164b3603792cca59f0a2c966c1fb04c94b2e3f18750a5930684356835706854b1e357816780da059a962c28d1db54b0695a8ebf0d5a4b0476d835306820b8414a8ea8a5871ab40d0835506854b0695a828d1d7d1b6636c8709020d4afe0d39298a57b030408b52bb8e0a4ae63f186e68e031f9438052b78fd61f2a95ac06f04c14ace35692b185c60d1a920c07124814abe17a8346a55b1ab41a152aba4b212aa3f6c7ed0f6f1f9c3db52a78d5e4a9a954c06d254f03240b552a580920232951c6ad254302641a347c588f203f236fc6df0f894a7e0548068a53b19f4361920da41a1a7294dc6670cbe08c42dc52998d5e4a5e036816aa52b129425384332449484633e9210a52719a432f83b908661292948c6ad0c4a02941a1528f856a1912930c6150d951d0e25d843f0bae4982371c6e30e854a3610182050ce549962809264a51711a4944c77f0d421b8637087dea50f49dc372c6e50fd14a160db8538a50719fc2e7869ca50319f4362527f8fae1cee3f3873a8dcb1b943ea86a0a4fb19f4350527b83fe00a293cc77b08d149de34286c48e831fac3a052758a6e1de43f38798a4e719e422684c709fe03c423f47cf8f9e194a3bdc7db0ef549c635686890d951c463708710a4df1ddc3c0c7eb0f0149b60ec854aa4d7499c339526986b60ae615c80a68c6f18dc35d5267804600942af526583aa02040cb52638d8218c43f487eb0f7d498634e925f8a6e1e6e3ec87db0f35497600880250739496e06280f6a4530dbc914525980e210b41b78400a4af04c492ac0c101ed494e9299009078a3ff2929d24d201a0f247fd52518d5a1aea927c09b014a0792926c3db07864002923d247094d492e02d86950771050602a80af028201a2924c7570b4b1ef4385459d8b3a1694339524783461a442955245813e028c01441ff83fa07fc33944a38d2a128c02d842d0771490e0388dd5248310bc200523f8d1a1aaa91ec6a9029e134a91dc63d247310dc053523789f2109a91ac6610cda12920a6c0af00aa05340345233828604023c5c7e30f1507b627c842a83cf07b404c81e6a463180435d522f8d5a31fa916c0b3057548ae3a887e30ee148a6038842d07f112a625486630945489e6e484d71ba9489602d83670771488e34084bf0d41488628086ba84bf080412f521f8d3e15a490ec7d70f4b1f9c3d2521b8cd2196c90cc601242f13e435d521587d21372909c5b32401484634f920f8d8648363ea920b8fd61fa2904c6810d41481e9028311063a2852902ca29062e308a901c45108a600a2900c201046534d621d843f1a69) (ReplayFast.packedGroup 6 0x19ac32f82f3065a38ec052809d0d5e1ab40d88ea90c421c24744826504c2009c2008e9b09ae1c3415793368e1b1abc3568bdf196e0cd460c47098006395496192da8df3135c9558e9a8363000c72a92c302b30a7c747400382b21be40d8870d02b2000c0d78ea1065a38ec0908d970e0a1f8c38f81c10a663a7a37cc159035e029435686b125d6189431086450206197c33485a10955000e09080030e461f4c375870900be048400081068007000c0d7812103820a3c76985331d9d0cce05e81068007000c0d8c2d1138105663868121065a0564199828f0df2390476080bd1b2e303c382816d02e21f8c0d88df30dce018413d80311cf91be614d83339d1e1be46f4933902e70a5c7444159865a1c346f88e3b1d1e05cc1968e3b02420ccc0ac46f9865a38ec3868121013a05c40de81590e4a0c343de8e890df20984133802d00ed056605e81589be30cb409082d31c8202f46f8816d1c4606f26f8c2d3020639d2386c1030d5a0d2438682d1068237c41698dff1ceb06c473a802d006237cc73e827b051e4ca273ac32d1c8202f409080611c9f1b9c71cc7e30e0a041a0d8c1b302060cb40d88ee5078e0f7476f848d1dd137fe19686ad05a20d041698e41017a04840b68dff037e388e36c87229bff06cc19686ad05a20d041698e41017a040c0d88121020e1c143f186e71bfe388c774848d1dbe0f1c7724e238a6a3b926ffc12100cd37c61a486ad0e1a0b441a08121065a38ec74780bd064e0cbc4bc8df102da05660ac86d90e3137c61968e3b03661acc3568a1902de06e46ff8c690292152a386c121065a388c0018e3b1b2e1c143f186e70e1a39c4399c03100bd1c3604c809d00be00ac0168de904f6023474682792635000e196828f000638fc3868e3904ea0a5471e470d82420cb405286ad03e21c3414e87931c9e1ccc9174003851e39d40908d970e0a1f8c37380031be21cc6016805e800704846cb870b0f7a1cc438287e30dce0294356829500be0a7400180311d0e48be1158e938b121892743cebf04ea3a1a711ce230d6606cc19681971ceb048473a8d970e0a1f8c373870b0f7a1cc409080a50d5a017c1478295053a000c0188e7904564a2c2c486251d7d39d6196828f052a38fc9458e3c9c471acc0d9832d032e05b409080a5013a1abc71d80bd1b2e1c1438487e30fa61b9c38c815902b6388c74d925907fa106474b8e9f1d260f1c01980609c47135c75081af06523a3a196c09d0d5e069c0ce92e91c460cb499d8e8f1caa39d49848e89264e0994133802302d205b4917834d1d1a4ccc94587bd1bd21be403b522f824239d40de8c0f0e4a48bc3de8dff0df24c8403b8de8a67739340d481a7254e4cf47578e4d014a197c3568669053e4cec75f533f852e0a34760533d8352069c95380a50cbe1ab4334829705323bc499dc6250b6612aa72ec2971d711bd62d98624865b388c974819d034e02743578e5d1d1e39540908e7526123a24993826504ce008c0b4816d065a1f9437a80771bd24ce6945933785223a32196c721065a06f2984d2e9034e4b6e14b8e8e9ceb00b40178de9264237fa72ece23033a069c96d87510fc61b9c73a8031266e4c2472e53379cea00c496d87510fc61b9c7268e23033a0a5c9848e56a66b0a7c75f4e75834e08dc73a82971cf939d672682371ce94b6e0d382d1266a4b6c72680a5013a1abc14b8eb5260e090c20093371d794b6e05280a1013a1abc770925908023b7c013835d25b608ca99bc35d079a0eaa99ace4d02aa195c0d393350bde0a7c75753359c9a069c05286ad266a1894726858925de16cc76f82971d654cd677882971d7d388e97481a7254e386c7118e4d052e3872998c53308894cae05286ad0b461892974c1a7254e4cc414d932a8e1b1bbc38692e8a6574cac0d3819d26463974090805f0dce1f8c382810897fb1abc3568bfd06562f3a999c70b02420422995d32b034e4a9c998c29b1c454cae0ce81a7013a1abc16993231cba048402f86e90fca1bd414782951d823abc993928b04ca099c6f9802300ee05b40b453299d820b4c71053158e6e1c6273cce79259a3ab297ec2e3138109d60fd8274a5ef07ec14352dd81824c3296cc7470eb54a2e035827704c148be05d80b91c764a9c70d4e4d80de4b8213ac06f04ea098a71bd3050379385698186f69b2f02f40824d878d5a33460d3834299870c4459e4c738626308618c8c208e8b1f9c3a24c0f837a041439b87228dfb1d1c37e4be18cfa14143a1427b80d602b413d92f6961b112425c928a8dc31b843bf49cd8f3614e24e0c6ad25b924fe33e869e8f071f9c3c147d98fb61f62424ce41254e388a3bcc7e70ef1195e9998657138221244e6893f1d820a3475792e116170a3c7474b01886a12aa555c6ad0d624c5249fd2a710921abc358893f16162aac580835b033a05ac96c802304ca0a1a585c8490cd6197c35882f325c208dc17a8285161524fe424866b0cbe1ac41a48b0b161a24fc1794b0d86922c3499a922e961f0a4471f4b0b8d5a2b04587832b15a12c065868c2095571ab45f08ac090931ac4037806b050e21224e6c6571c7e4cc44e0c65726524c5c71f493fa5c208dc1424657a6662aac994933315561ab496e933315560d4c9998aab259238dc32b86670d5a1ac41a181ab1c2a4bf4122825104a60bf46d48e4d0b02)) (q (ReplayFast.packedGroup 6 0x37b63b886af0e161ab400187550a5614b47368e21078e39f23b8ce6d1cba1dc4714491985da0d1a3b8ce5d00061abc38586ad0eaa14ac76b8e4d0a5a39b41e38e7d0da6396c73687550e161abc35680030a5614b472e83c71cfa1b4c1b283ab0ea21f8c3b884450882101c1f48e4d0d5a0a643078ded123202b47744e7d8d5a188431286270b1239f2775d2c91dc93af6357840180e2100273ec3af2456111272ece6d074e1d5474986d3053a39723aace6d0e1610cc21b87551dbe4bac00186ad1cda1c2c2198e7d0eab39b438584370eaa3b9497580030d5a39b43aa8dfb1dc91d56736870b086e1b4c14c870b086e39b43aa8ebd1c9a4b047574ebd8e1610dc3aa8e6d1c431b4c555c29325891d5673687551c9a4ae475747559cda1c2c21b86d3085e10cc04f80030cce197c2e087551dd62aac75e928b1c412aae35986b100e6101c2138aaa9dd71ab475a8eff1dc209849798343055e31d2555c6ad188a312c3088c428eab39b400186ad02ae2aac3aa8ebd251637ec7574ebd9cda1c2c21b86d3053a37a2555ce6d0e1610dc369842f15551d560168365080e01e437b87d30eaa3af2774c059014d3a4e333865f0d5a3a4a736c2971cd93b5e03886af08020da400d83fd0d62029c05681ec9da7019c98281c09d7f168c98f4eb18c4218942d186449d271884312863b0b7939b63858e6d0d5e10bc0388401004e099435786ad000610bc295852d00e210041b4835d07fa100c1f393071d623a4c1e087510fc61dc42208eb69cdb0a7c7364ebd878e0eaa749d2f507553a1e35986af0d5a10cc29580a7091a02cc2a54e6d8e163a1c75f806f25c239b2743c0030d5e1ab421b852b0a5a3a1c72686f50c42189475986270b463a4c75e8751079a1f8c3b884451d6d3a1e0018e871d730a4414d8e8c9d531ab435886210c4a16843224e938d5a10dc71783651d260ec2743c6af0d5a10dc29586b30cce197c31086250c7616f402d848d0a9602cc053806f18f30a6c744470b98f23a1c775870b25d63a8600192d49d0f1c2c63c829f1e4538a695c8ee498f31c2c63c8e2905321b4a73ecdfb1dbd397600186ad1bf63a3a714c29718f31abc71492590006197c356866918f239747268eaf1ceb0d1c17684aa9cbb1c2c63c86d300061ab44e08293053a0d0c1a98e8c8da71b4c7784e21853a3a2263cce290e1639d47268eb71d7e1afc35686b1061231e43208e5d1d5931e635792590d62388463c4e758e1639b619289c098ff00b403d4c798d5a31fc333865f190608fc30385b718f138a626b870b1e2238a472d4e5d8c5a320a714c06f1c51396e14c8eb49c534b84555c29d1d351c2e3578aab0e1601c492c843107fa1004783840306ba0da477d83c11e2e1ab431086250c4e1624221922b1cb91c2e5558f171c52396c75c86ad0c4a16245558f0f00060a5c77583470e1639a478386f5052a3a82734c3651cbb0f1c1d64e5b8d5a188431280030d6201bc13082650032029c15893129c532aac04f8e5b1dd6397475c80030d5a0d0c555828d06a63b4a385c2d10eae1ef4385828d052a3b4c75092c905da39a46cb8e289cbb000c356834325c23a1c7504e5b9556027c73e8e5c9557000c35986af0d6239d472d80711555396e3568e5b1cda135c0018ee106860d4c1468eca9ceb396c26b865f0cd210d42188e75095539b626b80030d5e1ab43588ea90c42189476b80711cda1004757801b06860ae43228ead0b464c6a76bc0030d5a3b8475a834300de4b841308e9b055e0a3c7654ea980061ab404f84311dc23ad41a192e104c23a6c14782a71d952aae1fe840100362aaa72dc29709ae1abc7178e5b00e210c400d84009557029c1b4842b015a2aaa743ce87052a3ae2743c06f04c20a3c1538ed29cfb4b8414d8ea09ceb4acc7704e6d80de099401386af0862100272dc4d700061acc35786b11c5e01c421883fd0802009c1b4842b0522029c13280ad1d5938be75a806f25c20a6c74d4e299c5e135c7144e559caa0a5c14c8edf0dea3bc272ace4d1d5e3acc37a8e1a9c67386c75782991de1388611f863c865b04840834003865a08ec0014e1b852e4cd26ffc65f0cd212aa6f8d3030ee50cb6001832d014a1ab46f88e3f1bfe3b040d081ab2582396c710862526561bd409080bd0b123b5c76383cd020e49241d74dff800639346f882971d591bd635686f498bf393462f4c0f8242303a6f8c0031c9a02943568dff0c4237c26ffc0031c9a37fc6f84d978242365a6ffc0030d624cac3224df1a582317e99f8bfd85223aba5efced70b423b1a001c0a50d5a2f7c31080030356027462f829b051e0a547578bfd1d81317e05286ad17be188400181ab013a3a3c14b82911d123a345fec2ab04c12f7e00181ab138327040acc29d02b12706754829b1de11c7e15a835a8007000c70d871f053a38ca38fc003013a029438f8e1d1c3609843568621051e0aac710471f80060a5470d41b18c0a4baa001c71f0362000c4e047cd8fce1f3432949c1814a0274356828f052a0a747608eaf1de2270413040038362000c05286ad25860a3c14a829d1cb6395c73692b513830aac310471f853606c237cc1fb051506c60018103065a1abc335865f0cd238ec72a92c303460bcc7478ea103621be4384c6af0d5a2ff4193832f18bd06c60018e5503463a8408192c31d1e) (q (ReplayFast.packedGroup 6 0x3692585c0031b412aae0018da89383000c6df48d780063762424c5fd0d751da602b819f0ed11dc671b805e8ed304ec08b4131833e015c09892bc8ecb14d41ee8ed28eb702ac035808f011a48640f247358c020a1238ac71502e205bc8164715a0a605d484f470b8082015494f47098a821aea0b9c52b08aa13aa0b5c15902d605ca37ac7470ed105ce0b981590d5a0d4c1a181af25921bd413a928b256a099c12880031b5236b49138db11b3a02f401b817100ee056c37987e30e291bd612880031b6a0a546db417382b24bf4001817282b3056437a470584e200dc03b46f58dea090475c88d68deb000c6df82911b750fae01280110741098602c819f05ca045a0acc23b04c2056446b426182b23ae20d8c06f0d624b3c130406980aa01a20b9c2511b490566001815904a2000c14d8db482b309446df400382e6056400186ad25cd05ae1a98d8682b305cc00186af0d5a0d0c1a3834905a2056403692a7258e05ac961816d004602dc1a982650e6a06c20acc17300061ab41a181591c760a3c1a98e3e82e705cc0ac88491c821abc036800302d6030c702811d25f61b9c3f18705016e041a0b9c1730dea393470d417387d605cc71486f582e63ae21f5c173086e0fac953865f0cd22c021f5c159161d06c670e8c0f1cad05ce11d89c102b2000c35986af02e63904772806d258e05ac00b80c30e1205644248e410d5e01b4001816b0186381408e9323086210d47708edf06ca1d920b9c15900061acc35781730e1605cc1f581590eb606c435687710c4106c635681730c420fac0ac80030cd6197c749805b057206c417992a70de91d6e35986af0d6201b403580711bc6109c3ad8e468ee3000c15b8ee882e708ec04f80030d5e1dc40b5802304ca05ca3b8c1590deb0a6c71d43eb82b2000c35986af0dea3904772806d258e05ac00b80c30e1205644248e410d5e01b4001816b0186381408e93230cae10c421a8ee107d63b7a385ce4900da4b1c0b5801701861c2638480a68deb0a5c0ac80030d661abc3858e4d1d6e38f403692c702d6030c37a8ee90e1302b4059819a8deb056471e92a71c3a1abc036800302d6030c700811d005e195c21884350e121bd41f5c3eb0ecb0f1c3a8cbfd00c11c3696586e68e17000c356870d1d26188402d870b18f11c3604f829b0e191bd60ac80030d5e391437a8eb28e1b056400186af1c761bd4744470982b2000c3578e471d6a1bd6976816a8dd71c5c3a945df84a616f20d8c7090e1905660d8828d0362056475b806f25c20a3c74f41b183623b3c0acc1b102b24bac0ac8765138205660ac80030d5a177c1a382e103621bac37a828f1d523a5a37ac4351c411bae76384351d51177e0ac81b10bbe317c0ac85df1616056414885df83623b0476384350dea3ae20acc1b102b21abc333865f0d5a1ac41d385df0c821d449608edb0b821bac5558e8d0b2635b46b447518bbe1d443b2ce4d1c651d462ef89c08dd718b455545df8dd60f1c0d881590d5e1ab435886050ea20c9431086250c8a177c2e18d01242233fa3a8c1b10dd638a43b846eb83621bac7268751258238ca3a8c4370dd60e9c001865f0d5a19a473a81b1267e1bac72687648dd706c4375875095571abc3568d711ade18446b5475193822aac76d46eb83621bac12c8735a6360a5474646eb80061ab43b88343069210c404f83c703622f7c132826103f6099c6f4828f1d3639c401880630dce1bac3f187d30ea21cd473482a50b124cb26f4c1b11d9639e41b2803100c62ff637387e30ea20eaa5efd3191d591dc60d8877111af3a3c1478ec08ee306c475c476583622ff4756475b880e235a0d8c23b00061ab46fd81b11dca06c414d8e9e8eab1d4c37ec7e50ec91b4e03780a687fb01c41fe41b183621bf43698e8f1dbe016c4e080030d5a188438582951d5d1b4e37e89c102b2000c35786ad1d26188402d863b0e160a6c7528e8907be1b4a0b9c29b02e51c2e037826105630ac405346fd83621bf476f843513811bf60d889c1086a0a6c74b41b1874e06c474989c08da70c3461641b183623a3c4e081590d5a10c477083650da639a42c485910c3a18ec77746d38ea61f943b283ed080e0a546f9928b1d5d06c64e08431013e0f1c14b829b1c5e3a241b2928b04c20eac6f482670eb6101c37e8c7e82b31c2c356875502b206c472d92c11d7e18920d8cbdf0ee21abc38586ad00061d542958e6d1dd61acc6f68f0282b31b4c0ac81b11d42056272ac1710fe905660ac86d397be1abc38586ad00061d542958e6d0da6395474f828f1d9d396e7368bdf1dc939563598e931dd637b6246854a97bf1dc43aa8e6d17be37b43698e5525820a4c7604e559cda1d5438586af0d5a000c295877117be37b43698e4d0d663954964854b091a0a647594e558eaa1dc472a8bde9bdb000c35686b10dea18843128edf0b460d0c1a9864497bf000c5ef89c125aa4baa5efc7710eaa39b438586ad0d6237b431086250c8a170c2d08bdf1c430a3c74b4ded8d5e1ab4001852b0d661ac4749805b24b2123474386210a9601ac31d92c91be6109c7778ee1080e0f7c45b47718eaa39b43b88ded1c4238a49608ee49c531ab43588eb09c4337b43b88e6d1c424bac7724e21874e1d5498e4ded8ee21abc38586ad00061d54295852d1cda0f1c6f68e4d1cfa1b4c96082991d5d) (ReplayFast.packedGroup 6 0x4d400e9363104201ac036876903254d8e1908852a08342140bc9040a6c305bc0b89026a0ab05d482a535f809a02429aec111089a4a5423e4207840e082433943ef86ca0ec43aa83ee8da307c4368535b86ca164c1d853598b260eba9abc3fb080213cc96253558a5e14229a9c1a702c54d4634186c2a69f02cc0d080a6a69b02cc0d180a6a69706841ab833ea69317542e88d18a68f172c2e785c71a254d163068d248fd31fa43ea5339a43a1a7a46dc057267115ae2a8856a918b1a0434e48b5918a22d41c288da918b0e1c1c088c4a687101c2029028a6833b942f9533f8c664cf636f87dca6770d941e58750a673016c2545337886a1b2299ac0ab205d4cce1e3932d8e1a0eba995c48d06e61b242d483b8a653135c1f65327891a16da991c04f01f94c7e2d98232a63b385403b5319819e4a5c2908340a62b02e405e901aa627033c94b530b86aa0cfa984c05300514c1e2ad86970ce54af6156860101060a1a83dc42d257941d683c907b091a41d2982c1a7067d1e263c487f10f0e1ecc30485f10c8e1b02981c4c307394a1e19a9286a6031404045819aa5fb482c36052f586322d0a979cb43063e2b1a976cb37063e2aea974c1df09ee152a970ca09063a305a96ec54f0ad14b6e29c92d58f3a1fc2967c4f70d754b1e27b847ca58b115427341018186058a07dc101002203ea960c6090d854af61b783b8a573159c3b687b8874b17dc322439b873600541d252b38cce1aea955c04d08324a9e1b4839ca53f141429c529389e2113c23f52798ef21e942b3864d08cd499633b86baa4c3113c241525b811610aa929c3930905493608892438d3212aa91fc44d090148ce33685810afe014c1b5839ca45f113423f522b872616123b5c7950ed5489e3cc8536a4331a6408884c70949484e2ac8028a40349e43c2505389e6212633b88489e4706ec29d4f1781ea120a788c5590aae00a2787c4b108ce0dec2154f07889e1392781c6191dff151c0ebc1d7038e029a77dc0f108fd3bc634886cc9ddf130c2a14eeb82920652774c2af0c813b963ec87b8881f10f42074ee180d602ac0534edf8a024994053806b032d3b6e27984ea86ff06f41bf807683db0ff4200836903d93b5e1b283cd075a1c3638680629da74bbc924810a9d9f13ec0cd4ecb89de13e40b28011011d0106020808e8a3f147c763c45509c93b060d280c902c53afe30084289d73033c0b14eb7826a045a395c2d302091b5e22a84ef0a1a139210ac0c3033a06040b140e78e061cac36b821501cd3ad60d081ea9d6700c40314eb186a638822d7c5a90b5e19ca757c55f0ce53ab627e8ea98cf21aea752c4ff0d753a860d081e285cf0b7c1738e9f86e60dc43394e9b89f2108274bcdd107393a4e17d833e9d1f063c35d4e8d8a2e150a744c44d08f93a1e30c86c89cfb1a4428b86cc8e4f06b408b42118e4e084273cc5f90d7539d60d792389ce30d7c1d54e6d80a60e72390c1bf00f20dfe97c872085df0bbc1748672842b0dfc10a4e5da60a06fa72dc4fd08fd378e6f186e69caf0d9c1ce4e49804e0e7a723c6750d753916083931502b538e671c86fe9c83099c0484e3f85021aea71ec4fd0d7538ee0ff82269c6f4c0c0314e33886a48926e4c3dd1b9138be33a8306808b01140344e218d8e0d0a70ec6910d91386e0d58e018182045a6fdc435014d37ce36383449bd31e0426c4de3a5be0cb26ecc3670741375695d805e9ba30db41b586729b9b012c140841f0121372631684428eb7050c3ad4dc783420cfa6e1c6910a2e1b226dfc79d0a6d1fae07e87e789fe065a3f2c38108cd1f8e2d2810a8eb701240c5875a8fb71a6417947d3817a042a3e8c04300d1128e25184a48f9f016c94947cb8cea48fa3e3c5c324a51ef600192268f770f7492647b58d5e490a3d8c04f2465098609d82608f4f1f6c3e7479f8fb61ec23b6c7db0f4d1d8e3f3876c8e3b1f9c38e46d78fa61b5a395c7d30e551c0e3e987028da31f8c368474b8fc61d8a39fc74b0e7d1c4e3a587128f3b1e7c3ce47898f3e1e223bfc79f0efd1d863cf87608f671f1c3dd47ad8f8e1eca3b7c7c70edd1d7e3e3875e8f531f1c3d446dd8fd61b723cac7eb0f691e4e3f587ac8e8f1d1c3ca47758e8e1dd2396c7930e591e463de87908e4b1ef439246d58fca1b523a7c7e50e9d1ca63f287288ca71f4432946dd8f96194a005c6dd00151b5e36b800a8dab1b5400546d18da2002a6ddc127005e05bc3b84db783424c2a6dac6ad24c136c6027925a87f301c41fc409180d602422c0c6770b0136b602c921287f701c41fd43ff80e20ffa119c05904650996037826484bf01bc12f426380de098a367c6ad0d9d1b2e35686ca8d931ab436446cd8d5a1b32355c6750d5511fe33c847e89cf1abc27344e98d5e13a2275c6af09d5139635784e48773016c1dc411780ae045a047c06b011d0236035808c812701ac049457f8cee15fa2c3c6770b0d160e33b85828b0b19dc2c244858cf21212240c679090111f633c847c890719e4241416580da05920b1c06d02c505a6036816889db1abc276416b87ce05aa6d4c0032601369609a92dc9b43011c0a64d9d80b248026c3c0031ba935c60018dd09adf000c6e64d6d800637226b5c0031b8d34060018dc298f3000c6dd4c5f800636da607c0031b692ff60018db097bf000c6d64b0f8006)))) (q (q (ReplayFast.packedGroup 6 0x11dc35d4f4390fa015435488a5201636fe1808119002e00347a180fd1b7d3d0e02d80572212440487283cd17f136fe08e81212149229608c80a1012e0c040f5487d899a1fea432c8d5065e22823f8c6c51b7e1fc23fdc3010ff52006266830110021fea42ac00d003217f4300822690034f2c40082fd0d121aa418084cd00b6016402a8017001a21dc42a81bb10c23d0c26280fd114a4f4c43e80dd10ca3d6c36385be9e87016402b8055002e00347b1811b1e9622ae26280fc90ab1aa418093cb1002133402c8055002e003442a8f431156131407e88a5279e4f4e02d8055002e003407e88a501ba3d4c2c88f5c9e871a24354830110aa0bf49e588771002133402d805900aa005c00685bf098a03f445280dd1eb63d2c363887d80ae015400b800d01fa229406e8f4305a63d3a43bc87d037621da9e5c8010142133404b830103d601547ca480186022004450831910b12fe6460880503762282400c017099a003426280fd0142025c34486a9060207ac2568057279621945fc93d30ff7200418c87faa7a70484093907d079a41d25fcc05b00b22fe48a2859122a14f2e02b801b001a4f249e983a127964f5483bc121024e41da9ead13f07b24542432c8ab0632219271ec5f91c794f4e02d80590c2a16fa9e8d0fd079a441a9e7c0dd1e95209e9e48812903b207441353cd89ea1aea452c80b11ca06ec45253cb900a205c4078813244e202a9e4c05b00b24dfe2aa85bca44f4ea491340058dda1d5c1e383ab000a018277fc0cf018a0652722c4ff08f938de2208c0d9c6e1dca604d24507712fee21a83b897f344bc1e3913097ef0da41fc4bf18d261b2a270c4e1252d057626b815c97c7115c1bb867293ff01441cf48b185a20b4c1a38fe2913313cc1f9851e910702f40b7811b1c891f9633f86811b86145c3f28883116231d430d889b11323bfc90348b189f6481a441d39d17b11f9673e8681062e1f9427d89ff0672481a3f2c317062222c418985171b8639f433f86810fca2d549ce833b1812220c30d93c88fcb0c4473e86810fca2fdc19c8ca08fcb1a0473e831127822fe433f86490c8e2f8c3dc877b17e212d43f248b191624e0441a4bf197e20ce464a4bf997f20ce46554be39b86181428b8bfb17c64e749bf8c0ca79313e419f80a7278f07842a353c5832e3b3c0619296a78710c41bb83faa783145c77753bf83ae4eb29dec7b30f0d2f8e5fd8e7d1b8618144578ccd11622f8c30d833d014e333c61185f10be60fa41f3825b19422b4c27c80830c02109a5fdcdc30c0a39f45fd8339196a1b5c9de8cce97f7370c3028bfb0dae30349dec3e70be1217642e93bd1252037452953bd81ae037c4d4485d92aa27c406c8b82904f1fcc40580df0ff5207642e881d01ba209a42ec0d901ae21729ddc7d70f4a159a9dcc615276f1a3c36453b58cfe1a729d9c44d0d3219ca327c64f059d4ec61c293af8aa2159a9d6c4fb0a8d4e7634983390d9949fe22a84e520f612aa39ec3830baa159a325c5d10c961ea42b486470c9e1a7c93f82ce8c971cf43ee82cf0c961a7a3f6c1a10da51e2628287890c9a19242f887ed0d811e26282878927394eae33e869ca75312bc2e993a7870a49e29d2c7c10c694e8e0cb819500920242953c5810afe014c95353a18d3212829cfc6092573154495c85f0a73b141426c539b8c0e154c2f853998c02022c1435397854218ca3e1c76d0f8536d63478db4a72b21cc06f8838a72710ec31853918cda12aa9c6c07100da13d4274504189f241029b1d20b0d854d863bf8466a44717dc35d504b8a02109a428c4ef20951cfe1809367271a1cfc4288313107541062fc938690a30a9c4285039a07e4104186903890a31f84035806f050e0a0c2ff8851062621ba428c20d10a2488c3eb87a5062621ac9b0886290a31a0442852238d3e17442eb88c6a2170884141473fa71a20fc180936710ea1cfc9b188208fc301ac03782af21051cfe9c0910b112608349c880d510a60afc167873f0fc2488c17f87fea72301ac037806d032606641ac938f8d720a1a9c6c31527194e06035806d27014e3618f8852a71713dc261922ea7130cd4908503980d601b481c9040a70f01c40358426a70b15442b4504b80e201b428884e8a07f01bc81f904b02e205d484a504ba07e01ac037902302de412a9c1c09d0d5a0d1c0ac538189f607640cb537f87d217c29bec3e909b14436259885f889211a2414c07100da13c4886480d9052217c3fe80df1019217e06c80d710bd20a63fa881f01ba20a29b3d36711394d962a8825b07d217d23f5c06b003a003c03687eb0325443622784eaa21701ac037806d05060a241ac903d8d72065a81cd03d05a641bc86d81792071420604e801d022e0bfc9b242d782060b5a2cdc59b0ce540f6035806d221642040bc903ca10717ec143503f80d601bc036903f221a05e4841537b8d724dd6037806b26e91b8e16b86e30d3d4de6038806d26ef115429084eca6eb0a9c14353618aa217442b4504180d601b48269040a21f077c9b4504da6c242640ba904ca0834104887537385ae1b8e37187e0a6d3145c2a25365a6d24d9418b831110454dc628284daa6df01c4036936d88aa13aa9b4c01d013a4da408b4851862621429b5c06b00da13ec0e98196a6d301ac036813b026a064a9b3c31310e54d9600e809d022e) (ReplayFast.packedGroup 6 0x6240bc0a300b6015c02a84c7089a40440a99293248d001e00383d307ba016c02b8019a3823d4487b814f005e02e400c913c800f0f7c1ee805b00ae001c88191e72196053c01780b900324522003c8af00b6016402b857b102e053c00390eb225e42ac441c02f017200666ea832c800f15ec2b7867700b6015c00b8019000e440424784870ce6220c87982db0591220e02d80570522094c87740078ac2016c441826711e2016c37386e925be1ca40838001000e02e410990a89107016c44186e711e31ccc97d90a89107016c00c92df020e02e414a82632161205e02d805721fe431c8b180b91027393c399480987a60f7c1ee826f087210fc06d805b1032202435187d70faa1e949058817102623c46c384d3110647026c3c44d09fa494a478d1e7238a0e4c26948e98bb221b634a93c8902f205c9e9881510da181430a881b11ab19f4360486d80b6016434a85c10a9a159a31bc86507a60f7c1ee826f087e036c4368819102e42ec35187d70faa1de490580d500b60164236880b0c6e11e48e191c522e20a6c8d3928111aa206a31bc05b00b245ec46488b5103619ec31b486d80b6006c006814923ce4704441886d0741220e02d805922f600642b0857b22c600c439981f10dd21ca41098267052a098c8c5486d80b601648bd80a1119222d434c829b05fe0d148d7486584de015402d8fff00aa016c02c8faf01420a7414d828f20063f7c7588fd090ab0d5414d8fde8ff7180492d463785361b12137c43f0c6e09bc17f87fb063221b2137c865087e18dc1e283c30872237c1dd83c700b201549e5826f10673ed4129828f1fad09be137805900ae01547b182530e230a3c7b3426f81b6246c35187df0f3a4a14419871100b2015442a812f036609bc7d6884b84a60a3c7e7426f80aa2304980884b04a609347a6826f1e91219606d843f0c6e246c1e283c30d461f7c3ce87d70ef20eec1e3805520264f6c7fa88c11eba220c4328055078a0f1c1e184c72025220e02a83c507860f1c80983bb087210fc06d84d311d204642338883089223c231bc3bb078e0f141e1843901b6028c050805900aa18dc9e790131f723fd45fc8d8709a60464441852b0c7a1b1c14d8fe69b0f01541e283c3078e404c1dd8ff508ea2fe46eb88af0d752fe600d800d0bf217dc1cf4883878a0f1c02a80db0786404c1dd8ff511823d749ed8dd7279e22bc050809711064f5c0a781e509a642ec75248c1829211e4269488389aa02e444181071f121c1c27186fd1b0e401a43bc14f03d51d9e4e686a28eab1d541f6463787760f1c21c80db0146028402a88771fe62fe431b852b00aa01644608fac8c6f01546e08ff3115e113c278863709d61aec051801b100118de26a80551b8201647d684e31fda0d941f6876725e24d6c31b8ff697f301541dd8057078e3dac1e18ff109a648f408c81491f223d4405c81070e0e1bf45fc84d511063e042718fed1b0f0d941f64bf980aa01647d680a3014214ac460c29b1fba0a743638ff6914f028400b922102c921de00d800d10ee179c1d0487790ee0f0c45788a72022232446048d58d8e094c32048c98d2222d2460c679115e028c050852b117b13c435d48af8146028402a86ad0d5e14ac6c348a790ee11d4754487d90fa3cb40ba8f7890fb05e40b78f2a90ef006c00685f90af20e7a432d3cb10ab046c29c48018bf20fea06dc87d0d52036a3fdc8a7087e22ba06dc30110fa12b440080a1012e016c02c80570ff604640f5868d098a0bf443b8f8f11822fe445c85390f321e5c3bc920b10aa21946df8521117a443408e80db21ce437c86e85912665219646a886524ed215608c8bf911822284050809703d6016c02c805700aa21547cd8f8b1f263d842c882d31e8623227c7c0a1012e04640f58017001a4f649eb93db023603f443cc05b00aa3e3a43bc0a1012e04640f5887910ee4f649eb4f8f9eba0f147a94f439e863e3a9edc05b00ae01547bb83c51ed94f6602d805707be0f1c881812122914f5e02d80551f360f147c947fb860a1fea48ac5f912294f562fb857ea7a7153c2b350bb901e4f2c21c85f910113d4602d8f51078e0f4c85d4f5180b601547a983bb1ea1222e42c831311154f462ff9250a79f016c02a91e523d20f7c7ff51e5878e0f1480a519f81ba11b243ec30510fa20048cf8301279d404602d805520220f1c8f253cf8142025c0f5805b00aa006c006868d0d5617ac2f493cb228e3ff41dd8ff122120e828a3c05b00ae0f1c87f8121228d4f2e407843f102d467e182887d0142025c02b8055002e0034402830103d62fe48718f97023a1a3485188b501f921f6182868d10f9442634688b4a1cb016c02c805507860f747d74801860a1a3440086ab00b2094c43e917f1f330a3c8cf487d9f3222d443e4f99901e201445a84af10153d0e6f985be916b016c02b844d094d21f643e84b70966230243ec8e5097a22e242ac0a1012e015408c81bb03d63e62400c80110fa21547a14831a44220c2452cf7102363d5a42ac0a3014214ac35784c5091e19d445286a9060222d427988550d7522d608c805b00b2006c006839d21ca44248a89145227e44c49ea8591117223249e488b4a213046402d805702424f445fc50e580b601547ca900d1ff63fbc1df8bf890ab17e404b86010576016402a885504ad3d0e2628f429eb7)) (q (ReplayFast.packedGroup 6 0x42a602d80550f8e35b41e183bd201a42a47f750ab8fd224fa854d04500aa372c458c54b028622c435d8bf90af2246a822c01b001a11ec7ebc4f907393d262fd86ba9d630cfc7ef4ea98d121aaa6b6c05b00ae19a432f84a691f7015447d8c789237246c88485ec922b006c00686790cee0e82425c84b1fe9240614a8fc09097015442548fb8146016402a801b1d7a05ae0b58d6c91f318dc0a486370b26130c45848e9803600341d085fd0739230689e83c7227d218623c81491161212600d800d074221241ce45bf8cee16562fe92208b2718dc2df80db10c2164c2ca83c70782015c4608149101e43e40908eb08b2b16fc430859511f2036c47e85cf0b2618dc02a88e9118223d2474c0db0b2612b44308637118223a41dd887780aa21da474c0db00aa24022cac59301b618dc46085bf0c6e21842c988e90b2a12b406d805511f624064258ea891f7164c06d86370b7e21844748595095a17842e188fd11f61a8c3ee86df077620dc31a48e98b2a036c47e8055118223a447acff5077640322cac3c7122a0f041e38f488b2721842df88f512020f1c1e683cb0b2a01642c9917e920323d42df80db11fa0154480891b11f2173c8549012920323d443085bf00b201542e190a91f6a164c2cac91b11f1164e06d88fd0b2a164c34e88c90faa4bf448048f590c216fc06d88fd00aa239425a8fd711ea3fc41dd900891eb16fc06d88fd11ca12d402a8fd700b60dec3e388f49faf16fc06d88fd11ca12d443083c1079a239447acfd70d4522be1e391cc90c316fc06d88fd0c6e016c02a904510c2239425a88af11b342ac7fe48af81b6052426948618c6e42c486488610b860f7c48a4861a19218dc85884770cf241142df8861115e437447a9223095a036c47e88fb0d461f7436f90df11f6025c40780a100b6015c1e9843b21ee236409085fd227a10ac0c581e4a1bb12b406d88fd00b6016486e88fb0d461f7436f90df07a647148b890e584a60a3c8ca50df80b601648bc828f0c69437602d90dd238a0f4c8f050dd81b612b447e88af0bc223e433f854f0d3a1f5c3d2873d1cf22362864c5bf01b623f4474805b00aa400402c8faf2177094c859c28f1fa123a62e785d50bae23e447a88e911f542c602d8055216242a47fe50b1a08a016c85490aba3820f4c8ee507589fa3a22822c5bf01b623f431b805b208a42c423c839320ea23d42ea90a92156479a858c0db11fa016c02a88e5096a230483a8ffd20a242ae129828f233942a62df80db11fa18dc260880f10c303c4415832110c1411602d80550036003446c839d073e11e485590a9208a3fea855c01b001a0e7423c839f11b2016c02a8ffd208b411482850a980b6015482287baa0eb016c02c917b21ca45e2828d05107ba0f7c8f35051a3ba0f848f050458b86179c2ee88fb11f210ec33f869f0fba1b7c46486310c1a24027fbc8d9073e10ec7fb46378c6e016c808c0551ea643141ef90cb00b242ac129828f21653fde2f388fa9faf1f5c3bc846c9f3313f443cc44d090518de43c83c7079a435c43c83c70c6d3e3e00d800d0bba0e827a5cde30e6521e602a8f5710f207de02a80591e960a3c1298f4c83eb07dc0fa86dc910b1b743ea45bf80aa14b400385bf1eae14b42df800700b601544428ffa9ef30efc7f7482790321a8494186a30cf620542e185d5104d3d9e02a900c9ea315542c04ea980b201547da88c11f5922d63368661094d22162df88849163005c00680fc8ec31a8c1f287610fbd221600380db0142016402b80551f663dc47549009097612bc47588c9116a1a6445888849d53015400380db11823fbc1df900d10ef20dc1298fd4906f015402c828f1f6516fe00385bf10ee20dc75483c11e93036c4608f429d63016489f917310120d647584f4380b245cc1298eb1851e465a754c05b00b245e41298e27851e466a41bc837079621dc0038dd580b245fc1298f9890e3164c8bf48378b7e036c6ea84bb095e12f4475881901e221c419088369bab001c02d91dc92371a5445a49159236036c46089151b7f0f048e8491b87c20f641e6805b123521de2df800700b621dc48a83e107b2246e8ee80db00b623048df491580b6478243bc00707820f348e883cb01b616fc46083cd000e47d22dfc00710ee16fc1e690d691e31d541d845bf800e016c86245bb8b7e19842dd48df89fa48ba43bc0070c6d219614790ac9013028404b88768c6f0164137d0ad04a60a3c85a418d883e1aea00cc019222605d4828401982f205bc822400790ca0f4c1ef83dd04de10e421f80db00b6015c0038119101200648a388c121ee048489e4019915e036c050809700b6016400d800d03ca07ac0c68355102e006433c86bb0c6e0e7c8b8829b234d205e33b86bb0bfa17dc46f4809800e046443283d307be0f74137843f115e036c050809700b6015c478881703ca245408e8e2721fe440c87b84d308de202248ac26f10ca001c02b83dd11e2205c0508119012e07941e983df087e22bc06d805b1ea243248658e09218e121c2698809901213fc481c5790d7523c6093812120e9205e02d805721be047484e48098cf222bc06d80a1012e006c00681e509fe120c35d839f0c6f17e448a891b120615449dd86a28033016c00d800d09a60e848e0400790ca0f4c1ee826f00b6015c00d800d0c6e202440b80070742) (q (ReplayFast.packedGroup 6 0xeec0038e27037e05b40b781631f01389e05c8e2291fb053c864834d00aa23f47f14dd580aa005c0b6816f26a63e1a47ec34901423a4a47ac81304a623d2441c05900aa389a409c0e5024a164c0a7811911060f1c1e680b922a20934409912c91cb220c09248338d461b8622486e08b27039441983c7079637542c948c982f205bc823487d8f3a14ea419c0e5024a035402a883307860ef47f788e50146028402d805700360034254887d073a4a4c464852a91cb039441983bd078601547f781251fae01546b78dcb1d9521f602d80570952237c28180db11ca12bc25a88fc8fe7035402a887d03261fca419c0e50b26016402a88328e931e743a450bb92060e7a765c6bb01aa38e69c588e8882b105435d46d98db21bda6e6cfd70d75246e00d800d083a3732082c0b9020d039609280e5123638e402d8057020a047476590eea167028404b800d03ca023c2a0818c9d97015c02d8059051e43aa03bc27100ed04160728125123638e402d802f00ae017c37392df1d960a3c87780b90e5604148c84ecb80b638e4017805900ae43ac8b480b900b6016402f86e725be3b2c148916a9d97015c02d805921d6041676582d102093b2e050930a9c9f393c97d4e5d89fe21e271ccecb1cba094c71c4ecb86b2016c1298ecb1e0b3c141e983d923c13c168df83df23893b2e04b801b001a2fe415d86010bfe0e7a72ec05b04a641441ac88090a823c12384c709101138e602d89151e120f64779491b81ca016c48d8e5d22663b2c02d8e389d97094c8a44e5d9236016c02c828f225d38e61ef91449237246c0728125024e016c02b8e39110643f271cc0e5024a049c0178e5d000f14b40034de38172049c6f1491b824a028402d801702da05bc48d81632249246e00b816d0142049407283df02c6246a6f1cde325f5373623a839c923705bc02d80592232449c129828f223520ae003882a84ef385497d40e580b6015409280e51f2609dc296805500b6015c7b680b90236041c39b87231b8a35ac0508097001a06fc0b6817902de3ce47c1808f011a3b2c918427780aa016c02b8f6d024a03947c980b90236041c39b87231ff6001c0df816d02f209dc79c40078a66001a13bc05500b6246c13b8fc29237015402d805911d70a547d74277812e0034046805900b601547d78277216521560bc80788e0300d403c40e580b601540728ffd0e02202402a805b00b221547d7470180b601540728ffd0e0213ec261805500b601647d78dc51ad61aec47490bb11e91c060a7805900b601547d780a1012e21540f140e580aa016c050809700360034072845f095e119425a8feb073a246c38088eb09f207a40f2830311f91c0602a805b00ae3db408f84ad01aa028400b81530e02203c7c184a90a1a0592475c8e911d5246e072845f0036003402d805508ca3fac1ce88e90a0223ae02a805b1235039602a805b00ae3db408f80d511d638e479c8dc51ad6025c00680e5011e023430086bb00b6015420e8ffb079e3faa380c05500b6015c7b6811f095a03547c9815302de1fca072c05500b6015c7b6811f0172041c38387011c723ce425680d502da039401e803b1fd63e8c6e68153101613fc9174dcd812e373402a805b1b8a35ac7474e3980aa016c02b8f6d017244f47c18e39222544f60508017252d23ae256805b00ae4a4c25485030a1a036c472c8e5097623aa889c03502ea03927ebc01b001a13dc7eb472182f21c82884c66d0905246e6e2891aa2073e6426950c980b601547c8cf911f2a0eec7c948f580b6015447a8feb1ff60f4480048f59ef223d2137cfcf07763f52092c26f024a016c02a90c910963fac7fd83d121764002425c05522063de44255103877e0eec02a900d04a60a3c7ea51018a06151a87fc3d11ff543ce02d80590d2a16f2872c05700aa3dac86fc3bb1ee13de61e28f789bff140c02d80571bfd437699e8630a19309bc092805b00b20154822cfaf1c4f3eb41dd8fb284df016c02c826f208a0f4c71391789cbb397402f4e27a08a0f641e9826f00b6478482283d304de094c02d8e2680f709c403d504584de049402d805922e246fc1ef90e52389371e1aa8dc6a0231f7435148618e8e1c3a137c86104dd3d0e09088190536411440d4861878e0f040928f4284df0f341e383c1024a47420fbc47520d10496092886103ee404402c90c9079a09bc86b50c980aa3d5a0fbd011078e0f1402a81f71eb942c65fc86baa023016c8088861024942a602d80570cda19842555069922a1aea46dc6710cca12aa370c6e108cd0496092850311b5411614e929c9e0b016c02a891b9ad61aea47cd2c302b122c69878c788fef4cf449f4637878e434a2c9c05b00aa050c3e38593078640320a1c3cb0285164e02d80550f8e404a0a1c3c7079a47d2092c6370b2623e44588125078e0f041e58143208a47320a1c8b1024a23e41e583cd07820f1c00191f51e26473435d8bf90af2246c47441258c6e164c47c88b10006016c02b801b001a414478283d707ba46fc87e8f01208a0934092854b22c2050c35d82530af2466c1cf8601083e1fdc13890689e0b016c828800323ba3c141e990b1238135b634c935c916323e42c9863700b601546b687c721523ff47fd9001079e3fac02a805b208a371445850a980b601543e38d6d2152373c804901307763fc4858d0451161) (ReplayFast.packedGroup 6 0x40ea003c1b303ea036c072812501aa015c02a801b001a001c79481790a7e06f47b8839d105611d40cd453f824a036c02b8055000e3ca40bc81b303ea0354283882b1ee1141e280819a800f015406d805703ea03940de8f71000e141c9ed801b001a3fda283c05501b6015c6d180e5037a246c587818c80ef05e403b43a980ae245471241f581b6039409280d5037a38e402b80db00aa2c3c07281bd122a37320dec05721ca0f041e390f881b7039402d859301b60ea41e083c7037a07d4460853f0a0e473a0fac579075106f62c980e507520f041e383cd01b647443548125023a06f425688270fbe1e7447281f48dc313f424145078a5a04941d4811d01ca0f341e081bd0b2612b405c80d5020e4e2c38784c910161d1c40c88330a0d1a9e1dd900a8753039406d884b110506fe2fe867709f2494206dc1bd0b2612b4092837b037e036c2e186a90752046c40c86a70ec11b6605c8e4e8d4f0ea42bccde302490ea61d4859301b61aa40df81bd095a04942bc811d1f1e1b940fa879b104d15e606d81bf10ed0ea61d4859301b61aa448a81bd0d4e134c23a86bb17f215e42f646a7824a03549c58fd710910ec6224846683eb12b429d880e81b706fc2c980e5024a1b8406d811d07523d9c0fa84c5076211d448a805900aa3ecc2c8890f0bae42c448543b1823a07d405c80d500aa162435386d91f2a40141b2938b00b201547d9880906aa0ec47f1875705a61f8a353c11d03ea11d41d4906883eb0ea448a801b001a0e841ce88e910da07d21d4c05511f22f7a0fac05900aa3d9c0fa85911f6507d647380d91061036e2c981f5098a164c0fa86a70dc206fc1bd81bd095a016c02b880b0992203c06d85030956111c23387790f3214ea0fac1bd0dc206fc1bd8593095a049405c80e50036003440c86f70742134c38486a10fba1f543af8721279220541d485cf07ca00bc08387070daa016c02c8057230245440fa853f088e12aa390c1bd0dee164c48a84d311d23f5c380c65f0d751bde0de86e1037e164c25686f7101e209c43e87de8dc31b84092811b0b2612b40de8701104e1f7c3ce87dd0ebe206429684d308de06fc1bd805b00b2015c29b8503215212ac8798691102a173c1f28f4323011c06370852d024a046c0d98915037a164c02d80570036003435380db0a0637fc26284ab073a23a422a88a70d76246c47287f28dc3049408d81bd0b26203c2648125023606f4407837b0b2612b405c801b001a206437b83a11016041c38787470e121c0435086e10a0d1c2633d867f27922052380c1bd0b26049408d88190dee202c1bd84ad0d421f5c3ea877924161c0440d86c5053e1b02380c05b00ae1a4428b84ab088e119a37bc1250dcb03549c541f78dca1b020dfc1bd0b26049400d800d03ee046c003880f037e4c0a20ac0350e4106fe0de812503ee046c00380b9082a0e4c08387370e4606fc0b6881c882b04940fb811b037a001c40780d5003600349c583a083ef03941e283c7037a164c02a81f7082a1bdc9eb825311f91bde48a80a1012e015400d800d11f220240f286f7073a0e7c23a86bb0af217fc0488f3e8def0d6447c891500b2015428086bb083e1caa20ac1f701ca0f141e38915037a164c02a8fd7082a23e437b87011e7e42cc20f81d90e111c0648a805900aa1c0420f82530e551c0647c86ba8def164c7eb80e5078a0f1c48a81bd00aa006c006839f0e021bdc79f470191f2025c00690b3012207642ff87088def006c006839f11f2245448144159fae0f1c48a8055003600345ef93d7217601541e38f2d083e24547eb805517be1aea0fbc0e5037a164c09280d5006a10540fb938b08ea0f1c48a80a1012e016402a801b001a1c0447c880903ca0d640b686bb17f220dc1cf840300f21bdc97888130d5217b42c483b106ca3ec41478fd290270f141e3805900aa204a41bc3c5078e016402a857910273ee41478fd88e0301541e393d704a63e341e388f483ef1b6400d80a31d7a164c07281bd03ee105236cc0a30036105c1fd4415922a0f1c474801b014601cc36c8ebd001a10541ce46d991d2006c006839d0142025c36c92370a02134c0f286a927ad1b6600d800d073a23a421341bd81ca04942c98813037a1b641e2814f00b201543808f8b1f72001c41b82531f5120de02a8059029e3e2c08c80b9002e041c39b82910e463eac0df816d02de4d4c7bd470181ca04942c98813037a1b640a7811901721c0400381070e6e1c8c0e0470180aa4f5c129828f1f1907060e0831d037d1b6608c80b900b201548028fb306ca20dc7ea81070e1e4b641d8859104a640320dec1bd0b26006c00686d9098e0e7236cc593037a204c0a78119024a02e402a840308321c046ea8e230db23e52711c125006a204c2c9814f0232094c9eb80070e41375640980e500aa3cf41e282531e7d1c062c98813029e015438088fd9f1a23d602a8059051e3e2a380c1bd0832100c409805900aa1c04395cf31051e3cd20b2c4e302c91c0608c812501721b660bc86d90e0109be32d8655095506f607288130b26053c8648119024a02e413781bd000e388c0e041bd9106053c86481190172028402a801711ea1cac39b8723037a05b40b781631f0d23d602a814f219204647f180b91c4637540de426f80aa204c47a80e504de164c0a790c902320494050801711fa))))) (q (q (q (ReplayFast.packedGroup 6 0xc7c4ef53f98bce18f29fac31d27e92b4618f8ad0a7ef198c27353f586462a3a9f9c39d0b094fc6025808ea7df08c42de53ed85564f3a9f5c31913dd4fa61908b4ca7cf17545a253e58efe11b29f1c4a1095604442694f1da4f23c729f0c3770abd4f7e5c5832114b1289618c8a24a7bb15542ec8580a7b727a418e8b46a7b30aac322513da27a2efa216c36f085a0fea9ebc4310c494f3e110828498e731cc83453cb8d5a1a4433953c9837206d44db53c58d2a17029ddc2a704ae0bfc03453b3862e279a897c5d10baa2da25f0cb9517c22d9a893d12f224d4d762e885d51475399e7338a22a6b74d6c68184c1136d4d6e25d84bf131d1e6e29c879b0d394d460a1890fa6a2243a78bc4fd072a3c5a9a9c7b90eda4eba9a8c3190626304a9a4c3131869234600388d09143001c450534780460992995c1d912054c9e1898c62984b0c4c612531d804a005407e531986222cd2985c44901163c3e2588f0f0d454c0e1888b3aa5fb2cdc828c3111699411e823831320a14bee18c831318354b8618c92c29ac318446b052c38626306294ec023252d4a2618c8cc6a50f0afc167528589621a743eb8f0f0f4a19342b4925b841a3f4a929c4570051491e18c8ca6961b0374586523d85560a2a90fc685065e1b0a906c1c3014d3c3e28087d70ef23c3a8d7c37b0ff5467627c8e46a3230c5c4f6518b8d2a1282006c5530cfe00328bfc46b22f71dfc3d54209841207ec2c048158cfe20549cd4f7193e60c745a847ef9ee21fba8b5c5cb276945a625884b51a11458e3368661094145862eb869ca28f18342e5929ca27b0cbc5925133974214143a18b668ca31944234512f86420c64515512793f20c745ab51258642295a88dc7d70d3d44663eb86a2a1e32f8c2004f8ba1e23e2a887c459018212aa765c5db0aaa443a71cc5e91d95289e5138e38a22b1edc3e0c7c10c613a4e1538e92a1e71a0c30686c09aab43cc6aa5113870a2d9a887c68b0b6d4416128828a9997333c3068ccaa1e718346a650f186420c6451650ef8c12184468c4d4f8c1218446a750ed8c1218445da46e588b219ca086c4ab09420434269414382861b92875c325215543a622c81132485439693c87d6a193014c1d0424f849e191285dc4310c8142ce944846c984b0c6461250b1896211b2834ccc316a525ce06e8972a0ab0ab414550518632305a823cb3306222d2281dc53b0f361a8a6a9c6071aa53fde3f486a09faf284c48d4fd3854e0a2a37bc6f71a3d3ece9058f609f5317742c04f8f8c124a727c6c9f7063a2d527c5c9fb063a2d627bcc2250b093dc63ec893e9ecf19f4166921e9ec71e9c3dc4f618c1a4d427a1c19d014d3cfe1cb842a9e7b0c845064f2d81ba037c4934f1d8fae4eaa765c2210b0d3af625784b11a293ade3eb869c9d270884145491594062452733c1b71301393e18b89e49c832d3c18e89f09173001c45c4e3993ea0c745a94e27967e0c5c4fb4e238132099401181629bff1a243664921862624826f9c21f051537366e68de3864237561898a0c9b9b2cdc18b89ee9b0727ac6b6c313064228225f8cbf10a5e14d473349eb93d60c5c5994a1386420c4c5094a0386320c841898a02944f0c641908a269a3b19f43408b2a922b24545fcc31d0622278a5f8ce650a663c7242cc00710b1287e25784b116d5246e59e8919862e27d248ac9e5062e2cb2487cb4506222cba485c9e7062e2cba481c4fb278923f6249932a91f71a14943487788624d5a00dc5c70035205e43b881691eb131c6b648e9835e4c6203dc03700f5239e1e68f788f1318243c448e58cf24eca464c5c72691229e265910e824b06a40924165835205923fdc5010ff522160d5891891070cbc93b487d835e37ca3dac0030f6921de02a88fb00b20a3c60744e183521382436c5e1077121561fe83fb089e0da4241484b864a4cba424c43d0a6d20de153835a906707649d64831854e4cba415c5db264e1aaa413c33917e1207634886ca9037030400880250742206646f839e902b3b9435048138cde16f2407c635267a1a8a405c4310c3d202621b81af0d8e14aa3f9c69108aa148425047e38a424b123e3c3130622252a3ddd2e106220c5c50f456b870e15aa3b0c32106462a8a395c0df129a12d44ae4729924a248c25a892e8e47232482a91148e43174c2e685d71b051c461e38f048e131bdc68e86071a451bde30686091a2d050e0a187c68dcb050c80687bb2025164e5b18ceb01be28da0a1c14320a115e62e2853f8ba6174468d44e39a2a4d1c687418d805a0632270c0d109c1010605480408753113c27343618352040213bc55d005107e633e920d0d8107d61b0840507d906f62d08bfa831b4c7402f4125885e138c29540e781924c32072c4fb1e91036e06082df1d6d01de0fc8232807b00f4073401b8cfe153c9dd869e801b221434f400780ae039406d8007001a0f2c1e39104801b015c02a8f7307863dc2003c05700aa036c072805903ea001c0068f631ec220241ac8710801b0f341e3805700b243b48838253051e43c2003c05701b603940928007005e0f1c093800d0806006c81d827710a9006e006801b123606f200dc3c10752015c02a8b0f031a06f2006c127079a0f1c0178057012e016400d800d037a43b4883839f0ac215ec12990e921e207c439986e925f21ca403b82131c82) (ReplayFast.packedGroup 6 0x350a613cc2706262d62aa3c69908b20b1c33955438d86550c360554589fe480c01480ed08fd351628187ee9a1b34346a247db901214ac0d687daaa87487c1958bd10a0a2f3aaa0c08b2095493692684d2aa7f12c45e6553d994a325c65684af197d329665284b509623232686c4b509623432a9dc1d30a9125e61938978aa730b243394bdd982e0cd45ee5537822a490aa9ac0c5018e19caa99c09b014a07aaa98c4ff08fe053c0cd520d839e4832a97c1a1068554b60d181949d7f140475f552ba52e064aa94c4f509c953066098c19182a530460b552783d6064a5a6cb4d168a2d2c5a38b492a4b1414a60552380fe065aa90c1d7014e01fc481551f88ba139aa8ec519022a12aaa8dcb15066a2cb2a8ccb7b08722da2a8bc22105111fbe3f788d4aa2b13ec35d55138c12498a1f8c3f1246d544621383f183da0fc4920550f863e2da2a86c951135b13045ae4939935a12d425c8938935b2b6c260893a932726b425a84b9132526b667784c1135953de00e94f6a1f31a542dc50f7a1f23dac1e390f6aa17129c39384a0aa13154439e4c118cfa1a0460855078b8e17445da550584b20f9c2fa550381320d12a75d4eb178154062a885f0a9ff17246c854fd98161a72a3bc68126711e86a3b87a0a9f7182499f93aaa9e30e1ca7854f98a2e4ee2a7bc00f01fa51aaa7ac5eb0d5553ce588820f17811f063d287c0a9e30e146714f0389f63c0c36453bd89fe11fa90ad3bd242953be25f894ca9db182421f85d324c553ae2e98b6aa9d31a5433982778ab609daa56c55d295951561bd9454a9cf0e3424154e58c0a1b227fbc67d1fed1b463688568a9c717e421554e188ae156ca174cc796060c6c66350118baa32323a5c6150c791bce3a586f28da31ea480842118da207c410854df8a4e1b229a9d353280d4d8e9b186a2a9bb1a749b1d21d270945ee1c1801a8ad745ec2b54de99bd21e8a3dfd3630f7d536e0438506a44f12bc91352db898a48ba362d2db0d89536601194d6960f0c7c5835477863251da3d0c7a116a950f618c8bb0a80f15442f947a1863e2b4a389c7130f41489e21f9226a80b4ef42f84dfb80b637ea9fad3f5280d4ff61f4840c959f2b3c18c9404959f2b3c5a74ad195a24ff2a03d43d16894fd618c940695972b2c18f8b46a3930e1c9fa5065870247348e4840720c9535e0ca819729ab012407e520fa41e1a82a69c4bd19e553461f3939aa99f12dc5b0482b8aaa20aaa66c6050a064ffaa65c42f07f9532699e93aaa98f115c33954c58c12514aa61c3e706f61082a60c381087212bca5fd27507611f263ce87c8a97b5284a5dc04d033152e6304921ea96f0fa49cd54b5854618ca775c14f1dd552ce21d8d06a963182434286c0a95f10bc1fd544fa89e4cf48b5510d81ba4432a56c22f0b7952ae2aa8582a95317dc9ee54a78bee161aa52c44907d212bc1c0843908ce10343b7877ca9470e041d8525fa4be1a82a50c195033202ac048549f82221f6aa4ec43d2937182431854998026009c1ce5497808e095a9b8c44926e152562f382230b0d5236a469488a83f12c425a84b913194d069a0869e95ab2b54a0f5493995a0c645c54f3f8a0217f40438f3ea9231a14361548f8aa618442f9548d896612dc6854d459a8a12ec67a548b8c124842652d48b1949287e50f8b6b174a12bc5c54a1fa91a287c25d8b5ca91b2d8425a8b80a91712ec6445489937622864cb84af1361216642c83191141302e33e86810cfe302aa43c55904361612a42c4bb1299520e21e843f16b552062608b60a8ff154c30385f2a8fb175c2e68bb6a8f718842db545189fe5142a3cc43b21b942a6050852b215151de550831b16a951d6122835aa8e706840ca54718bae2d92a37cbbb0bae2d9aa36c44d279546f604a809d03d61faa89cd1bd236e14d489c51bd8a6214bc89a5137a26e46d429991bca8d701b40358198a8d31564105546783d6065aa32c195033202ac0f554638bd23aa21bcc3790051488e33b9222a8c30fa43c4545f8bae1a8aa2ec43d0872347aa2dd0dd275550960789424a8b31a5c11885550bba16e2a2bc5590aaa3022a2ac44708f9514e99f893ea8a31134262847ca89f18342e58630a89b10fc2eb90dd127d13760aa84dca8971124787544986d20ffaa23c117095551168e791df0782402a568c31915a1507ea0f8b56a8871a5c2ae8672a883061c241543f887214daa1ec31f15913a262568e88a8770f6c1ea83c9237d50e64e686a0a86f1d844fc5435a43a1a72a19c55904361602a18c5f70aaa17642bf542f8d2a19caa16c4f1089e50ae029804f090550a62fc9402a84f17843214ee98bf63ba299cd339275d50263028dc2a7fb502454f53f5a75e4d869b087aa93b34fd418c832113b14fd69fa93fca84b07440cd4ad586322b52a11c369219150861c3927895ab0c7c56a541f86362a8aa0ed41d15af0c6418f8ad6a83b2a9418d8b58a8370c6465f541989f2150a9f2d3e50f55505e15f86870db9505615b8644a82719fc59152138b0e16041cb9212a823179c322540f899a1f2aa06c45527414fbe2aa869727dd248e06e8922a8170c644f84acf863e2b3aa04c31b16a5501e18d8a90a80b0c6c54d5403856a1902a00c2b7014d4ec62ea93b0a5cb4b9455253ff8d121b224ecc31f13b14ff64ea831b13c94fee302864093bf)) (q (ReplayFast.packedGroup 6 0x1caa196c68b1055002621286b9084500160908005078e1694196800900021d42aadc2ad014d41562779054aa63132435555298bc61aaaa33cbd706262c929eec4cb26d14f5e028839ca78314742a3536f83c245629a8c619014d49de1f984e4a2b30cec05350558a22151a468c4f7278122e6312863c8fd31fa49d548598a0a49da40bc07f20a92016026805103251f3e04d86208853029431041c780da01aca3340978146140420185e70c4e071c40b8096838f17dc31e943127ae108204bc5f70bce028c28080972082191415b863d25660e5ca19838f0052071c2148515086a43a418341c78bee179c32282b70996150c2a581c7247510a60eb954b014d025e05183970a0217dc2f394332566025c1c991590afe19b424180ed021a2164014410d80d601c42144097a6a2028c959839709a6043400b805500ae025c05080fd03d622e44688007283e2012086d35101464acc1cb85010bee179ca1987cf286215fc2ab93dd26de0432a60c06d00e213aa9b7c4d326de22d4a608028821b17dc05185010f9e50c42f383970afe155c9ee810d248210829eed07b08411f3e9a880a325660e5c2fb85e728660e3c3e785550cc219b49ee84d3060e466e08984a72ada12923e7c5f70bce50cc051839725664d441c793dd09a619dc3e786952982116400e84a5233605643399549060d549e11b82f28f9f17dc2f3943301460e5c9599351071e4f7426987cf2983044c18347cf88b2007433b83072a921a643e7955aa92b5524aad53dd8052560c9afc06d00d6025404e952691230c3426b8890a6a3028c2fb92b30cee0bec28083412593056435d43978bee0e5ca4a52b38bce4a3e2fb928e814717dc2f393d9014545662ab83910afd230e27a91589023161c2c085570739082e18c88b2814717dc2f380a30c8903be07784bb097e201a077c8110982230a051c5f7014609149ee40a3856e17dc2f3820b26be03bc27f80a30cee5454aba8b4da5920562105c2450b0d028e5a692b5056e0ad407785e707220e6405183b9256603c423c806926a1028e1cc8391056a027c05180a52a920d0c10580a307220e6404f9549248a1a64089941184760bca959c399056e0ad427f82fb2565082e2ac821b045a082a5a6c24516994f8e45685cf11454ace04894a1033606740f54b4d856e0ad407785e70bee161c2c0935f0cda0c1c078953081df17dca0885f701de52542f382b50afe155c33394870cee5454ac78859169a13d4a6040ef8bce17dc0778644a54f16c43394ecf83b23b3a2bbc44908d503be07785e70bee19dc9598577048e08d4953816b2a2925861958960a56703bc2f385f70cee16043339514a1c717dca0840ef8bee504407785f70bce48cc15a82b721c6088c2bb958f073a4a9c0108859169a4566a9484eb0a3e06a40534b4da83a2b545a6831b22b1438e07785f70bce2f7633b92b30b0103be2fb85e70c8a03bc2fb85e724662f741118577046a0e741b390e3249b1a5c2de50e3a1c64f8a5eec0ef0bee179c94786b3246619dc9ee85810cde19842ab8e9721c6011c9fc8bfb249a4d42077c5f70bce19142fb85e7251e13d4359867701de563ca0e8bdd0c0a18f25eed25d073a009c1648e970cf60dec56a8bdd24f903be15b935f0bee179c94784f5002a088c02393dd060e4fe45fd8625014a03bc0a79350a7f317dc9fc558f943e563618c953cab17113c2299296ab1313fca3580f12379561e2ac821d0b0108261048264ab0b067494b53238336065c0619322ab07014407e54c1a6de55a401450e38c7a10dc3124c198ab2438a5a6cb4d0626306c60c85052981531e34c94c6aa9f553c320558184ca0a22abfc311151955f628692c4a62f4c5c63c5159a4fa1f54905915906560c4c9408a990a0a2a5a8acc31915191b9634a86e4a2ab0684aae81eaa0b7416c8ac826b22a9438e2fb90e2a53b4a741315467812a0274a33555f80e2557a086c66d0cc215649d084ab21020432abdcc79262e0562abcc3271655547e0b0951ea74349349d0552b864a4842077c01101de54aaabbc1a50192045a83cc1a7252d201683c8804aaeb065c0cd931102b1557e1b48028a7e74fcc61784b518994fce258955ea2830ffc2ab83690b092aee18f83131575448618a83131549438e009802727e541e67b990a31eb2048483c4f97855e0a2a7b9cf971ee6049c8714f97823604747cb4dbba2823fc48608dbb224155ce157957184ca0a123e7c7cf094d4afe01192bf02b155be1ba83f8aadb10cc1dc50a9895a12a2086c6610cda0434854519b835e0d0a8cbcfd5232e0f048cd50a9a48a42a4014556989ea11740b095692ad752bc275556989ea54a427383fb02c24912ab3c15f09cd42ee85d83fcaacb2f9c5f584b117e54dce33e937324f9558e34b95490ce555861b38c08aabf12ec6154cad995a0cac62a555d81320d0a8f4d1e923ca47e2aadc6990dc9556656f84b115b555261629548aaaf0b7c339555595d22bf42578af4aaa702941dc5551892e122c339554f81361892aa6c4552a51552e28c8546a7c71a641ce836727c555261638028aa8718fc948d29102b154b6a968989097e33a2a96c4b909622632907c67d241d2f763eb87d50ef2482caa186c3169a2f7418983b1183107de33e81f6a9a719242335465aa5a5192a46c4390a755226a46948929a6) (q (ReplayFast.packedGroup 6 0x19437392cb1a12568c29a8f009a133c3429ac5351c6d223e02686770cf2397c6d5802f00ca1b9c96595a3111e34247304d598a6214d478a4d0988320e8a447c35d075521b62038e368a5f0bfc297810f1a1212b46ac805710da223c0538ef98d6e072c28c8544911f1adc28a854290db12b433b867900da01bc007802110da0e8477e8e4b1d763bb4232830d111d390e33a867919e62dac06f8a3c9ab30bec256852f067e1adc0e581af0a89351e2938e8690db195432d8021013e21b4253811121013426256852f0d6e5802297c6750cf2287c17f958c821f14bc08786750cf2287c18993f291771ad431e80570caa196c91d80a7086a1282297cd091a8e14bc25685c30cf2390c23288bb1ab1390e02b85c30d6e150c2a58d590a2a14642868ee103a601b401088bf104a581c72181571119351e087852f095a170c33c96091a8e54b46acc0570d6e1ad42a1854b0c8a14549a64d478cee19e425a9614821f14bc2e1810f1a130f241ed83e107aa19dc33c8ef51b963c04542c0471bb1265e33b86791bb1043e9ca80d50cea19e46798b6b01be037451e8997021e1ad4a0a410f895a015c32a86b50cb6043c2c984a1086a18f22c9c0a50d6a48ea087c4ad00ae356425680570caa196c252810f014d14be25680570b86035433b86550cea196cb088593272a34242328a851a4a2dac68a857901be28f46a38d0b241a3be428185310a5e129409d8e62a41b1adc33b86750cf2026404d81cf2c060bfc0cd953d00fe0204aaa839b05463b0a77cc4ad0d6e19dc32a86790cb6483425084a51df20ed41d0804d0276066a906c4ad00ae196432a8d59076e10dc2db4d59a41a029c0d4909c9a8f1adcb0b4a858b263424b0884ad0d6e19dc33a84af150a2ebc6bc80df2c2e29d2542cd090d6e19d42e98bc11afa037cb0b8a849a1319dc33a86791ab1164e33b86790b26584c2ea85d71a8d164eb0884ad0d6e19dc33c84b50962342468196170b25342635b912f0ba2037c51d8d092c2f074c2a556118cee5844b0b84b5097226542e8898eac2f19dc33c96132c2b13042ea89a8ac2719dc33c8ceb0ba233c2b08c6770cea19e4b0896131ab335246ac85d319e5584e06e960eac2319dc33a89c513a2174c4cb560f8cea257425b8b6a9387172c4e1560d8cea19e45c589b101ae2962b05ca5901ba27e2b04c0d50d6e19e4a35880c9aa335246ac85c51aa12ffe5ff8d7aa72b035435b86750cf251ac9ca88ec80af195432d805700b6129ab03c6b70cee19e435a800f00e2109c1d15605abce18f2b01c6b7241a029c056819aac0307742a555ff8d2e0bcaafecbfb09554d062a986070b964d02ad7c6072b5e4e6a752c2a12b29137e33c8ea486eb0dd426f8400abf754d4014436186c21392afcd1d12bef1aa48e655f5a4f23adaaf9c3e907fe471a724c0131c9157c64a9896f862625baaf7c5ff05154ffe11085ff0b010cb619693feabdb13f41c9847ca92b525401455eb8c2a1764af4c5f70c79579e21b934cabcb1a4429486cc9e3b0e042ea8f1caadf1154ab755e3889a1a6408884a6917b19e435788bc91ab141446a4dd589fe375290cc44d243137a62248551070e159c1f48de8abc34ec425a9434abbf4e2c27b84c3295b014423e52638c1217ca8edc4370c4145f631d880aa2ef17f42c3511189fe120a851c5c50c1a1a0c931509d8d6e065284dc695295a56e4014504f8c3a187c21b86cc9c6b45643664de58706159a6f0c4cf0d5505e60bc91770b1a45f20bcc5910b1e476a0bac1751c6a05e46f0417582ea05bc6f25043a08605d40b7904ea087410c0bc9110a1134224815508da06242340b890a2a10f421c0b8909aa11342740b89088a11f429c81a8171211d445e0bc8175222d5666acc8634abbb241c427820f10e51bee39686faabb719e496755d9804603daaebc021073d056e05e815aabab3ffc26b8ff8aba7435c1e390caaba3058cae5c0112b95573e55095cd86262b0a837d06f02423d12ae5c025073d572601380250592374289cc0af033e07aa89bd139226d4956021925494db010c07e4a2d815e07aa498c931198226140db8a2c926324c453681b5137924c60dd81b9126152be1b494ae9f5315547d455c78bf60a12ae2c4ef0a22139aae1c4f10fc557061908a92ab7f076418355bd86262ad2addc0d908d956e62ad83b50b791b0633f86110d8156de33684e709d60ddca57493dab6e24f4258893a95fb2bd457e84b3128556de25f84b915e156d630685cb27111f0e31887c30acd2ffe630833517fd56ce1188346ab63182499c95012b5f10143184dd5a40611f24f7cdd513dd56b622c84a6ab2b15443d487b32b2a15a2a95c6092a560d6c1509452ab570abc1ad5115a22a17c2ad4c5212a99416e12c826d20b5569e18c8a1eab4b1e943bc856d059a11aaad1c3650755059605d815a819303240b243a989e20ea2ad0c22704ad567eacf82f29df713fc77d559f864a3fdaacec7df22d5273625d89cd250550e62589438ab37115429084aaa72f1b7c9cb5599a67a1a7aacbc11d02363e6aacad407041a096414255938bf60abc31f5591811e0a2aac3c5ff22121612abec20704c954c608d8104aa3f1a34a984ebf81163afa915c6ad244538e62ff8e3897f317f4915482b86322fe23a8c4ef2af91cae27a951e884b17fcac3442381b2) (ReplayFast.packedGroup 6 0x56404e800f00da05cc29584f310520e8c7f188e7080e22da0aec0bd09ae4bbc1f787530e2e09740ae486f91661fe618c88728417048c3fc886f10f6082c6b5c2f50e7d21ee7308db505fa01bc43d823b1ad63ac47df829b1f4d3ac675882951f553ac6036830d05363dea6b5c8951136174c446487b9ad621ec14b8fcc90f73ac4467888d10f6228c31783271fc53ac61e282911fc535ae0378fbf05223ef2437cdb510c621bc2e9885a8ff31fe46b58e6185f21cfa375c06f00da3df47e392ef0dd605726b5c09d05fa0cfa3fcc5c3120e245c3fc861511d724742e988d28ff301ac03785bb046e08ec141884f0ff223ac2f788ef9e663e7c1388fbc91d73d047ed82711f491fe6038806b00de3cec82d8fc48f8b23b448380710042003c47183a3070e0fa47f6412380e201bc03685c31ff23f0c7c187c50246241c4778e61122e17bc3fc90030d8e5754479882909e623ac47648ef9d6235ac47786c71cc135ae7588f79298223cc0368f8300de3f0c6b5889d1e123ebe1868fde9ef30274331866d11de16f473086c725cd3c5604e92e69e13027444e834302ae4e0441c4eb180da3e0c0388eb09cc301b47c1806f1f863f7c186889c91df01bc7e180711ff2400c2f7891691d7238c7848f148ff301bc7e180711ff217bc8018907013e35ac310904111c63c2446983831fd5048e0378fc300d60c0418288eb047608dc0918fd105063e8c13487f891d701bc4758fc28247027400e82fd060a045c7b6806f1f86025403585c3047608dc7e882831f4609a442285651fd6547c09181eb1f251f1604e8095004200740078e611ece3de488488ef0b920c0418282fd022e3db440381231f2607ac820839e82470074007811b02463d4c3e28ffc91df01b47c1809d00e2007400f8301060a0bf408b823310fe3db47d782d30b1e3f7c801834526f221f4aea88eea213442446385c5119d44262e485cd12093de6038806b1e723fe47f58409001223742e488b69ecf241c2e488d29e13008400788e307460fa441488f29ad7241c6b5809f013a01c4010800f00da3c240b9852b09e620a447183a311da3c561c38fea9e1301b47c180712baa23cc76cc45509d93ac627495d511e5398e801858f1f5d3986488809d003a007c17e823311023ebc1808305022e3db41698eb09c8f17f49094e43804e00941644e158bfa15fa6fcc231055617ec2f0825705f637d6385828a9b9317ec7234d5d89fa0e4c8848bf89ab350d49d74d438baa5782674c08b0c020abc9cc81b1244132b6215842706f60f9c9cf46f9811618040b0815f005232b437c9398995b1804aad83f3084d31fe1f9850f09c92fc62ff9264960317fc1cc8f78935b0a24056808e92fb148470e493b870e4eba231cdd708c63c62450ce1518fd1196057804488c70f1c7844423aa0e2ea42e58bac8457149c087cb010d9103260f8822a80f71e942b640578cee015c064807b1276037445084b5131e01ec02b80c91276037445084b5021e12b433c952d08462662087c07b021e015c064846508c624ec06e88a10cfa569488d48a18cea19e44508675095a26ec49d86750d6e152c0ec8319130524eeb078535896a12e44a6407b80ae19d433c807b12a226b45c5407b80f6015c33a86790a6a26c425d89888a6b19d403d8679097a12fc679407b80f619e402b86751a86269c260952c80f7032402b84ad01aa108c03d8679063e24ec29a8ecf111f0c644be45358cf2262433b89a90e16022c4cd839b070610546e0407b8192015c08780d50cea19e408f81290256223c6ae807b0e16368c29a82f505c632b46de488f8256047c0648057021e035433c84c119ea01ec33c867719d60c7c56d870b0116375c1cd824d1b8236bc2b18f6680f71adc0cc807b1bae368c12180e70dd336cc14d8dbc8a6b19d4adf8daa88471adc746424983b21512064c0570cf219d406482490846037c394452fa56e159a211c2490cea108c48f42498cea12e406e80d913f1032602b86792c1a0324190950c8193583433c8925098228c202bc2ff021e015c03dc25504a20904032ced5051e3a8a02bc10f0cf2356402b8415019204646ac852f0492015c20a80650dce4b2c33b86750cf217b412182530b120ebc03d8ef31d2216840ba441587ae0f7477a4175853a0a3c76c40c99dfa01ee2328e5e80af19e433b839b0806046402b807b07ba05d406492ab0a6a223a064c6b70d6a03242134175895a195432d813b094d032625680d50d6e195433a86790cb6054c2a5819b143e390c37484a1096203240ba8a3080f70464297824900ae3c54373810f1e023c641e58e6080af19e433b839b080612b402b82490232035435b86750d6a265c009800f009a014c213907b00f6054c2a5819b0936287c5f886e907ba398c20a8df48dd333a406f8a3480f70bec08c810f095a195432d813b094a48341ee80650dce1ba437892df25f21dd403d81051c2d01ee6e4823b0b4e4c7c03d8ed49b93196432a8dc904ae579c2dc4dc98b42094c03d8e8b053a3b6203dc07b1b9237e2906cf190b4e168474e829d1e353c560328f0d87ba0f2c7804e61a59619dc33a85ed0b120eba72fcb5d063232226acc10f1bae090c1298d588493043c017803b1bae36bc11c82491ab336cc1478db89a13506c5d24bf1895a2fc46ac8e628e9b4b2c3a64535805e)))) (q (q (ReplayFast.packedGroup 6 0xc3408e812721b50c9e4018857013a025400e800f00da03dc0f1882301ae0c36837907e8417170ca07820b05f31fac2e18301013a0254a8f81ea84bb170c1e68f0484170c0404e809503c6003c00e80f7013a082c406825d05fa045a12ec4c500ba09740958f7284bb01ac036823d8fea00641e688068417003c00e80f700e201ac036820b00321c5411e83210ff908f618083cd114601ac00f81b5203a00b417e8ed70b12164411990928417207c1808319104505ce0b9830d041505ce037903f212a05cc838420b80d6413484c907302e704843fa415d836a035c84b412382ba0bf4091823d02f2170c48b884f02e6227412d83a5041505ce091823d02f2213c120823702e5082e1058911122e027c037861f123a181c193918c847b082c0ae809f00de097417c82b5054e245c488889d0c3e2474427825b0c0e3f2c8c6823d064f16448b3425d8416057409182fd122e2444459825d0556213c44e825b04a2027c037806d0eaa3df47e1858d1f96189419483a284bb0254035806f06ca0aea105c15d0246170c9f7415d8246170c0ae820b0e7e15549ff809505760914a54420b82ba01ac037801f0466094438b873f0dfa0914193825d0eaa1e3c136883d107e082c420478f9f4616447ce47559f8616447d343278dfa01bc44b8881115a2424423825b064e3efa38bc12308df17fc035806f2a2d0d962ff951682bb1bf40ae40198032422212ecf390b223cc20b9c06b00de23bc0b98f2f04d23cd20b9c26b04da3e820aec06f0e7e05740b98887122e22cc44e832704ba3efa105c78f064e16447d541738246057439f801f0b8605cc1058233115a22243c7859106ca3eaa105c7170ea905ce091815d003a007c2e1817304161a2475492710f8a15542de8237059211ba3e2d271013e187c2fb806b00de0c6c143883e8417048c0ae809f0b861d54312820b0f8a17dc31f420b813e189400f82330416398a3e2c09f0c4a24344898881121218241978fe88eab027c3e241738246057404f85c30eaa1e3c0b987c59d961e342fb862082e705cc10589088f1f01bc0368fc31f5e3e0a105c59104151e362aa868b0b7a08dc7a847558b861c5e9388ea90d12027c00e801f059211bc11b937f074a187a237d3830cee0084007801f04ae08cc2d58f51295619cc2fe846f073905e6035806f2215048e091815d82ba05e237ec09d0e2d05e60bc86fc8e2f1cfc19f46fd8e7e21ba375c665102517be035806d032621fc417903911290fb680f856520510eb646e88e10ba622da0bcc095001e0c14034415d85fa057417a88b282bb0bf43fc4123824605740bc82fd1ecd0e8e35e82d100e201bc7e28fbf1f960bb43638f651f8e02f426b850b10c2042a1b2c06f00da3e9c1868f7a82f30bf4488412382ba048c0bc820b0b221cfc1b2420b803e08cc04e806f00da3e9c7bd83471f561cfc186888910ea0cbc44f4179803e08cc038806f02f20e8c7d8820b1f76163448443a38b8616444888ea90b220084007806f098a232c1d083bf120105e60bc8591122216441808365915a0c644334179803e08cc2e1817912223aa4010800f098a232c1d083bf1f5905e600f82330d7a05e47db86c700de3e9c0368f7b1f560c34010800f111a17241e483bf120e3ed47d684c5074105e60368f7b00e23ec41b28021001e135c285878f0f1a4bc437e83ab07da0efc201839f1f5905ce840801f0466027c037862502e605e410585911102244c19a889684173e9c2f78fba82f33efc2f78fe882e7007c11980711fc23dbc7d8817905a622020aec09d041605740b98697068d05ce0b987170746040c9c885c30b7a0574105809d2b6505ce0ae820b013a01c403685c302e61bac2764173841605743aa85c3075a20a4357809f013a01c4036817309e61f143108f150b751f1604e806f068e0d0c17c87e1120e23b44718917113a213c1c3825b1f811d5604e807100da170c27784eb0dd7198c33695b30b790eb64148021001e0e821d1c589024601c40358021001e1bac1d18f291ede1c5c26a8829075a0e847b543ad86ca0efc204875507591c5e1d1820b0246027c04e8021001e170c29587170d2a12641d088e711a5126622684c3094d0e8e105809f013a008400785c30d2a1264248887b0a561c5c48388f30f8a23ac1d1839f08f923ae82088ea874723b448381230042003c1d188e3070e234c1e48ff08f8b13e427b87c5122d21ee038806b0042003c03688290ea23b6c1d186ab11da23fc47188d3095e4192375c6eb0416057404e92b08dd71624091807100da3d7c7ba8f6f09ae0d9447880711ede01ac7948021001e37820aec20b024601bc9b382fd2102057443d86eb052e3d926f0c40308120e7c7b5487b8b860bf4840815d0e2e20a46f08e6100de01c47e2806b1e66008400783a110f63f02730c5c30e2e20a4038806b0042003c036830d1e563e141d08f8110f70024473887a9bc3170c38b88290042003c1d088e711191c5e04f809d2a3e14aa375c2fd2102057403786eb052e3f1a375c07100de1bac14b8fc48dd7162414b92ef0eae1e442d2806f00da3df405e84d70fa61bac19a850a82bb1624038806f00da3f847bf8fbf0e2e3da40ae8fe48e2f01c47f0806b1e6e1a2c010800f0b861c5c6f083a111ce3f74004887b881222da38bc0711fc201ac79b809f0042) (q (ReplayFast.packedGroup 6 0x21822d0c5a120490806100828d2045168621a8293206d142e090885282130b4408444978b42187a178c13f022e122c24b955685db0d9c0de429784a640d205bc40107f613cc27340778b5a16d433940178a16005c81b82931099005e28580b70046005c21a8431205e40ac816829704660b443ab80772032033608592492b4501de011850b052e08cc6ef8ddd019a0bc417690272afa01da3abc3c7109e3c9a14bc0170c361624218902d086a40ac28580b7004600141329023052e409c1a3888505a23b4c80c40178a16005c00e8023000a029c1329023051a40943ab887b10cd1d5e15b861e8b5716ac953450ba0420a549a390228143140c00280e705c6406c24a902b078e028481684d72b461d5c3c8850b0d7a0d1a050d30d004a039c050902510ee40dc14e829f84764082050c29310ee40da03bc2972045001614f80a1205e00148158077204202941e983df205240d491285a111010286050829f9e4e01dc44340a180ee0284810400580ee40840029019035621f214cc3bb1ce1001603b9021051e4094817829f203a001414c429f80ee40840d0887c8533094479340a18536409c14c80a12576019a14cc1a103564074090901884eb09d4811407780ee40740d0829880ef224403b8121203206ac14c4107a046099c12f4077853201dc96f80a18356069c80c9315020d01de373889100ee40d411c8733203d01de14f80670e660f3480f902b00ee16cc0509036853f08dc80f82411e4e00c4168805f0dce4b7c14c81a10356069c80e829f203122461208f26909b08ec81240a18482028214cc23b05310a7e6cb901a8533213481240a1814a02640508f2705320a7c1499023204e40943f681ab034e407480c9315024208d47a5901e838310f40e048898482221e8108251051e4092440c29d206d21fe74f83b890fb0a6c813487b8136026404a887b1e4e2184146902490f740bc018858910f64ccc815487b8b660a6481b472f8e5e018a43ac35310f921be08c8121022e40622d1d2cb05c236b46ce902b0b12168c1d783cd206904b6096806690cf08dc80f486180aa02c405348579ba24c22429c2e52031213e1e282552069167e05793351e4e167c759484d8522409a222c62f0889167e1e383c307763c9c8188da12051166e2cf859a908f01fc0cd4845908a22bc7f8484587760f048044843a9122106a96941f098212ec4d3483f924a249c258892e907b309c18892f490770c4c60b4835889a57f2417c4b9097e3502416c803062a0c6c59648258926122433948238eaa25e44c247558eaa259a410c311156d207e49e8afc90270454406c6990949201e27a956690070c6418f831315611f1e3e38969063225223ffd343217d1ff63fe90cd081240ba3fec40b080a40b2221cc0d08851fe606e8b748feb146c74347e780a203fa221c40508851f2e113828880c30f742228df100c116362c6858f0b223c2a2c6cea70b1a3a523e2c04d132d072e0e585488f1f24ac52a80dd13e51d564b089628e47112490084d882bb1a340ae4717863a0c4450245ef99220c44619446f878e0eec7fa423d87a247720bcc013004e0e820b9d00b079a477a07cc173047a05e423780f90e46210a07cc0f90b9e1c5c0b9823d02f211bc2e187550bde0c6c42347558c2a57a238bc23d02e603e434d809708de05e44ec4715889a50ba2f7d3e301f111be0b987e1061908f607c846f0baa08f4421831f01f217bc237423d847a05ca237c86308de0c64454446f90c605cc3f0831f108905ce38a871708de05cc426471788de03e42eb8717062a2232391c31b11451c5e07c85d710851c5638a80f90baa175c482471581f2233c2e888c68c7f10f429d4179855605e2086c5fd021917be2ea885a87db1c8c84643ad80d601b43f3410d89fa0e4c086432989f64942193c5ff1d250c36186883b062a214a186c313063e20fa113c00f003e05c20b9c315113503e607c936682e30aac113412387d2501426c40f98246003c010801f003a3024194809501f2003c04e83010b860c140f5806b00da064c00e88ab0f9503e6182868b0b8603e40aec4c50d5503e617e800f012a01a418081230652170c0b980f9001e007c1d286450c8617ec2d995a081f3027400e8117012a07a4007801d01f20254034806b00da20340b8815d205e422c85090771ca905761ef88a310b6233c40388250c5e05720b8c06b00da3d147a38f271e9a3d5c0b8862f106905ce007801d01f202540348301013e0084091809d00e201ac03785c3101a05cc1a28ea911fa091424693b905760a249ff860107420eb4193830d1eaa4d0c7ab432791460c74412430d87be0f6485f417386520c04007801d01f2170c345809500d2203438a809d022e4e0c0f48021024619d4038806b003e01b4164823b048a1f2c244848d0ce637fc2768717061a515c0b983a107da17ba186c07100da4264852907f1122427a0b9c09d068602540f4806d126205cc8428327061a0cac3ff417382e618fa38bc2971e9d1c5604e809503d201bc81f90950fea208c0dd882c8c7f05c441043298b86547c19443a3855618fa1b2c60124410ca6437938110720c5c44e42f9813a0cfa105c6650cde16da091c12304164d9a11ec2ab00d601bc841420b8602082c17e830505f2027400e8117012a01ac007806d01ee078c11e830d80ba) (ReplayFast.packedGroup 6 0x246c6e186050d020dd45dd84ad16ce51bc86e91609237246c2a1496180c62eaa49ec4b7218124c60ef8a26924f13bc27c83fd0862370a48dc4fb123524462648bbc86eb0dd4834490d899612a21bacfd706ea20ca396c21b0e591cf64fa86af0cae2cf40ab8b948e5f13e42a3437596ce0dd4256892b177a12d44938b8686eb2444498863d0b8619044958bbd10d221ac48687d70f4a179c15585e117562d9c5d9854f0e7a2de42b384f906f60e1474d842b170e10bc1ba867909061cbca0092a50cbe5452498c92b177a140c302893d126212b428b8960927b10dc30284fb127925860fb8bbe927b2444434886b0a3224f42e186450572289a49ec517177e24ac6a28bbc926318144958bbd1222140c434886b0a9622cc2e185170fde2efa493c86b10d2244427b854b1166170c33c892b177a145c5df893f177a140c3ea920b25020c94964472f89ee24ac5de89110a0621a4435872f0c7a191445986050a9612b45b38927177e22e40fc85d517560e4ca18472f922221a443584f70a1a11349c584c32bbe5444457854b03160e3497192570e5e06f4253492b8bd6547a493c5110a3a4d440569510924b153c2e485969223244428b8bbf0bee2eac2fc8b790d722d9c4928bbd0a9612b42618f1d170d249635c89138992152a488c5fb15a217ec54f81d9064627d2486d3ab1213145c5df4905953e0c5459e49018bfe0a9c9e748ff81be11b2478c8f11b2218446ca48f18c1218346c648ef9b26366c3038d9891d7154c308859891c3148c40348cf8cea1a34ab786729197157413248c981960b223e0c6090f824eba3dfc7bf0c61231e306829e9167581432248af89fa11f2456c479109d22ae17d80fa91531554a1741eb816607aa451c3131521227e7218e9e9137129c060950a912f2a441898ab2912b014423c925d01f922467d987a291130fa490a85f081b71134917847d00a20e7c012836d06ce128425381ad026a4c3408b80db02b22392443c313158916c616187cc8b5708c42d885ab110b4a34164487b8d8e06bc957887a91032f041898c8090fb0acc05a437981ea11e41bc487b835e388243ac1210ee118e631c86ba90df110c2af9267002603da433d1592bca4d42430c68f0a36214e30d86c882d3058c0b481a909c9213e028931d0741213601180272932391c1d0482396b60e1c5ae478f8f1e208c06c80df12ad208e4d580d71709024e05580928f870cfc366479187821c3638695a28f17025404e81e88eeb031c92947658a2a15223aac5fb11790d861b0936c8e4302ac024808e800b001439087550baa173c6c047558e421d546c447598a26201a3abc6550cbe48c23aac5610e4253fa397c4fd0986152c2a1864103460ac2396cf110b051c9621e86308c9f0ddc1ff45698f4a1cec32785688e03359c6b08d628de317ec10f923c8b6f17ec2d1c2af0c8916861c385668b3f0e54370455b8ab60ed42db450b8c020a2a284c3391cf9138e1888c8a888b14a4a9b4443804a005407b43af875e036406e89f6875f295c06b8b88802f005c830905d04d2417a198c1a9252d0a7e2e2854f0f850a5e5d985cb177509d6227867d2526120c256837b1ab1080622695ec8383131c917412d8c0e173431841098bfe1612083c6550e01033618a8b3681430c4c63440678c025502031c5ff04423ea202dc419289101663aa8823065e0cd44b44017802e461c136915a802f09c41359156800b138c46485791a4900060029021047622240008016800b0a6c813829d206e40bc1479025000a40644448f27000240740908059203e00c439986ed0de21c943ba8253206a0f7c02d8875206614cc99881c11c6d016e002901911123c9c000901d0242016480f87330dce4b7c0844059851e09148124001800202cc8128291204e0a348118293206e0a3c81088891e4e01642d186e680b30004059902500b240ac14790210b3e219a02cc291204e0a348118293206e0a3c81082e11b59005e05a8000800b00044448f27002e001402c80b3203a016c437850b20420b8c43e405b8002016415980632042016c3c5800100b202cc80e902f05360a7481390372aba1b1c35e90330a661422031c2e500b20a7c0028017022e016c3c5800100b202cc80e902f11123c9c031902b092a126c818903326aa1af417f83450eca0cc4813406380b64b2c02c902f11123c9c1e393592b460ebc81b902d0b1216448be903480b7016414f86e700020164059901d205e2224793805b20621254248902b20660f1c033811905360284813405b87ba04b202cd02500b20004444801704c202d2000c05b000201661479020800340bc02c805b054222247938005048640d407c83df014e041c2d0902b052640dc1008431046640b41688853019a568c00092d90de2018a083d035020e0edc81541078b12222479383df00b618bc0028293206e10dc2189033205a39a43ac92f125b21b6c3b986f1088a4cc4033852d203a04640f58349051a041c152423580660f4c221405b80b64092031c3c700c5016e02d8296842707c4018806304261cb4377405b853e016c07c80050b1e164481b8dfb2055016e4448f27046a016c81583cd048a09d480f40c9819200c43974235846a0a7a13ac031265908d644080f911123c9c00280a7086a10c4815902d1dae00c480f823520420a5413a45ad8862))) (q (ReplayFast.packedGroup 6 0x365e4a68953095e25426cac4bd09662d726c9c13b03cd36462f1815c9b1b1a441b38b3d0771359e21e8634838311340e084c7135603ac1b3847c9ac717843a54d61834257926a3d11720ae05bc8244d45801e575a6a0c2ab21c534c628c881299d301ac14140d38226034a661cc8b0baa32c263fd56d116931a610c821f00511f9e92e87e6984f4a3403b8231059126c622692c681af26c4b0580d901ae2e2a4d8c9b1125e037c4ae4c0d865e0cae1958b1297c355e45a14bbfa25e53aa5ded0a72b2e439a5ddceb924d6058a5d9cc3d096230fa5d5c2df094d2e862f493fe972b115429087e30d223b04252423f847e39341414a1d864228725c3c4550a421f8c34886cd2796069c75c4b79a4fe2d9e2488ec125892c96332865d164928567138313064228525a9c4bb162d2cf62939336964b19ac338957c82d305a42754afd86262e62568c6791c792b1621f843b1a6103ae07580f3005123ae34188ea874717ac1d1487786ee21da237c3c508dd1c5633c87149213008c4844ab187be3aca3abc4f90ead156e34a855a828f051c3e845ad80e216b2416c26710592a7e27e94e694ab13bc63f413382664952513c4cb1df127d615795c6827304e489c49ab898e578a4d3c6952b71041608f810482cb05bc0b249678bf63e5a4b1c4f9278d25862788f068e43062c39049598d22351a498c44d2bbd06960d292a8922317ecab948c388aa230a3edc4370fb5134626892e892130044ab449058d32547246cc5ff27d921ae162944286e30d9c1b8848290d3013c93d484589f2152a20cc04d06d210641cf4745813241e494e80c3108d1cf60d386d28df31be442283cb07860ef47f746f991b21be41eb83cf1ff51be68df83dd1fd5133e27b84cf0a850c3e07a80ed04ed0c0e1c384b12be90b5e1a7903a852f1abc9e641f9a1ca1a8a051c0a320d105fe26280da82ef17ec26f40a381460c0c5b340a381462eec0bf8ba106022ef4a3781770d5a1abc5f08bbe82ef0c045de81770fd227d414b869503f20b5c5ca890502fe2e84300808b09be512c5c342d786022ef43f489f502ee14040518bbb10d221ac22a88990a42139c59e8e350d9a4e740aa8325164a242416187d70e8a0c3c39e890483f324141808bbd03f21fa44fa80a3177605dc5df82d7172a1154403954d07ea1404273889910d221ac300808b2ab637cc37c42d78cfa05fc899429786022ef40518bbb17664ed43ea87410cfe05dc3f489f510d221ac59e82f5164a0b0c14b8bbf05fe24c419282d7122124c634880a31227413c40e491186760d54488861f22b23b7c4be808120f2030c28349118d22140429388990d9210d42558459089a4a5ca6b4297866a451a0bbcb7902ee05fc5d080a3177610f448887dd0fbe1b7c3ce85370a06244c5df8905052e183c392491381462eec0bf8ba10d221b244828605052e1c92488c0a3120a0a5c35149098d0224c23f4c16d1fad1cf612c92bc86eb1494743417d8d5a137a051c17f120a17ec1578ba116ce028c5c387e916f210e47eb927309be4b4c3858d6e8147028c0bbc3011779028e18180a3175617549d3911881470c0c48280a30fae4a0c48840a38d360c0c48285fb0ef21e0c0518b790e7a05dc1ba8bbe81471de43b1817f1742100c21c8381081a104c23683b107ce05f45ca89f52b52028a39ec9050bf61e0c3bc83030fd22e1c9d38bab0cee05dc5df86ad24423f5a0bbc67702fe2e8435e809713ea1cf42798b9526e205dc42f47e9920a19e427e8ce90e790c0e0bf8ba1097612f41818bbc86eb170c2e7874b176507e62818bbf0cfa07e41ba87e90b6e24123f4cad103f20dd42fd93d883f30dd42f081f90bd62ef20fccb671766170c0bf8ba1177e12ec94181f90fd21f7c302879d287e2de4a148b5306562cf2181c30312b10dd65dd817f17422d9c21f8743177a0c045a9817f17422efc17e8305227a256425e87f082ff05fc5de8301144e258c27d817f12262ef20bfc17f06ea242248cd33f0d3d0dd61ba946f1231249627d926c923305fc281886910d642ac1928b3d06562d4c48c81d906b60c5454f89250a32556a492c51502fd0a5e5dd82970ba2258248dc3bb124924460318bb282ff246c2618b8702fe2eac4888bbf12ce246c25689a7177a4eac4d587d682ff05fc1ba8bbb12222efc48d84ad134e2ef4a278bb300c62a7c6618b53064620cc4fa496786ea269c4b349aba22649e24d3c4c91235092627d824892f31a2ca9449698c1a1a0c3df4967a8de2ef2498d16116cd1c7625a94a282ff05fc4b3893106ea2eec38e854692cf074c9d6417f82fe2e1c493c4f71ddd1cf639e89f506461aec3008a9e82ff0dd45dd817f0a861c7627c896716f105fe4ac8375177624445df84ad124e2de427c8547036613245de8b670cfa45843eb871d0ef205fc4fa896383b241a20bfc0d9064611a442f846d153e111c5ca837b0c02139c215815500e605fa493c37512ce2eea488c3751776246c48884f709f613e42778b790996249c4b1896788762d9a4b1cb9513ea2e1c4ac80fb01b2435486684d7211639f40b3c1a702cd244648d8911123612b41ba8bbb12c6151c73e8dc311a22d9c5c3843b16f225a4430896717661dfcace496990d221ac9b793bf144d259e2188899172a0ec41bd8385084217f45d5496392c62c949ce906892c7) (q (ReplayFast.packedGroup 6 0x18ca006cc950ba2325a005c00b06023df40068e5e820b17ec1d1400d80163e0c00684e30f020c44649400d985a1e0461a400b820a002c66c8c2919ae048c643800d0c2a0c547748ad8801b0b042248cdd19c6337c2a785c70cfe338415c8605104e00345f242c185822d6a15cc7a70dba1ee43d19407270a096412d820d13ea2b62091c3111851002e082839b19fa1d2c2f8800b0c2a4ee441394cb0246339c67f8be90d020ae42e195931efd0ae618194f919ed048e30a81232772140c30a8449057234841f4865309b2170c3c395930f663af215cc449070e4ee42818615104e0ae42e19593256a0c2c1f4855109b246243c2825b15520b0c34087a68617564c18a8ae48573001c6da833b0c2a209c347830b119a2fbc34083031a0e218415c94268017001c2f8800b117e339c67f8cfb0a9e171c33f830319ee2564433851703c220cc2a48a3309963cc44c5400b8be2162c6798ced0b8e19fc0058123862a3ba456d400b99de15441f486051a3e54041be83890f721db43cf92dd0b2e16640f881230896002c96c83aa82472224091458b889217d46908d1b0aa2194c2e1867b0c0a162c413959317e62ba41618f6326c919ee2a883e90246540428187b9273a2fcc16186870f4d194e2a88449070e4ebc18587a30cf61a4c36e82c317e517d62fa85c30b8e345c32986052b263e5a329c3e9070e54043dc877b05fe0ec425c89908beb112464583871a2e153c33f852f06060b0c683850917dd17c667c8ceb1a2a112468883e90be2343c30a93b9104e344c2818bed09b21e143ec88c50b86564c38845f187d2112468a85530cfe17c430288271a262fb416185b10ca61f5c3d985f504b62b8434e85c32b2517c61f481230be2140c3dc939d0f4e0b0c5f6474b99fa138c67e81051a323dec2248df12772140c1888c9307d237a426c85c30f0e1d2c3d985fb26ca2b2275ed36515d137c61c38311192e324c6488df10b8e54f4a048d1f87d24ae268ccf7919f9344e75e8dc31a0533f60828c31185630b461c8387089230d41f48cfd186618549dc8fa50a060ec493784d899fb171c645c691061522263d3850305864e745f3478187d20e1c22488890b863aa425683b10efa1ddc3d987812a02533426c41059f460412444c38707d237a4a6692b8820b0414614831316b50036161800c820b04143a3cc2b0e1f0c4c5ae430b87d20e1c185415786262da2082c1571eea0e6c08281571f3a0c4c5df83870d1e028c1f4830b9bd23ccc95c4309800e21849df4157986a30c46168c3718720fa41c384490ba24ae48e486051f49041600285ed0e8e055c1c3810519fa347c6928d1907d237c495c940922d104161c3810519fe006c67d4105870e0c2c22481051a2e346c6f491c90962140c25683171a0a092451c410588920e1c35e8f050612448c08281a521f50c2e185831119160c4464983e90e1d055e67c8d111a2a344c687844907d2181c40a85531caa22242568ebd0972140c0ab8d03131e54ec51b4747986a30c46168c3718660fa41c3870f8c0e4ae2082c7ab0efe1e8c3c084490762136c23581050e1e1d1c9aa91d09f570c4464a4fa7a84244627d2cdc327e53e8e180890e8613153c9e983090f450c2e1888c9086130c2c18486dd235619fc343833917e53e8628188329f3f30c461c8bc9185e1a041814f9d86262d8a7cbc31515c53e1618a831115913df67be8c289f073de46184f7f862a2b727bec311190d3dee1888c889ef30c446474f7586262d7a7b9d1d72396135c8914f6f870e0a7a7b5ccf329e234527b4c5110a853d9e28886c89ecb0e1c6444f5f8d224b14abb927e9ea31f243924f4f89de12b45ca4f4d86ca2aca7a5c52109491cb6003872c9e8b56140cd4f43871a22ba7a0c0232b093cee8b085d728f13ce61e0917291170d7c1c54007800e222a79bc50304913cd642487251e67140ca72437f806a0dfa362c685066a1b12798c4b901b23772797c6791e5713dc9284f2987824512793c4f124c124662e589189e3b17fc26f4f158a1a49fa48cc67f0c0e24623a4c08b0a150d463a483509e1313dc2a14f078c0e18c2782c54f0b8a159a77cc1d52a4536fe02894ba93bb27741908aa088df11bc8068dbf23c11c4618a8ae088df1c4423790009ddf3bbc614843d186d3bbe21c843f188d3b9627f84849be737cc3184edb867a5792433c86722b2207276bc6b50c793b4e72682849d9701b47a14eb38d6e150a758c313156d3a6e23f86b300ed3a4e743922f11be1ae47a8839e9d0f0e841ce85fd1ea139a61898c74847b0efc11e4d79a3a6479c1dd91f4916b1a6425388b50cd219c46bc472387d21c8a6c5d203090535e6a6394948f1335e46c58d891b0a1e246b24e6381d61202730c6af0ce6117422d80289cab154c30381228be71a7c3eb87b7123209a42f94e3d8cfe4d0250ed3db0632287271bc317062627e2710c321175918b67108fd90c5a4032710c6290c563f526fdc06f247137ce20285f09be3171c33f8d589bc345ac772947e98ff31fc91a4adf896a12c456f405580aa010cafd492d875e24b406f895a96132c2458885c51605377e0d5811691e31b2caf386cc80bf00bc093805e91df23c44774ddd870e4f942d04dad8cca19bc2dc4d9b844204225fbc43117ed36662e4854f1bc9365e21883fa9b2b365c6ca94cf1701) (ReplayFast.packedGroup 6 0x51ac3679111083e105c3488199033656a40ea81c52b0a4c4c3399267014e214e348852710a51b3e35684ff0cf21aec3678663089e114c61c841f1dca440c0e88cdd032930e67a281988d9f13fc0ec8ecf032a107c24184e1106508ae356800b09fe19e435d822b0c05121627f929308fe12142298451073e30e40268f4484571a440058c9301e2243c115844f10521484ad4897d273a1b3c6cb422b801611341154cdda0f21384366422b8016324c48784ff04560a9c66e80da99c341e4af2929699bb002c076890f09fe33740cb8cdfa0f20d6a66ec90f05ea243c0e281d5001603b407886791c02325c293890f038a075466cc73f014d325e35684ab167a23f44128ad9003e0b22115c00b19261ab448784ff0cf21aec035872100fe09fc1ad8da5045628ca649c6910016324c00584ff10f2002c27f8c970332066cae59584992f1ab4487800b0cf202141cf82f52b91324e27f95a912fa10c442a4c8dab920e7a61ccdbf073d1b3e07a80ed0cf21ab47218e9f09562d1470080a50356187c367437d86fa30e2645c70b04fe095a634c09d0711304e0d3947292470dd44914bf3864228c2433c95910cd28be1908a2e800f001c6c54bef800e37ea5f6c0071d9522d600388b497cb001c7304bbb800e398a0e0c007038121a6003886891e3001c4784b79800e31a2075c00701d50c3e003830e8e7b001c39e48b3800e22ca5afc00728010de60038378909b001c4264775800e1dd213bc00704ed2d1600394e895cb001c9344867800e219a42bc00710ad2b86003956295b7001c7884593800e164a56cc0071c692b260038dd49567001c84d4a91800e556a519c00722b1286e003936e9323001c9a848c3800e230a4c5c0072abd258e00395449207001caa448cf800e5482466c0071c8d1fb600387ec8da7001c36948c5800e4d3245fc007269d0ac600382b0914f001c77041d7800e075a451c0071dbd21de0038e7490b7001c91d40a7800e029a014c0070051201e00392028fb328f41908b6a8c9346bc9d7437581be03644a642f1870e261a072c71714360c845a2400d992e0c645b5400b8c92003400580e50d120dd433a86ad05e213cc22a852112fa37fc9dc87d909da21dc21683fb119e1fcc2558025099a0ba46ef42f18c920034178800a8fb3069c0b1845d17751e9e1c38a2e8c930394180800d01ca002c27a86490d5a37247c240e58c92162c072800d0ca6112c32442f18a421f62072c00d00161ab407287a708aa1a44290895912fa1b349dc833b0bea1adc5dd84ed016e4f0c21680250fe60bc425547d9a77217d23d3c0e5001a002c27a84550d221484ad493b9273a1cac403842d24fe1fcc09f811681cb19240728311062e286a2fac69116f22e52072c0e51f0a1922072c00b001a039427a86ad0bf61aec32d86550a4256a4403842d27421f0a072c00d0c92002c35685f501ca3e12387c0070d263c0a2fac00710a2144432a8f02801b3e8c0064389800e02949df400d8c9200341c445318c024942006c649001a055a0edc25905424e62006c00d0fb2192400581db121e1484453939d06261c3c2988681162d14c62e8869d0b16112c3eb91af24f1076e005800d09e61444428890f12c6216c28887a6801b19243878007001a0e6c00585f51146234c6718d251ed6342c21e88bf239a210c348852112fa1fcc8e784350a6238d40ed913e917f0bfc26948a38bea1f6432481571146229e1898a1e91470c4c4448b5a8beb19242fa8156911b13bc7b445f58016144400687d90c920c5c2fa8833147917d627785f50a2222244198a2e911317447d3400d8c923dec3ec864911120c446438c972a7a00341818c8c911319247d5800b0fb21924428851106220c5c643800d14360e1c64993af0f461e541848c9129a21b5a42dc0070d1e218471a47d99f3a19223dcc64d0b4119267d186488e9713bc2648f688c931d2c3248b2f063e2acc3298321140919260058c310e96243c61c8c2b1852192428884ef27721e9e9ce8781914e3d7a324cc2f27e60c0c2e38c330c2a25f2181c3870606191c32493610acd1d2e61c8c3100160df4487874b0f021db45e4479f8fba4e5c1ad478189e630ac44686ad0d022cbc18f8ab30c020c8435d8a0501161e049428c2e8f03001c32a865b0a2229544b18e348e97243c61c837d1856002c614874b0edb14849ce474b987230c47cf8bc90a221a043a384ad04923d3a3a3d4211d6d1c4625c8fa68e07138c502467b85fe210a005c00b0be3112c185c5f1156507ee17f896a8017002c185890f000e1f844ac8867257a020c13281fb12cd194e15586338e924b349cc44dd81163afc0cc83e709b917d62568e8c88970c54451430b86160c0422545f1863e2cba2c5c3132765138e1908b2e88970c2c33a800b0d5a112c1888f85062e0d9450d444b8cea1ab42258c1289b31c6438180e288971c5c18d8f4c86171d1c18583a387460eae1c48c3887470df47ce8313177d0df661885d1186d0c2e487800b06fa0c2c1c4c31316d50c2e005890f06fa0c4c5af831706260c5400586ad0892216c54889e70c02022c1b2865506163c3c5b0430b800e0c2a1becc39000e30b4224888d0d5a2cbc18f832115662814300808b06ca3c3c32a8c2f061707644818099014a147471a42c19f3a30c215cc60101160a22091c6df1d4a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2fb202ac5d105f6170c34b82310d362efc02a90f91b5a16ec3368d171026134c24a82f3064a3fdc2828cc309e2341a409c69704620df42e180551b5a16ec68b83b721f219b407c881316be190a4bdc67d0a0a497a3edc9810baa25ea02acbbf06fa0bec93e87d5241619f42e18231134e1a6c30286c303ee235419285031986115468984d300aa1f6a689c4550c2e170c0ac869701f212944098b5f05be344a099c4c30265347e49884c31a330e7c4d84d178a06126cacf41338462170c2dd83b721f21964336929b134e1a5c07c84a51026044c5af82770c7248fc07a88690266095a689c455281a16bc688c6b50c892ace43484828fb7113433c86170b8608c44d380f90d5e0ea44b085af07f643a4a9b8ab31e2e058a31cc053292d015607c89030b8608c437582c50cde19ac33c869712c250b4278842d0b3e015431c82568a47146429187da9a1f4f9c5a74b2f965e175459c4d0799a2139a5dfd0111971174664c85d519910df617a8bbf0ba2175434d8c9506220df2682c3191929340e95681589847308c67cc31919d70c4459f4c3b86263192611cc2306262d5261ac50d281930c61908bb091f723ec4f88313141d30be1898c70985b29cc5114beb863239025f4d2471705143e2878832977f2efc42c8bac97cf186c0534bc98462269a5dfc5d70d363e741be4b1781da00a2573c31906222ce2003c0ed000d2b7659c8315153528165028c1c9553502c5114a73863a0c845a74a0586262d3a47dc31706422ce242cc31318d91c7e7108a728e071d2403394230ff51b0622b8b448cf7543c573466994720c845b2458b810a0e7a2b1d0170e1641b2271c1d92a5512a61c39338890b0eac0afc4e302be33aa185c5f90c8909d61bd81fb898626c20afc90f04ea07ec254830b095a158c25f858b02be03c477d84850cd22b420afc4bf02bd162e939896a8ac7162c617430b8c9649f43ea920b0ac60c2c19a858b10b23dd43aa85f08b170c4c5b0430b8c9649f43ea920b185e30d41858755185a141436085b70bc230ca2b1cbc90ac61d5418a8aa88ac72fac93e87d524162fa446a83150c0a3ba455444a983f6243c33d8275121e07ec2b1864b0e060bfc19a920f0c0a0b0c9b9810311f6140c93e87d524161f5c269858b095213d438f44a989a60cd4907860505864dcc08188fb0a0649f43ea920b0fae12a438fc71f066a216418a8ee915b91c7e3408d070aa218442d88d05088e1a54252458b866a340c42c858b19f11c0e13a890f03f6158c3258681140a1c7c19282ff185e49f43ea920b1fee21643814a05985e30ac93e87df0f3a06cc0e89439253e1c0e281858b1859158e0fd890f04ea002c5fa8bc90ac60c9418a8aa92b5606cc0e8956524fa1f7c3ce867d17d62f9ca1c929f0a062fa42c5c4f509534b1422a84a92a99158e0058bf52aca2fac7fb85030a0a2fa4124c4f5258a1154aa682ff095107ee487827509f607640fd864b0ac628147fb8503098609220fdc90f04ea162c32581fb03b213ec3818a05895a152a381cfa111f507ee2b18c2b0e0612e40fd47039f423fda325c00b18760c4c5b64563864a0ad499744a989a655dc251c4a909460ed483d44dd811614040cb4275875633b42c585630016243c2f8827506262db45b18b69066a2efc32584ad09ba114c5b080f129dd192e19a8a0484eb17c4487858b0ac6002c6188c37165e30ec1be8703064a09d4256845301e225ac25f8831185d114e242808b08a509d6192893f0fbe1e743ee86df186e2c5c616827501aa192c10682a70e924cbc6148c2f10921afc392427589fe09d461a4b17986e2c5c06a864b041a0a9c3a48c29265e30bc2828848962f2c5c9c58c2e962f141494f853703664c047774703927e1f549058681258230d22c5cbc906262c5a2b1c3ab0016243c2b1858b06262db45b18b69162e2efc19a8703140b3e3c0514703895a137450f45638be2243c0058c31185630dc5e48b2f18760df43428321057e24fc50287d70faa158c6168703095a343c9f947038f6e1d1c93c8c2906f63afc1f38c350c1254022b1c78308921b74ad2856306f60e1c2b487031851048e30481229a1f14341244ae383a614342a4470381aa112a26ecf372155112e28084dc80171c0c005844a802f2d9418f8ae28017005c381800b0d5a05dc2c547038e06005c00586ad02ee0c2a67ec6910a421b32676c58b0e05005e00b84e3862e138a00bc01719d7162c5024c97889a2d1244bc6b9051517d629085f490fb0aa405346cf80d2095a2d6c09b014a078a24bc527014d005e4878301002d114e27f929308fe114c61c43a386ae23c2115c0b51465057e189894c802f002c226869119d6002c27f890f192e065c11586cf01e21fac07680f50d5a19e42988e3b19c21484ad4897d02be22649ce92b515b255dc2558497074621f42d68017112d325e348800b121e08ac36781c503aa13fc33c8531192e33b4293830d014d33de19c86fd146533b69ce81310949325e005890f04561b3c10a95c30d5a19e40ea8ceb01da03c423c8c970a4e002492090f105ea390a675c00b121e08ac367844d0d5a13fc33c86bb083e020429892e3030e03b4078847d192e14a429388a2992f1a449ce86cd192e0cec7004ce7a0f24a5c66ec51d0d99324e9c080811066146c28e80a68d9f1ab427f86790d76) (ReplayFast.packedGroup 6 0x190a4d9c4b5098226ca734c385070630f2731c4b5098226ba72fc4bb098257c2720c28d24c538d65c4831318a5388640e852714652a566f88a95062a2cca6f8c31f1d61112e1bd844a9b9318fc5ba43098a220c221a3c1af068d363630f8dc2944b3dc41908a249a272e742588b82983f4c0c5a84c0386260c6460f467f8d0219fc6014aa9810a1bc2539ca731551305e7698256977f004c10c9590967717ec68989f495cb1a04a094acd88924df2532c321177123865cf832114c920be41788e0954f44849794a8b954e0c541898a8a94a3200422a872b288d28ee4868adc905b026404d81d5068e2b92401c803105a55fc5474513839a144a51ccacd062a305a4fbc4b914a1173e00b869b0b862efc2e7848514764ffc3338f1d13ed249e286892693ef173c4fb8d8d14720c8459d4d0589fe37a25dfc9f7002e1a6c2e18a3b0b9e36342428b3b04420c8451c83ed054e2efc2e58d04977f27dc5df43ed8bfe0fb22e8cd130509173e4fb85d70b9e36345da83130ba136366c68a3a87db1d241f6828a947737242f84a399472172c51d4de9a456025a6e4c9f70b9e2ace55f8a9c93ef27dc0318ab29b6b02ac14349f793ee17c2207c3e9081d2ace4fb8ab29b5b180475647e58fca30425f6c5551bf527de5f680630bae27dc33d4bd9964e0c4c5ec4bed93ee175c2ea8c6d13ee175c2ea8bec93ef27dc6c6c5fb0b864f6228cc519124d325e33c8c9691cf1c2c12b425d84ba239c87f8fea9a0f2cac648c31f155d27de4fb95eb0d3636b464889f699cf4e2c0fb83b511352c1e2148346951b140ca9d49e381f600024eec2cd2165275e4ee8de9160d05a6277816893ab275c18a8317062627524ebc9e3151a0c844eb49e386460c7c4f14aa796260c7c5534bed86262eb2391c0dd0e452f267268256965f329c25a8c8e957b1a6c2ea84849567005c0afc69b02bd27de2ea890d15360c54597490d86260c7c55e46178c2e0edc2dd48578722258a2e8cc750b9e30da1f6c085102101561c78e14802f38d402a8bed0d5a1a4c1f68017089a19dc07c85c30aaa21acaa385d087db38d41f68017802e2cea2d6c2fb09a50fb602a801717da1ab433b869b01f2170c2aa95eb046251640319547134e186c6da8dc90d7217f4a558e8705ea0fec9eb804d0c72362c15d80b305f602646ea819b252e134c42183ed13ee175c4f342e985c2095a00bcbed0d5a015407c8df1002e113455983990722240c4728adb1a2e11d45f88df105ea2f22104c52109e249fa00bc0551be22fb434986ad0cee03e455980171cfa370c2848517067a363487482092b06243430f84310dae339c2d6821b1b92215c22b82e9248516b610490e90b86341c17192430cda48cc9ff86b90a8e52f42d6490d81f2170c71042098222243200bcab300aa37c471a82fb0412088400b42098d36134c02a85c31cbe3904408804d041139067208054841301542e1801704120a22730c5270d99397e1c78d071c8f116468b4e418bfe005a683c5fd1a0d38d65f6805501f2170c76d8e2192b22d7c1d24ab395660bd402a85ff1be22f2655f85cf27e92ace02a85c30b0e15fc337855701f237245f686930226549c19c8221100517462e894ab17922aca2e8c3910ba137ee1c98e149be301540318ddf85ea200a6eac5170a8d362e2908ec697db2fb46c580551baa2cee59d85cb28e125ae189896a97db377c2eb85cb1b1601546ea8bec9bd30c7c4ee4ddf9bbe173c6c58313186d377e6c58e691b16375402a4af3863e2bca59dcbb50b9e2da254eca9d062a2cea55fc31f06262afa33dc67b15432a8418a8b3e960f0c8c4fb467b863e573200bc67b0b96175c00b467b960e173c33d4b07960e2ed26eac6990b8608c4a2c937f076e18826e4c223043600a26dac0f90b863ea4a1982230051194635087d70ef21cec32882ce818f031cac14ab38cee03e42e1857f0d621ae455945d18aaa0e642e845138a26151a698c44d098634c26c5c0551a82362a6d6c09713b1362e02a869b012e32444ec46c38d86056268cc1af0a55345e34c919a9a274fc41434d0f87322b6a683c0f90b86161c1c788cc99bb131c1004cc38aae31fa648c5c3251d07a604d80a503d10cf6349833d19b930ce2e78b6297db0c4c6194bbf86323242502cae71409283e5a88313183d26c6933954693030c8450748e1936e12c44d4405580aa2b9c17a8a048bdf081c142405580aa17542e382f50bdd22ce27786ba812300440484819889a12aa409c3a9085e0d82400c45511c11f6e79395d107510d8622784f106c11d46aa68ec11db111fe33c86730d6611fa361c16b262d1a5e09980288ba319e44038ae089030c4459942eb8ce20bac255430b8bf20c2c05683f086fb206424041f792623462099d4ad08fd015617a80551a1e0c44597405586fa0bec2e18231134e03e402a84ad06321f6c25f84b9177e204c49889b1073e17e4a0c88b3108901561be80551ac617ec401405586fa0bec2e18231134e1a5c18c85d10cfa1f6c02a81f71b5a16ec1db8d170d861b5c6618b0d0266204a361c8010c7907de18c805506fa0bec3ed85d124fa1f54905867d0b8608c44d3869701f2181436181f7064a140c0ac875119862c344098679089a24c426189b112062d1440d84a4902732242ea8ca68ea3185c27787510dae0fec2a3830b056e)) (q (ReplayFast.packedGroup 6 0x3afc23087cc89031a7c3eb87a524e6192465342739006350413942b18902280c596427384e6173c760812d05621a04616846d8f76350c07242738b9e3b0409682b10bf2131c22684fd08fa0dec1398681144230b407284bb1ab10ac6340927308da0ac42fc869f0fae12a465c8cb12616329a254c7b70d3654f475f446d89963e12158c8010a1a22641588749041a1a0434f87d70f4a4e14502431d89962b8a096c31d13b23b04096831d08da074c27d93dd09961a042e7941d0f4220ec34f446d863a2764096831d1d82132c34085cf03a613ec9ee85450a0611b434f87d52416220ca0e446d8d36074c27d93dd012e49cc3408acb0dba2b3a18ec46d0d0212a42e7869f0faa482c3eb87b71d8204b426587170f960c7418c8a1d1f1a52e47c5888d13da0fa4031939b14491f2e09684a90e2e11b42ff867706521a042e7869f0faa482c41e94b918451c5e6a0846c8a3312d442f446d8d0212a42e7869f0fae04b476087cb10b6173c760812d09521a0434f87d70f96146426584fb1d1a11b418c86810d3e1f54905871716fe52e45bd47178d021a7c3ea920b0fae1e9449d871729722eb23e5c7a524e63da228cc4a90b9e04b476085190f96216e3dd8a1d0d021a7c3eb87a512762faa286c5fb00de01ac28647cb8d021a7c3ea920b0fae1edc3d284cb03a613ec74685450a06220c57887171a7a4ec467247178d021a7c3eb87a5127650f228cc5fb04e604b2286c7cb050d12a62868519025a1a042e787bb143a12a461680e5096a1a743ee86df1a8248147658f3b28123e2a254c7bb0d02173c254450d825a13ec28c86811d82173c34d87171bd21a7c26584fb03a64da43eb87790f6e143442d883b194632bc65b871d1931216e6558c9519421c7465a483b8faa482c54694b086ff0dfc655450d8dae143422a883b085a462a1bfcb55196a0dfc666483b8dae308ca688a0e8e2f14643408717193e321c64d4717825a3b0428c84cb0d02173c1cd86dd194e2d3c5978c8f0702474c4ee824d22bd1b7699c83831ec9146609681fb06f63b0493985cf28ee30b42ff8273abb6146419f8158825b09cc09686dd1ec612ec38b46dd84e604b451084bb01c912061898e4e84e704b4760927304e61a6cad3446d86220c645994273825a3b049398ca4825b200c139812d0d0211b42e783191ec628747be8d411f1911b6139885a86ff154c224941684e709cc09683190d02173c67c427384e63b049398f7e84e704b418c8ec124e648243eb87b70f4a1a042e7827306fe1a043a38ae686ff12045ba4273a4e62bc20bdc2732b3104b640186810b9e1a743ef879d0fba1b7c3eb87790ec61b741338c891d82046450e80e5144204b43dd838102f611b2096ca1d01ca288421c85ff1d82131c41d8063044235045129141025a47b41f48cb482f710e4a46841302f60dfa41dc5ff11791fcead4842d0fe51b7634085cf0d3a1f546448ec110763c3c7cb8f9d08921b742a98063141d3e769618b4a9f2f17fc33b82969dc32b6c6cd483ba4e620ea644c8030d023b042e78f97191230b43dd87471439322608c86810d3a1f7c3ce87d70ef21d8c3d2816d04ce32247708cb9191e327c21c948d0702104c1bf90b09f2f3b04939885b8d02173c42d4f8583a621127c1c4fb0d3637a27a2cb811e8a0b5a7bdc063173e3dec5b24f7f844217dc2f38aa910213df621e82d699f30c4467c8b371dde0b5a240c68102be350c2404f7b887e0b5e16b95989ef3025415d4ecb8c124e4a2b3c5510ace515436e485b8d3a1f5c3d280e51d9629ca185c30b10b532266448ca69c2b177470a4f75866a3e3a1d4c44f2ad60ea218dc31b063224ca7b8ce6313293da60fd837b275e2faa7b1c31d27d528869f48a209ebf25442588952969352144a9483b90762d227a7c4c102bd3c3e15f8f0e9e9b14046f44f45970210fc5ae4f3781ea03b456d498b8ff6262c0334f3397021d1c5b94f31868205626a6cd4d16293c46a7d82911f1d35361898bc699df499c9e549af9a9a34b46cc8cee925b3144635874718890ebe49683af135d3c3e1618b2c9e071a0476f4efb8d023b966a1815e9dc31d1c643cd43190d3b7e6a1800a9db3181c3924ed3a5d60562644cc9b2a123222765d5091439339e34a844d0986339a763c43f1a65125e2948496982b0c4c60a4ec18d360c1a491c3751246279a5f4c00b19e92bc65f4831915e22d7275fd4dd0aa2356475ec20d06f62b7a733c07f014d330e2f394a6962f17fc11084ff0212561ca43855701ea2c5a494c6ad02ed076e71e81db1231246e1a089c091fb24a49e48e6719712336303891b0259213659e88fc86132144184451389de144a332c55519850bae33282ea860712c41814473803e213202ac0551199031e23980c6967b1a4459e45938136164a484c02512113ade359957480ab155c02a4a9f88a22a7a238c6b12b010de623883788f1b1354af9417f8d1a05fa2edc5db0f191e460198790909b004c4264a39947255522c9c09f0b252bc62a893af270a54246a1837b041a2dbc56fc2b92a0a3afa494ca23125206ec5314a39aab22b7c25d8af0904328e418d88209d631774a55460b887e182c3184ea5887e31b273ac5fd0b01204e2fd95da86c30224ac0410186c20fec05281011025266e1c28383133537d66fa8c168fb702943ed46158c2a) (q (ReplayFast.packedGroup 6 0x3cec21d81be99733c440514a498fd22922562c3232b8122863188f3b158a10fc4504a4f8642293a450c3b11a551cc64508730996f04fc2554cb584ca26b24d9cf711cc612e46784999936633d425c8998996712d41d845af89721d1a2cdc6ad0b3616bc64d4cb19ba22f3a657cb3d04b9211691b88a7108926d64da83e913492fae3568e7897af34ec6b283e91b092f3e0ff8eae94a31a44ad4852114a120565e78bcb17d620545eb45538aa632ba4fbc6ad2af920fe41f84bf13ed1b8e34082c30dc5314e6328c4718da0c0c6294caf8c0e0fa421e91148c7f06dc3ef879d0c7d24b62e7892c902b0fa440a4cab8676058a115c22b06b532a67a8863e994f17ec6b147ff809a5602384d1970ffe1c22652c4552795215642a8256993f3344a9781969937097400547db88763b1a0b4c7db2b9605a2596cb2d1ed5290e21f843b1485043e24b810e94a310b45284c998466095a64ac45919dd267682190870001229683b88a48e4f1c9c4ce4c8f9c9237442af4c89867e244a4ced30d0d991dd60148775018212924c6c99d1319321e8c1828f234531a604680ad815a553a1fad37907e930b62658e8c97d754fc5e84be59b32057a5e6c6810e8d260e2eb815e836b06d44c181bb14d528aeae98f5c9307260c0da8a2a91833e4446083d31e512ef66908ce307d233fa5cdc387089245fc9e947598eb2029a5cad577032929567f391ab07a646e2507ca55014d06e60dc892e932b283c4ca8f5c946f0a3c8c94989848e19123d3ca310f4e28da178c98905e2263a42ac047282a01a23edd449295e1f6c42a49d387b20f7c8d449cb939618344e943bd877a353c6aa4b8f802a009c0388be507f90ef66ad8d531aad05ce0b983df23ca3ffa11ec23d28760ef48e883c3238908f66bc823d239a0f148e043bd879e0ef48f04b3f9fce46e41e391b0935b26b41424b2f883a5602596cb2d1a920e041c28d3a965b0e0c1c28d2e943b34d450e41b5836e06d465f4b1b8b8a27420dcc9bb0372260a459c6af11652c464c1831112ed2bc6633831714d52bae70d92ff1a3212aa52fc85f14bd0fde40083f711852b9e605869e95c755f41414ae1a3f60a748c04acb9d3e129a28ac515106527764ee83d6951b0e0c1c28aea83ef130c0fd836703ed29f658185d31621216e8f5885b202d1c1638284a4826f12ac09b84a093bb27741d04961891a10b44b04a2589ae401a510d151078e4522507cbbd024e048483e49b98286395c1ebc3d7141e0f841ea83db1fdd268e4dc89a307820f4c8d649b9a3523f741e391a68e5326e47bb46e58e5212dc2608a588d831b9436080288fff0f4c1e391948ffb1ff43ff90bc8f7f1a143df43d7941e28841eb83cf201928867fa83dd23a124e649c8af5096e250a382c0a51c011bee8a18ff5024243ea10bc1af18d100de01b82710e0a1bec10b4a0f941e28841e883d32025288680483d923e928766928ce3087a342a4cad5971eed26364ca8987087a26324dcd10707a643ea4d1cfdf07763f8a4cec9a3137210ec4ce43f787ee029a446d0f7111a437c7b646f78e420a0a237c46f0ded268e21c843f13451a9e7f986a71ffd283e8e991cd07be3fc2501c051074127b61cd86f891cf239c82249dd86ce050a473c8e707a60f1c8b848e79e7245e23f1c02f005a0002384cfcf07763f42237c7090fc5097612e846e911b0f4c1e090fc9107220c1e983df20cd220e83583d920c518b6316901690b70f1c8fd47bf8c121efa41dc5fd1d5920866bf81b715111f8e8778d268f9b10e469f47138c0e29f2097c713025d1f2e9f28f048def1bdc69147bb8b8a153c6ee470f8a2e1c3a3dccadb120623923c1c39901ea3c9a38bc6931ecd1b763d287b7275e530ca804369889e0ea41b484ea8c934c1c13b8ae088c317ec2304519aafa0ae21facd8b0fc60fd40b0802888db002c5b64461855608c42f088e70515112e18980a2825b04b46a6831106322c4a18ecbcd17a22f4c1818bca85af2c6c58f830316310ac622a86911e9504b60968c7284e71ee4ad241db887a1c940dfc2930c6904b640181db1d8204b415884610d0209cc2e7869f0faa482c16b81bf0c910b5e236868106323e347b184b105ae10fc07241db84e604b42e78ec10562337423081db063a1a0418c831116662cfc59b84b105ae10fc48741db8d02173c34f87d706321f54905877903b6074c0df930101aa112c5c694b91711112e22594b916da14645cd444b972e14645b441db8d021a7c3eb83190f061de434d86dd03b62e3c2248a1f10be0ec406a844a83b71a0418c871703b612c47bd47178c022e8c9858b968dbb1a6c5c48a1f1e89192618c8f8d29723e2a230c12d04e6118434d8f4d10551206037806b051111b666e87ba88c30ac44ec82b108c23bec56744619d8249cc41082b1825a09cc2e7882b0d020ac4502437f89e62e52158c69f0fae1edc3d284a884e7200c1588ec1025a118413985cf06fe132c0df868109021a7a1bfc12d0a0211841bf86af17e10dfe2e78ec1025a09cc230846d19ba018c1bf446d99ba32ac0ed8063195111860968ec10b9e11843408c2d26720dec2368545898e41d2240cc23107620f2230cec1025a173c3408461090112a62a893391d7a4e121bfc6810d3e1f54300837f03b632cc9858cba88c31a0434f87d70f6e3c3c50285512672) (ReplayFast.packedGroup 6 0x551c54e809505761b3a01bcaf901de1ab45a38f1d15f22d1c2ff81d3006e1a6c11681090cda155c240836b0b5a345a116caf9168e17fc07781d3006e19dc34d94990902560404285ad073a0d9c35686931d2e526416f88b481df2be40df80370d36025c24c84ff0c3a03bc2ff8f1d09020d0c333866b02b22bec23c885725d6327c945822c81df228434d8037037e2be40e98499012e187427f8553095a3a240778ab902b24bacaae82ba8aa71a6c57c81d3012e173c2a948a1837e2be424c80f110060d0e27f8f1d02b2304c1a14499837e1a6c0e98af9012e00dc2e784991086134c35187d70fba1de436f88030bfe3e5c8de8c23107a243c450837b0b0a0dac33685571a2d228633e88a1077a183430483b11ad11d9634d958e89330bec01b41d395f213ec0e986ad17e22d1a0e9c03715f2074c0df84990bfe120457d83910732113469884c31a2e1d9224cc03715f22d240e99273037e1a640fd8d31271624c41c880ed0eca007c04a8c09068601a415d849902b20b7c472856f05ca095a3b2c3911a061ee21b5c5ff16ed074e01b8af909f606fc40181d30212199c5f841d39f2e13eca4c925d03a6560c61c8085073a0dac1b389051a062fc20e9c5ff0cee074c08884cb26d61d949129581010a22d25bbc1090ab22b6c042958096cf56bc5dc4b5389f62fc25a4cf8315f12d1e0df880296470c445a34b1d809232d247ac44d098e2eea3c1c4f711ea1e0a583c321140d104634c84ef08222d9c61a4af9837e245255fc66d1e6e444255bc4bb156d2ae622683911a2e2a7255bc4c113792a761cc83910f71297e27f801101ea30e2508c4ff284927f627f8359032e066c0769296936741e4048c0912655264e5cb80a29213076427d93a28aa72a9ca648552902b26cc051480f86aa056478e47f782023c9a360c6c1005219c41da84aa845b08b4a344573889a48bc09985728f074e2c498844d098615ce2218d1701ed154e54e867a882313bc78a41ef8cee22ca0dfc2f5006d01069398b48806f01042e786770d3600dc0f784ff025a34140df85ff24a215cca338bd908220c4c5e58bd117b61fdca4e44118aa610422b9cd051975154e5a98b1e83df00dc02085cf160e07bc0df8f9717b2018c2a98313102a2f52208cb1913262c7a0f7c12d183224440dfca8b006f01042e786770d361a0458380370bfe04b40df857309fe3414928869f0fae1d8c03189011fa635ac12c807315f60dec3c181ef1c7a10445bb8313188507be05181ef062631123c1c6810d3e1f549058783101e0c4c5e190ed2711203e63a8c5b18ca320c30888d48f07028c1898c7a8ae704b401b85ff12020994a4c94868823104420983e9087633ea0f7c62708265174a5941bf972600de58386810082173c34d8037037e341433d869f0fae1f743ef87630dbe1e7454e85891d620dec2f881ef06260c7c55d89fd156a297c25d8af883df173c06681db13e506fe5838037025a1a042e7869f0fba1f7c36f879d256606fc33d8313063e2aec54e89fd15722adc55a858928c212c45088aa6837f04b495985cf0d3603344f98aa1153a15cc553868f143e3cd201bcb07008204b439f868102da173c2b086af09ea242491181bf0f0619ec34f87d70fba1d8c36f8a9d0bba3ac41bd83910be200a40f7822f006e0c4c55d8eef0976203c31fc28f230100de06689f3290618fc6b3803722c906fe02084f50d5e488c58386810b9e06fc758867b0d3e1f7436f8a9d953a0c4c18f8abb157e2b0476c8ab4953b028c06689f31db22a722b9c0a3019a52744f941bf8b9e2c1c02084f50d5e488c484867729320b240df82970ae632920dfc6810d3e1f7436f8aa70cf617c458e8313063e4fcc0df95bc963b028c76589f290af2c0442b4b0780822c1c256892502592c1e58e804109f619dc59185ff065204b435d8159160e0a9c9754b939f2e0102591c041025a07645c98b22972f0c7c4fe4b9389f637525b2c31516692d860ec90549647010409681d90b9e2c7433d8b2306260c7c5538f1115812c8e051952b154d2c767c1804095f713fc0848f372b0d2be621e8f3527fa1a3c57c4a5f887a52749fe8afa94af0c4c55c4a11ab7a2aec55f868f1e6927f61898ac093e72a4c18a8b3093672e24a958b8c819b033454c49939a3a2cac34e933d293918fe31f84128f1f0c8418989fc8aa72c7c5938b191646028c2a98b1c8dcb02c414546698d2227da31fc43b29062d821d7cb6d08762dfa080c4430201010648a85cf0d3627542ff8fd31202018c15380411b3a095c17f85e7142203ec334884309a618fc1d790af051e42da334ca11122a27542ff8fd300820a9c03189011b3a095c2f382ff0b9e19dc4598669075e26cc3f2869d0fae1de4372832114be295a372cb8910be2e5a334c91513aa24040318a1105fe096434d878f132638f44f983210dca19a24f9c53517091e3e4ea8063122a240412c85ff05fe284433b88b30b9e1a8c3eb877913e6028c71e878f170a217c5c94a11942224544ea85ff1fa6010415380631202367412b85e71429284648a89d50bfe3f4c02082a700c624046ce82570bce32ec17f85cf0c7f096431f825913e70c4c1908a131c7a284231fc0a31c7a2d944ab8b9f13e62ddc31f86a299770a9c03185ff0cee4b3c795861d1da52b1656289e896cb2d9425d8b9e837f)))) (q (q (ReplayFast.packedGroup 6 0x24b473493388f4f1e949d38ab30c2226ba367c123056a4e04997882d25fe24240d380a68acf1b3c2b34759980212ec5fa45d5966e12c45994123922a048c1f7c5d50ac2057a091c7a707de13f433c812313aa180492886938eb21a4a3c7c6050db90fbe1f78fd7024615843c78d6d1e061d621f7cfd70ac20fbc4f586811dbe048c349490ba74e057a091cfd713aa24fc3ee87a70c02048c50a8601055e2bda450c93f0fae15443db8ac31c8253122f9c93f0fae1e9418f80a30aa24e14550867d0c1217ca1f7c78f07dd1e9e2b087a690af0e1465947a79142215c3d348a19366215e2e788570642228442b831700360834485869f0fae1e942b6838308d9242e3408b12919b17842db48578b9e006c10688cd0f1e1a0442b48cd8b9e2784340801b041a215e42b869e9143006c106893f10af1f5c3d2856d0706057a41fcb1d2b0111ae1c3846a80372454077801b11f51f9672f800a87df2c4c18b89e080370bfc00d83ef1b9a12fc49089e887df173c1f780ef00161a8c7eb87d70aa21e946f289b30f4f0c4c5834615856a178430a43ef87de03bc47d43ef87de1f9425d80ef0f4e0bdc0af47a787de1f9425f89210f4d1f963d3801b1bc51e9e1f787a70976242a3d3c01b1b990fbe2e783ef0eb20fbc349c9fb062e2d0a1f7c01b0d260c4c19089ef07de281c9d587dd0dbe076c50a43ef80361a4c19089ef063e4eac3ea920b07de0ad43d389db0bf61d5446a8a408d2726cc34993ab0fba1b7c51c87d68d274eac3ea920b07de006c15a87a7158a2dcc2fd86928f4f4eac3ef879d0fba1d7c3eb87630f4a006c07782f51b9a1c7e1f1815e8d271d5455c43ef85fe0fba2b3cba7171a0c0c5bf43ef85ea173c1f7801b064227bc34d883f01de1a8c3eb87790ace21745298a4521620e043d345678d36006c190883f0d461f5c4f78567149e09cc52d456781de0c8435187df0f3a1f743af87d70ec61e942b38a3f07c628c22b3c6a30fae07e49d387a687df173c68e801b01de1a7c3ef879d07de2e74689895516ea27c40db853b08722d8a03ac20f00ea416229ac5352a1910464cf89a90702263a178c99b05e10b2e36b907b0821006e17a82cb10ae03bc00d898113062eb2165c01b01de2af200dc2cb09a20b2c00d80ef19cd0b2e17f82ca87df1c7c4f5874713650b2e07788fb05960c4c190878f0fca35b45e68a06859726cc4f4871113d509d64af8b8d0e222dfa080c31f0d25006e1f782ff01de159c4508101119a1a7c3eb87b712320c8400d8a7114de2914a5b8a5c80370c84466869f0fae1e943ea84f7095a006c1659384803729e413a801a9233159c45088cd0d3e1f5c3db80ef05fe0404051891917522dd4a5b8b9092332284051856710ae233434f87dd0dbe1f5c468855114ee4ce2466c8d1181522861f782ff0e3e1f966b684b912411c7e4f484b913d5159e42b80ef0fca1a7c3eb8b6d0e3d0fbe42b80ef07de1c7c450832114de159c53848a19752028c2b3cde1051a24621f7c85701de228435187d716da234435187dd0dbe1eb43eb87a516ce0c841f7815e85970b2c2b343ef98160fbc99c88cd2a12291a1f7ca4915060fbc53c4b678d461f5c3d280a31e222dda53bc7b7136629dc5b34b6d8f4a2db41908a7b17ca292a5b6cbb517ca2dea450c0ef11f61a8c3eb877916da0c841898d6d1142281a5b6c9eb0ef222844d949118566336242bc5cf056a215c2f089d50bf6259c17f870b182d215e15a80ef13aa17ec4fa896705fe3674385825710ae3cbc005839b1dd2244401381bd0e13239c147870890af0bfc15a8ee90c0a215c2568b6d06b6152c19284f7242226625b6c1cd03c22fbc453808f086a00445c948579dd21814605869d10ae0c945cf48578fae1e9490888570eb22db25cfc5fb056a56ac0f08b97977e09925c9c7692151286e30c86c70dfa286c2a345538ac2154a066cabb01990fde01083f686d313c41b443a989e20ea25a6c0251c8d08fe009823e967719e4a36445188a23d0a3c6c6af169a056435684331a321acc6f6437981da0de2140c28119151d1633c8e9a8e5b100c3c64529855e2cea104c6910411148e2948522847f007c3964239847208fa0b3c74502cd2dde5bf8bb91b3211b25b6cbb916fe36645b64b71a75e4f4c6c74b499692065a5b4c69129bd2d260cd80c320f12d1e9fb86c8963f35cc6c087251a6d2abe6308c6d0e4a310250ccaaf16f51d6619083131431143e9c0850f0eb12bfe1898c3e8fef24fc3eb827302d30c4c626410189ee113c08081690fed09ce3d2827292430c8449049818626260257cd32520792bde77486052b292bbe49f87dd0dbe1c949088b37066a2c7a49dd50912762d7255ccb7111ab4fec46a45af970216bc4a94a398f4a028c9d785510f6e542451c8b68955f2e8c1818b8894ef1edc50a8a398c1237ca4f4c91f062e25224d9c9e9062e2cc24a2d49d18d524161a982828d9f0c7c36748a1870e534c3a343e39b320f8a42bcc3114ed0fbe306939287c712eca1f843907065424282840d07de0f8a367caff15de0c0c57b4273870e09ca349c945155e2bbc57b84b91799154e1c3838317d112661c3856c86d712eca1f43438d36287c18f8a38845b26cc48441d39c862f8a038c06d00e213a2077c03700c62d1a04ad4a90aaa19dc7d485dd04623ac417d86b10732) (ReplayFast.packedGroup 6 0xae05f81230056074412d81b304ea0b5434886cd0a060b5c3408a8a85af1e6c06642d586aa00aa115c11701960b52043c5250c364eda015c08706a600aa07ece1b172900ae13a80870676048c050850105fe00ac35a80fd0102106c67b822b0246158416b94d71dfe0b5216bc56120f24c4c16ac853192908ae04086fd118503f628082ff0dfa0cec2838197018629b4ac1929705aa08aa015c0bf0d36210c09180a104ea021c37e8501020e02fc07386ad0d7600ac04086a30fae03f430286dd132503f671086c8805714041a4816d0d36141c0cb80c314da03f401584d31082373c71688751cc9021e13a80bf024602842b0835b04a60bfc12882d7010e1a6c0af84d313b90b5e1ad82ff0a02141c0cb80c32b065794488929705ab0fcc00442758246028405f827505aa0744300808b1fa608341a182d70fad0d0e49f86a30d3e1a043ac42d78f4a4e140518569062625cc62842d58246028413a81db8116140430081da8567560c215427584ea02fc09181d11326096c1598aa70cf617cc4508f7515150ace05f812303a2096c05085f9017e048c4c985010566302c34e87d70f1e50a213ac275132619ec16a832529162a9a16ac0bf068609d433d89930d461e7c3048aa684eb048c05080bf04ea0ace2fc85010d360bfc2f0834309a63c8478f86ba84eb02842fc82b506b64bfc312940284b71a6c40f831f1ebe12e425f8b8084232d9454b40bf814202fc09188330a22146c28e8911265e33dc040932a817f048c0508501017e022c30081d903b70bfc9918fd2817f02fc0ed831f06262b044508ac683b7048c2b080bf03b234740518ee5102902fe09180a103b21cbc2fc82b5280621ec99740a1814202fc09182ff095a24942b087e4817f02fc050825b0246076c0808aff062615846238c450712002a0edc0bf0142096c35187d70fba1b7c10882b303b60c4c3eb87a50ac209d463142b38f4a0c4c2b08c7b04eb542400542118202048a05fc0a10d461f5c3d2812304ea0acc15380a30aa24e149d782d716321a041bd803f041a099c27f86790faa1d043eb8b31058616c4223836309060f8c1ad83250dc60b5405f821087c71c84334828285af028435187d70f4a028c35e85612a1211b2159c9f304b61a8c1598aa10fba1b7c16b81db15310b5e050825b0d460acc3ee86df0fbe1e745508315166e1a4479a42b38142234413ac0a10d7a1584091825b0d461f5c3ee86df02020b5c3408f331432076c5b793a908d9040627d81d91ba90286080827501423434091856102be49cc55b40a184ea02841598b7e87131a8c3ee86df0c15028612d810104ea0e241f186a30fba1b7c0ed825b020209d4050838887c70c4c64143898d461f7436f8ba703b62f0a159c313189509d649f87dd0dbe09d4159856102be0c7621f860f0c610ace12d82b316f60c4c62342b3927e1f5c13a87df0f3a1f743af87630f4a158438f427584ea0acc0808389063a048c2b084ad02be114c26080f112dd0c76091831d023201021c4c10107c62bfc12d810107c630ec1c4932687c7040412d8cb917450e2649f87dd0dbe1f5c3db867d2b6109d613a825b02020bfc1f18389097e12c4189896c87c719f42b0831318a63c4449643898fee2bfa13ac25b02020bfc33e8275071212fc7af4389943219f413a893f0fae15841c4890b16dd0e2649f87dd0dbe359c1498aee85672a9c08082b2863b15847a78952856715840af893f0fbe1e743ee875f0fae1d8c3d280cd07c60acc18f95bc856724fc3ef879d0fba1d7c3eb87630f4a246418a8a9284eb16bc5b941018202048c116c4c3124904060918101054e4cbc17f822c81cf36940738194845b15840af8325024620cc28190ab133209d435187d7274e0c4c62b410184b6158430181230202137c45e883302b206bc951822c8203048c9c088330a0604041598909063a138428780908203048c17f932f21d6040218ec1a9071102464848091252d0406080827484b7158412d81230ace24a427f800b0c2a0c74256869101b50c7654586810d3a1f5c3d2831d063e2334a8495bc863b028ca8489f284b7096c2fd8567194e048c367873f05fe1a6c2b0800b10860c74340869d0fae1e942a98747270a083440b88668e8f1a6c421869d0fae1de43d289af070a1d1c8cf89a0863b158418e831305ad096e2b0869b0ace1b3c17f86bd0016210c26992b504b6178454586810d3a1f5c3d28553063e2a349d788cc8aa71e94051893b274e2dba12dc5610736474c8c78a8d0aa639a41c2825b1a591b3e09186cf0acd23365828d9915d91b3e15a932f09f6286c6e145678ace048c15a86cf02ee056497f92eb119a1892367caa70ac21b3c15a815f124e2a2c9c48605284e4e2418980a3062a4b92493c93f0fbe1e743ee875f0fae1d8c3d28919063e2b04a848ab492332cdc1f18b308d9f048c17f82b50ace4cbc367817715524bac95192ff00d218943d3c5e111ad1b3e2b38123056a4cbc9c0882d1212069c493822c8acf1b3c09182ff0d36134c2b0839b0ace2aa428685fb055e057c416864500d2178477486f9086a1892367c56702460abc99782ff0ac2143441692ff0d9e1cf612685b68d9f0abc99781d909f627d4132873d29b1159e17f82b50d9e159c2b0815f0d36210c49f8a8b0fae24649c48605284e1e9a48cc67d0ac2)) (q (ReplayFast.packedGroup 6 0x37c31d951f0a8613eca0c854901be0aac049863b1e120e6c2778b2d00ea10d4914803516be072c07d80d72186430485f87fd07b6338a116c0d703be449a06fd4191e12150c27d84ef0d7219142e185eb0bc2037c1cd822d04aa1be2116c5430d72191427d94190a9206f400a822d0a861ae4145854309f6138206fcb6b1a2a338c51e8cf319fe346c06f8b9a80eb08f46618b6b1a2a338c51e8ae9165a01d201ac00f003a20e4471887311da03fc06f87fc805b00b401a8f5c8413144430084f90cb6195427386cd034e08240418e2320aa02cc1434079805a4ca4379807887c711e4ac142d98e9a0cfa102c3e3175d080e1028203107908162e7867d040608a434f87dd0f5a219c60f4203846e090c17a820500560b641014205860208141c442c380265762102c301176e0bd459486871b3a08ec11b822913ea240439a8bc104062df4051854f07c6181c2cc87af0f4a36645b5420385ea367418082ff0476090411b824304522ea45d7895516422b944168885175a1a7c3ea87410586040c119802304060814443887b15362ec414186911676535448983551329221e133887e910b0bd46ce823713ea21fe0158a3a905b0bd4015882c90f756d459c486791d6028a16cc0ef006e45dc239823285870b641618b38905b30cc5d4479f8f3e20b41e683c51f2920b68a283df1f25024604889d4903f03d440348158b9e4842270c4e1286d010634d80408fff19dc3fbc6ad0b2901060208a1e82af055c61b47ef89fe05fa2edc48d0bb51f969a28d1a8ad70a9c110856a836306c49cc47cd8aaa177473a80ee8f93173ca6246378c6e431a3c5d5890f151e9e430833d014d0896112821d00511e7e5108f9a8f37198433794108f1f07f446440ab81564fc23c4c19b032e030c53647618d7244123afc0530ffd083e1078b288dc319dc370475981320cfa3a6c1a1034637fa311d5330c451d1e4de8965065e25fa38fca5513a63f8c1e88fdc8dc70f7c1e28fde8b63066c2d881988dc317f490b46dda1423e5408e90e0806f00dc367c39322ed1a9e15382210e9119a66ae80368caf006c1d1461589ee151a301cbd70f1115c6301944486c317fc56d857106c101562128029044a0152305ca35148629a2301c6a7078e0f4c8e145858bfe156410e85848be736d42e845d58a0a49d442f45b1833a07aa2d7cb79050515ae3a480ee8ad30964a3f4497892e30945a040d3858e034a2b3c4c30401154e0d9948c82e705cc8f445258a6e4b54879451d9a1e2afa287c56f157d13863b089de892f0c441898b5688db210c2698b2d07360b5c8e643ff97c60ffa229c4ff01ea36fc8884447870a2dba215c4b7233d106e2b5846a87df224478243e3978217145db43a39c6e2d041908a1687130e24551831516810e2618f888686c714dc3e486308687334c18c8bc085af28746be87cd1a490b5610389ac8083010425f948084eb43b4051425b8e9a222a069c45901a508b6055808e8457232c726924c8433021452f420989f25304507406f80de33a20edc3a11406536a087c02b025903f604585012602065c06195830ff503c66018c1e800f086410f800716f102fe25892fb20a21752015c3ef00550286348844d021d020629292768057048c050802b0cf202040458601017e076475b92ce817f048c0508501005619e4040853106861f5c05f837b0f4a4ebc09180a10a0200ac33c80810c02022c078819902aa195c35d40f181aa180404580a324b615a205fc12301421fec040c02b014203f40408ad106aa0562040c12301fa076404083430fae1e9405f837b275e264a05fc0a100563e6407e812303160284280842b0056048c0508501010203f4226847d028204c40c5818101ea03b439f86790d6203c434a830f04122d1405f8e4303b60edc24693570011076e2b0815f278a20643028503111a268c47387ef05a6341a078c12301fa028434d802b0ac2057c22685ed03b641ec07841db8282097207ec02b024608b407e4107aaee129207ec0810056028409180fd020e49cc0ed83ad105a2b4403487a6820f02041a1810704130c9455385f32422264c30495ce81fb048c01580a124e6076c1d6808104120dec07e882d15a201a446b82532af503f607e921d0685082604081230056028493981db075a08244168ad100d20ad498b835a841300ac22681230142140423e856102be49cc0ed80810cf21a6c2f6822b25fe4a84104806911ae09744128e43077108ae0408c0b02460284280802b1d12041c34e42098cc219bc33392ff254201a443f825c83b703d4a6d410793262a9c2f995cf0c121e7a07ed3d3275e2dc42f98b04817f221433940818142048c04081d9192620cc82a851d26550206091873f0102075405f8691092e1b32078c00903161b8205fc123010207540e881c5005619e439f856114661a4424b8b3d04562062040c0a1024600ac33c850117d602041ad8691103a5794827861b12210206091802b014214040be869b0ac20cec05f80fd02be03c44298e5f19ee228c35180810fae141c3db80ed19c256a44be83e70c0a54044c940f1889a05f419d80bf0cf214045f582090bda041c078907901da141a083c501032e228c20f870b195d03c6280841f288102fe28080f11422065420f958b0dc100ae09180a104ea00ac2808601020e4dd431983a303b5) (q (ReplayFast.packedGroup 6 0x70c13d82b312b9070e13d895d0602252c4a7894d03860c6a0f7c5e902b9010614c804104b6256c4ae830b12aa07bc2b3827a83df25744a6825b12b6175c4af8953097610fc1b080a2808301044aa830b12ba25440f7894f070e096c4ad894d073610ec2e983231b2a57e2191c04112aa0c2c4ae84c900822554185895d12be25440f7894f070e096c4ad843b118e0ca2020c29912ba25340f7825b12b601044f44201923e0c8c084893283df0a644af825b12b62574185867d12aa25340f791610fba1b7c0518609040227a212dc25b072f0a8c4aa425b84b6350449942a386160a8c4ae432992f2255a185c30b00561f1a185c2f50f8d070e4ab82a3080625748bd81c312a90a8e4a483110602252a14cc3010f8d09ee4f4894d0083253c2eb80410fba1b7c9c9860504f501062eb945f0a6a0104468893f12bd09ee4a7843b0bae03bc33b863504f6252c05186071d96255c4af868f0d92209c28189470d020a643a185ff0652254a13dc2a3044224ca100c0551266175ca5a8631129610fc3ff895312be0764a9580a283df12b41008534805b17dc0f7802c811b4e7448a402d8bce00b2030cf9302363db2025c88f12a100b6a8f804b072e00b404693ad0996012c2fb863d0c8a0184185802d011a4eb41cb854709ee035c07d827b099e1f62030c5f72282512403044cfa1a243341ef8f548997132c26787e907d20c845be44cf86422e62265ca8114c20fa452643f1936a273a1cbc04b01de088413d86770bee173c46b951513a90c2e265808d005a152213dc5e7011a012c01685f713121604a538557008e18541ce408da1c6133c28b80971a821382025c5e7005a012c82a84f927821cbc82085f70615012e2678097009652a42fb827b015a04241cb808c84f7012c016872f0bee52a427c8427085e179c45c404b805a1cbc27c85f70cee22cc35d83f101d209ec0258644805b179c2fb8645048a00b229ec04f01ed00b62fb85e727f200b45ee44e1856a2762016c5410a7a00b2267c5e52a3d12e633b88a8809717e42bd85d929c6012c634420f841e3012211c4510d2d0776280860103b907860f081cd10c2029a1c9cdfb0726043455f441b81ae278a204c70b0f11101e59f86e3235a0f347f143f980aa070a1c7c3f9071e03bc1108aa087f328541c7805515410fce17a810e87b7028c2e79338871f2eb41c782f518450e3e0158c2286eb045c0658c9486c31824a2d42e78092030c0c380f6857317e432042b38aaa0c044a58ba106350a66499825b862a2522102c423040905a60b48b80849f388470e4247a3b241b420491f2847b0c7c49c422d89aa100201cc2990072102c12d4225844a270c4e242258b8e2c6a109ce5d09a507b67098e110d7507760458cac8387088407741098cee17fc0748221021245dc2128b2f0d75067e84890a121263d1c85383df04250426084819f00aa070c2f49126838704242ac85e90442018c07485ff0dc220ec2408361033e04b42d68b4c833f156413289008213088407485ff0cee04240cf81c2839f047439841cb8c6e3d620e1c6bb083a0a2a0dec0e90dc1067e153817180aa2452074c6ad0cce018c6a093ff0c3a056406fc25325d5015633b808b00aa3adc1b240558bfe037c0e181cf00aa0884280808b0332412c15c86d307e63d04ac0405581be17fc3fd838f0a024e1c07482250e92094c02a40e58442560206fc0df004e009400a898a81bf088406f8023011619dc238859481bf022c2ff904b01be3cfc28080e507e61fec1c9924505663d040cc40e58bfe19dc14b81ec81bf19dc3fb86a70cee0d948aa815881571a142829512812731dc1898bb680eb229c4b34035899e150c27c8eb30a921acc754807509f637fc6db946313da002a016c54309f650642a48035003602ac0728093005a06f400080df2182434c205817081bf06f40cf80df0c7600b407280930a9250642a184fb006a006c05584ef0d723c2485d87fd19ae22dc25c89870396077405341bd8a92150c27d9419006a006c78487b0833f00b407280930a9250642a184fb006a006c0558f09086205c43d887fc82e328bc5ad40dfa832150c27d8035033e006a030c43127860fe49ea8027002a05c2016c0e501261524a0c854309f600d400d80ab0d72037c2778f090c4e14b43f3839b17ee00042bd81bd0b9e434486b8f5d005a101c03084b919ad06f600090d31eb2433c3f1886c81cb150c35c84fb283200d400d80df1e1203941cd80530af626e2072d4190a861ae427d80350036037c12683d681273c242a1854909f603944f38b5d01260dd2072c4fb17e613ec491809383be039201ac035012617ac2a1819f8d72091432240df848e093a049c0df1e1250640498561165a00d4106854309de13ec35c8549045a067c9ef8577064229820cfc77d0f5215b42e18645224e0abc27040df812600d4106854309de3c24a0c8b9916fa2e2c06f84490836028a049c0350a8613ec0498baf13f20c8c1108aa281bf3c242a184fb045a1522049c54309f6024c2a184fb1e124f7c2a184fb01be0c8451e40dfa832150c06f84fb07020c8452640df806a150c27d8f090a92449c9ef84e10642077c2db892f147a03ec06b857b1279024e1908a7480eb06f4346802508ae129409d819f05ce045a01ac5430d7200d42f394a70b023ea47199162806b) (ReplayFast.packedGroup 6 0x1ac01480e507ee4a5a072c4ff00a20b14163805300d600a41c68367135619ac54e80790d32065445680da8113014416282c700a601ac014838d0cd62a7434c84c309ee036a029c051058e0b1434c844d00a6022401483671755022607282c5058e014c0448d4481cb0b142ff80e48113113427e8601270e108a029c2c500f211e423a819b095a1314029820d04420e8c00b88fb26c63f5a029d5810c02195a028c079058a013c0288053009a1d7c0a686b9098a066c32b4079858a1a6403c800f1262013c0a684c703d2022411c8053009a09946b0828311e20d5c0f541e9858a01e4027814d098a131c49885fb0ebe1bc4024807d010a084c592852881130b1403c804f011201340f44089858a01e4027820b029a13143378b010bda131c498844d01121ae4a158239008e0b6c52f88010a7e0bd40f54239858a01e402781e881130b1403c804f0ebe07a2027c44d0c0202242cf804f2b01082e1628079029a131c498866f03d2013416d8a5f12c2082c11c82f5278a54cc310420b8dd6082c8ed82ea85b70b1403c81e900a60534262865683d301e449882c5029a1314263844d03d2165424141e989fe0bd40f3414d802a003c22681330d7213fc3af88f5247e36c441f4079858e19ac34c8dad0b2e01e426181fb09ee2a7406d4079858a0b1c2cb802906ba19ac6d6866f0d32113433c82f503d21ae42fd85ff0382079ca99816d0fde0b7c06d814d05b635840d18801033a10a4a9b84e107fa0d9c1b880050bda1c8403c8c23107a1824665831904e901e680b912b20da47cc123807923fd0d7e2fd85ff0bda1ae41af42db858a165c17a81e90d7207040f386990bfe19ac6d680db029a12b43f782db05ba0b7c2fd8b252a660b1c01481b3114e07ac141824d134e001430f8913121e0d7c93f89610a06216c29c88ee86bf12b4002890f058e30e445682db0e3e0d7c477883d0d7e14e2177c2c7058a19bc33586990d921b3430f82ef09c107a617a85970cd636b426f81e703d2486459288c50be516662f682808b2f165c17a878a8b2f00843358dad271607ec27b8bf113fd165602780f50cad15ce16383312a6e4a5a285c70b0dca01a223dc2f5122906e601491bd01ed06d6090862c812b06d40dc402385f6008c23c80fa80470bd404a802302260b1c34c952680470bec04a81130d3256b45a68011132e03ec00e802508b2008c3ba82c7035e340c25c8e3b1b5a572a04ac2fb01f611e423d857305ea0254ae5859504a21c2c28589d88b2b0b1c07d86790ae6044c34c95ad08b2009417a801d0022008c3ba843304620bcc0d78d030b3a095c43e89d88b0314843a8959a8af71ab42df89148a731a8c3ef879d0a720d8497e456786260b3c54a80dd0615158e015882e88ff110c91f837d86fa159cae58e490ac5110e221847e88570e04215446b8b421934235437d889a542c1be84a68aef0e6c1d0804d0a1515b6020831305310df6065837c8ac7158cab0437d88b20094008837d247d159e2269295247d110e22180fb077255b422687048ac7004400a9553022d11fe25f80fa86fb11fc2b7837c8a932be41454541a3ba21c48fb453f97920a0a277c24d048a190a112c225139214fc4df44bf889a226a22fc74d145911062fd85eb27b1102e05185cf27090e2e9448bae8073117c0fd803906bf47648fd83d3202e09448d28241051e461201cd1d909de47ec01c840b23d6338c66d8533097e47fc24691fc8067002c002846f0c3a17b48f591fb23b239c41af875325e21d3c3b984410a5a150422f838b007200cc2b1454189a6210c8fe4513887e4ea49d2429985320c2e4bb8513061625c2297c9591db6029a289c97700820c7c3e389210ad624d2288c31312e113c6020831312e90166278867509f21804a8f9251233a0bf4180825500b2246a278c319060224da277c96b00810cd619a949089d71e4c2cb4039877600e2040c4f3010108fe011823e89d30e3c5e044e18d2a1b02267ccb709a5132e2da8c2688bb115c565445b80aa1c0a04ac0630129113e744884287eb13cc1fa44178a9e0e1c29741098442042407743978bce16da1b0c31304f506fe97e80cd072e2e9420b802b173a0d8411081be86c30e5c97e8ba5082e00ac1b08b9c882f0bd497e439786024bf21b0c1090199059e40b82830d72059c81e43098cee4f42165c5cf19720e3a109c21303cd09ee1658c6704f60ace59b8321141a0acc60d856b019900de1658c6704f6224c59b83610612096c01b850f1e790d8603192ec8613088455d427b966e09ec1658c6718c20bd4184432981ba3772191cf050f46482c19b8f6086132cdc015827a85970c0460d82b386322cda13dc3191835075e30685cb28a5058e22784f109d6105c1b4408782c6144404381d7011a04b20ebc74b02c6021c893416386124154428816304f6075c165427b82c61c5c21886d68413005c102820904f6024a151c9431546037457a427b81ba0892104c0171aa1058e73e81a1067e021e043905503b22752043c511273a13bc0b180870f01058e5b0816309de0824298416389de144413d82a309ca0fec012851302c50a8e331845d19561b3213dc51109de57142748b4708b6486c6cb420f841e2ab212dcbf901dd08063858141032d070eae489fe80830a8c4aa804103861ffc10041c3872e070c12d895a8387))))) (q (q (q (ReplayFast.packedGroup 6 0x37d403c867900ee1c2c20c86bb02d60b840ac4077808600fc03c86790d760a2435784710456392492c8426808700fc02180770d5a056495680df1bf210a203bc6b1054e0a141458e4d0e16014e0cf8c0e8087010c35c860105ea00e42268483009e00fc33c930700f20e7c026938b05fa1a64044819b033206740f58ae28087010c12982848093162c8884043807e113433c886b04c900fe027803900f20bf434c844d0cf200fc2f685fb05560a14145804913ee010a024c2f502b24a4406f40438d32113433c88e5040e157c00a8dd1153e4444056808e807f00fc6d68039089a00fc2cf807905fa0534021403f80720bf4226803f00a617ec2d1804880a700fc2fd803900f20bf40278e4900a6010c3af814c80a71a6433c8c8f11c901268888088807f00e49c5807905fa013c34c844d0cf2001402188e5007e323c005846f222218748fd801b05ad010e22686b10d66235c24180470a1500fe01c8079009e1a64226867911ca323c8888483007e1ae474f8052807f013c472803900f21a6422686792222120c12e86b90a160054029403980f20bf40278699089a19e401f86b10bf623940248039251a010c2f6855f27c23744019824104b900ce00285ed001600cc237861d23e6476420291fa808708c401cc03f0c0217ec03c844d009e1ac433c8039260e27fc03b8049008616ec3e787d104ba2394310809f061e33b203bc039007e180402786b105fa2394129806f061e0bd40444043807e180403c844d009e1ac433c93071a3e27fc02488e505fa1a6400584450086326c2cd882704a601bc571830f0eb6006c0694043808601a438582a915c500e601f86010bf600e403c800b0d621a6417e80490bda19e435c844d0502036c456825d04a22b8a01cc079007e1ac434c82fd0bf617b433c844d00720a04571403980f2013c01f86b111ca1a6417e86010bf6012443786b904fe01dcadb81810c3a00142f6825101b622b412e846f007101de30e80050bda19e41ff825101b622b412e803308de091a024c679089a1a640278079007e1ac4472805105fa012403b859d050101de2fd859880a33a7c94680770abd01262268699009e0bf403c803f0d6218042fd88e503ee1ae433c8e9f13fe11f424a884d12c2012413382f300a2157410382c307722fec2f68005050605b4052825113fa07ac0f2803908de220c0eb86fb031900e68a9803920d9014602881b901da0222024c6791d3e004c07a80490abe006c03b82f3224e01461328904807f03940b0803f00fa142c01181b503d2013c47280790abe0edc2268679090200a407680c30d32014422684fd115e108424680b683d301f4027803f11ca058433c855d1eb631fa0f2cfc9052a3ee20ebc3d315c106d603e8699007e113433c8f5b094d0586027803f00fa1a6433c8f5b08b900fe03e850b004607ec168844d0d662ff46808b0f08fa00fc0b0802706ba56049908aab0fa602f438386d503e207cc6078e4d18bd05862268161036a05640d792d6836b1abc34c844d095620d492c8159261e0b840b58c7882c31abc34c8161095649640ac81a585c21b0a0cfc28f18f1058635786670d3212340ac82e110121702011c48100f2013c34c844d08f2129c40683670a0610ccab6839f00461ab435781590f6a34640d788448047113433c88e50c920c3c011405180a220fa0a6c14d0009044e1ac81ea80fb044c03e80f50a164c3417284df181e0a6c4e0407d80fa039600980492b01022600d912680fb044c07b4079809e17fc07488e50aae0884240808902261ee454e858700f2012412995ee80f3013c07488e500f208842ff84810112044c54e85570f7224c428e81150ab2113425c82fd247e19a424a95810fb21c2c03e81e505ea034e04a88c0811317fc02780e911ca01e411084810ab2113425c856105fa099c33284c30112361c33480e5073215bc54e850b01a60bd40d282e104ca069c17489ad11b207ac0b082d70c9e067c4528b10833f067c8708f95229604741f841a5809e17fc07488e500f2088407283990a1615bc3cd8c1681cb013c22680e90972088404486690bfe120417e8afb05ea449a044c04f01d22394332847717e101e608884c70cc9014e2af8bcf00a3004c16a404f8cde01446cd82fd05f601e402780e5048a014c03f824b0169014e03c804f09fe022407a82c50fd603940288ac900a607ec335844d0cf238fc16282c70fd600a41fb8069048a2c940cb82870ae60cc494b81a50bf60ecc1da82ef08520bd4002890f0e52308c3e381b506bd0396044804f01ea0b1416380790fd600a40298699089a19e40a681d7054e0aa41fb80e483af19ac0eb870b15c5075e16e8256829b17ec155850b182d039602786790cd6113427f808901ea0b1416380790fd600a402980e509be0b7414040e58d3219ac16381970ae633841da8005092e2b8c1508c23107a075ca298c0304e9013e04482c7058a03dc6d8804f0cad0226028844d222211ea029c051058e0b143358699089a19e417d824d00a6013c7cc851901ed014e129824d00de0bd402982c5011217ecab84089858a17b41da8903029a258410c891480a7014416e82f504a60954384890e80a30bd448a808900a20b14163805300d600a41b389ab089a19e427f80e5022a2004a9b88b5066211e4a3240e580a601fc02882c5058e) (ReplayFast.packedGroup 6 0xc4c01b8c6d18e2251462040ad85962ec201cc48505ae180c440803906262ca405187bf178900e66248c7d00723172054c4850bda0974249889f0771011623c84ff24e6008c2268453009e00ec0768021000e19e4037817700a217fc24282a706b6062c6b580a1008a097429f8493113e21a2050c007089a19e434a8c970592390c10385ae80a300ec011844d08a603b402880a9054e0282054cd6b04ed014601d817709fe11e40118ef924e61134229804f01da008400386791ad60114054866f0cc22b6c242825d113e014443493ba8153001c6b5803b02ee11e401080a9090a00ec0bb84ff08f2008c77c9273089a114c02780ed0042001c33c804504ba124c44f802910d24a349dd40a9807603b4010844d0046114c00386790b0a15fc01482c929c20112050c007089a19e434a8715059207f42f7406fa4e600840038306809f050403480a9032d00ee011927309fe007c003844d0076130c23c803b0d5e197c100804f15d60562027cd0115561abc0b683a7092a123492c8da9161e1ef40ad871b1ade1bd40fa403ba706197c44d81592546386c3e884a50f1a21dc4584021803e001c1808f3109fe0082011c4ff0046061c0c0803b1d6e0082022cb170bd900ee9398007060e008c1538181003e4c941ad4023809e01bc012803b0eaa0abc011403b889a4444037836707222a7c00a802524e6001cabb8679014201149c5806f153e13fc939844d277a444400a808f06ce0e44027837b25b6001cabb816d003e17b40028077007607540c182a7050636749dd403b94560d243cf8995131a45948069107007621d2047cda100d202a40cd4045889a4444037836707222a7c00a8025009e0dec9de84ad09fe4b6c9c59273000e55dc00f82a7015a023c0228465108d02b693995770cf2028634a881903524a64646408f869205b42f6800500ee28ac044802b29fa1f7c11b879d011e26343ed89951aee154c69c408f8c7e4682044c2d7201a441c017811d10ea26944dd89d1139632a203bc2c102ae057c69487e505ae0a7c049406f809e113488884ff25b64e2c939800700de0a9c03b839f1bd208842ff95772bde03bc285818305ae01e403ec04106260c2a03cc8a50db901de02782a7089a13fc009808528560994141406f803e001c99281591b59013e00384ff25b649cc183401f8d5a001c00f84c51d5236b401084ff0bd213147548691060a178c23f40219b5a2fc40bf401f8d5a00846d6801f003608840038021003e043c47d401f8d5a001c010812d1b5a49cc528804f0432007a027c007004204b43568f1d125236b49398a5102fa09f402783ad00ed013e08788d124e64d6c2e786a30fbe1e740af812d036607540e2804f11ee523446e404f821e23449ad85cf0d461f7436f815f025a1a4433c824f0c0a2f9c58f837501422b6428189cd1aee1f6c318401f803e1ab478e92731252001c153806f00ee07540e2824f00d22f9c2f68c98803f1ab478e8dad0d22113433c801f03fe081c7249111054e1bdc03b40218d221ab4003844d0cf20e8c939802114a23c5c28c81ff07e900861d19273000e0c1c01083a3009e0a9c03bd27309fe0d6c073867909fe14c418486910d5a001c226835b0432323488880ed00463be40508a32809f001c1d192730cf213fc184802103aa07141278be706ea02840534021874624a427f88d10cf2008441488d311e6245ca35891d061214c44ff8d35120e238c01cc3830e5900ce97b828a8047561466f400d805623ea003c2f50072008c03c82fd009e1a642268679049a09140038cb10d6200fcaa18004800f008c17e807900720934003807d007d001e02184ff0d32013c17e807900460bec12680330fd6001c0fd844f0496083433c88e51d3e153412e82c101120032019c039004601e417e804f0d32113433c803319621ac401f824500ed00ce02184ff00720bec011807905fa013c34c844d0cf207ec88895892a66062c0038245011e23e474f8032811f2f8c1bb81b1171d00ce1258c9b04ba189427780328113005c368407d802e024c1c585c90019010e17a82fb0cf2113434c804f00f2008c01c82fd008632c40fd88e5179e0dcc0ff93e10a9a26c429e8483247e12b412581e7041a0914126807d0112025436888fc811345347cd91430f22452203ec6b900ef191400240438f06079c125824d17be00fc00b8094807f092c46b40398046087c01c8dad089a013c33c8039260e1a6401182fb00f20bf468f839f007e120c227804310d203dc17a81c6808701e4027803911ca1534011820d05fa03b417a9127002e1b44539403f89fe11ea01cc0230072199c34c8237049a16f201cc6af004649640ac824b0349008e01f80230072131c9398111009e1a642268679247e11f407986b90d6612044d6845d040e03aa01fc023007248644d58433098e044403c804f089a3924ae58d4506ce070407580292ada1ae43a2804d008e527c14588bf02a5008e01c84c70222113430085451cb60e540a2802280730bd4021803f00f20bf402780392716113433c80770d621ae4300930709060e7c02682310c7216c40444077889a00e403b82fd22223e640444077808600fc2c4804f00724e2c17e82d1089a19e403b86b309fa13fc23a930703ce006c7498095008e118411882d7229e45447ca912d22620f8406440778086)) (q (ReplayFast.packedGroup 6 0xfe4040400b8102002c0368089010d023625a80e6810f411c61180bf010d0226040800b00da194c0198a05002e411c181802c810f005c8238a05111207e41bd87fb005b039418c8c14801701cc04080870d5a13ec5f8802d0015021e03984fb00da1a6c6168306805b024403980810d5a13ec5f88087005a0fac1cd9583011630e2016c02d0d5a01cc27d808117e21a6c0468087067a02243d385ed0a2e36347468b3d04ba43a438581471871024627d8c2c811b13ec9b594f6810301b4401402d80e601c4040833d0d221fd401680870a1a233a040c30d0e1e01ce036891480e304b4036c06d021201b403887ff13a901c603980710102026c0528090810301b4039802d1b1a01b42aa808100e603bc34885dd13aa08dc41986c70b7102060368073005a020439f80ef0d221b2c30f81e128e90206284807393aa0bfc348806d01de086c111807306721bf4046820d25660202046c6770d5a05f427f88070afa15d424195352a7102062e788410d461f5c3ee87df0dbe1e74040808d071d020639d869b0ace0afc545407380da03bc10d869100e21b34a3a850305fe06cca658d6b00e605f427f857d0aea21e427f8081103e11f2040c48d06f101ce2e788410ece06fc18982b280db01b419d95e480db0bd40158a3b02ae0bd4015808100e201b42e7809f036607440ea8073103a1a44366850317de00843b388f702be23c49cc415f837e357c69989b71aea1c8c0b440b58d22398204fc83700db01b417a934b010207540e8809f0fda28cc453938f016a53da04fc08105ea055c03681d100e6173c9a581d5036600ac038809f02ce1a8c3ef879d016a058c3198313037e37241c740b580420202039c0210ac501b60ab82f500560204038806d016a026c0af80730116059c2e7885316d219fc302869f0fae1f743b186df02c20c4c557416793223ba20b0c161037d058e5e98b3918b2313c4b88681161905865c8838f0146103c5ba415f810201c45a482a70d724b449c7406d80da01ac9bd8196816b02040388a91146601fc05a824b02cd055e04080712702055c0af88330a36233a0afc33b1061055e17a887e82a743242bb408185ea0032038c5210d22057c0ab80710b9e4e7401581530d9a1b2430288fb09ea05849c6808082c310c428f408189ea00ac0a980871466075403f884701aa0c4c13d8bd318821a0415f869f0fae1f7439d86df059e1c94106896718d901c6279853100e202020afc157273a00ac0a9886302be13cc29880818cb6195404084e70d9a28cc15692bd0c66388a0afd39d0056054c043869b11f6057c34884552a9a1fcc21684ce82bf007c0abc153273a21fa0a9c1530cee1db44be8cfd0676057c0ab84f30ffe17d42aa8b8682bf1a44ad493770b023ae44268ca482af1a4433b86ad03a6365a0a9c6770eda25f415885210ea2054c07793c30f1e32920a9c7ff06fd053641d80ee828713d4991413182860ad409841438bca0e92098cd411005045e282827a8223011457340f5972e1742079c43f02d103b605184e313a903ae0b8880281cb2c8c598408d837e3cd44f94045808a02344688017127e001c553408d808a001c06680170d4612ec02280070be1011600b86a3008a0bd43b2404581ca145c00b86a3095a011404640e7897605a2072c0170d4624fc17d899881bf3bbc13d40db985209cc61540d38e5e21dc15c40cba9065462064c8230706111a056c1a7035237fa01ac4c90a2e00d46e140a9860a0102050cafd18b901be0378210811f2e441898c588113026c467407781ba1942037c31f14ad019e033826d04e23aaa033ce7304d639da02dd4d701f5014609f82e3261a38bc0659550809f04fcabb40498d2a4dfa022c4fb1d1900ee0458ece807308844ea4037883e40f40cd80c307c500ce1b081be80470d9c4ff402180421a5401184ff006606640458195089a444422980070cf2371c03181591919008601184ff006606640459273089a4ef42299111011e0dec2568195271600840b6801f000e19e41b4806f069207146e3880f02b205dc02495cb09be18742f6800500ee0dc408b82811456216c2038089191a00ac101848f0e022ffc0b983130a0a31c2019d2730042001c1838039089a00dc72284ff24e6008c229804f007600840038679006657241c883670d2a12142f681428067001c01b8d6b00461134722803b01da114c33c8029006621a410385191202070a019c03b09fe00cc5f887571a3d00ce00f80390d2a1874226802308a603b400380371ad600a472284ff24e6013c0108033093e127409892c5032e137402d8e49084a087407788ef01260b5c12191f1201e478c02285408067007c01c86950c3a1134011845301da00dc6b580291c8a13fc939804f004200cc0528801038a100492584dd1c92109410e80ef054e23bc16b824323e2403c64391e3008b0f2c5de4033889a008c22980ed006e35ac0148e45008a0ea444c816301162a440194045889a008c22980ed006e35ac0148e4500760144251804480a31134011845301da00dc6b580291c8a00ec920804580ce3c747244039807605da01bc479098612b427f927300461134229804f007603b4010801f000e19e4022832506824bfc0bb80510c0217fc1538d6b01521a540508c971c7e0b24721928d0752095c2e1803900561a8c3ee86df015a) (q (ReplayFast.packedGroup 6 0x3a7414d8ee281bf003c0028d110d6a190405f80db0136037c09f8f1281bf022400780051a221ad432080bf01b6026c32a865b07a60324176813f0941032677b84950191036e715826f01120bb41e98e2481933bcc77a83c71b8102fe002800f1a221784081826f20f602fc06480050c4e003c7668db9046a3b22064c00f000a344405f80890192032e14782431b6503261e980c18486030205fc00f000a1ad43208d11020609bc1768ec3051e090c748409b8caa196c256809b0206129204dc09b000a372c05f80571c1502fe35b84ad0a86003c35a86411a22195433a86790cb60224421841505da04da04dc6b7095a150c33a86790136368c02b8d9f026a210a04dc3dd0111001604480bf013600141478db281830a3c74e40bf8182001405f8e9c8183026c00283d3078e0f7c05f8ea31d223a5417682931d4d02fe147809b800a003c7668db91d1602241e983c707be3b0c7628ed505da05d2002c09b0cee19d405f8243000a3c6205fc09b046e02fc133825f0486032c0078ed51d0609a475d40bf848608dc007809b0d6a02fc17a8d9d01bd02fe1218237001e02fc04d86770cea19e435a80e51b3a0ba417d82e5019208142e780db0412089414580e70c5e03046698dfd1cf60d34455818b1ca1039e00786791c06387c455818b02423962060cab10dde1b6c31780c08193003c76a829301923c92072c243001e026c35a823701bf0a1406d8ed5051a3aea06dc6770cea173c58440c186320a9205fc2370136090c6eb85cf0cea19dc0078db91b9618bc6c486b51b5e53cc1428d9d05d20a446de409b817e026c06085a70b660a4c79240c18136090c2318088817f026c0078ed51d9a36e42d38ec501670f1c044409b801e026c6dc8ecd01630f7c044409b813602241e683df1e0216cc1498f1a8137372c04483c51b8a16cc1498dda80cf003c0338def1bce09a46f540958b664c7c01383b880bf0a4476e405b87b2022200ec3c10111003e00782f504760072018c3cd0111007601886590caa02540078911001e0bfc00e8253001e3a8c1a980e4803b094433a86790112007442184d31e260f7c6e7401d801e1adc0e6954a801f003c1558802801f094c00e8031057602c4916800f0d6e196432a86b5011208ec71785bd0232016c7358f191bae037c1ee87331e3e1b9c24a814925be38c4a9881ec80b702243d086770cea174c2eb8cc6803b003c33a83070062007400782f900b606bc0d586550cb6129412981a70342289c02f811901121adc33b867504a23bac0a4809b1b4e372c6d58dd31b3e14cc0b78a6b26ba298a04dc3df1c161b64715405f82321adc35a8e6b1c9638c419985a504a205243768dd700be07b202dc87d10a60d1200ec0310cb21954129823b048a43e42de809b076e21f4af28428801f003c08a80a5013a00c435b86550cba19d433c865b04620becaff88bf035e12942a384d2801f016c01886b70cf21ad42f082310c2e0bec5af800f003a03e4b0494f701fe07b202dc0310d6e196432a867900b602cc11882fb03c653dc0538095876e177a02dc6750cf20bec044805b002e025404684d304a63c7a04ac6b70a96151c01882310cb2195404a405b806208c417d86b70cb2195433a867900b6134c2a38095891a177a02dc6b70a96022401886770cea19e4421846d04a6094473289a7012a076c1eb40318cee19d401885ed006219dc33a80bf01b6016c10282a7063e2c2202dc0db017e1adc33b86750cf21ad41a983591dda39ac15382f501be08ec12882ff041e3a8c6eb807d05a6049c71881ed018255dc02d40db81ce00c405f80db0cea18744778f2481cf00c433b867501ce370c00282510191039e33a80bf012600c433b80e7040a4a2433a85c50685039e33a80bf0cee0e2c33a8031017e0d0c33a8679017e0a8468494930a26022206dc031019719dc33a8004817f19e400580310b9e1874792823b053a3a8a018c2510476195432e867501960ad412980db017e01f471780311d46375c07380a5022a38c41798121117e39aa073c65b16be164c0af924305c6039614d8eec80630ad4065823b0cea094c06d80bf012601f40728e2f01ce36cc018814702ae2d7c0afc4351dad055e32a865d014a04541798e19117e048472941478cba196c74a858d079a1c3474c843116be148ca9b40e7856a032c33a825301b602fc0498e2f056e1644073811505c6051c14d8edc828f125445d40e78cea036c049858f0b2208ec06582b5056e094c05f8e2f0caa197417980e71e1621dc13740e784a61ad431e82b50196094c06d80bf1c5e0adc29786b5086a22e2072c6550cba037c71782451b5e39bc2c8858f1cfe3a1421a8b5f022a385c17981210342394206fc2451d05036e15a80cb1c5e005c1298ed701933c646eb80c90111032e15a82fb055619d40968ad48193118c71983d31df902fe15586770cea03e411395dd1d05027e1f0808881371ad42408f788123021c18980de8113243c1808089012233b2044c0890ac2192a048c09b01120eac08780450fae1e942e78091275e19f43db85f109520084064409b81120eac08780450fae1e942e780910cfa1edc18985f10952008406d4091a692028a044cced075617c41fc82c0810f032c0df408180c624042b4809280e703a45a9400b80e602041fc800b021e01b4502400b8016) (ReplayFast.packedGroup 6 0x4bfc9928d1907fa06540a287bc80a700ec35882a705160214285803b0d620a9c1428e4d00a500ee12581590d661abc1aa8b4906a608dc13c931b18f10036039802105fe13ec0ec82a7265e0c0417a803b270200341cd8409165a340403b82170202152403f8515014d05266378313175d03be2fd80ee828f180427c807082870514536413f9f02135c7f641378df2022203bc077264504d6a928088825b489c0444115808e0772088c4b301ba1752000c00103a50436000889e820700047a440ff80021382079c00117c503be000829681db000429840e78002132a072c0010b55037e000882481970004ae440c180020d9205fc0011d1d02be0008e96811f0004a9a408d80025452045c001251901de0008e3e80e3000435d4057800219ca01fc03900ae003434d8089007e14d4110823c807f00e40058057041a022c006869b011200fc2eb807109d100fe01c8057041a003401f8221152a002c03b867d0d02324203bc3130d3601dc1854071982208845798077063e250201fc0390016015c045800d0d36022427486a30fae1d8c110803f00e202345528b7f16560ebc1c084130d0205ea046c08b0d3613a435187dd0dbe3b0404480a31d9602fc56240718d36022c27486a30fba1b7c01c800b01122e345b78ecb014500fe00680570072088454a800d00ae0884000800d0bfa1a6c04584e90d461f5c3bc80390016010476080570112028c03886090c0e2ee42aa85dd1c2a00fc1bd95bb13f6545404640718d3613a435187dd0dbe002c318843f037e03b45534039801a01c401c805680e300341fc9273011e02242e78071025a028405780a30082130455380bf8d461f7436f808b29f6526c7c782a11096021a057c0a10112173c038808f15161a04189869f063e1f7436f8aa7156a3b2c56040a1811619ea047c00d0726093402bc00d01de015c047825b0d9e0434287408f801a03bc02b80550b9e022c044808f011b023403886a30fba1b7c55380cd063a19ea047c001025a01c407785fd2a2a20cc1a3815880af003402b825b0cce053202bc00d0b9e1f34038808b00ae04443ee86df077a03bc044808f13aa06f40798630811f1a6c89284e880af0034044808b00e21f3460585cf096a1a743eb87b7025a1a6c02b84e913ae0c844808a7f14f62a1c12c948e80af01c43e68c0b0b9e12d434e87dd0dbe04b407789d5037a240412c808f01460c84541805714cd023e25a8de1011e18245328712811f18c421f88e081170034959812c801b043c006406d80422b3a015c001285638ea006ca05005628ec00680a1017e00ac153806d05fe1d249ad80af062609ec93e87d52416022c044808f1d4a49f43ef879d12f614ec00281b30042050a036c089014202fc036802b0182301c6bd868109761a843eb877905fe34f404489c7085600846a540c18002028405f802b0cfa03042fd82ff052e4d6c00286a10faa482c04789b7161a00840b440c18cfa022405f802b0d3603042eb8d771a7212ec21c925f12f6140c06540c1817e0224015869b127e1f7c3ce80c11aee34e41b585030a0a032e01082490009030604480bf0056030402b8d32818324fc3ee86df0c1e4e4a05fc00d0b9e02fc27d81d9054e4cbc1929101215500ee00081d90c0200ec1b2808b09ba4afc98894752b0102fe05080af80da00ac61740a1805601b40448bb101422eb42eb8cb9098212ec25a8041037e13445c140a180562b74044802b056a2c8400680a10042116c5ba40a1800217ec17f82970082001426092090fae1de4010871d1705023e00082af0bf6235414b8005800a023c7ce400586020012047c319263101be2e6808880cf12f4044400580ce001498c8b4a80cf4b84002c005011e0fcc0504065927e1f54905867d066e4b0202bc60f2899001605080050ad601ba023c5d30111004e21d8088801f0e140444005800a0c4c8c8400594160c8459a4001800a1adc35a8089000205440a28255001e38340f683c907aa382405f8e06801f0004002800f05fe0bec0a281510026019433a80571da20a447739305213a449a000c01301120194002800f0d6e19dc33a86790d6a092c38584090516035c060841b1bfa380c1388255048200040f6885514f9004e0328005001e19d433c86b5015e052c125814100d21c2c009804704aa0a2c00082a304c6019a000c6b5001e0a2c35b86770cea07b46fe8e031c0e00042b282711605019600282550482173c0078064819305a479681be8183001433c814501f502fe00286770cf22a1204dc3cf0111017e1e18088800b001402f80891e1a026a002c05f0112026c002800f0d6a344432082ed0829017e02f809b801e36e406586b5001e1914002405f80be003c33b8679017e03040648ed11dee0e6c3e283670936100c6fb8a03219238b4706809b1d010326246805e818302fc04483d300be123478940bf817e003c76280051a22090c1478e94817f02241e3800f000a344400780c11d99026e13881ce80bf017c05f8da30136373c24a8dc51b9603246e080db87760222064c09b00be373c05f8da3027e1adc33b86750cf2134c1f58547261a0984374405f817e026c002800f0d6a190468886770cf2036c06f80e501120f1c1e980c907d60bb4762930d00bd039678984951e02022435b86770cea19e41e084d31dea151c1f58261261a)))) (q (q (ReplayFast.packedGroup 6 0x22bc003868d060a12fca7a81ef0602062c252881b1c36380407b809d013202940108963057601a49128159005608bc2f182568317131422880070d1a0c1425f95292ad9062680284d72015061e26288df247e05740f7868d06fa001e17e800702c505fe1c3800a817f06fc05f84e882fb141402994be80d701ac733417b81ae00120bbc48b000905d61808173801a0582045c08b082105c606b80a682df40545128f8882d705ac8a2915100623e520b5c16b0166055c7cd416b9f2602c48a440618162055c03040018d1e1ab436480a70c360002044c3e50111055e1e2808882a70f2c044414987a602220a3c3d1011105161df8088826b12dc044412d895e0222091c4d50a55043626a83fc81ff135494b400589ce001207ac4ed000903a627a800481af115400240d38d5e0012040c301010102ae01a845e812b10d404a401f803e05aa046c27701fd022e2b082f080ff5294044403b8076007c274403b80fe00ec002816102ce00340df80ab003500ee01d814d0d5e13cc3008070807700ec005808b011100ee069814d00fe00ec00f816102ce13a400680630126008450f800d037e10f401081510a4a140caa6872b064e0214032d2ab1dc100ee00285ff00fe01940df816102ce00ec04640d3837a01fc0df8065000a03a482940bf887a0532032c06500aa053409a8021021d02aea30814d01560154032c065062e052a055c0ab021e1414096800a815751840a68505011210fc00381230d0a02aca7685c328fa2fb4005408b8ba610ec03f83830f82006a036c6ad00d901d603a88030107110400f407b821a0ee203ac301003d01b606583a0808b17ac00f40438d5a022c119403f8a42001200fc167003e058a01cc4390111007e15787e1007200fc0a3801f25a6020c1aa80d2803f00e401f81470b6e003400f95ab03be035c07d8144807f0e5c00f81570b6e01d415785fb0c8218142db85c3072e002c12c9353003500e600f8397069217ec17f84d3108600e401d80c100e2055c1cd803f017e06440c4870b1b7500fe157919912ce08dc147917480730bfc00f884309a6022415783970bf6035c07d8e0f00e200e4860839b083a054c1b389670496072a01cc08900160e1408783210071007e0228043008a1f8415785fb003e204c0ac92a325d60d5443b872f01e9007e17f803f06aa01b439e89670e1616dc2e185e1055e17ec320860504b201f41cb800b00364d4c1bd807b003e189203dc755007e0abc2fd86411012001402280890c3210d44608571029214140b8406d8e7a27d201fc045007e01b203ac24d13e901b6ad582ff0e7a493c03a403fab56072403e8099036601143aa800501120abc2fd807b02de00fc03686ad1b5a03d201fc317007d01b625e8173062e01b20b9c5050d8901ee0a5832100f505260b7804502cd002e005814882e3002c410416f80162bc2040c00b010105ae00588808127002c04941678016125a0b1c00b0711058600583a282bf002c236415780162cb206bc00b01ad05460058872829b002c5be414b80162d02091c00b1651043e0058b8a8213002c642410180163122077c00b190102860058c54812f002c44e407f80162f1203dc00b142d01b60058a8880cb002c4fc403f8016280201cc00b14b1006e005801a800300041fd401b889631f2005c00b0035005e39580048017002c1fc807f1005002e03f801700da002a00dc9d5001600e4003800b80160424077803f0016042400d83190626005c17f8c1c8017025c168801b00160c4c2e78aa700f6019405040978036377c545401b8036025c00b88fa812f04244ea801b8016006c04b83f9154d006e04b83f9152a040404b801b071e028c08784b50111043e93e87d5241619f41fc87c925820a84192932f1005040600d8101071d025e005801b071e005c5c18bb1012e04060df84b10b9e32e2077c0171409025e005801b002e2ec41c78017014618243e4881505420c94997834b169d006e00d807f85fe00fe17a803e8037002c00b807f00362ce203fc01706222d3c1fc8315151d01ee051831f1581006e34d8096802f005c03f80210035011601d81768037048c00b800700fd005e08780170202052c00d871105f60a6200dc01b00f600b200dc101008a1f5c3bc87a5002e006c23583870b42126432382cd07b5006e0a580ef00f601fc0a680170016006c0068bb3188a311c7888c4a829b01ec00b80450fae1e940a5820d270a31120a5c44b020201143eb87a527620222080c10100f630f41898b6e8203360c07780450fba1b7c00b800b00fe411c71a800d02d204045c6949d0145040602287dd0dbe005c0778e3500fe360c823800d02d2002c1898c57293a3142077c017008a1f5c3d280ef041a4e1417a8c7281df0bd402287d70ef20224077800510ae411a077c07f00f603bc00d407b8112040408780450fae005c03f814d02a20c4c010814b18a20e1403d4151829a284c080414d82020c8408780450fae1edc2a8807f002e1e949c2820d275e0dec56f8089276205340038a08829b0c4c080414b841a1d241538c20828b0954585410187e6043c02287d70f4a102c10687b7014601fc2a88017275e0dec56f8914814f1394002407f87e6200a03bc43f011101ce2fe86011475014e1c080888077003435686af0d66001401d82a70e92014c0e882f706b6) (q (ReplayFast.packedGroup 6 0x3c47f40cf825a003c93c834f274902fe95080c480ff0344067805680d302fc5f080ee809b182c01c8077149500d6092812e806301ac10d8068803b007401840219f2a00848a7401d809a0072018cfef23a200c48df401b80fe006a000c0350001060603f8c72805b01fc016413182620002056c0ad0001014603f8050815701fc055800082ff01fc2bd40f180fe03c202cc059000105f64958000809701fc025417b8bb600020bcc07f05b200020bbc07f0eb105d603f862282e701fc3a3416f80fe32220b6c07f26bd05a603f891482cf01fc502416580fe308a0b1c07f1005058603f8d02820b0414000415fabee00020aec07f0f85056e03f883c82a70cb4000415180fe28b20a6d51f0001052e03f9532828b01fc56b413f9c72000209ecea9000104ee03f88e882731334000413389920002097c6ab000104ae352800082531a3400041258d160002091c6890001048603f8ca2823f01fc64e411d80fe328208dc07f13c9045e03f8a22822b01fc514411180fe0d02087c07f067d042e03f81e6821301fc4c2410180fe2d4207cc07f16a903de03f8b4e81df01fc5ac40ed80fe333a075c07f1999038e03f8b1481b31aa400040bb80fe24da05cc07f15a502a603f8cbc814301fc66a409d80fe330204ac07f178d00ae03f8c1c804700ac85a802304822192011c001005642d47ab809d012a008c86b800705fa016c85f8dd902f218e498f80a0813b00ac85a824310c900ae000825321ae03e411d90ad04a20c1414e90d9004610d4015829b217222fc03c856c8057008c24a802a812b008c00082fd216a0274856809501430a4c86c409d80fe435c7ab805b217e0d9c003822904ae03ac736403d80020bf4017c0bf000200bc07680ef014242e487a80a900fe02e42968119023e047408d91b51fc644d46d0824b0482079c51691a922ba45b40b681a3033a07c401e91b7223a1c64282815a805f01fc07680ef014214b4017813b0272010405f90b91fc604ac8da8495013a46b2017c0d902da03b407780a10a5a03dc05f86bd217244d48db81ad092246d40948041027a3f8c0178109223a02ec08080e302461bfc2198437085e4b2c8d691bb2366184c9774109892246d424d8125235a4cec8d94101817613640b240f78a06141407480bf013e44da06cc00100fe02842968d93060a01fc04080ef0142036402040ed800201fc07640d9905627940db80d9214103be000807f017a03b635e82fd068102f605080ed00ce000417e80ed023203ec06a80a101de03a405f91b5013e43d405e821505ce44d43c481211fc502f605f80ed023203ec05080d501de03a48da809f21ea05b488e80bd02b61c6439b810b0d0a1fc4281817a81df175404040ed8152000206dc12f0a75005e03f8016818b01fc75a40a1814206fa05fc07f181a546a050c07f00020bf405080bf06562c5205fc0a101020cbc000807f0d1a1324a8f94f50bc617a45aa8b51169e003c46340a1800201fc182804105fa1af4264951f04aa028407d8081026a46d480490d32a063a84093914e81430004a8f85e90bc60bf426483050d1a53d402084fb0a96150c6e38503236a04d45c48b8521462e0a04fc00105fa013c2488176813b000435491b9028a00c48d48da11fc5026603f8cd5008e332204bc3050001024e1f188ad018a12e2044c13500ce05a2042c2fd00010206823807f8602000200cc99d003205146a3908e80fb003c3e5406b8bd20002034c473047d019604492790eb9013602d81451ff5007e00f80b1028e055c7f5401f803e3fd406d9000803b478400e900c807700ec026806500d2016c0c48f8680d3471c26b911e80cb02c40a3813e809b013405881471fe50136805805b239d00ee0b78f73029201a200fc1490166471200dc001240e1e8418c8cc5044238e45d0805507da0db41ce93d7009a16c200bc18103cd002e2f18001800e058c0058001007500363048335022e52c2000c00101da14040b0400b82c2002c00086ad0182058a005c01f02ce058c006831304f6025c08480a1001601540318327020201ac0498085025a05f429280e901ae140c053801700c9002e0b3800b05fe01f2005c00b02c60c4c050801b02020e1c00f8167001a01ac084827b022212cc8cf80e90efa1de43b78799081a21241f3850302e1006e00581630626042400f8115003501ae13d843d0201000600f816301020c4c00d809d1c3a18140038161021e01d404c852d017e05440a686ad0002024c0358f6f001501ae5f8807f01d100060b386910d9a0cec70e86050d5a214c548806b0002027c00595ef17e24b349c7409f870e027a000d39d01ae03a4000409f87d24ff43b59500813b001c0878075013214b405f814d0a0600fc224801b159a39543c380930ede018c0bf93fc8133059c0b1809902e606fa04cc3130103058c0b381750296040403a80ef003609ec21e81610132024c040877d05fe01f404e80070141027606e84b3221a1eec07483090015026603a800705fe018c0af40818dbe1ecc0498f070af20204005402182a64512003c00702c60084003816080d344a48fc84d723dd00ae7ab90d3013e435a011cf5721ae00c48624007860a001c0ae85e3030d001e0f7868d098a001c18284bf00d200ac0114069860a1a34262800728a23644221402b889a131427e813308a2) (ReplayFast.packedGroup 6 0x3e4035800b01ee003c03b8101064606fc00080ee802f001c04084ad0762005c08d95bb0271005e0698102801349e43cc8077019d001609585c3103a1b34302850306c5000e04b856d000e00140c68002800b002400b814d000e00641688119001206fc0448005002202fc0ba801f000e01dc01791bb237200740774005837e00641688009003600140dd81112275001600381bf05a2001200dc007037e00641688009003606ec002c0f9000a03ba00dc01b003f33ac07c401b800e006404481bf001201dc023853b0f2e482c00d806f02022ee400e921e8037002400d80631761006e00381bf00ee0b440174019801205340428b271656001c0df800580ee00ba001c14d001200140018017810a01a200ac0070101000e0038119010a002400180bf000a06fc0b1801501fa03ec01180771c4d00560038005037e04640048019010e4c7401e93d7171a03bc5bf81bb00a644fa001c007000a058c08c8009002e006c98e801f0006005200fc007010e1fec02a884e802b001c0df806701b606ec05e80ee8007001c02e800301824f5c00a401d8c5618a4016401b9c0a001400b8163018200660438022802f001c0df811901f6042c84c81bb036e046a006d3030201001618c8005010a0c4c04a40058632001408c814d0012028404e8077028a001c004869300464c740068189109e1fea006c0070102002409093d700a604fc04c91d0800b001c040800d0e721ddc3cb8135000e0c64040814d250e0834190811905a2217c8cf837b001e006400d80050a06005c019401b8d7203a42c38116800b001c040800f01ae034c0948171000a027c03884ab00e610b200cc007142a03a400d400d829a058c18c831302d205940c087952416003430494b101a6035c0748503014e0f9c5f895010055001609481070009002604b8008802f01dc29b400982d2001c004813d010a1ab40918019003a201403680170b7e001c042812300da1ab45f888952941005e003813d0052124424680850246002400c801d100a01b435c8501112a20441258221002e007a014c0070012006400e8805010a048c036803100521ab401b850124ba02bc72b872711b500a6000845708b2031c0b68028806f048c0048019027a00743568e1d032a001cac1931d01262fec887401d800e00046b0811301560044004813d010a1ab4091815d0196121c0218257219205fc7364019803a006400880ad010a048c0b7401d815a0214091803f02b9006609e80090d5a006400380ad0012497407f40198a0200dc0384009827a0074055870b0076002400c819302d10066003812302860184426910e8013001c01d801d04961c2c12880ab0a0600fc0048193207a03541458a95027a12b442f87790f32006400080cc803314dc03b867a8013001c01c813d0002123401f85270a0600ec00e870b015612b4356812301f6006402d805100920024079822c8093001c07d804d0046066ca5f80c8807700e409e801d010a048c0aa804f007619b442684ab0092030c02b805b827e058a02bc007027a00fc281870b015612b4028844909b61e143bd846908ce066c007850710b90146003824b0e1602ac54a8d830ec21e22024c19f007d00ee05686ad0246015c03f80ff01ad00e600e8241024619bc01c85bd00760124405881c809304f4338866f0072012400e806104a21c2c125808500b602ac09d819313a9012635681231de20144255403b8ce200ec01f804901e900ee000801d0e160024048801d0e160024337803900c209441258241024616f402d803b0045018600386ad0246023c0a1405b964a0a0a01dc24b0cde160c15e803b000e37c406e801e8077001c0428a95151619ec55989f314761124343806f082d00e600e824b0e16094401c828302c5007609e801d167a1224246804900760dbc05b403b807603d2024c085024602b40ae40398d5a04f44268b2501bd004e01c811f002602a201ac085014a043c05a4017806a005c03c403582d622940308994805b06ec1a88f22804b009430880a2804f001c0c8402586321844306860501da04140b140118016004200bc01702ae02c47a940179eba02cc8654011806a053c00881330215004601a81330021005600a8017028e05247f340179fc6016c8dc4015a3523f7405891aa8023001c0088015073623e40cb4015806a053c00a81a3091a054400e4015806a053c0a580150a0203a40c2818f021a00ec128824b112e058a00ac035029e052c00b816d002a00940ce8183022605440b0801d004e05c40048085024a057407f807f0b52190c019818102ca00b4a30815a804f062c1fd4025802e052c9ab8048802b02140138025002a269c2ad8769011a08ec714404982e200ec3858198802f001c0a58017263a4d5c0b88017028200ea008c085006a053c00886ad0156054c0bc8ef102f617f4003848d090e012400e925d01c9004601a81330021007e020831b003d00460428035029e052c05f80070aaa04c4092947b0c4212241da85b902b208dc0738eb100223a1a00fc31f0175007609b80d9003e00720cfc0ad01fd066e045800f00a61fe2032c00f00c9065e06081628323003c040418d81ba02020c5c7fb02c500e603b80390239018e0318aa683132a9c02a8692820703a4081413982720102067c0cf0a75061e07b83130055042618c810881a3))) (q (ReplayFast.packedGroup 4 0x7600f80150002036412a80171ae2006c002801d0d7a021404b800f063e0fbc463805900ee05ca00fc007002a025c0254015802a006c00b800501ba01f40b3401d800a243406088fa8003005c2e180050002006c0b3400986320012000c0070102003c78287ab0efe467c0078f050f561dfc068879d003a000403e80770a760384004877100c9007604b8108802f011404b8005002a04d4096800d002e0424000c097000225ba00bc015026a170c00d80970a220094341800f0a9e3c1446387a300be13aa006c09709e1001600c800b001a001c00b80050d7a00642e18097010a006c022804100d204d45c18b8907de026c4b44017800a1af404280690032090c06c811122de094c51b4005800a06fc000815a800b001c00c8045012e010412a800b010a04ac06c80170a5a36540dd801d1ae200d403d8ceb0a5a036403b800502ee0314010401d800e14b400c8045012e365400b801b0b862ec45c68bc3001e002200cc1630106000a00bc163000e020404b80410032006c07b8017037e12cc03a800301f2170c005800f0202019493c807d0f32049c29d4017803603dc01380170b86053200dc13100d6000a00bc01b02020494005812f0006005c3be80a30f524eba00dc00101de02140718323010603e200cc007010a038c04080830006) (q (ReplayFast.packedGroup 2 0x3c03a80070102000c0548013025a057a000c0190002036412a80171ae20114002800906320c7c19080b901820452004c0050002011400d8859000e00340008017008a170c002854f00120204194811c801b0004022800c8003005c02280d90b12000435e8025002a0074003801b012e0e6c045861d23a9) (ReplayFast.packedGroup 1 0xd8005063205a400080110006058c003809701f9000e00486270006002c000c00101e10026000800902fa000c00580ea8013001c1cd81870102)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35533 : (runProg 6 (evenMask 217) (s35533,get4 s35533 0) p35533).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1.H1 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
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
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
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
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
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
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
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
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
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
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h23 h28 h30 h64 h84 h90 h92 h93 h100 h104 h107 h117 h128
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u8 := (R u23 (R u7 Z305 7) 23)
  have u5 := (R u23 (R u7 Z309 7) 23)
  have u3 := (R u23 (R u7 Z312 7) 23)
  have u15 := (R u23 (R u7 Z314 7) 23)
  have u39 := (R u23 (R u7 Z316 7) 23)
  have u20 := (R u84 Z970 84)
  have u87 := (R u23 Z1129 23)
  have u94 := (R u30 Z1500 30)
  have u43 := (R u107 Z2189 107)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have good : Claims4 f s35533 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3998,Z6867,(R u1 Z5 1)⟩,⟨(R u65 Z849 65),Z4964,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1923 u117 117),Z5493,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u126 Z2818 126),Z6124,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z288,Z4352,Z7055,Z288⟩,⟨Z1121,(R Z5052 u117 117),Z1121,Z1121⟩,⟨Z2186,(R Z5584 u93 93),Z2186,Z2186⟩,⟨(R u57 Z3022 57),Z6386,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R Z492 u90 90),Z4670,Z7275,(R Z492 u90 90)⟩,⟨(R u92 (R u84 Z1438 84) 92),(R Z5299 u117 117),(R u92 (R u84 Z1438 84) 92),(R u92 (R u84 Z1438 84) 92)⟩,⟨(R u126 Z2394 126),(R Z5686 u100 100),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3413,(R Z6634 u104 104),Z3413,Z3413⟩⟩,⟨⟨Z679,Z4832,(R Z7625 u104 104),Z679⟩,⟨Z1723,(R Z5375 u90 90),Z1723,Z1723⟩,⟨Z2608,Z5854,Z2608,Z2608⟩,⟨Z3733,Z6771,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4068 u93 93),Z6888,(R u65 Z30 65)⟩,⟨(R u84 Z903 84),Z4984,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R Z1971 u104 104),(R (R Z5517 u93 93) u117 117),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R (R Z2875 u87 87) u117 117),Z6192,(R (R Z2875 u87 87) u117 117),(R (R Z2875 u87 87) u117 117)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4422 u100 100),(R Z7077 u104 104),(R u71 Z327 71)⟩,⟨Z1182,(R Z5205 u90 90),Z1182,Z1182⟩,⟨(R u107 Z2236 107),Z5605,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z6440,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z551,(R Z4737 u93 93),Z7373,Z551⟩,⟨(R u62 (R u30 Z1519 30) 62),(R Z5321 u90 90),(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨(R u107 Z2439 107),(R (R Z5703 u100 100) u117 117),(R u107 Z2439 107),(R u107 Z2439 107)⟩,⟨Z3470,Z6696,Z3470,Z3470⟩⟩,⟨⟨(R u71 Z739 71),(R Z4855 u117 117),(R Z7725 u104 104),(R u71 Z739 71)⟩,⟨(R Z1762 u100 100),(R (R Z5399 u90 90) u117 117),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2645,Z5960,Z2645,Z2645⟩,⟨Z3764,Z6795,Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4204,Z6923,(R u65 Z62 65)⟩,⟨(R u92 (R u84 Z1004 84) 92),Z5004,(R u92 (R u84 Z1004 84) 92),(R u92 (R u84 Z1004 84) 92)⟩,⟨(R (R Z2052 u8 8) u39 39),(R Z5536 u93 93),(R (R Z2052 u8 8) u39 39),(R (R Z2052 u8 8) u39 39)⟩,⟨(R (R Z2928 u104 104) u128 128),Z6260,(R (R Z2928 u104 104) u128 128),(R (R Z2928 u104 104) u128 128)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4486 u100 100),Z7148,(R u65 Z415 65)⟩,⟨(R u57 Z1242 57),(R (R Z5231 u93 93) u117 117),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2262,Z5637,Z2262,Z2262⟩,⟨(R (R Z3232 u61 61) u64 64),Z6500,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z583,Z4781,Z7464,Z583⟩,⟨(R (R Z1601 u87 87) u93 93),(R (R Z5338 u90 90) u93 93),(R (R Z1601 u87 87) u93 93),(R (R Z1601 u87 87) u93 93)⟩,⟨Z2493,Z5768,Z2493,Z2493⟩,⟨Z3572,Z6730,Z3572,Z3572⟩⟩,⟨⟨(R (R Z783 u8 8) u15 15),(R Z4890 u117 117),Z7799,(R (R Z783 u8 8) u15 15)⟩,⟨Z1822,(R Z5415 u90 90),Z1822,Z1822⟩,⟨Z2665,Z5998,Z2665,Z2665⟩,⟨Z3827,Z6821,Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R (R Z163 u3 3) u8 8),(R Z4286 u90 90),Z6990,(R (R Z163 u3 3) u8 8)⟩,⟨(R (R (R Z1073 u87 87) u93 93) u117 117),Z5034,(R (R (R Z1073 u87 87) u93 93) u117 117),(R (R (R Z1073 u87 87) u93 93) u117 117)⟩,⟨Z2138,(R Z5566 u93 93),Z2138,Z2138⟩,⟨(R u121 Z2955 121),Z6326,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z460,Z4544,(R Z7197 u104 104),Z460⟩,⟨(R u92 Z1372 92),(R Z5252 u100 100),(R u92 Z1372 92),(R u92 Z1372 92)⟩,⟨Z2334,(R (R Z5659 u100 100) u117 117),Z2334,Z2334⟩,⟨Z3337,Z6580,Z3337,Z3337⟩⟩,⟨⟨Z632,(R Z4799 u93 93),(R Z7547 u104 104),Z632⟩,⟨(R u1 Z1666 1),(R (R Z5356 u90 90) u100 100),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2560,Z5823,Z2560,Z2560⟩,⟨Z3658,Z6749,Z3658,Z3658⟩⟩,⟨⟨Z804,(R Z4937 u90 90),(R Z7825 u104 104),Z804⟩,⟨Z1838,(R Z5439 u117 117),Z1838,Z1838⟩,⟨(R u84 Z2699 84),Z6038,(R u84 Z2699 84),(R u84 Z2699 84)⟩,⟨Z3864,Z6850,Z3864,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4006,(R Z6874 u104 104),(R u1 Z16 1)⟩,⟨(R u65 Z856 65),(R Z4969 u93 93),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1931,Z5500,Z1931,Z1931⟩,⟨Z2827,Z6142,Z2827,Z2827⟩⟩,⟨⟨Z292,(R Z4372 u93 93),Z7061,Z292⟩,⟨(R Z1127 u94 94),Z5056,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u107 Z2217 107),(R Z5588 u100 100),(R u107 Z2217 107),(R u107 Z2217 107)⟩,⟨(R u121 Z3045 121),Z6404,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R (R (R Z518 u3 3) u15 15) u43 43),(R Z4696 u117 117),Z7290,(R (R (R Z518 u3 3) u15 15) u43 43)⟩,⟨(R u30 Z1450 30),Z5305,(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨(R (R (R Z2426 u15 15) u39 39) u43 43),(R Z5690 u100 100),(R (R (R Z2426 u15 15) u39 39) u43 43),(R (R (R Z2426 u15 15) u39 39) u43 43)⟩,⟨Z3425,Z6646,Z3425,Z3425⟩⟩,⟨⟨Z687,(R Z4839 u100 100),Z7661,Z687⟩,⟨Z1731,(R Z5379 u90 90),Z1731,Z1731⟩,⟨Z2613,Z5860,Z2613,Z2613⟩,⟨Z3739,Z6777,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4084,Z6893,(R u65 Z34 65)⟩,⟨Z917,Z4988,Z917,Z917⟩,⟨Z1975,(R (R Z5521 u93 93) u100 100),Z1975,Z1975⟩,⟨Z2884,Z6212,Z2884,Z2884⟩⟩,⟨⟨(R u71 Z361 71),Z4448,Z7088,(R u71 Z361 71)⟩,⟨(R u84 Z1220 84),(R Z5210 u100 100),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u107 Z2240 107),Z5612,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u92 Z3117 92),Z6448,(R u92 Z3117 92),(R u92 Z3117 92)⟩⟩,⟨⟨Z559,Z4745,(R Z7390 u104 104),Z559⟩,⟨(R u23 Z1555 23),(R Z5325 u90 90),(R u23 Z1555 23),(R u23 Z1555 23)⟩,⟨(R u107 Z2446 107),(R Z5707 u100 100),(R u107 Z2446 107),(R u107 Z2446 107)⟩,⟨Z3489,Z6714,Z3489,Z3489⟩⟩,⟨⟨(R u71 Z746 71),Z4862,(R Z7771 u104 104),(R u71 Z746 71)⟩,⟨Z1768,(R Z5403 u90 90),Z1768,Z1768⟩,⟨Z2651,Z5968,Z2651,Z2651⟩,⟨Z3780,Z6807,Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4240 u117 117),Z6930,(R u65 Z66 65)⟩,⟨(R u84 Z1009 84),(R Z5008 u117 117),(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨(R u57 Z2089 57),(R Z5540 u93 93),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2940 57),(R Z6276 u104 104),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4494 u100 100),Z7155,(R u65 Z424 65)⟩,⟨(R (R Z1282 u90 90) u93 93),(R Z5235 u100 100),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨(R u107 Z2274 107),Z5642,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R Z3258 u128 128),Z6510,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R u92 Z588 92),(R (R Z4785 u90 90) u93 93),Z7472,(R u92 Z588 92)⟩,⟨Z1606,(R Z5342 u90 90),Z1606,Z1606⟩,⟨(R (R Z2505 u104 104) u128 128),Z5777,(R (R Z2505 u104 104) u128 128),(R (R Z2505 u104 104) u128 128)⟩,⟨Z3618,Z6734,Z3618,Z3618⟩⟩,⟨⟨Z790,Z4895,Z7804,Z790⟩,⟨Z1826,(R (R Z5419 u93 93) u100 100),Z1826,Z1826⟩,⟨Z2669,Z6008,Z2669,Z2669⟩,⟨Z3831,Z6827,Z3831,Z3831⟩⟩⟩,⟨⟨⟨(R Z189 u100 100),(R (R Z4298 u90 90) u117 117),(R Z7017 u104 104),(R Z189 u100 100)⟩,⟨Z1077,Z5039,Z1077,Z1077⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z5571 u93 93),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u121 Z2959 121),Z6340,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z467,Z4578,(R Z7210 u104 104),Z467⟩,⟨Z1379,(R Z5256 u100 100),Z1379,Z1379⟩,⟨Z2345,(R Z5665 u100 100),Z2345,Z2345⟩,⟨Z3352,Z6588,Z3352,Z3352⟩⟩,⟨⟨(R Z650 u93 93),(R Z4813 u93 93),Z7581,(R Z650 u93 93)⟩,⟨(R u65 Z1692 65),(R (R Z5360 u90 90) u100 100),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2582 u54 54) u58 58),(R Z5828 u117 117),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3670,Z6755,Z3670,Z3670⟩⟩,⟨⟨Z808,(R Z4941 u90 90),Z7830,Z808⟩,⟨Z1879,(R Z5446 u100 100),Z1879,Z1879⟩,⟨(R u84 Z2707 84),Z6052,(R u84 Z2707 84),(R u84 Z2707 84)⟩,⟨Z3880,Z6855,Z3880,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4024,Z6878,(R u65 Z21 65)⟩,⟨(R Z885 u20 20),(R Z4974 u93 93),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R (R Z1949 u46 46) u54 54),Z5507,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2836,Z6162,Z2836,Z2836⟩⟩,⟨⟨Z296,(R Z4392 u93 93),Z7068,Z296⟩,⟨(R u23 (R u7 Z1137 7) 23),(R (R Z5196 u90 90) u100 100),(R u23 (R u7 Z1137 7) 23),(R u23 (R u7 Z1137 7) 23)⟩,⟨(R u107 Z2222 107),(R Z5593 u100 100),(R u107 Z2222 107),(R u107 Z2222 107)⟩,⟨(R u121 (R u107 Z3056 107) 121),Z6418,(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩⟩,⟨⟨(R u107 Z529 107),Z4704,Z7299,(R u107 Z529 107)⟩,⟨(R u62 (R u30 Z1504 30) 62),Z5310,(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,⟨Z2430,(R (R Z5694 u100 100) u117 117),Z2430,Z2430⟩,⟨Z3437,Z6672,Z3437,Z3437⟩⟩,⟨⟨Z696,(R Z4844 u100 100),Z7698,Z696⟩,⟨Z1746,(R Z5391 u90 90),Z1746,Z1746⟩,⟨Z2623,Z5866,Z2623,Z2623⟩,⟨Z3754,Z6785,Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4102,Z6897,(R u1 Z38 1)⟩,⟨(R u84 Z952 84),(R Z4992 u100 100),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u71 Z2019 71),(R (R Z5526 u93 93) u100 100),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R Z2899 u54 54) u64 64),Z6226,(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z366 71),Z4460,Z7111,(R u71 Z366 71)⟩,⟨Z1224,(R Z5222 u93 93),Z1224,Z1224⟩,⟨Z2254,Z5626,Z2254,Z2254⟩,⟨(R u126 Z3197 126),Z6464,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z573,Z4750,(R Z7418 u104 104),Z573⟩,⟨(R u23 Z1562 23),(R (R Z5329 u90 90) u93 93),(R u23 Z1562 23),(R u23 Z1562 23)⟩,⟨Z2461,Z5725,Z2461,Z2461⟩,⟨Z3503,Z6718,Z3503,Z3503⟩⟩,⟨⟨Z754,Z4866,Z7780,Z754⟩,⟨(R (R (R Z1791 u3 3) u39 39) u43 43),(R Z5407 u90 90),(R (R (R Z1791 u3 3) u39 39) u43 43),(R (R (R Z1791 u3 3) u39 39) u43 43)⟩,⟨Z2657,Z5976,Z2657,Z2657⟩,⟨Z3787,Z6812,Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4256 u90 90),Z6939,(R u65 Z70 65)⟩,⟨(R u92 (R u84 Z1013 84) 92),Z5014,(R u92 (R u84 Z1013 84) 92),(R u92 (R u84 Z1013 84) 92)⟩,⟨(R u121 Z2117 121),(R (R Z5547 u93 93) u117 117),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z2947 57),Z6294,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4506 u100 100),Z7161,(R u65 Z431 65)⟩,⟨Z1341,(R Z5243 u117 117),Z1341,Z1341⟩,⟨Z2281,(R Z5649 u117 117),Z2281,Z2281⟩,⟨Z3317,Z6518,Z3317,Z3317⟩⟩,⟨⟨(R u92 Z592 92),(R Z4789 u90 90),(R Z7481 u104 104),(R u92 Z592 92)⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z5347 u90 90),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R u57 Z2512 57),Z5781,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3642,Z6740,Z3642,Z3642⟩⟩,⟨⟨Z796,Z4901,(R Z7810 u104 104),Z796⟩,⟨Z1830,(R Z5424 u93 93),Z1830,Z1830⟩,⟨Z2677,Z6016,Z2677,Z2677⟩,⟨Z3839,Z6832,Z3839,Z3839⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4306 u90 90),Z7041,(R u71 (R u65 Z233 65) 71)⟩,⟨Z1088,(R Z5043 u117 117),Z1088,Z1088⟩,⟨Z2166,(R Z5576 u93 93),Z2166,Z2166⟩,⟨(R u121 Z2963 121),Z6352,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z479,Z4638,(R Z7243 u104 104),Z479⟩,⟨Z1387,Z5270,Z1387,Z1387⟩,⟨(R u126 Z2380 126),(R Z5669 u100 100),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3359,Z6600,Z3359,Z3359⟩⟩,⟨⟨Z654,(R Z4820 u93 93),Z7605,Z654⟩,⟨(R u65 Z1700 65),(R Z5365 u90 90),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2590,Z5836,Z2590,Z2590⟩,⟨Z3689,(R Z6759 u104 104),Z3689,Z3689⟩⟩,⟨⟨(R u1 Z814 1),(R Z4946 u90 90),(R Z7836 u104 104),(R u1 Z814 1)⟩,⟨Z1898,(R Z5451 u100 100),Z1898,Z1898⟩,⟨(R (R Z2740 u54 54) u61 61),Z6060,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3885,Z6859,Z3885,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4042,Z6884,(R u65 Z26 65)⟩,⟨(R u84 Z891 84),(R Z4978 u93 93),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1957,(R Z5513 u93 93),Z1957,Z1957⟩,⟨Z2859,Z6182,Z2859,Z2859⟩⟩,⟨⟨(R u71 Z320 71),(R Z4410 u93 93),Z7073,(R u71 Z320 71)⟩,⟨(R u23 (R u7 Z1145 7) 23),(R Z5201 u90 90),(R u23 (R u7 Z1145 7) 23),(R u23 (R u7 Z1145 7) 23)⟩,⟨(R u107 Z2228 107),(R Z5597 u100 100),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u121 (R u107 Z3060 107) 121),Z6426,(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨Z546,(R Z4720 u117 117),Z7325,Z546⟩,⟨(R u62 (R u30 Z1513 30) 62),(R Z5316 u90 90),(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨(R u107 Z2434 107),(R Z5699 u100 100),(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3445,(R Z6682 u104 104),Z3445,Z3445⟩⟩,⟨⟨(R Z703 u94 94),(R Z4848 u100 100),Z7708,(R Z703 u94 94)⟩,⟨Z1758,(R Z5395 u90 90),Z1758,Z1758⟩,⟨Z2635,(R Z5871 u117 117),Z2635,Z2635⟩,⟨Z3759,Z6790,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4116,Z6901,(R u1 Z42 1)⟩,⟨(R u84 Z1000 84),(R Z4997 u100 100),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨Z2041,(R (R Z5530 u93 93) u100 100),Z2041,Z2041⟩,⟨Z2908,Z6240,Z2908,Z2908⟩⟩,⟨⟨(R u1 Z389 1),(R Z4474 u100 100),(R Z7140 u104 104),(R u1 Z389 1)⟩,⟨Z1228,(R Z5227 u93 93),Z1228,Z1228⟩,⟨Z2258,Z5632,Z2258,Z2258⟩,⟨(R u126 Z3207 126),Z6484,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z577,(R Z4772 u100 100),Z7458,Z577⟩,⟨Z1586,(R (R Z5334 u90 90) u93 93),Z1586,Z1586⟩,⟨(R (R Z2477 u46 46) u64 64),Z5740,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3563,Z6724,Z3563,Z3563⟩⟩,⟨⟨Z774,Z4886,(R Z7789 u104 104),Z774⟩,⟨(R Z1814 u100 100),(R Z5411 u90 90),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2661,Z5986,Z2661,Z2661⟩,⟨Z3805,Z6816,Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4266 u90 90) u100 100),Z6951,(R u71 (R u65 Z126 65) 71)⟩,⟨Z1023,Z5019,Z1023,Z1023⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z5560 u93 93),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u121 Z2951 121),Z6306,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z453,Z4526,(R Z7166 u104 104),Z453⟩,⟨(R Z1365 u28 28),(R Z5247 u100 100),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z5655 u100 100),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3322,Z6530,Z3322,Z3322⟩⟩,⟨⟨(R (R Z620 u5 5) u15 15),(R (R Z4795 u90 90) u117 117),Z7516,(R (R Z620 u5 5) u15 15)⟩,⟨(R u92 Z1649 92),(R Z5351 u90 90),(R u92 Z1649 92),(R u92 Z1649 92)⟩,⟨(R u121 Z2542 121),Z5786,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3649,Z6744,Z3649,Z3649⟩⟩,⟨⟨Z800,Z4924,Z7817,Z800⟩,⟨Z1834,(R Z5428 u93 93),Z1834,Z1834⟩,⟨Z2693,Z6024,Z2693,Z2693⟩,⟨Z3860,Z6837,Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R (R Z269 u5 5) u8 8),(R Z4322 u100 100),Z7049,(R (R Z269 u5 5) u8 8)⟩,⟨Z1108,(R Z5047 u117 117),Z1108,Z1108⟩,⟨Z2177,(R Z5580 u93 93),Z2177,Z2177⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6360,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z488,Z4654,(R Z7267 u104 104),Z488⟩,⟨(R u92 Z1427 92),Z5287,(R u92 Z1427 92),(R u92 Z1427 92)⟩,⟨(R u126 Z2388 126),(R Z5681 u100 100),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3376,Z6618,Z3376,Z3376⟩⟩,⟨⟨Z663,(R Z4825 u93 93),(R Z7613 u104 104),Z663⟩,⟨Z1706,(R (R Z5369 u90 90) u117 117),Z1706,Z1706⟩,⟨Z2598,Z5841,Z2598,Z2598⟩,⟨Z3708,Z6764,Z3708,Z3708⟩⟩,⟨⟨(R u65 Z840 65),(R Z4950 u90 90),(R Z7846 u104 104),(R u65 Z840 65)⟩,⟨Z1919,Z5470,Z1919,Z1919⟩,⟨(R u126 Z2812 126),Z6098,(R u126 Z2812 126),(R u126 Z2812 126)⟩,⟨Z3984,Z6863,Z3984,Z3984⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4000,Z6868,(R u1 Z6 1)⟩,⟨(R u65 Z851 65),(R Z4966 u93 93),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1924,Z5494,Z1924,Z1924⟩,⟨(R Z2821 u117 117),Z6126,(R Z2821 u117 117),(R Z2821 u117 117)⟩⟩,⟨⟨Z289,Z4358,Z7056,Z289⟩,⟨(R Z1123 u94 94),(R Z5053 u117 117),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2187,(R Z5585 u93 93),Z2187,Z2187⟩,⟨(R u57 Z3029 57),Z6394,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z493,Z4682,Z7276,Z493⟩,⟨(R u92 Z1439 92),Z5301,(R u92 Z1439 92),(R u92 Z1439 92)⟩,⟨Z2401,(R Z5687 u100 100),Z2401,Z2401⟩,⟨Z3415,(R Z6636 u104 104),Z3415,Z3415⟩⟩,⟨⟨Z680,Z4836,Z7629,Z680⟩,⟨Z1724,(R Z5376 u90 90),Z1724,Z1724⟩,⟨Z2610,Z5855,Z2610,Z2610⟩,⟨Z3735,Z6772,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4072,Z6889,(R u65 Z31 65)⟩,⟨(R u84 Z906 84),Z4985,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R Z1972 u104 104),(R Z5518 u93 93),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R Z2876 u87 87),Z6200,(R Z2876 u87 87),(R Z2876 u87 87)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4424 u100 100),Z7078,(R u71 Z329 71)⟩,⟨Z1197,(R Z5206 u90 90),Z1197,Z1197⟩,⟨(R u107 Z2237 107),Z5607,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),Z6442,(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z553,(R Z4739 u100 100),Z7375,Z553⟩,⟨(R u62 (R u30 Z1520 30) 62),(R Z5322 u90 90),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨(R u107 Z2440 107),(R (R Z5704 u100 100) u117 117),(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3471,Z6708,Z3471,Z3471⟩⟩,⟨⟨(R u71 Z740 71),Z4856,Z7729,(R u71 Z740 71)⟩,⟨Z1763,(R Z5400 u90 90),Z1763,Z1763⟩,⟨Z2646,Z5962,Z2646,Z2646⟩,⟨Z3775,Z6799,Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4208 u100 100),Z6924,(R u65 Z63 65)⟩,⟨(R u92 (R u84 Z1005 84) 92),Z5005,(R u92 (R u84 Z1005 84) 92),(R u92 (R u84 Z1005 84) 92)⟩,⟨(R (R Z2053 u8 8) u39 39),(R Z5537 u93 93),(R (R Z2053 u8 8) u39 39),(R (R Z2053 u8 8) u39 39)⟩,⟨(R (R Z2929 u104 104) u128 128),Z6262,(R (R Z2929 u104 104) u128 128),(R (R Z2929 u104 104) u128 128)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4488 u100 100),Z7150,(R u65 Z418 65)⟩,⟨(R u57 Z1248 57),(R Z5232 u93 93),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u107 Z2269 107),(R Z5639 u117 117),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R (R Z3233 u61 61) u64 64),Z6502,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u92 Z584 92),Z4782,Z7466,(R u92 Z584 92)⟩,⟨(R (R Z1603 u87 87) u93 93),(R (R Z5339 u90 90) u93 93),(R (R Z1603 u87 87) u93 93),(R (R Z1603 u87 87) u93 93)⟩,⟨(R (R Z2501 u104 104) u128 128),Z5772,(R (R Z2501 u104 104) u128 128),(R (R Z2501 u104 104) u128 128)⟩,⟨Z3579,Z6731,Z3579,Z3579⟩⟩,⟨⟨Z785,Z4891,Z7800,Z785⟩,⟨Z1823,(R Z5416 u90 90),Z1823,Z1823⟩,⟨Z2666,Z6000,Z2666,Z2666⟩,⟨Z3828,Z6822,Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R (R (R Z164 u3 3) u8 8) u20 20),(R Z4292 u90 90),(R Z7011 u104 104),(R (R (R Z164 u3 3) u8 8) u20 20)⟩,⟨(R (R Z1074 u93 93) u117 117),Z5036,(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨Z2140,(R (R Z5568 u93 93) u117 117),Z2140,Z2140⟩,⟨(R u121 Z2956 121),(R Z6330 u104 104),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z461,Z4548,Z7198,Z461⟩,⟨(R u92 Z1373 92),(R Z5253 u100 100),(R u92 Z1373 92),(R u92 Z1373 92)⟩,⟨Z2336,(R Z5661 u100 100),Z2336,Z2336⟩,⟨Z3339,(R Z6582 u104 104),Z3339,Z3339⟩⟩,⟨⟨(R Z646 u93 93),Z4800,Z7548,(R Z646 u93 93)⟩,⟨(R u1 Z1668 1),(R (R Z5357 u90 90) u100 100),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2570,(R Z5824 u117 117),Z2570,Z2570⟩,⟨Z3661,Z6751,Z3661,Z3661⟩⟩,⟨⟨Z805,(R (R Z4938 u90 90) u93 93),(R Z7826 u104 104),Z805⟩,⟨Z1839,Z5440,Z1839,Z1839⟩,⟨(R u84 Z2701 84),Z6040,(R u84 Z2701 84),(R u84 Z2701 84)⟩,⟨Z3866,(R Z6851 u104 104),Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),Z4010,(R Z6875 u104 104),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨Z859,(R Z4971 u93 93),Z859,Z859⟩,⟨Z1937,Z5502,Z1937,Z1937⟩,⟨(R u23 Z2829 23),(R Z6150 u104 104),(R u23 Z2829 23),(R u23 Z2829 23)⟩⟩,⟨⟨Z293,(R (R Z4374 u93 93) u100 100),(R Z7063 u104 104),Z293⟩,⟨(R Z1128 u94 94),(R Z5193 u90 90),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u107 Z2219 107),(R Z5590 u100 100),(R u107 Z2219 107),(R u107 Z2219 107)⟩,⟨(R u121 Z3046 121),Z6406,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R (R (R Z519 u3 3) u15 15) u43 43),Z4698,Z7294,(R (R (R Z519 u3 3) u15 15) u43 43)⟩,⟨(R u30 Z1453 30),(R Z5307 u117 117),(R u30 Z1453 30),(R u30 Z1453 30)⟩,⟨(R (R (R Z2427 u15 15) u39 39) u43 43),(R Z5691 u100 100),(R (R (R Z2427 u15 15) u39 39) u43 43),(R (R (R Z2427 u15 15) u39 39) u43 43)⟩,⟨Z3427,Z6650,Z3427,Z3427⟩⟩,⟨⟨Z689,(R Z4841 u100 100),Z7669,Z689⟩,⟨Z1734,(R Z5380 u90 90),Z1734,Z1734⟩,⟨Z2618,Z5862,Z2618,Z2618⟩,⟨Z3750,Z6780,Z3750,Z3750⟩⟩⟩,⟨⟨⟨Z35,Z4094,Z6894,Z35⟩,⟨(R (R Z941 u3 3) u20 20),Z4989,(R (R Z941 u3 3) u20 20),(R (R Z941 u3 3) u20 20)⟩,⟨(R Z1976 u104 104),(R (R Z5522 u93 93) u100 100),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2885,(R Z6214 u104 104),Z2885,Z2885⟩⟩,⟨⟨(R u71 Z362 71),Z4450,Z7100,(R u71 Z362 71)⟩,⟨(R u84 Z1221 84),(R Z5218 u117 117),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u107 Z2241 107),Z5614,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R Z3118 u128 128),Z6450,(R Z3118 u128 128),(R Z3118 u128 128)⟩⟩,⟨⟨Z561,Z4746,Z7397,Z561⟩,⟨Z1557,(R Z5326 u90 90),Z1557,Z1557⟩,⟨Z2451,Z5710,Z2451,Z2451⟩,⟨Z3491,Z6715,Z3491,Z3491⟩⟩,⟨⟨(R u71 Z748 71),Z4863,Z7774,(R u71 Z748 71)⟩,⟨(R (R (R Z1787 u3 3) u39 39) u43 43),(R (R Z5404 u90 90) u117 117),(R (R (R Z1787 u3 3) u39 39) u43 43),(R (R (R Z1787 u3 3) u39 39) u43 43)⟩,⟨Z2652,Z5970,Z2652,Z2652⟩,⟨Z3782,Z6809,Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4242,Z6934,(R u65 Z67 65)⟩,⟨(R u92 (R u84 Z1010 84) 92),Z5009,(R u92 (R u84 Z1010 84) 92),(R u92 (R u84 Z1010 84) 92)⟩,⟨(R u57 Z2102 57),(R Z5541 u93 93),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z2941 57),Z6286,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4496 u100 100),Z7156,(R u65 Z427 65)⟩,⟨(R u30 Z1293 30),Z5236,(R u30 Z1293 30),(R u30 Z1293 30)⟩,⟨(R u107 Z2275 107),(R Z5643 u117 117),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R Z3259 u128 128),Z6512,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R u92 Z589 92),(R Z4786 u90 90),(R Z7474 u104 104),(R u92 Z589 92)⟩,⟨(R u30 Z1608 30),(R Z5344 u90 90),(R u30 Z1608 30),(R u30 Z1608 30)⟩,⟨(R (R Z2506 u104 104) u128 128),Z5778,(R (R Z2506 u104 104) u128 128),(R (R Z2506 u104 104) u128 128)⟩,⟨Z3620,Z6735,Z3620,Z3620⟩⟩,⟨⟨Z791,Z4896,Z7806,Z791⟩,⟨Z1827,(R Z5420 u93 93),Z1827,Z1827⟩,⟨Z2671,(R Z6010 u104 104),Z2671,Z2671⟩,⟨Z3833,Z6828,Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4300 u90 90) u117 117),(R Z7029 u104 104),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1079,Z5040,Z1079,Z1079⟩,⟨(R (R Z2161 u46 46) u58 58),(R (R Z5573 u93 93) u117 117),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u121 Z2960 121),Z6342,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z470,Z4582,Z7220,Z470⟩,⟨Z1381,Z5258,Z1381,Z1381⟩,⟨Z2346,(R Z5666 u100 100),Z2346,Z2346⟩,⟨Z3353,Z6592,Z3353,Z3353⟩⟩,⟨⟨(R Z651 u93 93),(R (R Z4814 u93 93) u100 100),Z7598,(R Z651 u93 93)⟩,⟨(R u65 Z1694 65),(R (R Z5361 u90 90) u100 100),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2585 u54 54) u58 58),Z5829,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3671,Z6756,Z3671,Z3671⟩⟩,⟨⟨Z809,(R Z4942 u90 90),Z7832,Z809⟩,⟨Z1888,(R Z5447 u100 100),Z1888,Z1888⟩,⟨(R u84 Z2710 84),Z6054,(R u84 Z2710 84),(R u84 Z2710 84)⟩,⟨Z3881,Z6856,Z3881,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4026,Z6879,(R u65 Z22 65)⟩,⟨(R Z887 u20 20),(R (R Z4975 u93 93) u117 117),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R (R Z1950 u46 46) u54 54),(R (R Z5509 u93 93) u100 100),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u23 Z2843 23),Z6164,(R u23 Z2843 23),(R u23 Z2843 23)⟩⟩,⟨⟨Z297,(R Z4396 u93 93),Z7069,Z297⟩,⟨(R u23 (R u7 Z1139 7) 23),(R Z5197 u90 90),(R u23 (R u7 Z1139 7) 23),(R u23 (R u7 Z1139 7) 23)⟩,⟨(R u107 Z2223 107),(R (R Z5594 u100 100) u117 117),(R u107 Z2223 107),(R u107 Z2223 107)⟩,⟨(R u121 Z3057 121),Z6420,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u107 Z535 107),Z4708,Z7300,(R u107 Z535 107)⟩,⟨(R u62 (R u30 Z1507 30) 62),(R (R Z5313 u90 90) u93 93),(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨Z2431,(R Z5695 u100 100),Z2431,Z2431⟩,⟨Z3439,(R Z6674 u104 104),Z3439,Z3439⟩⟩,⟨⟨(R Z699 u94 94),(R (R Z4845 u100 100) u117 117),Z7701,(R Z699 u94 94)⟩,⟨Z1755,(R Z5392 u90 90),Z1755,Z1755⟩,⟨Z2632,Z5868,Z2632,Z2632⟩,⟨Z3756,Z6786,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4110,Z6898,(R u1 Z39 1)⟩,⟨(R Z969 u87 87),(R Z4994 u100 100),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R u71 Z2021 71),(R (R Z5527 u93 93) u100 100),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R Z2900 u54 54) u64 64),Z6232,(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z368 71),Z4464,Z7121,(R u71 Z368 71)⟩,⟨(R u84 Z1225 84),(R (R Z5223 u93 93) u100 100),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2255,Z5627,Z2255,Z2255⟩,⟨(R u126 Z3198 126),Z6468,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z574,(R Z4768 u90 90),Z7437,Z574⟩,⟨(R u23 Z1564 23),(R (R Z5330 u90 90) u93 93),(R u23 Z1564 23),(R u23 Z1564 23)⟩,⟨Z2463,Z5732,Z2463,Z2463⟩,⟨Z3505,Z6719,Z3505,Z3505⟩⟩,⟨⟨Z758,Z4867,(R Z7782 u104 104),Z758⟩,⟨(R u107 Z1802 107),(R (R Z5408 u90 90) u117 117),(R u107 Z1802 107),(R u107 Z1802 107)⟩,⟨Z2658,Z5978,Z2658,Z2658⟩,⟨Z3789,(R Z6813 u104 104),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4260 u90 90) u93 93),Z6940,(R u65 Z71 65)⟩,⟨(R u92 (R u84 Z1014 84) 92),Z5015,(R u92 (R u84 Z1014 84) 92),(R u92 (R u84 Z1014 84) 92)⟩,⟨(R u121 Z2119 121),(R Z5548 u93 93),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6298,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z436,(R Z4508 u100 100),(R Z7163 u104 104),Z436⟩,⟨Z1358,Z5244,Z1358,Z1358⟩,⟨(R Z2294 u100 100),Z5650,(R Z2294 u100 100),(R Z2294 u100 100)⟩,⟨Z3318,Z6524,Z3318,Z3318⟩⟩,⟨⟨Z594,(R Z4792 u90 90),Z7488,Z594⟩,⟨(R u92 Z1637 92),(R (R Z5348 u90 90) u117 117),(R u92 Z1637 92),(R u92 Z1637 92)⟩,⟨(R u57 Z2518 57),Z5782,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3644,Z6741,Z3644,Z3644⟩⟩,⟨⟨Z797,Z4903,Z7813,Z797⟩,⟨Z1831,(R Z5425 u93 93),Z1831,Z1831⟩,⟨Z2678,Z6018,Z2678,Z2678⟩,⟨Z3854,Z6833,Z3854,Z3854⟩⟩⟩,⟨⟨⟨Z247,(R Z4308 u90 90),Z7044,Z247⟩,⟨(R u30 Z1090 30),Z5044,(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨Z2171,(R (R Z5577 u93 93) u117 117),Z2171,Z2171⟩,⟨(R u121 Z2964 121),Z6354,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z481,Z4644,Z7258,Z481⟩,⟨Z1393,Z5274,Z1393,Z1393⟩,⟨(R u126 Z2382 126),(R Z5670 u100 100),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3372,Z6602,Z3372,Z3372⟩⟩,⟨⟨(R u30 Z655 30),(R (R Z4822 u93 93) u117 117),(R Z7607 u104 104),(R u30 Z655 30)⟩,⟨(R u65 Z1701 65),(R Z5366 u90 90),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2592,Z5838,Z2592,Z2592⟩,⟨Z3691,Z6760,Z3691,Z3691⟩⟩,⟨⟨(R u1 Z817 1),(R Z4947 u90 90),Z7842,(R u1 Z817 1)⟩,⟨Z1899,(R Z5452 u100 100),Z1899,Z1899⟩,⟨(R (R Z2741 u54 54) u61 61),Z6068,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3974,Z6860,Z3974,Z3974⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4046,Z6885,(R u65 Z27 65)⟩,⟨(R u84 Z894 84),(R Z4979 u100 100),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1960,(R Z5514 u93 93),Z1960,Z1960⟩,⟨Z2868,Z6184,Z2868,Z2868⟩⟩,⟨⟨(R u71 Z322 71),(R Z4412 u93 93),Z7074,(R u71 Z322 71)⟩,⟨(R u23 (R u7 Z1146 7) 23),(R Z5202 u90 90),(R u23 (R u7 Z1146 7) 23),(R u23 (R u7 Z1146 7) 23)⟩,⟨(R u107 Z2233 107),Z5598,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3071,Z6428,Z3071,Z3071⟩⟩,⟨⟨Z547,Z4722,Z7346,Z547⟩,⟨(R u62 (R u30 Z1515 30) 62),(R Z5317 u90 90),(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨Z2435,(R Z5700 u100 100),Z2435,Z2435⟩,⟨Z3449,(R Z6686 u104 104),Z3449,Z3449⟩⟩,⟨⟨(R Z704 u94 94),Z4849,(R Z7713 u104 104),(R Z704 u94 94)⟩,⟨(R Z1759 u100 100),(R Z5396 u90 90),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2640,Z5872,Z2640,Z2640⟩,⟨Z3760,Z6791,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4192 u90 90),(R Z6912 u104 104),(R u1 Z43 1)⟩,⟨(R u92 (R u84 Z1001 84) 92),(R Z4999 u100 100),(R u92 (R u84 Z1001 84) 92),(R u92 (R u84 Z1001 84) 92)⟩,⟨Z2042,(R (R Z5531 u93 93) u100 100),Z2042,Z2042⟩,⟨Z2911,Z6244,Z2911,Z2911⟩⟩,⟨⟨(R u1 Z392 1),(R Z4476 u100 100),Z7145,(R u1 Z392 1)⟩,⟨(R Z1232 u87 87),(R Z5228 u93 93),(R Z1232 u87 87),(R Z1232 u87 87)⟩,⟨Z2259,Z5633,Z2259,Z2259⟩,⟨(R (R u126 (R Z3210 u94 94) 126) u128 128),Z6486,(R (R u126 (R Z3210 u94 94) 126) u128 128),(R (R u126 (R Z3210 u94 94) 126) u128 128)⟩⟩,⟨⟨(R u92 Z578 92),Z4774,Z7459,(R u92 Z578 92)⟩,⟨Z1589,(R (R Z5335 u90 90) u93 93),Z1589,Z1589⟩,⟨(R (R Z2480 u46 46) u64 64),Z5741,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3564,Z6725,Z3564,Z3564⟩⟩,⟨⟨Z777,Z4887,(R Z7790 u104 104),Z777⟩,⟨Z1819,(R (R Z5412 u90 90) u117 117),Z1819,Z1819⟩,⟨Z2662,Z5988,Z2662,Z2662⟩,⟨Z3806,Z6817,Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4268 u90 90) u100 100),Z6953,(R u71 (R u65 Z127 65) 71)⟩,⟨Z1032,Z5020,Z1032,Z1032⟩,⟨(R u121 Z2126 121),(R Z5563 u93 93),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2952 121),Z6308,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z455,Z4530,Z7173,Z455⟩,⟨(R u92 Z1368 92),(R Z5248 u100 100),(R u92 Z1368 92),(R u92 Z1368 92)⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z5656 u100 100),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3326,Z6532,Z3326,Z3326⟩⟩,⟨⟨(R (R Z621 u5 5) u15 15),(R Z4796 u90 90),Z7520,(R (R Z621 u5 5) u15 15)⟩,⟨(R (R Z1656 u94 94) u128 128),(R (R Z5352 u90 90) u100 100),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨(R u121 Z2547 121),Z5787,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3651,Z6745,Z3651,Z3651⟩⟩,⟨⟨Z801,Z4926,Z7822,Z801⟩,⟨Z1835,(R Z5430 u93 93),Z1835,Z1835⟩,⟨Z2694,Z6026,Z2694,Z2694⟩,⟨Z3861,Z6838,Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R (R Z270 u5 5) u8 8),(R Z4324 u100 100),Z7050,(R (R Z270 u5 5) u8 8)⟩,⟨Z1114,Z5048,Z1114,Z1114⟩,⟨Z2180,(R (R Z5581 u93 93) u117 117),Z2180,Z2180⟩,⟨Z3018,Z6366,Z3018,Z3018⟩⟩,⟨⟨(R Z489 u90 90),Z4662,Z7270,(R Z489 u90 90)⟩,⟨(R u92 (R u84 Z1428 84) 92),Z5291,(R u92 (R u84 Z1428 84) 92),(R u92 (R u84 Z1428 84) 92)⟩,⟨(R u126 Z2390 126),(R Z5682 u100 100),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3378,Z6620,Z3378,Z3378⟩⟩,⟨⟨(R u30 Z664 30),(R Z4826 u100 100),Z7614,(R u30 Z664 30)⟩,⟨Z1712,(R Z5370 u90 90),Z1712,Z1712⟩,⟨Z2602,Z5842,Z2602,Z2602⟩,⟨Z3710,Z6766,Z3710,Z3710⟩⟩,⟨⟨(R u65 Z843 65),(R Z4951 u90 90),(R Z7848 u104 104),(R u65 Z843 65)⟩,⟨(R Z1920 u117 117),Z5485,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u126 Z2813 126),Z6100,(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨(R Z3986 u90 90),(R Z6864 u104 104),(R Z3986 u90 90),(R Z3986 u90 90)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4002 u100 100),(R Z6869 u104 104),(R u1 Z7 1)⟩,⟨(R u65 Z853 65),(R (R Z4967 u93 93) u100 100),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1925,Z5497,Z1925,Z1925⟩,⟨Z2825,Z6136,Z2825,Z2825⟩⟩,⟨⟨Z290,Z4362,Z7059,Z290⟩,⟨(R Z1124 u94 94),Z5054,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2188,(R Z5586 u93 93),Z2188,Z2188⟩,⟨(R u57 Z3031 57),Z6398,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R (R Z514 u3 3) u15 15),Z4684,(R Z7283 u104 104),(R (R Z514 u3 3) u15 15)⟩,⟨(R u92 (R u84 Z1440 84) 92),(R Z5303 u117 117),(R u92 (R u84 Z1440 84) 92),(R u92 (R u84 Z1440 84) 92)⟩,⟨Z2404,(R Z5688 u100 100),Z2404,Z2404⟩,⟨Z3422,Z6638,Z3422,Z3422⟩⟩,⟨⟨Z682,Z4837,Z7632,Z682⟩,⟨Z1726,(R Z5377 u90 90),Z1726,Z1726⟩,⟨Z2611,(R Z5858 u117 117),Z2611,Z2611⟩,⟨Z3737,Z6773,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4076 u100 100),Z6890,(R u65 Z32 65)⟩,⟨Z909,Z4986,Z909,Z909⟩,⟨(R Z1973 u104 104),(R Z5519 u93 93),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R (R Z2877 u87 87) u117 117),Z6202,(R (R Z2877 u87 87) u117 117),(R (R Z2877 u87 87) u117 117)⟩⟩,⟨⟨(R u71 Z331 71),Z4430,Z7079,(R u71 Z331 71)⟩,⟨(R (R Z1208 u8 8) u20 20),(R Z5207 u90 90),(R (R Z1208 u8 8) u20 20),(R (R Z1208 u8 8) u20 20)⟩,⟨(R u107 Z2238 107),Z5610,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u92 Z3106 92),Z6444,(R u92 Z3106 92),(R u92 Z3106 92)⟩⟩,⟨⟨Z555,Z4741,(R Z7378 u104 104),Z555⟩,⟨Z1553,(R (R Z5323 u90 90) u117 117),Z1553,Z1553⟩,⟨Z2441,(R Z5705 u100 100),Z2441,Z2441⟩,⟨Z3472,Z6710,Z3472,Z3472⟩⟩,⟨⟨(R u71 Z742 71),Z4857,Z7732,(R u71 Z742 71)⟩,⟨(R Z1764 u100 100),(R Z5401 u90 90),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨Z2647,Z5964,Z2647,Z2647⟩,⟨Z3776,Z6805,Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4232,Z6925,(R u65 Z64 65)⟩,⟨(R u92 (R u84 Z1007 84) 92),Z5006,(R u92 (R u84 Z1007 84) 92),(R u92 (R u84 Z1007 84) 92)⟩,⟨(R (R Z2055 u8 8) u39 39),(R (R Z5538 u93 93) u117 117),(R (R Z2055 u8 8) u39 39),(R (R Z2055 u8 8) u39 39)⟩,⟨(R (R Z2930 u104 104) u128 128),Z6268,(R (R Z2930 u104 104) u128 128),(R (R Z2930 u104 104) u128 128)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4490 u100 100),(R Z7153 u104 104),(R u65 Z421 65)⟩,⟨(R u121 Z1276 121),(R Z5233 u93 93),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u107 Z2271 107),Z5640,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R (R Z3234 u61 61) u64 64),Z6506,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u92 Z586 92),Z4783,(R Z7469 u104 104),(R u92 Z586 92)⟩,⟨(R Z1604 u87 87),(R (R Z5340 u90 90) u100 100),(R Z1604 u87 87),(R Z1604 u87 87)⟩,⟨(R Z2503 u128 128),Z5773,(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3591,Z6732,Z3591,Z3591⟩⟩,⟨⟨Z787,Z4892,Z7801,Z787⟩,⟨Z1824,(R Z5417 u90 90),Z1824,Z1824⟩,⟨Z2667,Z6002,Z2667,Z2667⟩,⟨Z3829,Z6823,Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R (R Z165 u3 3) u20 20),(R Z4294 u90 90),Z7012,(R (R Z165 u3 3) u20 20)⟩,⟨(R (R (R Z1075 u87 87) u93 93) u117 117),Z5037,(R (R (R Z1075 u87 87) u93 93) u117 117),(R (R (R Z1075 u87 87) u93 93) u117 117)⟩,⟨Z2151,(R Z5569 u93 93),Z2151,Z2151⟩,⟨(R u121 Z2957 121),Z6334,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z462,Z4562,Z7199,Z462⟩,⟨(R u92 Z1375 92),(R (R Z5254 u100 100) u117 117),(R u92 Z1375 92),(R u92 Z1375 92)⟩,⟨Z2342,(R Z5662 u100 100),Z2342,Z2342⟩,⟨Z3341,(R Z6584 u104 104),Z3341,Z3341⟩⟩,⟨⟨Z647,Z4806,(R Z7559 u104 104),Z647⟩,⟨(R u1 Z1672 1),(R (R Z5358 u90 90) u100 100),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2576,Z5826,Z2576,Z2576⟩,⟨Z3663,Z6752,Z3663,Z3663⟩⟩,⟨⟨Z806,(R Z4939 u90 90),Z7827,Z806⟩,⟨Z1844,(R Z5443 u100 100),Z1844,Z1844⟩,⟨Z2703,Z6042,Z2703,Z2703⟩,⟨Z3868,Z6853,Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4012,(R Z6876 u104 104),(R u65 Z19 65)⟩,⟨Z864,(R Z4972 u93 93),Z864,Z864⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z5503 u117 117),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z2830,Z6154,Z2830,Z2830⟩⟩,⟨⟨Z294,(R (R Z4376 u93 93) u100 100),Z7064,Z294⟩,⟨(R u23 (R u7 Z1132 7) 23),(R (R Z5194 u90 90) u93 93),(R u23 (R u7 Z1132 7) 23),(R u23 (R u7 Z1132 7) 23)⟩,⟨(R u107 Z2220 107),(R Z5591 u100 100),(R u107 Z2220 107),(R u107 Z2220 107)⟩,⟨(R u121 (R u107 Z3047 107) 121),Z6408,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R u107 Z523 107),Z4700,Z7295,(R u107 Z523 107)⟩,⟨Z1461,(R Z5308 u117 117),Z1461,Z1461⟩,⟨(R u107 Z2428 107),(R Z5692 u100 100),(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3428,(R Z6654 u104 104),Z3428,Z3428⟩⟩,⟨⟨Z691,(R Z4842 u100 100),Z7672,Z691⟩,⟨Z1743,(R Z5381 u90 90),Z1743,Z1743⟩,⟨Z2619,(R Z5864 u117 117),Z2619,Z2619⟩,⟨Z3752,Z6782,Z3752,Z3752⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4096,Z6895,(R u1 Z36 1)⟩,⟨(R u84 Z945 84),Z4990,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u71 Z2016 71),(R (R Z5524 u93 93) u100 100),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2888,Z6218,Z2888,Z2888⟩⟩,⟨⟨(R u71 Z363 71),Z4452,(R Z7102 u104 104),(R u71 Z363 71)⟩,⟨Z1222,Z5220,Z1222,Z1222⟩,⟨Z2242,Z5615,Z2242,Z2242⟩,⟨(R u126 (R u121 Z3151 121) 126),Z6452,(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨Z564,Z4748,(R Z7406 u104 104),Z564⟩,⟨(R u23 Z1558 23),(R (R Z5327 u90 90) u93 93),(R u23 Z1558 23),(R u23 Z1558 23)⟩,⟨Z2454,(R Z5713 u117 117),Z2454,Z2454⟩,⟨Z3495,Z6716,Z3495,Z3495⟩⟩,⟨⟨(R u71 Z749 71),(R Z4864 u117 117),(R Z7777 u104 104),(R u71 Z749 71)⟩,⟨(R (R Z1788 u3 3) u39 39),(R Z5405 u90 90),(R (R Z1788 u3 3) u39 39),(R (R Z1788 u3 3) u39 39)⟩,⟨Z2655,Z5972,Z2655,Z2655⟩,⟨Z3784,Z6810,Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4244,Z6937,(R u65 Z68 65)⟩,⟨(R u92 (R u84 Z1011 84) 92),Z5010,(R u92 (R u84 Z1011 84) 92),(R u92 (R u84 Z1011 84) 92)⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z5544 u93 93),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u57 Z2945 57),Z6288,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4500 u100 100) u117 117),(R Z7158 u104 104),(R u65 Z428 65)⟩,⟨(R u30 Z1305 30),Z5237,(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨(R u107 Z2278 107),Z5644,(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨(R Z3260 u128 128),(R Z6514 u104 104),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z590,(R (R Z4787 u90 90) u100 100),Z7477,Z590⟩,⟨Z1614,(R Z5345 u90 90),Z1614,Z1614⟩,⟨Z2507,(R Z5779 u117 117),Z2507,Z2507⟩,⟨Z3632,Z6737,Z3632,Z3632⟩⟩,⟨⟨Z794,(R Z4898 u117 117),(R Z7808 u104 104),Z794⟩,⟨Z1828,(R Z5421 u93 93),Z1828,Z1828⟩,⟨Z2672,(R Z6012 u104 104),Z2672,Z2672⟩,⟨Z3835,Z6830,Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4302 u90 90),Z7036,(R u71 (R u65 Z231 65) 71)⟩,⟨Z1082,Z5041,Z1082,Z1082⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z5574 u93 93),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u121 Z2961 121),Z6348,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z473,Z4584,(R Z7222 u104 104),Z473⟩,⟨Z1384,(R Z5264 u117 117),Z1384,Z1384⟩,⟨Z2347,(R Z5667 u100 100),Z2347,Z2347⟩,⟨Z3355,Z6594,Z3355,Z3355⟩⟩,⟨⟨Z652,(R Z4816 u93 93),(R Z7600 u104 104),Z652⟩,⟨(R u65 Z1695 65),(R (R Z5362 u90 90) u100 100),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2586 u54 54) u58 58),Z5831,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3672,Z6757,Z3672,Z3672⟩⟩,⟨⟨Z810,(R Z4944 u90 90),(R Z7833 u104 104),Z810⟩,⟨(R (R Z1893 u5 5) u39 39),(R Z5448 u100 100),(R (R Z1893 u5 5) u39 39),(R (R Z1893 u5 5) u39 39)⟩,⟨(R Z2713 u100 100),Z6056,(R Z2713 u100 100),(R Z2713 u100 100)⟩,⟨Z3882,Z6857,Z3882,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4030,Z6881,(R u65 Z23 65)⟩,⟨(R Z888 u20 20),(R Z4976 u93 93),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1955,(R Z5510 u93 93),Z1955,Z1955⟩,⟨Z2856,Z6172,Z2856,Z2856⟩⟩,⟨⟨(R u71 Z318 71),(R Z4400 u93 93),Z7070,(R u71 Z318 71)⟩,⟨(R u23 (R u7 Z1141 7) 23),(R Z5198 u90 90),(R u23 (R u7 Z1141 7) 23),(R u23 (R u7 Z1141 7) 23)⟩,⟨(R u107 Z2224 107),(R Z5595 u100 100),(R u107 Z2224 107),(R u107 Z2224 107)⟩,⟨(R u121 (R u107 Z3058 107) 121),Z6422,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u107 Z538 107),(R Z4710 u117 117),Z7303,(R u107 Z538 107)⟩,⟨(R u62 (R u30 Z1509 30) 62),(R Z5314 u90 90),(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨(R u107 Z2432 107),(R Z5696 u100 100),(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3441,(R Z6678 u104 104),Z3441,Z3441⟩⟩,⟨⟨(R Z701 u94 94),(R Z4846 u100 100),Z7705,(R Z701 u94 94)⟩,⟨Z1756,(R (R Z5393 u90 90) u117 117),Z1756,Z1756⟩,⟨Z2633,(R Z5869 u117 117),Z2633,Z2633⟩,⟨Z3757,(R Z6788 u104 104),Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4112,Z6899,(R u1 Z40 1)⟩,⟨(R u84 Z997 84),(R Z4995 u100 100),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u71 Z2022 71),(R (R (R Z5528 u93 93) u100 100) u117 117),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R Z2904 u54 54) u64 64),Z6234,(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩⟩,⟨⟨(R Z386 u104 104),(R Z4470 u100 100),(R Z7123 u104 104),(R Z386 u104 104)⟩,⟨(R u84 Z1226 84),(R Z5224 u93 93),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2256,Z5629,Z2256,Z2256⟩,⟨(R u126 Z3204 126),Z6472,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u92 Z575 92),(R Z4770 u93 93),(R Z7456 u104 104),(R u92 Z575 92)⟩,⟨Z1566,(R (R Z5332 u90 90) u93 93),Z1566,Z1566⟩,⟨Z2472,Z5736,Z2472,Z2472⟩,⟨Z3547,Z6720,Z3547,Z3547⟩⟩,⟨⟨Z770,Z4881,(R Z7787 u104 104),Z770⟩,⟨(R u107 Z1805 107),(R Z5409 u90 90),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2659,Z5980,Z2659,Z2659⟩,⟨Z3801,Z6814,Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4262 u90 90),Z6942,(R u71 (R u65 Z115 65) 71)⟩,⟨(R u92 (R u84 Z1016 84) 92),Z5016,(R u92 (R u84 Z1016 84) 92),(R u92 (R u84 Z1016 84) 92)⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z5549 u93 93),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u121 Z2949 121),Z6300,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z440,(R Z4510 u100 100),(R Z7164 u104 104),Z440⟩,⟨(R Z1363 u28 28),Z5245,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2295,Z5651,Z2295,Z2295⟩,⟨Z3319,Z6526,Z3319,Z3319⟩⟩,⟨⟨Z599,(R Z4793 u90 90),Z7506,Z599⟩,⟨(R u92 Z1638 92),(R Z5349 u90 90),(R u92 Z1638 92),(R u92 Z1638 92)⟩,⟨(R u121 Z2535 121),(R Z5783 u117 117),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3645,Z6742,Z3645,Z3645⟩⟩,⟨⟨Z798,(R Z4921 u90 90),Z7814,Z798⟩,⟨Z1832,(R Z5426 u93 93),Z1832,Z1832⟩,⟨Z2680,Z6020,Z2680,Z2680⟩,⟨Z3858,(R Z6834 u104 104),Z3858,Z3858⟩⟩⟩,⟨⟨⟨Z267,(R Z4316 u93 93),Z7046,Z267⟩,⟨Z1103,Z5045,Z1103,Z1103⟩,⟨Z2173,(R Z5578 u93 93),Z2173,Z2173⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6356,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z484,Z4650,(R Z7260 u104 104),Z484⟩,⟨(R u92 (R u84 Z1425 84) 92),Z5275,(R u92 (R u84 Z1425 84) 92),(R u92 (R u84 Z1425 84) 92)⟩,⟨(R u126 Z2384 126),(R Z5671 u100 100),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3373,(R Z6610 u104 104),Z3373,Z3373⟩⟩,⟨⟨Z657,(R Z4823 u93 93),Z7608,Z657⟩,⟨(R u65 Z1703 65),(R Z5367 u90 90),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2593,(R Z5839 u117 117),Z2593,Z2593⟩,⟨Z3696,Z6761,Z3696,Z3696⟩⟩,⟨⟨(R u1 Z825 1),(R (R Z4948 u90 90) u117 117),(R Z7844 u104 104),(R u1 Z825 1)⟩,⟨Z1902,(R Z5453 u100 100),Z1902,Z1902⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z6082 u104 104),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3976,Z6861,Z3976,Z3976⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4058 u90 90),Z6886,(R u65 Z28 65)⟩,⟨Z897,Z4980,Z897,Z897⟩,⟨Z1968,(R Z5515 u93 93),Z1968,Z1968⟩,⟨(R (R Z2873 u87 87) u117 117),Z6188,(R (R Z2873 u87 87) u117 117),(R (R Z2873 u87 87) u117 117)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4416 u93 93),Z7075,(R u71 Z324 71)⟩,⟨(R u23 (R u7 Z1148 7) 23),(R Z5203 u90 90),(R u23 (R u7 Z1148 7) 23),(R u23 (R u7 Z1148 7) 23)⟩,⟨(R u107 Z2234 107),Z5601,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R (R Z3092 u58 58) u64 64),(R Z6430 u104 104),(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨Z548,Z4724,(R Z7365 u104 104),Z548⟩,⟨(R u62 (R u30 Z1516 30) 62),(R Z5319 u90 90),(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨Z2437,(R Z5701 u100 100),Z2437,Z2437⟩,⟨Z3452,Z6690,Z3452,Z3452⟩⟩,⟨⟨(R u71 Z733 71),Z4852,Z7714,(R u71 Z733 71)⟩,⟨(R Z1760 u100 100),(R Z5397 u90 90),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2642,Z5956,Z2642,Z2642⟩,⟨Z3762,Z6793,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4196,Z6919,(R u1 Z44 1)⟩,⟨(R u84 Z1002 84),(R Z5000 u100 100),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z2044,(R Z5532 u93 93),Z2044,Z2044⟩,⟨(R (R Z2925 u104 104) u128 128),Z6248,(R (R Z2925 u104 104) u128 128),(R (R Z2925 u104 104) u128 128)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4482 u100 100),Z7146,(R u1 Z398 1)⟩,⟨Z1235,(R Z5229 u93 93),Z1235,Z1235⟩,⟨Z2260,Z5635,Z2260,Z2260⟩,⟨Z3211,Z6488,Z3211,Z3211⟩⟩,⟨⟨(R u92 Z580 92),Z4777,Z7461,(R u92 Z580 92)⟩,⟨Z1598,(R (R (R Z5336 u90 90) u93 93) u117 117),Z1598,Z1598⟩,⟨Z2484,Z5742,Z2484,Z2484⟩,⟨Z3568,(R Z6726 u104 104),Z3568,Z3568⟩⟩,⟨⟨(R (R Z779 u8 8) u15 15),Z4888,Z7791,(R (R Z779 u8 8) u15 15)⟩,⟨Z1820,(R (R Z5413 u90 90) u117 117),Z1820,Z1820⟩,⟨Z2663,Z5994,Z2663,Z2663⟩,⟨Z3823,Z6818,Z3823,Z3823⟩⟩⟩,⟨⟨⟨Z141,(R Z4274 u90 90),Z6957,Z141⟩,⟨(R u23 Z1038 23),Z5030,(R u23 Z1038 23),(R u23 Z1038 23)⟩,⟨(R u121 Z2128 121),(R Z5564 u93 93),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2953 121),Z6316,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z456,Z4532,Z7189,Z456⟩,⟨(R u92 Z1369 92),(R Z5250 u100 100),(R u92 Z1369 92),(R u92 Z1369 92)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z5657 u100 100),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3327,Z6574,Z3327,Z3327⟩⟩,⟨⟨(R (R Z625 u5 5) u15 15),(R Z4797 u90 90),(R Z7534 u104 104),(R (R Z625 u5 5) u15 15)⟩,⟨Z1659,(R (R Z5353 u90 90) u100 100),Z1659,Z1659⟩,⟨(R u121 Z2548 121),Z5788,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3653,Z6746,Z3653,Z3653⟩⟩,⟨⟨Z802,Z4934,(R Z7823 u104 104),Z802⟩,⟨Z1836,Z5433,Z1836,Z1836⟩,⟨(R u84 Z2696 84),Z6030,(R u84 Z2696 84),(R u84 Z2696 84)⟩,⟨Z3862,Z6848,Z3862,Z3862⟩⟩⟩,⟨⟨⟨Z285,Z4342,Z7051,Z285⟩,⟨Z1115,Z5050,Z1115,Z1115⟩,⟨Z2183,(R (R Z5582 u93 93) u117 117),Z2183,Z2183⟩,⟨(R u57 Z3019 57),Z6368,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R Z490 u90 90),Z4666,(R Z7273 u104 104),(R Z490 u90 90)⟩,⟨(R u92 (R u84 Z1429 84) 92),Z5296,(R u92 (R u84 Z1429 84) 92),(R u92 (R u84 Z1429 84) 92)⟩,⟨(R u126 Z2391 126),(R Z5684 u100 100),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3380,Z6622,Z3380,Z3380⟩⟩,⟨⟨(R u30 Z669 30),Z4828,Z7622,(R u30 Z669 30)⟩,⟨Z1718,(R Z5371 u90 90),Z1718,Z1718⟩,⟨Z2605,Z5850,Z2605,Z2605⟩,⟨Z3712,Z6767,Z3712,Z3712⟩⟩,⟨⟨(R u65 Z845 65),(R Z4952 u93 93),Z7851,(R u65 Z845 65)⟩,⟨(R Z1921 u117 117),Z5487,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u126 Z2815 126),Z6114,(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨(R Z3988 u90 90),Z6865,(R Z3988 u90 90),(R Z3988 u90 90)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z4004 u100 100),Z6872,(R u1 Z15 1)⟩,⟨(R u65 Z854 65),(R Z4968 u93 93),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1928,Z5498,Z1928,Z1928⟩,⟨Z2826,Z6138,Z2826,Z2826⟩⟩,⟨⟨Z291,Z4364,Z7060,Z291⟩,⟨(R Z1126 u94 94),Z5055,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u107 Z2216 107),(R Z5587 u100 100),(R u107 Z2216 107),(R u107 Z2216 107)⟩,⟨(R u57 Z3033 57),Z6400,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R (R (R Z515 u3 3) u15 15) u43 43),Z4688,(R Z7285 u104 104),(R (R (R Z515 u3 3) u15 15) u43 43)⟩,⟨(R u92 (R Z1443 u90 90) 92),Z5304,(R u92 (R Z1443 u90 90) 92),(R u92 (R Z1443 u90 90) 92)⟩,⟨(R (R (R Z2423 u15 15) u39 39) u43 43),(R (R Z5689 u100 100) u117 117),(R (R (R Z2423 u15 15) u39 39) u43 43),(R (R (R Z2423 u15 15) u39 39) u43 43)⟩,⟨Z3424,Z6644,Z3424,Z3424⟩⟩,⟨⟨Z683,(R Z4838 u100 100),Z7641,Z683⟩,⟨Z1729,(R (R Z5378 u90 90) u117 117),Z1729,Z1729⟩,⟨Z2612,(R Z5859 u117 117),Z2612,Z2612⟩,⟨Z3738,(R Z6774 u104 104),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4082,Z6892,(R u65 Z33 65)⟩,⟨(R Z915 u90 90),(R Z4987 u117 117),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R Z1974 u104 104),(R Z5520 u93 93),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2878,Z6206,Z2878,Z2878⟩⟩,⟨⟨(R (R u71 Z333 71) u87 87),Z4442,Z7080,(R (R u71 Z333 71) u87 87)⟩,⟨(R u84 Z1219 84),(R Z5208 u93 93),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u107 Z2239 107),Z5611,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u92 Z3107 92),Z6446,(R u92 Z3107 92),(R u92 Z3107 92)⟩⟩,⟨⟨Z557,Z4744,Z7381,Z557⟩,⟨Z1554,(R Z5324 u90 90),Z1554,Z1554⟩,⟨(R u107 Z2444 107),(R Z5706 u100 100),(R u107 Z2444 107),(R u107 Z2444 107)⟩,⟨Z3488,Z6713,Z3488,Z3488⟩⟩,⟨⟨(R u71 Z745 71),Z4861,Z7769,(R u71 Z745 71)⟩,⟨Z1765,(R Z5402 u90 90),Z1765,Z1765⟩,⟨Z2649,Z5966,Z2649,Z2649⟩,⟨Z3778,Z6806,Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4236,Z6928,(R u65 Z65 65)⟩,⟨(R u84 Z1008 84),Z5007,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z2083,(R Z5539 u93 93),Z2083,Z2083⟩,⟨(R u57 Z2939 57),Z6272,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4492 u100 100),Z7154,(R u65 Z422 65)⟩,⟨(R u121 Z1277 121),(R Z5234 u93 93),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u107 Z2272 107),Z5641,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3257,Z6508,Z3257,Z3257⟩⟩,⟨⟨Z587,(R Z4784 u90 90),Z7470,Z587⟩,⟨(R (R Z1605 u87 87) u93 93),(R Z5341 u90 90),(R (R Z1605 u87 87) u93 93),(R (R Z1605 u87 87) u93 93)⟩,⟨(R (R Z2504 u104 104) u128 128),Z5776,(R (R Z2504 u104 104) u128 128),(R (R Z2504 u104 104) u128 128)⟩,⟨Z3613,Z6733,Z3613,Z3613⟩⟩,⟨⟨Z788,Z4893,(R Z7803 u104 104),Z788⟩,⟨Z1825,(R Z5418 u93 93),Z1825,Z1825⟩,⟨Z2668,Z6004,Z2668,Z2668⟩,⟨Z3830,Z6826,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R (R (R Z166 u3 3) u8 8) u20 20),(R Z4296 u90 90),Z7014,(R (R (R Z166 u3 3) u8 8) u20 20)⟩,⟨Z1076,(R Z5038 u117 117),Z1076,Z1076⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z5570 u93 93),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u121 Z2958 121),Z6338,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z465,Z4570,Z7200,Z465⟩,⟨(R u92 Z1377 92),(R Z5255 u100 100),(R u92 Z1377 92),(R u92 Z1377 92)⟩,⟨Z2344,(R Z5664 u100 100),Z2344,Z2344⟩,⟨Z3351,Z6586,Z3351,Z3351⟩⟩,⟨⟨(R Z649 u93 93),Z4812,Z7577,(R Z649 u93 93)⟩,⟨(R u65 Z1689 65),(R (R (R Z5359 u90 90) u100 100) u117 117),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2581 u54 54) u58 58),Z5827,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3665,Z6753,Z3665,Z3665⟩⟩,⟨⟨Z807,(R (R Z4940 u90 90) u100 100),Z7828,Z807⟩,⟨Z1871,(R Z5444 u100 100),Z1871,Z1871⟩,⟨(R u84 Z2705 84),Z6046,(R u84 Z2705 84),(R u84 Z2705 84)⟩,⟨Z3875,Z6854,Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4022,(R Z6877 u104 104),(R u65 Z20 65)⟩,⟨Z882,(R Z4973 u93 93),Z882,Z882⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z5505 u117 117),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u23 Z2834 23),Z6156,(R u23 Z2834 23),(R u23 Z2834 23)⟩⟩,⟨⟨Z295,(R Z4384 u93 93),Z7066,Z295⟩,⟨(R u23 (R u7 Z1135 7) 23),(R Z5195 u90 90),(R u23 (R u7 Z1135 7) 23),(R u23 (R u7 Z1135 7) 23)⟩,⟨(R u107 Z2221 107),(R Z5592 u100 100),(R u107 Z2221 107),(R u107 Z2221 107)⟩,⟨(R u121 Z3055 121),Z6416,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u107 Z526 107),Z4702,Z7298,(R u107 Z526 107)⟩,⟨(R Z1473 u61 61),(R Z5309 u117 117),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2429,(R Z5693 u100 100),Z2429,Z2429⟩,⟨Z3430,Z6664,Z3430,Z3430⟩⟩,⟨⟨Z693,(R Z4843 u100 100),Z7683,Z693⟩,⟨Z1744,(R Z5390 u90 90),Z1744,Z1744⟩,⟨Z2620,(R Z5865 u117 117),Z2620,Z2620⟩,⟨Z3753,Z6784,Z3753,Z3753⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4100,(R Z6896 u104 104),(R u1 Z37 1)⟩,⟨(R u84 Z947 84),(R Z4991 u100 100),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u71 Z2018 71),(R (R Z5525 u93 93) u100 100),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2897,Z6224,Z2897,Z2897⟩⟩,⟨⟨(R u71 Z365 71),Z4458,Z7103,(R u71 Z365 71)⟩,⟨Z1223,Z5221,Z1223,Z1223⟩,⟨Z2253,Z5616,Z2253,Z2253⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6460,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R Z572 u28 28),Z4749,Z7416,(R Z572 u28 28)⟩,⟨Z1560,(R (R (R Z5328 u90 90) u93 93) u100 100),Z1560,Z1560⟩,⟨Z2459,Z5715,Z2459,Z2459⟩,⟨Z3498,Z6717,Z3498,Z3498⟩⟩,⟨⟨(R u71 Z751 71),Z4865,Z7778,(R u71 Z751 71)⟩,⟨(R (R (R Z1790 u3 3) u39 39) u43 43),(R Z5406 u90 90),(R (R (R Z1790 u3 3) u39 39) u43 43),(R (R (R Z1790 u3 3) u39 39) u43 43)⟩,⟨Z2656,Z5974,Z2656,Z2656⟩,⟨Z3786,Z6811,Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4248,Z6938,(R u65 Z69 65)⟩,⟨(R u84 Z1012 84),Z5011,(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨(R u121 Z2115 121),(R Z5545 u93 93),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z2946 57),Z6292,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4504 u100 100),Z7159,(R u65 Z430 65)⟩,⟨(R (R Z1312 u28 28) u58 58),Z5241,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2280,(R Z5647 u117 117),Z2280,Z2280⟩,⟨Z3263,(R Z6516 u104 104),Z3263,Z3263⟩⟩,⟨⟨(R u92 Z591 92),(R Z4788 u90 90),(R Z7479 u104 104),(R u92 Z591 92)⟩,⟨(R u30 Z1620 30),(R Z5346 u90 90),(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨(R u57 Z2509 57),Z5780,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3633,Z6739,Z3633,Z3633⟩⟩,⟨⟨Z795,(R Z4899 u117 117),(R Z7809 u104 104),Z795⟩,⟨Z1829,(R Z5423 u93 93),Z1829,Z1829⟩,⟨Z2674,Z6014,Z2674,Z2674⟩,⟨Z3837,Z6831,Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4304 u90 90),Z7037,(R u71 (R u65 Z232 65) 71)⟩,⟨(R u30 Z1087 30),Z5042,(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨Z2164,(R Z5575 u93 93),Z2164,Z2164⟩,⟨(R u121 Z2962 121),Z6350,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z477,Z4628,Z7241,Z477⟩,⟨Z1386,Z5267,Z1386,Z1386⟩,⟨(R u126 Z2377 126),(R (R Z5668 u100 100) u117 117),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3357,Z6596,Z3357,Z3357⟩⟩,⟨⟨Z653,(R Z4819 u93 93),Z7601,Z653⟩,⟨(R u65 Z1698 65),(R Z5363 u90 90),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2589,(R Z5832 u117 117),Z2589,Z2589⟩,⟨Z3675,Z6758,Z3675,Z3675⟩⟩,⟨⟨Z811,(R Z4945 u90 90),(R Z7835 u104 104),Z811⟩,⟨(R (R Z1897 u5 5) u39 39),(R (R Z5450 u100 100) u117 117),(R (R Z1897 u5 5) u39 39),(R (R Z1897 u5 5) u39 39)⟩,⟨Z2735,Z6058,Z2735,Z2735⟩,⟨Z3883,(R Z6858 u104 104),Z3883,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4038,Z6883,(R u65 Z25 65)⟩,⟨Z889,(R Z4977 u93 93),Z889,Z889⟩,⟨Z1956,(R Z5511 u93 93),Z1956,Z1956⟩,⟨Z2857,Z6178,Z2857,Z2857⟩⟩,⟨⟨(R u71 Z319 71),(R Z4404 u93 93),Z7071,(R u71 Z319 71)⟩,⟨(R u23 (R u7 Z1143 7) 23),(R Z5200 u90 90),(R u23 (R u7 Z1143 7) 23),(R u23 (R u7 Z1143 7) 23)⟩,⟨(R u107 Z2225 107),(R Z5596 u100 100),(R u107 Z2225 107),(R u107 Z2225 107)⟩,⟨(R u121 Z3059 121),Z6424,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z540,(R Z4716 u117 117),Z7305,Z540⟩,⟨(R u62 (R u30 Z1510 30) 62),(R (R Z5315 u90 90) u100 100),(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,⟨(R u107 Z2433 107),(R (R Z5698 u100 100) u117 117),(R u107 Z2433 107),(R u107 Z2433 107)⟩,⟨Z3443,(R Z6680 u104 104),Z3443,Z3443⟩⟩,⟨⟨(R Z702 u94 94),(R Z4847 u100 100),(R Z7707 u104 104),(R Z702 u94 94)⟩,⟨Z1757,(R Z5394 u90 90),Z1757,Z1757⟩,⟨Z2634,(R Z5870 u117 117),Z2634,Z2634⟩,⟨Z3758,Z6789,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4114,Z6900,(R u1 Z41 1)⟩,⟨(R u92 (R u84 Z998 84) 92),(R Z4996 u100 100),(R u92 (R u84 Z998 84) 92),(R u92 (R u84 Z998 84) 92)⟩,⟨(R u71 Z2023 71),(R (R Z5529 u93 93) u100 100),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2905,Z6236,Z2905,Z2905⟩⟩,⟨⟨Z387,(R Z4472 u100 100),Z7124,Z387⟩,⟨(R u84 Z1227 84),(R Z5225 u93 93),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2257,Z5631,Z2257,Z2257⟩,⟨(R u126 Z3205 126),(R Z6476 u104 104),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z576,Z4771,Z7457,Z576⟩,⟨(R u23 Z1571 23),(R (R Z5333 u90 90) u93 93),(R u23 Z1571 23),(R u23 Z1571 23)⟩,⟨(R (R Z2475 u46 46) u64 64),Z5738,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3550,Z6722,Z3550,Z3550⟩⟩,⟨⟨Z771,Z4883,(R Z7788 u104 104),Z771⟩,⟨(R u107 Z1808 107),(R Z5410 u90 90),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨Z2660,Z5984,Z2660,Z2660⟩,⟨Z3803,Z6815,Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4264 u90 90),Z6944,(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z1019 84),Z5018,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z5550 u93 93),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u121 Z2950 121),Z6304,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z452,Z4524,(R Z7165 u104 104),Z452⟩,⟨(R Z1364 u28 28),Z5246,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2310,(R Z5653 u100 100),Z2310,Z2310⟩,⟨Z3321,Z6528,Z3321,Z3321⟩⟩,⟨⟨Z609,(R Z4794 u90 90),Z7510,Z609⟩,⟨Z1640,(R Z5350 u90 90),Z1640,Z1640⟩,⟨(R u121 Z2541 121),(R Z5785 u117 117),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3647,(R Z6743 u104 104),Z3647,Z3647⟩⟩,⟨⟨Z799,(R Z4923 u93 93),Z7815,Z799⟩,⟨Z1833,(R (R Z5427 u93 93) u117 117),Z1833,Z1833⟩,⟨Z2683,Z6022,Z2683,Z2683⟩,⟨Z3859,Z6835,Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R (R Z268 u5 5) u8 8),Z4318,(R Z7048 u104 104),(R (R Z268 u5 5) u8 8)⟩,⟨Z1105,Z5046,Z1105,Z1105⟩,⟨Z2175,(R Z5579 u93 93),Z2175,Z2175⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6358,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R Z487 u90 90),Z4652,Z7265,(R Z487 u90 90)⟩,⟨(R u92 Z1426 92),Z5276,(R u92 Z1426 92),(R u92 Z1426 92)⟩,⟨(R u126 Z2386 126),(R Z5680 u100 100),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3375,Z6614,Z3375,Z3375⟩⟩,⟨⟨(R u30 Z658 30),(R Z4824 u93 93),Z7612,(R u30 Z658 30)⟩,⟨(R u65 Z1704 65),(R Z5368 u90 90),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2596,Z5840,Z2596,Z2596⟩,⟨Z3707,Z6762,Z3707,Z3707⟩⟩,⟨⟨(R u1 Z827 1),(R Z4949 u90 90),(R Z7845 u104 104),(R u1 Z827 1)⟩,⟨Z1908,Z5461,Z1908,Z1908⟩,⟨(R u126 Z2809 126),Z6086,(R u126 Z2809 126),(R u126 Z2809 126)⟩,⟨Z3982,Z6862,Z3982,Z3982⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4060 u90 90),Z6887,(R u65 Z29 65)⟩,⟨(R u84 Z902 84),Z4981,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1969,(R Z5516 u93 93),Z1969,Z1969⟩,⟨(R (R Z2874 u87 87) u117 117),Z6190,(R (R Z2874 u87 87) u117 117),(R (R Z2874 u87 87) u117 117)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4420 u93 93),Z7076,(R u71 Z326 71)⟩,⟨(R u23 (R u7 Z1149 7) 23),(R (R Z5204 u90 90) u117 117),(R u23 (R u7 Z1149 7) 23),(R u23 (R u7 Z1149 7) 23)⟩,⟨(R u107 Z2235 107),Z5602,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z6432 u104 104),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z550,(R Z4735 u90 90),(R Z7372 u104 104),Z550⟩,⟨(R u62 (R u30 Z1518 30) 62),(R Z5320 u90 90),(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨(R u107 Z2438 107),(R (R Z5702 u100 100) u117 117),(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3469,Z6694,Z3469,Z3469⟩⟩,⟨⟨(R u71 Z736 71),Z4853,(R Z7723 u104 104),(R u71 Z736 71)⟩,⟨(R Z1761 u100 100),(R Z5398 u90 90),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2644,Z5958,Z2644,Z2644⟩,⟨Z3763,Z6794,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4200 u93 93),Z6920,(R u1 Z45 1)⟩,⟨(R u84 Z1003 84),Z5002,(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨Z2047,(R Z5535 u93 93),Z2047,Z2047⟩,⟨(R Z2926 u128 128),Z6252,(R Z2926 u128 128),(R Z2926 u128 128)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4484 u100 100),(R Z7147 u104 104),(R u1 Z402 1)⟩,⟨(R u57 Z1239 57),(R Z5230 u93 93),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2261,Z5636,Z2261,Z2261⟩,⟨Z3231,Z6492,Z3231,Z3231⟩⟩,⟨⟨(R u92 Z582 92),(R Z4780 u117 117),(R Z7463 u104 104),(R u92 Z582 92)⟩,⟨(R (R Z1600 u87 87) u93 93),(R (R Z5337 u90 90) u93 93),(R (R Z1600 u87 87) u93 93),(R (R Z1600 u87 87) u93 93)⟩,⟨Z2487,Z5750,Z2487,Z2487⟩,⟨Z3570,Z6729,Z3570,Z3570⟩⟩,⟨⟨(R (R Z780 u8 8) u15 15),Z4889,(R Z7798 u104 104),(R (R Z780 u8 8) u15 15)⟩,⟨Z1821,(R (R Z5414 u90 90) u117 117),Z1821,Z1821⟩,⟨Z2664,Z5996,Z2664,Z2664⟩,⟨Z3826,Z6820,Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R (R (R Z162 u3 3) u8 8) u20 20),(R Z4276 u90 90),Z6980,(R (R (R Z162 u3 3) u8 8) u20 20)⟩,⟨(R (R Z1070 u87 87) u93 93),Z5033,(R (R Z1070 u87 87) u93 93),(R (R Z1070 u87 87) u93 93)⟩,⟨Z2136,(R Z5565 u93 93),Z2136,Z2136⟩,⟨(R u121 Z2954 121),Z6322,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z459,Z4542,Z7195,Z459⟩,⟨(R u92 Z1370 92),(R Z5251 u100 100),(R u92 Z1370 92),(R u92 Z1370 92)⟩,⟨Z2332,(R Z5658 u100 100),Z2332,Z2332⟩,⟨Z3335,Z6576,Z3335,Z3335⟩⟩,⟨⟨Z629,(R Z4798 u90 90),Z7542,Z629⟩,⟨(R u1 Z1663 1),(R (R Z5355 u90 90) u100 100),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2556 u117 117),Z5817,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3656,Z6748,Z3656,Z3656⟩⟩,⟨⟨Z803,Z4935,(R Z7824 u104 104),Z803⟩,⟨Z1837,Z5435,Z1837,Z1837⟩,⟨Z2697,Z6032,Z2697,Z2697⟩,⟨Z3863,Z6849,Z3863,Z3863⟩⟩⟩,⟨⟨⟨Z287,Z4348,Z7053,Z287⟩,⟨Z1118,(R Z5051 u117 117),Z1118,Z1118⟩,⟨Z2185,(R (R Z5583 u93 93) u117 117),Z2185,Z2185⟩,⟨(R u57 Z3020 57),Z6374,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R Z491 u90 90),Z4668,Z7274,(R Z491 u90 90)⟩,⟨(R u92 (R u84 Z1437 84) 92),Z5297,(R u92 (R u84 Z1437 84) 92),(R u92 (R u84 Z1437 84) 92)⟩,⟨(R u126 Z2393 126),(R Z5685 u100 100),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3412,Z6632,Z3412,Z3412⟩⟩,⟨⟨(R Z674 u46 46),Z4831,(R Z7623 u104 104),(R Z674 u46 46)⟩,⟨Z1720,(R Z5372 u90 90),Z1720,Z1720⟩,⟨Z2607,Z5852,Z2607,Z2607⟩,⟨Z3713,Z6770,Z3713,Z3713⟩⟩,⟨⟨(R u65 Z847 65),Z4963,Z7852,(R u65 Z847 65)⟩,⟨(R Z1922 u117 117),Z5488,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u126 Z2816 126),Z6120,(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨(R Z3996 u93 93),Z6866,(R Z3996 u93 93),(R Z3996 u93 93)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35533 ok35533)
