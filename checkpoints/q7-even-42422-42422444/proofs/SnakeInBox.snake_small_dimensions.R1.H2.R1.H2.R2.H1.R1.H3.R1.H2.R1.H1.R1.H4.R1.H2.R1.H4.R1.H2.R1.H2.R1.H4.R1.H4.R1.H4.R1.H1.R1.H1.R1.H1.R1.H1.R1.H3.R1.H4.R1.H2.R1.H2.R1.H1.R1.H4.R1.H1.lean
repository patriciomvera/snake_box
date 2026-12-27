import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1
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
private def s29293 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 94567060389932) (lf 57349) (lf 57349)) (node (lf 125355869642914) (lf 954873077803057210) (lf 125355869642914) (lf 125355869642914)) (node (lf 6376005711) (lf 1130531061630828592) (lf 6376005711) (lf 6376005711)) (node (lf 1666396739890462770) (lf 15973466222) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 1400971) (lf 1117002668079775816) (lf 1400971) (lf 1400971)) (node (lf 11879702699) (lf 8412697192288196706376) (lf 11879702699) (lf 11879702699)) (node (lf 66526426882121) (lf 90169080938504) (lf 66526426882121) (lf 66526426882121)) (lf 3227907)) (node (node (lf 5704425491) (lf 954848888547131420) (lf 5704425491) (lf 5704425491)) (node (lf 864796144030826654) (lf 134701181403148) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1585317652275527712) (lf 127552744914956) (lf 1585317652275527712) (lf 1585317652275527712)) (lf 3359031)) (node (node (lf 88521223397525) (lf 8043681230626878980140) (lf 88521223397525) (lf 88521223397525)) (node (lf 927851487757353094) (lf 138001461280800) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 66527500738633) (lf 792727003911815210) (lf 66527500738633) (lf 66527500738633)) (lf 3457387))) (node (node (node (lf 1597575) (lf 981884783653765174) (lf 1597575) (lf 1597575)) (node (lf 7046750217) (lf 128649974693946) (lf 7046750217) (lf 7046750217)) (node (lf 5436416017) (lf 138001864179780) (lf 5436416017) (lf 5436416017)) (node (lf 2040053) (lf 122059347443786) (lf 2040053) (lf 2040053))) (node (node (lf 1187979) (lf 125353386082390) (lf 1187979) (lf 1187979)) (node (lf 11215908654132681342992) (lf 9150566961834990714964) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 12765570287955625000986) (lf 891817188951375880) (lf 12765570287955625000986) (lf 12765570287955625000986)) (lf 3326221)) (node (node (lf 10256777031044682629126) (lf 8412616103305648078876) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 106115624206496) (lf 1103503963892465676) (lf 106115624206496) (lf 106115624206496)) (node (lf 1876069) (lf 108861583835156) (lf 1876069) (lf 1876069)) (lf 3178821)) (node (node (lf 8117414157133615890572) (lf 9150611975841031946284) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 48933703852101) (lf 138000521789488) (lf 48933703852101) (lf 48933703852101)) (node (lf 61030211084331) (lf 108862657658950) (lf 61030211084331) (lf 61030211084331)) (lf 3449251))) (node (node (node (lf 10000343173) (lf 119852807700491) (lf 10000343173) (lf 10000343173)) (node (lf 1053937981860438154) (lf 8633977051981774651456) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 12544200349672429731860) (lf 1130534361642156102) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 16577781943) (lf 999917877283504216) (lf 16577781943) (lf 16577781943))) (node (node (lf 1140957193) (lf 1035953267681312868) (lf 1140957193) (lf 1140957193)) (node (lf 3959840803) (lf 8486529214475047567450) (lf 3959840803) (lf 3959840803)) (node (lf 761941) (lf 1044909887320621064) (lf 761941) (lf 761941)) (lf 3277083)) (node (node (lf 14563942537) (lf 8634058096983858167836) (lf 14563942537) (lf 14563942537)) (node (lf 1613893) (lf 16442900502) (lf 1613893) (lf 1613893)) (node (lf 1099004218327990436) (lf 122055857782806) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3375445)) (node (node (lf 14966579351) (lf 9150449851752004452406) (lf 14966579351) (lf 14966579351)) (node (lf 119310502109321) (lf 138004682539118) (lf 119310502109321) (lf 119310502109321)) (node (lf 1126029114627145898) (lf 122056931524646) (lf 1126029114627145898) (lf 1126029114627145898)) (lf 3441023))) (node (node (node (lf 1237127) (lf 1035933476740448320) (lf 1237127) (lf 1237127)) (node (lf 103915728511141) (lf 9150566950839874437184) (lf 103915728511141) (lf 103915728511141)) (node (lf 65426915254343) (lf 855760904141242376) (lf 65426915254343) (lf 65426915254343)) (lf 25502253148)) (node (node (lf 1204243) (lf 7822194192156302082076) (lf 1204243) (lf 1204243)) (node (lf 855784546461073558) (lf 16442785800) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 6376087639) (lf 7305631306099873546252) (lf 6376087639) (lf 6376087639)) (lf 3195179)) (node (node (lf 711654513434574986) (lf 900814488306401324) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 15369674949) (lf 1130496975293464602) (lf 15369674949) (lf 15369674949)) (node (lf 128108608413863) (lf 10335420442) (lf 128108608413863) (lf 128108608413863)) (lf 3375457)) (node (node (lf 1335331) (lf 1053942375477067830) (lf 1335331) (lf 1335331)) (node (lf 14698504387) (lf 1130511270018580522) (lf 14698504387) (lf 14698504387)) (node (lf 16040911055) (lf 8781650071668893925418) (lf 16040911055) (lf 16040911055)) (lf 85771235803164)))) (node (node (node (node (lf 286739) (lf 981879286095626284) (lf 286739) (lf 286739)) (node (lf 1368103) (lf 1035937872303685690) (lf 1368103) (lf 1368103)) (node (lf 7449731147) (lf 16443277380) (lf 7449731147) (lf 7449731147)) (node (lf 2007219) (lf 118760409858116) (lf 2007219) (lf 2007219))) (node (node (lf 9887580933094851559428) (lf 981901273039798283) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 11745452199) (lf 8486529204579442917448) (lf 11745452199) (lf 11745452199)) (node (lf 8120901705) (lf 7305658325498614562824) (lf 8120901705) (lf 8120901705)) (lf 3449251)) (node (node (lf 10182981046450943836164) (lf 1035913683047759900) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 864796144030826654) (lf 1130496974353940492) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 6778806307) (lf 1071961174314958860) (lf 6778806307) (lf 6778806307)) (lf 3391803)) (node (node (lf 121506572230805) (lf 8412670155297269645356) (lf 121506572230805) (lf 121506572230805)) (node (lf 1035941177349128326) (lf 134700912476192) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 15638257893) (lf 104465417142320) (lf 15638257893) (lf 15638257893)) (lf 3342703))) (node (node (node (lf 1335443) (lf 1053942377691824182) (lf 1335443) (lf 1335443)) (node (lf 162734700544008) (lf 1053962166686400570) (lf 162734700544008) (lf 162734700544008)) (node (lf 6107603027) (lf 16845881424) (lf 6107603027) (lf 6107603027)) (node (lf 991351) (lf 14898937936) (lf 991351) (lf 991351))) (node (node (lf 1695889) (lf 126453166162006) (lf 1695889) (lf 1695889)) (node (lf 106114751766673) (lf 8634112170965712289876) (lf 106114751766673) (lf 106114751766673)) (node (lf 122610245066955) (lf 999903580008464392) (lf 122610245066955) (lf 122610245066955)) (lf 3260687)) (node (node (lf 12282224791) (lf 954848888681562140) (lf 12282224791) (lf 12282224791)) (node (lf 5033730115) (lf 1103473178103300116) (lf 5033730115) (lf 5033730115)) (node (lf 59930430971973) (lf 127553281785876) (lf 59930430971973) (lf 59930430971973)) (lf 3162439)) (node (node (lf 6375612447) (lf 900819985864540214) (lf 6375612447) (lf 6375612447)) (node (lf 48933166948361) (lf 16845881508) (lf 48933166948361) (lf 48933166948361)) (node (lf 61030076604459) (lf 1044946175231066186) (lf 61030076604459) (lf 61030076604459)) (lf 3187075))) (node (node (node (lf 11074117765) (lf 125353654517818) (lf 11074117765) (lf 11074117765)) (node (lf 26941055131661) (lf 8412670166292385923136) (lf 26941055131661) (lf 26941055131661)) (node (lf 119311307530389) (lf 1130525565817438282) (lf 119311307530389) (lf 119311307530389)) (node (lf 206716307161192) (lf 7969885260326791331908) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 2214731785) (lf 1117018059967332363) (lf 2214731785) (lf 2214731785)) (node (lf 100067571941522) (lf 9150639022727563657306) (lf 100067571941522) (lf 100067571941522)) (node (lf 1810651) (lf 81373255860236) (lf 1810651) (lf 1810651)) (lf 3440925)) (node (node (lf 118757323341960) (lf 9150620974244193681436) (lf 118757323341960) (lf 118757323341960)) (node (lf 13490495683) (lf 1130511268676403222) (lf 13490495683) (lf 13490495683)) (node (lf 61029942616103) (lf 7305631313796454940698) (lf 61029942616103) (lf 61029942616103)) (lf 3490133)) (node (node (lf 35736342732817) (lf 8486403093894271664182) (lf 35736342732817) (lf 35736342732817)) (node (lf 972888033719779464) (lf 16845684774) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 7315693613) (lf 909831589474156582) (lf 7315693613) (lf 7315693613)) (lf 109960223064075))) (node (node (node (lf 9740205138888510980100) (lf 109956934729735) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 846773498580123812) (lf 9150639008433912496192) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 47834326425623) (lf 7305577260705321746440) (lf 47834326425623) (lf 47834326425623)) (lf 2007229)) (node (node (lf 5570224147) (lf 8633850931400998748188) (lf 5570224147) (lf 5570224147)) (node (lf 1107989974220062870) (lf 1103490769484300296) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 122610177917086) (lf 972867688861466636) (lf 122610177917086) (lf 122610177917086)) (lf 3326251)) (node (node (lf 981871590588432522) (lf 1026915279751823404) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 8412670170696942895236) (lf 1130511268944838682) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 9076870068535266394278) (lf 909817295420342304) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3514795)) (node (node (lf 11476967587) (lf 9150566945342316298294) (lf 11476967587) (lf 11476967587)) (node (lf 13624713357) (lf 1130525563669954602) (lf 13624713357) (lf 13624713357)) (node (lf 16040927409) (lf 111062486171696) (lf 16040927409) (lf 16040927409)) (lf 1035913683047514123)))) (node (node (node (node (lf 1106053) (lf 1116987273641295883) (lf 1106053) (lf 1106053)) (node (lf 127005875364007) (lf 981901273039798330) (lf 127005875364007) (lf 127005875364007)) (node (lf 13893198023) (lf 16845979722) (lf 13893198023) (lf 13893198023)) (node (lf 2023603) (lf 111063962566726) (lf 2023603) (lf 2023603))) (node (node (lf 10537279629) (lf 1035944469373550603) (lf 10537279629) (lf 10537279629)) (node (lf 16040452263) (lf 981901273039814740) (lf 16040452263) (lf 16040452263)) (node (lf 16711885001) (lf 107761266884616) (lf 16711885001) (lf 16711885001)) (lf 3211529)) (node (node (lf 10537312389) (lf 864776896133988380) (lf 10537312389) (lf 10537312389)) (node (lf 21475368992) (lf 134702926233612) (lf 21475368992) (lf 21475368992)) (node (lf 15772459235) (lf 7305604288900155785236) (lf 15772459235) (lf 15772459235)) (lf 3522875)) (node (node (lf 121506840682637) (lf 981879282807259180) (lf 121506840682637) (lf 121506840682637)) (node (lf 57729259987013) (lf 1130525562998865952) (lf 57729259987013) (lf 57729259987013)) (node (lf 15638257865) (lf 13288898630) (lf 15638257865) (lf 15638257865)) (lf 3424627))) (node (node (node (lf 1089541) (lf 109955995090955) (lf 1089541) (lf 1089541)) (node (lf 58827831877675) (lf 1117018059967332410) (lf 58827831877675) (lf 58827831877675)) (node (lf 14295916691) (lf 138004280098920) (lf 14295916691) (lf 14295916691)) (node (lf 974951) (lf 127557845188696) (lf 974951) (lf 974951))) (node (node (lf 1302663) (lf 136347495612427) (lf 1302663) (lf 1302663)) (node (lf 864788446912544912) (lf 1035947767908483158) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 9224371956933029675162) (lf 882780299124572168) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3227925)) (node (node (lf 10134659209) (lf 8634031075386093895708) (lf 10134659209) (lf 10134659209)) (node (lf 13624713411) (lf 1103489670777962516) (lf 13624713411) (lf 13624713411)) (node (lf 1603340847750594628) (lf 7453205264187376533526) (lf 1603340847750594628) (lf 1603340847750594628)) (lf 3342663)) (node (node (lf 10805829787) (lf 1035927976698921014) (lf 10805829787) (lf 10805829787)) (node (lf 57730333745161) (lf 138001998184518) (lf 57730333745161) (lf 57730333745161)) (node (lf 13355938164705535279146) (lf 93469628776486) (lf 13355938164705535279146) (lf 13355938164705535279146)) (lf 3416479))) (node (node (node (lf 13221798021) (lf 128652189450298) (lf 13221798021) (lf 13221798021)) (node (lf 1351139265060642858) (lf 981890277923536960) (lf 1351139265060642858) (lf 1351139265060642858)) (node (lf 9003002018649834406084) (lf 138003608223824) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1121531563521933528) (lf 999907975236288582) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 5436088337) (lf 1053968765970890854) (lf 5436088337) (lf 5436088337)) (node (lf 2523156) (lf 9150639029324633423974) (lf 2523156) (lf 2523156)) (node (lf 1810589) (lf 6272586616372495335436) (lf 1810589) (lf 1810589)) (lf 3211553)) (node (node (lf 32437539397651) (lf 7379517379178834346028) (lf 32437539397651) (lf 32437539397651)) (node (lf 15369543875) (lf 134700241387542) (lf 15369543875) (lf 15369543875)) (node (lf 108203214782563847118798886) (lf 855775199000576026) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3424599)) (node (node (lf 10805829789) (lf 8043735279319965663286) (lf 10805829789) (lf 10805829789)) (node (lf 1044953874296242312) (lf 1130514568285077542) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 7449960527) (lf 8560289140584953397286) (lf 7449960527) (lf 7449960527)) (lf 819740903416971292))) (node (node (node (lf 900799099506311300) (lf 1026930675263766600) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 846773498580074636) (lf 8486457146985404858440) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 103367511405016791359471638) (lf 7305586267904576503816) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 25636552814)) (node (node (lf 14161191059) (lf 7822239228152575868956) (lf 14161191059) (lf 14161191059)) (node (lf 172627285327898) (lf 137997836746760) (lf 172627285327898) (lf 172627285327898)) (node (lf 6376103969) (lf 855777397084340236) (lf 6376103969) (lf 6376103969)) (lf 3522861)) (node (node (lf 51129505521691) (lf 7822284272944942678060) (lf 51129505521691) (lf 51129505521691)) (node (lf 56630687883331) (lf 1130525562596212762) (lf 56630687883331) (lf 56630687883331)) (node (lf 9076870067985174806694) (lf 108862389141536) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3457381)) (node (node (lf 12013854883) (lf 9150639002936354357302) (lf 12013854883) (lf 12013854883)) (node (lf 120959836651660) (lf 138001461411888) (lf 120959836651660) (lf 120959836651660)) (node (lf 15973810352) (lf 972881984928546864) (lf 15973810352) (lf 15973810352)) (lf 1116978477548142603)))) (node (node (node (node (lf 1597573) (lf 900819990092513334) (lf 1597573) (lf 1597573)) (node (lf 1035927981531652230) (lf 1117009263874179130) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 16040714439) (lf 16443490398) (lf 16040714439) (lf 16040714439)) (node (lf 1859795) (lf 127556637229126) (lf 1859795) (lf 1859795))) (node (node (lf 11611119757) (lf 1117009265149542484) (lf 11611119757) (lf 11611119757)) (node (lf 4362477613) (lf 1117009263874195540) (lf 4362477613) (lf 4362477613)) (node (lf 51133398212635) (lf 118756383326216) (lf 51133398212635) (lf 51133398212635)) (lf 3178765)) (node (node (lf 954848892909928580) (lf 9150449837458353291292) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 106115691323553) (lf 1130514566540247052) (lf 106115691323553) (lf 106115691323553)) (node (lf 15504007363) (lf 91269397528596) (lf 15504007363) (lf 15504007363)) (lf 3440961)) (node (node (lf 8117288054694580748428) (lf 8486484153190006341676) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 44535120453641) (lf 137999850700838) (lf 44535120453641) (lf 44535120453641)) (node (lf 16712016073) (lf 14899511390) (lf 16712016073) (lf 16712016073)) (lf 3252619))) (node (node (node (lf 1409392645) (lf 116557561364538) (lf 1409392645) (lf 1409392645)) (node (lf 129204361732267) (lf 900825484362317888) (lf 129204361732267) (lf 129204361732267)) (node (lf 1744981) (lf 134703462613062) (lf 1744981) (lf 1744981)) (node (lf 7986798647) (lf 1044943977952641094) (lf 7986798647) (lf 7986798647))) (node (node (lf 1695903) (lf 1053962168901124186) (lf 1695903) (lf 1695903)) (node (lf 417827) (lf 1117018059967332438) (lf 417827) (lf 417827)) (node (lf 1810525) (lf 7969885227341442498568) (lf 1810525) (lf 1810525)) (lf 3277079)) (node (node (lf 14563860617) (lf 1035913683047989276) (lf 14563860617) (lf 14563860617)) (node (lf 15235342531) (lf 1130491477466808342) (lf 15235342531) (lf 15235342531)) (node (lf 125909316706469) (lf 855775198732140566) (lf 125909316706469) (lf 125909316706469)) (lf 3178833)) (node (node (lf 10671579287) (lf 7822284278442500816950) (lf 10671579287) (lf 10671579287)) (node (lf 128107668906183) (lf 134704671260760) (lf 128107668906183) (lf 128107668906183)) (node (lf 129207851638955) (lf 108862791794726) (lf 129207851638955) (lf 129207851638955)) (lf 3539325))) (node (node (node (lf 188423) (lf 900825487919087680) (lf 188423) (lf 188423)) (node (lf 103915728511147) (lf 1116998268757917760) (lf 103915728511147) (lf 103915728511147)) (node (lf 9003002018649834291348) (lf 1130531064315183192) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 136905574121688) (lf 8560289158177139441734) (lf 136905574121688) (lf 136905574121688))) (node (node (lf 11879456909) (lf 1117021359777448042) (lf 11879456909) (lf 11879456909)) (node (lf 1396180759362289686) (lf 1130491476527284232) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 778327) (lf 7453178237092054122508) (lf 778327) (lf 778327)) (lf 3260711)) (node (node (lf 85232590831888008332066826) (lf 8412535047308448284716) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 13490495621) (lf 1130531059885998102) (lf 13490495621) (lf 13490495621)) (node (lf 135805726957799) (lf 12751945754) (lf 135805726957799) (lf 135805726957799)) (lf 3440987)) (node (node (lf 12953329821) (lf 9150539923744552026166) (lf 12953329821) (lf 12953329821)) (node (lf 12175328519692063694858) (lf 1130500274902138922) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 13503516619794991923246) (lf 122057199960106) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 900805696709787676))) (node (node (node (lf 352267) (lf 1053952271081603079) (lf 352267) (lf 352267)) (node (lf 7449485359) (lf 1026930672914841672) (lf 7449485359) (lf 7449485359)) (node (lf 48934106603593) (lf 7453205256490795139080) (lf 48934106603593) (lf 48934106603593)) (lf 3162371)) (node (node (lf 14161240211) (lf 8486322014807327686684) (lf 14161240211) (lf 14161240211)) (node (lf 12684992669) (lf 1130525561388253192) (lf 12684992669) (lf 12684992669)) (node (lf 6241787937) (lf 12751831052) (lf 6241787937) (lf 6241787937)) (lf 3424565)) (node (node (lf 10478164982626875818004) (lf 8633941012189639344172) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 98531217821735768226848774) (lf 1130496975696117792) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 7047274597) (lf 972881983854805024) (lf 7047274597) (lf 7047274597)) (lf 3457383)) (node (node (lf 8338730055520019054755) (lf 981890277923356730) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14765555852) (lf 134701986218032) (lf 14765555852) (lf 14765555852)) (node (lf 974899) (lf 1556560) (lf 974899) (lf 974899)) (lf 94561892663307))))) (node (node (node (node (node (lf 155653) (lf 94563771711499) (lf 155653) (lf 155653)) (node (lf 1026915284114751620) (lf 109956934729786) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 7449747535) (lf 1130534360165761072) (lf 7449747535) (lf 7449747535)) (node (lf 2023669) (lf 108864805060676) (lf 2023669) (lf 2023669))) (node (node (lf 1663115) (lf 116557292945492) (lf 1663115) (lf 1663115)) (node (lf 11879702695) (lf 8486484168583169130568) (lf 11879702695) (lf 11879702695)) (node (lf 5973385289) (lf 972867688593031176) (lf 5973385289) (lf 5973385289)) (lf 3252619)) (node (node (lf 1946329093) (lf 85767678803996) (lf 1946329093) (lf 1946329093)) (node (lf 105565935550638) (lf 137999716286476) (lf 105565935550638) (lf 105565935550638)) (node (lf 1859683) (lf 891817189219811340) (lf 1859683) (lf 1859683)) (lf 3408183)) (node (node (lf 88521223397517) (lf 8486403088396713525292) (lf 88521223397517) (lf 88521223397517)) (node (lf 8486430125394151096454) (lf 1103489671583268896) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 8121032805) (lf 11409850410) (lf 8121032805) (lf 8121032805)) (lf 3539307))) (node (node (node (lf 1204363) (lf 1026920779927552054) (lf 1204363) (lf 1204363)) (node (lf 7046832137) (lf 136347495612474) (lf 7046832137) (lf 7046832137)) (node (lf 1513254010252492816) (lf 138001998397510) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 2007269) (lf 127556905664586) (lf 2007269) (lf 2007269))) (node (node (lf 1187975) (lf 125353654517846) (lf 1187975) (lf 1187975)) (node (lf 106114751783085) (lf 8486529211176512684116) (lf 106114751783085) (lf 106114751783085)) (node (lf 12765570287955624935450) (lf 909831587460890632) (lf 12765570287955624935450) (lf 12765570287955624935450)) (lf 3162383)) (node (node (lf 10256777044238822162438) (lf 8486403079600620503068) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 106115489988768) (lf 1130525561656688652) (lf 106115489988768) (lf 106115489988768)) (node (lf 59930430972003) (lf 111060607123476) (lf 59930430972003) (lf 59930430972003)) (lf 3195205)) (node (node (lf 1302559) (lf 8634112148975479734316) (lf 1302559) (lf 1302559)) (node (lf 57729796874309) (lf 2007204) (lf 57729796874309) (lf 57729796874309)) (node (lf 59930565173291) (lf 972886382169751622) (lf 59930565173291) (lf 59930565173291)) (lf 3473785))) (node (node (node (lf 11074084997) (lf 119856096297018) (lf 11074084997) (lf 11074084997)) (node (lf 1053936882281627786) (lf 9150485886046581620800) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 12544200348022960848916) (lf 134703731048522) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 136356019617974) (lf 1044957172092174430) (lf 136356019617974) (lf 136356019617974))) (node (node (lf 2214731789) (lf 1035953265466703883) (lf 2214731789) (lf 2214731789)) (node (lf 3959840787) (lf 9150612001129799385178) (lf 3959840787) (lf 3959840787)) (node (lf 761885) (lf 8191327221019652587528) (lf 761885) (lf 761885)) (lf 3293467)) (node (node (lf 87970997764232) (lf 9150566931048665137180) (lf 87970997764232) (lf 87970997764232)) (node (lf 55531042054213) (lf 16845553686) (lf 55531042054213) (lf 55531042054213)) (node (lf 1099005867796758692) (lf 127553416003606) (lf 1099005867796758692) (lf 1099005867796758692)) (lf 3391829)) (node (node (lf 14966841503) (lf 7822320307239519846454) (lf 14966841503) (lf 14966841503)) (node (lf 128106595131529) (lf 1130496976098770982) (lf 128106595131529) (lf 128106595131529)) (node (lf 9224444022773874507946) (lf 127554489745446) (lf 9224444022773874507946) (lf 9224444022773874507946)) (lf 3473791))) (node (node (node (lf 1368199) (lf 1116998269764829248) (lf 1368199) (lf 1368199)) (node (lf 97318390243469) (lf 8486529200181396406336) (lf 97318390243469) (lf 97318390243469)) (node (lf 48934106488855) (lf 7305541231908302716936) (lf 48934106488855) (lf 48934106488855)) (lf 2056413)) (node (node (lf 1543675923) (lf 8043555121041219354652) (lf 1543675923) (lf 1543675923)) (node (lf 1107989974220161190) (lf 16845438984) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 14967062734) (lf 765702106002046988) (lf 14967062734) (lf 14967062734)) (lf 3244331)) (node (node (lf 8043492070650799079562) (lf 954857684640153644) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 14295801989) (lf 1130500273828397082) (lf 14295801989) (lf 14295801989)) (node (lf 131407143526567) (lf 122056126218266) (lf 131407143526567) (lf 131407143526567)) (lf 3408225)) (node (node (lf 2886000675) (lf 1116992771199778870) (lf 2886000675) (lf 2886000675)) (node (lf 15772246211) (lf 1130512369530224682) (lf 15772246211) (lf 15772246211)) (node (lf 16040911023) (lf 12752126000) (lf 16040911023) (lf 16040911023)) (lf 981870490002604060)))) (node (node (node (node (lf 548883) (lf 1026915282369413164) (lf 548883) (lf 548883)) (node (lf 6912663591) (lf 1053952271081603130) (lf 6912663591) (lf 6912663591)) (node (lf 6375989319) (lf 16443293766) (lf 6375989319) (lf 6375989319)) (node (lf 2056439) (lf 122058944790596) (lf 2056439) (lf 2056439))) (node (node (lf 9887652990688889487364) (lf 1026937272333533268) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 12819226795) (lf 9150611991234194735176) (lf 12819226795) (lf 12819226795)) (node (lf 136903762026697) (lf 855777396815904776) (lf 136903762026697) (lf 136903762026697)) (lf 3547567)) (node (node (lf 10537312403) (lf 1053928081825677340) (lf 10537312403) (lf 10537312403)) (node (lf 105015575691422) (lf 1130500272888872972) (lf 105015575691422) (lf 105015575691422)) (node (lf 7181492323) (lf 909804095912099852) (lf 7181492323) (lf 7181492323)) (lf 3440955)) (node (node (lf 103914386186381) (lf 8486457131592242069548) (lf 103914386186381) (lf 103914386186381)) (node (lf 1646665) (lf 137999447359520) (lf 1646665) (lf 1646665)) (node (lf 136904835916005) (lf 972874287541846064) (lf 136904835916005) (lf 136904835916005)) (lf 3482023))) (node (node (node (lf 1597587) (lf 1116992772475125814) (lf 1597587) (lf 1597587)) (node (lf 1400875) (lf 1117012562409111610) (lf 1400875) (lf 1400875)) (node (lf 6107619411) (lf 134704671473752) (lf 6107619411) (lf 6107619411)) (node (lf 8121147495) (lf 15570108496) (lf 8121147495) (lf 8121147495))) (node (node (lf 1302667) (lf 128649974693899) (lf 1302667) (lf 1302667)) (node (lf 12953460909) (lf 9150621005030519259220) (lf 12953460909) (lf 12953460909)) (node (lf 122610245001371) (lf 1044939576282251272) (lf 122610245001371) (lf 122610245001371)) (lf 3293455)) (node (node (lf 100615985488019) (lf 8043735265026314502172) (lf 100615985488019) (lf 100615985488019)) (node (lf 5570601027) (lf 1103478675661520916) (lf 5570601027) (lf 5570601027)) (node (lf 13134568226422340206660) (lf 7305793440084505690132) (lf 13134568226422340206660) (lf 13134568226422340206660)) (lf 3211591)) (node (node (lf 2080595991) (lf 954863182198292534) (lf 2080595991) (lf 2080595991)) (node (lf 57730333810761) (lf 134703329083460) (lf 57730333810761) (lf 57730333810761)) (node (lf 58830516477995) (lf 1071967772995338314) (lf 58830516477995) (lf 58830516477995)) (lf 3219847))) (node (node (node (lf 13221601413) (lf 126450682773515) (lf 13221601413) (lf 13221601413)) (node (lf 59926672416811) (lf 8486457142587358347328) (lf 59926672416811) (lf 59926672416811)) (node (lf 117112149942421) (lf 1130534361910591562) (lf 117112149942421) (lf 117112149942421)) (node (lf 206716307161176) (lf 8191246189211708604484) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 3288473609) (lf 1117018061242564708) (lf 3288473609) (lf 3288473609)) (node (lf 2523186) (lf 8634112179761805312100) (lf 2523186) (lf 2523186)) (node (lf 14832853149) (lf 7305577262904345001996) (lf 14832853149) (lf 14832853149)) (lf 3490077)) (node (node (lf 118757994446984) (lf 9150638988642703196188) (lf 118757994446984) (lf 118757994446984)) (node (lf 117111478853827) (lf 1103490770423824406) (lf 117111478853827) (lf 117111478853827)) (node (lf 57731273252903) (lf 765702106941571098) (lf 57731273252903) (lf 57731273252903)) (lf 3539285)) (node (node (lf 4362346525) (lf 8633977046484216512566) (lf 4362346525) (lf 4362346525)) (node (lf 1044945627757707400) (lf 138001461329958) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1957999) (lf 972881984257458214) (lf 1957999) (lf 1957999)) (lf 9060401163))) (node (node (node (lf 9731907717) (lf 109960223178824) (lf 9731907717) (lf 9731907717)) (node (lf 792728653582860428) (lf 954873077937373256) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 52232641372183) (lf 7453151213295266594824) (lf 52232641372183) (lf 52232641372183)) (lf 1810621)) (node (node (lf 10134659219) (lf 9150359765465805717532) (lf 10134659219) (lf 10134659219)) (node (lf 9076653868811560468630) (lf 1130512367248523272) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14966964382) (lf 6272640659568023879692) (lf 14966964382) (lf 14966964382)) (lf 3391789)) (node (node (lf 1286173) (lf 1053936877918699564) (lf 1286173) (lf 1286173)) (node (lf 1630279) (lf 1130512368456482842) (lf 1630279) (lf 1630279)) (node (lf 8781695141208057757862) (lf 91270202834976) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3375461)) (node (node (lf 12013838499) (lf 8486529194683838267446) (lf 12013838499) (lf 12013838499)) (node (lf 14832722061) (lf 1130531061228175402) (lf 14832722061) (lf 14832722061)) (node (lf 1949928) (lf 11811815472) (lf 1949928) (lf 1949928)) (lf 1053928081825431563)))) (node (node (node (node (lf 1138821) (lf 1116987274916986924) (lf 1138821) (lf 1138821)) (node (lf 819750800901554310) (lf 1026937269984591930) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 14966972619) (lf 2007120) (lf 14966972619) (lf 14966972619)) (node (lf 2056419) (lf 13288210502) (lf 2056419) (lf 2056419))) (node (node (lf 11611021453) (lf 1053958870366240852) (lf 11611021453) (lf 11611021453)) (node (lf 16040583343) (lf 1026937269984608340) (lf 16040583343) (lf 16040583343)) (node (lf 136354006204616) (lf 108860778528776) (lf 136354006204616) (lf 136354006204616)) (lf 3227913)) (node (node (lf 14295474325) (lf 8043645193033766928412) (lf 14295474325) (lf 14295474325)) (node (lf 175926222913568) (lf 138001461116940) (lf 175926222913568) (lf 175926222913568)) (node (lf 15369789635) (lf 87970862596116) (lf 15369789635) (lf 15369789635)) (lf 3350935)) (node (node (lf 103914386137229) (lf 1035922479141011500) (lf 103914386137229) (lf 103914386137229)) (node (lf 40136939708425) (lf 1130531060557086752) (lf 40136939708425) (lf 40136939708425)) (node (lf 16712016101) (lf 13557334090) (lf 16712016101) (lf 16712016101)) (lf 3473779))) (node (node (node (lf 872488965) (lf 109960491499578) (lf 872488965) (lf 872488965)) (node (lf 58827831894059) (lf 1117019159478976570) (lf 58827831894059) (lf 58827831894059)) (node (lf 14698569923) (lf 138004682752110) (lf 14698569923) (lf 14698569923)) (node (lf 974935) (lf 127558247841886) (lf 974935) (lf 974935))) (node (node (lf 1433735) (lf 136348770959446) (lf 1433735) (lf 1433735)) (node (lf 1466419) (lf 1053962166686400598) (lf 1466419) (lf 1466419)) (node (lf 9224371956933029609626) (lf 7969876220142187741192) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3162391)) (node (node (lf 14563860629) (lf 9150539909450900865052) (lf 14563860629) (lf 14563860629)) (node (lf 14161584323) (lf 1130514567077117972) (lf 14161584323) (lf 14161584323)) (node (lf 1603340847951945796) (lf 8191075027137100775446) (lf 1603340847951945796) (lf 1603340847951945796)) (lf 3162443)) (node (node (lf 10805829783) (lf 1053942375476838454) (lf 10805829783) (lf 10805829783)) (node (lf 119310502125765) (lf 134703731736650) (lf 119310502125765) (lf 119310502125765)) (node (lf 13355929156955920744490) (lf 96768163708966) (lf 13355929156955920744490) (lf 13355929156955920744490)) (lf 3441021))) (node (node (node (lf 7231862348606289805445) (lf 136347495383051) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1351139264859291660) (lf 1026926274868330560) (lf 1351139264859291660) (lf 1351139264859291660)) (node (lf 9003002018649834406036) (lf 138004279394384) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 136905708437736) (lf 1044943972181082182) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 5436219409) (lf 1117019159478976523) (lf 5436219409) (lf 5436219409)) (node (lf 1499191) (lf 1103463281693196296) (lf 1499191) (lf 1499191)) (node (lf 1826911) (lf 84671790792716) (lf 1826911) (lf 1826911)) (lf 3244321)) (node (node (lf 50029725442067) (lf 7822239236948668891180) (lf 50029725442067) (lf 50029725442067)) (node (lf 125908377182403) (lf 137998776270870) (lf 125908377182403) (lf 125908377182403)) (node (lf 108203214755541699262988326) (lf 93468823470106) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3490135)) (node (node (lf 106113677910173) (lf 8412670160794827784246) (lf 106113677910173) (lf 106113677910173)) (node (lf 1663051) (lf 137999850012710) (lf 1663051) (lf 1663051)) (node (lf 7449960495) (lf 855780697632538666) (lf 7449960495) (lf 7449960495)) (lf 85765799510027))) (node (node (node (lf 1138699) (lf 1035937874518523976) (lf 1138699) (lf 1138699)) (node (lf 1433647) (lf 8634031099575349706824) (lf 1433647) (lf 1433647)) (node (lf 103367511432038939215052822) (lf 84671522357256) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 25636552798)) (node (node (lf 10403111059) (lf 819740899860201500) (lf 10403111059) (lf 10403111059)) (node (lf 1414162721943142426) (lf 1103500665089097736) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 6376071249) (lf 7305676342096147333132) (lf 6376071249) (lf 6376071249)) (lf 3309873)) (node (node (lf 15944730714125) (lf 864785692227010604) (lf 15944730714125) (lf 15944730714125)) (node (lf 56630687948871) (lf 1130534358689366042) (lf 56630687948871) (lf 56630687948871)) (node (lf 1908841) (lf 111061412429856) (lf 1908841) (lf 1908841)) (lf 3506533)) (node (node (lf 15235080355) (lf 900825483422728250) (lf 15235080355) (lf 15235080355)) (node (lf 13557596300) (lf 1103490772168654896) (lf 13557596300) (lf 13557596300)) (node (lf 1900720) (lf 13154893892) (lf 1900720) (lf 1900720)) (lf 1116978478823964700)))) (node (node (node (node (lf 1138823) (lf 954863185889493046) (lf 1138823) (lf 1138823)) (node (lf 8486322024707295297670) (lf 119852807929914) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 16040845519) (lf 16846143582) (lf 16040845519) (lf 16040845519)) (node (lf 1859763) (lf 130855172161606) (lf 1859763) (lf 1859763))) (node (node (lf 6346382602072256233604) (lf 119855827861590) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 3288702993) (lf 8412697198885266473044) (lf 3288702993) (lf 3288702993)) (node (lf 52232909840411) (lf 122054918258696) (lf 52232909840411) (lf 52232909840411)) (lf 3195149)) (node (node (lf 1237015) (lf 7822320292945868685340) (lf 1237015) (lf 1237015)) (node (lf 106115624304816) (lf 134699570298892) (lf 106115624304816) (lf 106115624304816)) (node (lf 15504007331) (lf 8191120062033862934548) (lf 15504007331) (lf 15504007331)) (lf 3506497)) (node (node (lf 8117414157133615939732) (lf 8634058105779951190060) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 57730333745223) (lf 134701584252970) (lf 57730333745223) (lf 57730333745223)) (node (lf 1117020816129425608) (lf 15570600040) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3375481))) (node (node (node (lf 4630618117) (lf 9060401210) (lf 4630618117) (lf 4630618117)) (node (lf 129204227498147) (lf 8043681241621995257920) (lf 129204227498147) (lf 129204227498147)) (node (lf 51132995624981) (lf 138001997496390) (lf 51132995624981) (lf 51132995624981)) (node (lf 7986667575) (lf 999910180702109770) (lf 7986667575) (lf 7986667575))) (node (node (lf 1695919) (lf 1117012563415990362) (lf 1695919) (lf 1695919)) (node (lf 417811) (lf 1053968763756265558) (lf 417811) (lf 417811)) (node (lf 761947) (lf 8191246156226359771144) (lf 761947) (lf 761947)) (lf 3326231)) (node (node (lf 10805747849) (lf 1116978477548617756) (lf 10805747849) (lf 10805747849)) (node (lf 14161633475) (lf 134701181485078) (lf 14161633475) (lf 14161633475)) (node (lf 128108474179749) (lf 108861718052886) (lf 128108474179749) (lf 128108474179749)) (lf 3211601)) (node (node (lf 12819095707) (lf 8043645207327418089526) (lf 12819095707) (lf 12819095707)) (node (lf 119310502125705) (lf 134705073913950) (lf 119310502125705) (lf 119310502125705)) (node (lf 1126030764498763978) (lf 111061815083046) (lf 1126030764498763978) (lf 1126030764498763978)) (lf 3359103))) (node (node (node (lf 319495) (lf 105562176667712) (lf 319495) (lf 319495)) (node (lf 97318390292621) (lf 8412697187890150195264) (lf 97318390292621) (lf 97318390292621)) (node (lf 48934106587207) (lf 1130531064717836382) (lf 48934106587207) (lf 48934106587207)) (node (lf 2056427) (lf 8191327257303536304202) (lf 2056427) (lf 2056427))) (node (node (lf 10805715081) (lf 6715389547731715719196) (lf 10805715081) (lf 10805715081)) (node (lf 11437512780695877238806) (lf 134701181370376) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 6376054815) (lf 693631313797922828) (lf 6376054815) (lf 6376054815)) (lf 3408169)) (node (node (lf 120407194837147) (lf 8486322023603420708908) (lf 120407194837147) (lf 120407194837147)) (node (lf 125908377215173) (lf 1130491477735243802) (lf 125908377215173) (lf 125908377215173)) (node (lf 131407277777095) (lf 107762474844186) (lf 131407277777095) (lf 131407277777095)) (lf 3490139)) (node (node (lf 106113677893777) (lf 981884780365398070) (lf 106113677893777) (lf 106113677893777)) (node (lf 99740291233317385788735498) (lf 16443064362) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16040943847) (lf 127554758180906) (lf 16040943847) (lf 16040943847)) (lf 954848892238331932))) (node (node (node (lf 614411) (lf 1053952273028038728) (lf 614411) (lf 614411)) (node (lf 3154468903) (lf 1035937872303800392) (lf 3154468903) (lf 3154468903)) (node (lf 66526426882133) (lf 11006967816) (lf 66526426882133) (lf 66526426882133)) (lf 3187075)) (node (node (lf 7748434236364146507923) (lf 8633895967397272535068) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105565801250972) (lf 1103463281961631756) (lf 105565801250972) (lf 105565801250972)) (node (lf 5973352481) (lf 108861046964236) (lf 5973352481) (lf 5973352481)) (lf 3473717)) (node (node (lf 10478164982626875817996) (lf 9150449846254446313516) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 98531217821735768159698950) (lf 1130500274231050272) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 66527500755017) (lf 8191246169420499304480) (lf 66527500755017) (lf 66527500755017)) (lf 3359083)) (node (node (lf 125905692565667) (lf 1026926274868150330) (lf 125905692565667) (lf 125905692565667)) (node (lf 1695823) (lf 138000521101360) (lf 1695823) (lf 1695823)) (node (lf 811091) (lf 14497071192) (lf 811091) (lf 811091)) (lf 94567328596012))))) (node (node (node (node (node (lf 286725) (lf 94567328825388) (lf 286725) (lf 286725)) (node (lf 125355399856260) (lf 981894675969933370) (lf 125355399856260) (lf 125355399856260)) (node (lf 5302214727) (lf 2007230) (lf 5302214727) (lf 5302214727)) (node (lf 2007267) (lf 111063828348996) (lf 2007267) (lf 2007267))) (node (node (lf 1155085) (lf 116554004594699) (lf 1155085) (lf 1155085)) (node (lf 12819243183) (lf 8634058121173113978952) (lf 12819243183) (lf 12819243183)) (node (lf 8120901717) (lf 91268592222216) (lf 8120901717) (lf 8120901717)) (lf 3285391)) (node (node (lf 5704491029) (lf 981870486714007580) (lf 5704491029) (lf 5704491029)) (node (lf 105565935550622) (lf 1103473177566429196) (lf 105565935550622) (lf 105565935550622)) (node (lf 6913040483) (lf 909831587729326092) (lf 6913040483) (lf 6913040483)) (lf 3522871)) (node (node (lf 103914654638235) (lf 9150485875051465343020) (lf 103914654638235) (lf 103914654638235)) (node (lf 1035937878814244998) (lf 1130512368859136032) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7047258185) (lf 972870989006962730) (lf 7047258185) (lf 7047258185)) (lf 3285391))) (node (node (node (lf 1335435) (lf 1035927976698888203) (lf 1335435) (lf 1335435)) (node (lf 162730942447624) (lf 1026940568519524410) (lf 162730942447624) (lf 162730942447624)) (node (lf 1728595) (lf 134703731949642) (lf 1728595) (lf 1728595)) (node (lf 2007253) (lf 130855440597066) (lf 2007253) (lf 2007253))) (node (node (lf 1302673) (lf 126452897726550) (lf 1302673) (lf 1302673)) (node (lf 11879702701) (lf 8634103163766457532500) (lf 11879702701) (lf 11879702701)) (node (lf 12765561280206010400794) (lf 104462732099592) (lf 12765561280206010400794) (lf 12765561280206010400794)) (lf 3211535)) (node (node (lf 84023517546408279781031942) (lf 8633977032190565351452) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1597507) (lf 1103512759985618956) (lf 1597507) (lf 1597507)) (node (lf 57731139264581) (lf 9932767252) (lf 57731139264581) (lf 57731139264581)) (lf 3227973)) (node (node (lf 2214846491) (lf 9150620983040286703660) (lf 2214846491) (lf 2214846491)) (node (lf 44535120437257) (lf 2056356) (lf 44535120437257) (lf 44535120437257)) (node (lf 59930564976683) (lf 1044943976207810630) (lf 59930564976683) (lf 59930564976683)) (lf 3506553))) (node (node (node (lf 13221568645) (lf 125351036928007) (lf 13221568645) (lf 13221568645)) (node (lf 1053937981793255562) (lf 954868679890862144) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 12544200349672429617172) (lf 138002265931850) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 2039929) (lf 1071978769856446558) (lf 2039929) (lf 2039929))) (node (node (lf 3288473613) (lf 1035953267949748324) (lf 3288473613) (lf 3288473613)) (node (lf 12282388643) (lf 8634112174264247173210) (lf 12282388643) (lf 12282388643)) (node (lf 6241820701) (lf 8560262102494514708488) (lf 6241820701) (lf 6241820701)) (lf 3375389)) (node (node (lf 972865490509791368) (lf 8486529180390187106332) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 11953868501719538221060) (lf 138001461198870) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 1892455) (lf 6272613645666841002010) (lf 1892455) (lf 1892455)) (lf 3424597)) (node (node (lf 8191210140627843104918) (lf 900819986804178998) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 128107668906121) (lf 1130500274633703462) (lf 128107668906121) (lf 128107668906121)) (node (lf 7315742821) (lf 130853024677926) (lf 7315742821) (lf 7315742821)) (lf 3506559))) (node (node (node (lf 1630343) (lf 1116998270033264704) (lf 1630343) (lf 1630343)) (node (lf 103915728511117) (lf 8634103152771341254720) (lf 103915728511117) (lf 103915728511117)) (node (lf 52232641470535) (lf 81372987424776) (lf 52232641470535) (lf 52232641470535)) (lf 2056381)) (node (node (lf 1812111379) (lf 8412490002516081475612) (lf 1812111379) (lf 1812111379)) (node (lf 1107989974220161174) (lf 138001461084168) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 122610177917086) (lf 11007000588) (lf 122610177917086) (lf 122610177917086)) (lf 3260715)) (node (node (lf 981871590655615114) (lf 94563771826220) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 15369543813) (lf 16845586458) (lf 15369543813) (lf 15369543813)) (node (lf 131407143297191) (lf 8191264180520473935898) (lf 131407143297191) (lf 131407143297191)) (lf 3440993)) (node (node (lf 3422904355) (lf 8412697182392592056374) (lf 3422904355) (lf 3422904355)) (node (lf 15772377291) (lf 1130514568553513002) (lf 15772377291) (lf 15772377291)) (node (lf 131407411994831) (lf 107763951239216) (lf 131407411994831) (lf 131407411994831)) (lf 1026906483658555403)))) (node (node (node (node (lf 548899) (lf 1035922481355735084) (lf 548899) (lf 548899)) (node (lf 88859811120685952352403462) (lf 1117002666804314170) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 7449731143) (lf 16845946950) (lf 7449731143) (lf 7449731143)) (node (lf 2023651) (lf 127556503011396) (lf 2023651) (lf 2023651))) (node (node (lf 9887652997286160605194) (lf 1026937272601968724) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 16040452267) (lf 9150620998433449492552) (lf 16040452267) (lf 16040452267)) (node (lf 14564368585) (lf 96766150443016) (lf 14564368585) (lf 14564368585)) (lf 3383707)) (node (node (lf 14295408787) (lf 1116978477548388380) (lf 14295408787) (lf 14295408787)) (node (lf 1581121) (lf 16442818572) (lf 1581121) (lf 1581121)) (node (lf 6913024035) (lf 8191327223218675843084) (lf 6913024035) (lf 6913024035)) (lf 3473723)) (node (node (lf 121506572230797) (lf 8634031084182186917932) (lf 121506572230797) (lf 121506572230797)) (node (lf 44535120453701) (lf 1103500666699710496) (lf 44535120453701) (lf 44535120453701)) (node (lf 128108608659657) (lf 1556644) (lf 128108608659657) (lf 128108608659657)) (lf 3359091))) (node (node (node (lf 1597603) (lf 105557411708939) (lf 1597603) (lf 1597603)) (node (lf 32438747504683) (lf 1035953265466703930) (lf 32438747504683) (lf 32438747504683)) (node (lf 14698586323) (lf 138003609010270) (lf 14698586323) (lf 14698586323)) (node (lf 8121147479) (lf 15972810832) (lf 8121147479) (lf 8121147479))) (node (node (lf 1433739) (lf 128652189450326) (lf 1433739) (lf 1433739)) (node (lf 11879686289) (lf 9150639019429028773972) (lf 11879686289) (lf 11879686289)) (node (lf 120410684874907) (lf 1071961174046523400) (lf 120410684874907) (lf 120410684874907)) (lf 3326223)) (node (node (lf 819742003734659206) (lf 8412670146501176623132) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 5033746499) (lf 16442884116) (lf 5033746499) (lf 5033746499)) (node (lf 1603340847951945826) (lf 972858889278717972) (lf 1603340847951945826) (lf 1603340847951945826)) (lf 3227975)) (node (node (lf 6375596059) (lf 981884780365168694) (lf 6375596059) (lf 6375596059)) (node (lf 48933703852041) (lf 138001863966788) (lf 48933703852041) (lf 48933703852041)) (node (lf 13355938164705535475786) (lf 118758262374480) (lf 13355938164705535475786) (lf 13355938164705535475786)) (lf 3375485))) (node (node (node (lf 11074183301) (lf 126453166161978) (lf 11074183301) (lf 11074183301)) (node (lf 59926672416781) (lf 8634031095177303195712) (lf 59926672416781) (lf 59926672416781)) (node (lf 121510599237829) (lf 134704670638160) (lf 121510599237829) (lf 121510599237829)) (node (lf 206716307046488) (lf 972885277557784644) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 5435957257) (lf 1053968765702455398) (lf 5435957257) (lf 5435957257)) (node (lf 20669939732) (lf 9150621013826612281444) (lf 20669939732) (lf 20669939732)) (node (lf 1810645) (lf 855766401967898636) (lf 1810645) (lf 1810645)) (lf 3522845)) (node (node (lf 118757994430600) (lf 819749694074175532) (lf 118757994430600) (lf 118757994430600)) (node (lf 125907571876035) (lf 1130512368188047382) (lf 125907571876035) (lf 125907571876035)) (node (lf 61029808136231) (lf 104464611754010) (lf 61029808136231) (lf 61029808136231)) (lf 3359063)) (node (node (lf 4362346513) (lf 9150485880549023481910) (lf 4362346513) (lf 4362346513)) (node (lf 8560262138234951729288) (lf 1103490771497566246) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7449960551) (lf 999903582021730342) (lf 7449960551) (lf 7449960551)) (lf 774704900767711243))) (node (node (node (lf 13490004101) (lf 981894675969933323) (lf 13490004101) (lf 13490004101)) (node (lf 846773498580123788) (lf 8043735289215570313288) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 65426780905495) (lf 6124994647185017716744) (lf 65426780905495) (lf 65426780905495)) (lf 137455329837244)) (node (node (lf 10403094675) (lf 819740897981153308) (lf 10403094675) (lf 10403094675)) (node (lf 172627285393450) (lf 1130514566271811592) (lf 172627285393450) (lf 172627285393450)) (node (lf 122610177917086) (lf 91268860657676) (lf 122610177917086) (lf 122610177917086)) (lf 3440941)) (node (node (lf 18143888236565) (lf 1116987273641410604) (lf 18143888236565) (lf 18143888236565)) (node (lf 56630687899719) (lf 1130514567479771162) (lf 56630687899719) (lf 56630687899719)) (node (lf 9076843046387410583718) (lf 12751994912) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3391845)) (node (node (lf 15235063971) (lf 8634103147273783115830) (lf 15235063971) (lf 15235063971)) (node (lf 14832672909) (lf 16443113520) (lf 14832672909) (lf 14832672909)) (node (lf 15973810352) (lf 118759067680816) (lf 15973810352) (lf 15973810352)) (lf 1053928084040663068)))) (node (node (node (node (lf 1204357) (lf 100059450884107) (lf 1204357) (lf 1204357)) (node (lf 1035923583015338118) (lf 1035944469373550650) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 16040714443) (lf 2056272) (lf 16040714443) (lf 16040714443)) (node (lf 2056403) (lf 118760544075846) (lf 2056403) (lf 2056403))) (node (node (lf 10537246853) (lf 1117009264881107028) (lf 10537246853) (lf 10537246853)) (node (lf 1450033) (lf 1035944469373567060) (lf 1450033) (lf 1450033)) (node (lf 1794139) (lf 111059801817096) (lf 1794139) (lf 1794139)) (lf 3260681)) (node (node (lf 14295408773) (lf 8412580074508629049372) (lf 14295408773) (lf 14295408773)) (node (lf 106115691421873) (lf 1103489670241091596) (lf 106115691421873) (lf 106115691421873)) (node (lf 15369789603) (lf 7305631310497920057364) (lf 15369789603) (lf 15369789603)) (lf 3375425)) (node (node (lf 121506572181645) (lf 1116987273641639980) (lf 121506572181645) (lf 121506572181645)) (node (lf 48933703852103) (lf 1130534359092019232) (lf 48933703852103) (lf 48933703852103)) (node (lf 15638241481) (lf 1343568) (lf 15638241481) (lf 15638241481)) (lf 3506547))) (node (node (node (lf 1409359877) (lf 116557292929082) (lf 1409359877) (lf 1409359877)) (node (lf 90068884478223274941366282) (lf 1117021358502264890) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14698569875) (lf 1130522266879852612) (lf 14698569875) (lf 14698569875)) (node (lf 974903) (lf 130856782774366) (lf 974903) (lf 974903))) (node (node (lf 1695879) (lf 1026940571136852058) (lf 1695879) (lf 1695879)) (node (lf 450611) (lf 1117012562409111638) (lf 450611) (lf 450611)) (node (lf 9224362949183415074970) (lf 8191237149027105013768) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3211543)) (node (node (lf 10805764233) (lf 981870486714236956) (lf 10805764233) (lf 10805764233)) (node (lf 13624729795) (lf 1130525562193559572) (lf 13624729795) (lf 13624729795)) (node (lf 128108474425541) (lf 11007082518) (lf 128108474425541) (lf 128108474425541)) (lf 3195211)) (node (node (lf 12819112095) (lf 1116992771199549494) (lf 12819112095) (lf 12819112095)) (node (lf 128106595147973) (lf 138002266619978) (lf 128106595147973) (lf 128106595147973)) (node (lf 13355938164155175485482) (lf 12752044070) (lf 13355938164155175485482) (lf 13355938164155175485482)) (lf 3473789))) (node (node (node (lf 1105927) (lf 136348770959418) (lf 1105927) (lf 1105927)) (node (lf 1351139265060642828) (lf 1035933474257289280) (lf 1351139265060642828) (lf 1351139265060642828)) (node (lf 9002984002601856041108) (lf 138004682096720) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 136905708437720) (lf 8191327255104513048646) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 9731940489) (lf 1117019160754192486) (lf 9731940489) (lf 9731940489)) (node (lf 1396146124410372118) (lf 1130485978969063432) (lf 1396146124410372118) (lf 1396146124410372118)) (node (lf 6376087639) (lf 855768600991186956) (lf 6376087639) (lf 6376087639)) (lf 3277089)) (node (node (lf 50031738724379) (lf 819749695953223724) (lf 50031738724379) (lf 50031738724379)) (node (lf 14295834821) (lf 1103500666028621846) (lf 14295834821) (lf 14295834821)) (node (lf 131407277777123) (lf 765696604417376282) (lf 131407277777123) (lf 131407277777123)) (lf 3359067)) (node (node (lf 12953329823) (lf 8486457137089800208438) (lf 12953329823) (lf 12953329823)) (node (lf 12175256455500754599946) (lf 1103503965637296166) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 7449927759) (lf 12752076842) (lf 7449927759) (lf 7449927759)) (lf 85771235573788))) (node (node (node (lf 106507) (lf 1035937872303685643) (lf 106507) (lf 106507)) (node (lf 3288719403) (lf 9150539933640156676168) (lf 3288719403) (lf 3288719403)) (node (lf 1777753) (lf 855768600722751496) (lf 1777753) (lf 1777753)) (lf 25636487262)) (node (node (lf 14161207443) (lf 8043600157037493141532) (lf 14161207443) (lf 14161207443)) (node (lf 12953559213) (lf 1130522262853320712) (lf 12953559213) (lf 12953559213)) (node (lf 6376071201) (lf 7453250294686092181516) (lf 6376071201) (lf 6376071201)) (lf 3375413)) (node (node (lf 51129237069837) (lf 8043645201829859950636) (lf 51129237069837) (lf 51129237069837)) (node (lf 98530627489893313900199942) (lf 134701181567008) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 66527500755045) (lf 10738073632) (lf 66527500755045) (lf 66527500755045)) (lf 3539301)) (node (node (lf 12013887651) (lf 954868679756480570) (lf 12013887651) (lf 12013887651)) (node (lf 14765605004) (lf 1130512369932877872) (lf 14765605004) (lf 14765605004)) (node (lf 974947) (lf 13289111622) (lf 974947) (lf 974947)) (lf 819749693805658123)))) (node (node (node (node (lf 1204359) (lf 100064618528822) (lf 1204359) (lf 1204359)) (node (lf 3288653833) (lf 125351037157434) (lf 3288653833) (lf 3288653833)) (node (lf 1071978770998051014) (lf 16443572328) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 1728691) (lf 13556645962) (lf 1728691) (lf 1728691))) (node (node (lf 647199) (lf 119852807929867) (lf 647199) (lf 647199)) (node (lf 35737416605713) (lf 8486484175180238897236) (lf 35737416605713) (lf 35737416605713)) (node (lf 50033349713947) (lf 127552476479496) (lf 50033349713947) (lf 50033349713947)) (lf 3244301)) (node (node (lf 47832446984211) (lf 900805693153017884) (lf 47832446984211) (lf 47832446984211)) (node (lf 106115624304800) (lf 137998105182220) (lf 106115624304800) (lf 106115624304800)) (node (lf 15772442819) (lf 96766955749396) (lf 15772442819) (lf 15772442819)) (lf 3522881)) (node (node (lf 8117414157133615939724) (lf 9150566939844758159404) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 48933166964745) (lf 138000119136298) (lf 48933166964745) (lf 48933166964745)) (node (lf 1925227) (lf 122058542710878) (lf 1925227) (lf 1925227)) (lf 3408249))) (node (node (node (lf 4630683653) (lf 5771837451) (lf 4630683653) (lf 4630683653)) (node (lf 783720904639398026) (lf 8412616123096857378880) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 48933972254741) (lf 1103500669249847366) (lf 48933972254741) (lf 48933972254741)) (node (lf 16712130791) (lf 118760007204944) (lf 16712130791) (lf 16712130791))) (node (node (lf 7600842271574581133446) (lf 1117012562409111563) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 3959873587) (lf 1117019159478976598) (lf 3959873587) (lf 3959873587)) (node (lf 6241869909) (lf 8560181037701221892104) (lf 6241869909) (lf 6241869909)) (lf 3162395)) (node (node (lf 14563942549) (lf 8412697168098940895260) (lf 14563942549) (lf 14563942549)) (node (lf 15235375299) (lf 1130496975025029142) (lf 15235375299) (lf 15235375299)) (node (lf 1099005867797004484) (lf 111060741341206) (lf 1099005867797004484) (lf 1099005867797004484)) (lf 3244369)) (node (node (lf 14966579355) (lf 8412580088802280210486) (lf 14966579355) (lf 14966579355)) (node (lf 128106595147913) (lf 138003608797278) (lf 128106595147913) (lf 128106595147913)) (node (lf 1126030764498763946) (lf 11140726822) (lf 1126030764498763946) (lf 1126030764498763946)) (lf 3383707))) (node (node (node (lf 581639) (lf 1026926277485690944) (lf 581639) (lf 581639)) (node (lf 103915460059301) (lf 8486484164185122619456) (lf 103915460059301) (lf 103915460059301)) (node (lf 52232775721031) (lf 1130534363252768862) (lf 52232775721031) (lf 52232775721031)) (node (lf 2056411) (lf 1044953867785797712) (lf 2056411) (lf 2056411))) (node (node (lf 11879456905) (lf 774704901707366428) (lf 11879456905) (lf 11879456905)) (node (lf 1396180759362191382) (lf 137999716253704) (lf 1396180759362191382) (lf 1396180759362191382)) (node (lf 778319) (lf 8191048000041778364428) (lf 778319) (lf 778319)) (lf 3457321)) (node (node (lf 120407060603027) (lf 8633895976193365557292) (lf 120407060603027) (lf 120407060603027)) (node (lf 117111478853765) (lf 134701181517850) (lf 117111478853765) (lf 117111478853765)) (node (lf 131407277777063) (lf 108861986488346) (lf 131407277777063) (lf 131407277777063)) (lf 3539291)) (node (node (lf 12953329809) (lf 1026920777310191670) (lf 12953329809) (lf 12953329809)) (node (lf 14698537163) (lf 16845717546) (lf 14698537163) (lf 14698537163)) (node (lf 16040943823) (lf 999903582290165802) (lf 16040943823) (lf 16040943823)) (lf 85770967367708))) (node (node (node (lf 1155211) (lf 1117002667811340360) (lf 1155211) (lf 1155211)) (node (lf 7449468971) (lf 1053952271081717832) (lf 7449468971) (lf 7449468971)) (node (lf 5973401673) (lf 104464611606536) (lf 5973401673) (lf 5973401673)) (lf 3195139)) (node (node (lf 1220629) (lf 9150404801462079504412) (lf 1220629) (lf 1220629)) (node (lf 106115691372719) (lf 1103466580496564236) (lf 106115691372719) (lf 106115691372719)) (node (lf 1585318752055656528) (lf 111060070252556) (lf 1585318752055656528) (lf 1585318752055656528)) (lf 3506485)) (node (node (lf 10478164980977407000588) (lf 7822320301741961707564) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 113812943986883) (lf 16442982432) (lf 113812943986883) (lf 113812943986883)) (node (lf 8121032807) (lf 8560199065293870940192) (lf 8121032807) (lf 8121032807)) (lf 3391851)) (node (node (lf 125905692565637) (lf 1035933474257109050) (lf 125905692565637) (lf 125905692565637)) (node (lf 5436465227) (lf 1103503966308384816) (lf 5436465227) (lf 5436465227)) (node (lf 811059) (lf 14899724382) (lf 811059) (lf 811059)) (lf 900814492534374444))))) (node (node (node (node (node (lf 548869) (lf 981879282806915079) (lf 548869) (lf 548869)) (node (lf 125355869642884) (lf 1026930672914726970) (lf 125355869642884) (lf 125355869642884)) (node (lf 6375989323) (lf 2056382) (lf 6375989323) (lf 6375989323)) (node (lf 2007251) (lf 13153992772) (lf 2007251) (lf 2007251))) (node (node (lf 80999653353768227677749252) (lf 116557561380948) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 16040468655) (lf 9150566955237920948296) (lf 16040468655) (lf 16040468655)) (node (lf 66526426865737) (lf 855775197792616456) (lf 66526426865737) (lf 66526426865737)) (lf 3318163)) (node (node (lf 5704425477) (lf 1026906483658801180) (lf 5704425477) (lf 5704425477)) (node (lf 105565935485086) (lf 1103475376589717516) (lf 105565935485086) (lf 105565935485086)) (node (lf 7181475939) (lf 999903580276899852) (lf 7181475939) (lf 7181475939)) (lf 3359035)) (node (node (lf 86322065875085) (lf 8043735273822407524396) (lf 86322065875085) (lf 86322065875085)) (node (lf 1035941177416278150) (lf 1130514567882424352) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 8121032777) (lf 11812503600) (lf 8121032777) (lf 8121032777)) (lf 3309935))) (node (node (node (lf 1597579) (lf 1035927979182309430) (lf 1597579) (lf 1597579)) (node (lf 162734700625958) (lf 1035947767908483130) (lf 162734700625958) (lf 162734700625958)) (node (lf 5839167571) (lf 138002266832970) (lf 5839167571) (lf 5839167571)) (node (lf 2023543) (lf 14496235600) (lf 2023543) (lf 2023543))) (node (node (lf 1433745) (lf 126450683002891) (lf 1433745) (lf 1433745)) (node (lf 12953460911) (lf 9150611997831264501844) (lf 12953460911) (lf 12953460911)) (node (lf 122610379350171) (lf 972881982244192264) (lf 122610379350171) (lf 122610379350171)) (lf 3244303)) (node (node (lf 12282159251) (lf 9150485866255372320796) (lf 12282159251) (lf 12282159251)) (node (lf 4765294659) (lf 134701181468692) (lf 4765294659) (lf 4765294659)) (node (lf 59930162520133) (lf 122055723565076) (lf 59930162520133) (lf 59930162520133)) (lf 3342661)) (node (node (lf 2214846487) (lf 9150638997438796218412) (lf 2214846487) (lf 2214846487)) (node (lf 57730333745221) (lf 16443228324) (lf 57730333745221) (lf 57730333745221)) (node (lf 61030076801099) (lf 111061680914506) (lf 61030076801099) (lf 61030076801099)) (lf 3539321))) (node (node (node (lf 10000375941) (lf 125351036928011) (lf 10000375941) (lf 10000375941)) (node (lf 1417261) (lf 8043735284817523802176) (lf 1417261) (lf 1417261)) (node (lf 119311307530437) (lf 1130522267282505802) (lf 119311307530437) (lf 119311307530437)) (node (lf 1693419988264484952) (lf 891820483728162884) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 5435957261) (lf 1053967666459263076) (lf 5435957261) (lf 5435957261)) (node (lf 12282388627) (lf 9150621008329054142554) (lf 12282388627) (lf 12282388627)) (node (lf 14832853205) (lf 8560289124092278980616) (lf 14832853205) (lf 14832853205)) (lf 3391773)) (node (node (lf 118757994446996) (lf 8634103132980131954716) (lf 118757994446996) (lf 118757994446996)) (node (lf 11953940559313576148996) (lf 1103489670912180246) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 61029942616135) (lf 87971265249306) (lf 61029942616135) (lf 61029942616135)) (lf 3473749)) (node (node (lf 1318945) (lf 8412616117599299239990) (lf 1318945) (lf 1318945)) (node (lf 1044953874296258756) (lf 16443031590) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 7315742765) (lf 891817190964641830) (lf 7315742765) (lf 7315742765)) (lf 3539327))) (node (node (node (lf 1122313) (lf 954873081225707592) (lf 1122313) (lf 1122313)) (node (lf 103915460010125) (lf 9150620994035402981440) (lf 103915460010125) (lf 103915460010125)) (node (lf 52232641470487) (lf 7231790284410349322248) (lf 52232641470487) (lf 52232641470487)) (lf 2007261)) (node (node (lf 1812127763) (lf 8486276978811053899804) (lf 1812127763) (lf 1812127763)) (node (lf 1107986125593821334) (lf 1103489669972656136) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 14967062686) (lf 104464611639308) (lf 14967062686) (lf 14967062686)) (lf 3309867)) (node (node (lf 981870491076804746) (lf 981879282807029804) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 125908377182341) (lf 138001461231642) (lf 125908377182341) (lf 125908377182341)) (node (lf 9076870068535266394310) (lf 11007164448) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3490145)) (node (node (lf 11208532131) (lf 8634058111277509328950) (lf 11208532131) (lf 11208532131)) (node (lf 8634058124478159274122) (lf 138000118448170) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1076488969238724782) (lf 108863462883376) (lf 1076488969238724782) (lf 1076488969238724782)) (lf 1026906486276390940)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1035922479140667403) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 127005875298467) (lf 116554004594746) (lf 127005875298467) (lf 127005875298467)) (node (lf 7449862223) (lf 16443326538) (lf 7449862223) (lf 7449862223)) (node (lf 2023635) (lf 130855037943876) (lf 2023635) (lf 2023635))) (node (node (lf 95118293082253) (lf 1035944471588290644) (lf 95118293082253) (lf 95118293082253)) (node (lf 12819226791) (lf 9150639012831959007304) (lf 12819226791) (lf 12819226791)) (node (lf 16711885013) (lf 12751798280) (lf 16711885013) (lf 16711885013)) (lf 3178761)) (node (node (lf 117108525670547) (lf 7822284264148849655836) (lf 117108525670547) (lf 117108525670547)) (node (lf 21475369008) (lf 16845471756) (lf 21475369008) (lf 21475369008)) (node (lf 15504023779) (lf 84672327663636) (lf 15504023779) (lf 15504023779)) (lf 3506491)) (node (node (lf 103914654638221) (lf 9150539918246993887276) (lf 103914654638221) (lf 103914654638221)) (node (lf 48933166964805) (lf 1103503965234642976) (lf 48933166964805) (lf 48933166964805)) (node (lf 16712016103) (lf 13154680900) (lf 16712016103) (lf 16712016103)) (lf 3391859))) (node (node (node (lf 7158066364012550996100) (lf 109955995090951) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 58827026571307) (lf 1053967664244621370) (lf 58827026571307) (lf 58827026571307)) (node (lf 14295916739) (lf 134705745215592) (lf 14295916739) (lf 14295916739)) (node (lf 8121147447) (lf 122060286967896) (lf 8121147447) (lf 8121147447))) (node (node (lf 1695883) (lf 136348502523990) (lf 1695883) (lf 1695883)) (node (lf 12953460881) (lf 1026940568519524438) (lf 12953460881) (lf 12953460881)) (node (lf 9224371956933029675210) (lf 7305793433487435923464) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3195157)) (node (node (lf 10805764245) (lf 8486457122796149047324) (lf 10805764245) (lf 10805764245)) (node (lf 13356277955) (lf 138001461182484) (lf 13356277955) (lf 13356277955)) (node (lf 1603338648727339076) (lf 84672461881366) (lf 1603338648727339076) (lf 1603338648727339076)) (lf 3260743)) (node (node (lf 6375596055) (lf 1026920777309962294) (lf 6375596055) (lf 6375596055)) (node (lf 57729796874249) (lf 134703463301190) (lf 57729796874249) (lf 57729796874249)) (node (lf 13355938164705535475754) (lf 999917875538673752) (lf 13355938164705535475754) (lf 13355938164705535475754)) (lf 3391869))) (node (node (node (lf 13221666949) (lf 128649974464523) (lf 13221666949) (lf 13221666949)) (node (lf 1351106279510458380) (lf 9150539929242110165056) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 119311307415701) (lf 134705073340496) (lf 119311307415701) (lf 119311307415701)) (node (lf 136905775456473) (lf 972886377069412422) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 3288604689) (lf 1053968763756265483) (lf 3288604689) (lf 3288604689)) (node (lf 20669939732) (lf 9150639028225121796196) (lf 20669939732) (lf 20669939732)) (node (lf 14832803997) (lf 5903651734897633214476) (lf 14832803997) (lf 14832803997)) (lf 3178785)) (node (node (lf 1269787) (lf 7084369473998944649260) (lf 1269787) (lf 1269787)) (node (lf 14295802051) (lf 1130514567211335702) (lf 14295802051) (lf 14295802051)) (node (lf 108203214782563847118798918) (lf 91269800181786) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3408215)) (node (node (lf 10625612834976808796176) (lf 954863182332723254) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 1044953874296258696) (lf 1130512369261789222) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 61030076833871) (lf 8191327237512327004198) (lf 61030076833871) (lf 61030076833871)) (lf 774704907143184412))) (node (node (node (lf 13490069641) (lf 981894679258415176) (lf 13490069641) (lf 13490069641)) (node (lf 846771849111306380) (lf 8412670170690432434248) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 103367511432038939215151174) (lf 82472499068936) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 210014640652382)) (node (node (lf 12013707411) (lf 7379517370382741323804) (lf 12013707411) (lf 12013707411)) (node (lf 172627285393434) (lf 134699301863432) (lf 172627285393434) (lf 172627285393434)) (node (lf 6376104025) (lf 855775198061051916) (lf 6376104025) (lf 6376104025)) (lf 3457325)) (node (node (lf 18143888236557) (lf 7379562415175108132908) (lf 18143888236557) (lf 18143888236557)) (node (lf 47834057990211) (lf 137999044706330) (lf 47834057990211) (lf 47834057990211)) (node (lf 9076870068535266164902) (lf 107762877497376) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3424613)) (node (node (lf 11476983971) (lf 9150620988537844842550) (lf 11476983971) (lf 11476983971)) (node (lf 14765605060) (lf 16845766704) (lf 14765605060) (lf 14765605060)) (node (lf 1949872) (lf 127555160834096) (lf 1949872) (lf 1949872)) (lf 1116978478555529244)))) (node (node (node (node (lf 1335429) (lf 100064886734902) (lf 1335429) (lf 1335429)) (node (lf 1035927981061849222) (lf 1053958868151468090) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 14966972615) (lf 16443441240) (lf 14966972615) (lf 14966972615)) (node (lf 2056371) (lf 122059079008326) (lf 2056371) (lf 2056371))) (node (node (lf 11610988677) (lf 1117009263874179083) (lf 11610988677) (lf 11610988677)) (node (lf 4362477615) (lf 1053958868151484500) (lf 4362477615) (lf 4362477615)) (node (lf 52233044189259) (lf 9127460872) (lf 52233044189259) (lf 52233044189259)) (lf 3326217)) (node (node (lf 117108525670533) (lf 8486367050803601473564) (lf 117108525670533) (lf 117108525670533)) (node (lf 106115691421857) (lf 1103490769752735756) (lf 106115691421857) (lf 106115691421857)) (node (lf 15772475619) (lf 11007066132) (lf 15772475619) (lf 15772475619)) (lf 3408193)) (node (node (lf 6936696433977169445004) (lf 8412697176895033917484) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 57729796874311) (lf 134701315817510) (lf 57729796874311) (lf 57729796874311)) (node (lf 136904835899593) (lf 14496858200) (lf 136904835899593) (lf 136904835899593)) (lf 3539315))) (node (node (node (lf 4630585349) (lf 116553870163979) (lf 4630585349) (lf 4630585349)) (node (lf 90068884532267570048622602) (lf 7822320312737077985344) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 981901281160872082) (lf 1130514570432561222) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 7986798679) (lf 108864402489414) (lf 7986798679) (lf 7986798679))) (node (node (lf 1433759) (lf 1035947767908483083) (lf 1433759) (lf 1433759)) (node (lf 483379) (lf 1035953265466703958) (lf 483379) (lf 483379)) (node (lf 9224371956382669815962) (lf 891787498379329544) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3227927)) (node (node (lf 14563942551) (lf 1026906483659030556) (lf 14563942551) (lf 14563942551)) (node (lf 14161600707) (lf 1130488178931875862) (lf 14161600707) (lf 14161600707)) (node (lf 128108474425509) (lf 91269531746326) (lf 128108474425509) (lf 128108474425509)) (lf 3244363)) (node (node (lf 14966595743) (lf 7379562420672666271798) (lf 14966595743) (lf 14966595743)) (node (lf 110514274869385) (lf 16443015248) (lf 110514274869385) (lf 110514274869385)) (node (lf 131407411765419) (lf 107763280150566) (lf 131407411765419) (lf 131407411765419)) (lf 3506557))) (node (node (node (lf 73735) (lf 900825487650652224) (lf 73735) (lf 73735)) (node (lf 97318390292645) (lf 1053947873035206720) (lf 97318390292645) (lf 97318390292645)) (node (lf 9003002017000365523092) (lf 1103503968992739416) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1121531563521933528) (lf 8560262136579375169606) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 10805715085) (lf 1117021358502264843) (lf 10805715085) (lf 10805715085)) (node (lf 1396180759362289702) (lf 1130488177992351752) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 778331) (lf 7305604284502109274124) (lf 778331) (lf 778331)) (lf 3227943)) (node (node (lf 50031738707987) (lf 8043600165833586163756) (lf 50031738707987) (lf 50031738707987)) (node (lf 15369576645) (lf 1130525562327777302) (lf 15369576645) (lf 15369576645)) (node (lf 128108608643271) (lf 8191120065332397817882) (lf 128108608643271) (lf 128108608643271)) (lf 3391835)) (node (node (lf 10805813393) (lf 8634031089679745056822) (lf 10805813393) (lf 10805813393)) (node (lf 12175328513094792527882) (lf 1130525563401519142) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 7449927727) (lf 111062083518506) (lf 7449927727) (lf 7449927727)) (lf 900805696441352220))) (node (node (node (lf 221195) (lf 1035937874786959432) (lf 221195) (lf 221195)) (node (lf 3288719399) (lf 981894675970048072) (lf 3288719399) (lf 3288719399)) (node (lf 5973401685) (lf 87970057289736) (lf 5973401685) (lf 5973401685)) (lf 210014640652382)) (node (node (lf 12013756563) (lf 8412535038512355262492) (lf 12013756563) (lf 12013756563)) (node (lf 12953559197) (lf 1103503963624030216) (lf 12953559197) (lf 12953559197)) (node (lf 6376005665) (lf 8191120057635816423436) (lf 6376005665) (lf 6376005665)) (lf 3391797)) (node (node (lf 18143888187405) (lf 8486367059599694495788) (lf 18143888187405) (lf 18143888187405)) (node (lf 98531217785703672605851654) (lf 1130494776672829472) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 57731273498697) (lf 127554087092256) (lf 57731273498697) (lf 57731273498697)) (lf 3408231)) (node (node (lf 15235113123) (lf 105558888153146) (lf 15235113123) (lf 15235113123)) (node (lf 120959836651660) (lf 1130514568956166192) (lf 120959836651660) (lf 120959836651660)) (node (lf 974931) (lf 13557547082) (lf 974931) (lf 974931)) (lf 819749699509993516)))) (node (node (node (node (lf 1335431) (lf 100064886964278) (lf 1335431) (lf 1335431)) (node (lf 7046832167) (lf 126450683002938) (lf 7046832167) (lf 7046832167)) (node (lf 5436465225) (lf 16846274670) (lf 5436465225) (lf 5436465225)) (node (lf 9224480056518695862450) (lf 118760812511306) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 81605370723245044590002182) (lf 119856096297046) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 4362477585) (lf 8634058127770183745620) (lf 4362477585) (lf 4362477585)) (node (lf 12765570287955625001034) (lf 130851011411976) (lf 12765570287955625001034) (lf 12765570287955625001034)) (lf 3293453)) (node (node (lf 10256632915856606773254) (lf 8043681221830785957916) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 869299194305052832) (lf 1130522263121756172) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 15772442787) (lf 107762072190996) (lf 15772442787) (lf 15772442787)) (lf 3547567)) (node (node (lf 8117414155484147122316) (lf 8486529189186280128556) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 57729259986953) (lf 134701986906160) (lf 57729259986953) (lf 57729259986953)) (node (lf 61030211084363) (lf 891820489365307460) (lf 61030211084363) (lf 61030211084363)) (lf 3424633))) (node (node (node (lf 9463472261) (lf 9328836666) (lf 9463472261) (lf 9463472261)) (node (lf 8633859947400709554314) (lf 8486403099391829803072) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 12544200349672429731908) (lf 1130525565549002822) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 16712130743) (lf 127556100358224) (lf 16712130743) (lf 16712130743))) (node (node (lf 1187857) (lf 1117012563684425818) (lf 1187857) (lf 1187857)) (node (lf 3691405347) (lf 1117021358502264918) (lf 3691405347) (lf 3691405347)) (node (lf 6241869853) (lf 972852292208951304) (lf 6241869853) (lf 6241869853)) (lf 3195163)) (node (node (lf 14563844233) (lf 8486484144393913319452) (lf 14563844233) (lf 14563844233)) (node (lf 8338874188302428700867) (lf 1130500273559961622) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1099005867797004452) (lf 10066984982) (lf 1099005867797004452) (lf 1099005867797004452)) (lf 3342673)) (node (node (lf 12819095703) (lf 8486367065097252634678) (lf 12819095703) (lf 12819095703)) (node (lf 128107668906181) (lf 134706147655790) (lf 128107668906181) (lf 128107668906181)) (node (lf 1126030764498567338) (lf 118758396592166) (lf 1126030764498567338) (lf 1126030764498567338)) (lf 3408255))) (node (node (node (lf 1122439) (lf 1035933474257109003) (lf 1122439) (lf 1122439)) (node (lf 95119232770189) (lf 8634058116775067467840) (lf 95119232770189) (lf 95119232770189)) (node (lf 52232775720983) (lf 76974940848136) (lf 52232775720983) (lf 52232775720983)) (node (lf 893021) (lf 8560289168072744091736) (lf 893021) (lf 893021))) (node (node (lf 11879587985) (lf 7379472334386467536924) (lf 11879587985) (lf 11879587985)) (node (lf 105015642742935) (lf 1130496974085505032) (lf 105015642742935) (lf 105015642742935)) (node (lf 778271) (lf 87970325725196) (lf 778271) (lf 778271)) (lf 3162411)) (node (node (lf 120407194820755) (lf 9150404810258172526636) (lf 120407194820755) (lf 120407194820755)) (node (lf 125907571875973) (lf 1130494776270176282) (lf 125907571875973) (lf 125907571875973)) (node (lf 135805324288199) (lf 111061009776666) (lf 135805324288199) (lf 135805324288199)) (lf 3318163)) (node (node (lf 864779649745649808) (lf 1035927976699150390) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 15772278987) (lf 138001461362730) (lf 15772278987) (lf 15772278987)) (node (lf 16040943791) (lf 8560199070791429079082) (lf 16040943791) (lf 16040943791)) (lf 85767678558219))) (node (node (node (lf 1269899) (lf 1117002666804314123) (lf 1269899) (lf 1269899)) (node (lf 7449468967) (lf 1117002666804428872) (lf 7449468967) (lf 7449468967)) (node (lf 8120901719) (lf 891802895300214792) (lf 8120901719) (lf 8120901719)) (lf 3219847)) (node (node (lf 1946329107) (lf 900805692213379100) (lf 1946329107) (lf 1946329107)) (node (lf 106115691372703) (lf 1103469879031496716) (lf 106115691372703) (lf 106115691372703)) (node (lf 1585318752055656480) (lf 9395896332) (lf 1585318752055656480) (lf 1585318752055656480)) (lf 3522869)) (node (node (lf 10478164982626875768844) (lf 900814489246040108) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 127007083520195) (lf 16845635616) (lf 127007083520195) (lf 127007083520195)) (node (lf 7047274569) (lf 11141414950) (lf 7047274569) (lf 7047274569)) (lf 3441003)) (node (node (lf 94569074278532) (lf 1116998268757737530) (lf 94569074278532) (lf 94569074278532)) (node (lf 5436465223) (lf 1130525564072607792) (lf 5436465223) (lf 5436465223)) (node (lf 679987) (lf 15570813032) (lf 679987) (lf 679987)) (lf 954857688331354156))))))
set_option maxRecDepth 524288 in
private def p29293 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xbbc18787150e0d3f1631984d90ce53f0e15b82ca9f7f01fc32d8fbe9f8306ec1854fbf8486090401480b71e3d3ef626b8b709e7b06e479e4b2f80fe1974019803516262cbc076818702cd2b5e15e82ee8f771ef43dd8f108d5f1abc3d5869085432d842d48b6c852f3ecc14a86650c2e182c149829706160c1c19182a105ce2f2410e813515c5139e2738ad685430a4c14b830b1e8e3d0432d82df1f7a179c10a83fb083600a47a28f6d1ee20c2c16f8307061a2d0c02c8bdd182a09d406982a09f7b15747ddc2950be50a5e1498f41052a199432d80b9034606ec0df81c3036a179c7b683231f06159418182d31f76303460d840b052e0a7c5a18b6508d6039c7d44fbb8cba25d44b984e118353dde13a827717853da620d84e897c701645f48be31eee06bc7b44fb981aa3e327dbc0ed1e893ed677582ca9e7302940558f3895e305547ce4ad995b22be427b8af09eeb196c7ba85e69f670a542f74fb1970e069c5a74f9d856e3c5a59bcf9d166e069459c4faf83462de40d281a716c23cf459e46d980b61aa436c809f0baa08327d5c235013e3d4c37046df8f521b7a581cfab16053eb632e865b17ca3ae45f14fab84922e72349c7990d253ea602c809f0d0e04927d3c7bd0e0d3e9605c830a9f47197432d8eb918753e861658f9f9e1e19227cec1a703562d6a7cdc6170c1606d4173830a986f2f442a68c368d371eac34d4e818c021984740878c8d1b1a343394f9998763e4c6284f978092026a7cac7ab0dc13e4e20b8f809f2306940b7809f01123e3e35187a90d313e3603e803f01353e2e098819a9f131994331803f0082067a7c3c6a7013d3e163cc872c9f07199430b860b05ce0c8c1814f818cba13b27bfc02904893df6145824496f73d845bd4f7b8b520cb424d83da9e7b01fc79e4f799d7230fa7bbc0e101ce3d145b04f7587f60a82342c685013d3dce3cc86b68de711ac5a146878d6e1e6435346858d0a1aa2150c09f0d560a8434386f29ee33dbc5b881af166d3dbe0d581ad16ad3db603b807916c13dae02481fe8d671ea4359467f80b219fa79dcf3b0d1d3da623581248d831e143604bad975a2b741c98bb086f715141bd4f67861a073a342c6850d72047a7b2c30d05a60c0a7b1c1ab023d3d860c18f489ebf1eac35f4f5d8cca196c7adc26d04e202041458f569eb309c47abc1e904893d563d487289ea71eac3524f51836a0a147a7c319060d3d3618380bd1e970c341fd81cf013e3cec3674f498cba059603f81649e8f185c305806100c60b9c79a4683814a0ac233fc0e7013e1a94353867f0d061afc35b815909aa04827a2c1bb1e3d3d0e3d586ae9e83196c103c081040d3a8e0418ea28efb1ec43be4f3d8cba3cf2103c28b048108061008017040d3cfe03f8f3d81e605a279dc7a90d453ce6023809a9e6f197432d840b080e31066208eb918953cd605880b306153cce05280a706153cc60f382129e5b017c7964f2f80c60a3c0f382149e5b19940388141014a029c06e8323060d3cae31486711e5339c43234f2780ca0cbc1c24f25803200b40ff4f238c623c86338868d8f761a343d6c7ad0cc13c7e32e8f1d80fe05a273ac6291ce90c162b985ea86070c1405b83029e37196c14985e71e3302e418347058c4a0d5426684508d171a2c3824f1785de1c1c3468f158dea0b2a774cee90e0d07ce0f881f30c3d3c4e1a083f89e2318a43394edd9dba1c1a787c79d0def1ec437b46898f3e1a2438c830e8cf719ec786c73908453c2e31b836d08dd3c260e18ef7060d3c1e31f86558c421952328c6210ca13c16753802e8e2b1a3438a4f0389fe109c3b28f018e8a110277fc6350ce53bf618882d91df71c54380c7bd0e013be6267866c9def02ec2754ef589223b62779c5990bd53bc6265866c9ddf1d0c3d887629ddb072c18846f98df20c4434487189dd71eec774c7bd0de93b9e1668ea98cc23aa437c4ee5899219b2771c2b504160b5a3c8c7910c011d163d087449dc31d043aac7bd0ea93b7e3aa8edd8f7a1e6a328c58f0ca13b6e06f82b09db318842cc86509daf11bc76ac7410e9b1ef43a64ed38d923b463d086f89d9f0abc15380bc9d13184c3028e889d9b0bdc3364ecb899a0d841f74721868a003c39087a90cf13b2626483e507dd3b1e27e8ec58f3e1e843b2453d8c4614f2761c63505ad3b0623c8ebf884e10fa75ec1e904ba08f275dc4171d353ae60418411066a0f9a75bceb7197e0e5c65c4eb7997a33041cd8cb69d6b105c0e084e4997b0eac1ca8cbc9d6701941c04001800e000c00083ff072a118c1ba81211d631cbc757c7850d713ab62ab855f0c3d3aae330876f1d531e843d94ea783d607b430f4ea580ca10441c04ea388260f9a750c5eb0be60a1c74fc41b01793a7607884369d3706dc2724e99814602c40ef46598c42196274bc0b703bd3a5602f80dd00e13a4e02f83c300e1139e576849b15f1138e27380b909c53a46330830f0f5e1ec438b4e8f89a23a3617c866c9d1718543038e8985ee3a1e268866c9d0b127c741c6610eaa3a063de87ac9cff0a341204e7d83de08f273dc6490a5a39e63ce876d8f621db273bc4bb094139d63248e738ce239c63cd8e6f8f7a1eea736c58709121932735c62f0c9539a62178431005d399e15e82ec9ccb12ec26a842b093d398e23f84891471398623f84891389) (ReplayFast.packedGroup 6 0x15c3948b5902a22dcc5b08b6904fa027a0a8c729203e402432e865b02ae054435c8a290ba6070c5ef8c3306f616a461345d38cba055c0a8865b0d7228a46108b590e520dac810901f20123db40d180570c26182c2e98c1f013e17347b28a27207e159c2c880e7140a0e645a946b99fc230845ac87292042407c8048f6d0346015c60f8b45013e09f435c80e716792d165a2815716912d160ab8c2116b21ca40a98bbd03861ae481e415798421ca480f90090cba196c0e381b520622f7c619837b168a11ac61385a909362aca0a8c15118422d643949021203e40247b681a300ae055c7b2809f1ef6174e32e865b0ba6307a7b2cc212042407c8048f6d03461a943d586bf02b2039c5a1415782a230845ac87292042407c8048f6d0346015c0ab8f65013e1ae47bdc1c317c32f7c13e8c328d73407c80481a3017202ac02b865d0cb6307c13e8b3d17d211ac24d902717ca1ae41f38785064a0cc4397837507262f827b2c65d09c62d2635387990d6e1a8c3d486cf184240840d18057038a2dfc5a48c55839e3d947ff4b4998422d6480f80b9016e02c4055865d0cb62d5c24d8b4f07ce31541988b4898432d643949021203e40247b681a300ae046c0df903317be30cc13e809f0d4a1eac39a837b1ef6309a1bdd021203e40247b68b590346015c3948c3317be09f404f80b9016e02c4055865d0cb60f9c62a8331184105463949021203e40247b680570cba196c0aa8151207e071c0d981b520622d145ef8c3308d609f455985a906f540fe5de81c30e522ef460f81bf203e402432e865b207a174e13e8b3d17d211ac2e98ab2a07b2ef40df901f16b240848048f6d0346015c5e0c09f0d4e1e6435b8b43204e11ac60d4bbd82d640dc5c0816f16263e5c5d44bada042407c8048f6d046e2f045de85a917592da65ac8729203e408405c80b7016202ac32e865b1d620f9c62a833116d1409e02b8120a03b16241024f3788d62d3a758d01f20124084150c16705422dca62dc5a907b5315635387990e5a0c9401680570726409c1bb4c5385a6084a5acc729081a0ffc62a47298e52102c1ff8fe118a11ca68108b650172196c05b85e70a8a407c79b81a30e5230c462981bf03860e645ac8eb118b51ca605c865b016e179c2a28057073e4074818903d170230a40d98b4508d60de433d8728a07b06d45bf5031a06230b40da8b90a03b19742718c1b073e02e432d80b70bce15140d1901d037e2d0c758c0e71d6140ee349873c9d63015c23581211d620de25d8c65b17613e8e75c8c4886f7068c7d1809f0d4e1e64396865d0cb6309c1bd8eb905a6308c7d4c46b1f5140de81b85eea06740cc6165037a06e407a81cc6a3013d40de79b85f2a06b2ed45ef502f880e3112600cc010ab62fd2812c5e91861407e81281b3037e40d480f4b77a05e2dda814cc3304fe2f2a7bccf7918910f662d483d8a04b40a481a8b57016e2d147cd9024a06b40a40e1903383822d12814cc07016e046c8148f9b16fd3d061558f40a06306dc0e18b808f1f1ec43c78600a05b30b47cd8b90a05340b4814502f97ae13dc5e9502d8386306c27b8c14a0570aac18f5029a042071c08d8fe10389317603c8b7909ee2f9a5dac27517e1102605c80b70cb610142048c3f18ba2ec62b285e6975b02e4055805700ce197432d8bb51d720f9c5d88325066211ac5d6837486f702e405b80b10156197432d8c271d720f9c611802d064a11ac1bd821aa04f151410a5025967213dc5a94f37817202dc32d855d0bcd2e562078f3697272e545c95023819203345c54b958bd22e52810c1b1037a06ec80fcb81185a407627b8c28a0370c3412382b09f47101c200840b1f46309a7abc2851f813d4e19383ff001e027c7a9867c8dcf1d7c3734ba18cb62e845ec80811ead406614385e68e4b1e6439250178402081480ac1e904d91cc63898730a02701f432d825b04813e3e7c7809ea023012412f900f83d207fa806c6a5013d402e14385eaa01302047f2500781b20ac2587c16b02de3e5c5875005855609b2801c0570182021c03490018d261a727ffc0e7023d3ff625d842b09aa1282798c0631e613f2e142830682cf019c78b8b6502ce3f2c7fa4ffb9fae089c36e87a29f973cf430b860b03623d847e582e482cf2e945b28f1702ce07fc79e86170c1600a40f38f4505d53fe614c831282cf01fc33286630cba0054026804902ce05a40d881a09fef0bbc2fc86729fcb196c7f24ff59e7a185c30581431f6e0b927f9c7bf0e131ec438446d380ae03240d381cf023e3dcc3694ff183760a3c1834fef8e7e1c4c3504fed8dce1d7c34f4feb81b2098c1584707856e1c1a7cbc07d01b2098c7cb4fe99ea22d8a7f3c79f0e313f960f7828904893f8e5af821d16c53f8632e84e29fbf0a0c1094fdd8c923f6e330879d0f621eba7dec6fb0dbb1e2c36e4f3b813e3cec0344f3185063cc278bcf171f7a197432d8a2909ae138c6164fbd9e2e3ef40dd8fd986163f4e1428fd29f7b197432d8fbd14513c5e78b82b705de1c4438f87c70cb63f144f04fd78c5219227eac1b51ea23d147b08029002a3d740ff4fd3852617ba7e8c7bf0eaf1ec43ab4f17857a3c5a7e7cf730dc51e7e3d0879e8d571aac04f4fcd96ce3cf45a24fcb9ea23d727dec4e31f793f265a18fc79e7a2d923a1c7b10e851c5615b82cc8e0f)) (q (ReplayFast.packedGroup 6 0x2f425c2c0bb17412dfe5ec821d17851b5e0068bcb0d5b08745f841c5976a19ea006c151001a0a0c35683fb0dae2e140e28b9516fd2e1636b83fb08162dfe32e84e918a122e620c8c3a8d5b1ab460a46f388363142356c6f30d5a2e1460d46ad96fe1ab4006815105060c1c3798b190cba196c6188409055622e4118880897032ec46114b7f8de6054432e8b7f09d230b25bfc6f3001a0a0c03181510cc613dc5c080df017a2d0e03e808307e91bce0068283201205446038f510616312416982df0de62d3c60f807700ae2f7413e809f0d4e1e6435b8fff16852d3e20c8c0c8de7301c006815105060c2c16f8f511892402432e8b93183e1bcc2718c1a824b0dd4005832d024a2d3a356c6ad00191bce1cc8b1900ee015c5f5827d013e1a9c3cc872d0de6197432d8b7e9727106c60d8c07001a05441418f511892402458c807700ae197432d8beb1726027c6188233186f13645594c318cba3ac25c9c415180e00340a8828306160b7c7a88c4900ae1a9c3cc86b717262d3c073846b02412e4e35287ab0e6a2c6403b8b9297d713dc5bc4b93865a0f525bfcab30b9a0de2587c1ad185900360a8800d07f61b5c5878bad1f2630c2587cc1f172a10347cc46d787f60ffc7c08f3887b316a45ee400d982a00341ec81511f02083427b8c1a841b3d445bf400d87b23d4400681a516fd00360068c1f179205441ec8285060e0c347a8807700ae09fc04f86a30f522dfc5d286cf161e073a006cc1507b23d4420d820d08320034606420d835a06945c8400d9792106c60d83d9082a02bc1428151060e01dc006827b0dae3044196820d16651b5e32d854b0bd20aac1208bea841b2c6403b8c5a801b0544142830b05a6015c04f86a70f321cb436b8b93166a00341064b938b963d442a584f717250f661ec8c2898630fec32e865b175a3ae48178c5097531cac5acc7ab0e691afe040828101790f667f08b1900ee015c32e865b186e0f6479c8c2d1796308c0d680651d72309c5ac9029013e1a943d586bf0e6a2ea41ea4b5982a20a1c2f48b5918622f7c1d7827b18953ce632e865b08020ff47bc4eb189b2286a625c0570cf52d6632d808104822c4e15680bc87b330dc58c807700ae197432d80af01760fec6168c23035a3ae420c8c272052307c04f86a30d4a1ea43d586990e6a0f540038b1307b22f7a589c65b16b209046258b129753196c32e8eb9163201dc331800b02b205ac5d48f9707e9312e123808a986f01dc02b836b07fe0e647588bad205230b40d6809f0d4e1e6439684d906d60dd41bc8325065a30fc61b8c4a9d630e641ff807700ae30b45e581ad1d62307c814854d013e1a9c3cc872d09b20de2758c3ff163201dc20a8c27065a316c599854b2049316e39587ab0e6a0f5262ac05718a91a1e04f86870241300632d82930bce17cc2b9855b18022f3e10e8bce98ab01a400383749893053c0d28b371702310616f830a987f197432d8c3381060f9a610c27904fe2f125ebc063050602f25d6c6130c16196c5d64bbd85222ef25c3c41302a22e1c5e9821d17f52ec61488bb0970f184c305865b050e179c7c98b868ba7015c2e94bbd8bce15742f94bad850e179c5c3c5e90ad92c667f08b18970b05447c04b698cba05447b44b598502404a39cc09f0d461ea439c839908450e061c083e6969b00cc0454b49850617ba5a2cbff043a2f5a599c3fd00ae0cb45994b3580ae2cce1cc83769633135c60d467b813e19ec3514b0b8196030458547298be62fdc2ae86e1843a2f42204cf471d9d0e0601080bc86f7020432d828d048a00b432e841507cd07165d88c3a82a70334614415182a203340a981b51851054e8118151a03e408405c80b70cba196c0a8815316d63ae45d88eb082a70544810901f20123db40d180b9016e015c0a98381036a06dc0e28409013e1a943d5873518462ec41bd45d3800e01a21c0cfe1203e40241c085d3183e09f45ee43818ba6407c0a88409183e1ca4370865b0cba3ae4810901f20123db40d18057013e1a943d587350d461ea434781530702316c6084381817202c402b8325000e0e041c580688e53054460646e1a03e1ab68048bdc86f7197432d8bdf1866308c75c83d9184d08de356809e82a705440a981b5036e0dea0e2c15704fa308c5d88c3282af40245ef41539fc20544810901f20123db40d1805702ae102439481c5166a307c13e809f0d461a9c3d487990d9e1adc0a9823716ae31545c8423782a6407c804815102ae40843948b35183e09f42048f6d0346197432d849b046e3ae433f8b4e846f0544810901f20123db40d1867f1699054e810901f20123db40a884090346015c0ab8b35183e09f404f86a50f561b8432e865b02d605540a98237187d054e0aa816b2042407c8048f6d206e054420481a300ae055c3948b35183e09f404f86a70f321adc39686a50f561b8432e865b0936054c75c8b87169e05b40b78b3316323e5c79c82471759054e0a981a3169a13848134b35a03e054405c80b717623032394c151037e0dea204c0b9016e197432d8729172a30fc2048fa28e532ec461f8401187508de5c88eb902da05bc6248b35164616a479c8247046d1ae632e865b1881174e0a8901f017202dc5d88c3f170a13dc61d437b8cba196c6118c2d1d72126c61341579f5a126c5f44151a042407c8048f6d0346) (ReplayFast.packedGroup 6 0x8be04086650cb63d64120420d8b2201c204fc6a9013d05a67c58f8c82cf030c7c84157801a2b620a9c3bd00e105467c7808a824b003457240678936306a006c151024a019c006828f060e0c2c18682d305be055c0b38f51166e054c20986b882cf055c45c800c82af04940068151051e0c1c804866502ae059c1918f611eba05a414b8fd5160505a6006812502ce17bc0a8815700fe0a3c0318f49060e1994185832303b602f420d82df00ce2cfc0d78bfe82cf055c092800d02a20a3c18582df05a60c1c18690091ea21ae420481530836307a0abc125001a0544147830b05be40240338b371ee20a847a88156801b04940a8865d0cb6003404186ad1e7a05a401583e70176104c183830b1f360c341698152801b04940a8865d0cb61ab403f816900523df432e86ad00fe05440b4801500523cf41068125001a059c1178c1f0e6210247b08f5d052e07fc581440980ce00340b38faf0b523ec2117c12502a23cf432e8293060e0c2c7cd830d05a63da40a9c65d00fe05440b480e11e9205ac79e806702a61b4c0d78b9082a72ce40d48b5680cf019c35281531172049403386a502a60544147830b05be0b4c183830d2012020c32e8f510dc23d240b487290d7205ac07084150de609f460f415380ce020c0a8865d0cb60834356816900560f9c05d83fb082a1cd435140678d4a04942e88151051e0c1c804866502a608bc7a48067046707641914067845e0544092830b00ce3d447fa422f824a0544183800d02ce0a845b08275046608bc5b18f510d4e102415587fa8d4f2dbc5ad841b09ee2dc20a9c1250ba20544147830700c6015c332865d0dc201fc7a4816901c21ca419181db017a0fec353809f00f201ec0a946a7824a0544147830b05a6015c35387990d6e047c0068fc88e53197403f815102d203840148f4902d60494147830b05be0b4c183830d2012018c02b8f510d721bcc05483fb00f23d3404f8b0b1671174609286170c1617443948f3d0e5a2c3e1738f568e53032c0648125001a3fa45ad45d1824a054430b860b0ba209cc18586e11e7a0b9a370c00d16c91746370800d02ce1ca42e88c1e8e531b841fd8125041a196c14985e71802101439446e1801a059c10681250d5a1a8c14582930e62307c5bf85a90dc11a8e32e807f02a205a407080291e9205ac79e812500ae196c183830b1f36091418682d30de601e404f86a30d4e1ea43cc86cf0d6e073c08f8b388d5b08340068fe2841b049400681510c2e182c142830b1f8e0b9a092c00d02a2015c32e865b041a2d9c7e6807f1e7a05a43968029005603843568c271d720f9c61180bb07f610542098125048a2f846168079035e2f02356c00d1f9a2d9c32e807f02a205a4070801d00520834396816700f61ab45e5900917be40d42d48c1f05222c3c58c81af185a055e20d81569633015c585809e961f0fec2028b809617015c35387990d6e314c08f46ad841a1ab245cc5ef082a055a398cbf717b216a4601472d82a203240658b7b16150836006816702a2015c32e865b041a2d9c7e68c1f00fe05a4597802b0e5a01e413e85a9184e3ae41f38c2307f6104c3528c29185a0e640d78f3a8e5b04941408bde8d731994331865d0d710a8600682a08de72cf43698b788daf197435dc4d91561083600681510cca198c32e82870d4a2d9c614807f1e9205a400e80ed080e00347e68b67165e015c1fd8415083610646138c2d18460cb410646b980fe3d240b4801d01da101e20380bc8d4b00340a880c9018203345c58b1d1ec22dba203c0d901be0682106c39908d601a41ba81c59eaa1a3a092c00d02a2197432d8b6717be01fc0924153801a054432e865b16da2f94092cf7f02d1003600680cb019a2fec092800d01920832092c153001b1a940e2812502a2197432d800d18763ae462284071f31003600681c507f6055c0928405081631145c38c50838b00340e285ee87b73ae42b841c587b60714092800d02a20a4c18586b904ea1aec169807717a60b7c0ab8b5311721bcc07381ab1f511aee10e81c48d7307140928be701023f9410e8bd28d4b00342f743db824a30a20e2c125001a2fea092c12507fe100c1fe8f3916d21ae2092c00d0bde049400681c507b62d3c0ab43db801a0f6c6008419179d0f6e5fa8419176230020e2c125001a1b5c0ab84191845049600685ef024a0e640068b190cba196c2e581c50526179c2f985910b1e15cc73a8a86838b003409286d702af196c5de4125801a17bc35280bb02a2106c0928b0f18823dba092c41508361a9480480bb0732003458c815100ae197432d8157060e0c2c18682d305be071409282750d762acc1198a1a824b0e64006807700ae027c35387990e5a1adc09286bb18360f6c79b46bb97fe11ac59f41c586d62fa45f28b3d065a2f8c23586bb0e620dd20abc399001a01dc02b81c502ae1a9600686a50bdd1cd66108c1e8d4b003420d86a5035a2d12352c41b001a2d140068b8504561a947bb827b17891a965c2815101761b5c183830d082a00345f78c1107b701dc02b809f0d4e1e6439686a50f561cd458c832d16660f6c2a28f75046230c25c2c0bb0dae02bc00680770cb62dfc12281e9170a2e4c13b8b98972702ec0068ba0970b196c05d80af02a20c1c1868b7f0482091c20a8057013e1a9c3cc872d170a3dd42a2821d1666))) (q (q (ReplayFast.packedGroup 6 0x3dcc5bf8d3c970302f47a5830096ff039c0908d731c42117c0b68e1f027e348a5bdc1a5035634c25bcc1351a7a06d418c828504f6078c18082d311721ad41588f95048e08d25bbc05f00f201f47dc80bd048e0fec7d54b7189761e525b7c28705612da62008e1c96cf05ac7dc809b18f2011c0b68c6a96cb1eac0344b1996323e5a5b1c2650cd907b62e081ed0a2208121b7c1c306dd2b560e78ad511712d6e193837496af177405e4af585f209ba000c0011bd11cb6075812c8da31a6c36840018002375a1b7c2931d3d05a620b838682a714442e040c58d621a72000cd5f1b76078c13b8001049208d4373869f018a05a40b7808c8003357c67e8dbb0002054a192c4171d65000601f80d502d206946dd832506de087c03881311a7a388c09f83bd1c3e38740008e1086df00fc06a8dbb1a46087c01e80711c460f0c70243258e5a0dbc3968dbb02d20c941238fb9032a064c0e38df702363e0c57a472d807e03540b481a5019e36ec0f1807904ee016c691821f01ca01c46c98e230e5a0ef470e8e051ea638421b7c1311a790c9602d80cf00f2069413b81e3046a3e5480683fb0dc63dcc0738121001e0dbc1928e111d660ef410f8e22932300cc060899096a70adc1764b4f899a114a5a6c02d04092d161658b3f8dee1c5c1874b3d8ab60df259cc0a7014a0c1a59bc2670cd92cd67d387ac96670cbc7594b0396060802597c6210cd91ebe0e184e482d336ec0b48d7303c61ebc13a8cfd1a4609240628173007226420b4cd7301ae087c0f1805b04ea01e40b48d931c4600fc09d813500e21cb46918d3d077a387470280e503563844069803d1ea52c8e1698300963b13343364b1983222b943364b0f88322c2e1978382960714ec1f74af9864e0dda57acc0f0cd92bb601c8173010d2bae19783b506d12b9602480d704ce2b8e0c7809a95bf3aac2984add86ae3a2429e4ad98a760da2002c087000a08d256ac2d3061a0c02300c2d70d161802562c32f06d126460438fed04691ef633087b98e3a0c423dbc40308451ed60b581de8f631c0437a47af827605a23d5c6910d3602223d4c4d105d3063c33642e185c21844174467f835a19fa0a8c07502a11b6613f86d88f4301d480147998ae63ada351c1a70d45083602f820c8f23069c813478b87fe2cd23c4c0751699139e00684e68f0f0eb465e406980ae01a2045c075011508d603c823482b301dc0ac437780ba0dda043c075010d0f5e03d83d686eb01741ba437980ba0de2090c0590241048e02c8122823f016408f43d580f60f52044c0750111023603a808c8f0b1e843c847518f421d423b7c7a10edd1da63d887ae8dd71ec437546c78f621b1a007c799001d1ac63cc86b08e671ea481c46798f5219e238fc7a90e651c7638f871c8e231c7c38846ff8e3e1bfa378c71f0de11b3638f86cc8ecf1da43b3475b8ed21d6a3a9c7690ea51d263b487488d971da436547818f161e023bcc78b0ef11dc63c587708d031ef4340477b8f7a1dea389c7130f111cfe389873e8e4f1c4c393475f8ebe1e1a36ac7850da919f63d5867c8e471eac39146618f7219823d9c7b70cc11ebe3d786608f2f1ed433047958f661982300c7970c011e4e3ca86008f1b1e4c30046818f1a1802007c681001d19f633e800e8cf319e400748b981ce01647b1473580c63f7a398c0811d791cb60288e928a7f188c29f421380c6084a2dec65b0b79086e031821a842f018c10b421580c6085210cc063043109160408244847b020411e423f810208fa120c08104811ca60408e7c8487020412144538c4a114a258c65d0961170632d85c08967197425944b58cba12d2257c65d095d0e0e0328382825b0184096409b80fa026a2a1c6230a851506311854088b3189422c44558c4a1152228c62508a1115e31284568b7f196c2df45c38cb6170a2ddc65b0b7501c602f80708ca7188432946578c42195a0b1c07f02c5058603f8160896f197425b438580ca0e121c3c065070d019e1e980668ca318f432846f3866a3a92377c0431d291b860068af88da7003457a46bd801a2bb235cc00d15d51ade0068ade8d5b003456e46a9801a2b52353c51d005d0f6612986fb07131e2c377419985ea09a20cbc1990cd6065a1bec06507110cfe0db84ea82d337a40a9c21d1929019e60386170c16019c79e8b0e80cf301c0b483031e8205a419f837d00ce301c142830b0cba196c4f385d1007e070c79a8f331ea201c41ec8153158a082c5bb41538c26182c2b481530ae1019e5b28c07050a05a4033437d867e2d94603828502d20c2c0e181bf1ea21994331865d0cb606741be8941186e1a9a1bec067180d0cfe60381690ba20cfc01f8f351e6601c41be83d9980e0a1418580b90cc62eb41db83ee86fb0f6460f433f96ca05a43328663180e3d440ce833f050a0c2c0df81c3060619745ee82ab06fa241411888e286fb0df4353d02d02de2c8a1bec65d186208c41a4c4d913210cfe603828500cf0c2c0e1806682d3301c14286170c160b9c0df83071e82174433183f501ba301c305861705ce3d1c7a886650cc605a460381bf050a037403e80bd007e185c309861504c601c40fc8127005e0df41a4833e8d4b1ea435e46a381c6047a2e8c00d15c512760f382048933049c07d4409810239fa1f3c28d0bcd0a8602f804300e10a5e24e84991d01) (ReplayFast.packedGroup 6 0x31ac45b48a78d9601d440787e900ee05f45ef88d3091e041444848758f8a3f14453484b904a203c62287e8904b3084407c875109622dc03b807b0976128c3ac8745119e2244214880f11862f7c46988250b2e195c453860d08ee2f2e29e8341087d203e268807b00ee212c45b84bb09461d5440748cf80f601dc42588b70976128c3aa8875099e233c461880f901e1eb2467c82517be234c1ad859708a2217e30c853c901f17242e2880f119e217c32d8bca90eb212c45b847517be234c03b807b0976135c25187590eae1d143a8876309fa123c248889110ea229c2148ec10c660e342374c35885a1c12601c42d08a1212e42584cb0cba2f2a425c07700ea01e417c880f10960adc179870d0712094c5ef88d30b8e172446788c307ca34c40a98c030e630a343984bcb97be2cbc4694bbd866a0e0a5ccc6cd02f9209641280fd17321c2c60a884a90bf2e6417c82f50e1e1fa442f86cb02f52c7e3108e8c904b2c7c43a8d0b112213044128bcb09062ef45ef88d30c4201d469e88751a16224426088251796120c5de8c46963f21d46858891177a120c2608825179630d41a188c31ae62f7c469862100ea2c7c04c8d2d0fd135ce5ef88d30c420e8c2c98c590cd934b60828d2c986b21d46858891098220945e58483177a2f7c4698621186a19b26b4c6130cd9209643a8d0b112220944074d3d87d22c7e58f866c988f2f7c469862100f6311c3364825898201d403c88250f2e0e241294d318b262ed2412cbdf11a617242e388c3119e164c28886570a7a18fc1a088a7104a3b043a58d23856a1bfc1654bcb80ee01d45cc82f9179534363a487b2977b01dc03d8d0d17022ef2686cbbd0eb21d1424184b917be234c214843f06820d0c46185930a7a183432b4d0b899a31ac45b807b00ea116445384e108fa138c72d83e91a1932f626b8c79897613fa635c4c7085a114a62dc5c51709314e216845698a3196c3364c4b8b2a14f2624c09907f1311603b807517892f7e5ef879d0e122e62621c42d18830d8422b4bdf8c522f7c3254c3b89b211fc27f4c3186b61162616c2b505b130a63cb87810b65309e3ce8bee98470d842a04c2189861fa260fc70b182b3b4438a4c0f89a612c2606c47b17ea1102601c5c90b8e230c4678c018a2216ea5ffc4c907ca12ba5fdc515005d2fde33785cb0bd5128e26b84a297eb1d243d2864a97e310a4780875897df18a43254beb85160c1a5f3c79d0c952f8e08b845697c31454289802e82f7130c0bd4bdf88fe229a5ecc4851e2610fa5e9c42d095d2e6603b807917312c4e1528b12970312f45c04bd19fce0c425e7c11308a52f2e38787e90d962f16082817c97871bc41294bc18f021e5a5dec4c9116d2ed6288853e97631eb415b8fa705e52eb67ed864697430aac2f74b9990962e5615b82f29727122c76c4b9183d208fa5c2c07b00f22e125c5cfdb0c9505ee03b8075039605ea5c3c79f0c952e1628385b2970310a42524b7f85163f025bdc07d01ae02f25bcc01503fd1b4626484b4839f0cbc1d98eb2810f073c36880868d4700e402c80c316ee1a8c359869896ef05dc0434b678c4608125b2c5170b752c6601b839306ee2c0e0e28068932306e407981608f6b0374372c0451d251b56063803b01151a9e0b0816501f212ba002c69b1f2a001219cc51f0d4d0cde24a84e483db0ce419b861e8003375c0f687b50182033468581ed0f6a0334064800d1b76000411086d51ad21b946be47b59abe07b46dd80011bee325405f8b791ae6034470e469f850a037c18c82b083db375c6dd800103da37dc6af8285001a09ec0f1869f034606945818d7319fa037c18c82b1048e1ed44c84b03981e364c58c8d728dab369c6218b188d3f09ec0f1807900b61a7c1108cfd1b26388c01986d50152037c6b98e1d02de2b544c88e05048e014429d8203005a059c20183ff1c4a38442ad86e7876a0e0a36ac28500f22c0c355809f0dce1b5411a824705620c3418c8d7302de073a581c5e91c3a100c7124aed88021cca34fc285001a1a7c18a8c0f1b263a1c7cb469f81b209ec0f1807900b608847f582b11b52091c2f482351b4e1a7c6d54ad580660e945b246e380661b8a372cf9704c6134458146e382de0222367c173011107b66dd80011bee357c0f680dd192907b60f68c948d3f3e54201900c83db0a145b380850d3e1b8c0df8aed0262065c0f681a51ae507b613d805f03c601e402d8d93008635cc37286cf039e0c34158824703da08d43f68f95017a0fec80646e580f21b7c399823507f6091c05e80250fda054c10146e38d3e2bb437181c31a7a364c3778d730dca387c27a8e208dcb09ec03c83bb1c423844205867e8dc71a7c5bd8aed00be2ddc69e8013004a0a1413d81e31b2635cc0ff8247046a1b8c3728f730daa2b525bbcb7b050a09ec0f1807900b602f41fd8733201a1b3c7ca8235048e2dfc1588f671a612da6288853c95db05bc6b9469f86320a1413d81e302760ac412382350dce1a7c5768d2296cf2de45b38cfd037e017c142827b03c601e402d807d017a0fec6b981a516ee1aac04f816b0dce1b540e7901b04692d9e67e8b7b16ce34f403e805f050a09ec03c8b7f038638845b4867e96ff09ec03c805b017a0fec7c38f7311720b4c5c08d7296cf2dec142827b03c6016c0b58b6716ee091c0e182350dc6)) (q (ReplayFast.packedGroup 6 0x3dc6287856c9bcf019402f8c93043a379a7b6c011003e08127a8c593040931563348f508d2b1a54397839918a907e630c861d03f11cde1fe83d5068a1c9439b4f5988320e0a7abc0a9014e179a355c059035e1aaa79dc33d0c3d03d607a812c9d070354038429b80ba153403d85a903c60a6c374c2350dd21c4c2ec429b85363dec2ec4ddb97a21932245c48b0e0935ce2fe82ce9a9b0d0c449c5070a5521462fb85f91ecd212e260884a8e6314440a987310b7520fe1f283f687e3143c1f848238976135c24f435f85f20264136434d869a0d7c01748218b920a6412a48179b6236ec2d48dc485e73d24179480581fa0b3a3fdc7951da20b2a3e8c07d00fe07640cb42f385e61f4442a88170ff63df47bf8fdb098212ec41c8f6110851fde6ed8d01049237ba3f1c53b07e51f461798817002600943fb87d10ca6163c42685930406082c6bf47d1815e02b431e87d10f9e138c41f884d09b221442f385cd1c691f3e041808111250bce17987b3810601f426683f487e3163429e42f38f9e0fc444c84c110261ecc05680ab010601f40098081004a01fc1fa84c909a222fc3f9815505e623640a98203061635323f0c2bd1d490fc641188210fc60fc47b088050fc10fc63f187e110421f8c1f88805815e02ac03f889f09ca2012410c08300fe134c410888d899212ca410c7e3104120a60aa8d529047134417b86211ee219b2410c4d7113d207e041807f099612ca40dc63d0ca51f8e05780ad01561f8c272830b09b237f2402c1551ac51fde05687ed804a084a3f1cf6107e31f4432986550992020c03e87e3077e0fc23f1c08300fa009c009859306d20fda3e8c0af0156020c03f860f09d612da3d9c08300fe1fdc41187e310423d8440d84c10f661d2440f87ed116e134c25984cb020a1f423f6c82309821ecc3a4807d00fe11dc2138805038e110407e81970fa205b441447e380fa01fc3f187d105ee22343f648059ae613fa3f6c7e30fa20bdc25d87f7104601f403f881b103e13440cf80fd1a1a22da3f1c15509761fdc411881f1d063ff2179c2bd0b8e0bca3edc7930e9210fa3e7c7cf00fa01fc40287db0fc60bdc44647e38f9e20143ed8f610fc612ec3f68f78915b1bfc7e147ed810602042e385c90fda054c3f347db9eb21f6a451c4d107e91f6e451862f0fb612147ba864a914701f403f88230fa20bdc4518f3b103613043d9874903b206740cb84cb01fa3db2451c2f700fa01fc446c4cf1ead20163e784c3100a2234411881b0f5a3d843aa882102aa3ff440f488d900a130c3e7888d0b921da43ce88a31cd611fc44348a38f9e2014261888d0b921da43ce86610e220af47b082ef02aa39ac23f889e912718342e0488d8c5e130c0418081111a1da43ce864b08fe224c45681531145224e15e84c31d492236041807d0102171c4468153112613341b083f6911b02bc055807f111a3d8445a84e902aa135c6b14805900a1f3a7cac5cb0ce1309e3b48c269f27176c2f64805898612144028749020a11042fb864b1a273adc3ce4d0f86ae14f2404c7690f3a1932402c7a50f6639ac41147ff9a26343c0b78cc88f9f1fdc4048b43057a18bc3e784cd0ffd1f3e3e78f9308f620127c9c1051f230b347c0c6ff0f4e192a404c7f70c5e0bdc7c087ff09821214325879d0e86076403e807f033a065c26580fd1ede20227c6c52d1f171dc437d4f4985ea3d227c1c2b505993e0603e807f099e044c0cf4f7f9cd611fc41f4f7d810602042e385c910a2054c4244f7b8ebe1aaa462c57d0b0623125cccb990cc13de67548fc29eef188c3364f758f3a1bdc7e14d8999ce09246c442f384620bca7b9c5070a593dc605680ab0616301a7b7c42908813db6220842910413d86041807f098e3d827acc4d11eb13d9e2208f65859a3d8e37f874a9ec310b425a4f5985ee01f403f8f5783b206727a9c013004a07fa59ac0ab004604b22aac5550c3d0bce59a82f29ea32d9c1374f4d84de3d2e009802504092f065e085ae9e9301f4040900485b318bc16c482980fa01fc6a38cd302ee343a16cc2d90c961a2e34587a69047020c04085c70b92208c4144f4789ae12827a0c03300d240043c4482382a6208a79ec1d906393cee242881a9dfb18bc15e8efc9e731e143e04f379a1a10fa791c66b06453c4e14481ef04293c061418e949d7b17d42fd846e9d6f1bdc1684eb18b8e17347914ea58b8e08c43d68fa705d93a7e0fa81f70c3d3a560f382148dcf0cbc37343798a9a0de2749c2231b853a3631886709cff037c73ec1b50179396e06f8e25836e02f2711ce09074a389a6f4c419070d375e140825703d208f26d5cd01007234a23ddc7bb0f3536a673c86489b4f141c2984b0396060dd216ecfd109410b5616a85f905b9364e14282b09afb40ec2114d738ece1eca69ec081051602f2698c28f04251abe1d4843d00d21abc0844d2d81ee3c72685c67d0d211a1e02c8686988f0aa417a809304d9311605d80a9042a005c03840f3837203cc0964bbd88222ef2610ced10e312f7e7358e710ce5234e26880990341233e3b888c38a0a14b245bc42708ee1102425c4271095229e26c88919f8a13fc43ac7670f89212e23b8fc508821d143e048258c7e164c329480f81da05823f4c8750fd2209445347e98d9601dc03a880f0fd220940be80fd0eb601ec42584a31122) (ReplayFast.packedGroup 6 0x321413b80d30e8d15be65a856e883f32d402f811f192e139c0308c6f01c62c8c20f4cb5823e0e7c1cc80651a1638ac65a8d94998738d471085a91bb12c8e0d7846b0241047e0328ff5023e3d44709411f9fea019408f8e19075e384a08fccd709ce01840328d3b01c640046618e17035e401405980b101460c640ef816b20262c8c08f50139fea01941c584e7006a018469d80e30d6a3d0c084843915b23642802c0651be9330e0328e1309a6330a801c4c907e9400627380fd00c2017c0a14fff80ca004400f8b67175d3fd602f806519253f960bb80c30111031601c80c30189393629e86bd8c32115a354c3611fd9139e7f286bd00ca017c7268c928043134c05a80b100c2017c010801d0cba1aa461f8f1f08d6139c44d4fe989a2115a7f2cfe9074a3f927f4c0650d7a3fa47014fed8a1e14f27f4c3991fcb1af40328d0a9f931c741874fc78f4e1932400c2311ccd1af635e806500be20042278c651a420e64692480180be0e2c7e48801192e0e7c7158ad91b2920064008fc900be1af41cc8fc69f931af440080651a42384c09e84f71ae13f1e632813d09ee31da7c0c62d0c953dbe3248f359e1e0b3235ec0650d7a3cd41ce8f6d8732389a79ace151e070eb47094e5d873a0e641cf8e5c9dab17241688ebd9f1614ca72ac7bb1fad1af6032805f192632641ca8c9680cf019c35e4e53897a3dba727cf810e293936648838d192d39261cc8e4c997332e472483a51c9d379e3ce86f71f050ec61d883ad075e395a1d8ce4f0762394a6e7c79d0e8611126cfc6fb0dba08a26a6c5070b8a14b2400c8010add3526287853e9a571fbc0e588628adf017c6618c9682cf01dc0b3456b8ade18342b5480199863494695813d1986389c08e88009a57018402f814b07160474249844f00ca330c685ce1319c30e4c7034ad98042004456c4cc380ca107c02f8c931ea20ebc6614cd780ca018c6f38db89987019470c8d91196b14ec7b64c9f8a76098c10140c582ee0312644cc891a9205cc6704c8982ee05b466b4c418bfe17e42374b6387da2d8a445c4cd188121c6314866e90330f942dd4801891211f4457441f883e222a3e4cba907a91e4e19683d4883f0e2c08e841f09260e543c9441f872a107c3c9cfcd1985193e27486e0889b3ebc3ce441f871a0e64312841f084202c4051806300c2017c02a801d002217446428c6f1922113c2268c650f261f24327866d05ea0bdc04d816118be31cc01c8173011206ac7c747c98842017c0308c6f18ca038c2e886250872050c74c816b05d2317c01c80c581120314084479380be01d403d8c5f07d232523a3c7cb0d0d193e13f8277193e17a4646411d9f92322479a811d091e0e2c032805f004200443278fe51925193e1c5805f004200441cc838d1a5514ae7a88c9286e31db43a7411d991214ac4008f350b3221ac31d848f10ce109c23a88190f923f24032806300c2017c02a80210022163c2c9874710e20da410585051b72321469b8db706e2033408e8793006e0afc68580688a573cd42cc806119123cd4327806305ce0acc295847510ae123c433886b10321bf438d806100be0b343eb831098d3019402f8c93072e3272467c7430ec6230626084fe911f0ac42f947fb8b8e1fea445cfcd1b9d2066260806100be1d24406c767116e13fc3ebc0fd038e050a295cc89091e32247e4852b0ca618f47e68dcf0e8e1f5c7e34801892220623ebc0631caa37023a3c49110e514ae2c9858f0a551d062e485328a5732243eb80fd092211d429588711182228476a888a8a571f5c644813d01fa12442b984750a56219c43588730982319c21384410ffa1d1c2e488ce8a571f5c644813d01fa3f24248802100220da42b9806500be007c295888f11060db463382031b3e0e9463f452b991211d42608343088a1d1c3a087710e9a319c40685050a56172440088cd884e3c2a406c8a5101a17244664c6785ea0aac19148cd991211d42138f0b06863f2405a80b100be14ac6a68ebd119a0e6476484e519691f5e64484910fae3f24010801118d23fa46334ed58982109c7858ed5116d31a63eb8c8908ea018402f88670286130443581c71e051f5e6448c6900be01840a181d909223f240328fcd1c2e0e643eb88669fcb0e641d2859306d2380a634cc890922018402f8c6910ce050c0ec87d698d3017c010801118d234ae7f48c9098d33f24032805f071a324a633c06518ce0e641d28d2a98cf019402f8c69071a319a7bec4bb0d193d461cc83a51c0539562a58e329b9f019402f8cc71cb20ebc65d4cc787320e5c6634cc380ca017c66183991ca932267e68c8900c6017c008801f1986373c1108daf1ea2397a644cf0700ca017c7f28c88968b0ad45a24c8999123f24032805f1efa0e541d68fcd19753fa62c9836896330c9c58c4c8980ca017c6448fe58b320f3a644cfc9191201940318db900c6018443584631a6d3226032806300be0e541d68c889fc73e2c1654fdf85ee3b927bec8190ca23df27eac72306893f461848dcc9f9b02d405884ea9dcb19747724fc9816202d42758e289e6b02c405a84eb1f823cd46fe47d7820a1f5a7e3c0651c2d3f0631f86529f630ad47da8efe9f5f1bdc1654fad9dfe3ea61878fa38e3a1f1a7cdc2f9013209c2469c2f911a53e667b187149eff08746c34f7d841621ca7bdc2b50595)))) (q (q (q (ReplayFast.packedGroup 6 0x446602380d90135445e25d84c312853e4615a8f90a22b17fc411511388fe122453c51118976244a887c4cd221b044c22b4fe783963f9a880ced10ede0b3c8808530a21739e4323510981fa3e0a883c50f0b1214f2882c6f30ad5440e2e285c711c9437605d90dca2030d0407e8456a1ff10542f850fd86223e8c77f50519cd640d43cd84f120a143ee25d89d0a1f312ec4c350f78976130c49550f58d1219227d9c5cb1f6543ce2e487688a4b149474050f189060d0c21f50ef80a20da2876c5cd0c6219ba5f3c2b50f1e2f9a875c1d9033543a62cc8658a1cf035c04d50ada01642b2872c4150bd5438e2cc90e18922196286fc4d90cdd437605482b10be1436e1b6857b0902192c3d187790a9d10ee2d6877f0f023b443c2879708760b3286cc2b50c721a02821c50b0b9a410a5fdc5430a7e0d945fd50d789861da2805d00b0be5406680c85f28f0f1d9c3a987490c66109c26c8786a06f40dc3c450d589b221d2868c48521a1434e8528e6aa1a3130483350cf8b92433608282d1098a3aa2865c58f0ca542d608284c52169432623d89dca18f172c2f750c58b2217aa861c48517153cee19d8f3aa183164c2f54f318b1242c42b585f10f323cc219ec02d00320cf285fc50b0b9a16b2691cd230cc142f61589048867b0cf4198856ea177121485cc10520cd42de0e587bc952f11fc54b50b5890a419e4289066a167124c6df50b18a1e162429f45678b1e159a467c4d9119e1e22686cd0d088942be1e38045079d42b620a85e68f731ee43e350ab8b8a1a32854c5070b8a429e755852ca14b0ad422650a382aa2482787cf0f0c99428631984e10d19427e05c8308a13b097c1fc509b805630ca84cc4d9155d2f8e266836317c52e1e3148b86a12f0bd45975095814621f242bc0a310ad424e0e5903490f7028c43d5091891a1c12847c0290056091405d8c32a0d702dc05c906aa11b0a2c845c1bb060d42260a78b9497b312145ec864ca10f00a478e508586ae1faa841c1c70621420623f8a92a0ff11dc55c507d838e03f4469507b8c6a19c283cc1d1017941de07e814f033d2f66268879d0e862f62774cee916a53b767eb8edd16a541d638a90739e1e3f5a838c415051a41aa837c1f703d214fa836c2f505560c6a835c245005a30ca20fc41f0f8141a61ab83f0a0cf192c614c79d0dee1d0c6145065889a1932831c58b0a1e159a5f8c48317e241727f6c58b1fd9159e31e8566a0c3135c26c8a90a0bf11fc2448a6aa0bb10a44114edf8852208c3148edea0a704148294787887e11bc1c684fc87630ec43c35059885241645c0505b9cde3f1282ccee1087d415e26b8e54a0ab0144102505383963e0c6108312a0a339bc77f40d381a619ea827c5831cf53f9e1898fe70c9140ee213903a9c47388c64c504d8032081276fcedf0c91412e301866ca09310542f74c0d884e3032396c72d02953b16762864ca08f2e547748fc2a08b1eec325504386da153a820c5930a7d40fe28585cd0b69230626c84fe90eb3f1443a88c09d830d0c760503d8b3217ca81dc105181b18b4606503980a20fe279ac47b1e69379e6f38e6aa06f1d2c37f8f829e6b0ad40828f351cd540d65e88e6aa0670d94818c1fd0a810f2e2ca8357079540be0d880bca04f0d941fc50218ed240263ce8fd69fcb120c2428a8a9d07121423b88ae9cff18a473d4e35820a37662228f6305a1219e05188669b4f072c0bc4c5780e2050a624c483090a11dc53f4b8f9fe619c25bbcb7709e613ec5c74bdf8b8a2f7a614c4410bfe0b325efc50718512e660828b98971b0a342f74b77971a13dc62b429b84ea0a6a41fc63517bd1a5606686948e6f0ca439b440d899220fa1bcc40d06f12dce063808896db0a1473f4b6b80722dda251c4bb09452b560638ad48f4300cc3d04b6187fa38d25afc1bd1bb122de01c8fe48fd7134462447e58b8a369a3c4c4c1116d1ae6060878886f701dc32d865d00f62db475c8b6b00f22d848048b5f06f62dcc309860b204d193e32e902102c90086058805f00ca1ae432e80b50042193a3e6c03f1d051ca614487288f0701d403c87eb0f9a1e0c3f2502d80ee01e45ca502988360a3405e50278a9a15c43f44bc3882e073a5c2c1e704251e0e5c28bc30f0540962bc85c91185408e1418218a03f00a400a8204a03708641488b4895c7035c571501383ce085a72ec61b0ad9331630e82e68e5b1cb40a647af88361eba660c04d02311e66320850f0acd0ec61d887988f0f0ec4660878719890ec672e83b0a00b04144255001885a12c2407c1bd101d0546063840302a13fd628d802e9e5318a4794866e9c6b0ca41ea4e218ab63d6207cc0f9095a3c726ecc4131a7712ac2744d0b8a3a0f8c2dd4cd78506085265ac04b0135327e7c2837498df121423f888298d313440d04c5f899a115a56cc4bd085210fa3a3c66f1ce2192a38cc6890c991ad60d380cf0d0d15be0ff8540810f05dc061808689cf1c6420fc79f1fad047e369866c8147047c273806100be004400f8cb518de038c64b838d07fe31a4648856f035e11ac3a38c8d014600e462f8c9f18f5028e02f8cb50716139c0308c6f01c6325c08f83ff071a32442b781af08d61d1c646841f0d6a3d0c8008c6901462b6463d40a380be018463780e30162028c21c810902d6077c18c8c8e8e8f017c0308c6f00c6) (ReplayFast.packedGroup 6 0x63433642e98c6646c2142c28f0429070662489fd217a132c32e809900ce441c31181c1012215bc1ee82e9056219b405b828503162b948dd84a90ffb124c6bc42e9809207fc265865d0f9a1ff424982e90bde219e14985e685d30ba46bc47fd83ce124c7848ca68adf132c1f741c180ce441c04c89fd0ffa42f42b7807d0c46150430c8515012a37b41ee802f0c32132c0ae84b10c3613ac0e0810b01f51ff643387fc9bdb132c32e8ded0969477e20b838293fb42f404c80670a2215041f28dca8af727f42bd89f2a17b477c2b7809900ce024485e4f319e62263a616c635185942f626883ef186602ec85e51e3838613a405d8306a3c33cec1f751df8132019c88385110a8214f46e583d30ae640442de85cb23b93bae7758fc2a3bb39d48e587bf0dee1d5c1658fc30bfe37c64118a2a9843453c6108fc29b97144460085c103d23c6a2b7c09900ce15ba653cdcb1be2087465351c789ae26ea3d8cf7b0f6230b27e4c3031bf53dfe0ad84b0939b270c24289cc9e632864556888f84623ba2033c09900ce1624858804b03fe0244447802d0176178c7598f309d63183c89c4cc38e8e2fbc7ba91c684ef19045c6861e80cf019c12382770be6402c803497789b2288a43dcc7b1efe35fa13bc36104ed093e14c824e90e71224500474b9e6e10fc2e3874b115a28d213bc4930a7609da433c867014621cc43d84c11d6109de6248d9680cf026413b80d905620a1c03385ea85070e5c1d78c9280cf1f3404c827701b20fa4158828300ce0a040a98287017602dc26882950c4615cc336818b07d2134427584b312ee269c4ce84d7198525de7eb8e750f4e3f244bb427784ee17ca8edc9850afe269278dc5c10bbe08f270fc5110b82403c29f427787d209da6f6c18b0cd92e3616291da95c73c6c336427784ee17ba4bcc1c1029525de4bb897884ef026413b853b0a6a188c611804b09a237b405d80b9060e301c336819315c61f345c64ded809613443e685e70526301c336819315c62e36249814c8e73049c0a246e7971a090213bc53b0a6a026403e8c010b8217742ef86e7047a007c6118091017a3c4c3e681a30926312464c8e1f1bda38546df8e2700ae032c03d840504ee1ce28edc2c7005d476614882149e373c6c6034e738c5239ca3a3c6290e8d475e3398ff305e1475627184eb23a7056c0e8819a906b20d423b883a9bdf32746f7821d1b8547460cb81450372049c78e51cf8342067c0e88f1c9b9f192c6e79156a39b134c20f51cb8cea3a3426b8ac6a39302644514b8f971e0bc28e3ca0509c2280a8a8d15113b1471626b8a6081e3283c2708a1081df03bc078861ea347124432b50798c52468a0ebc1d720f146de0da8306991b46dc6d982211919470e26883f69dd33ba47e151bf8c4646fa8e0d17f20f546fe17c8e878cb63a1a8dec20b1d8546ee27584b0a0e741cc7e14edf93f23b7c4fa408f811e06728dcc435096146de10f82231909107e20f8870a36b023c13651b3885212f48b24ebd9d7a0b2a3fec0a30ff946c63188abca35f029c0528308a35b141c2d64381882a0e028d5c2991f9146a61428308a34f19042b451a58852109c5285165a2ca1eb28bdd17b04a9468e319863513c546867d1867085bb18cc270842b05ba19ba8cfc485210146767678322a25b44b42964ff58a323fd28cdc35507dd46661a78456894317fc25051938b92464a8cbc5070b8a413a33dc0d10cf546563149044970f3f145c387c08fcb3f8c3f251938f2a46063b78ed105a20b2c07e85fd2302115a73cc5c51cf1414625d90fb20a2291a8c8c2b50c6a1e128c7c6eb0e2d46362e485c5134d2f9e3178be69ee717242e2898c9cf3191c73c8f72a317459437a51898c6610ac27082dd0ce5461e04a8c688703020c1c050cb8c7a432a8c2c5f71ced460e2688b2ea3030d0429847b98f723f1287dc4c121f543e626090f88693135c1a4517f9dd63dea8bec113091e114a89fc4d7227d25de2e689768b5f141c2d7517b8de21dd28bcc4c109762a6a8bbc4c1097629b28bacf7b1f163dca8b9cfe31ee545c661082cca2df082c2a8516d86aa450a79dc4151e7630ca8b5c5730a5945a67688f7aa2cf14f402881fe9ce739cc3254bf78f7e2fda8b2c7550941458e3ac874515b12fde31984d917ed0d361a6853ca2c318c453d515f805200b421b4fad85323eb28aec0a909d5456e3b487bf0cdd45661488212a28f07a48a34ec79d8e192a7a3c4291e8d455e2be858714e14556317862b13a9454e28a81fea04f134404a9026a2a3120c4e6514f85320c3a82fc7cd028539061ee83ee9893312482f8e40a0b312f482c514d89762a828a5ceb30ad5390654c847d14e915be01680190a2615ba71ec1b5033535e66bc8e3d09ee39028a4c07f00fa067a8a3c281047d45162478658a287133c089848d08b1450621285ff100944fe26c8a50a27b18b42408b8aa2770acc1654fa99f5219c224bc49721d944e62b68569226f10647594f2989b211fc7944805900a115a89acea703fd44ce38b8312919f11dc4674a9f898212ec54f51318dee1d3a897cfd71cf61e742fe8faea25b17e47f1512b808e026a894cd130c99449e7c588c29b4f130c6d351258b92348a891c9470b9223a284cc4d7213144862b99019a03217aa88fc63f091e195288eced11ae5446e320851b0c3d)) (q (ReplayFast.packedGroup 6 0x3afa8a8c641139a186c17546bd8d7a1502899c69300d10fc61ad83f0a21b31bc23b8894a1ff3a7c12250f78aca476234ac3ff0d2943ae04c91c2a1bb17148d650bd899e45f22d7c5c50b5d4226266919aa0e3130487b4c038b6e41c2449c5c511252dae0618b6a9607131c601468580b21a1233fc0770cfd1e461d2803700d1000e34a83991d5e1e4400580031605421e0218f04849b421c1268eb72265421e3ca90839da20b42154c2a9054602f283ac1050e293b4e7698714a0df0a1c72d5059a2e20c42828c1cb098613fa3ddc7bb0c9909be138826f054609127dbc4d71dfd3cc62de87290ae13cae03e808307ed3aa603f80830969387e15b86f89bb3144c1a9853c948328fc2e68a409ba73d7c34842e98c520ba26c9c1c3060d2736320856c823f27348a8406780ce047c26782809b17362413641a38a2a07ec29f4185a0de091208fc18505f2019c0d190b10b1207ec08f826d0be236262ed85e304890f9e0d88f1c8347019c26883f9030a019c17c811f04da068c29d91c90be243fc2db83e6823f061403381a30c461bbc26882f90926312408f41a389a20be431182711b120ab41b280710345362613782710a820a9428a8511048936161378271054a09126bcd16320b933a61188bb096df177c7a285ee95c708c4128418589a2019c1408c490309269e5b785f28e330adc1774689845642222bdc353085e115a21dc361220d10c62ed85bc867b105486e4185830a1344033828186c20fe20c2c185050210c403386230e320cf488390b10a1e0d041b2835115c607fc79881e708761a2432e8eb12236124c7e4443b92da25ec15b8f9d098237642bd86f8867b0614140843109a2019c4d3833d08751c6626880670e320fe221dcf310876130467485c70f5a1e543bd8ed1217e3f0c5194ce9984228d24d3c96d134a269c5f8c6310b9a1d2e77586708e3316240c2828108620d0438c8f310e9629a44ff85c71f861304754474b89821d2c2ff8ae585961bdc3fec717229d10ee5348a6713fe171c15b86310a16173421d471992da263c4d289a709820adc318850b0fb6109c4ca46899e6213043a5842915c90a060c284310a220a046f8853f0a7a0f4c1f28051201e16f42ed85cb0d12387c8e289ff1dd619d2344d1db23b915ee0a780fd0e310a06268806707ea15ec28881850862019c1e9808307ca0f7c14087fd0bde177c2db8ce9032e03f45f884930d112fc64c7899d130a13045f84ce9a12a075a3fec6831e8a364c2748edb0ff90a061f283d30a2215041a0814f050217a42ef85b7211633a46bc82991b12374a6bcca4f20b22982674c98f20b22672140c3e50a2216f42f782810d06421c11e4ca79eae17c20e0c08303812f5e2e58e7290af134c72a46898d12362a38cc1c7032d1a2667482491b0915ee29d83f8867b0f4c1fa41f9898225c20c2c1850be615cc0c285ef0b963caa0c2c1f9030a10c43448b6f0bd506160c282950ae61c620c2c18503f342c4883836503fe079c2c486ef03f2124c6df8221193107e62498e30830b329c033900308622fbc3ce86f7194e1a2442b8f931ad2364c34184d100ce020c19e8d790af637fc06f8bd70cba188c1fc90270cda14ec0c284eb1f6e12c40fc802e8af73f0c2bd4d79886235a46c98683092613ac6bc4fb782ba46e27c9c2810481329e2188d690d1213440338ca707e9373e27584b29ad302ec6b44689886214447a28edb1b9e0a543448bee9e8b0a0414385bc9b9f3b7c6e783e5180217a46f84edf8a2242c42ed8dd70b79373e2188edf1b9e13048284edf8a223b7c29f8df10dde375c2498bbd0b7a330e1d885cb19853b7e268843100ce15cc2f48c0107f20f4c3da8edf092641d407e91d09b9f10c45f7879d0e1218a4288868300ce3d1429f853d0dc2375c1a08f1d0b7a065c2e580fd1b9e39d27a2c5110ae617a42de8c0104560f4c5a98ede9c3f472c8d587c69be3144429f8e1f1bdb014429e4dd58b123e4a341c0b70d05364e59c8d9296df3d5c5b74d6981520ac2653c33d18652dce01d8b7296f307a41214ae38c3607ac8b3487383763c72370c02916f110c617b80670c46134433681d9033a06847db8c0683830cc4017419b890a21ca0cac2ab04e1019e033819509a20bdc3e686230d5a19b20cac06705ee1f34311819b032a068e2e8866c8337019c268804905ee188c336819b013207fa0cdc2f721d600a47a28c0680cf070403381a30336133c3118d690a81066e04c90110092068c0e084cf00ce441c31181ff0052145457184310dc216f40cd46e18f9a060c0c38f1d0372050a0cdc067038201240ff8431099e068c28a853d0f9a329c8f1819b0c462b9426b86e10cd9066e2b98fd70f4e1c7472a84cf0226066c841913e994f329c21884e3053637f2653c4310ae63f5c3d3871d099e138c089819b038e37f4188913e8863133c216910c834707042678067220e188c3328193031e0be422b8459084a183c30c861d085a10bc21884750a8214f4808857303461cc42de83d30b963cac8e587bf0dee1d5c7e18df08537135c26c8ab483470e148f081a316720a6c1f74ae5933a27f6515888f15910a6e61985ef01760ac20d1c04903fe079c80884e30f9a050c171812d016e02e40d18feb1866378c7008db51baa37f46fa8df7081e0a6a4e6c48913991be637c82ca8adf) (ReplayFast.packedGroup 6 0x188c3128ac496ef02e475048af82360522441cd7b0bd5101e441857308ea03f433386230cd2188424288b3157222bc082857912762af4612900b0bd617cc2f091d5080e2ddc8e9829b189d220e310862511062a62203c6670cd2101a612d00b0bd617840eb48838c4618942c18a928fbb06dc77b81b703be3aa4312862118920e2c3ee80bd07f6106c209888309c61254612832d0f920402754c6670c0e02bc75484e491070c642f747dd8c4a220c08287dca00319041754fcd8c7245ba7a7c87d204617b277cc4c51dcd368631282f91df10cee19d84a91865203e368880f095d3206640839d1b413ce6266836108a135ee20d906e8d1718bc2be8d7b0d163f5a76cc6290b9244ba76bc6250cba131c336487189ae21c2741c66b04d934ae75f84271dad10c628b843099a73a0c6958cd29d33176c5b24e8382ee334a727cdf50a9636d26e9c6391af7082c8be4d479b36361c10f8d7e9a67135c7378755230a19ba68ac4cd08b1337e26287689997337c6654839820a20e2688c01900e1337e68a816f1a21334e66f816d19a534ae0b98d4699a3010c89a47ed8fda02f2090c0e7024131e617b819c890312043168587089a191a638c49502c531be196840506ed31b6019806897cf06f40b04bcb80f201dc66847278e4e1a825c3c0430a7a081245dc4d7123d0a26287858b0a7d07be0f7828904252296551848515990cd6208833506f92286207840309f9226e02c805b05b522561f286d090fb0a4410c4875a25e17d4896486b820a1314833486389aa31e242dc3fd084520ee10781fe906b3ce4339481d8cba476a3ebc65b165d1f2e26683f88f63145c2b44705a09217742dd46af83aa0bfc19046878ef21f0a26ec5cb17410de60ec8320862f141c3b8852c84830bd481541f78c6a1ec20e6c1b51e9d051601a80e502da03240ac8dd300d1041e28b837c820310141968374816b090411e81f70b7502ce01a86ae81630c5c33640a38a2216f2031d0450e2d0156263900080431c547b1878880230084059801108ea2e1a00ed05b0f350046059802108ea004407e86291c9e20ea008c0210166004423a885b17de1e9c38e80a310d61f2c032806300c2017c02a848d110613048338101020e465426f84dd062239cc18781cd04f21a1c7c38f850d2601a4636837918e100460088021016611d48ca80a310d602d405884eb113618a423a848d110613040a2801d00ca018c03084250c3218742b682e7114a20743258be70f3a14143a18bcb11410516314806100be15cc323879d0e860074212844123c61f740ec8142803b47a4058806100be00740a181d902c102ce0598145115d02ce01087d70166047407e884b0e0902ce01080b323751f5e010847500c2017c0a181c7028a46ec43a87058fae22520a2c021023a02ce24891d0804302cc3828bef0f3639bc7e280b30e0a00848ca889b18d6220c26080a310d62fbc3d3871d00c2017c0a281c720ce478c3ee81d90622216a382c0b30146019402f847f18de20d443540b381661c1426c8477023a225484a806500be20d61aa83c88e0b028c008886b1db222ba059c021002202cc45780a31db221aa059c06100be136408e8145038e435444a8c6b117612ec448402181fa008405984d9023a443426c919510962252059c02101fa004444180b321a219548dd40b3898204747419067115d0086010889b023a02cc45780a310d6019402f8e550ae60f3a059c021113602d405884eb00ca01846a08e2f08c6385a010c0b5016213ac21684c7096202c400e8bcf02c100463078705002242f4382811d1136183c7e68011099612c40a7863f237202cc27a80210c8a218c41a87ef95ae1c2438b831080230084059847500c2017c74c81450e0a047444d8fcd0c1e02c400e80110232131c0b084b08e0b02cc38280b30042183c43e87ef1a5521f601080b310fa3a6445780b50162019403091bb09d634cc2318d7a90fb02cc30787ef915e11d45e7910c8faf123484a40b3804247bc05991c50fde047484a848d238a02cc08e91ef00c2017c44a90d50fae212a3f7c11d10c6183c43e889523c21f143b39051179e1fba8e2d1ef0166047445740b3804247bc05980b109b222bc31f8309014647142488dfa90c7218c08e84d910b547be8f7889b232947be8ca91ef0972131c26591f12176136444151f189b21f728f7d1950c1e134c258814f0c4e192c3ce870909b21c6441d51ed8e2a05b45ca51eb8b7a08ac5ca480d87a616ea010c0210e0a20325e7c4cf179d41163848718804300844068627208947a626484b0a3cf05547fe470588fe1c128f2c1051f051c16051886b0c1e1c128f1c10501fa220c2468c6a8e0b11d43828c6ea3bb109c237509188fe2e1a43ec4270982019402f91e10f7e1f143a18787087e21f41a083c8901b42448ee91bb115e225488686270ce61304030805f0f7e1f143a1880ca3c3189c33951dd823a00867e68020a3b7132c59740219136180c30784c90041226e26c84d71135474605191c4a123424408e8fcd09b2180c30784d71136131c010c0210961471626c886aa123028c43e860f2121470e1ad8c4aa37713644574021804202c400e866d05ee05828dcc4d9103946c62628444a35b0adc340519b8dee0adc3408769097245028bec2bd05ad45c615585f2a2cf0aac2f651638e86))) (q (q (ReplayFast.packedGroup 6 0x9ae0228070823b12d43078652820f005c0168368804b474408e40018002009408385870f6600042c38107004a139413582b71f861bd47d382f30dda055417742f38c8a008c033426b804621da083c57d000100960008583002602040128205020e10c4463826b1e92202c25b884884d721744248013004a0814272807d0102308440582f304d61f9c14a81550e0d1ece41990691099139627287b28f93136423747b380021ecc45a80230b0e21ba3d9c58300011bb683487d88db7109c23d84408b4b041477c456b899a0d8479542f380fa020457a4107918a00063d980008047020c03e835707e500060008023015e009c083881e80470bcc01184e5899202ae05780ab010601fc6e7402391b202bc05588bf09d2226426b808300fe13943f9802310aa05546b285a52365008e3f9807d0046004c040807f1aae33dc0b981191a351396041807d11450bce00080af004e0df400080af010601f432881cf07e50a5e25d90a08447130c85b401b856e4162000c0010446006c31f91e0814302bc0558f6109c9006e05580af09d6020c03f888d052e006c05580af014202b43f6822105e601fc1848d51166a0a5c05680ab0612088400d80af01421fb40418dc91a72371c24d846b113d0bce05680ab1fa10a5e2b98fc105e5088e42a829711b20004111856b1e92204c180c5c715c61bb47688fc2852f020485e88cb0af210c446a416f81823d02000c0ad004a15cc000829702de0c0410a882511aa15fc4408d4700fa004c040802503fe09b417c91c486030a5c2b98fc110aa0a54180856b90ca13b659f8fc28603000485e88d91e92215440982310026020401281ff1b0508967de8fc282df000414b85730a1e27340b782950412478c11286db0dee3f0c42a416f89da190403e80810ae642c47a98f4904da0be432980ad01560c1c03e885510ca1fcc15b8f9d18c205bc37c429780020a5c18084ed8142004c834807086030bcc05680ab0602323a14bc001217a02bc89042038dee3dea002cc891995000600080050406232c2bc88d5105602bc05680ab00360284041808100fe15cc3f6856b0b9610c446c86350b8a141c185885520f60af43df8df71bea35643b682970f9214c2166c6111cb9080e05080130ae601c477a84910f9e47542f54005800215cc002863f0142004c8d18070800b232c0098081004a15cc2bc88d50862236400282cd10ca3d2442a8203102612de1188d82859b02b4055830d060d001646c88cb00fa020442a800510ca3d2c166826b10260a641188d80859b219405680a100fa009414a82b11b0a0b3417c87f2859b215446c85c500fa339c7ce81751d21001603f808110aa004c465807d004a3d2410188130b920adc2f9829504622b8c6a58ce30dda3b4416780fd02e61f443f94001800212dc2b980051f822352002c0010ae615e47e088ca800312dc8ed8c7d0a96000400288d1015a02ac18584ec800b020c04085be8003209c31a80ad004a086c02e80af0156020c03e8073010201fc2e585e70b3a0004202830b05e6218483d82cd18c231d464587c702de0694061827b0e3a40348a7800498fb02b4012821b01560c2c643481f810602042e044ed815a02bc040859d0bce13b464585a9195913b60418ca2896f02b40558c7d096e190418544b78ae6194c25b84ed117e135c64d44b7810601fc2b98f6123de12dc40f860f0ca622cc44c90050fe51f26196840507221f241bb51f1889e0da28f7c0af015613aa8f1c63d23c315cc3294c7d802600941028c7c89db02bc05584eca3b7004c012820518fd475605780ad0ca2179a6cfcd9f059d471633583570b2a0fe42a191bb9f2e17ca689cd131fad0b26016802b059146e626683610d7945d62e291749203130c2608900a34300ac21991858da22f9c257510b8986243a449d10b112545f62608932a2df197c89ac58310e944be26184c1125944b689684bf097a2402896c905098a2842888c09905563a3c7ae831aa21b12ec2618904a1ab130c88850bd8102020c0a9503186ce40c2815c51503f6308a166d1a1062103fe15d80ff0599018e03183109d53188c85e4e9b852616f261ec399175d2fe62698bfe8fbb0f7c2dd4407873230f2030cea9080e11d407e86670c4601848158149183a036c1e183bd1826302c2798ba307f2306410080990fb92fb63b688879f5e17f4297412389563a6a06bc66707f1032e06680cb17f102ce071812280c31884312806107163122030cea90166077409a8ae10366018423a86230c4a304c5f68341087a13cc60c902b0792105c44380bd1746035c100502b8c4218946244bed9d5204d457080351826033403486970e7e101c81540d78cd20a8c18d8bed051e08745e340b38c4a1884624838b1d5204d457080350366101c3118c13019a01a434886970d361cfc815843d15322a4c05981df10ea035c2e486d5161940ae60986250c4231241c5902b20cf302c7eac3ff084502ce0b58ea9026a2b8401a80b300d2002c7ea8690a08b18bc7cfcf9f1ef52d360288b4d06d13aa68339045090a3aa2822c0fd0c46234c82250bd84c6080284ac52f20df17f41655067880e18843128a9920e6283a822c201176e13ec5ba41c5838a0402337d0c70cdd40ae60e83b518113f9606687909d5318843128a99020a24ea750cfe514dd313e0228ac4984b) (ReplayFast.packedGroup 6 0x129a658c28d0b6e2e42657c60f198915966578565073a0e541c78cb0995f32e465783a9074232da657ce47075a32ba295c52b1c252be6306861b0c262be2673c117021e3fd2671c28f043130c6267811300ce1234618448b8916183c5c94cd38b2e0d5c29e860d2345332e2c485ea997f0db426c8d2a996717247559024995b13643464ca38556405c0ca4c8d8c7a418c7b88d4905222e12645c48d1869322617b8ed68f0f13043c34c8785ee3cf263ec1cb21f9115608a835d08a931d6319830f1f4619ca630c34b08a1315625f815522c931362828fcc987b1d7c2ec4c258b163f025dfc105236105e608284c502f12ece2968f8b0e292e9e26483e106a20fda2a8c50b0b9a15425c4c1a90f752e0e288806716eb0d5c6254883910617ca5aec4cd08a12d6e03c8faa96af013c8f842c98dc233020f6c2c903d92cfe5ab86fd0e921bd43808b3f12a20ad407e8b5b12fe123c3c4897c96b719448de898296af2cfc8848950967f18fc32a80fd091e25f4425897e81a7100c0694b3b85ca0b9c14781f2966b3bec16b4b3189862382593c2bd0f1d1c9e72a84ef89de13c46ed403b80760d1439380888f2f1e5c33087710dfe41bc2964b258a0617d47ca85bc9643213430c889496373dd45f74b178982430a58ac47f1f010c7e767831e96270ce42e0400387fe000a1a6c61b058e0b141a64b11856e3af2586c42d07ca203c22b423f8a222134376840d03d2012412f823e90fb157443e4b0786ae150a582c5750c563e82250cf110f7e1c243ab84a105dd2c061248d8295ff07b47594afd898a38d257dc3f9099230cc1f941b185ea3b5a0b1c0ed0362058a57cc1ed07092bd6016823d04860a3468548b5916a0b4228fc51f10992bb68bd852c8dab3ae436a843095c71db437b8d730a59236615b8fa091a3133459748cb8bbe2d5a463c36318bd23162ed90c4916b3e2c297489f809a010c0a44899898a247a440c0830826389243bc60f0c3a0b92222c4c5020a3e64222486f86aa3452432c5cb01451ac6358810890c3172c8b3485da0d2019a426c3e50b8108fe04d80a71d9208fa424c4c322f920ce260914c9057186c30682e2904f0a4c73e48139d9a0ac2405cf9709a23b347f547a1819e1e8218fc2f7063d1ffe0688aec8fcf0fcc75c84c907f11f661ef8b648427029c10947b187161bca253c4a702c507ce0f982148f4309e47c34561877a158462283868f230ffc1c68af88ddb14442a045d3865e174a091c41302451ba68f48c328dbf0e345ad46d58a2e16dc2b446a58ac208520dfc1bf02590cde19b8b608ab309f4374433b88260cea1dbc3b704d506de0db841709d515562ac85548ba70ed471045658aca39246594565871a0e4c65f44078ce218a48e5437d99a61ffa061c4cb1efd01f626883ee803f007c03e8ae0813b166c2f5407d813a2df41be809d16fa04d45a080c3165a017c030846308be302c60c81b700f90df60a08c1680fb105c03e40c3813a04ec5be409d803e2b8404e813f0fb102765968247013a2c3400f8ae118262dac350873f0186188431284fb182e124c1dd838b20cd05be20c90f70aca00b41be409d84c62e8a023c4071899007e36a809d0d4a05bc06686d5013a188c7a58047054a1b7c00f8b150f221a5c39f842307f610041ff8b211ffe396a00fc6d5013a05bc36f80cd0c461894028820503ce2c1400f8b250bd6100c5758423162e1cf42a68f850d26174c3c5401f8daa02743118051040a199c1fa801f1e96011c20a8b6d16211b7e0b78247019a3d020b7c16f013a1b54352416f8daa2c6c123816e839b073421146d584c6027602382a50139073639d8b5907ad02760e68ba6808f0a941558047019203045ba8feb15fd011e023809d07161b541318bab176e1c1c61e46d58716199c3528bb707320fd43798bae8d4b0e2c33386ed07f1027615282ab048e02745db8feb1e822c6a04ec0470fce189412386a50daa02745c18b150f4205ac0bb8cc116610276333824707ea02747a08afe813b188c028820503ce078400f862504ae1ec43f38247102633047a08b07160a2bec13d803500d21a3c34b86df0e7e08d427b842310161674590809d15fa3a8c24a81449027091c0b587a11619202e27b842316420fec0de807c8dab18945ba8bab16021e840b58177164e1afe02781188d4b011c1318bab07d2011c1318bab00961f9c3128bb301ae01a401a8b270132046206bc3fd1af9011e15282ab048e00dc35f80d704c62edc1d280690d261a5c39e804710b62eca023c263176e1f9c39f84f71776011c2118403177e1ebc5d34047892a12ac5ae81a50c4a01a40a2868f164e1a94023811902d613ec0ac8bb901ce04cc59d40d78682035a35fc03716ea2e247f583a515fe202c36a407d8c4619a41568b130d7e01f47a6480ba2661a723f9cd7d00d11fb620c837c8fcf188c80f8ba28fb3304c27d8c168fa3160c55e47cf88f629e23d9cfef08451ec6016801918a91c1e0258c248ddb199c311862500a20fd4198836889cb176c3d8437580160dd208ecd9b1afe088463d40f7991a37ba06cc4e9015602f2050c0f702c1009e215846e8027004c76484e2804b18cc8b040138bd6177480585f3004a004c05081bd017a03645af80268143138c26484e307ca0472013d00309d1004e0098027217a02841b444b781ba)) (q (ReplayFast.packedGroup 6 0x3be2559c011156532e60088cb89b8f00446e34ce78022339a253c011094d220e008888296270044589434d80220d32440c01111013f460088ff4863f004418f48cb8022232a413c011104d09de008827697c300445f040d9802203625bbc01116ed0aa600882a89af700446bd41d78022075a0e0c01103812e360088b8c9d9f00448ce4bfb80222fea5b6c01116d92dee0088b7a86df00441b74e6980223b3a05ec011017900be008802e915b0044734452d8a0a14b445687748fb71bcc2b846a78d4e12ca292c62d084e0af47e885250a4614a43ed4fd18c5a109c5d686470f3a1d0c59385271d7d3ef6187822b052a0d7a7d5d0f312c13e8617b91829e2b141415a90d91e293e6637a8fc29f2b066c5064f818a524192798c5171e61226625e88989eff0bdc3ebc4d10fad3dd619c861e9887131c621433980220ce2432c22b10c9361623f8a0282c313241f28bff09663a2c21a8160893b0d3c5ae43e7802202647cd82a5055a1344469819f093a47241ef83dd1b0a00a41f34f6f841e469a7b2c32706893d8e26480b0960b0adc5824f4d820a40da7a3cd671b3213dc6ca4f4198ee326c27b8c9698a7131c6294e35856a38d2292c5251e6d3cfe40c861917fd023e0ed808e95172a2c566858515192a2e2bf8579151507ae14581ea9e3f15cc8b84d899b12166a726c361099a393276bc5cb23813ac628285851d6139de28a81e70a7d2e1e26883f88ac30104038449d80fe40ba109c04303ce127403880a701523a54109856116662e1a6c5cbbf020a3d92109c04303ce127403880a71d2a084c377820503fe1f3473b8d8a8427010c24e8071014e3a540f382131dae010c24e8071014e3a540f3901c99b301d403d8cd89da705548c44cd79cd2115a24ec49d1da6079c5c381e719ad12762ca849c9e0b10ac5234efb8cba187c77cc435086600ba5c3c043040a143c5c34ab38c322aca66bccd723b217c276bc1e70f320812367c0390d9d3b4e0f3804306ae081274ec04304091276021849c9c4b165c712444b88963a7275eccc10d7e1502758c7710a5d3a8e0248204810302048144e9b83760282724c5051c913a4e7ba8646963b189458e4e719cd639c483d4213842601c2741c28b1d3539f620d85ee99e701e413a8f86996b01e403a8cf297531e4c5d4810095db172414c8aec987f06f42098f1f005630fa567c3f5196a0fba4d0d18d1342171c5674e799f8615e48934e77a162162413085f29cbb0f945b24e5b95fe15c2724c5790a5d12660a78062858f0b1c24c4e4785f2243415b893b0596391682d86f49afb172c6be486f891a21ba59acb35062139067b18e529c771c243ab82ef0bfe39da71ac62f1edd38961ab8b689bef036c1504def8c5615f43244de18afa248a250c4d709411d6e3ae875b0e221f147fb44e789ce0c4208cc02b003204620bcc155020a05e26eec15523161c52250c155097e12826edc877051e32ba6e7c8ed020a26aa6c1c0510a762baa607cf991ca52f463b39050956703ec7fa4a85898624324f8c61b1675231e15b8d589127130488542358b4208d23ddcbd117dd05e67698178848b041412246119216041450b45c381c603122d5c5b90c3d169e0b68310848b072c00d41f1829e303a0f5c6110c12185c30e90fe80cb186c24686f3226e09140f581f103ea170c032861b0c220e1489c8475216215cc2d385a98c5a007432345a78de63acc20b81810c5216ac323879b0f3a286c5578ab30b8a141c44983412335019624686f3226e0e147598417048a07d4162861b0c2207c489c81eb0b8611d424790b10b52360c4f891370de63acc20b82b306d601942d380af0f7516a624785730c36170c0c089e9159245d45614245891a1bcc1c28e990b52123424780651d6602bc6e382448f77060430e84bb05363b2c4638ab9171a373a122c6f31d66105c0c080bb015e44dc159861d06d6019476588c7171a09143dd89f1150a2ae425d829b1b9f41e48554a8588ea169e83c85a693e32afc4f884d51f61276e21584e108dd1eee23a85ab89ae46522d3c42b09aa11bc3a787570f1e39942d385ab1bc116a62468eb30de6105c0c08385226e123c23a85a914ee2a1c3168e99150a3b2c54085eb0ae639e22d4c48d0de63acc20b818100ca11d42479137015e371c4ed83851d3216a476587bb0b0237268488aae8b53060430e8dcf118e2b2405d8dc9048a38ec2d48ddc9b9f18744638dc91c89276e032848d1d6602bc3798417070a44dc4ed4dc9817202ec0578b8d0615371e0868115005d276e0c0848f091a11d430e8ecb16ca360c62f88c706822e346858c3709b2276c55a8aaf0c6a16044494d83899a113c1f745518c6215423c3c4790f0d05160d281449b0313048784d7d8c66437a1f0c3e1234135ce2c190729aa318646a84bc5898a2f126b2c21d1d251e4e202879288ab123422a4af98c0a2be236fc3ff0dbd31b6266919897a703046364199855606620c0c4c717a5058e0c08162979701d45e541b983723cfa02fc05f210d09be17a826e9ab317148b94b99898a2e626a8c4331d61352e2e391729a8f1724129419585ea065269ec4cb23a534e62648e409a5712f47a34d1b858a446a685c4d914ed331637983f483d3080410281e91d0532e60268f04824306ac0904cb7a2960e0a253c1bb1a7906260de80ed0312) (ReplayFast.packedGroup 6 0x3da10ac001171a220c4e687d10ae60b240d182150da6052a10ace97042a46dc17048838c4600042b9853f17f61864309860d114910de2b984370da71bbc2f944378c8a0034033880f06ca00041a88f1f0fa2124c16489cd0ae607fc73b86e10ac62e347938c490c461b4c0a684370c1e0ec44418e2f113e342a21bcea705c63d8c21b49cd829237dc0a3457585ce15d4172480f8ac600342b9853d0c1a186c30986190c4600044078be1114b049c59d482b89b24142407c563001a15cc5b485430c8a1f44249806703fa203c415489f89922644258482b808601342b9889f029a04a474b81df1db6329a407c5730a86010c026853d0a2a0534407882b063217ca407d1d91e0217b23e8c0010ae61b566ec83611c9a14f428a8dc68aeb39dc14245638c821914006910706c2312424990b10ae6143c1a8913904261b4c31180510002083c01780ef0ac6019c39c85750bc302a405c81de8aeb003488390b100a20d4400086410ae6143c89c820f171a19141b08c490926084c3118efb1d66330c3cc4563a20e42c4028850f0c8215cc1a89139041e45c40ff445580de2b3a1e6c5c90f290d762be8ac086970d2c26c835c869713641a543058afa2292006c3050b9600341e6883f06950f3641f835c86ff21dc0f9435d8afa2ada1a5c6450aea1f4216fc1d306390b362c18587151102d605a85be837710b4263880e80df02948ae406d85ea328a006c00d06fe01b40e18bcf218901b61bf800d16ca12340008573218a01b4107816f05be0d741e381b50696371c0a3406d801a2d941bf90c50bc6178424680010ae606ec03683cf139a0b347e8806f024e043453780bc837700345b2837f0c8215cc1ae81bb00aa1b54844437f801a2d9424680010ae60c141ae812906fe42bc1e391510696301c107856318d50d760068b65060a17842f1848d000215cc05e806f06aa0f42036c48d00da0d741e6437f86fe05bc800861d08aa2e32635c625115a09da5e7c5e109d52e2e28b85db10312d9611a8b2797ae0c12559c4af0cce187a28cc5db0bd508d624285832101003618285cb164e003430e8305046a2acc5ae832f226d003618285cb046a18943208001001a134c27187470cba10b426384750a32187a006c3050bc2172c11a8641001a2acc593c4751ce52ace11a80010ae62acc4e6820f15ff133422c845308a20d3c6e34459899a10bc22c88ac956700042668518801b189489b8aff085e0cbc331800d08a111666e3836308b1146628d85188b0313ac0de84b4801b18943798eb315fe060400c800d180e3cb42c08c9a8a33186428c8dc708a508d618285cb046a39ca2c0cd0b0b024262540c2691d4609b211ac5870b0608d2537c1bb156528f631484bb09ae3b1a4e3c1c30179260625f8ddc924b12fc7694921898a40ea48ed09114a5226e17f80bc9133109c0828f66907f136423f87468fdf1304261891a8f9f3edc26b81551c761efa2acc5c91ef114961158ee88943196c6d042d789e23ec20e4cbcf0392271c16b85250ab236146b9847509422a0482c8c6b0dea44223ddc2b51f6a3eda2accbcf124235cc47f452596362fbc3cd8e6f0f3a281c7fb90f312c206c47db8a0485af31244e3862f03922f3c5f7879d0f361c2473787010a4a1eec15e883f1ce60b5c56b8e67029e3eac3e784c303c6103c269862f171643cc2e285590a0a2c9c21291e88f9f2fbc3cd879d1ce6172c73789808f772f3c0e489c70a4a2fbc3ce86f723ca2802292cbef0f3a248447f8e730b962e8438488df15ae399c11890f3029e08ac4928b2111310b6617a8c5083932f3c0e482d90f9e3e5473185250f76072c2c184e68f771eec27a85831ca9149649081cb0a491f3e5f79195147a1e743cd87a70e12416438e8ad7117605547768a3a8f7743f477e845f123914963f7905b16c90b6647789b71cc21eea0e4cc49039108d63e78a6e83932f3c738862f0c961e743cd87a70e121c0438e8e73147a0af456b8e6705b2226c16b81ab03c609ec0e482351dda39aa11ac62f0c961e744498a37171643cc29282351f9e048251ec9f3212623fa0e4cbef0f4e1c748ca8e73081e1e745378921147a337c81a830f0b42092c0e48b5a9ce323bc4db87bb83961eea5e7ce7105ee3a848278475179e185458e504f96360bdc267862518a2281c505902f8a0e1714314904e9d4340bc0cd8d731d4140be7ca8d7317de1e6c7378fab9f8a29e24c0cfb722ee43cc5d08980862f171418b49c7938e35cc4d44e71a0ce39c47ca8fab205e11d40898c6b1f62342e26b8d0aa05f05ac7354f95a122280a738d0671f2a39c47d5d091147139c6738909114d539c60b584851cd70af4735883f1ce21eec16c879d0f4e103c384871d1cce0bbc1878275205d3e568338a07140227cc7ca8e6b09821e747d5903520fa434283cc09909a20672833d091138941667378fa71dfe134c82c8ad69efb135c7be505ba1fa1fbc2699059829e0152817c0cf0cfd3a7e0f7910496cb428c54048999132246c26284bf14d91f6e3ed8b6484873a7c1215029855e17ba80ec2f51639402e17d866c951315f454450058b8a2a3a7ffc4c311dd3fde26188fe9d2f029c74b4ff5856e352a7f7cb8d05cd3e2e23f8a7a9cb7186430e8e5a9c7b06ec71e4cd79f163922008c01119ad020600880809df7004477d4ef98022))))) (q (q (q (q (ReplayFast.packedGroup 6 0x272c32289da88470234646864d0f3a1bdc1b08423098612ec47a86bb225111c62b591b91846043408a8be088470d840898c53097610867e189ac86e708c45a943098506197c646808d06120cf489a8ac0867b122425d84c3067a23d46458ffe867b45b473043098c9a1e7437b862918c227b2141c283061232340468c27067a273c85a88f2867b309c36d864d0f4a1d9c3cd879d0e8618b419e8921181a109c75f8341220e23e428591ad1b9d0cf636d89cc86130a0c646808d061242a4211430985063234046864d0f3a1bdc3b485c512ba0c244e98b070bfe0b2a141cc8d10560a0c23a8e610b2a15d2141c08d191a19343d287670f361d343d187790f3a1bdc41588090b8e0d84266864518d225544a787f51862441c8a0862d067a236c4ad8fe70506072c07f90510a160dcc86d836d04f2140426d847108421a12634c08d0d7b15ac1b084cd20561af407e91288d7b31ac35e482b991a0234415847f204217144ee482b991a023440485c512ba26f44ee864d0f4a1d9c634882b11ed31a604c811305f231a40e388c09263130449844438bf6110a646c62f011a3e7a636d1b906c240ac635c1fd002131863248c558f3a1db46a64c358a1617347e6433d8b2a2dd42e785151ed60cf2494c929125e0db448d4c278c8a2fee0338bf596ea173c28a902713b607fa5ecc7cd0f6a09c20f8d05103e2369a5e7c56b2056116479c4b3b866a0f22544d1a515112c1e04c8b3a951707ec2a049dba10a019a2e7c595160d043e08b810f17c1153e2e390d686e7142c2e783730a9d0f9e17c83e6811f0bd404742cd859a2a2a367c0c70d9d146e31989da80070324001444b8a363dba199c33308950f8626483e0815f02a4057480f8a26203a5bbc07719b12d962178c6c807f3e2400a864f0cca198c32e803f0082473a59dc4c117b123662c188d881a709e40694783913e1e0a593c58b19192c362648b0c8fff06a43ff40af815e2dda57dc60f1cb5014e04a80529263130c4984ac18982274a4c4c4c113112a7e87c84c1153e08c454bc4bb14212a267828a44829710ac2708c5481d7052c07581be8db7121423f89ce8d7703f462946a18982130c4974453820a1b6a211d0c913a50c264e990bb11ed072685a894681d70534075814a811b02340e48573091a186a182c1d5048108d62468453091a31846e3408d83920c2418287eb210a0264006857322e20c0c0b58247071637e467c80c7011a1a8439f842307fe37d41d982350d7527b67e18f7b135d158e2428a96861327b42b18a89001a0c142b991710bc202ec05c8309232a35b427b8df8951327b489046bb801a3f2229cc4c114910d2e26b86ba860b0c141a581c90ae62c1c23dd02722a62dd2182c30508f607242b98538860b11ec1828b26869715cc0e4847b069614e629c908886972b041a54747890a27521a5c47b039215cc2f990190bd610542e58a8906961d1a560c47b0ac50b8e02482e2860b160c322830495132c1c1ab8f9707e511ee23d89ed22da0722537c6231d99076e05380a50152076c185831e93db072483490c50b9608d473949cb8982130c478495d939625642e2895c9397171c2e489ec913f440c89147d1891a2c0a3e4cf731312171c55246a9884e1f2223dc1c920d211ec0e485830d521f4423a90d28fa315cc30d912e8d53003426188f688f70724354847b0fa218bc2c188e5113e11d47c890b901fa21bc4c4489f839215cc30d90bb131111ee0e485730b8e172423d894721a611d430d90bb15491f46006858312b11aa60e485730f2a3b4461384750c363dec3e886a88c370d548448c350c351f460068583219a23da354c00d0b06274a23dc00d0b0627b2141c9cb0b8e25420e4c1c90fa211ea0e4c6a90b0e072414146a98c8a019c23dc1c905990a0e8ab87ef2176378210ac283192e0e7c70941c98ae60724354800d113e08542c38a37138629bc15a8a89168908562b9800d042a121c23d85eb1dae2712544c21f14e71bd43808ec2842b072488383410c8a019c2c387ef0c522fbc10a879d0bfe3eba4e6c9b911e220ac4e7489f801a161c78f889f138629cc4be89cd14df3dec4e149cd8dea3e9c4008a00913f12142b981c9220e17ac2e5858706821914033800d0fde434c44f48a58b8e33a244fc89f1366111447d489f914a171c44f48a5939a253244fc89f114a273622288da914b08c479b85fb1781227e6e78d0c8393003432285870391220e09e831c90bf0d842a1480f86a214f20ebc09307e906860eb81a086cf143c7b8832f22710cf65ba83570a260cf21a9c35306cd1f9e1b0853c8c373ae41e343678a1e0d9c63545e38a222dd22b1c48508fe15f454a426385fe04a4170421597ea10fa006c21504c600321a6c47f141d084632085e3042215a219ec3f3067a2bea171c09b1f2e329a131cb750c1a184c30c857306ae2da4583906900020d34311856307a20f1c10982e319a21f9c13185f10832219a2b1cb750ae62c1c83480010c36158a369c7ed0bd5186e5ba85150a2641a41ab8127027200bc1e5c3cb00920cd41f945638c36158a2bac36110be3ce22b1c60d0ae914e685685ea886f2bec87283f28593150c1a88bfa842b0004006880f06a20d945c685630c8a1f4424980670ae6220c29c8437042a049c0178ebd03f639dc3698645092615cc0a68e971db6) (ReplayFast.packedGroup 6 0x44c0e9818105ee301c58e41ad915a38e2089c18105ee13440e981131c7a3f620d5c1ab198634ba0d5c1ab035a35020e9c18103b206040e9809909a231e4155824116fe0d7a0e9c181069a3a240e9434d83b206020e9cae3030216ec745834d0386030c17b84d10172074c27484b30a4243141bc85711a610de617b84d10fba12cc299434d83020bdc26881d30b7602e427484b306f20d3444185e9180e30bc3364883830213443ee8521218a14cc39a8571805a30cc1b483ee8a6715a429985708fbb182c825434d83020bdc7ef8d3d069a220c61545bb83023f645fc45339d722bac03e44e983a614cc27484851ee514ce31486470f3a1db46a68ed9160913a63148da90a6512ce0889186869b35cc1a6431f89d23da43ee41db89a20f940ad84b283a70604744881f03b6074c4b58379054e0c7c4408d7b0b750c7e0c08e8903a625ac40f81db1d160c7c0de889509c5074e0c08e89103e076c26882f718a226cc145830b03a6315660c8b7d09ee304a4d9c1811d12207c0ed8379136606045fcc2f706390c7e744881f11961f7418f49b383a6232c3ee8e6892d7070c741830a929b00b482648579db2258a411c5c9214d14060aa8d2a83af0bd40eb445982aa128a11ac4cd091a116411a41818b060602219cd6310321c442e58da6830306042198ed31caa424426b893488673f5c3cd8e6f0a0210cc7db8fc514a110ce8e38e548303140414183e50866215c0c044338a020a0c43a84c9015610cc4118f031caa18645fc48e3a0f6343477f44338a020a0c29084c907ca3b241fa804b08660da228ec4d31e7d10ce28e84331dad14062c185008da30ad444c41d789920f9477286070c0a12bc3688819037a075c46545019fae31544a6896b11c63f5c3ce86f71ef60bd485a89d703622c744d9850113cd25ae4a6904511f5238e4a6896b1e0a148478788e3204217144ae87bb133525ae4a68f051fae1e7437b879b12d6435c290895d23ca41647b9496b9fae1e74787896b0b8a435a787cfd70f3a172486b4f05929a3f5c3ce876d1a9a3b644744f03909a3b5c11d8ef89047025c1ac840c901b21c440688229de3130c77848e38976130c4714ef1897623d24a6c87505ea253432d8b1d1fae1e7437b8f7b05563f5c3cd8e6f17ea3bc277ec79b1cde2fd2778c9d1216a23d24a6cee50c0e181476b487590ea1724822894c9daf20645ff85cb2399253631488d912993b4e0e584e69d9b136449a4c4d8b96313275fc3d310453af67e289369d531e743d386f70e121c741844da78f8e41ea67cc10505a122be11582ec851702dc1458da685b70ad47c182db01fa22ba626c579189930c61b08c30994f189467c449d8a3a329a217c42f093932b63198cac834345240d04899898a2262559c65d1565202e754880a9d4307741904b0592d62c144d14bf5a18e21c2571c5cb1ce9262e3798bf492b3256434589688a6714cc4618fd70f3a3b64571843d1315136e17c84da901b172c4064e9f9b8e314a73ec427235939ce05d8f1884670bdc119410f8c32043c7f449f18c32184c4f846db8b9a142c36d4e7181de3af2735ce7d09d530a6265865d14dd214608288511852191a731cf0f23c905363358270829305340a481b3025939861df84929cb73d148034e3f890e2b6271dc573176a02324f1c93b14461f3c4f14e398cb63dd21e7c13b079d1f6e28b87da84a309448c7914e9c5f16442f84809943211dc511474790121d1c7ee4e19845637f61e9815293c30a942f7458d8b1a27826fbd07f154d310e62189e30c6e27ba621c6390c762af2008cc43002131a610b8c691ced1cc61f287309bc315cc5b4808c9bbb2a64555836d14e936b655e84771555369e46585bc96772cec1f74d6395ae358c7334d8584562c821a6c48506991d1e315862f0e8d35b626089f49ac708ac0a78b208f970d543e54d0d89a6172c79f441d87be1072587cbbd161e16ea10dc0bb043533e62668c5099bf37a42f5415f977a0e0c0168cde81f7057c07d472d92f21cb2674c0bb213d338632e8ef095eb147457a8ca699bf14746684cab995638fc1cc8e38897b12f455084bf1265336626c8abc87070e0c7ac8bbd017602d2668cf1b0b7533261f084c9015600ba661c1af1ac5329e1f185c0975b171c5d64ca3977a3d646004c8d80560da2641c5db1d323a7c2184bf58bb63cc2415c82b17e931ae3798de9180131a60f7887d01452f065e08c8498c33cbc780831a98632d742b588ac8a8f151c2a4854b1c35151e6dc85471b89309e379852a981b10c4051859a97eb38547b68c98978336e41cc8dbc93c31bcc2ad8c0093b716f42df8083067127366418dad0732368a4adc04f06d1253e1d4839d1c0524866858dfc81d703ac18e481b84ae451a2bdc0350066332210ac215103514ae295857b19c2325a415c82b192e0e54649482b873a3c0a40dcc9d1c560e6470c46db84622f022d3c58b103512f626284bd128515ee7a8838d192115d605d8fa48a03055478b44db8cba132c7bb4011a37215ac1b084cd0af60fe402480112056026c0548c331d950dce315862d14a90cf60ae802e86131c642d3871485070a0c64689e10c5a023423f8e9313650a0e1848283191a19141b9833d13962fd408f44238982254a1b9c283191a0c24211808d09b619343ce87090982254c1b989aa89b7)) (q (ReplayFast.packedGroup 6 0x137486e45af9da205947bd89ee897f18d47be4443959a2b442e2816513de05e431a81b11efa2b1a0bcc443146605e44a4816513de16bc56684bf134916be2218a3302f225240b289ef06c216bc11f87cf158d16be0b289ef14660af40bc8949098626947528ad0897f172426187cf0f5a41645634443955605e44a4816513de0ad455e8dad11310f663a4844286033f7c563417982f20c0432d84d1134a29bc56685c9195a2af2180c179134a2b4451981650fc227ba0bcc4bb09822b1c6448aaa82cb28cc0b281d905ee235464382df06460bf414a82ab1d9e0abc4d2830115a2232c4414175838e34f20b2c1650cb62524519817505ea0f645638b1d155630ac2148179181e13d44c043d982ea059417fc8d503ad05d651982b702ea2b344d285c91f861bd47d388af02ca28cc17f8ac716420c560a78f9c85ff28cc4a484bf1ef105d60b289491466130c55e894902ea0d041ab836115562a342224175929208fc5638fc302aa10ac37a90470eaa08ac6fe84a482cb25240b28ad102ea41b44d241759466171c1188f79208e3f0c0ba83d882cb0bfc2d78ad1129228cc44689a504621b9c2f7831517b62f7433684c9158e059441446e794662b444d28231129223547ab886706de105456786e709922b1c0b284d71aad223617f88d505fa25245198c47174202f41b784151f3a1b9e0a78155111a2b1a2d7cad1146608ac373820716a61c2c3868ba11da21e042e587150b5e03f4615801115991b9e8368f930dcd0a462ae82911d2929b65368105123d29ae24a84e2947301c47998c0694070234839497f8fce15cc83948d99f8a0092468c4d9004921a6287858b0c7a44e45c280bb05223acc83145259fda2f0c593432b8dee33e20f7c57d20e5009650181ef004a1d2c1958a7903de29ec2e585cd14fa1494051432b94060adc4688ae503de29ec0128a0311a20adc28288690af2335c7e1874b1f3a3ba427686f91ab21bec37a85d5034a0a7c3bc868103c633cc1958c9f0aa5234650181ef004a28e446888d914fd234663f8a03056e07bc0128a7b0a0a3f0c37d86f50ee21a04640897f0af2353453e865b1a82234453b842914d532060f7902514f531fe50181ef14f60bd44bf89c59f861bec3b8902483df07bc2e585db219629fc0468e748a2f003476c41ef938a3a6421886f30a2e1624882879903dd145e63f89c50a2e3a643798566938b271453c8a7d0a0e171464090cb14fd32060468e7e938b2714320850f0b1215a410485f121820a5453f808d1ff5271666589c5056a29f453c8c9b0b8a29fc31a858f1d4e28e45a291751a463ec410f8c809d4f271453e916712fe3dec37a8fa71002280a640c4f1166931fe53f8a791ae6280a4e6c9cd19020eb41ca8c7e9d07036c37243098e3a1bfc388830898eb07f40fd802e8af715ec034422189b231d2095cc8f1b6a08846ff40fb825603ea6ebcdd70bd9394e02e807b080a3e1a721c73f081538f62c78c829937044c14143db9e760f6a64ac00d09d131ce64a8c9b093631ca71ccac7041627a26f8cf590bd537a626089d89b9b0d047644dc78b12320a1f1c1fb099a0f8c6e38c6c99af335c7e14da98de63c9c1f7480d8f3a1e6c3ab8e6f1019369e2ad8de888170e347ea43758d663d54235840b06ea2c8a6bdd15f1d4d35e6248905e84a30a641284ca98606301a650c3af072e3282646c0151919269e6e68ca90442390a224c9a72181045e1c28e1480a7045c029433388920ccc1e445e7801a39d22b6c5b70bcd0d962c8856c84f72fac7e5826c83c7078c13d8b5a821f0d6c087853c8593135c766426f834600bc0fe82c8812f005c0fe8365012e1bb41374a8b8a2a2a2a456c619206222b26a0c65d0992425a69eccbd1dde394a546ca8d08f22aaa697c4d91a5d114e262845297c31b845f043cb87ca37c203ec3351e4e01f202fc5950c4641a41ab85cf16ea203c37086190c2618345f0805f079534c62e685c722b520ee26483e523090d9e32091070b1242c41b38051107534be31990ed0d0e410a280c1050a023b8472946db8b8e1b6a695c7c51f893436288881895f32be4793853c9987010c09c8fee997f0d441b28b8c98f307041fa453383ce14ca617c42b1d091e163e38fc48eb7135c28081550eb50b7615b86330986055421582dd23ce172c3ac875d0f0a1c4428191ea98572aac082894897f33ee459d4aad89822ab2598c98f020a23aa272c64108621ca427242418b920902582c7eb23920d041e98d7895d70be440e46a789921a9a1bfc63f0c420dfc1704ae382aa1c624d9c7150dea1bf47d386cb16a605fc115808504d902d605e88cb209202d2426c2e90ce502561ac809508190b7e17b82ff05bd177e2608a4e86c7120c3188cbe82b71364785408197fe2064426889500de06f4040405386c6014a06cc819112a2ffc2ee85df02b601bc06c498b82da3ff24b5c4c11661220e1ef80b4869b13041a64875898229322ddc98b1d31160e3e683f88ae312247c54533a3b23c042f7449d91962e821fbc0b70172179a1f1c4cd093a0d3c1f1825f07ed13a6089853303020a0c32d85210ae2026417c8f9b09d2405a2b8c01f1d1d14ce2c1887489d3134404a9038847308e41af44b3984e01f21bcc6190672057444a434d8976291a089c583022509063ca911d214d074e84d8f1c8227) (ReplayFast.packedGroup 6 0x3a2404040d9897206140b88e8b1d12036425c817105ee061432e8b2f19c2023c123822f155a08c415485ed1f260a8a154c08f048e08bc556823108120a8e1008b9a840f130455441f9898228520cfc4c113550616047824703f208040c28833033e20cc0b88b8301190616047824703f208040b882f709723dfc597818516f22a7c35b86ef046507e6047817105ee091c25c81f910663dfc5978a9f173a081c60341f9a2de45e471d819fa0e60e020c2c59715b9023e15d808f106607e40b883e7030a45bc8bc408f833e05c404781f907ce12e4055809905ee0b7c15182a907ba4722151cf5b0635067e0fc83e709720a8a047c3e703f212e40cf808f054702ac0eb419f83f205c41f38185057620cc0899178811f0f9c15d81f90846044c6f48635155a08bc0cf8573011e053c56b87110f8e2184338419f82e20f9c0cf82bb03f2044c6f48e67045612620cfc70b0ede3532047c2bb1bd212e40b883e7013207e417b9079011e067c07e847909de0a8c1af822b045e307c73344ef91024722211c1f902e20f9c0c282bb08662b04046842289631304509447983f205c425c8e8b0961108e15d81f902e20f9c0c2843303b2234c07e8e3487cf43e432e8171057611e40fc84b922de29bc4c442bb87ce07e4310817105ee0aea1f3c1f902e212e484b82698132301c1558f5c83f309a41f3842303f10f9e0fc916f09820f9a219c4c1154d108e2ef817105f212e417f822f898228620fcc26908f243e411781f909e2134c2198423001a13ba219c2d305062ffc30c843289e309a423c862921f208bc33987bf0e12136c2118d630505136e0068e5488f313044c7441582ba10d444a43e782e203b417c84b90a720bfc5094351898226e2134c62102e212e413482bb163e19741a8838189822a5a1a8c17109722c7c32e817906990aee0b88ce121f109a60b882f90576172c13481f91f861bd437b8e6f0e2e0c442788674857705c417c82bb2182262215dc26902e20be487c81f909da3ba47ce82950456053c2f68b210b1e0adc32f85731cf235644d1426982e20be4117c4c112c505c625c90710cba08bc4e582bb225e06044248269165e0d444b582f51126240415a8ee91f622d140fb86f91f3a09f4207829f02e219fa1a8c22f057644bc0c0884904d2172c77987ef13963dec2c286fb22ea1dc449890251c7a1a82134c2bb225e0d444988507045e272c83d87bf0f821c2448082b523220bbc0a7826886a308bc83889cb12020bee31a86710f7e1c246b142bb845e272c31a90710cba12e415d82fb1092425c4b5890106a219c43df87091cce2b5c400822b029e2c844984351857612e417d8849120241c432e909712d608bc4e585cb1a1a24c419ec80122d21c2a17dd0710cba12e47bb82fb0b9639d471d873101190bee83889011a1a280a15dc22f139641c415d88490506144421989008577224c2c98fbb045e2d144e54269a0e212e432f84250bf6225425a893107a616b43bf8ed1045e3dec4e5422fa0e209a4897865d097208bc597916f109109a6838865d09723ddc117c22f0ae600347e08848845f08bc3508901056e197c296912f238a2094134884884df1dd437f80c585960b4415d871d1ff21304062422f845e224c17a890104de44bc612884905130034839426f92020adc4b590710a2e3f0c42486fb1f821dc42b987411a960d047648930845f41c41178b8b126108be13784b920e208bc4b58901056e02ac144912f09da356414a8585207a1fba144c6410cd2143c7f68289197e40cc0fd8efa84df240415b884922de0034897906904d33124832422f848e0c3417d41d3a0d20d9a0e8c34d168a43ea0abc4791199042e309903301da042c29f853d06ae46ec33285d100e212dc053822f04d9042e331810b02ae14ec84e41578cca184c2a0835717b21ab2085c6130cca042c2a082690f6a1ab2085c6630a760fe4076810b0126055c092861303a5055e331853b07de055c7cb85ee82af197432d82930701042e08581d10c263f840ab81d396ea1f320e8c1b5180d042e29d866307f103b631182f90216234c83c80ed1d1e136c4398c06821746fc04c84d105f2074481388a31686042c0cf83e703f6074c20a90c117f5042e3f5835109a22d0c08584bf04dd074e0e98ba7067906160c284bf8b262fea0c2c18509330aac1af4185a37e06141469166862b0be4628424da0ea1bd43aa8fa7170238645ca417f849a05fc84186c886030b2c1e9911484970594519417982f203f438a86f50dee3e9c38b8fbd16a505e6268809905f2234c0cf81c7093105960b282951f863ba437d86f50dee08ac3b88e6f0e2e0c040bc835f134a08c45688b25170617cc8b58acc82cb05942768a6682f30594533830f0496269417c817886030594533894906121f1c66c884c85ff02640bc87170dee1c2438a90770e3105e618881c7062a41e20b2ca3302f20bfc17a8165158e0af632e84c91eed05960b289ef057a1f3c4a442bd85fe235415e8aab021f019c2ca810e857b0bfc311830102ca27bc31a82ff057a10a425f8fb709ae1efc41a87090eae399c82e822b0b460f4c0a98ad085ff0bfc56381650f7627ba221c2f5194d0bfe0bc82ff159a2b4422185af07a605e415585c50a0e05944f782bd0fca0d0487585f3185615cc5d945af959a2b440bc85af0efe))) (q (q (ReplayFast.packedGroup 6 0x3de1b78db4819304fc6428057027a35ac0998d37034e36f4068804f000611ac6e080d9077e039c6a7807707fe0e2c0038f8704e62f2406440079b860dac6428bc91f0a1a4c5e9806919da001c07b811d0f16151c143880a81cf370c642804f07162d7c0de8dbb01ce1a4c5e98ced01ee04740c38f9681cf0004019873d1ca609cc05e841b0f6e371206cc1331a6e04f46b58dbd027e3214001846b1b820ffc0688db7006e3f941938b190d1e1a4435980d91a9e06245af83ee81b3000c234846d00ae01dc07388b90cfa0afc28686008193202c08e404f81b2013c09e8d6a809f036409f8c85009e36dc6de81db1b6e36f47f286970e7e03247ea8db90de6034a077c2b514e63e0a06cc04f1b6e00cc06c8dbd0ac2037e2718495190a3f94347871f16c236ec209833f12f213aa06ccdc11b7e013c6db80d909ea35aa06cc13b025e321469b83a908be0092027c033009e03bc6dc80d91b7e037c6e0845d0309037e06c80df1b7e31240778db91b7a0e54012817108c634dc0978f070e59036606f813d1ad604cc69b813f190a03240778db91b7a2f041ff800308d637040c8895b0662138c6dd849501b21e4a0c8c4930b264304009841b0b4e40620c2c025073a0642077c04f01be2f1c5e48ac5030a1afc793850f01de18f462490b2830b037c0278ac509a203b46bf832f00662f1c5e48d8304d603dc40980bb050e32da06fc1851b72081c1978dbd03d636fc06f84f3064a3702103cdbd03d636fc0c28db9160607d20e6c4f31b81058e34a81cd1d5e35ac09081631a9d06160f58dbf1b7a0e5406f802508c634dc097818481bf07ac1aa8b031b7e36f406f81f51b71037e1aa81eb1b7e36f41b583c909f6037a0fac4fb09e635ac75d8dc083d712346de844f1b6e076c21c813f190a00dc7f286910e463d941a28db906521bcc6dd41db874a04fc642419180e232120c7c29b09d2426206fc13b1ad503566b5818f03222f1c5e4866c817f2db42f8409587fe022606387b30111022e09b8d36806701bc6e0803303a235aa019c095015202940538b7b01be33b46d98033048e09246d881f5047900ce06a869d014a029c0548b7b19da036c6428033017e022a06ac0a5014e02a45bd8ced01b6035464241d189ee36f20e7c4fb1b7d07362318002833f36fc27d8dbc830b13ec6b5417188c604c469b409580de02520b2ce430d2d034e42d8dba812b36f40548bc71792370427b84f31ad636fc06d80df190a36cc04a8db91aca0ee46d3838715f63ab204acdc102ca36ec05280a7015236f427b8d6b16f633b403a80db190a015c06f8db3012a05c412382491afe36c46588dc509be034a0b8c0a5014e02a46de84f71ad62dec67680db190a100404a80bf0f661ae20b2cdbd09ee35ac06f8db3014a029c0548b7b19da036c6428401012a0cb40b286b90d3a1a647c2871f020213541ea41659b7a025405f80a7048e09246bf8db1172216740e640d98e3e3c3206ac0950d262f4a04acdbd01520e2c04a8dbf07420e546db8b331b7102566de80a901b202546e183a301a9025606c838b1b4e03640548dc5012a03560e78db6812b02546e08dbd074a059464240959b7a100c06c838b017e2f0c3798db71b760e9403d8c850282037406a81391ad636cc6768d37012a09e402c81a71f1d03666de80bf178236e406e80d501b601741ff83971b6633b46b58dc300ea025434d80d91b8a09e40c240d980ba36f41ff80db1ad6035467680950d3236d438f869b02e2370406c8dbb0f2612543d740d981ba36cc06d8d6b01aa33b403a8db5017e2f1c5e480d91b6209d40c2d00d034e04e469b41719b7a059606d84f71ad503662db81eb067615547ab4095916e04fc68c40919cee4562047c0d9011e05940488171067a02520b8c08f1842036604880d9011e0ad45728d6c82cb036404882d3011e05c40b58165069a0e040c28e6715ae08b40e8829d1f6207dc8e0840f0cfd061606c834d011e1c243fe4165812205941f282fb0b963cfc2df84d304563bfc7f98e6682cb024406c808f1ada453c7d188e281230244047819f1842024406c8350812b036443a409184aa02540488fc0812b05c40478247012a00341178091030a10cc1038579046205942728aac812b023c1238171012a0616033847b0b9d025604a808f030a08bc15b8f9d1a963ba40a78d851559061676c808e812b036429c8727086502460b8818503f215cc048825101b2023c5568fd709821e9c8d58a4c812306140b881f9097202ac047824701b22bd41f284151d32166c04a900316262e3419c80910e522064465808103b604a43078f0905d509460478251045e08c4103425181b2023c3148fd7232e1e9c8d58538840f0364047865f04a2177a0fcc59500cd06162b986210b1e164c04780d9030a35b40fc84b10a0a40941378aec830b036404781710cbe0a8c29c8fc3056e2c4437d8d4b06821dc41c49025030a081a151cc21011d095606c834d011e30841c041859dca1034042818b1b0a351a062c2990cbe1e743d386eb0dee031412a40d982e2061406c82bb1d160a8c04642bb857603647eb879d0dee197c89a8fc309610aee0b881850cba12e453740d9897205c40c2865d14de03642198171030a0aa632e8fa081b312e40b882f7030a1974597808f045e3a2474580d90ae63fd40408aac8547) (ReplayFast.packedGroup 6 0x1040df8146806b203c43440338e960adc7748f9d09da17342ea86f9034a0a7c0f1400f8b1245c2005c3b51e4d001e12580039c9e37fa000c00b190a00041c580031a3200d46de80cd00d21a5c39f803901a500066de80391b7600046db800b190a3f9434786910e3e003c5b084d71b810006003832f1d6636f420b8dc100ae001c1978eb3226e3c9c0008d6b011204dc00384171b82002c6428dbd019a37141fd8545007236ec03d8d37035e00ec0198db304f21a146da82d30ae900ee0058c85019a371401c8dbb00f636c440b827d187a1aaa019c0011ad636d405c83190d3e096412d827a8017001c042800b1b7e36f400380391b76000c68c8db7007a0e8421e8737092a07d2005c001028235aa003c007009236e40008d6b007236ec0018d191b7a04d46428bc1006a033400540079b7a36e40458dbf009200046b58007026a32141ce80031a3200d401981b303be116c23080391b760cb402e807b179200ec0668db700d211fc23b868f0d223d5434d8c6f012a04b4079801501c2353c33c86cf0a1a0ae467686810f1e0fb487386f50e06425c16d89d901ea2d3a04acdb9011636fc02480011ad6001c09a8c85073a000c68c8035019a01a434786910d361c7c01d8db7006606cc0ef8bc71792049c04a8ced07da012c87380b120d902560008d6b009206cc6dc80391b76000c68c86cf1a9e31c43c9408b800235ac09b8048800f00046b58049026e05ac045800719d9022e00180011ad636e46df808b190a0e7468c803502d6060c6a780e51b7a033403486911e8611dc084408b800235ac09a80499b7200046b58d370092022c23181411b7d022e0248d37007236ec6dc808b020200046b581410129026e20d8866812b36f41ca8dbe8117000c68c80e3007236ec196840500661cac3978b591d5e0f5c0598b2302420b4c6e08d4f1b6a01fc1b78b7f102d01266428bc10006346401a80391b7636e42028dbd019a1fca01dc0391b763f9406680d6800307440cf8dc100920004045803b17821f34676408b9b8200e46dd80491b721014196808b0e7636f4068885a81172d6401c8dbb14d60f52007cb5914d62d82000c00f071600e46dd80491b720cb420280031a3200cc1e083bf1b7a32146e180d1006a01a4000868f1eaa0ddc07b8546801f36dc0248db91b7a034400783c5190a020e0b28fe4801f36dc01c8dbb1b7a03441c58db91b86003c6a781bd08161cf439d8f8516b21e445b08547092a3da2007c0391b7636f406880031a32102c0b681a501ca00f4196805d00f61cf439d8f850e4a003c7af81010f220d1c15c850902b210ac31b852909f23a02024c1c7007236ec5e18db71b7a0344024838b0776321406b8fe480cb16042714049882e3acc0018bc300720fcc5b2849307de132475a8d78807336f40328d6b02c601246dc80651ad600e40018d190de6020c1c583bb1a9e32145358144810706f406c404980ca35ac04d8d4f034a01dc04a808b1b7a01246db8083006602fc13980bd038636d2060c5b7081102fe1c683ff00ba19ea04dc08b012a06f469d40959b7a01940b8408b9b7a01946b5841302c5019604180331b7a01946dc8411011602f40da8db48117020c01c8dbd00ca36e420886f3077236d414980be80cb01246db8065190a3f9434b873f019a01242058db68113000c68c80e3011501960a08038809300e40018d1907d233b40738db91b7a001c063817702e635ac6a78141190a2f042bd868f026e34dc1ba8088807335fc01c8ced00920fac0644049807233b401980490136067c06a4049809235fa01cc0031a32019401c8d6a8113048c6e0408580660eda032cdbf000634646de800702e6353c09181cc8077000c68c803982ee001a005c1c500d1001e6de80c70006346401c80651b7e001c6db83a1087a2dcc01d869d00161ac2003c0651b7e36f40018d19007200cc042832f000e36ec1fe808907160eb41d58c851b86011410684f323be3702003c0850f6200cc06080031a3200e4003408580ca36fc6de80031a3200e46dc8395012901960328dbd010a04bc6dc813d02822f0c0b8cd6b02c713dc6e0413d87761bcc1f9412f9b7a000c68c803907fe04bc6db838d011104be0328033078209aa032c0031a3200e46428065000d039e1d986f280cb36f46428ad51b6e2f1c5e4838b17820ebc6e18f270abe155c2c7832f0926111c032861e81bf17cc377853e81b3105c69d40c9978e2f2459b40c1876e3212027ca550af2294a003cbd301821eaa001cdbd000636fc27d8d6b025e34dc6de80031b7e03246e080071b6e013c1c580d91b72118c06f83c3190a058c34a84951d5e04846a784ab175236ea06fc0031b7e03640278dbd09f60f3c6b540d99b7a000c6df84fb1ad603240db8dc0819336f4001805789e636fa003c0031b7e36f40e680071ad604ec00180df1b79001e6de81cf000736f4027813d027e04cc6b58c851a6e000c6dc83b3077236dc6e18fe50d1e1c7c27b8dc100ae001c6a74057882e2d7c0de83371b75001e7f2868f000236e40d3805701a200cc03b80070ffe1ccc6e0840302e1001e01982731b6a13dc6e08417138d000e09e8d6b026634dc0d3813f190a015c6de80d1009e0e2c1ff800308d6370406c83bf1b8600040738d4f00ee001c34e81851b6603243718cec830b00cc3d081719b8a)) (q (ReplayFast.packedGroup 6 0x3dc03b807509ee17bc5b790071db6333a0dcc07700f2355c3108bcb06f601dc03c8d5509ee1ea46a240f98c42062c2b740f781f2026407b8b7700ea01ec03c8cf51a0a2ce425340f9813203dc03a807b01762ddc8458d0481ef026407c807500f22c2407b40f9845e2bac04c80f90c7e18f41818335049a06e412040f995d618841248beb049a34b407c817d0cb616aa126c09900ee01d466a424995d641ac17c87d6848301d46838d03199a11ac26b889c845f2bac271422d8e221e120bed06b211e3c720b0c37b00f601e45f28c5d187e2fa20abc8030ff21fd431d91d6814b20b47d68814806b00d405288bd00ee01ec251875d0e2208ba052c0a5002a123c444849110da22743c3870f205a2102052c015091e1244052875d0e2240b405287590ea21d1441b883d106210a426a8d8102ae211c2d387e8814b01dc03d8b811cca221201ac17d006a35043108fdf09920f9456780a508aa058201ac2a900f601e411687d3109e130c5ef8847104a164c40a863521c600d441e91710fd2136469887f8845b19741168241049212e426190970f05092603b807917610906116859300ee01e40c2808f176108b6116801500ee01d46a0889f205a1c3c3658bc5091e1f22116cd410b2608b42e3902d0e122fdc455422d8b2640b43848bf7100505f632e817d0fe2132c11688d710a640b4386878118b629bc464422d845a232403a807910a640b438683891a8e061c408422d82fa30a43f8417d898601dc03a8241102209243308b990d9a1bc444b817d045a1aea124c811098605ac2e385c911ae23241f28023047e22c474c887f06820d843f48363112d090612081b1112d090603b8075178a1b147d3822fa05a214a116c07500f2351c1b088c88457043c047421b88fe16a2106c51709d1081e1a080e083f302ec44141e985fa226a0eed01504e1076602d8919121a18c401941d583ce3a8a025c369009609c20b8c343038505267108ba0823709c402181e881d700fc51c40ad83aa010200acf07029219642c982010cb2164c2cc80eb024e077405680150ae619447838171056a082c08d8d9f0752363a0b8c12702e22772075c6550c1e07740ec86590b26166405680150ae61944783814904020904075895112aa05c61b684d908fa368c0b48dae81d703ac59f8d16829341b463381b502e20c2a075c2b5041603ac0008d9f0292253a0eecf070cb207742cc8593040e049c32881f8840f02b42828341002a19642b988b483f33c9c41541dd8f6a3a0c3728f33064105261c28387005a086a056c6590b26195430780ad03b2005432886591e0e052412382010ae618343078241156e27ac26c8d231b32171c27180811595076625c8451011d052600a86511e0e05244ef89b11c8a1c520a4c0151d6e1efc7e2865113263bfc6a0834a815b196432880ad0b32164c10081491326260c23e8d96829302b432c8593040219442b980150682166476a81271b2e11f455b40ad8caa182c3288621015a07640a48d411d1e138c1a586bf203e36620a4c1d9015a19642cc865905ea07747838c8d029107662c98658815b1954305901c802b005405680d3a2fe3f1200ac1d901fa194400a80d31529005632881d9020a005449c41dd8f6a3a0c19141d9815a1944783901b0081075667190230635046e3288f0701d7082c00090131b2d005678382f703b23cf4075832301ba0052056c0fd0caa183c5a780ac81a719543078b4e815b19642cc86550c4e182c3288f0701a6273c4ea89c306da3e8447880ad0236136423e84730ea634aa069c6590b26166432a86270c16194478381051f4223e447981f511de109c28280d30f1a0adc6e740ad9e0e195407e86590ae61834328810513aa051c0ee81d5011e164c4e990a903f2275c056830a83f3075c836895283eb041447b41eb8c821f6a0f1c1e303d6467c3228c4908ea0d5c8348b750b2a0f1c28986d283d7078c817856283c7078c07e808d1a25078e244847f10de00920efc61b0f9616445fc405f802203f416840238046017a0edc66115be1bfc83741d78a0a208a045c593011507464c58862839f003432441cd8a0a3dec2bc8f8c838b25341c241c3820a06fe16888b507b21bf20dec3e500ca2ffa0dbc42d010106ce31e819f95f208520c8c62d0c8e1e943b388c11e5213645c485d70baa19ec27e41898a221f9a048c87d012103ee21a80fa830f3d240eb416d8c1a05b2056c0ad0515035e2b580d6830b15ac36a41778c52310a0b9c5e50fb105c614989e082db18144f841658c66109c7e2868d106a1efc293916282c7072c3dc8024828b0d046c5413d924e290c097c1cb0f71049e5038f991cde2362091c6f713d9048626e8e8c82134244012408b81162ed2080c53b07da065201ac58f006a42c207bc6211d1d03d62c7851881cf07e456e806681cb033403340e1885a314c2068b0d030e225206cc00d1fad035e2668c6c81ab162c3289107164e0ecc19788691a91034e1a18eb081a30adc4da40cd8a22470a064c35b1bc1031e1848660817f20e43ea40bd9bda14fa059cf7b13a902c67bd89ce8147249c5068af1150d02560aa824c8117375c05140899dbe3752042d0ed0d0e1542034c4c510a1015e6558ca11c6e0e7c652404988522032020c20b000100ee4628c82807324ec1b68926802b19642cc8071002a) (ReplayFast.packedGroup 6 0x67e37782950492164c0cf408584a20214527824d149615f472a4085810a093c524425189b22912042c085104a26e2042c24d149602142bf8cd3146d02161278a490b260b4c1268a4b1e9e082c52284d9010a37445268e250025093e1268a4b049e26e47bd86f50e0218e4771424f849e29342e2808f049a292c7558078849f023c1268a4b049e32cc4b8424f8cb6093c52786211d1e243c1268a4b0af214144fa8fc30df61bd43b887550a5e0d0452291e71d92291a127c0d90f3a1bdc7e189f4849b093452680f513ea093452685db149e35cc52485891dbe17c2126c59d13ea09345018a4e849b163c4fa8fc30dee2fdc52242499392248c5389053147d090e150826b0a81074e7b08e9e83371bbc25b854281e323a4034898c817f02fc83480ed06cd02fe0e990b103f6143c819824320d203643ce86f71f86066c31186410e86003432282cb05a217fc15980bf1df644b42c491070926138c1a08e5f087e03c2121d06906ce03643ce86f70a1e308c2b586230c8207ec45682430cc644ec30f42438a1e308c0fd824901b21e7437b800d115a090c32d864f03c616248838dd918b2113c1638c748493191442e42438a1e188c32083530c3e1874159880484833f6c06c423d90ae284a11bc6231ce106467d881f708ce3c5201ac035032108be01a8720845b00d435a4211806a1aaa0e7c0350cf106e601a8236813f00d404f41a7806a40320c6c0350db101860308c168317381c29d8d948307041472082ce82fb120c525417b98ce209c5d04161a04a25ca05ed0cb0c42164c32991711fbe183c3069041017a1b840ff900f0a3e13248c283dd2031055e2478014828f17243cb411b8f9a046a064c0c90c9103e67bd842081ef19243ce86f700be036e324879d0dee3f0c4828a11020a344a060c5b707e5021e5808d8680c30184596406b8182036c715806b027e03e46bb406b818201ac06d8d7701ba1f346808d2901ee37fc0ab8d43028e069c351808705a60c348d741579c5604e407cc4fb1c6103de12387f7201e366a060c2a11b3502960ee8e9c810f1f3409f8d011b56021c694409d9c66152c70b408b855e3a8203dd1850c32170203cc579118501de2e5809c80eb46b47cc4073a29e290a01ac03500ea1e746f787e900e623140be407581161c24375807300ea01e481680770ff2351c0c185110316308a03bc08b0e1240b401a84390eae1bdc3b6807300ee01ec16882cb1ef603f42fe85ff0bf2205407c800d030614bc73d83410cbe0384252884081171c240bd808b02ae01cc1f291c901ed022e38480a50dd6030403a8079049d01ce0398035011a05840458c5a80e701cc0b0c07700f2030401a830d050603643ce870905e2213a039c035011a01cc045c77f0f3e022a039c03501820c3414180730bea17f422681ce80e700d4060830d050606343f4807b00f216d42e5807302c21e7406c416180ee01e438482f1108d01ce01a80c1061a0a0c32080730c46143c8588589220e084405e856908961e6465f8efb02c2206c2f8418d80f601e481f4161806a023403d80791d721a946ef40c182c200d40608fd70ae6023401d857d0fd105f601a862901b200d43248def0ae6023464187e882c3030406c8034818305f43ce816103721c2406081b103061c24375807500f20632060c709030605ec01a81130e121df462d80c1001a03dc7ef86070c0a3b5c01a40f78e121b1c03b8075205a03da0dcc79d0efa1c240ab818318b606e40604183a05a211a0abc7570e1201dc03d8183205a055a0dccca70e121bac03a807905ea06366a380a483071c240bdd02d106d0586311879d0eae1b1c03b807b00ea060c0bd86f70dd61b1c01a864500ee01d403c87f90316094c16885c701fa213c8dc8b8302c1062e3fc87570dee1bac03b807b00ea01e412982cb0cbe171c2ff884f094a372c1f2884083071e74384902c82f7128c42081b11fbe058607b883682af2e0442040f981ae20da07bcbc50fa50306816884e814b40b43fc408b83c6193201ac08b006a0304052822d0fbd030603b807902f61b147378fa705e23f1441e4035806a05f2052c08b00ee01e417887d28117022c03b8079208e214a045c035011601dc03d8075182233f407c8d5e811703dc0b084d30116055c06080a482af01dc03c81568117058426980f702fa022c0c1417d905a030603b8079208d022e07b817d02c22d7c1bd87fd0c7e0304310807700f601d403c86eb0e121d5c17884a3108212a412188210116211a0bec16116be01dc03c8d5282c301e40be8161037201d467b818d17d2062a0c1c07700f21fe48eb86331005058607b816109b2200a0b0c16109b220f20b0c17d02c21fa426c807700f20bc438687810e2218f403d8079086222ac2e385b3030616c4281808f0b96159c5c986f28307171c330416182c201dc03c84d90c622e3c41e416182fa06e42a28335045e060c0b080f8845f01d403c8cb50a9a33ac7f88cf082fb06e407b862100ea3efc39480c1211a08bc0be84ad048618f419a87e9047a3424677854d1a0508f607b817d09963efc0c5c18b165d08be2dc81b901ee03045b785ef047a00a43418f3f1e3906e607b81b9018203dc0dc822f1f2617ba117c1b901ee01dc03a85b9045e090466e422f837216e407b807700ea08bc66d82419cb617ba117c1b90b72)))) (q (q (q (ReplayFast.packedGroup 6 0x49c2e480fb141a3f0c37b87171ef2023c64480728203019c07dc92701f6130c0518985141a3f0c7bc86f50b8e39bc5478d0d1afa009207dc9270146261409390cf14ea10b426384c32325028e50680a3052a0aac2768a42814703ec0518a0d056e2a3c09381010be5047e17f8a4302170aac11941018ae63562051c067001e028a07dc187148628342648025027a035617c82fe8193191416590450dfe047c7e340bd801a2c1a043c08719c902be1008d9a815718bc315915511f2272404ec48700d1024676284fe809743bc0254057811a257444f8e630f91004e48585c711b9000e4128cd300ae164c00980030c7a02aa001c0910b26015c00980030cae1494224409180ae02f4271405780ae00540578137104a164c079914500064384329860d20821b8429e860b101e3e8435f8091054e202c05e80d5070a3d3c000837d059202740648923033e23e2057c0570b26451400190e10ca6183482086e10a7a182c7d086bf017a02440cd81430d3e02ba02bc5931f8202440018d690b26035480c80910006164c06a8cd319be066c7a786832352015c4d383cb1a1502be0d989208123164c2f940038006025c3068652800702bc076800f012e20944078303218202442f98cd30a7e194c31e8df1000605f2068c6371cf902be04b87e6800f025c0d1800701221cd42f84007801e0a0c04b86230606001c834850f012e02bc121812a815f37fc00082ad043e378a003c303180e001c32181ed0002092c18180071bfe1fb42a48e00815702bc80c40978156025c080853b01a2095c12f80c10bdd034604b810b020214dc31185bd02a617a433683eb04d902ae080853b0cd6099c1fc409781a2164c0078101012e03b429d81fb03fa16542b981e3030613241f081d3015633242c18b8d1df244a4249808f0992078c07e80fb032a134c25783dd0e723a5c5bd83f8832b03643d2876709fe071c39c418381a218a40f1809701b21e7437b80ed0f3639bc3ab85730d7a023c1208fc305960b4406d85ff0c22135c438859f093d058e7f583f281a3164c2c4824b0b2a15cc0688a0d146a34bc51140d18b12164c125800f0b2a15cc0688a4314d234bc52c40d18b2603b42c4824b0b2a15cc0688fc30df61de470f81cb129624ec01c850b0c6e154a068cfc30dee1c5c18885890b26092c076800f048e072c0ec409781da164c00781010b12404c00080d10506092c04b820b1382387c4da40d181a2162412640d18b2a04040fe81fb01a203b42b9862b0c921e740b190bd0b12404c000820b07c61bdc7e188ed00d226aa0b1c475090a122461889c30d162802068c0ed020214ec11f85892026164c0008595049638e40c18163056a03420c1c101217a0f8a0b1c04111fa047c0c189d88203164c23885951892365c23884928147290c0b18926812f092c10589c1039623f2007c2ab0bde45c4128800f188e024c60187e30329003e0078f49012e07a48364097855617bc2e5800f22e2165425f882504a20bd431180a90832042c04b866d00e2040429585e70145003e0078ba0836b12242418aa0801f003c146906d18ce06d418542558f9a0652129c28d209215b2007c2ab0c460bd4136810b0bde003c33683eb02a60fdc83682930615094617a82bc849f2c6c513424d81ae05144d881f19c8a3f0a0a2c0d301af035c54a81f1049a2adc0a280ed127242d4241824b19a600920f8c24d156e0514076893901ae2a5408280c914aa07c42648ab1039634f20f8c24d156e0514076893901ae2a5408284c50192295450f8715181e1bf455886cb0e921d9c220842503e1035e06b86ff0f4e093455b8145115240ac4568f3908ea093c2b9864d091e092a127c24d030a2ada06bc145049a2adc06b80fd0e2a287a126c24f04a209341254251828a094c0648a55049e094449c82f9152a18fc31085211dea2074012834b09c60d0c6cc8c1b1c1635ec82a4253a23e093e4ef84e90496032452a814522fe093c77f8fb715760d2c36b85c50992088c58f8938849f238c7db8ab084931bfc047866082ef447c0478146828b264c0648a55229e092438b40c9828a15cc06486530c1a00540ab808f152a093c55b817708ea3c7c29e83411b1624e47bf8254849f051406490e30b0a00920a2c14502ae03220a2c0c9049e05dc00a8475152a023c1298993028e2adc2888f7f0b2614f40a2893884a70bd454a824f02ee032400a84750c423b947bf8ab1030624e2127cabb049e095412990a9156d094e064815704a5095655d81770ff6264a129c2f502163ddc50f8a950192005423a84d11a8224e42808ab0849f05dc6ac8ab7098612ec49c8c2915610896112822882ef0adc50f40c98496094c55b8255049e277c0bb8f7b0dfe1e9c32580c90ae1093e12a8253156e092c127834b09b5093e0d8824f132509561258a9504a62adc1278993216a03b449c4253849609342744251952a072c082801b143d093e4548645049e043c12783611bc2094482289de84a3093c2668361127203643ce86f70a9e450455d8511047e2034558424f952a121486989df049b03643ce82498dee3f0c50f419f856a067c3c386fd1ef5067e05984810dee092c2c98bf682fb0a54124819f010a29540be89bf0da2245a0cfc2950492067c5a2847d13bd067e37782950492067c12584930506388c4158511161d) (ReplayFast.packedGroup 6 0xd0c57e8083926a0d8c865893e80f7000c49e407580062aba031c5950b9e2dd48348357101e1444171843680c3153467d403385a606040198a53122a3cd4042847f162a379c3ce879b0f4a1d5c3b381d114b641644fd40478e261d7c0dc821100b60b52019c047052a00cc8638e74808f18bc87a80338ae617ac2e585730c5e3eec7d4401f80ea007c03085f3008e0f1460b8c13006613ec5be406180c230740318da71815018e609800500c60e346044063808e199c3118625008a0da419887cd07e9018631080050c4a0184605839b00c5018631080050c4a018460483a700c7124c60b4061808e188c3128c4e80b30e8400240478cce181c0238059003e17bc20d8064808f01ec00f85ef008e0184302860300c60d9402c8c0507ca026a03dc4e300b101d600f85ee80c7007c2f985ef05222e8a030c01f0be617bc31180d102de253403a404780c2011c0028063073a0eb461c4063808e001400f85f30bde2bbc1ca83a115d2174c573405980b201ec00f85f300c62b8406580c316a22d541dc83bf1696020c5a340c3818604dc62a40c380f6305a031c07b008f007c2f785f30c4218946d38063000a18843128493008d02b62ad859a80b301ec00f85ef0be615cc31180591e96080480f8291015a034c5eb80ff018618843128a99003e330449d810515a62cac10e8b288187007c2f785db0c0a180c30486690c42181c14d80c31566232c12991b481ff18843118ab9157e231c51140d3803e034a056c01f0be617bc3118059129a034414880ad01a72bdc5fe821d17a902b623580ac81a3106459e40ad803e2fcc574821d1799016600f85ef00b201d40b78bbb08d62eba02cc01f0bde17cc02c855d00e9016600f85f30c42188c2cd805900f617bc03a8f1302de2ee41df8adb176e2eec5cf8b9b175e2eac06581af080233cc7c286de80f7304c2798c1880f307d44e9407580ea2b6c10e8b9680eb007c5cf40618de6199c0308cc480c7124c57940618e0e0fba00fc623003e08045d14037a33e37da019c135077a0f1409d8b411816305c2318060804b04fc0a087cd06f900160028033223e018a002c0790202049c01b808f000a29c45418075130617240124075800a28243ad892302f2042c51f403780c6000c01b4025995a009201bc005006e01d403c8a71025628fa03cd0cb00c501d601b812700c6432c031800514e2433c6a08982806f049c047803300c618fc00286212196194c491857319c2051c17c89828067018c86580051392034c012400580f218c400285cd020201d40934005800a00cc08480370f7e048201bc6f71f86282a019c631000a01e40318003024e15e4019803680eb1714790403780c6000c03a81268067018c0018127000a042412385450b9a17545208879141615e431882b719ae13b47ce80331dd21be414f81a5044a33cc01b913280eb42a43a58a0a80371514056400580c6042432d800500060bd415590970236006c80f85450c4201d403d8e8f099a29b46608c610002347410e8c6480f7018c6a0810880eb018c0018109000a196c84b82ab024e188474784cd00ea246c50082dd004901d6031801508ea042417a85050c6210a403a88ff020a05d41914005803600144f9885900c6000c09385050c62196c08486211d1e407c4a68fc30df61bd43b88701235a39246e98425068226dc41d863f147632e42148c5f146d006e00d865b0212151403d89f300c6000c09385050c623f0c37d86f50ee246b47248425068204442648d39037901ee0318003212e0bd4155819902363c4c43d401b91a20c346cc8f091b1900160318003203e253400d80630006049c318810900f2151433582f904c2099c12e8025070a001447f882f00f6138421581030dee03fc06841038f7e19ba068c5050eda1d5c1958eb70f1e392424f810305720ca4117407b80f62812002c5050c623e7415b8fc319ae1d2c0a786f90dea0d042e581c71cde46b406889db0ce61094026846508ae001448d407b87ca01ea00dc0630006049c28286310cb604243108e8f00c6188400d8ca71dca23fc48d891f11760adc21488348037018c3108ca71dca04f453681cb0036281209ec12b15e22802095c1cb004a047e08288ce8213018c0018079024e04246598631023e3ecc3a58960823f13b44b0411189c6342c6cc40e98c623c5410582b5238207dc5a28191166a175c2ea80e904590426084806302ae018c001806300f2049c100857903ae25f459f8ba51a2e04147d088de821301e44b781011966049a080c00300c501e6080865f00c6000c0938111021201e43b58e6f0ef63fdc03184b90cbe188458f83150cba282c5028497217d04260318003024e0adc32f81088223018c00181270cbe39e44b041099fc601e2080c10100c6000c09390250eea1bfc2bc8fc302ee26a2080c0630202000c09341018cbe0732031c10900c500d623f803481f71344051c2f901320c54051801f0c0a3e6c0ee8705034204445b340a3854a08e2039cc4921a5018e0518985141a01cc54380fb001e290c080892702aa072c031410181f6028c076898481f7028c4c28073024e03ec7238927141a134408f40fb941a2a1c012814b05ba4012051ca0d00e62a1c05180670976249c7e181550dea2294699904710ca2a3a051c073150e049c2e484bb1ef101ce05189850202)) (q (ReplayFast.packedGroup 6 0x24268805d0106447c7e08573011e42a418a809e8107006c4d681791842255a03ac2b50df1017600f805d00e6265c00d909909c6306c74740738006002202ec009053213b405a400980ea017400d807300120a0c5c18dc880bb01cc274800980e60174106805d0012020c1188073001a3b72041c00900ba171c039801b0482210c1158a2480bb006c02e8083013603b45124083801201cc06c879d0eda00346a6405d80e603643cd8e6f06923c42004c07301b21e9c38e879b1cde1e8c3bc879d0e120034169862900ea006c0b58083017a25d4403896709ce0c3c2f38f11035209e4067840f00ba069c5ad8f5f001207940ac82ee817b01cc06c801b01862e0c10680bc8187020c03980d90f4e1c7403a8a5f229e266a05ec79d0dee3f0c51240838036020c26780750942297c04fc01b05f20bfc51440838136020c512807301b21e7437b876d001a18a400d8a11212a2c5c24280bd0bfe3e0202ec2ed05e217f416182c102b21b0c360875f031a027c2ec805d0aa5026e1448072810703b400d4075803e006c17b8e8700e601d408980d90f3a1db40068d4d1ae628a203ac07501ce006a03aca2500ea007c00d807b85ee3a1a03aca0300e7007c00d84d100e60bdc336807504d2267203ac01f0036134403982f718a227f2039ca2b14c2006c0398179133901ce5158c2114c1011e07489988083082c077403b8686001200dc01b0076000c020893d008e279484c8c7c808f000c0e5911f1536047c03a4041803600ec020863f223e432c7e08ef5011e15cc002804700e604bc49540738686070c1b1893e808f2a440b889348083006c07c86f50dfe39bc02086611de23bfc11182c8808303e437b87170dea1c04737801b0b8a010415a8eff20f630b47618311061e103c0d7827f019e011c07485d88083006c77688f4803700ec001801b1226435452d804114be17143ca874500e60214082878914a101ce00d803b0006296c86a804114be171433086ff223e3dec4dd40418076006c0018a5b01ea297403989bb0082123c7bd8f150df610943b88b5d06823922020c01b010a006c03989bb0036244c082804080e7006c01d89f90006296c07a8a5d0a0a18c47e186f5235a447c544403b803601cc530807b010600ec06c879d0dee3f0c4fc40838036244c85a8085019a00142448bef21a61e743cd89bb0dee1d341658a51017e44fc2ff8f0b14b901ee00d8913216a02141418a5f011a03643ce90d70b8a296c21d837301ed01ce039807b010600ec06c87a50ece241488681cb1876286a041c08300f6241488681cb216a28440668005091239b43d287671182286a041c07b0106006c14180d90f3a241451490b50a9e28444b38091812e0612041c0910cbe130c041409180360a0c06c879d0ed2023404d85c51282072c0f18c370121026e00d828301b21e943b3893d03962abc0f188c080f73f0c37b871700f63f0c37b87170dea39bc58d831109ea3c4203dceed128501ce4a181cb0f722ad2020d03714a1006e00d807b0082003404d807309ba107a039c073013601ec020801b01b21e7416484d921ae003c2e28aae80e7007c04d82f5003601ec02080d90f3a1bdc0618c3700e6314426690608187006c03d84db0081026e065809b0186032e03d80410196265c6b989668197006c03d8041001a145c8398a248187006c03d80410c520034288806301b600141b084cd00f60104244801b017e03643cd874d0f3a1bdc4bf824f2282056c50d409b80f60104314801b001a03da041d135127901ee0ab808f21c6001400d8fc10ae601ec29084e32196051c0418a9120c22a744c3836d1b32385c4a681488107006c0ab90e3000a01ec0478fc10ae60d0c0e1808280f7026c03a80b50042041403d40b580062892039c2c909b241d450d40418082250c51582ab222e0bd463381c700e62a84271829b0117306c58e4073820a26ca020c04104962674515911700e61b6c5644073917e006c51580731586010412585111f861bec37a86dd1cde018c57a8005194615fc0458295055e089c1048263063e39a4465841c81171444382808b03d2101c2e5902881171abc288808b16de02d2039c041049627144ce4041933a28ac88b80410ab22b0a020ca2b01122b242e38f788037010400d80730186250c4f48ac3097a2a8415a80d3133a032c15a80050b4a0cac2e28777159223145d08c4d0495034e08285c91dcd032e0da83431b15030e0398041030224f485a8a9a80e70104039803b830227948228573011a00ec1ae40738082006c4f48ac300e60bd456191170186329c56440c39ef63b442e2879480e7006c4ce89e9222e4492020c01b00e627a415a800f133a445c061843b1456092c7528ac918d20102061c01b222e003c4ce89e912862a840318635000a06d408289e9056a3e0c2d28d8b0df61bf42e383410dba1de43a48ac9220e11045b4824b1c7217ec2b982290726154a039c629001e018c0028073011a41140468ef112ae279c2448bac80e7003c031801b0a2201cc1b0897f1bc241144d64073800a12245f7879d0e8601cc2b9904511ea21ac4e84073800a12245b48073068223d45df89d08037000c00d809b155e27947a6893c8137055c0018a9a8037055c04790e3000a026c4e890cb153a15dc0eb898705ea006a04dc157011e438c002801508ea) (ReplayFast.packedGroup 6 0x3f5c3cd8e6f01de3af203ac075017b040c05e407581de03e40478075050603643ce81090ed101d603a80090207023482b40f981de03e4024807a81f303bc06c879d0f3e1bdc07c8c8900122dc47e1810281f3036407780f902130a24081ca2f0b8e25a207cc79d011a1da483980c581de25a43ce86f701de03147e189fa81ef018c00340f184d23682077d16f020603bc07884e901b21e7437b8fc3144103be07b800501de171489e40ef89d203643ce8eb709d203643ce874301ee001476080ef01e21bdc00680fd1f86285c07c8c5281df13a406c879d0dee3f0c07741038b8a090427440ef89d2003406c879d01e200243b68d4d01de2882080c3850de63a6207fc2f9013d03de07b80f181e203fc27480d90f3a00345f683411d9204040048efd01b1040612d800901b21e6c737879d0eae1bdc43882cb0b9617fc75f85be81ef03dc02484e901b21e7437b876d001a35347e186111d6d03fe07f84e901b21e743ab86f7001a13240048bed06820c041f940ff89d2003406c879d07f203e61a08bec81ef13a406c879d0eda003407887eb0682221a070c0d90f3639bc00685e71e22415c2e580e081eb12bc004405580aa0022078c20d09d200346b9821b12c903be3cd8e6f09c23c42075cfc31425038628e800881bf3bac33940db95723f143df86f71f8628c2058c2f7016103467058e050936356a067c56507920012027c0d101b6037c0278a532152033c52b40dfa196033206dc0d114a6037c002858501b5037e024808e81b7197c25d800901a2294c4fb82b7162235641a0834314ae038404240bd8012197405e40d18006033606680d114b2034e06c800681a3296406980d114a50336066879c81a7296406d851101a5036e52c862903c6023474989f681a703445ba8a5281a332540669008819f27dc6b98fc314b21bec3b880cf1222134432d80f5163e058406b40cf93ee3f0c37a8fa7019e2b8c00440cf93ee3f0c37d87711ae6296407a80d71b9a3922066c6f71f8627da00fc01f2221032e00f8b628193007c0f940c3803e09da05ec01f1d1d02ce00f8d1a813f007c336409ba1da2422024c48b22da026c24687cb013e3ee446280488137026c64584cd06aa3cac11a8a8b031e123422886150f9602cc05e801f0606138c59b8d9c817b007c16c40b386aa13341f787cb19161234228842f1866185458e8265209102c600f8c508157007c805409b803e0d54266848d228621bc0868451022a183c30c861d0136207c0d687cb07de02ac2db823b1f7244647178b3a8157026c3e5886f022a123421784cd06aa114408687d12286276c0558fb9066603441e840ab813621bc1aa84cd07de0f7c3e5848d08a2186440f860f0c3a2f3c0498431167604c409d82e5195e376c0f48d9303aa3d1a04dc09b013f0d548a1848d099a077a04dc48d06aa1334228842f10de1f4404d83ef167630cc098813b017602e443b8c67060d026e00f8355091a1f442668f2b15fe114430e86190c2a183c10783db211101261aa84cd1675011e1b08005184e3b2a008c58d18d5001e0418645000a00440338047000e0124287809a80a313240044049808e020c3228007011a004403380050912027c8588589220e1b8402880df068207fc0f380ab00921932055c005099235448c284930de60ec204fc0830c8a011c003801100ce001404dc489011a18a432387a30ef2026c07880ab10d6027a04dc489011a18a4323879d0dee023c7bd82d101361d1c08285c711f502ae4738c3511b5027e3ce90a50137275c478854f12a501263cd8e6f0f3a1d0c37b879f0912002456c8b710186171c16582b513ad011e04186450092003c04b8dc70606011c6ff4049810619140088067017a08fc00480050912026c2c485730156191c2888049013e020c04d8589017a1bb47928ca30c8a0044033823f0012001424485730156191c3d287670f3639bc3d187790f3a1d5c37b8511011e02cc43888a1147a203465e85d70b960e341d285fb181a30042a9900f20220f4c02d80310086318c0b384a2813f020c04d8589017a19140088067047e002400284890ae602ac323879b1cde1e743ab87430dee027c56c85cb18020f4c73280b0817b020c0088005091219140338511013615cc2c480ab0c8e02f4004880d0bfe0322061cfb712a502f6041809b0b121444587853b0c8a004400283e5200639843e689cc813f21c4004409b8106371c0418b690a22001458780df042900460418011013e162404d851118463c94651853b016b001426685830a550046041809b0c8a019c05a84cd002244ac14040b58506020c04f85891eae40a204fc01f01063764322809b00ce217c7a986e10312027c30c86130c1a32e4008409f8fce020a04dc0830c8a001c04b8188810713a403dc00509122fbc091879c80eb007c7ef4073803e01ea023c0050afe00142c3824a803714ac00240098036002403a8047007f3e8400a82f70ba200fc0a08f2d0639011e023808314ba01d4002807314a2138c26c836d1c2e07146cc4083a196002203ad0e3001101760ce868904d9011e004805d0106026c03a8d230b9217144cd80f5008d01d604182d700e9026e004808305a60c3400d84d105f22c7c3ee83031dea03ac092408380ba0024041911f1f8215cc047814709c6148404d82010692366204dc01f0036))) (q (q (ReplayFast.packedGroup 6 0x395c07c8111011505de7e1816f05a105860e5806281a3034409a8c7282bb0584639813d1c2e357424d8e1082ab138406b413182ba04c40aa8c9682bb057464e416782ce347a0bac115192505c67038c97028e384a06dc5f701b505be0318105010505ae74c803282c3058470e416798ca051c6904165839e1a620b0ce290936358207ac0eb01e9057e092812313d5057609e8e2a82b703c40288cd1001203d40148be682b313640879050800b0e340024155872e00120a9c3950009051e1c98004827b0e64002413b873a001209ac3a5000904c61cf800482570ea4002412787360012092c57f0009048e2c2800482430e44002411b871e001208ac3ad000904461b68004821f11f40024009896a0022078c3e5001103be265800881d7131c00440238cba0022007c00f00450386001810e819f11dc0b240c189660012056c4c11959024e04980e1011e0d8411f8033085a222c07e865f087603bc0dd80fb07a642fc60a877e8127001c04780e10cbe03bc02480050b0a231c58882070065022e06682b700a631246c5404b921213b448b402d877605a200fc01f00be0aac007802d0126022a016c06d003e0bd4155800f009600b454085ef1b1217ca049c06d003e124a02fc2f5001e017c12a408b8bde17cc05680ce80db06c427180eb05ea022a00fc01f006601b40498305003e00cc036809301723d240bd40939e921272036c2ab0bde007c019800f188e024c03680c0803f0bd400f811101720aac82485ef08361a9c15585ef001e001c2f98573062e172c07880fb0f8618c4075867680db0d64036411181e20aac2f7859d10ce41b2078c59122e1035604884cf0066001c2e280f101aa0442089c15d0011044606686331f8a3df43e08009085a460206ac4cf01a903c607885070b8a031402782b709b218cc2678fc5106a1f042129100821b072c0bf40db8f7e19ca003c00701b5042e00389e28213001c4bb4103800e2cc201cc007007103ee003824a81f3001c6ee40f7800e2022077c007150903ae003829a81cf001c4d040e5800e391a070c007222d036600388b281a7001c54c40cd800e288a062c00713fd02fe00388ea817b001c4e040a5800e263a04ec00712f5026e003896c811b001c4da4083800e2862040c00710a901ee003895e80eb001c48c4063800e243202bc0071329014e003893a806f001c499403599120022019c007146a07c455f401d8426330a006c42d0011001e00e800d01f6001a009c4d9009d003601a8033003a004c00380ef001a28b415b8ae500e6298a006c00d214a37ba006c033001a004c07789af03de27aa01ac033001a004c0778959133d00ce322801d1706001a006c01d000e19145c180d90f3a1bdc7e180ef000e007426880b1006603640068013145a2114062823d143a03643d2800d0f0e00d2019c01d0066003400980070c8a0394100804900a6166c0354033800e007432280e5001a004c024815f00663d841bc81b6806703bc88980130c5219142cd80050012426427184bb1cb23b1c0358cc6803b001c00e851116ea007401b8097003a00dc00780050b0e001c00e818900263f5c3d3871d0f3a1d0c244808f0a222da458783410c8a015c24980851cae3bb4494401d802603bc019801d156e27742be8e3500ea01a200ec037003a137441f4033803a00cc0038443006d00ce06c879d0dee03bc00e8007006e040c06c87a50ece1e743ab87430dee03bc0198a9314261c548cf81d1030e0022019c0ef08a641d450e401d803a03bc48e80d90f3639bc0778ebd0f4a1d9c0778ea90986072c031401d81de00cc4ee801d002603bc6f789ea80bf1f3437780a480af38fc21f8009084a020201bc01301de015c02f80370afa251485a8aa2806f017c02b80ef000e191401b90452252038403c4069926e041454940639876287202fc05704020124069879d0dee1914009859b059a03bc0038fc305a203f45b28049000a0e0c5168da506da287202bc0f701c2001a009c057002603bc00388c500f5015e06c80070bb63974004879b1cde135c78840138112001e02b8083000e03643ce86f70026017c02b404d86b6312c0268be08027004c003c06900ae003c00380f71d122dd2009c05700d2003c06c879d0dee023c0468063000a3f0c0098768811b1914073406980ae01a405e808d012e061402b80bd050603643cd8e6f013a033448580bf0136136448140cd813a01a432f828301b21e943b390b5010a072c61d8a0e813b0a24141408d850603643ce86f700c600140668fc300270234009809d12c6171c50b40cd850603643ce86f700bd02f602b8083897e191403382f3017a173c687880f0dc21454813802e80d30a0c120828301b21e7c0478b7100d2002203ac049000d01a602b804906c2131c2c1804680af023403a80f90986033402b8083011a03bc084902080af012403a805701b21e7437b81e301de0234075806902073f0c48340eb81de1e7437b80ea80af078c0668075011e023402b9020819b01d407780cd02062a940778947011a3f5c3d3871d0f3639bc7768a65055606c45fa80088207033407780750391033608581030012197404681e3019a0bd4264809e819b130c7eb87a70e3a1e943b3879d0e121bdc3229021021a3bb4066410d898603bc26c883f187641442d091ed13f5042e046807501f3) (ReplayFast.packedGroup 6 0x1c87180270046048c0238049009e08045a682f500be0aac6488c611bca0874000404f800e438c09180470092009c01180151b1e3c9c64681071b22365409e8c7b028212dc02287cd1e4631e2024c00721c600541a0803b009201340a0813f0f9a04e46b38d1719ca170c69a404d98f604d46ca4049800e438c100894d00be052400d4047a2e202ba01fc03b037d00e60118068806f14d411b4029800e00a401f40359ade381c27b8e0a8053001c7d08599005100ce003801508ea319c0e388a6805f319409e8d208053001c3058652804f432c003402382ae001a00fce0f1c5a001470d40138432085c05b8029025900461058154801f001c2c78386801b194400340098006001e00480070122003a004c007003e00240078049099a013c21d800d01f636a42708a6b0222385a004c009001b001c007856b01d6008c00f80e101550026003800f001215ac1b08049099a197c00685c7006610ec0708a6b09ae03ec2c1801100720a6408681cb01fa0c4c68a871b08ea2f42008c007001e0d8402481890022392c65d81351ca1003600780570c661384003856b009210ec07080fb017e056408787650ea2009a004c009001a4284066400d800e003c85080d9018e038402940098012015c04d863309c2037a004c093000e003c610808101c1001e00f8009001a001c0278075124a0312003c00d001e002426b8049000e004c57880cc8027024c4928034800f004c006800909ae001c0298063085618cc15b8fc5106a1efc293852317d9004e00680090126004c01790a100a5002600f800d0126003c024800902120314066803582c2043c4484009803e00340498007001e002431982e9009e014c02e8065044500260078009029e1c6438887c70cc219cc2e284d3008e00ca017c0930f7a031c0b04013803e013c03a814b01890036017800d001e004c02685dd03f1004e0078049001a00bc57a8101002629ac26b8e16805f0034250800e801b003c024803301aa001c2e285070026003c01780cd0212043c01a800d221e0d043f2853106e2310201acb710ea2146a017c5c5005e223c14b8056805f0adc007800d221e0d043f2401380aa004c00784cf01460352009c00700aa01b42e48013006e01cc00780cd022203ec04081091f62023425d8023001a443c5f180b3069e00d40178ce702260b1a039c7970242076a009c06d056e2b940368037000e3f0c37a8e6f056e172400f804f022203ec03981211ab200cc00f84310bb6004c39481ea80e7048c588406d813607c402b4055803e0154049806d01ce01cc04e80571d2218cc14a90c71e4101ce02a806d0066001c283800f0092024c091882280db024c003807300da01dc81280fa80ef001c2e48e9907a603c426b90f301b63a12036c00f0092015c03681110c661d8407d8e6f1d3219cc26b80f080e71dcc3b3876f0126001c1e6806d801e012400f809d00ae056405f405580aa003c0248123000d01560078049012601b406680630222015407d406d8126001c007807301ca01dc03683090eba19842e280331d3201741e9845880ef007c007804901f6044402783090f8e01dc7464073800e01cc32d88c7006501ce58e800e80db007c007804f000e231c7e180330dea1d548f3805c80ab007c00780cd0c660314024805509c219cc3e2876702b1015600780cd0c66001c0048055008e42a40194055819a18cc00384d316be1a342e2816a8013003c00684cd00aa002426980f10d1a01962e2803280bb05cc0264035801a030c03f91ef00a9007e00f800f00da10ec024805d0c8216ec01a803300ca001a02ec05d003e003c21d80070b9201ec0198e9900e60f4c07880930216135c617407b801e007c21d8007009200d4032c12321510176007806d003e015c02e83f10b120d9c5fb820300f50176007806d00ae007c2668049013601740738e9900e603c416e80be806b003c04984bb0069017615b800702463de46ac8093016200ca026c4cd001a03c4032804781e2020a00fc01f00ba003c1b080951ea6022c02684cd0b06011c007409580ba11c4007408b801e017404591b8804f0444013408b801e0174045853b0b2a3c941c280b481170174726800e8107003407a405d801e01b4024859b059a02ba01bc049001d008605b8ef6801f008400780368043003c0108082806f09247e14021815a0332009c0bd00263bfa007c037001e001c2e4809b014a008402b4037801e001c2e28033003e00dc02e8063019a031404180898396047a02ec083239203dc58280f0806f007c01b804f02f2025201bc01f011202143dc8fc50442071c0e587bf052a00dc072870909a2026402e4089801e001c010c65f056e1364067400f811200cc2e3800f01da217404d8bf101f5003e00780950116003c0448033012a008483480fb10962fc40b74095819a014c0698245009d0086010808b806e019e0978084804300840f88062804304143c480210e8603143b18158801f022401985c7003e026c02b80a5001e019c08180208113178c6248b830116144404480370106034c0bb82dd0c66136437a80f102b61d3474c842501f211ba044c08b1706022407d86310bc631242888097019a014c04a844501e20d046e58540812f0444425816f09b23f0c89891dc8117144407680970bc6022429e8af91892124c07d8341024a)) (q (ReplayFast.packedGroup 5 0x3cc09b8133027200a4011800914d600ac0cb80551a4e0044007402b80360fa40ae4023870a0e1c01580b902590036013800500a6008c26880390ba2002407f82010066000c80d887b00be01ec0064039800a00a4011805300121f3401c4023800a00a4011402d80663632011c009004e00b4022800f007a0134011804301d224ba01ed0370082035a007c08f007a057c01f800f13ba02240244045805a009c07e804500ab000402c8055007a01e40af803b00d638345a6811c80b3001423a857300aa00f403c8059007604145f688f30e9e044431986a880b3041447c405584160512022c219042e029c032801718ad00b60298004801f24dc81b88f6801b37d409e8c8e800b00b403b8005001a01540018153001e1b94005806f09e6385a007c15300b2011402780551c06003c2ba8df280ef003403f8054800b00340168055008a013c04085ef1b4e000c70a8077000a38243728f331bf5020602a802d000601dc06e84b700e2382400c8005022d01fe03b800280f72ef458583ee80ef01ec03b800b02ea385203dc07b00b20454648407b9c1204d464c407782a604f464c407580c60b82025cc77027a35c201bc119006e256a00ac015009501ce00a8e7280db005465440079f82001a034c37f000d019e00a85e080cb005474b4063802a46da02fc0151ad1017600a8b3880af005478440558cb2001a029c491000d013e31f8006809b00540424049802a26f2023c0150561011632a80068087008c496403d804623c2019c0150605000e00390e3000600f47094003802a001c01986f3008601140008d95091e000c05d80a90542325c7e08d83043a058c6f54043802a000c6748df8807b001c6ca800301520a8464b8033091e0dac098814702e2062c5a64003800e000c00380450002016c6ca8033091e2d344a682011c0e3acc1238e1300360c9c09c813f0f9a05040218d3f1a4a33fc6ba820501c600f45b581e102c901160038d95219614ca01ccb87008a323408381c1114500ce00386511c4e00e40238033192d011e00380390cb2003c1c280a91a2100e67098007002a389c0938e2b0276325c08d8e070caa1b9431f91af1bf100ce0958f271c0d00b687480068053123c0034023802a019c00a80850396387c5074015800e000c00390e3004e00a40118049002a3f04023812502be035c4a28f4d15450056003804921c6009c014801508ea008c019802d06823c9c6468d910d7e345c01c8111128a2bf4551402d800e00cc01390e3002a363c02681411b2a00146c8802d1e8d01360268d8e8067001c011808f21c600a4100901f169a253402f8cc10292059c01980388093) (q (ReplayFast.packedGroup 4 0x1c00480030016004a001c0050012003409480530002174400d800f000629ac20980511cd60fd4065805e800700140018008801f0034004812909d60014001c001026e001402980030096003c09e8f40801f13dc70b4009800a014c00080290012006c0608387070a046403381428013003400280530002001c2e88029009e003c0a1803709a2027c0c9800d000a014c0008007009e00a42e8800f028600dc451833100122d5a007c00d001e00540088fd305c10056162861d009e03248ec8b48801f003402782e705ca0a3c0314001801a001409c816d00a61f34027800105c20b9443b8c451e26185c162806923b2029c05b802104d601c400c85bd07e62e1c05086e88003003c002805300ae01740398387000a014c3e6800d027205b41358071002e0024027828505ce32bc00080310032050401483f3170e001c74d802503561ba41fc8b6f002a17a42db814d010e00d4472803b11c10056001805b0bde007c14a804704fe091c00a815100c1004e00181690de636a403e805113220342008c00d00220012007c009001d004609b8074801f00140148053001a013c5a6894d1e960e1400e801a801b00140298027001a0014009813900da04cc01480230012003c008805501de03fc100802c802300bc001400f804e003400280130002) (ReplayFast.packedGroup 0 0x4e003400280530002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29293 : (runProg 6 (evenMask 217) (s29293,get4 s29293 0) p29293).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1.H1 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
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
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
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
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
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
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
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
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4373 := (m.poolC true [28, 35] [2] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4497 := (m.poolC true [35, 52] [2] 0 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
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
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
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
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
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
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h18 h20 h26 h28 h30 h31 h48 h63 h64 h76 h84 h90 h92 h93 h102 h104 h107 h120 h127 h128
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u38 := (R u102 Z1924 102)
  have u112 := (R u48 Z2454 48)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u118 := (R u126 (R u120 (R u102 Z2812 102) 120) 126)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s29293 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4218 u107 107),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z5522 u93 93),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u7 Z1986 7),Z6528,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R Z7740 u28 28) u31 31) u92 92),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4508,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1158 71),Z5681,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2250,(R (R Z6801 u18 18) u104 104),Z2250,Z2250⟩,Z3321⟩,⟨⟨(R u26 Z450 26),(R Z4969 u93 93),(R u26 Z450 26),(R u26 Z450 26)⟩,⟨(R Z1600 u93 93),(R Z6046 u18 18),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R (R u48 Z2480 48) u64 64),(R (R Z6999 u28 28) u92 92),(R (R u48 Z2480 48) u64 64),(R (R u48 Z2480 48) u64 64)⟩,Z3572⟩,⟨⟨Z679,Z5250,Z679,Z679⟩,⟨(R Z1813 u107 107),(R Z6316 u31 31),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2680,(R Z7501 u18 18),Z2680,Z2680⟩,Z3806⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4340,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u20 Z980 20),(R (R Z5555 u93 93) u107 107),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R u48 Z2048 48),(R Z6572 u31 31),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R (R Z7756 u28 28) u92 92),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4598 u107 107),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1206 u56 56),Z5766,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R Z2318 u61 61),(R Z6849 u31 31),(R Z2318 u61 61),(R Z2318 u61 61)⟩,Z3380⟩,⟨⟨(R Z515 u12 12),Z4996,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R (R Z1657 u92 92) u128 128),Z6090,(R (R Z1657 u92 92) u128 128),(R (R Z1657 u92 92) u128 128)⟩,⟨Z2560,(R (R Z7130 u28 28) u92 92),Z2560,Z2560⟩,Z3632⟩,⟨⟨Z704,Z5301,Z704,Z704⟩,⟨Z1829,(R Z6360 u18 18),Z1829,Z1829⟩,⟨Z2723,(R (R Z7547 u18 18) u104 104),Z2723,Z2723⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4391 u93 93),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1073 u93 93),Z5594,(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨(R Z2159 u58 58),Z6652,(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨(R u121 Z3059 121),(R Z7791 u31 31),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u7 Z335 7),Z4674,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u57 Z1253 57),Z5823,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u62 (R u48 Z2360 48) 62),(R Z6876 u104 104),(R u62 (R u48 Z2360 48) 62),(R u62 (R u48 Z2360 48) 62)⟩,Z3446⟩,⟨⟨(R u76 Z590 76),Z5032,(R u76 Z590 76),(R u76 Z590 76)⟩,⟨Z1712,(R (R Z6194 u28 28) u92 92),Z1712,Z1712⟩,⟨(R Z2611 u118 118),(R (R Z7254 u28 28) u92 92),(R Z2611 u118 118),(R Z2611 u118 118)⟩,Z3707⟩,⟨⟨(R u71 Z749 71),Z5441,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1859,(R Z6400 u18 18),Z1859,Z1859⟩,⟨(R Z2770 u118 118),(R (R Z7594 u28 28) u92 92),(R Z2770 u118 118),(R Z2770 u118 118)⟩,Z3883⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4452,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1113,Z5630,Z1113,Z1113⟩,⟨Z2197,(R Z6722 u31 31),Z2197,Z2197⟩,(R (R u62 (R (R (R Z3194 u30 30) u58 58) u61 61) 62) u64 64)⟩,⟨⟨Z387,Z4927,Z387,Z387⟩,⟨(R Z1388 u92 92),(R (R Z5990 u28 28) u92 92),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u63 Z2413 63),Z6939,(R u63 Z2413 63),(R u63 Z2413 63)⟩,Z3519⟩,⟨⟨(R Z646 u93 93),(R Z5223 u93 93),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R u102 Z1755 102),Z6248,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨Z2649,(R (R (R Z7357 u28 28) u92 92) u104 104),Z2649,Z2649⟩,Z3758⟩,⟨⟨Z811,(R Z5477 u107 107),Z811,Z811⟩,⟨(R u102 Z1902 102),Z6464,(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨(R u120 Z2857 120),Z7686,(R u120 Z2857 120),(R u120 Z2857 120)⟩,(R Z4088 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4224,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z917,(R Z5527 u93 93),Z917,Z917⟩,⟨(R u7 Z1993 7),(R (R Z6538 u28 28) u92 92),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2953 121),(R (R Z7744 u28 28) u92 92),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R Z269 u38 38),Z4559,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u71 Z1167 71),Z5693,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u48 Z2259 48),Z6811,(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3333⟩,⟨⟨(R Z462 u12 12),(R Z4974 u93 93),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R Z1604 u127 127),Z6056,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u57 Z2516 57),(R Z7008 u31 31),(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3591⟩,⟨⟨Z685,Z5271,Z685,Z685⟩,⟨(R Z1817 u107 107),(R Z6330 u104 104),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u120 Z2693 120),(R (R Z7513 u18 18) u31 31),(R u120 Z2693 120),(R u120 Z2693 120)⟩,Z3825⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4356,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R u20 (R Z994 u18 18) 20) u28 28),(R Z5562 u93 93),(R (R u20 (R Z994 u18 18) 20) u28 28),(R (R u20 (R Z994 u18 18) 20) u28 28)⟩,⟨(R u57 Z2089 57),(R (R Z6584 u31 31) u104 104),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u63 (R u57 Z3019 57) 63),(R (R (R Z7760 u28 28) u92 92) u104 104),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4604 u107 107),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1222,Z5779,Z1222,Z1222⟩,⟨Z2332,(R Z6853 u31 31),Z2332,Z2332⟩,Z3386⟩,⟨⟨(R u76 Z525 76),(R Z5012 u107 107),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R u1 Z1666 1),Z6118,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2572,(R (R Z7135 u28 28) u92 92),Z2572,Z2572⟩,Z3642⟩,⟨⟨(R u7 Z714 7),(R Z5419 u93 93),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1833,(R (R Z6368 u18 18) u31 31),Z1833,Z1833⟩,⟨Z2735,(R Z7555 u18 18),Z2735,Z2735⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4400 u93 93),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1079,Z5611,Z1079,Z1079⟩,⟨Z2166,Z6664,Z2166,Z2166⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z7799,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z339 7),Z4687,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R Z1282 u90 90) u93 93),Z5833,(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨(R u126 (R u102 Z2382 102) 126),(R (R Z6891 u28 28) u92 92),(R u126 (R u102 Z2382 102) 126),(R u126 (R u102 Z2382 102) 126)⟩,Z3454⟩,⟨⟨(R (R u76 Z596 76) u92 92),Z5049,(R (R u76 Z596 76) u92 92),(R (R u76 Z596 76) u92 92)⟩,⟨(R u102 Z1739 102),Z6204,(R u102 Z1739 102),(R u102 Z1739 102)⟩,⟨Z2620,Z7300,Z2620,Z2620⟩,Z3713⟩,⟨⟨Z772,Z5449,Z772,Z772⟩,⟨(R Z1866 u104 104),(R (R Z6412 u28 28) u92 92),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u62 Z2790 62),(R Z7599 u31 31),(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z3927⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4477 u107 107),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R Z1124 u118 118),Z5648,(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z2204,Z6741,Z2204,Z2204⟩,(R u126 Z3206 126)⟩,⟨⟨(R u1 Z402 1),Z4933,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R Z1392 u92 92),Z6002,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R (R Z2451 u112 112) u127 127),(R Z6955 u18 18),(R (R Z2451 u112 112) u127 127),(R (R Z2451 u112 112) u127 127)⟩,Z3525⟩,⟨⟨(R Z651 u93 93),(R Z5229 u93 93),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1762,Z6264,Z1762,Z1762⟩,⟨Z2661,(R Z7405 u18 18),Z2661,Z2661⟩,Z3763⟩,⟨⟨(R u65 Z843 65),Z5486,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u102 Z1957 102),Z6484,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u120 Z2911 120),(R (R Z7691 u28 28) u92 92),(R u120 Z2911 120),(R u120 Z2911 120)⟩,Z4103⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4247,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z961,(R Z5543 u93 93),Z961,Z961⟩,⟨(R u71 Z2016 71),(R (R Z6548 u28 28) u92 92),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2957 121),(R (R Z7748 u28 28) u92 92),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u102 Z288 102),Z4571,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R u71 Z1174 71),(R Z5753 u107 107),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u76 Z2288 76),(R (R Z6840 u28 28) u92 92),(R u76 Z2288 76),(R u76 Z2288 76)⟩,Z3352⟩,⟨⟨(R u76 Z477 76),(R Z4982 u107 107),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),(R Z6066 u31 31),(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64)⟩,⟨(R u121 Z2538 121),Z7061,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3596⟩,⟨⟨Z693,(R Z5277 u107 107),Z693,Z693⟩,⟨Z1821,Z6340,Z1821,Z1821⟩,⟨(R u120 Z2698 120),(R (R (R Z7524 u18 18) u28 28) u92 92),(R u120 Z2698 120),(R u120 Z2698 120)⟩,Z3837⟩⟩,⟨⟨⟨Z35,(R Z4375 u93 93),Z35,Z35⟩,⟨Z1032,(R Z5575 u93 93),Z1032,Z1032⟩,⟨(R u121 Z2119 121),(R Z6596 u31 31),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u63 (R u57 Z3029 57) 63),(R (R Z7764 u28 28) u92 92),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4615 u107 107),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1229 u84 84),(R Z5791 u107 107),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2344,(R Z6858 u104 104),Z2344,Z2344⟩,Z3415⟩,⟨⟨(R u76 Z574 76),Z5017,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u65 Z1692 65),Z6138,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2585 u18 18) u58 58),Z7196,(R (R Z2585 u18 18) u58 58),(R (R Z2585 u18 18) u58 58)⟩,Z3651⟩,⟨⟨(R u71 Z733 71),(R Z5426 u93 93),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1838,(R Z6376 u18 18),Z1838,Z1838⟩,⟨(R Z2743 u61 61),(R (R Z7568 u28 28) u92 92),(R Z2743 u61 61),(R Z2743 u61 61)⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4408 u93 93),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z1098 u18 18) u30 30),(R Z5617 u107 107),(R (R Z1098 u18 18) u30 30),(R (R Z1098 u18 18) u30 30)⟩,⟨Z2183,(R Z6680 u104 104),Z2183,Z2183⟩,⟨(R Z3118 u128 128),(R Z7824 u104 104),(R Z3118 u128 128),(R Z3118 u128 128)⟩⟩,⟨⟨(R u7 Z343 7),Z4696,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R (R (R u26 (R Z1314 u18 18) 26) u28 28) u30 30) u58 58),Z5864,(R (R (R (R u26 (R Z1314 u18 18) 26) u28 28) u30 30) u58 58),(R (R (R (R u26 (R Z1314 u18 18) 26) u28 28) u30 30) u58 58)⟩,⟨(R u126 (R u102 Z2394 102) 126),Z6920,(R u126 (R u102 Z2394 102) 126),(R u126 (R u102 Z2394 102) 126)⟩,Z3470⟩,⟨⟨Z605,Z5210,Z605,Z605⟩,⟨(R u102 Z1744 102),(R Z6214 u104 104),(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨Z2635,(R Z7323 u31 31),Z2635,Z2635⟩,Z3719⟩,⟨⟨(R u76 Z785 76),Z5465,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R Z1870 u104 104),Z6428,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R u63 Z2839 63),Z7630,(R u63 Z2839 63),(R u63 Z2839 63)⟩,Z4064⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4490,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R Z1128 u118 118),Z5667,(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z2213,Z6757,Z2213,Z2213⟩,(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64)⟩,⟨⟨(R u65 Z422 65),Z4956,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R (R Z1471 u30 30) u31 31) u61 61),(R Z6012 u104 104),(R (R (R Z1471 u30 30) u31 31) u61 61),(R (R (R Z1471 u30 30) u31 31) u61 61)⟩,⟨(R u48 Z2458 48),(R Z6973 u31 31),(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3534⟩,⟨⟨Z656,Z5237,Z656,Z656⟩,⟨Z1779,Z6284,Z1779,Z1779⟩,⟨Z2665,(R (R Z7446 u28 28) u92 92),Z2665,Z2665⟩,Z3780⟩,⟨⟨(R u65 Z851 65),Z5504,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R u102 Z1972 102) u104 104),(R Z6500 u31 31),(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,⟨(R (R u120 (R Z2929 u104 104) 120) u128 128),(R Z7701 u31 31),(R (R u120 (R Z2929 u104 104) 120) u128 128),(R (R u120 (R Z2929 u104 104) 120) u128 128)⟩,Z4115⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4322,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z968 u84 84),(R Z5549 u93 93),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u71 Z2022 71),(R (R Z6558 u28 28) u92 92),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2961 121),(R (R Z7752 u28 28) u92 92),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u102 Z293 102),Z4584,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R u20 Z1193 20),(R Z5759 u107 107),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨Z2304,(R (R Z6844 u28 28) u92 92),Z2304,Z2304⟩,Z3372⟩,⟨⟨(R Z491 u90 90),Z4989,(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1640,Z6080,Z1640,Z1640⟩,⟨(R u121 Z2547 121),(R (R Z7097 u28 28) u92 92),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3616⟩,⟨⟨Z700,Z5287,Z700,Z700⟩,⟨Z1825,(R Z6352 u18 18),Z1825,Z1825⟩,⟨(R u120 Z2709 120),(R (R (R Z7528 u18 18) u28 28) u92 92),(R u120 Z2709 120),(R u120 Z2709 120)⟩,Z3854⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4384 u93 93),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1053,(R Z5589 u107 107),Z1053,Z1053⟩,⟨Z2136,(R Z6634 u104 104),Z2136,Z2136⟩,⟨(R u57 Z3033 57),(R Z7780 u31 31),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z331 71),Z4636,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u57 (R u26 Z1244 26) 57),(R Z5805 u107 107),(R u57 (R u26 Z1244 26) 57),(R u57 (R u26 Z1244 26) 57)⟩,⟨Z2348,Z6865,Z2348,Z2348⟩,Z3427⟩,⟨⟨(R u76 Z581 76),(R Z5024 u107 107),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R u65 Z1701 65),Z6176,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2596,(R Z7218 u31 31),Z2596,Z2596⟩,Z3689⟩,⟨⟨(R u71 Z742 71),Z5433,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1852,(R Z6386 u18 18),Z1852,Z1852⟩,⟨Z2764,(R (R Z7590 u28 28) u92 92),Z2764,Z2764⟩,Z3879⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4424,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1104,(R Z5623 u107 107),Z1104,Z1104⟩,⟨Z2188,Z6696,Z2188,Z2188⟩,⟨(R (R Z3123 u92 92) u128 128),Z7830,(R (R Z3123 u92 92) u128 128),(R (R Z3123 u92 92) u128 128)⟩⟩,⟨⟨(R u71 Z363 71),Z4716,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R Z1364 u28 28) u31 31),Z5972,(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,⟨(R u63 (R u48 Z2407 48) 63),Z6926,(R u63 (R u48 Z2407 48) 63),(R u63 (R u48 Z2407 48) 63)⟩,Z3503⟩,⟨⟨Z621,Z5216,Z621,Z621⟩,⟨(R u102 Z1751 102),Z6228,(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨Z2644,(R (R (R Z7353 u28 28) u31 31) u92 92),Z2644,Z2644⟩,Z3737⟩,⟨⟨(R u76 Z796 76),Z5471,(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R Z1895 u38 38),Z6452,(R Z1895 u38 38),(R Z1895 u38 38)⟩,⟨(R Z2848 u56 56),(R (R Z7649 u28 28) u92 92),(R Z2848 u56 56),(R Z2848 u56 56)⟩,Z4076⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4497,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1139 7),(R Z5674 u107 107),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2244,Z6787,Z2244,Z2244⟩,Z3317⟩,⟨⟨(R u65 Z431 65),Z4961,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u126 Z1546 126),Z6020,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u48 Z2469 48),(R (R (R Z6992 u28 28) u31 31) u92 92),(R u48 Z2469 48),(R u48 Z2469 48)⟩,Z3566⟩,⟨⟨(R Z675 u30 30),Z5243,(R Z675 u30 30),(R Z675 u30 30)⟩,⟨Z1790,Z6304,Z1790,Z1790⟩,⟨(R u20 Z2670 20),(R Z7457 u31 31),(R u20 Z2670 20),(R u20 Z2670 20)⟩,Z3789⟩,⟨⟨Z859,(R Z5513 u93 93),Z859,Z859⟩,⟨(R (R (R u102 Z1976 102) u104 104) u118 118),(R Z6514 u104 104),(R (R (R u102 Z1976 102) u104 104) u118 118),(R (R (R u102 Z1976 102) u104 104) u118 118)⟩,⟨(R u57 Z2941 57),(R (R (R (R Z7736 u28 28) u31 31) u92 92) u104 104),(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R Z4199 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4219 u107 107),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z913 u84 84),(R (R Z5523 u93 93) u107 107),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u7 Z1987 7),Z6532,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2949 121),(R (R Z7741 u28 28) u92 92),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4554 u107 107),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1161 71),Z5682,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u48 Z2253 48),(R Z6802 u18 18),(R u48 Z2253 48),(R u48 Z2253 48)⟩,Z3322⟩,⟨⟨(R u26 Z457 26),(R (R Z4970 u93 93) u107 107),(R u26 Z457 26),(R u26 Z457 26)⟩,⟨(R (R Z1601 u93 93) u127 127),(R Z6048 u18 18),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨Z2507,(R Z7002 u31 31),Z2507,Z2507⟩,Z3574⟩,⟨⟨Z680,Z5253,Z680,Z680⟩,⟨Z1814,Z6318,Z1814,Z1814⟩,⟨(R u20 Z2681 20),(R (R (R Z7502 u18 18) u28 28) u92 92),(R u20 Z2681 20),(R u20 Z2681 20)⟩,Z3809⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4348,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u20 Z989 20),(R (R Z5557 u93 93) u107 107),(R u20 Z989 20),(R u20 Z989 20)⟩,⟨(R (R Z2053 u38 38) u56 56),(R Z6576 u31 31),(R (R Z2053 u38 38) u56 56),(R (R Z2053 u38 38) u56 56)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R (R Z7757 u28 28) u92 92),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4600 u107 107),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1210,Z5774,Z1210,Z1210⟩,⟨(R Z2319 u61 61),(R Z6850 u31 31),(R Z2319 u61 61),(R Z2319 u61 61)⟩,Z3382⟩,⟨⟨(R Z517 u12 12),Z4997,(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R (R Z1658 u92 92) u128 128),Z6092,(R (R Z1658 u92 92) u128 128),(R (R Z1658 u92 92) u128 128)⟩,⟨Z2561,(R (R Z7131 u28 28) u92 92),Z2561,Z2561⟩,Z3633⟩,⟨⟨Z705,Z5303,Z705,Z705⟩,⟨Z1830,(R (R (R Z6362 u18 18) u28 28) u92 92),Z1830,Z1830⟩,⟨Z2726,(R Z7548 u18 18),Z2726,Z2726⟩,Z3862⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4392 u93 93),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1074 u93 93),Z5596,(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨(R Z2161 u58 58),(R Z6654 u104 104),(R Z2161 u58 58),(R Z2161 u58 58)⟩,⟨(R (R Z3069 u107 107) u127 127),(R Z7794 u31 31),(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩⟩,⟨⟨(R u7 Z336 7),Z4675,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u57 Z1254 57),Z5826,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u62 (R u48 Z2364 48) 62),Z6878,(R u62 (R u48 Z2364 48) 62),(R u62 (R u48 Z2364 48) 62)⟩,Z3447⟩,⟨⟨(R (R u76 Z593 76) u92 92),Z5034,(R (R u76 Z593 76) u92 92),(R (R u76 Z593 76) u92 92)⟩,⟨Z1726,(R (R Z6196 u28 28) u92 92),Z1726,Z1726⟩,⟨(R Z2612 u118 118),(R (R Z7255 u28 28) u92 92),(R Z2612 u118 118),(R Z2612 u118 118)⟩,Z3708⟩,⟨⟨(R u71 Z751 71),Z5444,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1860,Z6404,Z1860,Z1860⟩,⟨Z2771,(R (R Z7595 u28 28) u92 92),Z2771,Z2771⟩,Z3884⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4462,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1114,Z5638,Z1114,Z1114⟩,⟨Z2198,Z6724,Z2198,Z2198⟩,(R u126 Z3198 126)⟩,⟨⟨(R u1 Z389 1),Z4929,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1389 u92 92),(R (R Z5992 u28 28) u92 92),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R (R (R Z2448 u107 107) u112 112) u127 127),(R Z6947 u18 18),(R (R (R Z2448 u107 107) u112 112) u127 127),(R (R (R Z2448 u107 107) u112 112) u127 127)⟩,Z3521⟩,⟨⟨Z647,(R Z5225 u93 93),Z647,Z647⟩,⟨(R u102 Z1756 102),Z6252,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨Z2652,(R (R Z7359 u28 28) u92 92),Z2652,Z2652⟩,Z3759⟩,⟨⟨(R u1 Z823 1),(R Z5479 u107 107),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u102 Z1903 102),Z6468,(R u102 Z1903 102),(R u102 Z1903 102)⟩,⟨(R u120 Z2858 120),(R (R (R Z7688 u28 28) u31 31) u92 92),(R u120 Z2858 120),(R u120 Z2858 120)⟩,Z4092⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4232,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u20 Z926 20),(R Z5528 u93 93),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R u7 Z1995 7),(R (R Z6542 u28 28) u92 92),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2954 121),(R (R Z7745 u28 28) u92 92),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R Z270 u38 38),Z4566,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u71 Z1169 71),Z5696,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2282,(R Z6820 u31 31),Z2282,Z2282⟩,Z3339⟩,⟨⟨(R u76 Z467 76),(R Z4975 u93 93),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R (R Z1605 u93 93) u127 127),Z6060,(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R u57 Z2518 57),(R Z7022 u104 104),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3593⟩,⟨⟨Z686,Z5272,Z686,Z686⟩,⟨Z1818,(R Z6332 u104 104),Z1818,Z1818⟩,⟨Z2694,(R Z7518 u18 18),Z2694,Z2694⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4364,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1023,(R Z5564 u93 93),Z1023,Z1023⟩,⟨(R u57 Z2095 57),(R Z6586 u31 31),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z3020 57),(R (R (R Z7761 u28 28) u92 92) u104 104),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4607 u107 107),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u120 Z1223 120),Z5781,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2336,(R Z6854 u31 31),Z2336,Z2336⟩,Z3388⟩,⟨⟨Z531,Z5013,Z531,Z531⟩,⟨(R u1 Z1668 1),Z6126,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R Z2581 u58 58),Z7145,(R Z2581 u58 58),(R Z2581 u58 58)⟩,Z3644⟩,⟨⟨(R u7 Z716 7),(R Z5421 u93 93),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1835,(R Z6370 u18 18),Z1835,Z1835⟩,⟨Z2738,(R Z7556 u18 18),Z2738,Z2738⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4403 u93 93),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1080,Z5612,Z1080,Z1080⟩,⟨Z2171,Z6672,Z2171,Z2171⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z7800,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z340 7),Z4688,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R (R (R u26 (R Z1310 u18 18) 26) u28 28) u30 30) u58 58),Z5853,(R (R (R (R u26 (R Z1310 u18 18) 26) u28 28) u30 30) u58 58),(R (R (R (R u26 (R Z1310 u18 18) 26) u28 28) u30 30) u58 58)⟩,⟨(R u126 Z2384 126),Z6894,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3456⟩,⟨⟨(R (R u76 Z597 76) u92 92),Z5052,(R (R u76 Z597 76) u92 92),(R (R u76 Z597 76) u92 92)⟩,⟨Z1740,Z6206,Z1740,Z1740⟩,⟨Z2623,(R Z7308 u18 18),Z2623,Z2623⟩,Z3715⟩,⟨⟨(R u48 Z774 48),Z5450,(R u48 Z774 48),(R u48 Z774 48)⟩,⟨(R Z1867 u104 104),(R Z6416 u31 31),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨Z2825,(R Z7601 u31 31),Z2825,Z2825⟩,(R Z3939 u107 107)⟩⟩,⟨⟨⟨(R u76 Z178 76),(R Z4478 u107 107),(R u76 Z178 76),(R u76 Z178 76)⟩,⟨(R Z1125 u118 118),(R Z5663 u107 107),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z2207,Z6742,Z2207,Z2207⟩,(R u126 Z3209 126)⟩,⟨⟨(R u65 Z415 65),Z4935,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1393,Z6004,Z1393,Z1393⟩,⟨(R (R (R Z2452 u107 107) u112 112) u127 127),Z6959,(R (R (R Z2452 u107 107) u112 112) u127 127),(R (R (R Z2452 u107 107) u112 112) u127 127)⟩,Z3528⟩,⟨⟨Z652,(R Z5231 u93 93),Z652,Z652⟩,⟨Z1765,Z6268,Z1765,Z1765⟩,⟨Z2662,(R (R Z7413 u28 28) u92 92),Z2662,Z2662⟩,Z3775⟩,⟨⟨(R u65 Z845 65),Z5494,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u102 Z1959 102),Z6488,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R (R u120 (R (R Z2925 u104 104) u118 118) 120) u128 128),(R (R (R Z7692 u28 28) u92 92) u104 104),(R (R u120 (R (R Z2925 u104 104) u118 118) 120) u128 128),(R (R u120 (R (R Z2925 u104 104) u118 118) 120) u128 128)⟩,Z4107⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4248,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z964 u84 84),(R Z5545 u93 93),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u71 Z2018 71),(R (R (R Z6550 u28 28) u92 92) u104 104),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2958 121),(R (R (R Z7749 u28 28) u92 92) u104 104),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u102 Z289 102),Z4576,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R u71 Z1175 71),(R Z5755 u107 107),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R Z2289 u107 107) u112 112),(R (R Z6841 u28 28) u92 92),(R (R Z2289 u107 107) u112 112),(R (R Z2289 u107 107) u112 112)⟩,Z3353⟩,⟨⟨(R u76 Z479 76),Z4983,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z6068 u31 31),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2541 121),(R (R Z7072 u28 28) u92 92),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3613⟩,⟨⟨Z695,(R Z5280 u107 107),Z695,Z695⟩,⟨Z1822,Z6344,Z1822,Z1822⟩,⟨(R u120 Z2703 120),(R (R (R Z7525 u18 18) u28 28) u92 92),(R u120 Z2703 120),(R u120 Z2703 120)⟩,Z3839⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4376 u93 93),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1038,(R Z5579 u93 93),Z1038,Z1038⟩,⟨(R u121 Z2126 121),(R Z6600 u31 31),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u63 (R u57 Z3030 57) 63),(R (R Z7766 u28 28) u92 92),(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4616 u107 107),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1235,(R Z5792 u107 107),Z1235,Z1235⟩,⟨Z2345,Z6859,Z2345,Z2345⟩,Z3422⟩,⟨⟨(R u76 Z576 76),Z5019,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R u65 Z1694 65),Z6148,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2586 u18 18) u58 58),Z7199,(R (R Z2586 u18 18) u58 58),(R (R Z2586 u18 18) u58 58)⟩,Z3661⟩,⟨⟨(R u71 Z736 71),(R Z5427 u93 93),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1846,(R Z6378 u18 18),Z1846,Z1846⟩,⟨(R Z2744 u61 61),(R (R Z7578 u28 28) u92 92),(R Z2744 u61 61),(R Z2744 u61 61)⟩,Z3876⟩⟩,⟨⟨⟨Z87,(R Z4415 u93 93),Z87,Z87⟩,⟨(R (R Z1101 u18 18) u30 30),(R Z5619 u107 107),(R (R Z1101 u18 18) u30 30),(R (R Z1101 u18 18) u30 30)⟩,⟨Z2185,(R Z6684 u104 104),Z2185,Z2185⟩,⟨(R (R Z3119 u92 92) u128 128),(R Z7825 u104 104),(R (R Z3119 u92 92) u128 128),(R (R Z3119 u92 92) u128 128)⟩⟩,⟨⟨(R u7 Z344 7),Z4703,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1341,Z5958,Z1341,Z1341⟩,⟨Z2401,(R (R Z6922 u28 28) u92 92),Z2401,Z2401⟩,Z3471⟩,⟨⟨Z606,Z5212,Z606,Z606⟩,⟨Z1746,(R Z6216 u104 104),Z1746,Z1746⟩,⟨Z2637,(R (R Z7333 u28 28) u92 92),Z2637,Z2637⟩,Z3722⟩,⟨⟨Z787,Z5467,Z787,Z787⟩,⟨Z1871,(R Z6432 u104 104),Z1871,Z1871⟩,⟨(R u63 Z2840 63),(R Z7634 u31 31),(R u63 Z2840 63),(R u63 Z2840 63)⟩,(R Z4067 u93 93)⟩⟩,⟨⟨⟨Z194,Z4494,Z194,Z194⟩,⟨Z1129,Z5668,Z1129,Z1129⟩,⟨Z2214,(R (R Z6769 u28 28) u92 92),Z2214,Z2214⟩,(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64)⟩,⟨⟨(R u65 Z424 65),(R Z4957 u107 107),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1472 u30 30) u61 61),Z6014,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u48 Z2459 48),Z6975,(R u48 Z2459 48),(R u48 Z2459 48)⟩,Z3550⟩,⟨⟨Z657,(R Z5238 u107 107),Z657,Z657⟩,⟨Z1782,Z6292,Z1782,Z1782⟩,⟨Z2666,(R (R Z7447 u28 28) u92 92),Z2666,Z2666⟩,Z3782⟩,⟨⟨(R u65 Z853 65),(R Z5509 u93 93),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R (R u102 Z1973 102) u104 104) u118 118),Z6506,(R (R (R u102 Z1973 102) u104 104) u118 118),(R (R (R u102 Z1973 102) u104 104) u118 118)⟩,⟨(R (R u120 (R (R Z2930 u104 104) u118 118) 120) u128 128),(R (R (R Z7733 u28 28) u31 31) u92 92),(R (R u120 (R (R Z2930 u104 104) u118 118) 120) u128 128),(R (R u120 (R (R Z2930 u104 104) u118 118) 120) u128 128)⟩,Z4116⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4332,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z969,(R (R Z5551 u93 93) u107 107),Z969,Z969⟩,⟨(R u71 Z2023 71),(R (R Z6560 u28 28) u92 92),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2962 121),(R (R Z7753 u28 28) u92 92),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z294,(R Z4590 u107 107),Z294,Z294⟩,⟨(R u20 Z1194 20),Z5762,(R u20 Z1194 20),(R u20 Z1194 20)⟩,⟨Z2310,(R (R Z6845 u28 28) u92 92),Z2310,Z2310⟩,Z3373⟩,⟨⟨Z493,Z4992,Z493,Z493⟩,⟨(R (R Z1654 u92 92) u128 128),(R Z6082 u104 104),(R (R Z1654 u92 92) u128 128),(R (R Z1654 u92 92) u128 128)⟩,⟨(R u121 Z2548 121),Z7115,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3618⟩,⟨⟨Z701,Z5288,Z701,Z701⟩,⟨Z1826,(R Z6354 u18 18),Z1826,Z1826⟩,⟨(R Z2716 u84 84),(R (R (R Z7529 u18 18) u28 28) u92 92),(R Z2716 u84 84),(R Z2716 u84 84)⟩,Z3858⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4386 u93 93) u107 107),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1056,Z5590,Z1056,Z1056⟩,⟨Z2143,(R Z6636 u104 104),Z2143,Z2143⟩,⟨(R u57 Z3034 57),(R Z7784 u31 31),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u71 Z332 71),Z4642,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u57 (R u26 Z1245 26) 57),(R Z5807 u107 107),(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨(R u62 (R u48 Z2351 48) 62),Z6866,(R u62 (R u48 Z2351 48) 62),(R u62 (R u48 Z2351 48) 62)⟩,Z3430⟩,⟨⟨(R u76 Z583 76),(R Z5027 u107 107),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R u65 Z1703 65),(R Z6178 u18 18),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2602,(R (R Z7250 u28 28) u92 92),Z2602,Z2602⟩,Z3690⟩,⟨⟨(R u71 Z745 71),Z5435,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1853,(R Z6390 u18 18),Z1853,Z1853⟩,⟨(R Z2766 u118 118),(R (R Z7591 u28 28) u92 92),(R Z2766 u118 118),(R Z2766 u118 118)⟩,Z3880⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4434 u107 107),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1105,Z5626,Z1105,Z1105⟩,⟨Z2191,Z6704,Z2191,Z2191⟩,⟨(R u126 (R u121 Z3155 121) 126),Z7837,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R u71 Z365 71),Z4922,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R Z1365 u28 28),(R Z5974 u18 18),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u48 Z2408 48),(R Z6927 u104 104),(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3509⟩,⟨⟨Z629,Z5217,Z629,Z629⟩,⟨Z1752,Z6236,Z1752,Z1752⟩,⟨Z2645,(R (R Z7354 u28 28) u92 92),Z2645,Z2645⟩,Z3739⟩,⟨⟨Z798,(R Z5473 u107 107),Z798,Z798⟩,⟨Z1897,(R (R Z6454 u28 28) u92 92),Z1897,Z1897⟩,⟨(R u120 Z2852 120),(R (R Z7650 u28 28) u92 92),(R u120 Z2852 120),(R u120 Z2852 120)⟩,Z4084⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4498,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1141 7),(R Z5675 u107 107),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2245,(R (R (R Z6796 u18 18) u28 28) u92 92),Z2245,Z2245⟩,Z3318⟩,⟨⟨Z436,Z4962,Z436,Z436⟩,⟨(R (R Z1547 u90 90) u93 93),Z6030,(R (R Z1547 u90 90) u93 93),(R (R Z1547 u90 90) u93 93)⟩,⟨(R u48 Z2472 48),(R (R Z6994 u28 28) u92 92),(R u48 Z2472 48),(R u48 Z2472 48)⟩,Z3568⟩,⟨⟨(R Z676 u30 30),Z5245,(R Z676 u30 30),(R Z676 u30 30)⟩,⟨Z1791,Z6308,Z1791,Z1791⟩,⟨Z2674,Z7471,Z2674,Z2674⟩,Z3801⟩,⟨⟨Z897,(R Z5515 u93 93),Z897,Z897⟩,⟨Z1977,(R Z6516 u104 104),Z1977,Z1977⟩,⟨(R u57 Z2945 57),(R (R (R Z7737 u28 28) u31 31) u92 92),(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z4200 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4220 u107 107),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z5524 u93 93),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u7 Z1990 7),(R (R (R Z6534 u28 28) u31 31) u92 92),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2951 121),(R (R Z7742 u28 28) u92 92),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z247,(R Z4555 u107 107),Z247,Z247⟩,⟨(R u71 Z1163 71),Z5683,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u48 Z2254 48),(R (R Z6808 u28 28) u92 92),(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3324⟩,⟨⟨(R u26 Z459 26),(R Z4971 u93 93),(R u26 Z459 26),(R u26 Z459 26)⟩,⟨(R (R Z1602 u93 93) u127 127),Z6050,(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨(R u57 Z2509 57),(R Z7003 u31 31),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3579⟩,⟨⟨Z681,Z5256,Z681,Z681⟩,⟨(R Z1815 u107 107),Z6324,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u20 Z2682 20),(R Z7508 u18 18),(R u20 Z2682 20),(R u20 Z2682 20)⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4351,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R u20 (R Z991 u18 18) 20) u28 28),(R Z5560 u93 93),(R (R u20 (R Z991 u18 18) 20) u28 28),(R (R u20 (R Z991 u18 18) 20) u28 28)⟩,⟨Z2083,(R Z6578 u31 31),Z2083,Z2083⟩,⟨(R u126 (R u121 Z2997 121) 126),(R (R Z7758 u28 28) u92 92),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4602 u107 107),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u120 Z1212 120),Z5775,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R Z2320 u61 61),(R (R Z6851 u31 31) u104 104),(R Z2320 u61 61),(R Z2320 u61 61)⟩,Z3384⟩,⟨⟨Z519,Z4998,Z519,Z519⟩,⟨Z1659,Z6098,Z1659,Z1659⟩,⟨Z2563,(R (R (R Z7132 u28 28) u92 92) u104 104),Z2563,Z2563⟩,Z3635⟩,⟨⟨(R u7 Z707 7),Z5305,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1831,(R (R (R Z6364 u18 18) u28 28) u92 92),Z1831,Z1831⟩,⟨Z2729,(R Z7550 u18 18),Z2729,Z2729⟩,Z3863⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4397 u93 93),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1075 u93 93),(R Z5608 u107 107),(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨(R Z2162 u58 58),(R Z6656 u104 104),(R Z2162 u58 58),(R Z2162 u58 58)⟩,⟨Z3071,(R Z7795 u31 31),Z3071,Z3071⟩⟩,⟨⟨(R u7 Z337 7),Z4676,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u121 Z1276 121),Z5828,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u62 Z2367 62),Z6879,(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3451⟩,⟨⟨(R u76 Z594 76),Z5042,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R Z1734 u38 38),(R Z6200 u31 31),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2613,Z7295,Z2613,Z2613⟩,Z3710⟩,⟨⟨Z754,(R Z5445 u107 107),Z754,Z754⟩,⟨Z1864,Z6408,Z1864,Z1864⟩,⟨(R u62 Z2777 62),(R (R Z7596 u28 28) u92 92),(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z3885⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4464,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1116,Z5639,Z1116,Z1116⟩,⟨Z2200,(R (R Z6738 u28 28) u92 92),Z2200,Z2200⟩,(R u126 Z3199 126)⟩,⟨⟨(R u1 Z392 1),Z4931,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1390 u92 92),(R Z5996 u31 31),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R (R Z2449 u107 107) u112 112),(R (R (R Z6949 u18 18) u28 28) u92 92),(R (R Z2449 u107 107) u112 112),(R (R Z2449 u107 107) u112 112)⟩,Z3522⟩,⟨⟨(R Z649 u93 93),(R (R Z5226 u93 93) u107 107),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨(R u102 Z1757 102),(R (R Z6256 u28 28) u92 92),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨Z2658,Z7385,Z2658,Z2658⟩,Z3760⟩,⟨⟨(R u1 Z828 1),Z5482,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u102 Z1905 102),Z6472,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨Z2863,(R (R Z7689 u28 28) u92 92),Z2863,Z2863⟩,Z4099⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4234,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z943,(R Z5530 u93 93),Z943,Z943⟩,⟨(R u7 Z1996 7),(R (R Z6544 u28 28) u92 92),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2955 121),(R (R Z7746 u28 28) u92 92),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R Z271 u38 38),Z4568,(R Z271 u38 38),(R Z271 u38 38)⟩,⟨(R u71 Z1171 71),Z5700,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u76 Z2283 76),(R (R Z6829 u28 28) u92 92),(R u76 Z2283 76),(R u76 Z2283 76)⟩,Z3341⟩,⟨⟨(R u76 Z470 76),(R Z4977 u93 93),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1606,(R (R Z6062 u28 28) u92 92),Z1606,Z1606⟩,⟨(R u57 Z2522 57),Z7031,(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3594⟩,⟨⟨Z687,Z5273,Z687,Z687⟩,⟨Z1819,Z6334,Z1819,Z1819⟩,⟨Z2695,(R (R (R (R Z7522 u18 18) u28 28) u31 31) u92 92),Z2695,Z2695⟩,Z3833⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4371 u93 93),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1025,(R Z5572 u93 93),Z1025,Z1025⟩,⟨(R u121 Z2115 121),(R Z6592 u31 31),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z3021 57),(R (R (R Z7762 u28 28) u92 92) u104 104),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4608 u107 107),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u120 Z1224 120),Z5784,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2339,(R Z6855 u31 31),Z2339,Z2339⟩,Z3390⟩,⟨⟨(R Z545 u107 107),Z5015,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R u1 Z1672 1),(R (R Z6130 u28 28) u92 92),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2582 u18 18) u58 58),(R Z7163 u104 104),(R (R Z2582 u18 18) u58 58),(R (R Z2582 u18 18) u58 58)⟩,Z3645⟩,⟨⟨(R u7 Z720 7),(R Z5423 u93 93),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1836,(R Z6372 u18 18),Z1836,Z1836⟩,⟨(R Z2740 u61 61),(R (R Z7557 u18 18) u104 104),(R Z2740 u61 61),(R Z2740 u61 61)⟩,Z3873⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4404 u93 93),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1092,Z5613,Z1092,Z1092⟩,⟨Z2173,(R Z6674 u104 104),Z2173,Z2173⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),(R Z7808 u104 104),(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z341 7),Z4694,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),Z5855,(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,⟨(R u126 (R u102 Z2391 102) 126),(R Z6908 u31 31),(R u126 (R u102 Z2391 102) 126),(R u126 (R u102 Z2391 102) 126)⟩,Z3458⟩,⟨⟨(R (R u76 Z598 76) u92 92),(R Z5208 u93 93),(R (R u76 Z598 76) u92 92),(R (R u76 Z598 76) u92 92)⟩,⟨Z1741,Z6208,Z1741,Z1741⟩,⟨Z2632,(R (R Z7311 u18 18) u31 31),Z2632,Z2632⟩,Z3716⟩,⟨⟨(R u48 Z778 48),Z5452,(R u48 Z778 48),(R u48 Z778 48)⟩,⟨Z1868,Z6422,Z1868,Z1868⟩,⟨(R u63 Z2836 63),(R Z7602 u31 31),(R u63 Z2836 63),(R u63 Z2836 63)⟩,Z4055⟩⟩,⟨⟨⟨(R u76 Z182 76),Z4483,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R Z1126 u118 118),Z5664,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z2209,Z6751,Z2209,Z2209⟩,(R (R u126 (R Z3210 u118 118) 126) u128 128)⟩,⟨⟨(R u65 Z418 65),(R Z4952 u93 93),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R (R Z1469 u30 30) u31 31) u61 61),Z6008,(R (R (R Z1469 u30 30) u31 31) u61 61),(R (R (R Z1469 u30 30) u31 31) u61 61)⟩,⟨(R (R Z2453 u107 107) u127 127),(R (R Z6961 u28 28) u92 92),(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,Z3530⟩,⟨⟨Z653,(R Z5233 u93 93),Z653,Z653⟩,⟨Z1773,Z6272,Z1773,Z1773⟩,⟨Z2663,(R (R (R Z7444 u28 28) u31 31) u92 92),Z2663,Z2663⟩,Z3776⟩,⟨⟨(R u65 Z847 65),Z5495,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u102 Z1968 102),(R (R Z6494 u28 28) u92 92),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R (R u120 (R Z2926 u118 118) 120) u128 128),(R (R Z7693 u28 28) u92 92),(R (R u120 (R Z2926 u118 118) 120) u128 128),(R (R u120 (R Z2926 u118 118) 120) u128 128)⟩,Z4108⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4315 u93 93),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z966 u84 84),(R Z5546 u93 93),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u71 Z2019 71),(R (R (R Z6552 u28 28) u92 92) u104 104),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2959 121),(R (R Z7750 u28 28) u92 92),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u102 Z291 102),Z4582,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1182,(R Z5756 u107 107),Z1182,Z1182⟩,⟨Z2295,(R (R Z6842 u28 28) u92 92),Z2295,Z2295⟩,Z3355⟩,⟨⟨(R u76 Z481 76),Z4985,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1634,Z6070,Z1634,Z1634⟩,⟨(R u121 Z2542 121),Z7075,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3614⟩,⟨⟨Z696,(R Z5283 u107 107),Z696,Z696⟩,⟨Z1823,Z6348,Z1823,Z1823⟩,⟨(R u120 Z2704 120),(R (R (R (R Z7526 u18 18) u28 28) u92 92) u104 104),(R u120 Z2704 120),(R u120 Z2704 120)⟩,Z3840⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4382 u93 93),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1046,(R Z5582 u93 93),Z1046,Z1046⟩,⟨(R u121 Z2128 121),Z6616,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u63 (R u57 Z3031 57) 63),(R (R Z7767 u28 28) u92 92),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u71 Z329 71),Z4628,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u57 (R u26 Z1239 26) 57),(R Z5794 u107 107),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨Z2346,Z6860,Z2346,Z2346⟩,Z3424⟩,⟨⟨(R u76 Z577 76),(R Z5021 u107 107),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R u65 Z1698 65),Z6160,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2589,(R (R (R Z7205 u18 18) u28 28) u92 92),Z2589,Z2589⟩,Z3663⟩,⟨⟨(R u71 Z739 71),(R Z5429 u93 93),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1847,(R Z6380 u18 18),Z1847,Z1847⟩,⟨(R Z2745 u61 61),(R (R (R Z7588 u28 28) u31 31) u92 92),(R Z2745 u61 61),(R Z2745 u61 61)⟩,Z3877⟩⟩,⟨⟨⟨Z88,(R Z4416 u93 93),Z88,Z88⟩,⟨(R (R Z1102 u18 18) u30 30),(R Z5620 u107 107),(R (R Z1102 u18 18) u30 30),(R (R Z1102 u18 18) u30 30)⟩,⟨Z2186,(R Z6688 u104 104),Z2186,Z2186⟩,⟨(R (R Z3120 u92 92) u128 128),Z7827,(R (R Z3120 u92 92) u128 128),(R (R Z3120 u92 92) u128 128)⟩⟩,⟨⟨(R u71 Z361 71),Z4704,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R Z1362 u28 28) u31 31),Z5964,(R (R Z1362 u28 28) u31 31),(R (R Z1362 u28 28) u31 31)⟩,⟨(R u48 Z2402 48),(R Z6923 u31 31),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3472⟩,⟨⟨Z609,(R Z5213 u107 107),Z609,Z609⟩,⟨(R u102 Z1749 102),Z6218,(R u102 Z1749 102),(R u102 Z1749 102)⟩,⟨Z2640,(R Z7338 u104 104),Z2640,Z2640⟩,Z3733⟩,⟨⟨(R u76 Z790 76),Z5468,(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R Z1893 u38 38),Z6438,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u63 Z2842 63),(R (R (R Z7643 u28 28) u31 31) u92 92),(R u63 Z2842 63),(R u63 Z2842 63)⟩,(R Z4068 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4495,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1132 7),Z5670,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2242,(R Z6770 u31 31),Z2242,Z2242⟩,(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64)⟩,⟨⟨(R u65 Z428 65),Z4958,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u126 Z1541 126),Z6016,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u48 Z2461 48),Z6976,(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3563⟩,⟨⟨Z661,Z5239,Z661,Z661⟩,⟨Z1787,(R Z6294 u18 18),Z1787,Z1787⟩,⟨Z2668,(R (R (R Z7448 u28 28) u92 92) u104 104),Z2668,Z2668⟩,Z3783⟩,⟨⟨(R u65 Z854 65),(R Z5511 u93 93),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R (R u102 Z1974 102) u104 104) u118 118),Z6508,(R (R (R u102 Z1974 102) u104 104) u118 118),(R (R (R u102 Z1974 102) u104 104) u118 118)⟩,⟨(R u57 Z2939 57),(R (R (R Z7734 u28 28) u31 31) u92 92),(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z4195⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4334 u107 107),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u20 Z976 20),(R (R Z5553 u93 93) u107 107),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R Z2024 u104 104),(R (R Z6562 u28 28) u92 92),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u121 Z2963 121),(R (R (R Z7754 u28 28) u92 92) u104 104),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4591 u107 107),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1196,Z5763,Z1196,Z1196⟩,⟨Z2313,(R (R Z6846 u28 28) u92 92),Z2313,Z2313⟩,Z3375⟩,⟨⟨Z509,(R Z4993 u107 107),Z509,Z509⟩,⟨(R (R Z1655 u92 92) u128 128),(R Z6084 u104 104),(R (R Z1655 u92 92) u128 128),(R (R Z1655 u92 92) u128 128)⟩,⟨(R u121 Z2550 121),(R (R Z7118 u28 28) u92 92),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3619⟩,⟨⟨Z702,Z5290,Z702,Z702⟩,⟨Z1827,(R Z6356 u18 18),Z1827,Z1827⟩,⟨Z2719,(R (R Z7536 u18 18) u31 31),Z2719,Z2719⟩,Z3859⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4387 u93 93) u107 107),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1070 u93 93),Z5592,(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z2151,Z6638,Z2151,Z2151⟩,⟨(R u121 Z3046 121),(R (R Z7787 u31 31) u104 104),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z333 71),Z4643,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u57 Z1248 57),(R Z5809 u107 107),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u62 Z2354 62),Z6867,(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3441⟩,⟨⟨(R u76 Z585 76),Z5030,(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R u65 Z1704 65),Z6188,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2607 u118 118),(R (R Z7251 u28 28) u92 92),(R Z2607 u118 118),(R Z2607 u118 118)⟩,Z3691⟩,⟨⟨(R u71 Z746 71),Z5437,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1854,(R Z6392 u18 18),Z1854,Z1854⟩,⟨(R Z2767 u118 118),(R (R (R Z7592 u28 28) u92 92) u104 104),(R Z2767 u118 118),(R Z2767 u118 118)⟩,Z3881⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4448,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1107,Z5627,Z1107,Z1107⟩,⟨Z2194,Z6708,Z2194,Z2194⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z7844 u104 104),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4923 u93 93),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R Z1366 u28 28) u31 31),(R Z5976 u18 18),(R (R Z1366 u28 28) u31 31),(R (R Z1366 u28 28) u31 31)⟩,⟨(R u63 (R u48 Z2409 48) 63),Z6929,(R u63 (R u48 Z2409 48) 63),(R u63 (R u48 Z2409 48) 63)⟩,Z3512⟩,⟨⟨Z632,Z5218,Z632,Z632⟩,⟨Z1753,(R Z6238 u18 18),Z1753,Z1753⟩,⟨Z2646,(R (R Z7355 u28 28) u92 92),Z2646,Z2646⟩,Z3741⟩,⟨⟨(R u76 Z801 76),(R Z5475 u107 107),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨(R u102 Z1899 102),(R (R Z6456 u28 28) u92 92),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u120 Z2854 120),(R Z7657 u31 31),(R u120 Z2854 120),(R u120 Z2854 120)⟩,(R Z4086 u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4506,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1145 7),(R Z5676 u107 107),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u48 Z2247 48),(R (R Z6797 u18 18) u31 31),(R u48 Z2247 48),(R u48 Z2247 48)⟩,Z3319⟩,⟨⟨Z440,Z4964,Z440,Z440⟩,⟨Z1584,Z6038,Z1584,Z1584⟩,⟨(R (R u48 Z2475 48) u64 64),(R (R Z6995 u28 28) u92 92),(R (R u48 Z2475 48) u64 64),(R (R u48 Z2475 48) u64 64)⟩,Z3569⟩,⟨⟨(R Z677 u30 30),Z5248,(R Z677 u30 30),(R Z677 u30 30)⟩,⟨Z1792,(R (R Z6310 u28 28) u92 92),Z1792,Z1792⟩,⟨(R u20 Z2675 20),Z7477,(R u20 Z2675 20),(R u20 Z2675 20)⟩,Z3803⟩,⟨⟨Z909,(R Z5516 u93 93),Z909,Z909⟩,⟨(R u7 Z1981 7),Z6522,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z2946 57),(R (R (R Z7738 u28 28) u31 31) u92 92),(R u57 Z2946 57),(R u57 Z2946 57)⟩,Z4206⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4221,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z5526 u93 93),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u7 Z1992 7),(R (R (R Z6536 u28 28) u31 31) u92 92),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2952 121),(R (R (R Z7743 u28 28) u92 92) u104 104),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z268,(R Z4556 u107 107),Z268,Z268⟩,⟨(R u71 Z1165 71),Z5685,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2256,(R Z6809 u31 31),Z2256,Z2256⟩,Z3326⟩,⟨⟨(R u26 Z460 26),(R Z4973 u93 93),(R u26 Z460 26),(R u26 Z460 26)⟩,⟨(R (R Z1603 u93 93) u127 127),Z6054,(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨(R u57 Z2512 57),(R Z7006 u31 31),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3589⟩,⟨⟨Z683,Z5269,Z683,Z683⟩,⟨(R Z1816 u107 107),Z6328,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u20 Z2686 20),(R (R (R Z7512 u18 18) u28 28) u92 92),(R u20 Z2686 20),(R u20 Z2686 20)⟩,Z3824⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4352,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R u20 (R Z992 u18 18) 20) u28 28),(R Z5561 u93 93),(R (R u20 (R Z992 u18 18) 20) u28 28),(R (R u20 (R Z992 u18 18) 20) u28 28)⟩,⟨(R u57 Z2086 57),(R Z6580 u31 31),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3018,(R (R (R Z7759 u28 28) u92 92) u104 104),Z3018,Z3018⟩⟩,⟨⟨(R u71 Z321 71),(R Z4603 u107 107),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u120 Z1217 120),Z5777,(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z2325,(R Z6852 u31 31),Z2325,Z2325⟩,Z3385⟩,⟨⟨(R u76 Z522 76),Z5000,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u1 Z1663 1),(R Z6114 u18 18),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2566,(R (R Z7134 u28 28) u92 92),Z2566,Z2566⟩,Z3641⟩,⟨⟨(R u7 Z710 7),Z5308,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1832,(R (R Z6366 u18 18) u31 31),Z1832,Z1832⟩,⟨Z2731,(R (R Z7552 u18 18) u104 104),Z2731,Z2731⟩,Z3864⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4399 u93 93),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1076,Z5609,Z1076,Z1076⟩,⟨Z2164,Z6660,Z2164,Z2164⟩,⟨(R (R Z3092 u58 58) u64 64),(R Z7798 u104 104),(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z338 7),Z4680,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u121 Z1277 121),Z5830,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u126 Z2380 126),Z6881,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3452⟩,⟨⟨(R (R u76 Z595 76) u92 92),Z5043,(R (R u76 Z595 76) u92 92),(R (R u76 Z595 76) u92 92)⟩,⟨(R Z1735 u38 38),Z6202,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2619,(R (R Z7297 u28 28) u92 92),Z2619,Z2619⟩,Z3712⟩,⟨⟨Z758,Z5448,Z758,Z758⟩,⟨(R Z1865 u104 104),(R (R Z6410 u28 28) u92 92),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u62 Z2781 62),(R Z7598 u31 31),(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z3886⟩⟩,⟨⟨⟨Z141,Z4474,Z141,Z141⟩,⟨Z1119,Z5645,Z1119,Z1119⟩,⟨Z2202,Z6740,Z2202,Z2202⟩,(R u126 Z3205 126)⟩,⟨⟨(R u1 Z398 1),Z4932,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1391 u92 92),Z5998,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R (R (R Z2450 u107 107) u112 112) u127 127),(R (R Z6950 u18 18) u31 31),(R (R (R Z2450 u107 107) u112 112) u127 127),(R (R (R Z2450 u107 107) u112 112) u127 127)⟩,Z3524⟩,⟨⟨(R Z650 u93 93),(R Z5227 u93 93),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨Z1758,(R Z6260 u31 31),Z1758,Z1758⟩,⟨Z2660,(R (R (R Z7401 u18 18) u28 28) u92 92),Z2660,Z2660⟩,Z3762⟩,⟨⟨(R u65 Z840 65),Z5484,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1923,(R Z6476 u104 104),Z1923,Z1923⟩,⟨(R Z2877 u127 127),(R (R Z7690 u28 28) u92 92),(R Z2877 u127 127),(R Z2877 u127 127)⟩,Z4100⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4235,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z958,(R (R Z5542 u93 93) u107 107),Z958,Z958⟩,⟨(R u7 Z1997 7),(R (R Z6546 u28 28) u92 92),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2956 121),(R (R Z7747 u28 28) u92 92),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z287,Z4570,Z287,Z287⟩,⟨(R u71 Z1172 71),Z5703,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u76 Z2284 76),(R (R (R Z6839 u28 28) u31 31) u92 92),(R u76 Z2284 76),(R u76 Z2284 76)⟩,Z3351⟩,⟨⟨Z473,Z4981,Z473,Z473⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),(R (R Z6064 u28 28) u92 92),(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64)⟩,⟨(R u121 Z2535 121),(R (R Z7058 u28 28) u92 92),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3595⟩,⟨⟨Z692,Z5275,Z692,Z692⟩,⟨Z1820,Z6338,Z1820,Z1820⟩,⟨(R u120 Z2697 120),(R (R (R Z7523 u18 18) u28 28) u92 92),(R u120 Z2697 120),(R u120 Z2697 120)⟩,Z3835⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4373 u93 93),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1027,(R Z5573 u93 93),Z1027,Z1027⟩,⟨(R u121 Z2117 121),(R Z6594 u31 31),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z3022 57),(R (R Z7763 u28 28) u92 92),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4614 u107 107),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u120 Z1228 120),(R Z5790 u107 107),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z2342,Z6856,Z2342,Z2342⟩,Z3413⟩,⟨⟨(R u76 Z573 76),Z5016,(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R u65 Z1689 65),(R Z6136 u31 31),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2584 u18 18) u58 58),(R (R Z7178 u28 28) u92 92),(R (R Z2584 u18 18) u58 58),(R (R Z2584 u18 18) u58 58)⟩,Z3647⟩,⟨⟨(R u7 Z723 7),(R Z5425 u93 93),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1837,(R Z6374 u18 18),Z1837,Z1837⟩,⟨(R Z2741 u61 61),(R Z7561 u18 18),(R Z2741 u61 61),(R Z2741 u61 61)⟩,Z3874⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4407 u93 93),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1097 u18 18) u30 30),Z5615,(R (R Z1097 u18 18) u30 30),(R (R Z1097 u18 18) u30 30)⟩,⟨Z2177,(R Z6678 u104 104),Z2177,Z2177⟩,⟨Z3105,(R Z7823 u104 104),Z3105,Z3105⟩⟩,⟨⟨(R u7 Z342 7),Z4695,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R (R u26 (R Z1312 u18 18) 26) u28 28) u58 58),Z5858,(R (R (R u26 (R Z1312 u18 18) 26) u28 28) u58 58),(R (R (R u26 (R Z1312 u18 18) 26) u28 28) u58 58)⟩,⟨(R u126 Z2393 126),Z6917,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3469⟩,⟨⟨Z599,Z5209,Z599,Z599⟩,⟨(R u102 Z1743 102),Z6212,(R u102 Z1743 102),(R u102 Z1743 102)⟩,⟨Z2634,(R (R Z7322 u28 28) u92 92),Z2634,Z2634⟩,Z3718⟩,⟨⟨(R Z779 u12 12),(R Z5464 u107 107),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R Z1869 u104 104),Z6424,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨Z2837,Z7627,Z2837,Z2837⟩,Z4056⟩⟩,⟨⟨⟨(R u76 Z185 76),Z4484,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨(R Z1127 u118 118),Z5666,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z2210,(R (R Z6754 u28 28) u92 92),Z2210,Z2210⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,⟨⟨(R u65 Z421 65),Z4954,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R (R Z1470 u30 30) u31 31) u61 61),(R Z6010 u104 104),(R (R (R Z1470 u30 30) u31 31) u61 61),(R (R (R Z1470 u30 30) u31 31) u61 61)⟩,⟨(R u48 Z2455 48),(R Z6962 u31 31),(R u48 Z2455 48),(R u48 Z2455 48)⟩,Z3531⟩,⟨⟨Z654,Z5235,Z654,Z654⟩,⟨Z1776,(R Z6276 u104 104),Z1776,Z1776⟩,⟨Z2664,(R (R Z7445 u28 28) u92 92),Z2664,Z2664⟩,Z3778⟩,⟨⟨(R u65 Z849 65),Z5501,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R (R u102 Z1971 102) u104 104) u118 118),(R (R Z6496 u28 28) u92 92),(R (R (R u102 Z1971 102) u104 104) u118 118),(R (R (R u102 Z1971 102) u104 104) u118 118)⟩,⟨(R (R u120 (R (R Z2928 u104 104) u118 118) 120) u128 128),(R (R Z7695 u28 28) u92 92),(R (R u120 (R (R Z2928 u104 104) u118 118) 120) u128 128),(R (R u120 (R (R Z2928 u104 104) u118 118) 120) u128 128)⟩,Z4114⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4316 u93 93),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z967 u84 84),(R Z5547 u93 93),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u71 Z2021 71),(R (R Z6554 u28 28) u92 92),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z2960 121),(R (R Z7751 u28 28) u92 92),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u102 Z292 102),Z4583,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R u20 Z1187 20),(R Z5757 u107 107),(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨Z2297,(R (R (R Z6843 u28 28) u92 92) u104 104),Z2297,Z2297⟩,Z3359⟩,⟨⟨Z484,Z4986,Z484,Z484⟩,⟨Z1635,Z6074,Z1635,Z1635⟩,⟨(R u121 Z2544 121),(R (R (R Z7085 u18 18) u28 28) u92 92),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3615⟩,⟨⟨Z699,Z5286,Z699,Z699⟩,⟨Z1824,(R Z6350 u18 18),Z1824,Z1824⟩,⟨Z2706,(R (R (R Z7527 u18 18) u28 28) u92 92),Z2706,Z2706⟩,Z3841⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4383 u93 93),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1047,Z5588,Z1047,Z1047⟩,⟨(R Z2131 u107 107),Z6632,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R u57 Z3032 57),(R (R Z7777 u31 31) u104 104),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z330 71),Z4631,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u57 (R u26 Z1242 26) 57),(R Z5802 u107 107),(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨Z2347,(R Z6864 u104 104),Z2347,Z2347⟩,Z3425⟩,⟨⟨(R u76 Z579 76),(R Z5023 u107 107),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R u65 Z1700 65),Z6172,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2590,(R (R Z7217 u28 28) u92 92),Z2590,Z2590⟩,Z3665⟩,⟨⟨(R u71 Z740 71),Z5431,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1848,(R (R Z6382 u18 18) u104 104),Z1848,Z1848⟩,⟨Z2761,(R (R Z7589 u28 28) u92 92),Z2761,Z2761⟩,Z3878⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4422,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1103,(R Z5621 u107 107),Z1103,Z1103⟩,⟨Z2187,Z6690,Z2187,Z2187⟩,⟨(R Z3121 u92 92),Z7828,(R Z3121 u92 92),(R Z3121 u92 92)⟩⟩,⟨⟨(R u71 Z362 71),Z4715,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R Z1363 u28 28) u31 31),Z5968,(R (R Z1363 u28 28) u31 31),(R (R Z1363 u28 28) u31 31)⟩,⟨(R u63 (R u48 Z2404 48) 63),Z6925,(R u63 (R u48 Z2404 48) 63),(R u63 (R u48 Z2404 48) 63)⟩,Z3501⟩,⟨⟨Z618,Z5214,Z618,Z618⟩,⟨(R u102 Z1750 102),Z6224,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨Z2642,Z7340,Z2642,Z2642⟩,Z3735⟩,⟨⟨(R u76 Z795 76),Z5469,(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R Z1894 u38 38),Z6440,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u63 Z2843 63),(R (R Z7646 u28 28) u92 92),(R u63 Z2843 63),(R u63 Z2843 63)⟩,Z4074⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4496,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1135 7),(R Z5672 u107 107),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u48 Z2243 48),(R (R Z6783 u28 28) u92 92),(R u48 Z2243 48),(R u48 Z2243 48)⟩,(R u63 (R (R Z3237 u31 31) u61 61) 63)⟩,⟨⟨(R u65 Z430 65),Z4960,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u126 Z1542 126),Z6018,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u48 Z2463 48),Z6979,(R u48 Z2463 48),(R u48 Z2463 48)⟩,Z3564⟩,⟨⟨Z663,Z5242,Z663,Z663⟩,⟨Z1788,Z6300,Z1788,Z1788⟩,⟨Z2669,(R (R Z7451 u28 28) u92 92),Z2669,Z2669⟩,Z3786⟩,⟨⟨(R u65 Z856 65),(R (R Z5512 u93 93) u107 107),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R u102 Z1975 102) u118 118),Z6512,(R (R u102 Z1975 102) u118 118),(R (R u102 Z1975 102) u118 118)⟩,⟨(R u57 Z2940 57),(R (R (R Z7735 u28 28) u31 31) u92 92),(R u57 Z2940 57),(R u57 Z2940 57)⟩,Z4196⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4336 u107 107),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u20 Z977 20),(R (R Z5554 u93 93) u107 107),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨(R u48 Z2035 48),(R (R Z6568 u28 28) u92 92),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u121 Z2964 121),(R (R Z7755 u28 28) u92 92),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4592 u107 107),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u20 Z1199 20),Z5764,(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨(R Z2316 u61 61),(R (R Z6847 u28 28) u92 92),(R Z2316 u61 61),(R Z2316 u61 61)⟩,Z3378⟩,⟨⟨(R Z514 u12 12),Z4994,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R Z1656 u128 128),Z6088,(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨(R u121 Z2551 121),(R (R Z7129 u28 28) u92 92),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3620⟩,⟨⟨Z703,Z5298,Z703,Z703⟩,⟨Z1828,(R Z6358 u18 18),Z1828,Z1828⟩,⟨Z2722,(R Z7539 u18 18),Z2722,Z2722⟩,Z3860⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4388 u93 93) u107 107),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1072,Z5593,Z1072,Z1072⟩,⟨(R Z2157 u58 58),Z6644,(R Z2157 u58 58),(R Z2157 u58 58)⟩,⟨(R u121 Z3048 121),(R (R Z7789 u31 31) u104 104),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z334,Z4644,Z334,Z334⟩,⟨(R u57 Z1250 57),(R Z5812 u107 107),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u62 Z2358 62),(R Z6874 u104 104),(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3443⟩,⟨⟨(R u76 Z587 76),Z5031,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1706,Z6192,Z1706,Z1706⟩,⟨(R Z2608 u118 118),(R (R (R Z7252 u28 28) u92 92) u104 104),(R Z2608 u118 118),(R Z2608 u118 118)⟩,Z3696⟩,⟨⟨(R u71 Z748 71),Z5438,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1858,(R Z6398 u18 18),Z1858,Z1858⟩,⟨(R Z2769 u118 118),(R (R Z7593 u28 28) u92 92),(R Z2769 u118 118),(R Z2769 u118 118)⟩,Z3882⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4451,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1108,Z5628,Z1108,Z1108⟩,⟨Z2196,(R (R Z6721 u28 28) u92 92),Z2196,Z2196⟩,⟨(R u62 Z3191 62),Z7849,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u71 Z368 71),Z4925,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1384,Z5984,Z1384,Z1384⟩,⟨(R u63 (R u48 Z2411 48) 63),(R (R Z6936 u28 28) u92 92),(R u63 (R u48 Z2411 48) 63),(R u63 (R u48 Z2411 48) 63)⟩,Z3517⟩,⟨⟨Z638,Z5220,Z638,Z638⟩,⟨Z1754,Z6244,Z1754,Z1754⟩,⟨Z2647,(R (R Z7356 u28 28) u92 92),Z2647,Z2647⟩,Z3756⟩,⟨⟨(R Z808 u112 112),(R Z5476 u107 107),(R Z808 u112 112),(R Z808 u112 112)⟩,⟨(R u102 Z1900 102),(R Z6460 u31 31),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u120 Z2855 120),Z7676,(R u120 Z2855 120),(R u120 Z2855 120)⟩,(R Z4087 u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4507,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1148 7),(R Z5678 u107 107),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u48 Z2248 48),(R Z6799 u18 18),(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3320⟩,⟨⟨(R u26 Z446 26),(R Z4967 u93 93),(R u26 Z446 26),(R u26 Z446 26)⟩,⟨Z1585,Z6042,Z1585,Z1585⟩,⟨(R (R u48 Z2477 48) u64 64),(R (R (R Z6996 u28 28) u92 92) u104 104),(R (R u48 Z2477 48) u64 64),(R (R u48 Z2477 48) u64 64)⟩,Z3570⟩,⟨⟨(R Z678 u30 30),(R Z5249 u107 107),(R Z678 u30 30),(R Z678 u30 30)⟩,⟨Z1794,(R (R Z6312 u28 28) u92 92),Z1794,Z1794⟩,⟨(R u20 Z2676 20),(R (R (R Z7491 u18 18) u28 28) u92 92),(R u20 Z2676 20),(R u20 Z2676 20)⟩,Z3805⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z5519 u93 93),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u7 Z1984 7),Z6524,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z2947 57),(R (R (R Z7739 u28 28) u31 31) u92 92),(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z4216⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29293 ok29293)
