import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H4_R1_H1_R1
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
private def s37359 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 864785695515344940) (lf 7231979443291280621590) (lf 155653)) (node (lf 1368103) (lf 864783494545932328) (lf 1368103) (lf 1368103)) (node (lf 120410416439491) (lf 9150566957436944203852) (lf 120410416439491) (lf 120410416439491)) (node (lf 131407076245678) (lf 1103490773510832196) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1269899) (lf 105560230330379) (lf 7969786163542802956324) (lf 1269899)) (node (lf 130304007577741) (lf 8265006130714777223212) (lf 130304007577741) (lf 130304007577741)) (node (lf 6510223377) (lf 1117019159479009382) (lf 6510223377) (lf 6510223377)) (node (lf 3219847) (lf 7231799291609604079624) (lf 3219847) (lf 3219847))) (node (node (lf 14161207443) (lf 1080990363466727526) (lf 7453376411968333201450) (lf 14161207443)) (node (lf 434213) (lf 954862083760619572) (lf 434213) (lf 434213)) (node (lf 136354476007636) (lf 1103489670777962516) (lf 136354476007636) (lf 136354476007636)) (node (lf 3162439) (lf 8191246156226359771144) (lf 3162439) (lf 3162439))) (node (node (lf 14832345229) (lf 9150449837458353291292) (lf 8191327255104513048646) (lf 14832345229)) (node (lf 6644359235) (lf 119853881704506) (lf 6644359235) (lf 6644359235)) (node (lf 195719848296484) (lf 1130496976098770982) (lf 195719848296484) (lf 195719848296484)) (node (lf 3482023) (lf 7674701295563557027852) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1335431) (lf 864790088797028363) (lf 7969885235038023893014) (lf 1335431)) (node (lf 22542605918217) (lf 92366090977320) (lf 22542605918217) (lf 22542605918217)) (node (lf 114912724082885) (lf 1008922871475208276) (lf 114912724082885) (lf 114912724082885)) (node (lf 1085498367919587536) (lf 1103500669249847366) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 253969) (lf 1117004866834595916) (lf 7305703377987562766374) (lf 253969)) (node (lf 7449468967) (lf 1008900880974135340) (lf 7449468967) (lf 7449468967)) (node (lf 6107603027) (lf 1103478674856214536) (lf 6107603027) (lf 6107603027)) (node (lf 3293453) (lf 6493992579054663139336) (lf 3293453) (lf 3293453))) (node (node (lf 12147925125) (lf 7822176177757792567324) (lf 7674728336952530599984) (lf 12147925125)) (node (lf 434217) (lf 8855419039062914973748) (lf 434217) (lf 434217)) (node (lf 14832853205) (lf 1103486372377247766) (lf 14832853205) (lf 14832853205)) (node (lf 3490125) (lf 1071984263790706696) (lf 3490125) (lf 3490125))) (node (node (lf 14966579355) (lf 8486511165991677591580) (lf 14966579355) (lf 14966579355)) (node (lf 6778691653) (lf 918839882871832640) (lf 6778691653) (lf 6778691653)) (node (lf 131407143526567) (lf 134705745018918) (lf 131407143526567) (lf 131407143526567)) (node (lf 3416479) (lf 1044953870201716748) (lf 3416479) (lf 3416479)))) (node (node (node (lf 4630618117) (lf 112159246352442) (lf 7231871359099246788634) (lf 4630618117)) (node (lf 128104447385737) (lf 1116985074618499112) (lf 128104447385737) (lf 128104447385737)) (node (lf 8707800064226900869260) (lf 1117012562409111638) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 2056419) (lf 1103503968455868496) (lf 2056419) (lf 2056419))) (node (node (lf 1695879) (lf 126450683002891) (lf 7674728331454972461094) (lf 1695879)) (node (lf 91880723694654925561987088) (lf 9150666019036560490540) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 119311307415701) (lf 134705744773128) (lf 119311307415701) (lf 119311307415701)) (node (lf 3195163) (lf 6494019600652427411464) (lf 3195163) (lf 3195163))) (node (node (lf 1220745) (lf 8486276978811053899804) (lf 8781532989073698357310) (lf 1220745)) (node (lf 483357) (lf 9150666023434607001652) (lf 483357) (lf 483357)) (node (lf 6376087639) (lf 1130493676758532122) (lf 6376087639) (lf 6376087639)) (node (lf 3473755) (lf 6272568601973985820684) (lf 3473755) (lf 3473755))) (node (node (lf 1008911880251736208) (lf 8043555127638289121320) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 127007486173379) (lf 1080969471202082880) (lf 127007486173379) (lf 127007486173379)) (node (lf 136355549880550) (lf 134705745051690) (lf 136355549880550) (lf 136355549880550)) (node (lf 1008892087498440732) (lf 7674728321559367811092) (lf 1008892087498440732) (lf 1008892087498440732)))) (node (node (node (lf 1122439) (lf 131948912001035) (lf 1044942876024799258) (lf 1122439)) (node (lf 94569476931722) (lf 8855247897879028072492) (lf 94569476931722) (lf 94569476931722)) (node (lf 14027448519) (lf 8855473103149164445786) (lf 14027448519) (lf 14027448519)) (node (lf 1121531563521933528) (lf 5460866824533992112136) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 1187977) (lf 123152013983755) (lf 1044949473899970598) (lf 1187977)) (node (lf 132503030833297) (lf 8265006135112823734324) (lf 132503030833297) (lf 132503030833297)) (node (lf 12617996333166656798742) (lf 1103490769752735756) (lf 12617996333166656798742) (lf 12617996333166656798742)) (node (lf 3244331) (lf 7305766411889671651336) (lf 3244331) (lf 3244331))) (node (node (lf 85232590957989897410068490) (lf 918820090991296540) (lf 8781650082664010203198) (lf 85232590957989897410068490)) (node (lf 12886466734) (lf 116554004594746) (lf 12886466734) (lf 12886466734)) (node (lf 15101321433) (lf 1130496975964553252) (lf 15101321433) (lf 15101321433)) (node (lf 3424615) (lf 7453232280287582666764) (lf 3424615) (lf 3424615))) (node (node (lf 55528357437477) (lf 9150395800859894513704) (lf 55528357437477) (lf 55528357437477)) (node (lf 1477229061658427460) (lf 1116998268758032448) (lf 1477229061658427460) (lf 1477229061658427460)) (node (lf 131957301805228) (lf 138004279984176) (lf 131957301805228) (lf 131957301805228)) (node (lf 1008898684568207400) (lf 7010510428015306260502) (lf 1008898684568207400) (lf 1008898684568207400))))) (node (node (node (node (lf 548871) (lf 981879286095626284) (lf 7969849206241004863510) (lf 548871)) (node (lf 88859811084653856798556166) (lf 918826688732299304) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 981896882577490058) (lf 112157300392012) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 202317723713584) (lf 1130517868833275972) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 42334217805837) (lf 1116998268757737483) (lf 7969849213937586257956) (lf 42334217805837)) (node (lf 1062946280693907596) (lf 8855301941074556616748) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 132506252353743) (lf 1130480481410842632) (lf 132506252353743) (lf 132506252353743)) (node (lf 3293443) (lf 7969669054559328321544) (lf 3293443) (lf 3293443))) (node (node (lf 1220629) (lf 1117019159478976523) (lf 7969903260431649685546) (lf 1220629)) (node (lf 134152566751396) (lf 9150539922645040398388) (lf 134152566751396) (lf 134152566751396)) (node (lf 1558297154224275482) (lf 1103496267847827476) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3342663) (lf 7969903241739952013320) (lf 3342663) (lf 3342663))) (node (node (lf 2080595991) (lf 954848888681562140) (lf 1044953874362466378) (lf 2080595991)) (node (lf 14161584323) (lf 1035951066443415610) (lf 14161584323) (lf 14161584323)) (node (lf 1612349146651181126) (lf 1130507971215212582) (lf 1612349146651181126) (lf 1612349146651181126)) (node (lf 3424627) (lf 7969876222341210996748) (lf 3424627) (lf 3424627)))) (node (node (node (lf 1597579) (lf 981883680853491723) (lf 7969903249436533407766) (lf 1597579)) (node (lf 3288670245) (lf 8486484150990983086120) (lf 3288670245) (lf 3288670245)) (node (lf 112713566560397) (lf 9150593983432754987092) (lf 112713566560397) (lf 112713566560397)) (node (lf 1085497268139327664) (lf 134705745281094) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 647215) (lf 1008922873824018516) (lf 8191147093527231856678) (lf 647215)) (node (lf 12819243183) (lf 8486484153190006341676) (lf 12819243183) (lf 12819243183)) (node (lf 14295916739) (lf 1103489669972656136) (lf 14295916739) (lf 14295916739)) (node (lf 3244303) (lf 1044925282630533128) (lf 3244303) (lf 3244303))) (node (node (lf 117110136348821) (lf 756690506016423964) (lf 7969885249331675054128) (lf 117110136348821)) (node (lf 991273) (lf 1008905279691817012) (lf 991273) (lf 991273)) (node (lf 15101305037) (lf 1103490770423824406) (lf 15101305037) (lf 15101305037)) (node (lf 3391829) (lf 6124985642184786214924) (lf 3391829) (lf 3391829))) (node (node (lf 1302685) (lf 1080949679992897564) (lf 1302685) (lf 1302685)) (node (lf 116561924366530) (lf 8043735284817523802176) (lf 116561924366530) (lf 116561924366530)) (node (lf 131407143297191) (lf 1130500274902138922) (lf 131407143297191) (lf 131407143297191)) (node (lf 3441023) (lf 7453178241490100633620) (lf 3441023) (lf 3441023)))) (node (node (node (lf 11074084997) (lf 116557561364538) (lf 1044926383350136858) (lf 11074084997)) (node (lf 1044928033423917192) (lf 1080956277062713384) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1695823) (lf 1117015860944044118) (lf 1695823) (lf 1695823)) (node (lf 1859763) (lf 1103512764549021776) (lf 1859763) (lf 1859763))) (node (node (lf 7600842271574581133446) (lf 136348502523990) (lf 7674737338654227218470) (lf 7600842271574581133446)) (node (lf 91882494649641645491159056) (lf 98961818337332) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 9002984002601856041108) (lf 1103463281961631756) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3178789) (lf 7674611221371986198536) (lf 3178789) (lf 3178789))) (node (node (lf 118757323341960) (lf 7084360458003596869660) (lf 1044943977952362558) (lf 118757323341960)) (node (lf 434221) (lf 981890277923356730) (lf 434221) (lf 434221)) (node (lf 123160269373646) (lf 1130507970409906202) (lf 123160269373646) (lf 123160269373646)) (node (lf 3408225) (lf 7674521151578461880332) (lf 3408225) (lf 3408225))) (node (node (lf 2886000675) (lf 9150359772062875484200) (lf 2886000675) (lf 2886000675)) (node (lf 126457663250566) (lf 8486484164185122619456) (lf 126457663250566) (lf 126457663250566)) (node (lf 1117024664621465768) (lf 1103489672657010736) (lf 1117024664621465768) (lf 1117024664621465768)) (node (lf 1035913683047514123) (lf 7674755343157132083220) (lf 1035913683047514123) (lf 1035913683047514123)))) (node (node (node (lf 1122313) (lf 136348770959418) (lf 1044946174559731738) (lf 1122313)) (node (lf 3288703019) (lf 954857684640153644) (lf 3288703019) (lf 3288703019)) (node (lf 14966972619) (lf 123152416669792) (lf 14966972619) (lf 14966972619)) (node (lf 2056413) (lf 7231754255613330292744) (lf 2056413) (lf 2056413))) (node (node (lf 1712273) (lf 123154362876000) (lf 1071984265803972646) (lf 1712273)) (node (lf 7084346957107568115856) (lf 8855301945472603127860) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 66526426882133) (lf 1130517865075179532) (lf 66526426882133) (lf 66526426882133)) (node (lf 3211569) (lf 1044939576281907208) (lf 3211569) (lf 3211569))) (node (node (lf 981870491076804746) (lf 1008892084880883740) (lf 1044943978355015748) (lf 981870491076804746)) (node (lf 12819218590) (lf 1080980466318344250) (lf 12819218590) (lf 12819218590)) (node (lf 15101272273) (lf 1103489671851704356) (lf 15101272273) (lf 15101272273)) (node (lf 3359083) (lf 7010528436916257636364) (lf 3359083) (lf 3359083))) (node (node (lf 88255274414891845003001860) (lf 981877083783774248) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1663051) (lf 1080969471202246720) (lf 1663051) (lf 1663051)) (node (lf 7584211047) (lf 1103490773108179006) (lf 7584211047) (lf 7584211047)) (node (lf 1035920282600914984) (lf 7969741119849947774998) (lf 1035920282600914984) (lf 1035920282600914984))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1035922479140667403) (lf 7305793441184017317910) (lf 77978150488493595035746308)) (node (lf 783718705347707014) (lf 954855486690852904) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 44535388921869) (lf 981901273039814740) (lf 44535388921869) (lf 44535388921869)) (node (lf 132507192107185) (lf 1130525565414785092) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 112711552868493) (lf 981896878281670732) (lf 7969903257133114802212) (lf 112711552868493)) (node (lf 3288719403) (lf 918828888695078956) (lf 3288719403) (lf 3288719403)) (node (lf 1080987069898670284) (lf 1130485978969063432) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 3178761) (lf 6125012661583527231496) (lf 3178761) (lf 3178761))) (node (node (lf 10182981059645083369476) (lf 131950724382826) (lf 1044957170749915178) (lf 10182981059645083369476)) (node (lf 516147) (lf 1035926877187522612) (lf 516147) (lf 516147)) (node (lf 122610379350219) (lf 1130534358286712852) (lf 122610379350219) (lf 122610379350219)) (node (lf 3162443) (lf 8191291192222633558024) (lf 3162443) (lf 3162443))) (node (node (lf 6375596055) (lf 8855392004271011168284) (lf 8781650092559614853200) (lf 6375596055)) (node (lf 15235342531) (lf 136347495727162) (lf 15235342531) (lf 15235342531)) (node (lf 131407277777123) (lf 1130512369261789222) (lf 131407277777123) (lf 131407277777123)) (node (lf 3375481) (lf 7674737324360576057356) (lf 3375481) (lf 3375481)))) (node (node (node (lf 7158066364012550996100) (lf 1035926877187244043) (lf 1044949472826228758) (lf 7158066364012550996100)) (node (lf 97318121824421) (lf 1008898682219397160) (lf 97318121824421) (lf 97318121824421)) (node (lf 130306155323589) (lf 9150621005030519259220) (lf 130306155323589) (lf 130306155323589)) (node (lf 2056437) (lf 1103496271471706186) (lf 2056437) (lf 2056437))) (node (node (lf 1302673) (lf 1117009264881107028) (lf 7453340380972290916390) (lf 1302673)) (node (lf 16040452267) (lf 1035922479141126188) (lf 16040452267) (lf 16040452267)) (node (lf 1744981) (lf 1103492968507588616) (lf 1744981) (lf 1744981)) (node (lf 3178773) (lf 7231871349203642138632) (lf 3178773) (lf 3178773))) (node (node (lf 10256777031044682629126) (lf 6641602571436743295004) (lf 8191327243009885143088) (lf 10256777031044682629126)) (node (lf 1405189058732654632) (lf 98963160858676) (lf 1405189058732654632) (lf 1405189058732654632)) (node (lf 14832738461) (lf 1103496267982045206) (lf 14832738461) (lf 14832738461)) (node (lf 3359063) (lf 7231790286609372577804) (lf 3359063) (lf 3359063))) (node (node (lf 15101075615) (lf 9150620974244193681436) (lf 15101075615) (lf 15101075615)) (node (lf 954875284410613892) (lf 954868681233039424) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 8781695141208057757862) (lf 1103490771766001706) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 774704907143184412) (lf 8191102047635353419796) (lf 774704907143184412) (lf 774704907143184412)))) (node (node (node (lf 13221601413) (lf 119855827861562) (lf 7674638252865355120666) (lf 13221601413)) (node (lf 58827831877675) (lf 7084360466799689891884) (lf 58827831877675) (lf 58827831877675)) (node (lf 7449747535) (lf 136347495776342) (lf 7449747535) (lf 7449747535)) (node (lf 2007253) (lf 134705745428568) (lf 2007253) (lf 2007253))) (node (node (lf 5435957261) (lf 1035947767908483083) (lf 8781541983078813581350) (lf 5435957261)) (node (lf 106114751783081) (lf 1035926877187293236) (lf 106114751783081) (lf 106114751783081)) (node (lf 52232775721031) (lf 1103472078054785036) (lf 52232775721031) (lf 52232775721031)) (node (lf 3162407) (lf 7305703361494888349704) (lf 3162407) (lf 3162407))) (node (node (lf 50031738724379) (lf 8043591149838238384156) (lf 8191264200311683235902) (lf 50031738724379)) (node (lf 4362592315) (lf 105560230330426) (lf 4362592315) (lf 4362592315)) (node (lf 123160269275294) (lf 1130514567479771162) (lf 123160269275294) (lf 123160269275294)) (node (lf 3514795) (lf 7010456379322219577356) (lf 3514795) (lf 3514795))) (node (node (lf 15235063971) (lf 7822230227550390878248) (lf 15235063971) (lf 15235063971)) (node (lf 4765294601) (lf 1008911876358930496) (lf 4765294601) (lf 4765294601)) (node (lf 58830516477995) (lf 1103492971191943216) (lf 58830516477995) (lf 58830516477995)) (node (lf 774711497837576203) (lf 7010456384819777716246) (lf 774711497837576203) (lf 774711497837576203)))) (node (node (node (lf 11342585993) (lf 981890277923356683) (lf 6494001601647080685604) (lf 11342585993)) (node (lf 3288703013) (lf 94564711350316) (lf 3288703013) (lf 3288703013)) (node (lf 16040845519) (lf 1080987063388291168) (lf 16040845519) (lf 16040845519)) (node (lf 137455329968348) (lf 8781280757807751200776) (lf 137455329968348) (lf 137455329968348))) (node (node (lf 1812111379) (lf 1117015862219309152) (lf 7453340383171314171946) (lf 1812111379)) (node (lf 8855301943827497287824) (lf 8265060178308352278580) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 6510288981) (lf 138004279689228) (lf 6510288981) (lf 6510288981)) (node (lf 3522871) (lf 7674728314962298044424) (lf 3522871) (lf 3522871))) (node (node (lf 1946329101) (lf 1080949679992553500) (lf 8191291225207982391364) (lf 1946329101)) (node (lf 532529) (lf 6711590970) (lf 532529) (lf 532529)) (node (lf 7181475939) (lf 1130514568150859812) (lf 7181475939) (lf 7181475939)) (node (lf 3162479) (lf 7969759128750899150860) (lf 3162479) (lf 3162479))) (node (node (lf 99517145063557) (lf 92366090747944) (lf 99517145063557) (lf 99517145063557)) (node (lf 58829979607107) (lf 9150539935839179931724) (lf 58829979607107) (lf 58829979607107)) (node (lf 110620845065368920025317422) (lf 1130517868430622782) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 1080956278874701864) (lf 6494019608349008805910) (lf 1080956278874701864) (lf 1080956278874701864))))) (node (node (node (node (lf 1335429) (lf 98965106671668) (lf 8191237156723686408214) (lf 1335429)) (node (lf 1035923583015338118) (lf 9150539916047970631720) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 12248998395249496195084) (lf 1080980466318360660) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 132507057856721) (lf 1130534361507938372) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 7527046280383705464964) (lf 1035940071326973963) (lf 8191120071929467584550) (lf 7527046280383705464964)) (node (lf 3154468903) (lf 8265096202707324796972) (lf 3154468903) (lf 3154468903)) (node (lf 1080987069898670224) (lf 1103473177297993736) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 3293449) (lf 7674539163777948139528) (lf 3293449) (lf 3293449))) (node (node (lf 117108525670547) (lf 6346436651858344083484) (lf 7969849220534656024624) (lf 117108525670547)) (node (lf 319511) (lf 8265123228703135580212) (lf 319511) (lf 319511)) (node (lf 9224371956933029609626) (lf 1103473178237517846) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3375437) (lf 1044953869933281288) (lf 3375437) (lf 3375437))) (node (node (lf 1564831) (lf 85769021210652) (lf 1564831) (lf 1564831)) (node (lf 46734412128323) (lf 131948912394298) (lf 46734412128323) (lf 46734412128323)) (node (lf 131407277777063) (lf 1130517866820010022) (lf 131407277777063) (lf 131407277777063)) (node (lf 3473785) (lf 8191264172823892541452) (lf 3473785) (lf 3473785)))) (node (node (node (lf 2483101701) (lf 1116991671687872523) (lf 1071984264730230806) (lf 2483101701)) (node (lf 128104984289447) (lf 9150593959243499175976) (lf 128104984289447) (lf 128104984289447)) (node (lf 121509793800333) (lf 1008926169741606998) (lf 121509793800333) (lf 121509793800333)) (node (lf 2056439) (lf 138004280197194) (lf 2056439) (lf 2056439))) (node (node (lf 1433739) (lf 123154362794070) (lf 1044939578295173158) (lf 1433739)) (node (lf 1450033) (lf 8855473077860397006892) (lf 1450033) (lf 1450033)) (node (lf 1531272257522515988) (lf 1103500665089097736) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3162391) (lf 7969741112153366380552) (lf 3162391) (lf 3162391))) (node (node (lf 14563860629) (lf 7822194192156302082076) (lf 7453367415764194721854) (lf 14563860629)) (node (lf 11584834533905444192282) (lf 8855473082258443518004) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 6510338139) (lf 1130525562327777302) (lf 6510338139) (lf 6510338139)) (node (lf 3490135) (lf 7969660049559096819724) (lf 3490135) (lf 3490135))) (node (node (lf 15101075613) (lf 774711498777133096) (lf 15101075613) (lf 15101075613)) (node (lf 6912925767) (lf 1008911876090413120) (lf 6912925767) (lf 6912925767)) (node (lf 136905372803303) (lf 1130517867088445482) (lf 136905372803303) (lf 136905372803303)) (node (lf 85771235573788) (lf 7453277320681902964756) (lf 85771235573788) (lf 85771235573788)))) (node (node (node (lf 73735) (lf 9328951354) (lf 1044939577489866778) (lf 73735)) (node (lf 90068884532267570048622602) (lf 8264952087519248678956) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 6375989319) (lf 9150593986731289870426) (lf 6375989319) (lf 6375989319)) (node (lf 25233924184) (lf 138004280361054) (lf 25233924184) (lf 25233924184))) (node (node (lf 9731940489) (lf 1117012563415990362) (lf 1044946175365038118) (lf 9731940489)) (node (lf 97318390276241) (lf 7527136372163099492404) (lf 97318390276241) (lf 97318390276241)) (node (lf 52232641372183) (lf 1130496974353940492) (lf 52232641372183) (lf 52232641372183)) (node (lf 3309863) (lf 8191147077034557440008) (lf 3309863) (lf 3309863))) (node (node (lf 85231410240267290920763402) (lf 810733701947621404) (lf 8781587032269226901566) (lf 85231410240267290920763402)) (node (lf 4228341791) (lf 981896874993221690) (lf 4228341791) (lf 4228341791)) (node (lf 193520556818520) (lf 138004279803930) (lf 193520556818520) (lf 193520556818520)) (node (lf 3457381) (lf 8781343810401557757964) (lf 3457381) (lf 3457381))) (node (node (lf 12013887651) (lf 810740298614734888) (lf 12013887651) (lf 12013887651)) (node (lf 5973352517) (lf 9150593972437638709312) (lf 5973352517) (lf 5973352517)) (node (lf 1630361895557480490) (lf 1103500667773452336) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 864783496492089384) (lf 7231862349700968775702) (lf 864783496492089384) (lf 864783496492089384)))) (node (node (node (lf 221195) (lf 1035933476472012864) (lf 1044926384021225508) (lf 221195)) (node (lf 130304007577771) (lf 1116987273641410604) (lf 130304007577771) (lf 130304007577771)) (node (lf 6510223437) (lf 131948912394340) (lf 6510223437) (lf 6510223437)) (node (lf 25636356158) (lf 7674512142180183867400) (lf 25636356158) (lf 25636356158))) (node (node (lf 10134659219) (lf 131950724382820) (lf 1044939578563608618) (lf 10134659219)) (node (lf 483379) (lf 9150503893848021368884) (lf 483379) (lf 483379)) (node (lf 136904298930389) (lf 1130494775867523092) (lf 136904298930389) (lf 136904298930389)) (node (lf 3309881) (lf 8781532959386884407304) (lf 3309881) (lf 3309881))) (node (node (lf 86322065875085) (lf 8265006121918684200988) (lf 1071984267817238596) (lf 86322065875085)) (node (lf 4765294659) (lf 136347495612474) (lf 4765294659) (lf 4765294659)) (node (lf 195719848542276) (lf 1130525563267301412) (lf 195719848542276) (lf 195719848542276)) (node (lf 3375473) (lf 7674638245168773726220) (lf 3375473) (lf 3375473))) (node (node (lf 774711505958748292) (lf 864783493203755048) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 99740291233317385788735498) (lf 1080976068271849548) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 131957436235950) (lf 134705745215550) (lf 131957436235950) (lf 131957436235950)) (node (lf 810742494416699403) (lf 7674638250666331865110) (lf 810742494416699403) (lf 810742494416699403)))))) (node (node (node (node (node (lf 286725) (lf 864785690750451723) (lf 7305766419586253045782) (lf 286725)) (node (lf 6912548903) (lf 8855301938875533361192) (lf 6912548903) (lf 6912548903)) (node (lf 8043708269824413548682) (lf 1008918473428697164) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1974385) (lf 1130512371275055172) (lf 1974385) (lf 1974385))) (node (node (lf 1400971) (lf 1080969472745799744) (lf 1044931881579446308) (lf 1400971)) (node (lf 130303739076749) (lf 864785693166534700) (lf 130303739076749) (lf 130303739076749)) (node (lf 101553901350691461298487312) (lf 9150666050922397696102) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 3227907) (lf 7305586267904576503816) (lf 3227907) (lf 3227907))) (node (node (lf 12013756563) (lf 1080990361923141643) (lf 7674737340853250474026) (lf 12013756563)) (node (lf 434197) (lf 8486457135990288580660) (lf 434197) (lf 434197)) (node (lf 1794139) (lf 1103490770289606676) (lf 1794139) (lf 1794139)) (node (lf 3211591) (lf 1044943974328483848) (lf 3211591) (lf 3211591))) (node (node (lf 121506572181645) (lf 8043699236229295472668) (lf 1044953874094030918) (lf 121506572181645)) (node (lf 97322144410151951708749891) (lf 1080983764853276730) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 1892455) (lf 1103478676869480486) (lf 1892455) (lf 1892455)) (node (lf 3506545) (lf 7969849200743446724620) (lf 3506545) (lf 3506545)))) (node (node (node (lf 1597575) (lf 918833285130780683) (lf 8191246163922941165590) (lf 1597575)) (node (lf 3288670247) (lf 1080956277062549544) (lf 3288670247) (lf 3288670247)) (node (lf 121510062301387) (lf 8486511196778003169364) (lf 121510062301387) (lf 121510062301387)) (node (lf 1085498367919587504) (lf 1130522267014070342) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 385041) (lf 1117004867103031372) (lf 7453277330577507614758) (lf 385041)) (node (lf 7449600047) (lf 94564711579692) (lf 7449600047) (lf 7449600047)) (node (lf 6107619411) (lf 1130500272620437512) (lf 6107619411) (lf 6107619411)) (node (lf 3326221) (lf 7453223270889304653832) (lf 3326221) (lf 3326221))) (node (node (lf 14295408773) (lf 756690505076899868) (lf 7969876242132420296752) (lf 14295408773)) (node (lf 991285) (lf 9150566944242804670516) (lf 991285) (lf 991285)) (node (lf 14832853197) (lf 1130507970141470742) (lf 14832853197) (lf 14832853197)) (node (lf 3178833) (lf 5534689831825006821388) (lf 3178833) (lf 3178833))) (node (node (lf 12819095703) (lf 1008892085552283676) (lf 12819095703) (lf 12819095703)) (node (lf 55531042086981) (lf 8043699256020504772672) (lf 55531042086981) (lf 55531042086981)) (node (lf 127008828350631) (lf 138004279902246) (lf 127008828350631) (lf 127008828350631)) (node (lf 3359103) (lf 7305586274501646270484) (lf 3359103) (lf 3359103)))) (node (node (node (lf 2483200005) (lf 112155286781963) (lf 7305658335394219212826) (lf 2483200005)) (node (lf 128104984289417) (lf 1035920280386322472) (lf 128104984289417) (lf 128104984289417)) (node (lf 8707854109071898132620) (lf 123152013983830) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 2056403) (lf 1130525566220091472) (lf 2056403) (lf 2056403))) (node (node (lf 1433759) (lf 126453166162006) (lf 7969876236634862157862) (lf 1433759)) (node (lf 91882494649641645491191848) (lf 864790088797077556) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 121510330671253) (lf 138004279656456) (lf 121510330671253) (lf 121510330671253)) (node (lf 3244315) (lf 7231889363602151653384) (lf 3244315) (lf 3244315))) (node (node (lf 1777813) (lf 774704904928591900) (lf 7453376422963449479230) (lf 1777813)) (node (lf 532533) (lf 918839882200645690) (lf 532533) (lf 532533)) (node (lf 6376087631) (lf 1130494776270176282) (lf 6376087631) (lf 6376087631)) (node (lf 3490139) (lf 7231799293808627335180) (lf 3490139) (lf 3490139))) (node (node (lf 1335331) (lf 8486276985408123666472) (lf 1335331) (lf 1335331)) (node (lf 113263053914246) (lf 1116998268757917760) (lf 113263053914246) (lf 113263053914246)) (node (lf 1117024664621465768) (lf 138004279935018) (lf 1117024664621465768) (lf 1117024664621465768)) (node (lf 1008892084880637963) (lf 7969876226739257507860) (lf 1008892084880637963) (lf 1008892084880637963)))) (node (node (node (lf 1237127) (lf 131950724382778) (lf 7453376403172240179226) (lf 1237127)) (node (lf 95668988559498) (lf 9150395803058917769260) (lf 95668988559498) (lf 95668988559498)) (node (lf 14966989007) (lf 1080983764853407834) (lf 14966989007) (lf 14966989007)) (node (lf 136905574121688) (lf 5534653800828964536328) (lf 136905574121688) (lf 136905574121688))) (node (node (lf 11879456905) (lf 1035951068658057312) (lf 8191327237512327004198) (lf 11879456905)) (node (lf 132504104607913) (lf 864790091213045812) (lf 132504104607913) (lf 132504104607913)) (node (lf 1777753) (lf 1130512367516958732) (lf 1777753) (lf 1777753)) (node (lf 3260715) (lf 7453340364479616499720) (lf 3260715) (lf 3260715))) (node (node (lf 711654513434574986) (lf 954848888547131420) (lf 1071984267414585406) (lf 711654513434574986)) (node (lf 12886466718) (lf 1008922871206674490) (lf 12886466718) (lf 12886466718)) (node (lf 15101321425) (lf 1103478676735262756) (lf 15101321425) (lf 15101321425)) (node (lf 3457383) (lf 7969741114352389636108) (lf 3457383) (lf 3457383))) (node (node (lf 55528894308389) (lf 864783491727310888) (lf 55528894308389) (lf 55528894308389)) (node (lf 1477229060987322376) (lf 1035933474525855808) (lf 1477229060987322376) (lf 1477229060987322376)) (node (lf 1957999) (lf 1103512762401538096) (lf 1957999) (lf 1957999)) (node (lf 92368037249064) (lf 7305658333195195957270) (lf 92368037249064) (lf 92368037249064))))) (node (node (node (node (lf 286739) (lf 1008900883591462956) (lf 8191210135125922136086) (lf 286739)) (node (lf 127004935774371) (lf 918826689671823400) (lf 127004935774371) (lf 127004935774371)) (node (lf 981897982089117834) (lf 1117004865827799116) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1657386792661942320) (lf 1103500669115629636) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 80999653353768227677749252) (lf 1116998270033264704) (lf 7453367401470543560740) (lf 80999653353768227677749252)) (node (lf 1062944631225090188) (lf 9150449846254446313516) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 132506252353741) (lf 1103463281693196296) (lf 132506252353741) (lf 132506252353741)) (node (lf 3318163) (lf 8191029983444245594120) (lf 3318163) (lf 3318163))) (node (node (lf 46732801187861) (lf 1117019160754192486) (lf 8191264189316566958122) (lf 46732801187861)) (node (lf 134152566751380) (lf 981883680853770292) (lf 134152566751380) (lf 134152566751380)) (node (lf 1558297154224209946) (lf 1130517865612050452) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3408201) (lf 8191264170624869285896) (lf 3408201) (lf 3408201))) (node (node (lf 4228112411) (lf 8265096193911231774748) (lf 1044957172897398858) (lf 4228112411)) (node (lf 15235326147) (lf 1117015860944044090) (lf 15235326147) (lf 15235326147)) (node (lf 1612349146651181094) (lf 1103489671985922086) (lf 1612349146651181094) (lf 1612349146651181094)) (node (lf 3473779) (lf 8191237151226128269324) (lf 3473779) (lf 3473779)))) (node (node (node (lf 1335443) (lf 1008905281637974068) (lf 1044946174291296278) (lf 1335443)) (node (lf 26940786647049) (lf 981877084857778216) (lf 26940786647049) (lf 26940786647049)) (node (lf 121509793849485) (lf 116555346903124) (lf 121509793849485) (lf 121509793849485)) (node (lf 811091) (lf 138004280164422) (lf 811091) (lf 811091))) (node (node (lf 81605370723245044590002182) (lf 116557293060180) (lf 1044931881713664038) (lf 81605370723245044590002182)) (node (lf 16040468655) (lf 981879283881033772) (lf 16040468655) (lf 16040468655)) (node (lf 14295916691) (lf 1130511267736879112) (lf 14295916691) (lf 14295916691)) (node (lf 3260687) (lf 6272640657369000624136) (lf 3260687) (lf 3260687))) (node (node (lf 117110136283269) (lf 756690506419077148) (lf 7674755358550294872112) (lf 117110136283269)) (node (lf 4362510377) (lf 8855446060660679245876) (lf 4362510377) (lf 4362510377)) (node (lf 15101304989) (lf 1130512368188047382) (lf 15101304989) (lf 15101304989)) (node (lf 3424597) (lf 6272559594774731063308) (lf 3424597) (lf 3424597))) (node (node (lf 12953313437) (lf 1116978477548732444) (lf 12953313437) (lf 12953313437)) (node (lf 954875284410613892) (lf 8265096213702441074752) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 135805189808295) (lf 1130507971483648042) (lf 135805189808295) (lf 135805189808295)) (node (lf 3473791) (lf 7453223277486374420500) (lf 3473791) (lf 3473791)))) (node (node (node (lf 13221568645) (lf 9060401210) (lf 7453250302382673575962) (lf 13221568645)) (node (lf 1044931881915957384) (lf 1116985074618548264) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 5436465227) (lf 131948912345174) (lf 5436465227) (lf 5436465227)) (node (lf 1728691) (lf 1130534362313244752) (lf 1728691) (lf 1728691))) (node (node (lf 1187857) (lf 136347495612427) (lf 7969885243834116915238) (lf 1187857)) (node (lf 97318524526761) (lf 981883680853540916) (lf 97318524526761) (lf 97318524526761)) (node (lf 9003002017000365523092) (lf 1130484879725854732) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3195173) (lf 7969759126551875895304) (lf 3195173) (lf 3195173))) (node (node (lf 1269787) (lf 7527082315773431414812) (lf 8781541996272953114686) (lf 1269787)) (node (lf 434205) (lf 1008911876090232890) (lf 434205) (lf 434205)) (node (lf 1008928926708908190) (lf 1130511268944838682) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3440993) (lf 7969669056758351577100) (lf 3440993) (lf 3440993))) (node (node (lf 11208532131) (lf 810740295796162600) (lf 11208532131) (lf 11208532131)) (node (lf 1035941177349128326) (lf 981890278997311552) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 136355549880488) (lf 1130511270421233712) (lf 136355549880488) (lf 136355549880488)) (node (lf 1080949681536499740) (lf 7969903248337021779988) (lf 1080949681536499740) (lf 1080949681536499740)))) (node (node (node (lf 2751602697) (lf 918839882200645643) (lf 1044949473094664218) (lf 2751602697)) (node (lf 26941055131661) (lf 94563771826220) (lf 26941055131661) (lf 26941055131661)) (node (lf 16040714443) (lf 1080987063388242016) (lf 16040714443) (lf 16040714443)) (node (lf 2007277) (lf 7305541231908302716936) (lf 2007277) (lf 2007277))) (node (node (lf 14027202705) (lf 1080987064931844192) (lf 7453277332776530870314) (lf 14027202705)) (node (lf 8855301943827497320616) (lf 9150449850652492824628) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 6510288983) (lf 1103500665357533196) (lf 6510288983) (lf 6510288983)) (node (lf 3244337) (lf 8781505937789120135176) (lf 3244337) (lf 3244337))) (node (node (lf 981871590588432522) (lf 85768618328092) (lf 7674755369545411149892) (lf 981871590588432522)) (node (lf 1581121) (lf 1117009263874179130) (lf 1581121) (lf 1581121)) (node (lf 1013431976714764496) (lf 1130511269615927332) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3391851) (lf 7231889365801174908940) (lf 3391851) (lf 3391851))) (node (node (lf 99517145063587) (lf 1008898681950650408) (lf 99517145063587) (lf 99517145063587)) (node (lf 50032947060803) (lf 1116998268758081600) (lf 50032947060803) (lf 50032947060803)) (node (lf 7584210991) (lf 1130512370872401982) (lf 7584210991) (lf 7584210991)) (node (lf 92368037298216) (lf 8191102048734865047574) (lf 92368037298216) (lf 92368037298216))))) (node (node (node (node (lf 1106053) (lf 94565113888779) (lf 7453367393773962166294) (lf 1106053)) (node (lf 8486285992611741450374) (lf 8486457129393218813992) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 42336231399437) (lf 1008922871206690900) (lf 42336231399437) (lf 42336231399437)) (node (lf 132507192074449) (lf 134705745264708) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 112711552966797) (lf 1008918476045942860) (lf 1044953871812329508) (lf 112711552966797)) (node (lf 3288719399) (lf 918828889097732140) (lf 3288719399) (lf 3288719399)) (node (lf 1008921229322190992) (lf 1130488177992351752) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 3211529) (lf 6493947543058389352456) (lf 3211529) (lf 3211529))) (node (node (lf 12147925139) (lf 136348770959466) (lf 8781650071668893925418) (lf 12147925139)) (node (lf 417815) (lf 98963160743988) (lf 417815) (lf 417815)) (node (lf 122610245001371) (lf 1130488178931875862) (lf 122610245001371) (lf 122610245001371)) (node (lf 3195211) (lf 1044949471886704648) (lf 3195211) (lf 3195211))) (node (node (lf 6375858207) (lf 1008892084881113116) (lf 1044957173836922968) (lf 6375858207)) (node (lf 8338874188302428700867) (lf 126450951569466) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 128108608643271) (lf 1103492970520854566) (lf 128108608643271) (lf 128108608643271)) (node (lf 3408249) (lf 7969885229540465754124) (lf 3408249) (lf 3408249)))) (node (node (node (lf 1089541) (lf 98963160465419) (lf 8191327228716233981974) (lf 1089541)) (node (lf 92919941079177) (lf 8486511172588747358248) (lf 92919941079177) (lf 92919941079177)) (node (lf 114912724033677) (lf 1080980466318524500) (lf 114912724033677) (lf 114912724033677)) (node (lf 2007267) (lf 1130517869235929162) (lf 2007267) (lf 2007267))) (node (node (lf 1433745) (lf 1117009263874179083) (lf 7674701309857208188966) (lf 1433745)) (node (lf 12819226791) (lf 1080958476085919788) (lf 12819226791) (lf 12819226791)) (node (lf 48933972369477) (lf 1130514566271811592) (lf 48933972369477) (lf 48933972369477)) (node (lf 3195157) (lf 7305658325498614562824) (lf 3195157) (lf 3195157))) (node (node (lf 86871553228934) (lf 774704901707366428) (lf 1044953872617635888) (lf 86871553228934)) (node (lf 3959775259) (lf 1080962874132430900) (lf 3959775259) (lf 3959775259)) (node (lf 8265136760400524181660) (lf 1130517865746268182) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3408215) (lf 7305577262904345001996) (lf 3408215) (lf 3408215))) (node (node (lf 1286289) (lf 1116978477548781596) (lf 1286289) (lf 1286289)) (node (lf 116561924366468) (lf 8855392024062220468288) (lf 116561924366468) (lf 116561924366468)) (node (lf 9076843046387410583718) (lf 1130512369530224682) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 810733703893778460) (lf 1044926382947483668) (lf 810733703893778460) (lf 810733703893778460)))) (node (node (node (lf 11074183301) (lf 119852807700491) (lf 7453340374375221149722) (lf 11074183301)) (node (lf 58827831894059) (lf 7527082324569524437036) (lf 58827831894059) (lf 58827831894059)) (node (lf 5302214727) (lf 1008926170010091610) (lf 5302214727) (lf 5302214727)) (node (lf 2007221) (lf 1103512765085892696) (lf 2007221) (lf 2007221))) (node (node (lf 3288473609) (lf 1035947770391609434) (lf 7674755353052736733222) (lf 3288473609)) (node (lf 132503030849705) (lf 98963160514612) (lf 132503030849705) (lf 132503030849705)) (node (lf 52232775720983) (lf 1130493675819008012) (lf 52232775720983) (lf 52232775720983)) (node (lf 3211559) (lf 7453277314084833198088) (lf 3211559) (lf 3211559))) (node (node (lf 32437673615379) (lf 8264952078723155656732) (lf 1044946176975650878) (lf 32437673615379)) (node (lf 4362592315) (lf 1080969471201902650) (lf 4362592315) (lf 4362592315)) (node (lf 122610177917086) (lf 1130517866014703642) (lf 122610177917086) (lf 122610177917086)) (node (lf 3375461) (lf 7453178237092054122508) (lf 3375461) (lf 3375461))) (node (node (lf 11476983971) (lf 810740297675210792) (lf 11476983971) (lf 11476983971)) (node (lf 5973352519) (lf 8486511185782886891584) (lf 5973352519) (lf 5973352519)) (node (lf 1630363545429098570) (lf 1130514568956166192) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 774711504212951080) (lf 7305604289999667413014) (lf 774711504212951080) (lf 774711504212951080)))) (node (node (node (lf 756683911430455428) (lf 1008911878707740736) (lf 7231871364596804927524) (lf 756683911430455428)) (node (lf 26941055082509) (lf 1035922479140782124) (lf 26941055082509) (lf 26941055082509)) (node (lf 8781650092566125297862) (lf 1117015860944126048) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7449862207) (lf 6124985639985762959368) (lf 7449862207) (lf 7449862207))) (node (node (lf 1812127763) (lf 126452897726564) (lf 7674701312056231444522) (lf 1812127763)) (node (lf 8855301943827363070096) (lf 918833286741590068) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 66526963769429) (lf 1130534357749841932) (lf 66526963769429) (lf 66526963769429)) (node (lf 3211577) (lf 7969876220142187741192) (lf 3211577) (lf 3211577))) (node (node (lf 10537361557) (lf 1116978477548388380) (lf 1044949475913236548) (lf 10537361557)) (node (lf 12953575601) (lf 126450683002938) (lf 12953575601) (lf 12953575601)) (node (lf 7181492323) (lf 1103496268921569316) (lf 7181492323) (lf 7181492323)) (node (lf 3244399) (lf 8191120057635816423436) (lf 3244399) (lf 3244399))) (node (node (lf 99517413499013) (lf 1080956277062320168) (lf 99517413499013) (lf 99517413499013)) (node (lf 99739700883462732043010058) (lf 981896874993303628) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 132507192058063) (lf 1103500668712976446) (lf 132507192058063) (lf 132507192058063)) (node (lf 1116985075625295912) (lf 7453250300183650320406) (lf 1116985075625295912) (lf 1116985075625295912))))) (node (node (node (node (lf 1597573) (lf 98959939239947) (lf 1044942875756363798) (lf 1597573)) (node (lf 1384489) (lf 1008898681950879784) (lf 1384489) (lf 1384489)) (node (lf 1495239061920104460) (lf 1117009263874195540) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 132507057856689) (lf 1130514570432561222) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 7527046286980976582794) (lf 112157300195339) (lf 1044928583178731558) (lf 7527046286980976582794)) (node (lf 4228243499) (lf 8855392013067104190508) (lf 4228243499) (lf 4228243499)) (node (lf 1080987069898653840) (lf 1130494775062216712) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 3178765) (lf 1044919785072312328) (lf 3178765) (lf 3178765))) (node (node (lf 117110136283283) (lf 6641584557038233780252) (lf 1044939578966261808) (lf 117110136283283)) (node (lf 4228177943) (lf 981883681524891700) (lf 4228177943) (lf 4228177943)) (node (lf 9224362949183415074970) (lf 1130494776001740822) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3391821) (lf 8781623031379431981064) (lf 3391821) (lf 3391821))) (node (node (lf 1826975) (lf 1080949679992782876) (lf 1826975) (lf 1826975)) (node (lf 55531042021443) (lf 136347495776314) (lf 55531042021443) (lf 55531042021443)) (node (lf 135805324288199) (lf 1103500667102363686) (lf 135805324288199) (lf 135805324288199)) (node (lf 3506553) (lf 1044946173620207628) (lf 3506553) (lf 3506553)))) (node (node (node (lf 4630585349) (lf 105557411708935) (lf 7453223280784909303834) (lf 4630585349)) (node (lf 128104447402121) (lf 1035920280117870632) (lf 128104447402121) (lf 128104447402121)) (node (lf 130305886822541) (lf 119853479051350) (lf 130305886822541) (lf 130305886822541)) (node (lf 2023651) (lf 1130534361910591562) (lf 2023651) (lf 2023651))) (node (node (lf 1695883) (lf 123151745466379) (lf 8781505954281794551846) (lf 1695883)) (node (lf 62126769446957) (lf 9150620983040286703660) (lf 62126769446957) (lf 62126769446957)) (node (lf 1531270608053633044) (lf 1130522262853320712) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3227927) (lf 8191102041038283653128) (lf 3227927) (lf 3227927))) (node (node (lf 1237129) (lf 774704903586414620) (lf 7674728344649111994430) (lf 1237129)) (node (lf 532539) (lf 9150620987438333214772) (lf 532539) (lf 532539)) (node (lf 6510338135) (lf 134705744887830) (lf 6510338135) (lf 6510338135)) (node (lf 3359067) (lf 8191020978444014092300) (lf 3359067) (lf 3359067))) (node (node (lf 1581201) (lf 7084324435803647606824) (lf 1581201) (lf 1581201)) (node (lf 56630151012419) (lf 105559827857472) (lf 56630151012419) (lf 56630151012419)) (node (lf 132506789404841) (lf 1103500667370799146) (lf 132506789404841) (lf 132506789404841)) (node (lf 864776899422322716) (lf 8781442893991406600212) (lf 864776899422322716) (lf 864776899422322716)))) (node (node (node (lf 188423) (lf 126450682773515) (lf 7453367395972985421850) (lf 188423)) (node (lf 90068884532267569981440010) (lf 810742497637990444) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 7449731143) (lf 119853881786458) (lf 7449731143) (lf 7449731143)) (node (lf 136905775456473) (lf 1130534363252768862) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 1187981) (lf 1117012562409111563) (lf 8781559997477323096102) (lf 1187981)) (node (lf 132503030833321) (lf 7822284277342989189172) (lf 132503030833321) (lf 132503030833321)) (node (lf 12617996333166656897094) (lf 1130500272888872972) (lf 12617996333166656897094) (lf 12617996333166656897094)) (node (lf 3326247) (lf 1044931879700398088) (lf 3326247) (lf 3326247))) (node (node (lf 85232590831888008332066826) (lf 8855247889082935050268) (lf 8191327250706466537534) (lf 85232590831888008332066826)) (node (lf 516155) (lf 1035940071326974010) (lf 516155) (lf 516155)) (node (lf 193520556769360) (lf 1130534358689366042) (lf 193520556769360) (lf 193520556769360)) (node (lf 3506533) (lf 7969732107153134878732) (lf 3506533) (lf 3506533))) (node (node (lf 15235113123) (lf 8486313014205142695976) (lf 15235113123) (lf 15235113123)) (node (lf 5436383241) (lf 1035933474257403968) (lf 5436383241) (lf 5436383241)) (node (lf 16175177933) (lf 1130522265537675312) (lf 16175177933) (lf 16175177933)) (node (lf 864783491727163403) (lf 7453223278585886048278) (lf 864783491727163403) (lf 864783491727163403)))) (node (node (node (lf 352267) (lf 1035933474257109003) (lf 7453250307880231714852) (lf 352267)) (node (lf 95119232770189) (lf 7527136367765052981292) (lf 95119232770189) (lf 95119232770189)) (node (lf 7583965261) (lf 136347495776356) (lf 7583965261) (lf 7583965261)) (node (lf 3162371) (lf 6124994647185017716744) (lf 3162371) (lf 3162371))) (node (node (lf 10403094675) (lf 136348502524004) (lf 8781505956480817807402) (lf 10403094675)) (node (lf 12148170915) (lf 954862082821095476) (lf 12148170915) (lf 12148170915)) (node (lf 15101272277) (lf 1130496974890811412) (lf 15101272277) (lf 15101272277)) (node (lf 3359035) (lf 7453376393276635529224) (lf 3359035) (lf 3359035))) (node (node (lf 121506572230797) (lf 864776897073512476) (lf 7969930297422576746566) (lf 121506572230797)) (node (lf 5033730115) (lf 1008926169741606970) (lf 5033730115) (lf 5033730115)) (node (lf 195719848542244) (lf 134705745002532) (lf 195719848542244) (lf 195719848542244)) (node (lf 3408241) (lf 7969786150348663422988) (lf 3408241) (lf 3408241))) (node (node (lf 810740302977712260) (lf 8043645199630836695080) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 113813212455107) (lf 1117004865827684428) (lf 113813212455107) (lf 113813212455107)) (node (lf 1080995317645164718) (lf 138004280098878) (lf 1080995317645164718) (lf 1080995317645164718)) (node (lf 810742500255236140) (lf 7969786155846221561878) (lf 810742500255236140) (lf 810742500255236140)))))) (node (node (node (node (node (lf 548869) (lf 981879282806915079) (lf 7453340372176197894166) (lf 548869)) (node (lf 6912532515) (lf 9150449844055423057960) (lf 6912532515) (lf 6912532515)) (node (lf 927853687049044106) (lf 9150593979034708475980) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 62129856716849) (lf 1103492972534120516) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1663115) (lf 1080969471201902603) (lf 7231979450987862016036) (lf 1663115)) (node (lf 792728653582860428) (lf 8486367059599694495788) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 123709085573325) (lf 1117024657037197418) (lf 123709085573325) (lf 123709085573325)) (node (lf 3252619) (lf 7453160220494521352200) (lf 3252619) (lf 3252619))) (node (node (lf 14161240211) (lf 1080990363735162982) (lf 8781541985277836836906) (lf 14161240211)) (node (lf 3557072917) (lf 954862084163272756) (lf 3557072917) (lf 3557072917)) (node (lf 52232909840411) (lf 1130512368053829652) (lf 52232909840411) (lf 52232909840411)) (node (lf 3227975) (lf 8781541966586139164680) (lf 3227975) (lf 3227975))) (node (node (lf 990878240020267148) (lf 8265060165114212745244) (lf 1044957172628963398) (lf 990878240020267148)) (node (lf 13356277955) (lf 1117012562409111610) (lf 13356277955) (lf 13356277955)) (node (lf 61029808365639) (lf 1130500274633703462) (lf 61029808365639) (lf 61029808365639)) (node (lf 3359091) (lf 7453367388276404027404) (lf 3359091) (lf 3359091)))) (node (node (node (lf 1204363) (lf 98965106901044) (lf 1044943975268007958) (lf 1204363)) (node (lf 26940786663433) (lf 1116985074618384424) (lf 26940786663433) (lf 26940786663433)) (node (lf 114912724082829) (lf 1008922871877861460) (lf 114912724082829) (lf 114912724082829)) (node (lf 1085498367919390896) (lf 1103503967784779846) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 647185) (lf 116557292945492) (lf 7674638259462424887334) (lf 647185)) (node (lf 11879702699) (lf 1035922479141011500) (lf 11879702699) (lf 11879702699)) (node (lf 6107586627) (lf 1103486371437723656) (lf 6107586627) (lf 6107586627)) (node (lf 3162383) (lf 7674584199774221926408) (lf 3162383) (lf 3162383))) (node (node (lf 14295670933) (lf 8043537106642709839900) (lf 7453376415266868084784) (lf 14295670933)) (node (lf 532521) (lf 1008905279289163828) (lf 532521) (lf 532521)) (node (lf 14832853149) (lf 1103489670912180246) (lf 14832853149) (lf 14832853149)) (node (lf 3342673) (lf 5682263784414951669772) (lf 3342673) (lf 3342673))) (node (node (lf 14966579351) (lf 8855446047466539712540) (lf 14966579351) (lf 14966579351)) (node (lf 117111747289283) (lf 9150503900445091135552) (lf 117111747289283) (lf 117111747289283)) (node (lf 135805726941383) (lf 1103512761730449446) (lf 135805726941383) (lf 135805726941383)) (node (lf 3383707) (lf 7453160227091591118868) (lf 3383707) (lf 3383707)))) (node (node (node (lf 4630683653) (lf 112159514787898) (lf 7453232287984164061210) (lf 4630683653)) (node (lf 792726454291169416) (lf 8855473075661373751336) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 8707854107422429315212) (lf 123152416637014) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2056371) (lf 134705745363024) (lf 2056371) (lf 2056371))) (node (node (lf 1695903) (lf 9329000534) (lf 8191237165519779430438) (lf 1695903)) (node (lf 91882494582086001678942224) (lf 918833285130829876) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 9003002018649834406084) (lf 1103512759717183496) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3277083) (lf 7305676339897124077576) (lf 3277083) (lf 3277083))) (node (node (lf 14563844233) (lf 9150359765465805717532) (lf 7674737351848366751806) (lf 14563844233)) (node (lf 532525) (lf 954868679756480570) (lf 532525) (lf 532525)) (node (lf 6376087583) (lf 1130496975293464602) (lf 6376087583) (lf 6376087583)) (node (lf 3318163) (lf 7305586270103599759372) (lf 3318163) (lf 3318163))) (node (node (lf 2617548835) (lf 774711501998358568) (lf 2617548835) (lf 2617548835)) (node (lf 1035941177349128326) (lf 8265123235300205346880) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 131957033582760) (lf 1130534359763107882) (lf 131957033582760) (lf 131957033582760)) (node (lf 1008892087766876188) (lf 1044942875622146068) (lf 1008892087766876188) (lf 1008892087766876188)))) (node (node (node (lf 1368199) (lf 136348502523962) (lf 7674755346455666966554) (lf 1368199)) (node (lf 1417261) (lf 864785690750566444) (lf 1417261) (lf 1417261)) (node (lf 16040730831) (lf 1117012562409242714) (lf 16040730831) (lf 16040730831)) (node (lf 2056411) (lf 6124949611188743929864) (lf 2056411) (lf 2056411))) (node (node (lf 14026940553) (lf 1035951066443415563) (lf 1044953871946547238) (lf 14026940553)) (node (lf 132503030800529) (lf 8486367063997741006900) (lf 132503030800529) (lf 132503030800529)) (node (lf 53332287348821) (lf 1130514566540247052) (lf 53332287348821) (lf 53332287348821)) (node (lf 3309867) (lf 7674701293364533772296) (lf 3309867) (lf 3309867))) (node (node (lf 8043492070650799079562) (lf 85767678803996) (lf 7674737355146901635140) (lf 8043492070650799079562)) (node (lf 105565935485086) (lf 116554944118842) (lf 105565935485086) (lf 105565935485086)) (node (lf 15101305049) (lf 1130500274499485732) (lf 15101305049) (lf 15101305049)) (node (lf 3506535) (lf 8191102043237306908684) (lf 3506535) (lf 3506535))) (node (node (lf 55528894341157) (lf 918826688061063208) (lf 55528894341157) (lf 55528894341157)) (node (lf 1477229061658427400) (lf 8855473088855513284672) (lf 1477229061658427400) (lf 1477229061658427400)) (node (lf 62129856929895) (lf 1130534360165761072) (lf 62129856929895) (lf 62129856929895)) (node (lf 1035920282332479528) (lf 7453232285785140805654) (lf 1035920282332479528) (lf 1035920282332479528))))) (node (node (node (node (lf 548883) (lf 94564711235595) (lf 1044939577221431318) (lf 548883)) (node (lf 127005338443943) (lf 9150503887250951602216) (lf 127005338443943) (lf 127005338443943)) (node (lf 1679437) (lf 1117004865827848268) (lf 1679437) (lf 1679437)) (node (lf 202317723467824) (lf 1130522266879852612) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 81000833945388945089052676) (lf 954875280248963148) (lf 7969876235535350530084) (lf 81000833945388945089052676)) (node (lf 1062946280693858444) (lf 7822338316140471222316) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 123709085556881) (lf 1130484879457419272) (lf 123709085556881) (lf 123709085556881)) (node (lf 3482023) (lf 1044917586049024008) (lf 3482023) (lf 3482023))) (node (node (lf 10182836931262867980292) (lf 131948912394247) (lf 8781559999676346351658) (lf 10182836931262867980292)) (node (lf 1098977826827436180) (lf 1008905279020646452) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1558295504352788506) (lf 1103500665894404116) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3457353) (lf 8781559980984648679432) (lf 3457353) (lf 3457353))) (node (node (lf 6375596059) (lf 954848889621086236) (lf 1044953874765119568) (lf 6375596059)) (node (lf 13624729795) (lf 7114358842) (lf 13624729795) (lf 13624729795)) (node (lf 1612345298024710182) (lf 1130511269750145062) (lf 1612345298024710182) (lf 1612345298024710182)) (node (lf 3506547) (lf 8781532961585907662860) (lf 3506547) (lf 3506547)))) (node (node (node (lf 1597587) (lf 98962757812235) (lf 7969930271034297679894) (lf 1597587)) (node (lf 2751766537) (lf 8855419032465845207080) (lf 2751766537) (lf 2751766537)) (node (lf 130305886871693) (lf 1117009263874310228) (lf 130305886871693) (lf 130305886871693)) (node (lf 203416228479026) (lf 1103512763877933126) (lf 203416228479026) (lf 203416228479026))) (node (node (lf 1187979) (lf 1035944471588290644) (lf 7231979452087373643814) (lf 1187979)) (node (lf 11745452199) (lf 1008900881242652716) (lf 11745452199) (lf 11745452199)) (node (lf 14698569923) (lf 1103490769484300296) (lf 14698569923) (lf 14698569923)) (node (lf 3293455) (lf 6494001586253917896712) (lf 3293455) (lf 3293455))) (node (node (lf 7822230220957683957892) (lf 8855193845887406506012) (lf 8191264192615101841456) (lf 7822230220957683957892)) (node (lf 8120705077) (lf 9150593965840568942644) (lf 8120705077) (lf 8120705077)) (node (lf 14832804045) (lf 1103492969447112726) (lf 14832804045) (lf 14832804045)) (node (lf 3473749) (lf 6493920523659648335884) (lf 3473749) (lf 3473749))) (node (node (lf 1581215) (lf 1035913683316555804) (lf 1581215) (lf 1581215)) (node (lf 112163408068740) (lf 954868680830386240) (lf 112163408068740) (lf 112163408068740)) (node (lf 9076870068535266394310) (lf 1103489672254357546) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3506559) (lf 7453232284685629177876) (lf 3506559) (lf 3506559)))) (node (node (node (lf 10000375941) (lf 5771837451) (lf 7674611231267590848538) (lf 10000375941)) (node (lf 1044931881915941000) (lf 9150666016837537234984) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 5436465223) (lf 136347495727190) (lf 5436465223) (lf 5436465223)) (node (lf 9224480056518695862450) (lf 1103503968992739416) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1140957193) (lf 1008926169741606923) (lf 8191246172719034187814) (lf 1140957193)) (node (lf 106114751783085) (lf 1008905279020417076) (lf 106114751783085) (lf 106114751783085)) (node (lf 9003002018649834291348) (lf 1130485979237498892) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3227941) (lf 1044928581165465608) (lf 3227941) (lf 3227941))) (node (node (lf 32437673631771) (lf 7822230220953321111580) (lf 7674755366246876266558) (lf 32437673631771)) (node (lf 368669) (lf 105559827677242) (lf 368669) (lf 368669)) (node (lf 123160269373598) (lf 1130512368456482842) (lf 123160269373598) (lf 123160269373598)) (node (lf 3473761) (lf 1044917586317459468) (lf 3473761) (lf 3473761))) (node (node (lf 11476967587) (lf 7084360464600666636328) (lf 11476967587) (lf 11476967587)) (node (lf 5436399685) (lf 8855419045659984740416) (lf 5436399685) (lf 5436399685)) (node (lf 61030076801099) (lf 1103490772168654896) (lf 61030076801099) (lf 61030076801099)) (node (lf 1116978478555529244) (lf 1044949472692011028) (lf 1116978478555529244) (lf 1116978478555529244)))) (node (node (node (lf 9740061023700435124228) (lf 105562176667712) (lf 8191327230915257237530) (lf 9740061023700435124228)) (node (lf 3020251173) (lf 981879282807029804) (lf 3020251173) (lf 3020251173)) (node (lf 14966972615) (lf 1117015860944076896) (lf 14966972615) (lf 14966972615)) (node (lf 2007261) (lf 7453115184498247565320) (lf 2007261) (lf 2007261))) (node (node (lf 1204243) (lf 1117015861950873696) (lf 7969786166841337839658) (lf 1204243)) (node (lf 8855234388183685070992) (lf 7822338320538517733428) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 66526963769431) (lf 1130525561656688652) (lf 66526963769431) (lf 66526963769431)) (node (lf 3260721) (lf 7305793433487435923464) (lf 3260721) (lf 3260721))) (node (node (lf 1286173) (lf 1035913683047759900) (lf 7969903274725300846660) (lf 1286173)) (node (lf 4362592305) (lf 119852807929914) (lf 4362592305) (lf 4362592305)) (node (lf 1859683) (lf 1103490771363348516) (lf 1859683) (lf 1859683)) (node (lf 3441003) (lf 7305676342096147333132) (lf 3441003) (lf 3441003))) (node (node (lf 99517413499043) (lf 92365688094760) (lf 99517413499043) (lf 99517413499043)) (node (lf 58829979623499) (lf 9150666030031676768320) (lf 58829979623499) (lf 58829979623499)) (node (lf 7449960551) (lf 1103492972131467326) (lf 7449960551) (lf 7449960551)) (node (lf 92368305733672) (lf 1044926383081701398) (lf 92368305733672) (lf 92368305733672))))) (node (node (node (node (lf 1138821) (lf 94567328989228) (lf 7674728322658879438870) (lf 1138821)) (node (lf 1035920284480454790) (lf 954855487093506088) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 44535388872717) (lf 116554944135252) (lf 44535388872717) (lf 44535388872717)) (node (lf 132507192074417) (lf 138004280148036) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 6346382602072256233604) (lf 112159246549068) (lf 1071984265669754916) (lf 6346382602072256233604)) (node (lf 4228259887) (lf 9150503889449974857772) (lf 4228259887) (lf 4228259887)) (node (lf 1080978823360118928) (lf 1103472077786349576) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 3227913) (lf 7305604282303086018568) (lf 3227913) (lf 3227913))) (node (node (lf 14295408787) (lf 1117024658043895920) (lf 7453340386469849055280) (lf 14295408787)) (node (lf 516135) (lf 1080962874132316212) (lf 516135) (lf 516135)) (node (lf 9224371956933029675210) (lf 1103472078725873686) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3260747) (lf 8781587002582412951560) (lf 3260747) (lf 3260747))) (node (node (lf 1302683) (lf 85768618557468) (lf 1071984269159415896) (lf 1302683)) (node (lf 1613893) (lf 1080990361923141690) (lf 1613893) (lf 1613893)) (node (lf 135805726957799) (lf 1130514568285077542) (lf 135805726957799) (lf 135805726957799)) (node (lf 3424633) (lf 7674755338759085572108) (lf 3424633) (lf 3424633)))) (node (node (node (lf 872488965) (lf 1080962874132037643) (lf 1044953870872805398) (lf 872488965)) (node (lf 128104447402149) (lf 1008898682622050344) (lf 128104447402149) (lf 128104447402149)) (node (lf 121510062301325) (lf 1117009263874359380) (lf 121510062301325) (lf 121510062301325)) (node (lf 2007251) (lf 1130522267282505802) (lf 2007251) (lf 2007251))) (node (node (lf 1695889) (lf 1117009265149542484) (lf 7969849215037097885734) (lf 1695889)) (node (lf 16040452263) (lf 1116987273641754668) (lf 16040452263) (lf 16040452263)) (node (lf 48933972254741) (lf 1103496267042521096) (lf 48933972254741) (lf 48933972254741)) (node (lf 3227925) (lf 7453232278088559411208) (lf 3227925) (lf 3227925))) (node (node (lf 1237141) (lf 7084324429206577840156) (lf 1071984266475061296) (lf 1237141)) (node (lf 34638576050203) (lf 1116991671688265780) (lf 34638576050203) (lf 34638576050203)) (node (lf 1826911) (lf 1103500666028621846) (lf 1826911) (lf 1826911)) (node (lf 3424599) (lf 7453151215494289850380) (lf 3424599) (lf 3424599))) (node (node (lf 1581213) (lf 9150666010240467468316) (lf 1581213) (lf 1581213)) (node (lf 1630279) (lf 9150539929242110165056) (lf 1630279) (lf 1630279)) (node (lf 9076870068535266164902) (lf 1130514568553513002) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 810733698323546123) (lf 6494019607249497178132) (lf 810733698323546123) (lf 810733698323546123)))) (node (node (node (lf 13221666949) (lf 119856096297018) (lf 7674701303260138422298) (lf 13221666949)) (node (lf 90067113590792198824411146) (lf 7822230229749414133804) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 6375989323) (lf 1008926170412744794) (lf 6375989323) (lf 6375989323)) (node (lf 16712130791) (lf 1130534362850115672) (lf 16712130791) (lf 16712130791))) (node (node (lf 5435957257) (lf 119853881704455) (lf 7969903258232626429990) (lf 5435957257)) (node (lf 132504104607919) (lf 1080962874132086836) (lf 132504104607919) (lf 132504104607919)) (node (lf 48934106488855) (lf 1103473177566429196) (lf 48934106488855) (lf 48934106488855)) (node (lf 3227943) (lf 7674638242969750470664) (lf 3227943) (lf 3227943))) (node (node (lf 50031738740763) (lf 810733701544968220) (lf 7969930293024530235454) (lf 50031738740763)) (node (lf 532543) (lf 1116998268757737530) (lf 532543) (lf 532543)) (node (lf 1843297) (lf 1130522264061280282) (lf 1843297) (lf 1843297)) (node (lf 3391845) (lf 7674539165976971395084) (lf 3391845) (lf 3391845))) (node (node (lf 12013854883) (lf 8043591156435308150824) (lf 12013854883) (lf 12013854883)) (node (lf 5436399625) (lf 1008911876761583680) (lf 5436399625) (lf 5436399625)) (node (lf 1630363545429098538) (lf 1103496269726875696) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 92368036905000) (lf 7453178242589612261398) (lf 92368036905000) (lf 92368036905000)))) (node (node (node (lf 1138699) (lf 1008911876090232843) (lf 7453232293481722200100) (lf 1138699)) (node (lf 97318390292645) (lf 94565114003500) (lf 97318390292645) (lf 97318390292645)) (node (lf 1712209) (lf 9150666047623862812768) (lf 1712209) (lf 1712209)) (node (lf 25636487262) (lf 7305577260705321746440) (lf 25636487262) (lf 25636487262))) (node (node (lf 3422773267) (lf 126450683117579) (lf 7969849217236121141290) (lf 3422773267)) (node (lf 1466419) (lf 8486421107193269551156) (lf 1466419) (lf 1466419)) (node (lf 8120901717) (lf 1130485979774369812) (lf 8120901717) (lf 8120901717)) (node (lf 3227961) (lf 8191237149027105013768) (lf 3227961) (lf 3227961))) (node (node (lf 10537361549) (lf 7822284264148849655836) (lf 8191327254005001420868) (lf 10537361549)) (node (lf 12953567408) (lf 7114244154) (lf 12953567408) (lf 12953567408)) (node (lf 6913024067) (lf 1130517866685792292) (lf 6913024067) (lf 6913024067)) (node (lf 3285391) (lf 8781415867995595816972) (lf 3285391) (lf 3285391))) (node (node (lf 6641602578041397330052) (lf 1116985074618155048) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 99740291179273090748661770) (lf 1008918473160179788) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 132507192058031) (lf 1130522266477199422) (lf 132507192058031) (lf 132507192058031)) (node (lf 1116985074618007563) (lf 7010555464011580047382) (lf 1116985074618007563) (lf 1116985074618007563))))) (node (node (node (node (lf 1138823) (lf 98965375107124) (lf 7453376400973216923670) (lf 1138823)) (node (lf 26940786663461) (lf 92365688324136) (lf 26940786663461) (lf 26940786663461)) (node (lf 1495237412451287052) (lf 8265123246295321624660) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 132507057660081) (lf 1103496271203270726) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 7527046286980775231620) (lf 1080976068271767563) (lf 7010555472807673069606) (lf 7527046286980775231620)) (node (lf 7449468971) (lf 9150539918246993887276) (lf 7449468971) (lf 7449468971)) (node (lf 1728595) (lf 1103475376321282056) (lf 1728595) (lf 1728595)) (node (lf 3195149) (lf 8781343808202534502408) (lf 3195149) (lf 3195149))) (node (node (lf 12147990677) (lf 756690503197851676) (lf 7305793455477668479024) (lf 12147990677)) (node (lf 1396149972701069334) (lf 8486484157588052852788) (lf 1396149972701069334) (lf 1396149972701069334)) (node (lf 9224371956382669815962) (lf 1130496975025029142) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3440973) (lf 1044957168468213768) (lf 3440973) (lf 3440973))) (node (node (lf 10671579287) (lf 1116978477548617756) (lf 10671579287) (lf 10671579287)) (node (lf 5704884293) (lf 1117024657037197370) (lf 5704884293) (lf 5704884293)) (node (lf 128108608413863) (lf 1130522264866586662) (lf 128108608413863) (lf 128108608413863)) (node (lf 3187075) (lf 8781559983183671934988) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1409392645) (lf 105562176487482) (lf 6494001596149522546714) (lf 1409392645)) (node (lf 97318121808009) (lf 92366091092008) (lf 97318121808009) (lf 97318121808009)) (node (lf 8707854109071898132676) (lf 119853881704534) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 2023635) (lf 1103500669920936016) (lf 2023635) (lf 2023635))) (node (node (lf 1302663) (lf 9060515926) (lf 7305793449980110340134) (lf 1302663)) (node (lf 62125695672337) (lf 1080958476085968940) (lf 62125695672337) (lf 62125695672337)) (node (lf 1531272257522401300) (lf 1103503963624030216) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3277079) (lf 1044926382142177288) (lf 3277079) (lf 3277079))) (node (node (lf 1777815) (lf 8264916049926136627228) (lf 7969876249829001691198) (lf 1777815)) (node (lf 483381) (lf 1080962874132480052) (lf 483381) (lf 483381)) (node (lf 6510338079) (lf 138004279771158) (lf 6510338079) (lf 6510338079)) (node (lf 3391835) (lf 1044916486805815308) (lf 3391835) (lf 3391835))) (node (node (lf 1843345) (lf 7822194198753371848744) (lf 1843345) (lf 1843345)) (node (lf 56630687948871) (lf 1035933474257289280) (lf 56630687948871) (lf 56630687948871)) (node (lf 136904835915945) (lf 1130522265135022122) (lf 136904835915945) (lf 136904835915945)) (node (lf 864776894657298443) (lf 7453340371076686266388) (lf 864776894657298443) (lf 864776894657298443)))) (node (node (node (lf 319495) (lf 7114014731) (lf 7674728324857902694426) (lf 319495)) (node (lf 783720904639398026) (lf 8486313016404165951532) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 7449862223) (lf 1117012562409193562) (lf 7449862223) (lf 7449862223)) (node (lf 136905708437736) (lf 134706148212846) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 11879456909) (lf 1117012563684425818) (lf 7969930279830390702118) (lf 11879456909)) (node (lf 106114751766673) (lf 864790090273521716) (lf 106114751766673) (lf 106114751766673)) (node (lf 12617996333166656897046) (lf 1130507969470382092) (lf 12617996333166656897046) (lf 12617996333166656897046)) (node (lf 3162411) (lf 8781442887394336833544) (lf 3162411) (lf 3162411))) (node (node (lf 85232590957989897477251082) (lf 9150395794262824747036) (lf 1044953873557159998) (lf 85232590957989897477251082)) (node (lf 4228341791) (lf 112157300195386) (lf 4228341791) (lf 4228341791)) (node (lf 15101321437) (lf 1103473179177041956) (lf 15101321437) (lf 15101321437)) (node (lf 3359079) (lf 6494001588452941152268) (lf 3359079) (lf 3359079))) (node (node (lf 1351717) (lf 810740299017388072) (lf 1351717) (lf 1351717)) (node (lf 5973254153) (lf 105560230625344) (lf 5973254153) (lf 5973254153)) (node (lf 16175177901) (lf 1130525564072607792) (lf 16175177901) (lf 16175177901)) (node (lf 954855489039663144) (lf 1044925283570057238) (lf 954855489039663144) (lf 954855489039663144)))) (node (node (node (lf 614411) (lf 105560230330375) (lf 7969759141945038684196) (lf 614411)) (node (lf 97318390243469) (lf 7822284272944942678060) (lf 97318390243469) (lf 97318390243469)) (node (lf 62128917192781) (lf 1117024657037197412) (lf 62128917192781) (lf 62128917192781)) (node (lf 3187075) (lf 6493929528659879837704) (lf 3187075) (lf 3187075))) (node (node (lf 10403111059) (lf 126450951569415) (lf 7453367404769078444074) (lf 10403111059)) (node (lf 12148170899) (lf 8043735278220454035508) (lf 12148170899) (lf 12148170899)) (node (lf 16711885013) (lf 1130500273425743892) (lf 16711885013) (lf 16711885013)) (node (lf 3350935) (lf 7674737322161552801800) (lf 3350935) (lf 3350935))) (node (node (lf 10537312397) (lf 8486367050803601473564) (lf 8191291226307494019142) (lf 10537312397)) (node (lf 5033746499) (lf 119853479051322) (lf 5033746499) (lf 5033746499)) (node (lf 1603336999258325028) (lf 138004279885860) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3441009) (lf 7231979437793722482700) (lf 3441009) (lf 3441009))) (node (node (lf 810742502000967812) (lf 8265006128515753967656) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 120410416455883) (lf 8265123241897275113548) (lf 120410416455883) (lf 120410416455883)) (node (lf 131957436039342) (lf 1103512763341062206) (lf 131957436039342) (lf 131957436039342)) (node (lf 94561892663307) (lf 1044931880639922198) (lf 94561892663307) (lf 94561892663307)))))) (node (node (node (node (node (lf 286727) (lf 981879285827190828) (lf 7674701301061115166742) (lf 286727)) (node (lf 6912598055) (lf 7822338313941447966760) (lf 6912598055) (lf 6912598055)) (node (lf 981897982156300426) (lf 1035940071327170636) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 202317723713616) (lf 1103496271069052996) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 1155085) (lf 1116998269764829248) (lf 7453340379872779288612) (lf 1155085)) (node (lf 1062946280693907620) (lf 864785693569187884) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 132505178595533) (lf 1103458883646619656) (lf 132505178595533) (lf 132505178595533)) (node (lf 3285391) (lf 7674521149379438624776) (lf 3285391) (lf 3285391))) (node (node (lf 7748434236364146507923) (lf 1117019160485757030) (lf 7674755355251759988778) (lf 7748434236364146507923)) (node (lf 99517816152213) (lf 8855392017465150701620) (lf 99517816152213) (lf 99517816152213)) (node (lf 1558297154224275530) (lf 1130514567077117972) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3260743) (lf 7674755336560062316552) (lf 3260743) (lf 3260743))) (node (node (lf 1302559) (lf 9150503880653881835548) (lf 8191291228506517274698) (lf 1302559)) (node (lf 13624713411) (lf 123152013983802) (lf 13624713411) (lf 13624713411)) (node (lf 61029808136231) (lf 1103486373450989606) (lf 61029808136231) (lf 61029808136231)) (node (lf 3391859) (lf 7674728317161321299980) (lf 3391859) (lf 3391859)))) (node (node (node (lf 1335435) (lf 981883683873701940) (lf 7674755344256643710998) (lf 1335435)) (node (lf 2751782921) (lf 981877084455125032) (lf 2751782921) (lf 2751782921)) (node (lf 130305886871749) (lf 8855446078252865290324) (lf 130305886871749) (lf 130305886871749)) (node (lf 1085498367650955440) (lf 1130525565549002822) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 647199) (lf 116554004594699) (lf 7969786164642314584102) (lf 647199)) (node (lf 11879702695) (lf 1116987273641639980) (lf 11879702695) (lf 11879702695)) (node (lf 14698586323) (lf 1130507969201946632) (lf 14698586323) (lf 14698586323)) (node (lf 3211535) (lf 7969732104954111623176) (lf 3211535) (lf 3211535))) (node (node (lf 99516339626117) (lf 8264898035527627112476) (lf 7674737344151785357360) (lf 99516339626117)) (node (lf 991297) (lf 8486511179185817124916) (lf 991297) (lf 991297)) (node (lf 15101305045) (lf 1130511268676403222) (lf 15101305045) (lf 15101305045)) (node (lf 3375445) (lf 6051198665889813790732) (lf 3375445) (lf 3375445))) (node (node (lf 14966841503) (lf 9150593952646429409308) (lf 14966841503) (lf 14966841503)) (node (lf 117111747289221) (lf 954868679890862144) (lf 117111747289221) (lf 117111747289221)) (node (lf 135805726941351) (lf 1130534359494672422) (lf 135805726941351) (lf 135805726941351)) (node (lf 3408255) (lf 1044917586854330388) (lf 3408255) (lf 3408255)))) (node (node (node (lf 9463472261) (lf 116553870163979) (lf 8191102050933888303130) (lf 9463472261)) (node (lf 1044931881915957412) (lf 9150620980841263448104) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 8707854109071898083468) (lf 1080987063388209238) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1859795) (lf 138004280246352) (lf 1859795) (lf 1859795))) (node (node (lf 1695919) (lf 131950455947350) (lf 1044942876830105638) (lf 1695919)) (node (lf 91882494649641645491191824) (lf 954862082686664756) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 9003002018649834406036) (lf 1130534357481406472) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3293467) (lf 7453250292487068925960) (lf 3293467) (lf 3293467))) (node (node (lf 1777801) (lf 810733698726395932) (lf 7969885257028256448574) (lf 1777801)) (node (lf 532509) (lf 105558888153146) (lf 532509) (lf 532509)) (node (lf 123710025195727) (lf 1130500273828397082) (lf 123710025195727) (lf 123710025195727)) (node (lf 3375457) (lf 7453160222693544607756) (lf 3375457) (lf 3375457))) (node (node (lf 2885984291) (lf 8855211866882985787432) (lf 2885984291) (lf 2885984291)) (node (lf 126457193447558) (lf 981890278594658368) (lf 126457193447558) (lf 126457193447558)) (node (lf 136355080093864) (lf 1130507971886301232) (lf 136355080093864) (lf 136355080093864)) (node (lf 1035913685262712860) (lf 7453376399873705295892) (lf 1035913685262712860) (lf 1035913685262712860)))) (node (node (node (lf 1630343) (lf 136347495383051) (lf 7969903251635556663322) (lf 1630343)) (node (lf 26941055131685) (lf 918828887084318764) (lf 26941055131685) (lf 26941055131685)) (node (lf 13893198023) (lf 1035951066443448416) (lf 13893198023) (lf 13893198023)) (node (lf 2056429) (lf 6493884492663606050824) (lf 2056429) (lf 2056429))) (node (node (lf 1450129) (lf 1035951068926492768) (lf 1044957170481479718) (lf 1450129)) (node (lf 132504104607889) (lf 864790091615698996) (lf 132504104607889) (lf 132504104607889)) (node (lf 5973401685) (lf 1103496267310956556) (lf 5973401685) (lf 5973401685)) (node (lf 3178801) (lf 7969849198544423469064) (lf 3178801) (lf 3178801))) (node (node (lf 981871590655615114) (lf 981870486714007580) (lf 7969885260326791331908) (lf 981871590655615114)) (node (lf 105565935485086) (lf 1035944469373550650) (lf 105565935485086) (lf 105565935485086)) (node (lf 15101305041) (lf 1130507971080994852) (lf 15101305041) (lf 15101305041)) (node (lf 3539303) (lf 1044926382410612748) (lf 3539303) (lf 3539303))) (node (node (lf 88253503491431971867082756) (lf 92364748570664) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1477229061658411016) (lf 9150620994035402981440) (lf 1477229061658411016) (lf 1477229061658411016)) (node (lf 7584211051) (lf 1130511271360757822) (lf 7584211051) (lf 7584211051)) (node (lf 1035920280117379083) (lf 7674593214670058078230) (lf 1035920280117379083) (lf 1035920280117379083))))) (node (node (node (node (lf 548899) (lf 1035922481355735084) (lf 8781505945485701529622) (lf 548899)) (node (lf 127005338427555) (lf 8265096200508301541416) (lf 127005338427555) (lf 127005338427555)) (node (lf 44535388921925) (lf 9150666036628746534988) (lf 44535388921925) (lf 44535388921925)) (node (lf 132507192107241) (lf 1103503967650562116) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 81000834017446539126980612) (lf 112159246434380) (lf 7453376408669798318116) (lf 81000834017446539126980612)) (node (lf 1433647) (lf 918828887755554860) (lf 1433647) (lf 1433647)) (node (lf 132505178579089) (lf 1103464381204840456) (lf 132505178579089) (lf 132505178579089)) (node (lf 3547567) (lf 8781325793804024987656) (lf 3547567) (lf 3547567))) (node (node (lf 10182981046450943836164) (lf 131948912394251) (lf 1044953872214982698) (lf 10182981046450943836164)) (node (lf 134152566636692) (lf 98962758090804) (lf 134152566636692) (lf 134152566636692)) (node (lf 12765570287405265141786) (lf 1130525562193559572) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3490121) (lf 7969930263337716285448) (lf 3490121) (lf 3490121))) (node (node (lf 4228112407) (lf 8486457122796149047324) (lf 1044957173300052048) (lf 4228112407)) (node (lf 14161600707) (lf 131948912345146) (lf 14161600707) (lf 14161600707)) (node (lf 13208364209366475784230) (lf 1103490771497566246) (lf 13208364209366475784230) (lf 13208364209366475784230)) (node (lf 3252619) (lf 7453376395475658784780) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1597603) (lf 1035926879402246196) (lf 8191291199919214952470) (lf 1597603)) (node (lf 3288670217) (lf 9150566937645734903848) (lf 3288670217) (lf 3288670217)) (node (lf 121510062301381) (lf 1035944469642133588) (lf 121510062301381) (lf 121510062301381)) (node (lf 2023669) (lf 1130534361642156102) (lf 2023669) (lf 2023669))) (node (node (lf 1187975) (lf 1035944469373550603) (lf 7305766428382346068006) (lf 1187975)) (node (lf 12819226795) (lf 9150593961442522431532) (lf 12819226795) (lf 12819226795)) (node (lf 14698569875) (lf 1130512367248523272) (lf 14698569875) (lf 14698569875)) (node (lf 3326223) (lf 7010510420318724866056) (lf 3326223) (lf 3326223))) (node (node (lf 1237015) (lf 9150341751067296202780) (lf 8781560002974881234992) (lf 1237015)) (node (lf 8120606761) (lf 1035926877187637300) (lf 8120606761) (lf 8120606761)) (node (lf 14832803997) (lf 1130514567211335702) (lf 14832803997) (lf 14832803997)) (node (lf 3490133) (lf 7010429357724455305228) (lf 3490133) (lf 3490133))) (node (node (lf 1843359) (lf 8855473069064303984668) (lf 1843359) (lf 1843359)) (node (lf 116561454579844) (lf 8486457142587358347328) (lf 116561454579844) (lf 116561454579844)) (node (lf 9076870068535266394278) (lf 1130511270018580522) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 756690508365234204) (lf 7674593213570546450452) (lf 756690508365234204) (lf 756690508365234204)))) (node (node (node (lf 11074117765) (lf 9328836666) (lf 7453277323980437848090) (lf 11074117765)) (node (lf 1400875) (lf 810742494819418156) (lf 1400875) (lf 1400875)) (node (lf 6376005711) (lf 131948912394326) (lf 6376005711) (lf 6376005711)) (node (lf 2040053) (lf 1130525566756962392) (lf 2040053) (lf 2040053))) (node (node (lf 3288473613) (lf 1035947770123173978) (lf 1044943976341749798) (lf 3288473613)) (node (lf 132503030849709) (lf 98962757861428) (lf 132503030849709) (lf 132503030849709)) (node (lf 48934106587159) (lf 1130488178260787212) (lf 48934106587159) (lf 48934106587159)) (node (lf 3309861) (lf 7231916385199915925512) (lf 3309861) (lf 3309861))) (node (node (lf 50029725442067) (lf 810733700605444124) (lf 7969903271426765963326) (lf 50029725442067)) (node (lf 1564735) (lf 1035933474257109050) (lf 1564735) (lf 1564735)) (node (lf 1008928926708908190) (lf 1103492969715548186) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3490145) (lf 6272586616372495335436) (lf 3490145) (lf 3490145))) (node (node (lf 12013838499) (lf 7527082322370501181480) (lf 12013838499) (lf 12013838499)) (node (lf 5973270597) (lf 9150566950839874437184) (lf 5973270597) (lf 5973270597)) (node (lf 61030076604459) (lf 1130512369932877872) (lf 61030076604459) (lf 61030076604459)) (node (lf 774711497837576199) (lf 1044953870738587668) (lf 774711497837576199) (lf 774711497837576199)))) (node (node (node (lf 11342520453) (lf 105558888153099) (lf 1044953871141240858) (lf 11342520453)) (node (lf 24741897609229) (lf 1008900880973905964) (lf 24741897609229) (lf 24741897609229)) (node (lf 16040714439) (lf 8855473106447699329120) (lf 16040714439) (lf 16040714439)) (node (lf 1941725) (lf 7674476113383164837896) (lf 1941725) (lf 1941725))) (node (node (lf 1543675923) (lf 1117015860944044043) (lf 7231979454286396899370) (lf 1543675923)) (node (lf 8855301943827497320592) (lf 8043699249423435006004) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 8120901719) (lf 134705744805900) (lf 8120901719) (lf 8120901719)) (node (lf 3309873) (lf 7453367386077380771848) (lf 3309873) (lf 3309873))) (node (node (lf 15944730714125) (lf 85769020981276) (lf 7969930296323065118788) (lf 15944730714125)) (node (lf 4362592305) (lf 123151745466426) (lf 4362592305) (lf 4362592305)) (node (lf 6913040483) (lf 1130512369127571492) (lf 6913040483) (lf 6913040483)) (node (lf 3506539) (lf 7453250294686092181516) (lf 3506539) (lf 3506539))) (node (node (lf 99517413531813) (lf 1035920280117526568) (lf 99517413531813) (lf 99517413531813)) (node (lf 58829979639883) (lf 8486457149184428113996) (lf 58829979639883) (lf 58829979639883)) (node (lf 7449960527) (lf 1130514569895690302) (lf 7449960527) (lf 7449960527)) (node (lf 1080956278606266408) (lf 8781397859094644441110) (lf 1080956278606266408) (lf 1080956278606266408))))) (node (node (node (node (lf 1204357) (lf 1116987274916986924) (lf 7969876227838769135638) (lf 1204357)) (node (lf 1035923583082487942) (lf 8855392010868080934952) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 1495239061920104516) (lf 116555346788436) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 132507191877809) (lf 1103512763743715396) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 7526974222789667537028) (lf 112156897542155) (lf 7453250308979743342630) (lf 7526974222789667537028)) (node (lf 7449485359) (lf 954857684774584364) (lf 7449485359) (lf 7449485359)) (node (lf 8855446076609906966672) (lf 1130493675550572552) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 3260681) (lf 7453178234893030866952) (lf 3260681) (lf 3260681))) (node (node (lf 99516339626131) (lf 1117024658312331376) (lf 7674701315354766327856) (lf 99516339626131)) (node (lf 516119) (lf 1116991671688151092) (lf 516119) (lf 516119)) (node (lf 9224371956933029675162) (lf 1130493676490096662) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3342667) (lf 8191327221019652587528) (lf 3342667) (lf 3342667))) (node (node (lf 1302679) (lf 1035913683047989276) (lf 1302679) (lf 1302679)) (node (lf 6778560579) (lf 1117019159478976570) (lf 6778560579) (lf 6778560579)) (node (lf 131407277777095) (lf 1103496269055787046) (lf 131407277777095) (lf 131407277777095)) (node (lf 3449251) (lf 7969903243938975268876) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1409359877) (lf 1116991672695062580) (lf 1044957169407737878) (lf 1409359877)) (node (lf 97318121824393) (lf 8855446054063609479208) (lf 97318121824393) (lf 97318121824393)) (node (lf 130306155323533) (lf 9150666041026793046100) (lf 130306155323533) (lf 130306155323533)) (node (lf 2007219) (lf 1130525565817438282) (lf 2007219) (lf 2007219))) (node (node (lf 1302667) (lf 119855827861590) (lf 8191210143922015158310) (lf 1302667)) (node (lf 16040583343) (lf 1035922479409578028) (lf 16040583343) (lf 16040583343)) (node (lf 1531272257522516036) (lf 1130517864806744072) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3293461) (lf 7674593206973476683784) (lf 3293461) (lf 3293461))) (node (node (lf 10134659209) (lf 7527046286976412385308) (lf 7305793463174249873470) (lf 10134659209)) (node (lf 32439015923739) (lf 1035926877456089140) (lf 32439015923739) (lf 32439015923739)) (node (lf 53332690034775) (lf 1130522263792844822) (lf 53332690034775) (lf 53332690034775)) (node (lf 3473751) (lf 7674512144379207122956) (lf 3473751) (lf 3473751))) (node (node (lf 1843357) (lf 6641602578033813061672) (lf 1843357) (lf 1843357)) (node (lf 6912860231) (lf 981890277923536960) (lf 6912860231) (lf 6912860231)) (node (lf 9076870067985174806694) (lf 1103496269324222506) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 85765799510027) (lf 7453250299084138692628) (lf 85765799510027) (lf 85765799510027)))) (node (node (node (lf 13221798021) (lf 123154631229498) (lf 7969849208440028119066) (lf 13221798021)) (node (lf 90068884478223274941366282) (lf 810742496698466348) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 7449731147) (lf 8855446081551400173658) (lf 7449731147) (lf 7449731147)) (node (lf 2039929) (lf 134705745477726) (lf 2039929) (lf 2039929))) (node (node (lf 5436219409) (lf 119856096428122) (lf 8191264187117543702566) (lf 5436219409)) (node (lf 106114751766697) (lf 1116991671687921716) (lf 106114751766697) (lf 106114751766697)) (node (lf 47834326425623) (lf 1130494775330652172) (lf 47834326425623) (lf 47834326425623)) (node (lf 3260711) (lf 7969786148149640167432) (lf 3260711) (lf 3260711))) (node (node (lf 50031738707987) (lf 8486313007608072929308) (lf 1044949475510583358) (lf 50031738707987)) (node (lf 4362592287) (lf 112155958018106) (lf 4362592287) (lf 4362592287)) (node (lf 1585320401457315920) (lf 1130525562596212762) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3424613) (lf 8191048000041778364428) (lf 3424613) (lf 3424613))) (node (node (lf 15235080355) (lf 8264952085320225423400) (lf 15235080355) (lf 15235080355)) (node (lf 5973270537) (lf 8855446067257749012544) (lf 5973270537) (lf 5973270537)) (node (lf 1630363545428901930) (lf 1130517867491098672) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 92368305340456) (lf 1044919786011836438) (lf 92368305340456) (lf 92368305340456)))) (node (node (node (lf 106507) (lf 105562176782400) (lf 7674593222366639472676) (lf 106507)) (node (lf 97318390292621) (lf 1080958476085575724) (lf 97318390292621) (lf 97318390292621)) (node (lf 62127843434573) (lf 1080990361923141732) (lf 62127843434573) (lf 62127843434573)) (node (lf 25636487230) (lf 7453151213295266594824) (lf 25636487230) (lf 25636487230))) (node (node (lf 5570256915) (lf 131948912345099) (lf 8191210146121038413866) (lf 5570256915)) (node (lf 434227) (lf 8855355988668131672116) (lf 434227) (lf 434227)) (node (lf 8120967257) (lf 1130488178797658132) (lf 8120967257) (lf 8120967257)) (node (lf 3277113) (lf 1044942874816839688) (lf 3277113) (lf 3277113))) (node (node (lf 14832345243) (lf 864776896133988380) (lf 1044953873959813188) (lf 14832345243)) (node (lf 1597507) (lf 131948912230458) (lf 1597507) (lf 1597507)) (node (lf 15504007363) (lf 1103500666968145956) (lf 15504007363) (lf 15504007363)) (node (lf 3342703) (lf 7453277316283856453644) (lf 3342703) (lf 3342703))) (node (node (lf 810742502202319010) (lf 7822284270745919422504) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 99740291233317385855918090) (lf 112156897624140) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 131957436235982) (lf 1130525565012131902) (lf 131957436235982) (lf 131957436235982)) (node (lf 1116985075893731368) (lf 7453277321781414592534) (lf 1116985075893731368) (lf 1116985075893731368))))) (node (node (node (node (lf 1204359) (lf 864790093561856052) (lf 7674737329858134196246) (lf 1204359)) (node (lf 2751782949) (lf 1035920280117755944) (lf 2751782949) (lf 2751782949)) (node (lf 1495239061920055308) (lf 8855419056655101018196) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 132506789224625) (lf 1130517868967493702) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 139275) (lf 1080976070084001868) (lf 7231916401692590342182) (lf 139275)) (node (lf 4228243495) (lf 981879282807259180) (lf 4228243495) (lf 4228243495)) (node (lf 5839167571) (lf 1130496974085505032) (lf 5839167571) (lf 5839167571)) (node (lf 3244301) (lf 6125057697579801018376) (lf 3244301) (lf 3244301))) (node (node (lf 14295474325) (lf 7084306414808068325404) (lf 7453367408067613327408) (lf 14295474325)) (node (lf 532533) (lf 981883681927544884) (lf 532533) (lf 532533)) (node (lf 15101305051) (lf 1130500273559961622) (lf 15101305051) (lf 15101305051)) (node (lf 3457357) (lf 8781650052977196253192) (lf 3457357) (lf 3457357))) (node (node (lf 12819095707) (lf 1008892085149630492) (lf 12819095707) (lf 12819095707)) (node (lf 6778626117) (lf 7822338327135587500096) (lf 6778626117) (lf 6778626117)) (node (lf 131407143526599) (lf 1130525563401519142) (lf 131407143526599) (lf 131407143526599)) (node (lf 3219847) (lf 7969930265536739541004) (lf 3219847) (lf 3219847)))) (node (node (node (lf 2483134469) (lf 105557411708939) (lf 7010510430214329516058) (lf 2483134469)) (node (lf 128104984289445) (lf 1080956277062664232) (lf 128104984289445) (lf 128104984289445)) (node (lf 8117504253868195217548) (lf 1080983764853276758) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 2023603) (lf 1130522267685158992) (lf 2023603) (lf 2023603))) (node (node (lf 1433735) (lf 126452897726550) (lf 7453367402570055188518) (lf 1433735)) (node (lf 62126769446929) (lf 1116987273641803820) (lf 62126769446929) (lf 62126769446929)) (node (lf 121510599237829) (lf 1130525561388253192) (lf 121510599237829) (lf 121510599237829)) (node (lf 3162395) (lf 8781397851398063046664) (lf 3162395) (lf 3162395))) (node (node (lf 14563860617) (lf 774704904525938716) (lf 1044942878440718398) (lf 14563860617)) (node (lf 483373) (lf 1116991671688314932) (lf 483373) (lf 483373)) (node (lf 52232909938767) (lf 1130534358420930582) (lf 52232909938767) (lf 52232909938767)) (node (lf 3440987) (lf 8781316788803793485836) (lf 3440987) (lf 3440987))) (node (node (lf 1843393) (lf 774711500656181288) (lf 1843393) (lf 1843393)) (node (lf 98531217821735768159698950) (lf 105560230510656) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 136905372803241) (lf 1130525563669954602) (lf 136905372803241) (lf 136905372803241)) (node (lf 85770967367708) (lf 7453367392674450538516) (lf 85770967367708) (lf 85770967367708)))) (node (node (node (lf 581639) (lf 9329000506) (lf 7969876230037792391194) (lf 581639)) (node (lf 95669055742090) (lf 810742498040643628) (lf 95669055742090) (lf 95669055742090)) (node (lf 14027448523) (lf 1035947768177016922) (lf 14027448523) (lf 14027448523)) (node (lf 136905708437720) (lf 138004683096174) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 14026940557) (lf 123154362826848) (lf 8191291208715307974694) (lf 14026940557)) (node (lf 132504104607917) (lf 8043645206227906461748) (lf 132504104607917) (lf 132504104607917)) (node (lf 12617969311018801217558) (lf 1103489670241091596) (lf 12617969311018801217558) (lf 12617969311018801217558)) (node (lf 3195179) (lf 7231979435594699227144) (lf 3195179) (lf 3195179))) (node (node (lf 85232590957988797898440714) (lf 864776894657544220) (lf 8781623061066245931070) (lf 85232590957988797898440714)) (node (lf 105565935485086) (lf 1117004865827602490) (lf 105565935485086) (lf 105565935485086)) (node (lf 123710025179345) (lf 1130494776941264932) (lf 123710025179345) (lf 123710025179345)) (node (lf 3408231) (lf 7231871351402665394188) (lf 3408231) (lf 3408231))) (node (node (lf 29140078370853) (lf 8855247895680004816936) (lf 29140078370853) (lf 29140078370853)) (node (lf 5973352457) (lf 1080969471202197568) (lf 5973352457) (lf 5973352457)) (node (lf 15906480301) (lf 134705745100848) (lf 15906480301) (lf 15906480301)) (node (lf 92368037134376) (lf 6494001593950499291158) (lf 92368037134376) (lf 92368037134376)))) (node (node (node (lf 1155211) (lf 105562176831552) (lf 7453277329477995986980) (lf 1155211)) (node (lf 130304007577765) (lf 864785692227010604) (lf 130304007577765) (lf 130304007577765)) (node (lf 7584096337) (lf 1080990361923174502) (lf 7584096337) (lf 7584096337)) (node (lf 3195139) (lf 7010438362724686807048) (lf 3195139) (lf 3195139))) (node (node (lf 12013723795) (lf 126450951569419) (lf 7674728333653995716650) (lf 12013723795)) (node (lf 1482805) (lf 8265096207105371308084) (lf 1482805) (lf 1482805)) (node (lf 16711950553) (lf 1130507970007253012) (lf 16711950553) (lf 16711950553)) (node (lf 3457347) (lf 7969885227341442498568) (lf 3457347) (lf 3457347))) (node (node (lf 14832345237) (lf 864776897476165660) (lf 1044949476047454278) (lf 14832345237)) (node (lf 5570617411) (lf 1035947767908483130) (lf 5570617411) (lf 5570617411)) (node (lf 1603336999258325028) (lf 1130534359360454692) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3457393) (lf 7453340366678639755276) (lf 3457393) (lf 3457393))) (node (node (lf 810742502202318980) (lf 864783494143279144) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 120410282221763) (lf 8855419052257054507084) (lf 120410282221763) (lf 120410282221763)) (node (lf 1080995317645164718) (lf 1130534361105285182) (lf 1080995317645164718) (lf 1080995317645164718)) (node (lf 94567328596012) (lf 8781442895090918227990) (lf 94567328596012) (lf 94567328596012)))))))
set_option maxRecDepth 524288 in
private def p37359 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c540c39277050e4a1e15783688e2b1c5493b8de4a4f30b5c0394715a4e6369c937807f02be099433382b9050e0abc131802b100e356c03c8715250a034c93c8cc68e2b0abc937807f04c6008438a8449247e03240d38e5aa50b0a4c02e9283a5024922939c19924e54a061b58360a4ff086c108527b85660da2402c8050da105d60ba925ea4e749bc0af827d1bca49cc66380d304f63714148826506c20da41b582b31b4e08bc16086eb0d0a1a5418c927b1a7d49f601b806ca4f7016409a806d006e3442939d2731b4e49e609d83191a7d49ce937804f00c21c541198072a4e31e74368526f82be497693b924d8cce0a241468083055e07fa38ac15f0cce02b405880b306ca0b7406d8289051a07fe0e6826282bf495c6e281ff24ee37941358cf301b6495c6e292771bca07fc1358cf300fe099c6bf804f012a05d46ad816d02be49cc69f415fa4e207fc92b8dc524ee37941358cf300fe099c6bf804f012a02640cc815f0e0238ec2828e5b033219942a9925d0a911c0633291fb085210947178e19079a392a2a5c79d0e01057e6f2826b19e605f468880f1052201ec332815f1c7647ec2128e2f1c96017c226854b1cb606340ad80ab0d821a1e3cf86a68a971994234925482bf37941358cf302fa3444078840d052201fc03d86670cca49bc7258625089600249268e5b0a961c5434386c502be094463181b505762f2a2a5c07b0cca0fcc1be8e2f036e152a004c15b0d821b1434086870d4e1c54055800907e549be2068665238210cc72d8e19247e06349375271a4ee49cc9388d3ea4ef066493ac2a906e60d92939c19906320da41598da6a4df0dec0ad83f30d8a1dd438a526b808e01ca92fc665248702040b34807833e48ba402c79d0d21094e3cf86b283ff06641b481ff05660aa46d382231bc907fe0cc836106d6495c6e2866524be29b45558253100a07fc03d880706d20aa46f292431c96470472d923f24de492254fc40d07e5202611c8e5e900f34fc935836b24ae3714332925f14da2aac1298807101220140ff807b06e637949218e4b238203a472d80c908c238bc26c8a9ea4d70acc18c8da6a4bf495c92f8dc4a4cb1e943c252578106495a92fc36106d606640ff866500f6497c72d8369051e0acc1548da71bca0174932525f80f60d841b5925f033207fc9358368a4e33794937c0d30276331a935d23f0cca02e4063828f05660aa49258da71bca356c02e92490a0a490c067926b1c7549b62128406a4d7101c725842519e5499e3328552a4bf0664332925f1cb6499c1b29269818e154a933d25f1cb634fc02d81ff0cca0dac931828f05520abc6f28dc500f6499692191c11c95498e0cc8368a3d302148f4525f9a7e016c0cc923f24be01f42828d5b06c20dac1b480810cca059c0ff828f0552379492480cf02ea33ca930c68b0db1497e29c85410332199471d808524ae37145508a6b0666356c0b3816b005a102c92ec0c703720d9292dc7a70ed71e843b552598db202ac34586aca49719949255257855e097a92ac1b70a9d49468e08e5a83ff061c928836883ef07dc00c81fea4a702049255251830e199405c80c7249a493e2a98e5aa49b19940c8818d1a7e356c925c0fd02d54926160924781561b9c922c79d0d49490e33280d705821b9c33e86a50156112c226923ca483013404a523f8cca116422a923d9c5e47ec71d523b817a02fc1b452398cca27042a089bea46f02c40598368a46b0194159877f83960842346c68d0efd48ce33b91a9a3521962918c01b005e07d28e1c04b238548be332922d810205aa1b1c46d0aa50d861b180c306c11bc627b847f0f291a3e34786f083af07540eb864ca45713f490c52298ca219c2913c3b909b5489690f8558839f073c0185223868e24fa910c557243f1ca43d08748a43b0c8c52d521b8a4619c290cc64f0cbd1e263c4862c8e571e5c395521788c6485607480c8a427193c2dc86550cb94846393873b8f4a1cea907c4db241b1c9c398c7a50e610b9e17382d50191482e156825ca41319d430387a30f4a1de23cac6590aae126e3ca87970e95124624880b50935481e2739205893e12da901cf8904e6448a900c083039a47fe157825ca3fb11b48f14403871a100a8fdc08508ce0e3420551f98ca60c228fbc2c523eb1b448f9c79d0dcd152e23681a50a9547c61e98f02a3df019c1e146bd8eea1af28f6c3c50b26166c32641d18176030401841cf839e074432651eb80ce119c1e151e988d2102a8f3c471019147962948442a3c7066c2a551e18caa19828efc5032382471a8eec529088d476e05780bd038147662ef86708cc7193c33151d78ac647562318498a3a70bc48e8c0c30381473e03080e3047a01ca8e6c061048201ca8e5c11303da00c28e4c2ab0bfd100e04284670805159e2b38670a38f32cc2828cbea37702141c391baa38b11842a6c067070a0f122a4c54d018a15228e1c06101ca01ca8e0c19b237f158c231854ea37b018423083c4a377108422f8402a37311841e151b78bbe190c31a91b58a6219c28d9c2b104bd46c63c987558f421d528d7c5df235b14a433851ab8b5246928d4c791234f1e943d144a9895212ac01851a583a60ab410c51a38a6e46862518506a33f13bc27b8bb8a33b0c9c19489f909da27f28cdcbc309d62f628ccc47b08fe30128cbc3b907c1) (ReplayFast.packedGroup 6 0xaf447e8d811b7e35146da845d250701f4933805d03462adc6df818d2506068c55b8dbf0a0a063403e805d1c9e02ac933c0d323ef04ec64f4e4f84ca01f402e86a70d521a0434286c10e261b54104800b001e48dc1b4815b07e602e40b6840d0112026c66c48fd82764b5a15ec1a30da22adc55e815f252e0a5c10d9299057a1dcc2e78c7f1a8623f46cf4c7f80f601740e492bf04ae1b4c552c79f0dbd23f60af929904364a5c36881a3057a1dcc2e7824f0cce199432086390a0a317c55585af0b7a0a1c0f78c6506462c7a3b9c07b03462adc33291fb157a35446ca8e37031a117494280d30a7b04ec65942bd80f62adc33291fb157a0a5c10d826504ce09ac3b986030c0a0aec15e853d1aa2365471b818d00ba4afc22e92588a7b086c33284570b9e23f429e805d18fe235229ec21b08ae173c47e807b0cca4b7403f853d0d0a1b5495f8d991a86357c06f84610a0a013c24c8aa5179514f603f86650d5202ac0c6853d0a8a35046a98c551796013c06f8aa58372025247ec07b19da35e46cf8e4300fe013c02e80df01324afc20684330da63844340837b25251dce55b8abd052e086c55284570b9e17c43b986850daa23f46cf890d80ba4afa47ec21b0cce199448686230b7623f47278c5e921b19944868c631c9f4afc63fc5051a852a96135826704ca01ec55b866523f62af414b8ce51aa236546b88e3700ba4afc027845d031a1b4c36a86810d0a1b043548773015617c406b8251154a38ca55bc46d24cd2a9603f866523f62af46a880df08c20254933816d1c6e06340ac80f12482341a368d29725d209a455292e900f64a6496486390c8216dc0d18abd02be4a5c14b821b0cce2adc6a181c9257e1b44369867d0d021b9c36f82570b9e354493686251aa6035c3028c7e956f199c9748ab7154a01ec94c92c90c7219042db815f252e0a5c10d91f70c4a393c97592ed0c0a36640e492bf0da61a0436f85e704ad4bb603f8665135e024c20380c725a54bae03d86651c664b7c6ca80d70c0a4a146308155172947de9748aa500f64a6496486390c8216dc0af9297052e086c9368e4f1b2a072495f86d30d021b7c12b85e702762ae2727c5cf06662e4a55ccd9519664afc06991f6956f2a94974807b253218e432085b703462af494b821b02be199c3328aa914e62adc55c85cf0bde18949368d951aa2055494280d30276477a552d29702be19947278aa508a2117422d8e1f2382389a727c0d3019e393a552d24d25d24a6431c86410b6e4a5c10d815f0cce2a943128ab904d6338c67483d51c9f04ec6444ab9956e179c55c4aa5a592068c55e82970cca18e431891c125ba09ac554813d0cbe2aec552854109de393a96ec07b19ae333c67692dd257d4ba694c813b25ae36cc64f83d7027a36f2973c6a50f3a1a6a96bc083055e097c96b924ca5cb033c13982c4a5c701fc0238094a5c3179c5c949af8cca31845ca8151135d49b622f926ca5bf115c22d8e1aa5bb1b540c692db8d0a4b6635480aaa5af01fc157825f04f6091296ac78f0e094b4e0d18368a5a31b4495f4c7f98fe2e5412882c4a593017402f8d90a58f11a42a952bf8392082294bd29902be4a5c96492c7027636140d192871b52072455e8d4700c6032c04f82a100ba086c3328ca301aa375c8e082451bba013c95f86810da608242c1858706d2373c06383c8a57f01fc96186df0e264afc9368dd30b9e141412b83f704ca103404c526d80fe199493652c7a5324b1c6c252cf86fa13641df52c9a532361496481a3258d4b2694b807f253236140af92cf250e36a41b480bf018e4b1c0e492c30542017410d8665157a351c96882090b06161c6e791fb2592374c05585cf0d4e1a0438992671bba14141fc837707894b4655e8d4725860a8402e86d50d0a1aa4055818d24ce3772967c07900f6351c6d4922f055e4b360158262a58f0c6468f52c5855e098a94bc15f25864a646c282a100ba19949268cdb24ae01dc6d48361258a4b1c0cc80ab06d2031c9648d1f252e064492f8ddd259706e42a752c98cca2af46a3818d0aa63772963c1c900ee0a8402e821b0cca1a9435386a90cfa1a0434286910dbe1b5410485871bc2373c8fd8dd30b9e095c1378d650482328c01a806ca58b336c94c8d85019a328c18c813b1a3d4b0e332845708b64b066e991fb1b9d4afe22e845f08c2374c6e7924b8b9e0df428283f8957b02049254ab9957217b455e52bd80b600d40669244800f01ec13580cf000d4aee8fd8e26a57335348fd8d50a56f038495952b580924732951c0d708a24a8a950d2a101554ace0248072a563022c16092af8d3a4ab63cf86e8a557021422f80c8a5531e3c35d52a780ca01ca952c6bb0f1e1aa2951c0ab0c0a4a8635682c70d171a2c377529fa53e355c0c88d12a53f06240c68d38800f0a5c33282c124921b9c003805b00be19f468e8d2b0dba47ec12b85cf1a5d4a7603c807b1a894a6e06b80d3196d4a661599262a52f351c0c48d1ea52b35140c48d1ca48301fc0be9240a5271c4c1fa46b98f3a1ae2922c06d0156491434852918eea1b12947c0db251b06d404a528b836a0d92939c199019135ae6b58c9707a235ba4f7c2510bda27ba937c9c50bda270a0afc66702be49bc03f92730e2a0acc93b828703a6098a944c583077d1c569398d7f1b4e087c939815f0cce)) (q (ReplayFast.packedGroup 6 0x4c7498989c725160cfc5c692d326292e363188645046235041848b8d15a54c5668983191a854c4e945833f263e352442f82650c6219141aa8b5105a2097c6a293131a820c241378ad3262a333a98fc6310c8a18e455e931f16a20d54691831f064e0c645698b9b1b120c2411a865ca63f217c33292e8a5170cfc945931f26492e360f28b8ca63f099498c837516a20d546e38dab04d64c7a992c33f251635246a3837506de2d42991c48b0c494a3e12d86e10dbe1e3c3cf86d50dd24afc1aa85830592180c2fb528b84ca495c9458d451a8e099c1358d41199e013c1b0885f251d4a2e4e3885f0cca067c9458166a64314ec33c531981024c6298fc19502ea337298ec9c72637067c1b4531984c2097c01580c3245d4c5e0e18260a62b099418289b919ed4c4e1a7837504624c3e18a8d42a5d306540da8166a56f06540ba4abd833a2af2920c0810cca4902937c0810cca00d401b8cdd19fe490607d817902d1271e15b82a9000d270615b83689373036c92047d1856e119430985fc8f471e943d186788d671acc3cf86928f9f495c15c86310cca191432086390cce4bfc97e815f25320a5c95b89b9138227143e887cf24de4ba42f385ef0b5e16dc4e489c723f61894987931326224b5c191830b136d4c4e0aa924701a6477a988cd450b9e3542987c9b90c62191407092b506120cf44db52b7a5324bfc91d8223045208bc6af92b719354c361118d42a617471c64953098446367a2a2c1550a8a355a983c6650cce470423886290bf94c1623280c8a6070c140f3530187aa36e297fc2b9000e4bf615b9262a5f70df400852f988b2115447e52f78456357a97ac0d925c54b5e07d88068d0f02ac34386dea5371e7436e4d619ac24a6c66c46858cca36d48fd8db28cfb017414b80ab0d521a1436a86a50cfa1b9c96b92bea5e7020c157825f04ca4a12977c78f0da94ba6320863924de27142d785b90bce271a6b0c27304d6358295ec78f0d294a5e3328cb323f632ba93ec05d044a49f2933c5cf1b2934de332845708b623f66ca91fb1b210af63329266800f4a640af821b252e0af447e8d37000e3652933c4d90aa6367a003c66523f6364422d8d1b00b64bbc14b83610332498c1b580c7055e499c6c0800700f6335c055926d0d4a366433e86050dce0b2269bc2bd0cca498c05c80c7257a47ec2058387063234ac69383d1079e32440a38d36a57b0af447e83191a5d4a7e2f382c88df71e9437d528d8cca02148fd840719c6109470f4c5b8392095c36e867d0dce4a041604aab8dbe4ab416248fd91fa057c22b82bd252e086c1b0923724c60dac05c82af257a34745558007199a316c13282671a2e013c9464c5b8b9e01f414b821b25d231fa555c15f057a498c15792bd1a3a173c063819906c24a5c3328c5b24be05d40dc924d199a153c1358d390a8a2aaa62dc0a102be0af493182af257a34742e788fd08ae01f494b82970436199c3328d13253e47043128c5b1a654b2e2698c3c98b7181462d52bd863223f294dc26719a523f60af845700fa0af494b829704364a6468d87731b02173c1b092370332498c1b580c711fa499c94d8c9b0482368a94dc05b01a602ac92492bd0d4a099466b867d24821a4493e8cf8a4cf19940c481911a86367c965925e91fb360433386450c620a1c6af82450612099c52f8305028233e23b9c2af24c50af694c88fd05791a066ca85871c350af615e81a3157a057c94c929d24ce1a0446a87731b2a17b494d52f18f3e1a72923d24705894a6e94c929725de057c6d185e925354bbe06b80cf1b3249b466b529b82be4a6433291fb1b22116c9649297052e086c333929b058a1b9c33e92f31556318c926926d0c494a6e33291fb1b22099c1358d5f19ae09049368c9b07aa36623b9c15f2532068c55e82bd0d022354933929d252e086c332929b23f61dcc132826704d635c4672807f009e0d8491b928ca537057c2c381c9252e0a5c10d8e1b25364bbc12b86dd0cfa1b9c1b0836b05860b0430280cf1c3e49b467152ef8bda057a94dc15f0b0e38ac94b82970436199c133826b1ade338c120926d0c4a387c94d84510c0a17b462dc1c900ba199463192ef0cfa1b9c94082c891ab19946a18d510b0e47ec6a64681a4ce068c55e82bd0b064a640af86670cca173c3408d430b0e353455b8d570bd223543128c630a82313a46ac06311a91a060af926703460af494b9299069e4bc455e929d0b9e1a046cf8ab71b2216149648da30b9e115c14b821b0cce316c134833325e629d433e828703de17a43738ad306860b0a62dc6670cca316c0ee8267050e2aaa340c4570b06018c14b86670cca063428285e918c618943408d9111ab11841e446818cca23541be83f90e261a0435380ab01a604ec64d52f38d4a1b7412b8259038e05546af80ab0482034c64d52f182be499c0d18abd253a0af494b826925d14bbe35286dd0156055412d4c5b8cca316c2bd867925db469c3a952eb9c3e2adc72152e98392173c14b821b04ae1b7433e86e706c20dac2f482c2a4cb15ec31692650ea54b761998b80a4cf068c55e929d057a057c94b829704364a643328d811a8a01742c38db323f62adc9338db51b7e115c0c680ab0d4a19f437392d786c20dac2f482c8a527037c368c04f01290af60d18abd02be4a5c14b821b2532199436891fb156e) (q (ReplayFast.packedGroup 6 0x6646fd5289832a1ab49a3929d030e016494c93a126ce066c6a48dff1b5637dc0cb93ab1a4602ac07986a725121e7c28286c1066605829d5c45727554d9e0cd81970d5a4a649b38673062e34e29b3c19726ce34fa9bcc0c5016e19949bc53ab8cca117422d819b25754ea68fd8e36a513061c9cc80ab0d521e3c3829288a5bf4b7c71784531c754e9e6fb81a51a454e9635280aaa74749b46f753a1a6f60a546d546ad832e1ab29cfd29d1a8a072436c52b98cca115422c92b8a73b37842cb8dcea7374d3c6ac53998cca115422c8def23f637aa9cad39505420a8c6c453959b4e0a7c6ff539187a2386295dd2bb1c6d4d762828dd2a6b70e1c1e88d4aa54319cc6d5525987aa37aa693c5cf17011ab60cd92a1032a061c06180b700b2344c68d8d3900f24e449ad86ad1a3a098c01781cd1a2e08846938d3f0542496436c80d3019a4d7468f5259818a02f42c18587078a34aa693d2a1032a344c0cd8d39016e031406186ad1a3a098c68d81cd1a2e08849ad939100f2061c02c86010bfa160c9cb86d9053e498c69146d9a4b20822356d2a1033634e49ad8d1b272206546898079030e031406180590532349c69f86010bfa160c9ca82090db21d1435680ab272f034c06a8d1f0c2e34ca9cac2251a3e4d3c69e4d27a542066c69c81951a2619946938d2f0a0a4b762e792dc9a4f031405b866523f6102c695838707a2349a9c9c22704114d3e06280c3269d4e4606180b7038607241318d1ca71f173c6d552a186324a829c6c7a10f0f1e1c316538983920cd41328254a70f187c17852f98336355a950c0c324c636241aa819b1b3e4be406192631b1206546a18079030e031405b80590cca4e1c6d385fd0c064e246c0826304be00bc132840b1b2a14149c582df1b0a034c14a92a0a71719941ad8b48a713066c6cf80c324c636240ca8d430cca0cd40d68b490a822d1a9c3c19b1b3e030c93186731b114e1602c8221270700e40365381a57a1baa9bfc38507854df66e293451afd4dee14d82911b8d4de671b91fb26ef102c713838707a238429bac0c50186114c22b8e271cb64dce2d48600a6e3173c71b52418b2e368a67cc035006e335c9208cf8a6df0f446c652f98cca4be29b6c2a31b894dae18b8dee9ad7031405b80690cca35c48fd840b070e35aa944c0c5018602f405b86651bde47ec2058deb005e0ddc26c928904314da618b8daaa6cf0c5c6ff5365818a030c2cc8600a47f117491f53638ce637129b0c61f05d94d7e13282e8a6bb4d44666535b8cca115422c8d2f23f634aa9accdc70636347a9abc2a926354d561aa8b508dcb1d143724d658c2a17e20ffcd651b52020c0ff5353a6a6356a9a2c1cd26894d4e19a8dc48e131bf4384535180fe09dc12f534f8c2a17f29a6d2e701554d2e35380aa8d671acc08653499b520cd46e3534781064ba29a2c08304ea09829a1d2bd0d3d142625185370a114d06032877ea67f0aa41b2533d80f6095299dc33b15a54ce62f986410c72199c2d684610c414cde3ba86e2a66b038c03953338abe4cc61ea8d528e4b1c9437e86a2a65f1b943a286a0a65b037413e82e8a65716741e4532980fe037413e86d0a61b49dc6a352e983a60ab413152d38c621914185525d8dca00443a2868893bb34e43398d3e900f0a9c108416782ce0d6c40348159aa60f546a6416793ba059c68981351029217e30b85fc82cf217c332925d032a059a92ec17310292c7e2f185b6902b18c4322881506162b4a40ac3211029277618b88068eff0a9c3bf4807963e205431886650c8a201c6a48081032a27740b580fb0615201e10d927703320da41598807261a351a403c19924ee18c432292d7100e05d4185802b002e49340fa4b1f8c62191418489dd902a18c4332863906520c8458f8b3f0cbe13fc5898b290946150499085090f4e1cf63d0873c902b18c43328645102a1fb492e8a0125a606540b580fb063e0c2c4ee52d3902a27c492e8a0106a60d846a4525da4ba4b4c9748d4903320da418c82b31a854ba633288150fda4ba2969c81506b627c292ec81513e249741ad9324a4bb205492e89dd0c8a18c4185810925a54c9e35680aaa5a704d496953259a922af4691525d85fe20544f887ed0cca4c94689819502ea05ac0b3802b002e03ec67a83051a2e07d40da8a0106a649746915325957a205433486310c72190c09e81350cbe35542638a4b142a13a451052d39a264b5c67a49c78e721d443d647298f421ca240ac9c7171a4b4c40a9324a63f199c06485fd0c02037c2dd8628902b205498f9327157a348c02d8dc70cca06540b5816702ea00ac01680fb02da337467f8077019e00f4045869d0f3e1a9c374932904c6031c14782b108160b146ff8def0c0a115c6f880ab238206446fb53298c6219143338289150e0c2c18f8a5ea64f371c332836b032a05ac0b38175005603ec0b68cdd19fe01dc067803d01161a743cf86e905820a3c14882631b554c7e1aa931ea64b4b4c6a4835525a635245c6931f86ea4c4a8f9c6dd23e60b0298ac60517314c4e1ad8b50902b199c041807f0512205297fc19906c94b4e5c6931d25fe351a5c6c9c724ee4b4c6a4835b17194b4e55e8b8d06b6348c18c8d89251708e46fd4b8d8c62191453a82d716a20d845c68abd06aa348c18c831f1b122b4c1188308971b0d546a449c7a626) (ReplayFast.packedGroup 6 0x21420380cd006a0324206808d051e4d326fac505025e19a433286670d5a0214235840708160e1c22380db07aa03241588db89a7b1194320863901064ba415885fd0c02184c2d946ad87aa38ca097c0c3018a065409780d3019a03543568d47199e354c936885f27891ab609780d5019a034c35680c5018619940cc819b1a7a4a3492e932d275e37d46fb8e371cb60cd46934df5a75e497409780cd01aa031469e928d033219946fa8b81259619cc9b352cba4ba19946fa80c3018a1ab409780d301aa34f499681971a7e392c5b684d30a7639542b48b7a9beb4ebc06180c50d5a04bc06980d51a7a4cb492e80cd251a06640cb8665066a348c6ff8def0b9e4f449658df4a7a3066406286ad025e034c06a93af066a37c49a39349016215a424c93c78c3e37ea9d7c0c3018a1ab409780d301aa34f4996819b03324e8e9a393d0a65b17f49b98dcf0c2e387a92ec12f019a03540628d3d251a066c0cc80d30d5a030c9d3925d278e4f3c69e819b01860314356812f01a6033406a925d278e4d1c9bc8199274e0cd42e781ad26a949762fe937324ba387a69ec19b0332065c09780d5019a1ab49a386651a7a4cb49e893af066a2e045b693b90b9e4e8c9b253b99cb6136469f53af8cca37dc6918dff1be2337426c926d26ce30f2996cd3d0336066409780d5019a034c9ba93a326ca14149968ddca7474e5c3398ced24da390a9cbccf324da392a9b2d3cf1c754cb63569347025e033406a819b26ba06649ba8335032e4d940798d3d0146065494e80c306fa141472d8ced0b9e27746bc8231265206ac99653759bee37c466e850527454d969e48ccd24da34ca9aecdbf19b236e4282926d1b6934f60cd8197033204bc06a80d30d5a4d1c06280c30cca17f49cb8d3d26ba4dd430b934926ca37729bac6651be2390c19a936589b22db29aec12f01a6031406185fd033603349d7925d8c2e336c6ee926d26b934f66d486171b71277602c8039038e497412d412f8d5a065406280c30cca04bc4ee8d4d23f64dcc9e249dd825e34f40ca86ad268e4a740c380c5018601649b281970332066c9dc937501561a9c3cf86c10dbe1c4c9ed937327a6056c9eb89dca7a719949ed91fb27a24f649e980f3068205829eccd3f27b237fa9edcd2b1b6637ac9ecc0f3066a05829ebc15b02ba03cc19a8d22a7a7348c69793ab277d4dc63399370a7a34f346d546af8d5e02aa9b2c12f1a7a06543569347253a061c06280c300b219940cb819903364e9c9dc937926ea0cd405586a70f3e1b0436f9365277647ec9e393c927a203cc0ac53d1a7964f3e3398e36a7970cd42e7834d04b14f2669c85051a5d4f1e72d850524794eee71786731c4d4ee69dc829b053a37ac9b98dfea7734d1c6d58db326e64db29dac37707851a0e3c78682a7631a1422b8dc4a4974db49255375818a030c33293b1247e389c9ba93a8a76317f49b986171c4e113c70f523d8cca48f29b2c12f0d5a0314061936526e638aa9d3c6651bd637dc8fd85051bdd4de634285051b7d04be09793c8a6cf173c6f749dd81e63472097c12f13ba4ec435693470cca06649b38dab1bfe4de469184d91bde173c2828c3ca49736ac14e8dfe825f27749da93b1032a1ab49a3929d030e016409781a3274e36ac6ff829d01561a9c3cf871326f2492c6f7537993ba031405b8665081635ae1e883871bcd345e26c813093bb4ed49d88d3d032a1ab49a3929d030e02f402c936d01561a9c3cf86c10dbe4f240cb819b13ba35ac9bc8159279a002c07880f304aa33d413293cb1372345c1378ccca6f31ab49a3819526a60cd49dd49dda53a4de40b080f313b94de69a98335277135ae0b681950d5a4d1c94e93b5030e01649d8936d01564f240cd819726f21a9c3cf86df0d8234f40a893cd279e4f449e993c727aa09946b553d5818a02c405b86690cca199c04a809b00360144205843ca7a74ca49e3d3c70ce633ca9e8c08702de4f1c3398d109ad706543569347253a095412c81c71afe173c6b553cfa6f20f5c1ea81431c7d4f369dc8dc4a79708c43bf53c9a762065406280b70cca4f149ad840aa707103420353798d5a4d1c9d89379277637129bcd3b126f24f140ca86ad268e4a749da818700b24db405586a70f3e1b7c19a938304aa09949e45383a76206543569347253a4ed40c3805926da02ac352879d0d2234f406180bd03864e0c10853c9a76206543569347253a4ed40c3805926da02ac352879d0d220ed469e80b1018602f4320863927060bb410b861f0b594e0e02c821b046208e49c18d7ca78f34e46878ced01e605bc0ac53c58d5a4d1c0ca93c382ce4c446ad53c199ca33cc28293bf8b9e0fe29dec6731c754eee0cd93b98ce636fa9b6c29b26d94de606280b70cca0fa4203842126f14ede1e88daea6f34ec49bc83d10ce638629bcc19b26f14ed69d8845b08b2066c72d53b3881636d29d8cd3d018a030c2fe8617275f1ab49b293ad87aa391a9b3c19b033237da69ec6ad1a7a4d9c94c8dc6a7570a6c19a800d001e05841f8825aa6cf34f46f08d3d0d5a4d946f286731bba069418b8d1ea51319cc6ee4d3d832a1ab49a3929d030e031406180b700b21994944860126ca160c2d49367052a065c0cd93ab01561aa43c787051c56396469e92cf09b238e41df837708154eae71584591cb14d9e94486ad26ca)))) (q (q (ReplayFast.packedGroup 6 0x16405586a90f1e4edc9de829d010a04bc332853907aa4d8c8dd845f250a101c20580230192363424685ed0bd231c29decdff1bd6364470a8dcea76f4a3c6fa812f276726bc9b1866523f60f549d7d2771bd526be0428665135d4d8e09783691be14a3e00e8df50e02063403c83350ce64a3a942c45f25094bee1c380dd088d4a3e94780cd01aa4e5a947cda703920a6c33291fb010a48fc02c80ab0d4e1e7c36f82551ad6379498f826b070e33cc21484089ad719948fd8e2f010a04bc1ea8e4b135f117c0758723a7be102a380c7010e464d1c94c8daa8e471c046fa80850cca4d8c39180c7055e102c6b593a6935b0f446f34723a6c600743808dff1bea4bec3919395052e0a8493b8d848e4719940428263005e1024206840b08be097c132863923f619042db923f031a01e402c866701561a943ce869b0e464b6c94793510126189429c89ad135e120c6cc85871c3d26b62f385e925c205444d64dff82be37fa9b1c7011b564f5c6fa80850cca031c2058387276d1c0638080c726c54e4606980d526ef336c9368dd6a6c700743328df523f60214205838726bb19cc98fd3911c5d1c066fa801d25f61c049a39362a5f7021409780cb01a6033406a935d04c60084064845f1bae4d446744701803a0d3c9ca8df5247e063403c805901561a943ce869b0ce61c0296dc035011d4a3e67483d519c51c0604280790cca371412f826304ca00bc0e684091afe10343808039011e33ca6fac505003a48fc0c680791c764b6c6fa8db525f637bc15982a925964a3a97dc505003a4ef26fad2db003a14146fa52cb81a64b2a96dc01d0a0a04bc9de93b2a51f36546e98e15844a19f26face3b055e19cc6f74157862a365200ec66502ae007404291fb08d64dda2a1d3af0bf900760ab801d00f2016471b854308ca385414782ab056a0adc1588ddd1b3e37dc6df80d3039208940c58df507de4a3a6fac46500b21b642c18df50bed38562a1846502ae17f46fac6131cb1150e0ab8e3700f2016472180d50896150c063828f05560ad415b82b11bba367c6fb8dbf044a07240c5931e8a87055c72185430c02055c1ea8e270b2e39622a1c1571c8611bc1ea8e2682af055c6fa82b1056a0aac14780c7017214140c680790cca4bec8fd840724da10849db8cdb0a86184c71583d11c29150e02c85f70b06372c6c88dcf044a150a6e5c05908b24b6c6c64cdb81a6033466d4d8d80b21b541e88d8d1b9607241128208a76f14149db8684a5f70ac415a82ab051e031c02c8db51ba63654069822525f6150e0e485f70b06150c36c4e0987aa37c20abcdf5056a0aac14780c7017214140c680790cca055c9e291fb08160e1c70483d507b6380a704ce091c3d4f660e493d1844a1b629e2c0591c66374c6ca80d5089e0724112931f81561b6435285830f3a17dc373860304d20b120abcdf5056202fc28281569beb14140978df508ca17f43098e39250b19949e84df59bea04bc33486650cce4a149e293d9010a47ec203840b005e008c00d83870192111c04880dd263e07e49ed83d51c130f4470453d99bea14146f793d7825e0da29e2cdf50a0a04bc23593b386d237ba942c505031a01e494285fd27664d9c9e253b3825e37bc7198db506ca0354227808325d2097c6ca82df1ba60894979528580f202ec224846b1bde38cc9428db49beb141409786651bea11942fe93b327a302142058023275d4ece23285fd25f7184c71c525d8106098c01092fa9beb04bc33486650cce37d4042846b080e102c01193d69beb497428293c91c6637d41ea8e1b26e60c6c6ca525d8a0a0074097866700c6497423285fd0c2e4bec9d78db51ba603a4064807f19ca0a2413587fea75f199404293d1080d4bee333808304be098c06481cd275d4976031812f0cd2199433393d90a0a38cc92e860107aa386c2cb8e38a4bb14146face3308de0f5470d41579bea1a1200ec15502ae497400e80bf056e4bec6fb401d825e00741b48df6803b0cd497d8dbf00420074131525d82a2055403c805924ba4ecc23a93dd051e0aac15b82b126ea36ac9cc8dc7019a00d4135934d01154f769d98465025e19942fe93dd010a101c205848f27bf008c06453dda76611942fe86130a0a38e29d9d25d0cd2199433393b3010a11ac203840b070e111c04393dd056e4dd41ea93a6a7bb199c9d980850cca11ac203866908160e1c223801b004600bc9b391fb24ba141409780c90122037498f81f9278a4f6c1ea8d751be24f4c6eb53dba74e35bc6e793d384ce1f3a9e2d3010d094ece92e850527a549762828665066a4974010801d004602fc060826327654bee03c812f0cce0cd46df808325d20ac412f936704c6367c71b81c3039a0a7c6bc822100724bec721846527894bee02c80d508961b6405585830d4e18043cf846f0cfe4bec71353d9810a11ac203840b27af03241c380db088d4f4e09789c11bdd4f4624780c8a6f3036c0645285a5d2097c06a8d9504ca089c94292cba4ee374a92ec50502aa01e40978667066a49749bc808325d20ac412f8263038607349b38e1b259611849e2c5fd0192185c9d7c0df05194d9e04182b104c600bc332846b08154b2e02c8e1b1c6636546b8846f01aa113c14f82210c02160c36c525d866a14140a8815500f204bc02c8665076a11646fa847501d2119469e8db526ba) (ReplayFast.packedGroup 6 0x199c1ea8df11c1a375c3129299000e36642db8587044a4bae52185e7148938360a7801d08c60f545ccd2771be12e565ca85e917312e569708b9496bb0a5c1508d8496b719a433380870822110c5ae85ed16b5053e00e812f0cca053c06a8e0d238214d4975528588c611b470f4e0d803a053c06680d527b601fc06993d727960cd4065812f0cca4e442a793dd250a101c21485611c194f7603282a701914e4600e846927214f6e33291c119d14a161da8665260247047198e4b0b9e4a129ebc6652382375a9e5c66523824f16674867d1b714ef66e2867d19e54c06320863926014e460a780d5019a034c00e846308e235bc7198dd719d219f46dc83350b9e4a1406980d51bae01ac4f88e478472391a942c3b50c8218e49428d98a7070ad49c185fca6e7157c706c3d707a238321f5c0850cca102c1c38023080e199c15389af019203748ee414f829e19941f5801ca4d304bc2a9414f803a04bc332814f0892154a356c2b526e50d8e3208639055617f43008ab724d1053e0a7829b0316007403c812f00b2199405586a70f3e1b0436f86ad277a4e441b153bd8d5a4ef400e4e2b856a4dcc30085991c554ef6332812f1caa154a9dbc2a726e617f430a8e2aa73b01642c186d9044a4e729d9c5fd0c2e4e9e30a8e469cab11b42388e2e8d5b053c14d80790316016405586a70f3e1b7c360801d025e199472a93910d5a153c71ac3d707aa38d42af8e328d5b053c14d80790316016405586a70f3e1b0436f8e552722007423186aca7230cd414d818b00f2173c12d825900160d340ac53838c0216643145301855617f430092698c2a16ca72ac01d07aa36f609786650aa635be23184711c95053e00e814f0cca0fae09792c6829f00740978701270600740978665029e4d1c9c882a3a68e0a8c09786650a9e0f5c1ea8dbc85474d1c2319300829f3954151818b003a46fc0a783eb1add0d8e1b18e1a9adf00740c580791ade3676097866506c636426b7c2a300b202ac097866524d2020c097866504be098c13281c3039a0d8c352879d0dce1b241518dcf1ade089401c81e706860b021f5c2a3031601e402c80ab025e19941f58d8519a6031c2a783d707aa36742af8d9899a7020c352879d0d22016413181cd1abe00e4115806c87d7020c02c812f0cca161c1ea8553018e118c1318dd703864f420a7c08300f20164055801d025e0a949a2867d04be098c13281c3029e2adc70d86a70f3e19fc352879d0d3601e402c8d6f19c600e41f5414f80f2016405586a70f3e19fc352879d0d36334c01c93971b2a335c1be814ea72f01642c382210db1334e353879f0cfe1a943ce869b00f201646b88cd306fa00d40a7c14f011546fe0978665237e4e461b18db2a37f04bc33283d5237e36e272ac01d0e0239529c1cab725bd395609786651caa0d8c7174e55825e19941eb83d51caa392c231855f0a9d4ba6352879d0d22371404192e91b4e4e149be53778c0216646e15375a6ea386c6d9844b1a7a387a9bac3b508a611346da8d3d1c654dbe14a829f1b094d8e33382b10bfa18042cb925d0c514d7602c8d911b66373c04182b104c608940e182088e03199409787009b7b36e42af8dbca51f0ed46da8d3d0d593846332870188e2154a00ec701003a151633291fb1c4e0f441ea8e112376390a00ec01d0e02396c03c8e370a8a032c06980cd01aa37746768e4324ee37dc33e8dbf0b9e0cd49478e59054e08e430f89f105da08b413e8d78a51f034c6ee80cd19da19f46df80d51c86028c72d8d9f0392096c370878f0daa4a3c2f48b9926a3187c72c528f8146016403592bea50b16dc4d6c587172519f615293508a8b00743808e5b1c6e115c09789ad1bee37d46df85cf0a8a49ec6cf4545803a1c0472d8df51b7e01e40a592771bba001c112867d0a8a27c26fac12f250d26b600e87011cb6115c03c805903160a8c05586a70f3e1b0436f89ad268e36fc2e783352796096c0058158935b00743808e5b08ae01e40c58059054602ac353879f0dbe367c4d68dbf0b9e0cd40e4825a935b1c046cf801d1cb6115c03c818b00b20a8c05589ad1bba08946fa86030c0a390c94280b3018e1254206845701561a9c3cf87130bce17a41fa800f0db14a166ee8225010604bc02c826324ba070c23086d90b0e389a6fac2a301561a943ce86e71ad70db416449ad81061a9c3cf867f0d4a1e7434d870100f20164152935104be098c6768265038600d41f5d2db01160fac0a7c14f00211c0600e8df50e0226b46b59285019a035494c9374a50b1c0400e8df5135a35ac6ff829d010a48fc0c6807900b2199405586a50f3a1a6c94292991b8e4e9c1ea8df1251e4dd26e5c26b1b954a1600e87011bea26b46b5812f054e4eca6b5c18d00f235ac15393911ad60a9c9ae4d6ba50a35ac9aec673247e0a6c02c80ab0d4a1e7434d866523f638bc6f283d5010a19949cb8e4b251f09ac22f8dcba7064b6a6b5c6731ad5363605a82f0935b37d400e8d8d251e26b406980cd01aa4dd41549376935b00746fa87011b1a4a3c6ff80850cca031c2058387051e47ec91f818d00f226b415493bd1b96161c9b749ad935a4e9a947c0850cca031c205838723f64d72942c0cd01aa19cc9cb4d8d9bea4a3c6c680d3019a03549ba927726ed3636380801d251e37fc14e86651bea47ec91f818d00f2)) (q (ReplayFast.packedGroup 6 0x19cc06480eb1c95234e7158005268e01e402c88d31c7e492c05586a70f3e1c4c7158e3f000a4d1c00e8079274e151423184691ade4ea47194e3f88e2119472148d39c5600141539347003a01e409780591c7e492c05586a70f3e1c4c46993b79b5637c46ff89af275237ba469c07900b202ac353879f0dbe1b0400e92e9066a234a71fc07908ca37c471f8db8a71f154c1b14e2ba4ee4e3c002812f07aa4edc71593c71bee2adc6f553e9a6e637ba9e3d347003a04bc3328e5b8aa6349e3328e271b7e396c8fd83351a4e38da9dbc00507aa4d1c00e8665276e4fa49e353b7a71e4edc0024545803a01e472d8dbf0a8a4ea471b53e9a71e0014153934700ca00740a5812f0cca039c06488550ce64d4a448c41111214e3e93b938ea7530df49df4c3d98aa14ec61e538f87aa4e3c0c5836308da37aa9c7c3d5000a4d1c9c7801d0cca4ea49e3cdab1bd637fc8fd92dda5ba37ba9d4c005268e4e3c925807900b202ac1ea8475003a199433393e90ce64ea419a8b810b9e179c2f68b8316fe18842ce8e2708d2386a9d4cdbf08da36ca9d3d347054636fa974c67325d14e3e0029347003a01e402c847108de0d8c1ea8deb1b6638fe19a829b01561a9c3cf86c10dbe234e0ae816100164e9a1b1c18b031a37da002d277000a0d8c6f880eb003a04bc3328e3f10be37fc4698deb00ce47ec6f7937301920a9496e8daaa6e71994041938f11ad234e6ff8d890cca190431c83b50b0e16dc46788d318be2dfc06485e7054a31846d582cf04a22aa242fc2ab10bd38fe00283631be2362400e86650c8218e423084651bd616dc6ff858718be179c9e38c6086c700140978e3f08924ea41b193731c472adc701c665089204bc2a792df1c3e46ec2af8e0307ba388a9b9c665089204bc2a783b508b64b7c72591bb26e54ea633293ef247e396c22d845727524eea9f7c4490cca4c0415585fd23f6185c72184551c6538fe71f80051c1a007433286410c7202ec063846308da11c42348d6f250a366471985b70b0e317c5bf85cf06a6179c8df8bc918c20b7c12f4e3f800a38fc9fb93eb031601e402c80051c7e4fdc9ca80ab003a19949f783b523f64fd4a00833526e22e02a00c067025e4ffe3398e431b7e4ff60759392a7eb062c03c805901561a9c3cf87130dbe1b0400e86651c964ba491e80eb066a07249d583f310aa057412a840d011205b4132809b19e54fbe9ca801d025e199432086390b6e4eec9fa8587119e317c5bf83350ce6179c6df93ef18c14fd6353879f0dbe1b040c5801d00f24fd29fbc2ab276538fe0028e3f272a4fdc9dd846127f7390c3398e4aa7ef190431c83b50b6e4fac00e866527ee4fe62c3835b16fd4fde0c5807900b202ac353879f0dbe1b0400e93f5a5d20cd49f9c1c902ba4e9e1a682549c7f031c0c5800500f20164235846508de38cc7218d991c3e0a7c05586a90f1e1c146be92cf1a660f5c09e8e3e9afb160c9d385f8800b00146be812f0cca154c2369258a7cf1c0c9dac79f0e2500166be812f000a1124226845108960d8c91e40059afa04bc33280050aa54e4e04182a501914e26042840699c70cd442a40059afa11b42389395000a0f546c8400580f2062c02c80ab0d4e1e7c38986df0d4a1e7434d846908da031c05d801d07aa395470d938907ee0fcc2e7800519c535f600e807900b219941ea939327e235f46fb8deb031a019c8fd8def27e64e546ff80ab0d4e1e7c38993b527cd4fce15585fd0c2a37ea9f8c665089e112c95d4d7da72635f418a93eaa7df0a949f64d7d825e199498082ab0bfa180403391fb0c2a160c9f68d7d1b46062c00e8079025e0164332829f01561a9c3cf87131c72370c1f98411066a33c442a80dd019135f66be8da2a7db020c12f82e1019135f6007818b00f2016414f80ab0db21a9c110879f1c7235f436086df27564d146e1539387aa007403c80590cca11249c98df71bd606348fd846f1bde4e546ff80ab0d4e1e7c360871327ce00340b0834102b54f9e9df83f31b56104433e8cdca72711241ea801d00f20164332818b27ce4e5405586a70f3e1c4c9dd91fb27d24e4c9f693bf279d4fb63398e371b7e0fcc33e841119d94e4e1ea8059003a4f9c224807903164e5405593bb27d61aa43c786d501820ddc00783c70b064e4a9f4c6a70f3e1b7c360818b00f248f497493ab27d14fae6cf86731b4d4fa6353879f0e261b040c58449016a02ec00e8079247a4ba41f98335081a103c208815d1c3233cc0b68051012d4f9e0c58449018e02ec03c846b08de386c6c8829f01561a94353879d0f3e1a6c36086df0e264e241f980052756338e6d9867d04be338c132808ea7130a7c05a80bb00f2103420784111c06338c33e80511b664e2404c53e59b0219f466b53e399ba19f46d553e18316007403c800d06fa058419a928ea7bf19948e053db88ea199c31286410c7236446e785b7044a181452252a581564a94098414f8cca053a9d7c6410c720a3c2fe86010b66184c6cc82931bad053e8e08df0803b199400e812f029e154a5ccc66523822e629c8c66524d30214205523ba4760322706c66524d1053e0a7801d0c8218e4333846308da11c46ff8e0d1bd64a149c88dcf0c4a4a6400386051b2216dc1128a45948a17b45245391829e007423693af1c1b053c00e84711bfe11b423186410c72) (q (ReplayFast.packedGroup 6 0x16433280ab0d4e1e7c36086df11fa362419a885502c20574005816d04aa099413582671553335c9498d5e91fb1aa43c786d50d4a1e74373846500b2089495f85830bee180c30982c906aa37ea46bc00501ea00743328df1066a0dd41aa8b488fa30ed407a8005003a01e402c86650afa119469e93af1b56062c05586a707a21e7c6e18daf0d821c4c30991bb27c217f494780b30e2b0fcc20684948afb03dc07a8d991b7237c414f80830562097c0c5813984ca4e0a07bc0f5000a007409786651bae04e42be8de52532001c6c281ff1b9e03dc23087011b52173c1138a2a8e030abc92e41ffa53236140038de50cca190431c8667076a161c2db8c5f16fe28a411081ff049e173c1288dd3155249b414441ff9b520abc0ff457d827203d40028dd70fa2378209cc005027203d46eb8ddb08c6383209cc00501ea375c2328139056a17f43098de0827303d40028dd708ca371c0c5801d00f204bc02c936f1b0a02ac353879f0d821b7c09c8dcf26c636a49a493f2827300146e3818b01ea375c00e8079076a34f49a4816107ae03c4079813881eb03d4226845108964fc4380923c81ef199496040f588ea001400e86650cce03d431280f725321c5400388d707aa001407a80f725321c5400393db054611d4333862500f204bc02c857d0156063455b8ddc8afb04bc353879f0e2615f49438da88afb19948fd8dd3003a01e42e783f708f6318a07bc475000a199c07a862507aa0074097866501ee4a242be9347173223f43398e5a91fb03d42be9347249601e402c801d07aa11d400286670c4a03dc5cc818b01561a9c3cf87130dbe1b040a5866511f915f6944812f0cca4e3c07a939501ee11d400286670c4a0f5400e807900b215f46ff8d891732181471182250106160c92386d904ca4c5a2bec0f5272a01e402c80ab0d4a1e7437380f708ea0014333862507aa0074332857d0c0a19cc5c18353059208946ce8d9e8afb03d400e83d508ea0014333862501ee15f4033928907b64dfc70c528981ee11d4002866701ea18941ea801d265a4d1c9258b9903164a225ccc6651bfe37ac6d5860523f62e62944c07900b202ac353879f0e261b7c360934708ea001433380f50c4a0f5400e814b0cca4eac2369288a75719947178db30c0a0cd45c1532d81ee11d4002866701ea18941ea801d0afa11b41b18665003a0f5407a8475000a199c31280f70afa47ec9ca80c7017601e402c932d1bfe36246f78605044a318c92385cf04ca097c6d5532d803a0f5407a8475000a199c312857d08da031c05d932d04be09949c193eaa74f19cc6cf538380f201649aec22526a70d54924532d80f2016405586a70f3e1c4c36f86c108ea001433380f50c4a0f5400e814b0cca4a26693867311fb48f46e2935327562e0c23d83f28afb190431c8e2f0b6e388a07bc00501ea0f546e38dcf1bca03dc706928881ef0014236928881eb04bc4e083d508ea001400e807900b203d407b934719fa4e84238846f06c637ac6d980ab066a1a9c3cf86c10dbe0584005826904a903de1ea80f5025e199407b938f07aa03d407b8005003a01e409780590cca15f46f58d8923f64d8c11282931bde36ac05581c90d4e4e743cf86010bee1b0438980b90166180c923826504d6099c66e8d67009e026404a840d02da0fdc128815c8afb11d41ea80f50bc6001400e807900b21994333829501561a9c3cf86c10dbe23f4314932d066a2e040b083db00160954133935d16fe15cc2c4875d0f4a1d4c2be8b7ca6bb165c9ce8d90a65b001423a866711fa18a403c805907aa03d414a80ab0d521e3c36a80f71ad636cc033859707b60f141c28dae9ad704bc15893630c02160c9ae48fd80f201641ea80f5052a02ac353879f0e261b0407b8005003a19942fb8d6b066a05845c1800d001611ec9ce83f311f935ae1ea80f501ee17dc2c185fd056201e402c80ab0d521e3c36a800526ba165c6e140f7800a01e402c80c708e211bc1b18d911bd60a7c11280ab0d4a1aa43ce878f0dce1b5407b85830bf21e1e3018d6a81ef364402c92bf26b903d62f18005003a01e409780590cca371c6e7818b23f611bc9b18dd30d5a36a49a48d8526de07245c0939d015617445bf86a70f3e1624360875f02c21e8407b80f50f0d38ae2f38c5e9c4718145164ddb9b8e4a246f24cfd8cce4e0a5cccdef0b9e318a5aec5e7170528b63328c630bda318246bc605045e28b2151d39516ba1c5209ccd1f1bb604e467e4005803a04bc33282b9000a01949a382a7054611245cc8e2b265a48fc7118dff08ae0fac07580c90bde235a711d23f003a04bc7118d269c572e6422482a7076a114c22c83eb135e217c96f43eb8cca390c71983eb0a9d2e662248665089a114422593f1247a153c35683eb1c350a8e71582a3031649dc5cc8362854749dc1518e2b000a0a9c9a38065057200740979285265a4fa49e393a7276d4fa66f88dff01d626bc9f480c8a74f19949d353b7a5423712942d28511a638d497493b38ce6349a974cdf108c237aa71ac8d31c9611847174dbd9b7211846d948d388ca11bc70f42a3a4ee38ac00282a7268e007403c812f00b2199446993b3249602ac353879f0e264edc97485450a9e0fac1518e35275236f2974c07900b200149a382a71c56234c9d9924b0156019400e812f0cca4ba49d3c33510aa) (ReplayFast.packedGroup 6 0x4e600280d301aa003c09c82a3a7ae376a09cc005019a035400793cb27c64e8c00280cd27ca03549e5800f277a04bc00e813905464eec03393fe87d70b4438942a38cca190431c83b50b0e16dc46793fe827304bc00e800501a6033406a800f01ea1994320863908c216dc9dd858718be179c3399351145903d633286410c72375c6f88e4b278a0cd43398b811c86173c2f68e3316fe47ec23483eb0b6d003e007846510be0014069801d0fa2371a007c00501aa0334069801d0cca375c6f893c5066a003c0548e4713d102a60358004801f37c418a8d98800b00740978005001e112405488d30272057c94c8007054603d422d8d370e024ec41128684827304e4469c00f089204bc33288d32732235e2a98df691a7007400287d186ea1c4e1aa938a8afb199495d45458cca494207ac00f247e03d43328e4b1c86116c22b8e0323f638ca151d2c31bc903de224936726c64dd2007c005003a03dc007854502be4a6400382a30afa08bc342c05900d21994320863913d228ac2f682510b9e179c5148ab923f616da2bec005001e151494c82a3000e057c07b80f5003a01e40a5812f00b2199432086390afa1c4c3808d81044a28ac2f685e7145216dc1da868525064a540558e4f248d1c4e097800f0dab031c1b4457d9bea36e22a2c00f027304bc4e0400f81ee03d4002801d00f204bc02c866511ae04e49a393a101561a9c3cf86c10dbe1c4c2be86d50a8a1f446f88dff1bd647ec6f793730b9e4efc1fb800d001e10340ad825702da09941358cdd01be026a3e8d2852742235c03c8665066a2e0442a816102ba1f4400580f102da0954132826b04ce4a3446986730b9e349c55b8e1a8a8b1b542be80f511ae01e402c80f7000a04e49a393a101561a9c3cf87130d4a1e7434d801d0cca15146f88dff275237bc042926d08be372c66e45458daa15f407a88d700f2016407b800502724d1c9d080ab0d4e1e7c38986df0d8200740978665066a21540b0815d001a002c078816d04aa099413582670fa22a7c46986730aa61512469cd1119e635fc02988d2953f199400e833510aa01e405a846308be15149e08673012a34440298d7e8fa319945c086670c4a2d7472546d58afa03d446b807900b203dc0028139268e4e8405586a50f3a1b9c00e86d51b891c56032932a8dab36ac9d0866506ea0dbc117929f179515f607a88d700f2016407b800502724d1c9d080ab0d4e1e7c36f86c1056a15f436a8df108ca18042cc8dfa8dab0ad403280f5000a007403c812f0cca0cd442a816102ba002c078816d04aa099413582670daa119430080c90b32037c67846d59a1633a46ba8cfd00a602d404a457d856a4d1c6dc846526ed04e607a88d701ee007403c80590cca15f49ca80ab0d4a1a9c354879d0f3e1e3c34886c10dbe1c4c36a871502721f446f88deb1b1237fc8fd82251bde4afc9df858306f647146f347d1803a03d41279285272a235c03c8665066a2e040b0800b04aa09ac94687d124ce369a3e8c0f511ae01e400e833502c2000402c822500d904e638a80f511ae01e402c857d272a03dc002801d025e199409c8df11bd64ba46c48dab00ce47ec92e82251bde02cc1e4808301561a9c3cf87130b061b640e1800f04c20fcc132840d248e180c24a41398e2a15f409c8da71b3a4e9a09cc71501ea235c03c80590afa4e5405586a50f3a1b9c07b801d044a2a7c09c87d1017e031c2c18aa90cca17b42f48b8106a60b22554c3c91c5d2a7e38a857d003a37148df93b28fa3020c05586a50f3a1b9c36c81c306aa098413282c08273020c09c80f68e2b03d446b807900b215f49ca80ab0d521e3c36a86a70f3e1b7c36080f7000a00741da87d10e2a2a7c19a8d891bfe08942c392be953f18e432085b7003a01e43328b8110aa05840ae8b7f001603c40b685ed04aa344498f826504d6015467988d381be025238ac6390afa19041da85b7272a03d446b80f7003a01e402c86650e2a36246d58dff044a020c2c38c5f0db2070c2f3826104ca491a38ac0f50afa235c03c8059272a02ac07b87151b4e36044698e0d274d234e0638cd28e2b007400280f50afa1f4431c8641076a16dc46b807900b24e5405586a50f3a1b9c07b812f044a234c54f925d01661e1c31c8641076a16dc00e86650e2a161c7158a2c8e2b007400280f50fa20ed403c805901561a9c3cf87130cca4c7c8dd8e3b06fa1c5254fc66527f23712469c01d000a03d42be87d111ae01e402c939501561a9c3cf871301ee02ec063846311a604e609c825e91a7371495085448fa318e432083b50b6e19943338d990c4a392c2c38e2b18c115f607a88d7000a01e43e888d30afa4dec54f8aa91b1207249ce85f70c2637ea554c07900b202ac353879f0dbe1b0407a88d301ee001400e8665066a21540b0815d001605b412a826504d6099c55488fd80b202ac352879d0dce089447e4a9f81ea235c03c8059000a15f49bd80ab0d4a1e7437387d111a603dc6cc8df1044a072447ed39d0f0e17da2bec0f511ae1f444698005025e15f46f593631b5515f62be80f511ae1f4446980f7000a01e402c829501561a94354879d0f1e1b9c36a8d6b0d0a3604112878700f2016405586a70f3e1c4c07a88d3000a00742fe85f701664e7424a800f153d235e0c5814f06c51f463e888d7000a4dec07b801d00f2))))) (q (q (q (ReplayFast.packedGroup 6 0x33ec93e8d8083ff1994040812f02d6007c0158abd076a190431c86010bfa032413185830b66032c309855326de00140078a2b00b201f422983d51b7236649ec8dd6827303d40028d5102720ad430085991ab104e603580051a8e04bc33281390a9e0f5c9998d54827300146a1822502720ac46a281c908a601f414a80d300b2003c05586d90d4a160c3ce85f70dce1e1a09cc3b5000a190431c86010bfa16cc309933081eb01ac002812f00b2199405d80c1018e1124232847108de04e400780f502d600ac07d8263080e07fc6e78e1b1a0a01f401b80ab0d4a1e74348927d00da49fc6c841ff818e02ec332812f01ea05ac0158465018207fc10c85992759101e9bd93a11b5107fe06380bb0cca04bc03580f502d600ac13180fb157a0014238800f08ca04e4224805926de233c03d80ab0d4a1e7434883d502723664685927d1bad03d6002846508de2052035c00502ce04bc332806b01ea35246ff808102d600b40ff85cf1bde47ec2058deb08be38220ffc0f5003a0a946d540f580d604bc33486650cce03d40ff9347054e1c044d7847308ea0214203840b25f64f725aecabd000a059c2e788ce945b05d466c41ff81ea1994097855300d603d4002812f0cca28b4042840b005a48bc0ff4a2d80d603d40028167025e0a8c38082a5279a4dc442acabd11a51c06332870088e700149e140f5800a059c0978665018e03d4239934710aa38d46de85cf16da386c2308e3290ab031c060806b268e26bc33280bb025e05ac01582190c8218e41da8854935f00140b3812f1aa6356c4d7931088e7001407a8ab9018e02ec035812f0cca11cc5ae8abd02d600ac1318a2d16db47ec4d78e1e96bb354c2308d4c9573031c05d800502ce04bc33284631ade11a46a98e3302d6173c01582631b7111ce03580f5018e04bc23989af27f511ce002800f00d64e5406380bb025e19942398abd02d600ac42fc263145911ce22480c7017600140b38d5b1a863544988807d268a19f41318d41199e070c066939681eb031c06080bb00d6001409786650c8218e41ea80f5001e2ae49a3936d10be05ac015821908e647ec42a4473a68e001423a816708e616749e68e5f0b9e15f6339857c957300141ea80f5001e01ac9ca8ab881eb031c05d800502ce04bc72a8ab708d203d42e78e1a9573031c05d812f0cca217c55e816b0056098c51691fb1553364454fc31b1a5528b60028167119e234c2e78a2b9b2a28a618d8d2e91a734fc18d8da6919f3604448c31b1a39217e06a8449018e02ec002816700b219946a68d5b23f64c446a893450cfa097c03e8d41199e0994055803908224b9c04748558b5a08e44034809831e34fc69783eb8b9e3472151c00503ff356c3398d5680d700140978665055602a40ff80a905560014097866507d620241f5806b0152001442a885f025e0a8a42fc2ab07d617f4035812f2602019c173871290ab19a43328667010201fc0428ccf088622446a843eb80d602a4002866507d60f546a98e3f157a34cc26c835b16d90fae0028471001e11bc22480c1017602a409c82ab00b203d46a6807b05362af40558d2b0d4a1e7434883eb063636421f8c29f1b0101ae05482ab000a04bc332806b03ff35246f8808102d6007c0ff846f24b101ae054813905560014097866500d60fc4404cd530e0302040b5801f03fd0fc6054813900d6001409783d507e21ab46a6808105450fc615580a9027201ac2fe8615000a0fc40408d5887e302a409c806b2602019c155812f03ff039c0644139800a04bc06680d519d205d46a9406b800a11c4007846f0892030405d806b053601ec054812f00b2199405586a50d521e743c786910d7604e41f583d51aa638fc55e816b03fe34ca1f5c005025e01643328d4d02d600ac07d8d05006e01b410d880683ff03b468b413980d601ec14d800508e2003c224805901561a9c3cf867f08de11ac05d80a903fe0f5409c8e3283ff01ec0028167025e01643328d4d1b22386c0b581c907e203b407d8011006e3412035c0a905560014097806b268e36e46a2808103fe0a8e07393dc83ff00146a2808108de0f5407a40a988ca217a00ec005025e19946a48dab01020072035c2ab025e01ac98086010bfa019c2cb93ed1b8501ae0ff82ab000a02ec235847108de02a407a806b001e0a7c09c41ff819a03549e2413980fa1124155800500b202ac354878f0e0a0f546a98e3f1afa2af49678d3281eb001409786651a9a00746d940a9800a04bc3328d43003a3602035c005025e19946a88db5003b4b340b5400f831e064c69c8abd1aad00160978665003a001406580d301aa003c0548cdb1bae01fc93692cb01ea057c00381ff1b9e11843808da90b9e01ac51540f5856e119491d40a9a4ee003e00280d501a6003c1518139025e007400280d3019a035400780f50cca0fac15389af101237fc6f785cf01524a2c5154809825e007400280d3019a035400780f507d60a9c4d781390196199419a8b8110aa4f742319371003a003c1f58665015220244f443eb827204bc00e800501a6033406a800f01ea19941f58cdd1bfe49b496e48519b1237fc33286410c7216dc6f5858718bd0fae332812f000a032c00e8139066a215442880d5001e034c06680f5119e032405483eb13d1233e3328b810c8218e423085b716fe17b4342c3151b4d) (ReplayFast.packedGroup 6 0x199405091fb1a9a0fa400e81670c8218e41e1815f000e16dc46a89ef13864934936933081430074097866501ea02040b5802b258a199407a8081025e05ac00b802b00d6007400281670786057c00382bd02ea49343e78d6103ea0bfc05085cf04d63392050c665010204bc0b580ed24be05b400e92d700d603e40508cfb0dce00dc35940f5803a04bc943801d025e03d209cc471260103e600e8139253203e209cc3c5003903e609c8085025e199407c816b005a102c063814e81f304e4035866523f6007400280590c8218e46a18d4d1a8e089414980f902be001c2db845b0b0e4e7c3f392f28273007409c8473825e49ea09cc01d02720f161e293570f0d0f16069801d000a4c3209cc01d025e04e41478368827304e400e800502ce0f0c2f7815e87874bf400e4139803a053c157813900f601f46da4139800a059c035801d0272053c15782b7057a057c02c80ab0d4a1e7434886e70b9e38546ca414fa4c6007209cc06b000a351c6a88d43027211542258d5727be354a09cc225000a354403e801d025e4bcc07ac9c108e501ae00e812f24e90076002812f00b2199403580f51a924c940408abd02d61e1c015802d01da04e46f791fb081637ac063844908d6117c234801d04c6492c6fb807b032215140554139800a03d49928d490cca0204097816b003e00ac035878724de059c03e81391b124d1c6d584070b9e37fc15a82a3029e06446fb8471238233f20a7c059029e02aa151c44908a61ab46f5414f80b21a943ce869124fe01b209cc07d000a03d49928d490cca0204097816b01f633fc92f816d00d61e1c9378dc724fa1a4c3cf869d027206446fb814f02ea3374208808c827301ac07a8dc7000a35243328081025e05ac07d8cff0f0e49f4348879d0d4a0a4c03e80590156112422a88d681eb01ac002812f0cca03d41e19347080e150c1e2866523f602141f48005025e04e491e8d4d02d600b420584690af904e63328085025e016409c82a302d61e1c01680ed0816112422f84690a8a02ac03d80771459151602c86a90f1e1aec1ea8d331a2e390a09cc005157a04e22a1c06508d60ad42a18cfc878b4b1c00743c38cca03d48fd8005078635346c88abd153d0f0e07a80f90cca021409783c302d600b420583d508be11a49fd43c381f20a8e002813982724d6c9c8413988d20a8a07cc66523f60014097846b272200b41c3922f1a960f446a640f5800a059c07a80f9268e11cc55e880901ea03e49a384730cca0204097816b01f600b4015806b0f0e4db409c8059078a386c6838db5006e01ec1e180ab089248fc2a98e368787019402c86a50f3a1a441e143c581ea03e49a384730cca0204097816b01f600b4015806b0f0e4db409c805900fa0f14055844908aa115c92743c5800a059c9a3806500b21a943ce8691078a173c6d98cfb006e0f0e036821b0422031c1e143c580ca38bc72f859d078d03e609c80f500d600140978665272a03e455e925f078a063c0078d2b08da49521e2c06b01ea04e49ca80f9157a28ac07a939500d604e407c83c50d02115422b844b0a8a392a340d31904ca01f4097925f02da1e1c55e805901561a943ce869b0d221a043808cf90116335c036827b25ed1c0603e805904ca4d72340cd1f063636121e2cabd16ba234a07cc005025e356c2398d471aa235346a1807d08ae03e455b800e81f3034c002805901561a943ce869101f207fe18d8d1281f30894069800503fe03e493e8cf683ff019c041800500b24e140368d41006600ec0e68031070a352a09cc0f500d600140b38139268e11cc55e878710124db41e28665025e07fc2a943c588e61994040812f02d603b455e83b525be00140b38059078a01f405586a90f1e1aec1f586810b9e4ee4098468180b2345c6df43eb87d634fa1e2c0591b6a34bc71b807b09b24a9215ecdd31b52173c6f24139800a04e4007881503ff0f5455c413981ea04e43328081025e05ac0158abd03fe154c07a939500d604e40408abd0f0e1994097816b005603b40ff83b525be016434080ab0d521e3c35d82bd01ea01ac9ca8139157a1a043c383b525be0f149ac931904ca1c02340c639076a19042db807d1c7634bc71b868109b22302380c225076a18e432085b700b2215492492470b0e0d4497043c58272020455e87870cca04bc0b5802b03fe0ed496f80590e024f3442a8dd300f6072434093d083ff031c42f4139800a4c3a07ac06b000a04bc07a813903fe019467e82b50d5a3534040921483ff03d440a80f5025e19942a9806b01ea04e40ff8081025e19940b5801f005a22446c892410789224603580f5027207fc0408abd025e1e1c332816b003e233c158802d26de224454f83c51452072403d939d08aa0c6c69c48cf825e199c30085fd019203a43148597155107fe9b78005025e19946a88d430aa600140978d4d26c635140e4807d1a8e034c0078d57257223f209cc0f500d604bc3328139010205ac00f81ff19fa0ad490a41ff81ea04e455e881500d61e1c0ff82b10e0228aa40ac005025e19942a9800e8f0f04bc0ba8cda8e030df4229807d26de1994040812f02d603b455e805901561a9435386a90f3a1e7c3c786910cfe1aec3738701057b346c15e81308e031994040812f02d603ec0768abd00b207240088037063633d2373c665010204bc0b580fb1b52)) (q (ReplayFast.packedGroup 6 0x3c032865f268e19f434082370a7a199c07a828b008e4cd207ac23701ce0a9c03282ed05d217bc07a4681866a001433286410c72199c6598cc70272173c0cd91c1156e1a0411c86210b5a2e52340c005198e173c4f880650c621914190877f06122b4a33ec00f268e001464f813b26d2347207ac23701ce0a9c03281ad100e085c01380f526724f7232fc00f04be150e11b80650a8617be00c88068afb065c0644543846e039c953453d846e4d02240c66516922e141968aca84bf001412f8cc2857b0474969425f854e16646b24255800a329c11d8dfa83ff072c0fc41ab800a330a0a7c68704b503e623786ac801f003c6a183151a91007604191b2801f003c6c48005194e04ec07c400f803a003c3338665029e470431283750d0a06ac1b781ff06b62d4a0ffc5e7262506ae18a8d8481530cd4054415d800a327c65b83350b9e4c520a7c01d26ca003c0d583151b3d04e6002813881ef0cfc4af401d801e4dbc0c580790cce007412780830562097c13182650042073414680db02ba03dc064814f08ca11bc6ca8dd31ae238cc964821d04a90576333800f003a020c158825f04c6073414680db005e00843208639018a18042fe815d02ae07fa0aec19702b9053e333800f003a020c158825f04c6073414680db00420994127936f031601e407b80c908e211bc964814f0fa2141471f930904ab035c9a941ff8c5246e42d9401d803a07fc6ca8197145107fe00e819703360af20abc04701eb16ec039401d82ae003c00e81ff0fa219948e0813b01e907fe33291c1001e001498587d082bf1aac055414f8356377200ec00f26de062c03c86310cca18e400e814f1b3236046c2844b01ae0cd40ff84710a9e158412a815f04ca0dd432f836f10764924205c32916a909566c28d811b3219a433382890886335c208826b14cd07fe0d58d9e829f003c00e8e11029d057e07081b725c5053e02e936f0316053c0af8335039206ac721844b01c201e46ee80d701561a9c3cf86c10dbe095413292e3137205b468780f102b1057e0d58dbe829f19a433286670512110c0a7833503fe057c6eb8e4304d6141453641ff99da06ae28287d082bf19942088a6716b209ac2828ddc829f199466c8dbf1b721414240401da6de062c03c8005193632dc64f8ca300ba035c2258335039202ac353879f0d821b7c12a826504d6099c6448c9700fe013c4dc80db191a0254078816d02b1003e007801d1a924e6c6ad867325f1007600e814f001d0076007801d03fd02a62e79354803b003c9a78e39001e066c00e80a9001e057c0d580f50e2506ae06280c30bfa02a40d582df27a9053e0cb814e86c70c646c441ff83fe003c0cd801d001e0af607a81ad0e2507fe6ca8e3b145206949e7415f862e14f200ec197001f003c6a18d49081607fa007c01d01060a941318005001e329c0af8dfa801f01e4007801d01060a94131802104be099433e934503160af41da8ab708e60d8c09d815f0a8615f471d45438a7a0c6c6d1415f81c6008400c815e86c700141b18cb288e703ac23080c886c700146638457193601741b142bd801e007404182a504c6008420584730a8a28ac33e8083054a097c13282630c7219042db92c90386093c2a182bd063634cc666835b16b5150e03c8d3f1c964ef49be8e2f01e6150a239c00f26ca007404182a504c600849a2867d04be09940078079031611cc071840b003203d42f74473a5be4b240028cb306c611cc2a2c0eb08c60322205c01d01060a94205826288e7001466381398ce632fa007c01d01060a94131800f1a92350c20581fe801f007409c846f08e2199c334867d0152110c04182a504c6093c332800f1bde37c49f18df71bd6102c20885051a4613645f9413981060a94131802127da17f2007c079001e02a400e8083054a097c13282630cfa4d1412792c926ea11cc2058a2b02724c0405a92c900f219f40548083054a098c0e180210032097c13293450a7a03cc2a285050bdf49e438945459c86389c6bc8ced0a870df401f841101a2023c00886830d3d14f63338669088619949e48d33199a1206208835b16b111ce00283631965102e015802102650d8e0028c9b196e325c644829f007e10440688155a69a023a00ec6410c72007400793c303160d8c6f78d891b5637fc55b85cf0b6e37ac428858702aa2e4a007c4731a92102c007447386c6102e55b8138803b00741e2814e87e3086c03943c5862a0af21e1c35512bd0af618b8d1a82bf090c039415d800a326c18d8c90829f362407cc3191a4503d69e485050636367a00ec0f9003a4f0c09d80f4825f187c2e240f5800a199432086391936329c6598cc7066a173c5c0930b156e16dc4d68cae803b03e403180050556039c00e930101922adc09d8c93000a19949858ce3194d0076002801d0276324a00ec471000a03d400e813b197d03d6002853c803b11bc964844901f203d494e801d0f3e1a9c055813b0a0a11c405480050cd219946538cb7066a12045bd813d0ad50076238813b0dbe1b042828005194e0cd400e834d02b903e600291f681eb03d414d82991b1103d61f88daa803b095400581c902c236542828d9e800b00742398004814311c467e4005803a04bc33280a1010a00140b5802d081601ae0639262800b0074002812f00d64a1c6a2406b80d600146a38d43044a) (q (ReplayFast.packedGroup 6 0x1d863cb87608e6b1e5c39a47578f2e1d5a38dc7a10e351bd63c786f48d9b1e3c36646b58f1e1ad23b4c79d274919ee3ce867a8ea31e743b847118f3a1c423a7c7510e9d1d0e3a887428e731d4439c472f8ea21cba390c7510e411c3e3a8870e87071e041c147638f021d8a38fc7810e3d1c363c0870c8eb31e043ac46898f4a1a223aec7a50ed11d163d2875c8dfb1bf43bb46f98e8a1be2367c7450d9d1bde3ba86f68cff1e7c33f46cb8f3e1b2a316c78d0c591bfe3c5862c8d131e1431643838dfe0e0a008c689002119fe33f80108cf719ec008471588c21c52403c065100d2056041920a9013020c8ff47e78ac247f23e8c64f23c11e1e02b91cc8eff019c8dc471781d2475a04ec07f0139026603f8098861b194c186471380ca46aa108c06504211016042840488130214204421980ca086210ac0650429084e0328212842f019410b42638106098a12ec08304b909860418260898f194426345178cca145a28cc6650a31146e332851a8a2b199428a413380c604ca04bc07f012d025603f8094813701fc04d44cd8ca21332264c6510991131632884c489971944265430b8ca60c2a187c653061d1976327865c8cc3193c3304165810205920b1c08102c505a604081688a3b199428e43c780ce0f1a1e4c06707910a8e1f482a28e0b001494b4701871a47aa377c0e525691b9e03291a48dbf001466346dd800a32fa368c00519751b1e0028cb68d8b001465946c1800a32ba35fc00519551aee0028ca28d57001464f46a9800a326a352c005192d1a760028c908d2b00146464685800a322229fc00519250fc60028ca687df011c06c806107e20d8c822804701b2428c84b807304ce1a12055c4370ce101ce0cc804701b2062402d90a3052201ec039836b07de05b40db869504ae000c29f835f0f1e031c15b86a90dd6436c05582c508a2180c24c90d28d2b1b843c7853f00861a1683a91cd21b10fbe0cc804701b201fc6c992e3012e46bc0e04073828e43540cc804701b2018403f80f30312016c851829100f6101c160924907de071c375844902da41d43c780c900e64b8c12086bb056e0a0c09890db09a64a8c86b90d30c46475a341c2b7260914fe07986b508ef0c7c08643ef833203cc0c4805b0582492437586ef08921e3c3a280c90d761b1c15b813102b6436c29f85032546435c869856323c50d8e1f5836307de42c2203d1f304ad0fbe82981351f7a43c40e48079222a0a4c09d8ee301a649f4348879d0dba09a412b436387d61a0c34286ab080e412c7b781351f6e05bc84b8ec7044a034c02e818b00f200dc14a927d0d221a4c34a879d0f3e1e3c352869d0dd602ac04683ef06c60b221f7c40d0892180c23b83ef220d101e09a829500f6101c7d490451d2e3d4c0e4826b04ae1ace370878f0d2a1a9a203c135052a062c19a8315080d1ab673b816f1cd9101e03d8f611f5a09ac078816f04b2101c0ac46858d0a1aae18a90a28d0b1a1418a90968d0b0c5434246a781a649f2343c4370acd1a1606d807b052a1a0c1f58eb5208a0164069818b066a04d47d6822f006e03c403686910f3a1afc36e815902da18c2341c13b07d51a062ef8286890301ec0c583350902056233ed2ad0dbd197e2ef843c87d70c241f543cb80ba197c1e586910b061e7496841fd805e07f232fc06d00764dfc89c463180f601fc12d8259038e099436890748bdf15a424c453d80ce0f2a240c25b080f4cdc36243ef81d212521aec22306b90fae85883c5863240121b1c36f21d50d761138ed286130c5418b8fe4854749dc007425f800a324418c8c9a84ab1bf438b41758d3605ae3ce86be801f003c55e8681001e052c0b3825f01020014332807d032a05d492f816b02da05cc015801f04aa4c946538dc719ba33fc02d80e1019e00f418493471b56173c1358dff01160ad407c82a30d3e032410c8deb0f1e11c42c18705259e37da184c00f04aa052c1844255801e2af412f8375032a05d492f81730296059c38983ef07da09549a38407062e199c9a3828900fa347c67a8ccd1a3a0dbc01e80cf04d60d8c532835d02a9095612a800e86c74d1c02f887d1a5603e41f5425f801e052c1b183c5171a08dc12f43c586c6019400780810cca06540b5802b100d097e1b19347000a32cc64f825f0b9e331a1b1c00f02960954184c3632649095655e83c482bb00b400b83ae8273038c07ac06100e5028602491ce801f003c05040a9867a2992050c0051926352409d83171a25003e00780a104aa028400780a91b8e4d1c6d58def0cce03d46ff85cf0272359c14382670452271209cc005194e038403292b281eb371c9a38dab00ca199c15a8211042e072c2cc8d67050e4c1c1338229247237da054c005194e14f411b806501c2199c9a380f524d60a2a050c00f268e18c431c86670bde19f419a8139014208ec119865d06ea0a1c184815d090204ec054865e89030ad498343099ba61a0c6b8415d8c8a18c41848335090205746bc868386de099c53244819bba05762828480827319f42f7800f014204e409d815d0cbe02a4340d36b1a5d197e18b8d3e82bb0ad40328713042e166498393c926d6141472c41398bde0dd2050c67d066a17bc0079347000a1994651813906ea02841b78b488143001498591df014104e60028ca3196619943338cc702724704312815c8bdf) (ReplayFast.packedGroup 6 0x1da4345844907de270c0649107056e443422e910b0ac60ef48f14abd8116043435a869e95570c647f948fd80e6004415fc31902763fca008c07303920a4c47e826b04ae1b8495e80870022088c18c8fd5026a0afc09d8e9691fb01cc0088abd00223d4c039822315563a5c47e903b009e036c0e482931f521a9c348929b04ae0c641328fd5012a02645ad9065027a0f7c8334b5b8302353c6a880aa957b04d418c8fd495733a5c555c319153f04ec7ea4a2988da47ba23bc26f08ed235e20a808c80e74114039909691ab1184249485581b6215230cc6190ce10ef61de81c087df0fbc22680672201060e06f8183086a025a469c38523dd1b9601783ac8d67193c338468781920adc89743ef889e0fbc0d3910a87df112422880c9056e4432008c0730446004215fc0d30d4e01b401a8f3480230afc00880d300e6072414883ef026a2adc135803511ad0fbe0088073063209a40e482910f0a095c2c186e1257a1b921dec50302da056a15fc01100e60d8c06d819901a6001415f804f077a26e40be8135028609941f7836b063234b4814868707be101a1dec2bf009e036c0e4829111a61b4c9308aa50d32095c35386b304ca026418c84331f4a3f2409e83bc91a70724148890d0b060c643728691253609a412b46e58d4e1b9409e8fa48dcb1a9c3598fcb07be0f5c7e491c51f8d0afe47e83191fb604d413482be8d67034c353806d00763efa1dec3df1f950afe06981c9052220ec12b86b31f5500460398011019e0afc73682c382762ada15fc01101ae032c03983bd0d8a32c478386e5009e0afc13280950132060405542bf86c601cc1de86e503920a4412b8aa50dd20afc94082c2857f035c78381990196180c15f88d3036e06d41af80c7092e024c54348d3809e32c43628095012e0a0c46946e58dca28a473b46e591aa3a8a1dec141008e035c0658073077a04ec20386e503022a7c1418437886e026254fc31916b91b9609d8407008e025c350c43506322ae2203c319204d0ef609d83191fb623547d2401180e6101c0e4805d052201ec5558e6d04d61e1412b85830dc21b9495486a1153e04d4742818901e604c499383bd08923bec29e8377070a00440208eee953f39b43568a9f1ced2aae0a0813b156e09ac5554ab786323d1a555c1c90522095c37286a106323e947a3803d02de022a54fc03d0115101e0398407028228a609a83191d0927be1488aab04ad101e039836301b62a7c3628cb11cee03c418c88d51d0a3a8c027840704ca025404c8181145204f43388f091cee27bc2ed8eef099a12d46194a299cee2354751804f01b603c418c8e85080e099404c80950302018c0cc807f057628a409e8f09156e3c1c2198eef099a12d45d84ab78c0a3c3415b80c908de0f4c77d4a29809e036c0da8094880f23547518cb10d8a036c0e4829100f6095c20386e106d61ad418f8ab702da0604086804514523bba55bc04f19621b1406d81990382025404b852913b92a7e06d80730522011c54f826504ce4bd404c816d03022adc078813b028e06d418c8fdb20522af45b6902b04822d6a5b6c1c900ba01ec2199013008a12d408786b124e219ec486837706f2160c8de901c96bb34b46978670957b0aec55e902a96b71e1c21e85db14912af61208a00957334bc69680ab204d2ade09d83191f492a7e1b18a9f00e52aa609d8fa4953f0a4403d8c5a94db036407a43ef852201ec16084070dd6000c1f74a2d81be10cc04c4a2b870a0eba41dc1c70072235a23bc03f038e022c997825684b301ec13381c7080d01ce0398f6104d6033c12c8a2b02823eb40b780f1007a022c34f86b50642043212ccf61019e09ac14882591f5a05bc01e883b1ec23eb401e80cf02de022c34f86b501e211da12ccf61019e09ac14881411d6a00d4036869125360ccc12c4a2b845e3ad2343c0970d0e0702514c9ef0ce10e2e1c583890c9927be0278283087602624eec2830ce1270e06d836b036a0b041328094935f158c2a8407380e63ad411780731d6a034c06d836311fa41d402789af1f5a05f404b89c3028601b486a803b07be42fc21990d2935f41d4069803700da270c0b689ae93871a64345804f01b606646ca8d930522025404b826505060b041b591ad038126be01b80d300da1a4c12980f1135b0c0c08648fd81a60a4401c8267038e235e12b86e107df4af403640739b2a05047d68073045204ec86c90751fca1bbc1f780d721a501ce1b18073036a0d8246ac29104ce010c46740739b2a364c0a08fad008e036c97a809704ca04ec2ef8fe500e6035c86988d3886a19c2467c1c7060a095c0f386cd0dc122460b7885090fb1d3c2ab485f81d2124a42ac4990d0e1252428c0f10901002603e8008880f0a4420341fd803607f241dc0772561055603b81548db3017436c47a580ce47b23d0c07b13b91e7e09091ca89030a6c240479d80fa4efa3cbc07d27511e3e22a92ce8f1b039c8e9478ba33e466a0abc06102ad11ce03384728f1301dc96d4785853231fa3c0c00526151dde1ef91f08eeb00148e3406d80b201b20acc07902b1023e03b808e84af01ec12b415b80f2056a0b0c07902c1022e03b808a87eb01f41fa43bf80be0efa104c05d041104c602d813087e701f41f943f780fa0fda046c0770119096e03d825a87f301f41fc425980f609623b8c7970f11)))) (q (q (ReplayFast.packedGroup 6 0x214473b4033806605b41cd8043029e04ec736414fa65204ec10f8ea28087010c99483c50636053a021cf7f06363d1a019c16d05360e6c0199329058500ce14d816d073600cc09d82bf03022adc02192f5040b099446741819dc60c6c7424033870239da000c00b002200040c080331f6e04d45554033844e412c078803700da1a4c12989ad044e00dc03686930d9605b40b78f6f01ba00cc994809520f609940e2930283030004102800a82a711bc29e414d862a43c2000c01124ee0002087c0eb270d0006000800b014b0c54829408da6860232000c0a50016089c052800b0532072403d805d002211dc000818b03023dfc01a806d0d221a4c94d92f104a6096c12b814d02a609bc09a808d0cf6421c7de840d06ee043c25883990d3244e20c0c18b0532072418489b91f7a00dc036869125360ccc12d416b830219c2000c0110016029423b8299039201ec02e8001076e096c19a83371efe00d403686910d2649c43b492f104a624340b581351f7905ae0b58382876f0a6403d805d0dc22a9495e92ef269601b44868449007600d41db85831f0a15347c740018022002c05284770532000418480630532072403d805d13723ef4078803700da1a4493887690cf62434224837707760f2c8a140018532072403d805d066a000412d816d0dc22a9499492bd25de4d2c9c2806d121a112401d83b70b06422c2a6908e870703c40b7867b02b602340878575077612941cc838288ef0a640e48319200a0cd4000825b02da1b8495e938500da3f6c01a93291e8d0c26132827d1076421a052c01124ee029215fc3191fb5053e10f8fda814b0044073800b014a414c74b831b153d029600580a50392053c771889106360c220a7c14f057d1176155861505d9053e0e48891029d0e6e043816f07023b8c356831b026a3a121c0c14f02823ef20a7c31b027605047d240a5814a002c0e4814f1dc6120418d80f106133a1409a8e7683eb07d415fc13b078907d60e48481063603c455440a5814a002c14c81c900f601740a78ee31cda0cd40c5807f04b62a949a5831b08923a140c1c0630af9053e005813b06120f12052c16d0016004415580c30532072403d805d057e0704052856303063b8c7868f0b066a062c22e814e8307004409d838106123dfa052c011055601ec05281f507023b8c0c18f0c87034bd402382cb01e902968a680a51e0d0afe16682bf062a3dfa15fd2f505370c5477141f580f63dfc7ce8183866a062c228814e8017004493b800a821b1874338400b857e3ad484b90b10536060c7b080cd073611dc83a8035208a002c000821b0d3602340458265021a0e047d6410d80161ac40788891021a043c0e182ff073a07d402b90be8737060c8228f6102de3eb48588381826a0c221bfc61f0931060e1bf81830436004406e82bf1d6a365484b90451b260e040be81811f5a00dc2f890b105520dcc1cd82e88be303c400584810d62070c0e3810d20ea0bfc2f8437f8306004415f8eb502da0dfa1c0c2bf1d6a060c008837fa65208b483a41598a5a19c2000c00b0d2201b400080030901002e19a829b02d64a6c0ac800b04b5060e00882bf212e41141c0837f1d6a060c0be8fad01e200dc24081590386071c36190750d6a013c13e810d05fe07d411f90d88be3013c13e81f482b30cd40c581588703004415f9097208a05b41bf81839d6a4ca483a803901ba36546c9829b066a18c437092bd00da035486983811f5a26e4026818307370a0433843818c621b843668039038e03c418288cf0f4207a41328397012a014485f437fa4ee42c21b1c1a707350afe00892772162029609d83088023004482790a306c60afc769835d21d60c647fb81c900f20a6402e86870196029406a80cd22563ddc03f8683225e215489285870f0a243413286d30db626e455286fd1f72096c2f880f1006e0cdc33f838106fe183434686fe90ab01fc341912f21d60a646e88dd308c223f42c1890d0db61bf42f8860310a923f623083c88d0f072403c829900ba1a1c7bb803500da1a44349929b25e2094c12b826f026a41fc7dc80f102de19ec087808d06ee12c42068399223e1a6602b83aa8d0f068c03181c90532017403f80db0d32160c343912d07360444897858722491a1e06d807f00f2063447e844908ba1a1a47ed34b0ed22a94348825700da099401b89b91f711a6614c8785121a099493089b90d323ee43a8c03700d91a0e0d180630d050fbe02480f4857f0044851831902763fda053c043060a0432039c38b075d00460398011014e034c102c2bf1d8d029e03980110446412c47e8ec706323fcc0538f6f006a01b43498253040a0634885813d026a44247db80f102de043c25a90fd1d8e0ef41eb9100877b11b4469420584463b1c01a806d0d26094c348816b06323fcc09a8fb701e205bc0ac833d0219029e00880732096088c47e8ec706323fcc0318363033201fc06d8033077a029c0c6910b0736443409a8fb7006e1a9c34886930ea2412c0788079052608142f88605220e118c4d7420580ba160c10285870cfe44041bb846d0a790e0e1c186fe87370adc8f3411188da0f22019c07900ba00cc026804f00a201b47db907b21fa1a4c07881c5060a094c365867f02220e6c0f443bd81b601fc149822306323fcc031819900f2017409a8fb701e21a9c348869902d6) (ReplayFast.packedGroup 6 0x6fc537485b893e07740f781bf13d62e1c101856f0af61d4c3ad91a70e8a1cbc33c858d09a212e242ac56f0bd215ec2c588518e8a1d4a350c49f0d412046092863f09f2190c08481bf102225944b189691077127c272853b244a12e2408c63f23f2077409284f9102226244c5835b26422634418c7a70ade1d542bd48118c7e47e40ee84f910220d6c4ca856f0af61d4c8d386770bda2662408c49f03ba0d6c17c87c9133e1ac62b792648c87195431f864306760d0435884f9024a25f44cb898f06b606fc4d087c989ca1d0629d93210dc31564367c74f0f591ac619e834106762b940da89568d43139499084b90d331cac3d446438caa1a6432a8643024a2d9a252c6a116ce13f425246a18c861a66568834b068625b40da8b4e8c8718fc185864316e6127c08484b90e4e1ca48d387490d3219e41aa8b4f037e15645c4469996e618f429a85410a762dfc5c4851f029a145a321cb730c7e12042738b6689f3047418544b18a5e12c2252c63d098e106c2978ad1069625b2240c1250615106e31f830a81f703ec0b143998bce19da0dcc69903720e6446886a11212106c27f88e48837138c350890900f201f429c85a50e7e1cf439587350e92155c27e88af1182128490383cd09b50e6635089090c9e199429286710732240c03e807b0d62177c47f88990bae0e6e3b7872109490e661cd85250cca0e621cdc5250cca1a84484864f0736240c33885dd0d610e6e29286650d422424327867108360e6c47283cb0e8222621cdc41b0d42242403e8077090222bc3a0839b1131120627c86c2883701f403d87190eba175c47f43998d422424327807d00ee0e6433843b3871a14f20dcc07900fa01dc0dc88e507661204457852d0a42226420d88d0876720c43508909107606e447286cf102220c435089090c9e1b8427888d10cca19c42ef85dd1132124447a8903073e11ec8b741b9837223d442886a11212193c03e80770c8619c42ef85dd1132240c47f839f0765190e41886430f9213141d088ae90a3149c24088ae907722bc262863d243120c647a83950f9323fc2b883970af21e863ab876c8dc301e403e86e107211b3e367834910611b3e367834d023a1f2220cc1dd23f10ece23d841887530ea400d83b28e3b10942484419883218c41cb46fd81be0262214c429070e0eaa367c6cf115e120435089090c9e01e403e86fd0722234433286710d9e22bc03e80770e8222641ce871d08391d062ef86b18d62204237ec6cf115e1b8637087a10e7d120637e88e5090214a439f88990e560e743a046fd80f201f403b86fd07222344291889908f20e7420c871d8e3a1e863958741a40e230237ec07d00ee1d0438f86fd11a2148c44c8479073a106237ec73f0e5613c425084b70dc30e8447a46cf80f201f403b86c311a21b3c29685271132239420dc4790b4a1d0438f841a8d9f131c31e86a124322422350c6a109de2302366c5390ab11b0e29084a7098d1a862be88f50ed61a8235bc7290eaa15e431584b68a1f150428746b1867e216a356c2e30c451a861cb88fe8d331f241a0885a87330e642ed85dd11ea1dbc44c88110e421a6234dc6530ce11a6620e834d06920e8c3e48831025222ba0dcc811069a0d143e481b910f51a1e25c867f8e5e19ee3cd86588baf179c2eb46318eba1c6230ec7290a7617c63a485568b4b14e4285459f855e0d922bec7930cb115d6253851487370e6c20e450d82520c32258c11f098d129603e807708f6106a240c07900fa147c29388d1072222ba23bc71f0e8110de16f8624880f073412e43cb80fa01dc1db439780fa01ec1cb43c582520c3a1ddc2d706e90ede23e841a87370e8c47a439980fa01ec47a88ff072f15c42ec433985f20d6c19c4391894214321c1c2af26350e0603e84570ed10cde03f93788613148c28d42c380a2025a15fd38924d20e1c8ee429b81aa03340698f788503066c90b42538ca607ea102c20522520f7488e420587a20f5c89141e9808e025a0c0c5df088905ce11f9360829f040c0b1404381c6012c021414d81f606540b98162815707dc0fc82fb0615029613381c713dd028e2cf85a50c99027e2969228806714bc33840118a620262005c391071e1932002c4310ce10006008800b000249dc0a640018002002c008803301aa033400290651ea601fc05282a9033211cc83183d107ae41a482d90670c3e10cc2b48490800b000401980cd01aa032c0058011000a3e5418a8f7f05520dcc04f821b021e3e6a04fc3151efe2adc1b982a9027a3e5c7cd83dd07ae187c7c28f8f05de471413285830f090016000803301aa032c0058005009a05f409a80970d42101a002c01124ee00cc0058227000200cc06a8005013e028c065800b0022060412980f1006e0c546f681e9029e013c84388cf04ca02ac0b5861d036a0bca0a7cded0146032c0a7816b26520254102908683d300dc0e4805d0502013c028908722720c144678265015605b40f480a6815737b4002809b086a02aa140c03703920174140823f210e0c144678265012a02640b68433014e44e40f4c6b10d6e19ec367839703d10a060a78ded000a01a4124816b2651094e18a8fbc83eb118429e4181862a4532019c00b1572004493b8032829f0a0421b4043848603d2019c0330016050409a81808067002c0e480110002028c01981f51dc6)) (q (ReplayFast.packedGroup 6 0x1ec45b6886302e20424092884910b206fc42b884f10f61cb43ac868d108a07741d08580908b01fc041828505160ae42ef88450c19322603f808305ae1f5e0f7828482e31ec405c802706160c3c31f81ef04221f5c0b8922b065221a20b8c7b116da218c42c81b50f722d6c05d80ad00fe00a400a8849037e215c1d7849908fe0e847e0817119111ec63d887ff036a0d343dc4c9b82820c3a64bd00f062a3fba649d00f19230c6485d4c8d9fb20c648394c899e860c647af4c7f98fe3d242078f4298ff104420990148f6306d43d84c638caa1972630d00b063242da62fc61309311ec619f87b098b711e42ab4bcb89fe48625ccd1a70ced2e561d185788c5b18b439784b6972714c42214b8d85c60da41ba4b83874212da3d8c3410f612db603f808305be2db2422c47d10892e061f6850696ff128425c4b7ba41a12e25bbc25107da43c47f9831b212d2dd601a806c8b2316443264b6d8bba0a225b2c1e1115d2d862b8857a96bb07bc1454b5b804a02dc09947718ee21ea255cc2ad03a6084a55bc2a7039608c41094aab94220e7c50341db83b2076c3264aa9839608d41094a9f88a60df41df93e707f129ae2b0855093df115c1be8587077d270e07988ce935f048418749ad88de0f224ccc61f08c212524cbc9971db6089c8554997844608bc75e47a38f461e424c6c5710afd22561ce83a1112925f6304868d0f31255e7dc8fbb0b9e3ed248ec0e901b63cda1f9c50507e524261ef83db202d240e2d4821891ff173c1fa408ba686022a468c083055e0322467c05b2549226605a80b30bf919f614882c10cfa4cf242dc291038e099c12b483b818e02d4109801901e9161630282c88a57067407e81328767119c1d944c38e861eb4179c5e70ce90bae17980b305d5129612885e721f50c4631f8311061612941a0833d098614ac0df81b512a514ae19e8341067618fc185885b1291130e188863f0616129419d8341067a0cfc32a862f0c72130c5728add1292294429d835b26421e9c3d687290e7a1d3c29586710bba177c57488cf15b114ae29785310a4a2b6c56c852b15bd130e1a0833d036a253c29d835b0c85129626184a50b09130e18884c3037e18fc18584a515991616261834b036a06fc4b444a5898612941a583490b0a06d44994585894a0d2c26181b512ca14ec2c2883b06e9161616b88fe894b130c32a8311094a18fc1858ac90a7606d44a3834d149e22441ba82df0b0a2b543bc85e911e9224629d883b869e190e99087ad0e9e13ac2ac458585720b7c4488ad48987195418884a50c7e0c2c317863909860d141a38343149e251c56483550b0a2b3429d93210f4e1eb4394873d0e9e2344338852f0a6214945638ac50a562b2a2c2c63f06220c2c2618343068e06dc4a344c38c7e0c441858ac30b0a130c5a54585869229941a5895f168e1954252862f0c7214ec32186750f4e1eb4394873d0e9e161433885dd0bbe2d4c4678b428c8717b45a845858a5e14c42928b4516862d24295c49f09ca12dc8d1840f0aad130e31f8311061614ac56143118212190c44c84c30b0a0c441a5834312be2d1c5a9811f0bd22d14481883b1695240e43d853b0e4e23d68d38674907722642618311068614ae1a581b712bd0c462c283111132130c32181090c5e18e45648ad515860d542f48345068e19dc52789470f4e047c3948ac710f6127c56684bb0a5619c42ef8ac507462b3a2c2c3111132130c084862f0c7216145648ac306aa0d141a38a4f128e177408f8671158e14ac3508acc8b0b22642618643021218bc31c834b06920d0c4af8a65168e047c2ee82f7168a19c424f85250a562d245a5853710f6139439391a70e621a2433a858509b5130e0da88990c860424261834b12ca06fc4b4853b1076258c27e866311ea25c42df88ff8642247247ac5e908fe4822261c899062204245648947069a293c2618ac7107606fc56648e589fe198a261c31111322b24321862f0c7213f40df8acd0a76130c33888d18bba177c56a88cf1589130e5648acd0a76148429684c30a922b1456784eb073e45d2467c5e911c92266188864306820cf444c88cf023e13f44a7835b05f206fc4a993210f4e1d54468852112a2128c9c6856f12a9239623e920891a318f4262839512b225542b98578919f0c4444c833d06820424467894f129a0d6c35081bf12a5233e18881b511330cf41a0833b0212252456e835b023e2b6c350885b836e2b82188c6430c7e13e409291f903ba0c4442d833b068225d44bb82f9093e1ac44bd485b90b6257c1a2893303de0c9448e485b83ba0d1c1a68b4714ca07bc4f18b4d040615bc45787530e8a0ee42c6481192c60d1c5a243118c7e47e40928643021220441a683410622216c44c883b14d5226632181250c7e47e4408834d06820c4442d81dd021219540f781ed042a22641ba834f0d422dc44578753234e19dc2f68b749133042415c82df119e1a845b88899115d233e0848135028622644578b7109ca230410189ec91830c5c7f448af8ade15ea44cc75b0eaa1cbc3bd887b16ee22462f4860890f7127c27284b890b707745b08a690a762d942b7857b0ea6469c9908675069e17a41ba82df16d10c464088341024a0c440df8b628623190c31f91f910220d041a6887b062206fc5b74311893e0774084885b037e2e1c18886b090f7) (q (ReplayFast.packedGroup 6 0x225c2ef834910191dbe03e807b0bad0e5e1a4876f0bbe0e5c409476f91360e5e1cb85710eda1d5c180857a8e431dbc39087f9105a20cc1cb857110461db2390c07d00ee177c39048238eae09c42bd476f80fa01dc6b588350bb61c864198823105a10761cb876f0e420e7c20e4d6b906635ac419876b0ef6179c3044d758ade213a6b8c5bd18c535be2b8884e9ad70e5c4164d67854e085a6b2c02b002e07ea6b0c3df07ba0f5c87090c7238a433a6afc1cb0429356632485b29aaf08c49a04d5581be026a26fc49f09bd2046408833b068225d25bdc33b068225da26fc4df09d22dea26fc4e9093e137a6a9c527098d34161ea84be99e7038c178477799e63c4c3bb8f1899e73414679408b806a022a6a7c5811a97211430441e981b207a26a4c23f04ea351e0e681f89a8346a433a4d3f870a1dfa0a9c59702a520560e9881481170334045806c8a9f11a4289854e9a7b00dc069806c8bf3072c10c45f78bee031c2fc4d3980a2025269bcd37115213b44524d3789e613a445c4011815e004c00880949a2f018c68b83d107aa4052699c52d099534be25084b69a5b1d242ad4175838a05d2213c0230026109c1d64d2b8e52481a693c6510a01348e0c884d9026112fe8b483db22fd056e01180130a4612fc1d54045808a056a68fc5df0129347603380611e063bdc1e68f129a3701dc14980cf0d5d345e03180611d021e061e68e868d3b14d406080bd00c60184011801f0cca1a749c8922f09b21e0445b4d1384e6023a688c5e90b11343e8b483dd2305342e1e883d722ed341e70e83db1c0134161eb83d523191b660e486d8921b0a644864cff8d961ba267ecf03079e3bda67dc3cf1da133e62ee867082eb08740ba4cf78ca20eba67ad3d30d5522ae15186c4912b3c1c2098e6e911b2254446839f115533ce8bf83df230533c632991b48b6b186c2e545b18b6a18ec2d84ced8bbe024c22349c38312270a671c0bd003e46d40b24cc38bb6101265bc3a1093e32dc913437f998613f41bf4cdb8ade15e21bfc37f19b6338c1bf806700ca33a61ea83db19a642f2671c06700c6008c0098319075e0f541ed901099b7336c06080bd00c2008c0098551075e3bd266ec5230d35336e1bf80c1017a019c03083cd0aa23c0266bc8c70b7e16e44884cd38046004c1d74cc787aa3c72661ccc306fe019c0308cc71e2e0f548c04cc386fe331c1e98cc2999f052408e91da999b13c427388b892231f7c10188be8fbb238c10187e086ff01940318061198e0dfc74583191d750dfe3ee92190fba331c06080af0caa198c1bf8ccd0b7e12644884ccd8fbe1f941dc8cc286ff03040578065044e08bc86f837f2151331e06080bd0aa123ce33280c1015e124c90d88ad818202bc24c85db09251f764568cc7018202f4033806500c2154447985bf0fba437c75d90cd0c3e42a41178ca68fbb331c45680bd0182154447985bf0b06138c666890b0c3e13f43ee4ccd80ce0184788917d044e329a479c583018202fc057806700ca12642ff90df22fa161c8c848ad998e030405e84fd0aa20304057806500c6008c0098911093216e445688f3075e0e848628319203124460328063122123d647a8746998f318c05e80c10aa2138c05f806500c6330c666836718c2333c1dc8cc6999f0d5443c4ccd817a03042a88cc309fa138c32e863f0caa331c1dc88e3115a155c3a48729036a050c43d87c70616042c4174cc7817a03042a88065117222fc2ab8747234e19d42c390e69987019c032806320460c648664cbf8cf221f43d64cbb8a4a19c265bd20d096d32ce16f81f8995f019c0328cab8772433a653c3b90fbd328e1dc8c9f874242f262fc06518be08bc116907098bf01940308ead04523a7a3f1ceb1045e427a3eec02300260ebc03087dd115a23cc3f283a10446089c76747dd80c21f742c383b90fbe088c1138edc8fbb317c3ef87dd0fc6127c1d0922707c21c3439b4c5f80ce018411182271da117c642485f0922f019c03280610046004c8648eb707a20ebc8604911a1be0c64817490b818202bc62f425384a60a2a482c019042105d614986d882b703440c6816f0a0a235c0ba815a91f30714150820882b703c40b7815a83af075c10848e78a0a0582462c05b03224c9a461c1010265218e32991d890b30e8442bc5710af1213e1cf85788c57066446844c38a72130c31585d324b619d2261c5390986141a424c4f107421ada3fbc7210eb5141e29c85068fe3177c04982888f7305c43d88b5b017602e405b87f10fee1fa43dc83690c0221241ad85e90632403a3dcc7b90cba1ec45b685c48fef1fdc05c8027042205c45ad80bb016e230c0df83690aa2239c1ad853b18c11fde10187b10f721fdc424c7b116da02ec05c85fb02e21ee43f8802704222d6c05b80290a7a0da4424865b06b63f8485d90af216a179426a88c49093020c040909b20920cd485c47f796da1fda3f8cb6d11f2241403f8083122215cc3f88753115e15e40ee828b0bbe0e7c44f47f1920a24442b987f104061d142f6858a8fef171432e47b98f622db42e187b116da1ee405c802704221ec45b68b5b0fee0ca43f480bb01721fb42fd85e520720c6487448458eae1df23fbc0b9004e08440b880b70106020448587f70406426c824833506d242e23dcc91706521fc20b8c171103a06d41a587b882e3) (ReplayFast.packedGroup 6 0x7ac0f88030a12f0c9c4fd508f864e27da57ccaf91749422e1918b0e9eef3ddc5965087864e0c8c56f4f59863e2cfa6b5cd6b167d2be618f8af884db3d64591426984d21dec3aa876b16c209b42ea476d8eda175283fc65923622d82138c7550e522d8413884b8931b37144c6447788ee105a5cccb990ef12ff61cf8bfc8e4702143914b1da4262c722f8c4f10be136ce9768b608f4314c47ca430d8d1a36ca138c10903ba0c32134c5710c1209a413887a10ba923d647a8558a0f714e429d8c3ea0eb179c2ea5073823e13f426345d58ae21752834c8450c1917c623f85f09b6b11fc4248db4a0cf128472550638406162a25dc4bb1b8a215a82dc4f11e15414e6e28580a09f0e748b7916d08223e22825c2b503ad411605a8550a0771e0c2ab5039818a125a817c77d0c1140a63c1855aa0470fa41ca843ca03b13c430ec61d240d40661ce847909e248846974ed38a7636ba3c1c74f0f051c7e3a28778896f12841f684f1073a11e425b84170e3e1cb2763ced31d8e2baa4e6c3271399402e1908a18a00b13dc5d54ff39fe62cb42788b089fe713dc27a8afe9fcb0c7c1908a0487fb118c1fe843c9fb73f9427884f71fb53f967f984f51fc93fce60984ef18513fa6031806102913f962738c489fb713ac60d4fd980c201941254d9394ae0d1456e450b8aae364c2854fd58b6616b410685fc9b1336243a54fcb87da3ee27e3c53b0a722c2a706ce0d15d53efe040807f03093ef6152825c9f770e1c20244c387da130a43ec4eb10f93ee623c91869f6f119424c4fb586463dda7d6c5b30b5e3eae23791ee9f5316f43e845078942141a7d2c3b91a213e6e2b788af0ea61d648d387450f3236bc68884d10cb13e5e26d87350e7d3e562ed86b285a70b4c1224f01873e3c026fdc5391bf53de61aa93209eef0c7c5ec4f5f8a8214e46244f59863e2f3a71dc34b1c753d5e297811f09953d462a08c429e930d244a04f438b7e0b8c12344378bba10da78ec34514a93c3624f8f0b8742392a780c47922e125660db8958970713c45c14ed386863b4a77dc5ed0ce93b8e1d186b69db70ca44ec4e4b9c961cb425b4ed386922a2a763c34514c53a8e1a18be09d2f18bc31985ac9c9f14a4727494d94aa0d344a64e239c461d6a745c53b0ce93a1617b86889cef080c83c45898ae617b42c44d9f85c60dd2397c74f0e721cbc24f853b1b3d397e3988e5b862e137272cce2710b1395617186249c9f122c2b54e4b8eb2215a723c63f0cb9390e2df865c9c7f0d2449c4e3b869224fa71cc46b019138de28f86b29c6b013c04b4e339bae2c2418f8bb49baf0c8c6eb4e2f8bda2b926dcce2f1b722572717c34706962baa715c0df012d389e8d886589c471cbc25e49cd865227326c8c45f1b21387e22f84048cef17b433b8e1b869e0dd26d5c5b91b55386616d86289c2b31b42728c4c9c230e8c9024e0d864a278240dcf511eb219cc7ab47b58f6a0d2c19e87b68f6b1ed41a0881a9c1319542db4e03818a0d9a6ffc5590937126c32c4dfb8a7630ea3b6c76d0eae215a262c4fd098929b6536831f1bef0c8c4434df591d614ec4634df1805600b413180c724d136fe06180c51b7d37be0cf83649bd70d0c6f54ded959a0cec5704deb867a2d526f2c343067a2d226f0c01b03f5377624f8bb69bb70c9c5724dd7864e2b6a6e9c32715c537461938ae09b9f06a40644dcb8a822c324a8c34112a1371e10f858a9b8b1cbc3ad4dc388d60ac46dfc263005e49a26dec0e9093136e61a1898086db0db43044d4d88d617f24accd4d12b136d63bd86069b6711fc3034daf8bd219d26d4cda9186536ae32a85ac9b5317a46174da7863e0c845014c118a7214ec6084da3818a02d40e04d9f896e136c1e685569b3b13c42738b0c8a0f141c90884b69b3317b49194d9580ae0eba6c9c73b0e8d364623586248b130ee42c44d898e6a136a6c2c10b10f536061d092069aff47bc2db4d7d8bce48ca6bcc571271935ae18f8bea9ab726d40858c369aa317a433b495b92b60d0456a47a18f4215ea6a6c34b068625fa535ca6b1291352623f860c92b325641a38ae69a8b351440f83470f6535161a583430f75305e2758c169a870b7c1ba4d1b95d20c9c5a04d0f9a1e344e1a5833d12d1343e566834112a5342e415834b0f81341619e834b12c52b1e4a68341158d257e19e834b0686257a676c2b10bf906560ca8162929325241a08ac299c72b3c1a0895494db207c193883694d70d1c19d894693330dd40e0490f92ba240e1a08ad684a719ac12948f78aa6338a2c2c0d70b09239e23a8d0491af00fc689489b80ba346a44bcd0b1a1d130e2f384c2906b0634473483381a2235a411c0eb1331066e0cd8a6a82e703ac0b9450f8946143a3cec4570f391e5e22987968f1f017c3c7481380ae35222a7c1a10a9d20362988cec8ff30ad4481415781b2055a3c4c0cd0f1106e603c866500fa35448fd8d4d00f635149a38d4326ce356c320863903711a763328169005a490c0629269033e003a2a9c0bd00c2019c360866501821a742a986dc8e43011c536439ba20643fc1e88ec8872f0e6c1cb8720883b11c415880c88373161c2db81b8872f0d243fc839700fa01dc409841d1019204e1cb807d00ee177420e88f68ff3243c2ee88128edf11f42ab439b8e420e6c19e885c87371dbc1cd8397872e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x12fe18b90ae884f12ec21384bf11c6030405e85511192235c03280630af6438c81986e1063619e22bdc4270a0212fe1bf857b0cb622dc3178067111a22a44568cd31a3a12fc47383d122e52236317806702b6148c4798d1d111a239c8b948b7897614ec29c88b68af7018c030801f002615ea415c06700ca018c8078fe10b0e400a262c3730495109e31e84bb018202f42a8882b0cde237c471853b0a7222dc28a84270989238e29d88c891bf0dfc45c482b905622e619e88649153154c33848738a4219c2415c4bb06fe154c29d8539116e1484359480b80ca018c3eec317062a3faa3e0c10b097912ee25d88b88af705240da812c8adb050c18544bb91520c5c3e0882b0976238c46f87dd11da13bc32c87930eaa15b4454806700ca202c2db863f0f460c6426c8481193d15b62b68649083215ea405c7dd11da1f862f192328f831f7419188ec897732bc3ee88ed09761f840328061048a0c8c193882b10e6449416b87c1069a202a657c1dd11521f74476831911be15bc2bd87530eb21d143cc858d09aa1962651c8510b191a2617a868891531f7447688a9064620aa454ccaf1152138c65187dd11da12ec3f080c1015e050c193831510e60c3c46f81dd1a160ee447185bb0932196468b8793072a477a685c4bb0fc20194031806104960dcc8064caf91521f744768323064e20ac43984bb0fc202f4057806700c6007c0098143036a3e8c18787c102c607bc7e9809502de3d12454c7dd11da018c0308149021232bc69b88a8995f018c0308149024a047c6854ca380c6019c0328fe300c239ec25d87e1018202bc1ea83b91fda3f9c47185bb09311f763ee8caf11711f76651806700ca018c7f187dd1fd932be651837f00ce019426c84d3219613f464fc8a900ce0194011801311be0ebc64f4ca386323fbc25d87e1195e0194030824b018202fc05e80af00c60c54651849905c60d9c8064ca3995e019c030802300261ddc6518d169fdf32bc0338063204932be25d87e1018202bc033806300c2008c00985bf0fba126480f8e8307b60f7c8089021194713f41d747dd89761f842de88e3077222e225dc32911da086c0338065064220ac45c84bb0c7e195424088e30fba22a41dc8caf199a196c86544bb865223b445c84bb0436019c03280230026197491585b911520ebc47187dd1946237a69bcd370d0f127c34348e98bba0b7c31144bb9fde12ec63188e89217103c2e944bb89763fbc2ca88df00ce019403180610046004c19488ed06fe48ac48583af117222a41d08e810632136485e4fef8976030405f85fe91d70ae41ba44bb91d612ec474c32911d912ee03380651fde382432a88df0c92486447488b9064220ac27e830b1152042424f83a109753fbe1bf806700ca018c47185e923c23fbc83990d0a3c30dfc033806300c2089c7478f0520e7136445c48d79a6e22c427288ec8b0b0a5c2c241818126060236bc52f20e5110606788d6887f1104337843e80071b5c34b806d000608220e7c049039d477e3aa8580a3bb07bc8fc51db82660bf418551d783ba16028e9c4fb1aa51e8e3d18658a39f14e433c51cd818603142fe51cb80fe021422251c7912e3c627dac63d0c7e041a06cc0d9013137467da8dd08b4f169c32651bf834e0d928d7c52f023e3efa7afc5f504c530767af8c1d18b143b605780c109250b3e145828d059e098a83ec33b149d405627a90148f9f13dc4eb46858d761f3c3424f71810a46ba7adcf5b21da3dec13790809eb73d6c13382731ee13d6e7ad826b20f933d635d800f19ea1a928dec5192373118c2a851b386462b0a174c0ad01720ba2419c5510a311f3e92b87cf04d61aaa020c041106546c60e68260a1e331048788c50a35f0e1c01851ab86920cf453740ef81de04c28d2c2df0519466e157826299eb495c67a42578b9e095a8c8d391001d463e325830aa30f0acc1095127856e18024e1c4d91385448676a912107a2449a65dc665197545c631491710c4528e650c84f1147144be1aa912ea30b0e148ba432b944a0cac5e1432f865e27e28bed1192112099c87a4cc7a30a331c8c74117822e00c28bac2fb05fa00c2516c05114592abe55784f1153945c62328492a2db118c249514d9da2136473e514386aa0d6c4f15139a21e457419a906ea25f0d6c5aa512d88f2156a60ec53b188130466088c1c9c5f38bc5734b97973617b45cb4c39893e30e2895c4f109d62bea08cc52f095200c408c84c6830b06140d4922c9727024c5c95125823a0c3a88fcff3063e40145da84f117b1401627a9004983b304c2a08c1ca23b0d6c5a24dcf8366373a0c0c531030144562928514a21b0ca44f54fe588f23f9280cc539203138364e68e0c9fcb0e74278916e9c1b3f9470649cd86462732885c4ad0809442618f8afa952f13d42778a96a02b13bc5d34e81a02a3a041ea90108bb3093c1f485d8a20f02cc0588366a20707940f189c8a203172c2d650ff8c7e486287ec385078d174e2b885d2a1e30fb45fd4c3f8942127c61f50eb864e0c8c57350dfa16247e26eec4a11bb925f62f3897d0cb1436e2f08670a1b32b040f28b40931b263469750d7a406423286ac7630e6d09a62f28268a1a7123424280c8a19f0c8c58d4dd38646374a866c3170cf1431e2778b0ca18b0e9426550bf805e07e285dc9c709b942de0f0907ea163) (ReplayFast.packedGroup 6 0xf5471440ef8c9e194c1818b1701de0ca44e940ef8436193c3298303162e0cac197813d028e391469d8cc1006e035403686910d7203bc1938df906e62b72197c99d1ca10cb63278d268657193c69083731aca37cc68a832b065a0cba68ac305047e08e468a83191ab937ce32786531be5359669083730c9e194c09e8d651be72c5c6c3c32715b935964ce864f0ca60c146bb823f1c1934864ce86531a4204f40cb8d87060a35dc11f8d650265361e6c38df2a0670f447054d878c9e194c58b8329062a274c11c8d9a9a43193c3298d21162e0ca468c823913a5348632783231a320c8411c8a249a3334646c383191a41409630a85caa0430f547104d19862e0c5468c50118b6e171a805c64f0ca2194c808900b1611404619186510ca60ca44e8500f81aa034c6ea4fef89ee283a3fbc64f0ca6383220fc41f0fee16027f5c653009207ec0e681f70cd61c8405082889fc3187c2e54fd3884a037c22f84949f77384c02b8c129f4735b41ea8d729e9f193c3288f45837e3f6a7a1c3dd07be381a6f1c2a10526378a70dc1c50526082270ac3d71c01306e21982c281df063c077499d955e06fc557864f0ca6267432890150ca60cb427a8afa933b06dc58b864f0ca2306c085899c955f193c3288fda83cb194c32786511fe62abc0f28e151859304e3288a2a932719443298993161a042c6094db39b660e6216cc2d9051900ce32880329a9734dc2db41d5842207548fc4d378566075a2bec6b70af910261f6840922d51b9600c86e49a3b0bec8fc4d13845a08bc834858099eb199c1438cf499ff034c14881c70072099c11582c119fe079a49ec90b045624f2439c6510cca21ca3cac5370f29344624f93210a76139485d40d98cde0a22023c04701b1342e8c88387001d337642c84f51c4d327e902849f241d2e062518b8095c314bc2654a6d86b62d3a4f0c2b304212696158826293470cd45b549a19342087c11490aa9343420c1119078933f16fc331498b805a04ca0f0ca4113c207944e441df83be078459a490b8072242a4c2c2b70bf925e601483ac92a709ac14882c0927b4e04160490b845601b2086c67108620434476c0eb092923ae05880c50929238e22f8fba91af06840b148b980f601e47a7467d838e099c33e42599e5a3c9c12c8f2a9153160c0e28208897f0c6425f488d864a0c8457041d383a60ab4108484b8bba0a1a422c2b5042d20c6193832315b11f1615a85f88ee345d40188113061511ee3b88678884f199429286b285a711ec1cf82478c0e21142bc4201848e2684493897904020b4c21345eb824a0c3a169c5dd127a267c4d185ed0f8a1e9c2f54247924e0b4c4bc883105c616ec6cf8247033208341b44831924e25e42138200904f18fc8fc4427934a267c4d185e7084e177c49e87c50ef61e9c304858f07311f163b585d504a225a2213c9a51346179c4cf89850bc20b5c1ba834f07321e9c3d587550ed61a3421347c38cba198c33bc63f0ad912ce40c858f096517ae171867713450806493820105a7344c4a981ef05a5162e7138580896717a46a588ae87cb215418a8818840325e4493820105ae0b4e49e833f12d108064bc899f124e0f944d382d3134a08042598827048912ce4bc8927134e1f0c3e284bb0646254c8fc830f05f604944b4821906b6498c0a081ad0376053409a8143049a03242ce84491fb6415c77392330f464464804914701a617ac4e1420187ca269c16989a51062080410689a1064615bc2f489530b1647e4187875f0ec60bd40928755271a1e644c5857909661962418c24507ca269c413c3231936254a169c2e3104e254c187837503320da4159814105a5209e1f28323134d1de63b187aa8b1f0d3c47543e5933e35c44d0856f0ef2269417185bf0c52163c331824d08ea1d9427180690e1e264c1dc83e48ef335c44d0856f0bd2209c15c86090efa1de43b091a70b160c546a848279ae2268441387ab1c363542413c5e90ade1d643b188258d1a15e468883cd0c0d163e6b889a105c616fc7a186230402178c2c783b9132520664188d5090171b9c12347d38cca33723dfc0571ee11ece5f3831f16751b86041807f050a1f4a2a6c59d0a9915ee0e5821089db020c15680c889af1ca438541598bb60562213c6071216215a0b2c4d7084e059427180c1017a154425d853b1119135e21383231049109e26b84271049135e0b284e3018202f42a884bb094e238c2ac8747234e202c99044a78af612ea0b2c06300c205940a4442786860d2c43681b50f7d059606080bd0aa212ec0b284270a760dfc46b80632066019418c90e2884f007c0098165025a12ec213882509ae129c45444d786fe2324253c32d036a21b20b2c165023e212c1a087be82cb129c45b837f018202f42a88165117212ec033806500c613b48c090e32066135c370416586fe12ec41b84ed02ca047c3d94165904e02f400f816d02ca41b40a88818894f030405e8551094e148428b84b1017a02bc47681c09153486447144279152109c1bf8a6c9153109c64f8caf11520c7c4124caf8976221c1bf853b10d9327e21383270646207a476c0bd003e06d40b1450982a21422454c53b0975109e4548323084d237e24f84da915312ec412853b018202f42a8842709da223640587a28dc3202c33c83192175109e25d8427106e20942bdc53b06fd)) (q (ReplayFast.packedGroup 6 0x414172410180ba47da07ec05d1e4648f4907802d0a7a0174791802b018e086491e40a3a3ea017602e80c7020203fc01686e91cc2028c9108f328147332c66487a51e790176016805d014647bc79940a3804a007c13a805d2482032202ec2dd1e52028c02e83351e650176051821b05ba3ca41fb81611e56112405a805d01fa3c9403c829d08da119c2378f3b1e6a3cfc0c685050d5e09543ce920b044e3982051c2dd1e520fdc0b08f2b0892017407e8f2500f20a740518f3308da119c2378f3b1e6a3cfc0c685050b9e1abc12a818a8147096c1fb81611e56112405a80a31e5e0b7479480fd1e4a0a7401284610d06118c7998f3f1e76161c0c686d887ef496479b84611e661ba49108e60866b4824796822722de398212dcf3707aa0f4c90b8e6083171124016801707f20fdc1bd840d075a3cc20b0c02b04c5028e07e8f2501da00ac0b080a32522096c238846b03163cea12dc161020203fc6658cc904b6164479e425b8c0205820c5cf35106a0cd412d415fa4d210142918516814705842ca80fd1e4a062c16e8f2900ba01e408080ff053a332c664815f0b4211342258f331e6a028c1d945a182c203f4792818b00f20a7416e8f2900ba16540af8025003e09d4224891d0191165600f802504ea032c92c80c908ca3cda0b0c01f004a09d479f8161019649640648f3708c6165212dc2631e55058679f80fd1e4a062c16e8f2900ba01e414e80ed005a00ac1318f2b03920cd42d0825b0b9e3cd42d1815f2522058428191e90b29168e016845108b63cdc3bf8f328b4301e414e80ed0dc62a94948934b02c2116c22b85031e6647ec79a42dd820203fc0158ccb1992086416e8f3305cb168c2d5864c85bb040407f802b0432084407e8f25053a0b7442d8e610b420b940c68f3b08c6490a2d0c0d324750b966648ccb0b42216c7308f3f08b6017c10d807905c90b76015821105ba216c73042e5a48a00e479e82351e4d0b76012801f04ea48a4064429d85ba0b9479f829d10134d1c79542e585ca119423785fb9e6e169e1ab8f3285cb0b74147801f004a00ac13a80c904c63cac1488f2d247e17ec17282128b4316842d342dd9e520a4c7968275004a0a3c90d829f1e5e007c06482991e5600ac40482dd0b3d486e79482a11e7e11bc799801f241a0a8479f827508ca486a935c02f078d05ce1528172a4cb0aac98241c39e56070c12bc29d04ad496606a926484eb49ac92c417384ea05ca93ac617093149be0ed8262a4db03140588498a4d7065c8fa526781a649963748e60a4c3034c485525f846a3cf292ec2391e79496e2ce8212a4b30664797525584ea0bb20d1c1a3026549461168f26a49f0f54799523b9e7a08e47965203847648ea376c6f70dd947d618b8f228dd33cf437480e123ea3ca411d923b003603d28fec3151e5d1ba63748f32a3eb0c648fe421d8c0a035c14782b3055e3ca4795920324123c9c48691f50439492e18d8f2e8413071c14c82210411490e1ea8f36a4231364908524186ae247291fc5991e7948f618c8f28a477167441d853ca473018407180c8a4670f541eb8f370abe3ce2914c3d5123948961ed8f30a44304f41eb8f38a4370a4c14c8f2d27fa3caa90bc13f1e7148562688f23027a3ce2908c1331e45483e2ce8f3ca41b0d5c79b485b84763cf2374c13b1e460c64794823b028e3ce407090d1079e3cc21abc3d507a639840a38f38843b099c10e82c4858f173c148807b10b6099c55286e926960d5c1634905920a03d2905c37b21a23cc236cc07b0db1482610e82251e7a3c9c73092030dde3cda901cf3d07aa39848ffc0e12569238e21088e2a3fb04ec79151f786323c8a8f9cccb199219c28b7c0a1043e3c9a2cac6731e750de62c3837908b60efa2c8c5950b213bce8f98ef307aa45ba8f9c3cd07a23c3a6f9c5dd05b637ca8f8c0a9067e0d1456151ed86aa0d6c5a64a6d86aa29b28f5c35506b629928f3c35b169533466b98d69082a33427fcc0d301aa3fe28f0c097050902a61a1834901513f26298843c882747847e484131e6d478620a840f1e69477e2e38620a36b15a41965191803614f2810d0211c7946069c2880511f145ae026812c885301443288428a1c7015409644898c9e19442448fdaa1a3012c07a47f785b60b7c3fb50bb825a322a83cc0511825318683c822d1d791f763ee8c608d331a6469750af87aa0f3477b508389fe1522839c019005e0eba836c88f08f222f41cf9172903b0b8c12647fb825241b233ec67d103a0cfc3fd506d8a5e3efa834c11d1f7d2d7623e855a9067127c27484b88fff01fc0418b5c8cfb0cf41a487fe816f035c33e4081817602dc042808110653aae2ef91b4991332243d84d598c7e19242d647078c7e35620a2c663028a106e20d865c8d7b051418541319d56173c75f40f3831203cc26c878f0e0e1af4098505783de449246bc5dd0d650c2601684ad0612235c28a4e279c4e215a7ddc0dd012d37ce0f782869acb18cc317864f0b96170411c85b6865733041958e449a5b4d0c3c440ef81de193c3298303162d03be32980ef0606361a690c8491a59264e335808300fe0a243d847e18b6e1702077c0ef06ea0d3c4ce866b1a4238f44c987e10c4934ee5b687b09327194c0df81b513260c8c693c47f1629348632786511a2b06fc280432f87aa0f6c7dd8e288657) (q (ReplayFast.packedGroup 6 0x1794303418b89d238420b0c39523ad054e19f8acc829718fc27c412f834e154207ec5df1725032e15b9272814b0aac30b82ee81470dec47f401f814624743748e6101ce3cb4927801f05223cac14b8f3f05261c4c794401f803e3c8c05180a5123a48f40658f33089e114479d8f3f0b520442065c1610145029607e814b1e52029410d80a301661ba47308217246a3c9c1158f2d1e7a03ac2ce924f1e6d0296097814b1e52062c05180cb0dd2398402c80a52489052e00f91f6825f028c00f8f23123a064479d86e91cc20f6c7988357077a3cca052c0391e4e072c05180b3014903f6797801f23e9029692f8210803f007c13a81328147007c13a8133014647dc79440a38dd239840518f37249e028c79b80a5018e1ba47308f3d0a9a4892051cf3d01461c5479940a3825e028c4718f34814702941598f2f055a3cac15a8f3f0146499c15c85cf01fa086c11a836f04b103f605282ad1e560ad479f80fd08b60acc79780c70146499c3748e6100b2357c79382c70c06070a097c6e904f2398207ec0a5056a0ab41598f2f051e028c3748e61041a083c07e8f3511c609e207ecf3f08b63cac03d82b90dd239842e780fd07a23cc40978f27050a099c4e2412fa4ce1ba4730805900ae07e413289f106de0d6492440fd8dd208bc73040a580ca028c3748e6104ea03f479b92ab1e6a04bc799822f014904be07e8f3700ca09d423080c900523cf42ce81f4814b03f479b8065014609d40978f3b08c613b40648f2b02963cfc2e780a508c61ba473092330931029679e8f2b24ce180c0528f27046a1fb2097c0fd1e6e028c3748e6107ae3cf40a58f391e7e0a0414b837d08a601f493386e91cc2016400f827525b24b540979211077d04be14b92670dd2398402c83810d22160c554890b1e4d03f679e80fd0b4d043e148825a81fb1674935821881473cb479e810f01463ca4153859d02a5028e3748e61044e3cb40878067025e09d407e8f2701463cac48686d3154a07241048f35010a032415491fc841303f479380a31e563cb4097890d0da62a940e48209021e019c79e8275062a3cbc15480c90fd2165c79f85cf0fd907260e482091e5a043c063846708de0c5479a8f3f1e5e095c1b9935e8147028c79b8f2d1e7a1ba47308813244903f60518f371e5a043c033812f0dd2398413a80fc8413028c79b8f2d021e019c0978f3d0dd2398413a821b047e08e47938f2901fb03f43489271041223e47958f3f08de4e4a07ec6e91cc249649c240a39e5a043c79e86e91cc2332c664861f08c2028c24c85691e720f7407e429d892a028c8ec427987a23cc2087c5fb1e663cf430f810f03871ba473083d7093215a479c4173854a4952087cf33025e3cf43748e61018e0a740b981c3021e490a0e1c1c305be0d5c79b86e91cc20f44798842f0922149c1d441c3825e0a740638f3d0dd23984176861f248505ce0978f33053a031c79e86e91cc2332c0b981c305da186c34d822d03ee3c9a0e1c6e91cc247cc13f925082e73ccc3748e61248604bc14e8449018e030405d8f3d04ea052c30f854508be3cfc1768f3b1e6a099430f81c31e5209e479381731e56173c3c241c386fa0b141df8703154a201c0e981c2858b136490a427984ca332c47c81c50da62a942e582570d6609e4795429d818e030405d8f3d0dd2398413a821b047e08e47938f29053a3cfc47c86db0e120f5479b854508be3cec79a878f242a27ba14ec6e9058a3982097c6e91cc204bc794829d1e66161c79f82c58296490a14ec583053a23f479b429d8dd239842c183db21fa3cc2140c191027a3c8a097c5831e7a08e4140812f1e6d0a062c185a7054e054a12dc2670589087607a883b2321054e79e823924d6496a080c0e90201052e79e8475123a040479c86e91cc20f741eb8f311e6604361c281528203184c23285ee81fb043479840a3892a14a424c405d81d6499200fc0fd1e66052c792801f08b2114c2268f3b1e6a3cdc28991c0803f03f479980a31e76017400f80250501017612d81011e5203f4799805d1e460a7416e8f3f0b0e0c6c79782a9055e3cb47959209043a243479b86db0e1227bc1bc8f3523763cc216ec1011e52017416e8f22853b0404794805d1e460a7479f82dd856e492a14ec14b1e4a028c79d85131e6a140c12d81011e5203f4799805d1e46161c18d8a9f1e5e173c1578f2a84b703f4799805d1e46135479c80a31e76007c012825b05030a04906425b818e066a080c101055a3cac03d829d054e3cb4933805d1e46016c1598f2f031e1abc12a82b51e7e031c0518f3b02963c9407e8f3304b6135479c85610a9e478c79a85030f2d096e08082a71e5a499c02e8f2305663cbc0c782ad1e5601ec12d410182023984015885b0421040607e8f3307aa028c79d801f004a0a0479b40a38056040479480a30566084416e926724750b760a58f2501460e0c795807b00ba3c8c0c880fd1e66136412dc29d01da233a0c5c07b1011062622c89c282c3113448e414b80ba3c8c91e814b0566028a0a5c14b005608620a5c02b01460acc108825b1e5a052c05182b303160174791818900f203f4799805b053a48fc79f816110b6116c11a8e610ed23c9c348890a84b700ac92e8806831703f402e802b24ce165479681610472201a051c0a31e5d05867da8d590b5a191c08341058206) (ReplayFast.packedGroup 6 0x138c38091ef08da15d41da81d911ea19643c884c106462b2a260d1a708130d6c99043ad86b619e20ecc1d90c96422c71383951eae0c8c5648341129d0766191854a82b31c043bf8fab23de02d4236812305f607642ba801909b60ed427184fd0af20bd40ac83ad098210242e88bfa881311e47e584090a6e0e7c62644c198a2303463d85371e010566380877f23de02d4236812305f607642ba84db076a138c27d84fd0af2192c29684c1099616842e68159190917367d5870123de11b43bf82f5076a019c2e880bb10f916861ca847f07c21c2c38687550e9a155c29b85a118a115e627e8575170a0cf459144db89fa13ec62c8c731892128c63684fb09fa0bd432585710dfe1d642bc884f072a30142608d3288f70c8c58641c98a82136a091c12309f613f403391ef0176045423d88cf0392138c33d82f5076a128c2a084db0e661ce439e938d0f5a19d42e691a08393138c33d864b0392310c7138395073e34cc5fa41c9a3de11b406383c71f561dfc38084e30a72192c3788fcb039210dc0ac8bf7151e42dc6a088b90b7628220acc6450ca205620e4cbf91a660724625467b8cf6311429c86da8cf70ed425185410cf5233e27183b5119e314463984a30a6e136c39a874b0d99233e38091ef08da15d405d877f09c60bd41da806710fa128c4678c1d09b61ccc6bc8c6c919f019c380877f23de02ec236887d018e3eac27182f5076a098c2e8487d8aea192c62488e3055a45d45bc833d162d11ee38091ef08da15d406380bb1f560bd432583b500ce21f469982ad072a45d413188cf1ad611ec47fcbc306862c5a23dc4e3094617445c58c1d17b231b41a9857108f5233e87584e3119e389c1938bba919f138c1de85d1894614dc26d87330e7a4e348d185cd0ba2444a43ec70123de11b42ba877f09c60ed4467887d09c614e46ff48f5894614dc33dc4db0e7219ea43ec8e3094614dc43e8c0d1b12316a471d0f117f630747dc487d8a6e128c43e84db174a1ce43d6867906a62d7a467c70123de11b42ba84e3076a233c6398c49183a21f460248cf919e0c9c5ea48cf919e0c9c5dc48cf89c60bd41da84a3119e150426d8733271a15c460148cf89c60ed4467487d894621f2467c4a30a8221f67cb8b80841314dc23c82088247019c8f780bb022a1c04236857509fa13ec271887d18b215d43258c5518a6389c1ca8d33024522e68c585cf04c6444243ec70123de11b427e8fab10fa22e42718dfe917315d445c8c65018e01ac1318b8506b645442e790f6917301ac5c2835b22c121f68f7870108da15d405a877f09fa13ec1da88b9183a138c46788e3024621f2471c53b08f22fca467c4e30cb21e6438683e1024637ec29d839f17e5048e5fe8c52822b04540918030917315d427e84fb09c6192c2608d33072a30f443e853b1882389c61d487d98a630747138c54898314b42608123023e10fc68f843c8d5f03a4357472f89ce1cba184c3ff0611216e0678952832303ac0c847d38bbe1f4a227c2a7089d066e236819a907709948f840a581d6029241ac52d21891a16926868490270b7c425480988d633b23f6c5dd234915d6290857487f305f41fc47e980ee22e20cec19d24a51e9631c86410bee16cc237866523f62614007479d81be306a0e7c061039d0b3e2ee82ce8f2f19546bf43fd8a460ff2161c2c3200d1e3e1c2838f09950b0e18c90b284db1c0469f844281b7036c161418fa10e09b202dc05b031e4c9a3b4c19f11a1096612c8ef307ae0f4c1e78ef084b309643b483dd07b23bf23b4d16507be3bb212cc25922cd1c4e15982168afb0e8c279857c8a97152c99d8ae68dc714ec65f40338bba00ca341c3b90ade080c2c6454b8a962cf43718b3f0d062ca4589853b0de11b8e5898683165214ec2a586e28e130e8464f46e9877214ec64f454b8a96350c58986e90d062ca41a78740839b07344d247038bd2168a371c6e316791ba634184eb16511b8e3418b2908fe1b8c3d68ed3166e17ec27e8b310be22c12371c68310fa2ca236dc4f71bfd191e3238d808db311c42fe46b98ade418a357c46501951a0e0df89588c8f37142bc45fb8caa486212cc25922f5152e52f833f15a511661d483af00a247921dfcd1b063e0c8c5f64207840e320c2f68c84840f179c2f48c808323119493a400d819a00d403686910d72152c03b80590322116469184d9248a003410383be8b4f4d1c4cb45a39732181a2d0c39510ae31322cac2450a9f0acc10c454da1fe47e22a2c56f1729144e17c938c8a07184433844ed8b32211207bc0f7126a0cec49940f7868a03da22bc0672309058e0b1816903421452051c4570145104677884111ddd11de63f901288ab115423b8a0a89ab002c8f74477873a2aaa22ac3a115550bce17992ed10ad113e11b821287e711541f94425a31a45dc1ed8f18880b1774439404d809a38aa1fcc0db07ef013404b43bd9ba23dda1d3c53911e90e0623f847917fd0dee6938b0c86f33184113821f1d510d66017826086af10d430c40178056005c0fc433588fa181a16ec52d1f290b1e2ed91ac858b177416f8628855b0e9c69942a980a601240a442818bbe0a3213cc08500ca0ad471c427588be10949c44267a0f6315a12dcf171e3619cc77342599de60f6c77f42478ade091a104c3ed08ee2e020fac2990db107261ca8e268387)))) (q (q (ReplayFast.packedGroup 6 0x3c615784da81db015c07681f91a8603c40d6815081db0b8c6cf81bb22e21e1c0d18148813b0c3c17e87bf00ae115c0b486490c7e191432582ff013a046407641518daa217a08cc21d01ff0d0419f894481db015c0ee81f901da3004506898702a203fc07885cb181e11fc83540f181b6084a076c47901da26ac62e8a4102a203c407fc79d041503c683283ed18f503b623c83950b02107c3aa877b0682021c132892f0416084c2e589b520d63f34078860c813b0d044d34089837e120431f922b0c96049418780ed01fe132c5708d330a42046410e81f1013a05c45c88b5f12e62de45c28a79073e11e429b80891f0e47047c54171824a0c3c08c848101fe03b40b881dd0c96049469984c909c6132c290818d05fa06cc4208b57041242c20d9c479036506365be8b5908f20632104c6590f261cf4324864b11ea468c1da83e907250466240864b024a03fc26585210992138c69980ed0c7e48ac18781dd023211d40d98b9116be2de45c2839f04122e6a0d9c18d16fa1e545b8418d836606345ab41b38f2a2d640c6c39f0b150466240864b024a03fc57082fd099614840b48d3301da18fc915830f03ba063409284c909c634cc08c832913d9046608c839f065227920c6cb9116be25cc23c839f083e41740b78fc0822b045447390af1e050456789917307a245fa07fc0ed024a05c4240863f24560c3c0ee82fd0c92191432580e105fe19441ca805708ae03fc132821d022a008c41a818d172227d45af8479083e160404387550ef6082c1098b9d0b96344c7e6860d1e26088c078893303664122109c2df0bba0b1421b82891ebe171a105c49123860b7c6a185dd05121abc2d38d4b0b8d06360768125061e03fc10e839503ba13dc08cc3290b1627b208ac0310232219207fc0ff0229046619487d4822b06d4083ca71069a25aa07fc125061e015c1ca80ed02e2120431f922b03ba0bf432580e101fe29e44328031106a06d45af897308f2022420f40ff824a03fc18741058be6032a07fc39503ba13dc2c540ed824a120431f922b061e07743258b8b01da0e545c380ff0b1629bc27184b1069a25a207fc125090218fc91580ff171503b624081250c7e48ac5c580ed01ff087488640ed824a12043258ae112d20d3453740e185f61202053c0e1028e43442664041a2c6454c2e790f8801303fc1198119046e0104380877f001219ac336843d014e011a004d1ef08da11242d48119046e1c04083877f00c201bc105804100fe00c42d580ff04260414209811502da0024172865d0a01002601880ed0fa20f0c7ed9177226641bc8c691952326462406b82970a0a06342078008882706dc0f492f50a52197a08ac23303d24bd42ef80a7a68e0a1a020d1ef0232082c106823700de03fc109823300c202ec230846708da0744083843f01da05040a387d10786010408286530cd6230c1468fdb102a34346bb8305022901060a3814108da119c23080a700810f0e2548982814f051c3e8814108c2119c21f80c51fb606fc0db851906ce0c3c0538e33096a104c2d040a7a0c23f140538f7d0cea063a053c16f078644fa020c04120be435c8918fc31f12423418280f080833e84837918d1f9e05bc020869f0d6a27fc053909093ff01148c9499996020e7457942e58ca2056425482e4920b3f1c6e58b18918719b42b54119a3de031c05a8904822b3d6c52a904f14a5041e94c800e81ff012c1c2810721fa0ebc60991ef026e04fc062813301fe230c263866905c9041e87e85430096304c1c28061075e234c05d80c7016a031423380f5041600c408a84a902320b94083931d001d0466254811502b204646a98369133127be8bb9183079a4632241cbcd17ae14dc5e0408f811e120a119c2330dfd278e148829722091c9603b807d1ea5028e9da80a2811f1c9404749c58952132a0c4c0790311270e4e18bc3065227e24e1c327064a28924c1c115099126062518ba8895f3fc47ff85cf1fed12b625784ad0061102e1a383410816278a4bcc97914820c945f0497986520c9c4ff491f923e0c941948980923f24bc193891e81e3033c01ec03d01e125c680d90311e9a3f5c7d39037008a40aa279c667268e0a2223bcc7f08ee3d1c20a902687c713a42798a1a844315bc39687590e1a1d8c2bf83e3044216324adc341067a257210ec1ef061d084e11d92030b3a00bc10e80b304251076041841c92b3067c0a7495397de0e84603493586ea06ec065493381ea02cc108491d86324032485c33d1265238e81a85478632439228fc34d14d1146628f85470a31233e01e80cf04d603c6078816f1579040e0a78103017a148c184917483670c3c18581ef07de02c40d9814e917303ac24c487d80f601dc7b648318746388c5ca47c18c7e19242d7474d89ce481c26b83e08e67110495792e48dff03841f746f1802a25e236dd12d13050d9615b8364825b00b400d812c8cf7015c5154675a25e0f0c0a8835523650f0e1ad83c28ba303345ba45cd84724d1c14245a190622be22bcc55b243e1f022bacb33064631f226dc63f0c6e1914325926e89830c8c599447b92b60cf41a5897083b703fc0d141d98c9218fc322864b03b64d1c4d285ae82c7058c28d4103820605a20acc4e309f61c048f7846d0aea048c17d815903b211ec1da86590f221cc40e483231631072625181c883b3) (ReplayFast.packedGroup 6 0x2f41a882df0436004c01081f886bf02f41a882df04360194030801300420d7c75b821f03f23a921afc21b00ca004c010822d044e07e483b435182e212ec194821b018202bc0328499122a11fc1a882270b9643821a8c329122a05c425d847f043602bc060849900c2172c78942c38586019403090a5044e3b52172c21b00ca01841af899705ca0d442e5435f8436154c032806100260084209869b0b6a0d7c1bc441386520c8441b43c38d0247821c0c1290a1a192c26343518aa6004c0108351041207e21b3d03d213e3d7485290a3008a42a21afc27f03f10d46009802103f50b961c0822718bd0b0e0328061045e104a15dc0bd00ca01840098021132e32cc1bc421384a21db2105c3db1d05073e1d0856f0c8d05c60df80bc8233024c14040bf8252463c57040bd82320c9c08c81cf057602fc05e83250fe60d7c43283510426082c1ea817105860ee446442c380ca018c48385bb05ca0b0a15dc2bb036e046419381cf02320d1c3e642bb8576018c0308cce857705940db8d44839f046405f80bd039e0d9c15d85b90b7e0d541098325194e1f9215dc0bf017a0d9c08c83550426073c15d8325041616f41ea87ef0786178c2d1421380ce019403182128787019403187eb0bce324a15dc0bf017a0d9c08c8355039e030403380650bfe0aec480882b097e0ee446342bb8b8a04641aa831f00ca018c03083c3105e107c12281ef101e0aec7fa83192139107e2e28119047e44941a387c6878701942f48c911055084e25f90028417019403180611d5e0c6473f41cf817e02f40e74119817e02f408c81cf86ce073c0b841198232082c6fb881e8233084c2de88790232220c06080bf017a019c032806306ce17fc43685e9077212fc64b42138416207c19087d88417046444180c1017e02bc033806500c6018410987d905e2082c1e18329110e13fc43684bb09320dfc23f914d0827088c75b43c38416084c05f8119015e0bc43ec806700ca089c11790a107aa0b94852420b8426082a1c0c06118be087c199c2231d41082e10581190b960c362fd85c48427084c0f78801067e20f2172c0c1015e17ba109c83d224a0d043dd420b823202fc057806500c21f6417889968413177434d41cf80ca018c0c6c317062a3fb20b8c06500c6048e48e90b8823302fc05e806700c601840918879107a0d7c1ad8119201a39fc801882b0c260f548034119824621e405e80bf06be019c0328119097d048e091806700ca018419487d90b76092412585b103ba185c43b887f0eee138c83f4123817e02f4033806500c6221c43681230caa0d9c43c83b902b312fc80183151fc5048e4438bcb195d04661dc886c81ff036c0df816481b71944240830f0112027406d821d0c96191431f864905fa138c27d84fd023242c40e78159036a12ec07f80bf017a048c5c6817082471964032860302462c7c1868798824701942e0824b0572048c0b8c3410f95048e32c87990d1a352208cc21d036a027427e808901fe0c3c10e84810c9620d40da809d09c602240ee8119067e0d0449b839f127d046619f83410b1624fa070c0e10902192c092830f02320414265411981c21204044863f245614bc19f8341128a0ca448c410580ae02aa076d03f06323f42070c0db090218fc91582fd0c960384092830f03e60874018883501da1e3c29781191a86172c0824119861e49dc0dd8e3501e20362082c12509020bf406d80e1061e07cc01880ed0f1e14bc2908169071a115c3258835043a02748e980891a860dd42488549268a201c13e813d12e20414199831921350416824831b20b103b6240864b024a0bf406d830f043a022431f922b0c92191432880ed020a357c0b89345014206d408c819502460ccc74d82272091054610391628247426c1138ecc8233049418786510902192c322863f0c9248ac04e80db043a03b408c88e905fa03840f98031106a05c413f810523a607742718873024605420b8c6510902192c322863f0c9248ac04e80db024a0c3c10e80ed023204146af82fd01c207cc27191d3011206ec0da86ff132e0dd43258031106a38d437f88e90ca204143258031106a077407880d9138a0e543df8163092215241048151840e054208cc119024a087432884810c96191431f86492456036c0768171031908261048a311416289c50e84790f2908262c0875b0682331c3a789270db614dc491418d8ca204146a185f682a329345238a41141a15bc16941238cb21e6c3a78123143628dc5188f9b1465048e6ff855b0a720e0208cc2cd056e0dd2082c6490c7e191432585b320963562076c5cb0b8e350c0dd81051a95036e04e84810c7e48ac32486450c9603843288029017232243d8812303ae1ee45b685cb0b650276092830f1fd202740568c8916b60fbc0a4409d824a0c3c240864b0992015c22b84c70a5a19bc25882fd0d86474c044863f24560384328809d01da124408c8151043a036a0a8c49100ae02ac0c680570156076c0a482330482238c19f84ef15410466187863f05fa19bc02b845701da124432480db023206340a881b3846a1f820a8c5ad0a9e131409d8150831b0dd411f823d0eed0466324863f023208fc6ab85b30bed046608c926306e905c60d6836882a313dc4714119818e0aac49a40db8cde015c0fc85cb01b60dd4050877681b703c41b980db0511)) (q (ReplayFast.packedGroup 6 0x136c143418b95ba2b640c58ada838711fc0e1478386760d14533476994f60cfc5a1472586762d9a361d07f0ae2389c0ee839500cd046e325811a83b318dc0ec45b5867e16d21c0c52f07010c2629183088d5b01e4392462b81a624f22ecc62b0f65019e03385d90301197e32f84b101b61b0a32fc4b1036a12c406d865f0d12147c72c81068cbf12c43268c89005615dc06d865703de08748ee82d7037e1e1c32f864b0a020ea42e687828a3f1ab41a0851e8d5b258c19f89388d131a241a6833f12dd1a2653a83411285197e16b91dd03de194c32f876889631ab4271868901ee13e432584b1202a0d1454b468983de415c2f584f5102112d65bd84b50d111ab635680f70f3a449436d84c48d5b07bc82b85eb0f1e204472c86ac8f3f1e7c53e833f16891e7e1a2833b14d109c62b882708d132dec5a34271893e1a24138479d8f3a2a1c19f8b508f3b0d1419d8a748f2b29f41a689748f1f1e3c5a8834112fd1e3e1a3833b12dd1e1e10e81ef05ae1a049a3878382820912106c20d0596091216cc5df01220b623b8c06702320b2c13145cd8b7617342ce823b07263f4c12c476d8c9218fc32583931a9a16da2d8c9a50b611da612681d903d21f5a3aec64523b9162e2dd858a82c3058405f46db83ba41fa361c6571e890ab6092918f23a5046e17d811b055a0b9235ac981174d00ae172802a8d5f0fec7ea4107820e0cfc1a0893e8d5b1ab44b58347169914362868ad5067e298232fc5df0cbd1ab619d834112f501962f38e8a80570cdc01580648ceb2a6c19f8b688cbf194c0f782d723ba0764143464d83e226ba314c62912620cfc4a344bf9bf612fa2f7c95f14d5132e2ee84cb1025169e19f8aac8937126c1a2833b14e513162d384c4899313242f7897a8c8f191c4a0834114e5191e1a6833f12d918ae1918dda8bf30b8c126824b0bf20acc1ba419f92b2067c07dc0fb0615049e19f8b4a80c3049c0f881eb00c1049e8fc830f024e0b92030c2e500c20c2a054c0a9107641f45284629869a0d0452745ff9be607bc16d880a8a43132c14345198a3214820d0c1a10aa117be1a68a828bab175419d834514ed1756544833f16a516d61a68349128d16ae4f883411255169e19d834514e1162e6cf8361037e06b41b480c70bea119a2a9cab3067e2e3a294c375035a0592290ca5d067e2b4228cc349067a29ca286c349067a29da1f1c3e31fdd125e074849689df22647db44cd93fa0d0c4eb4365833e0d92265ce3505110b1647482c506c6350a243c48f090e0322264c34524451316541833f1699126e542833f169d03de07b849b06820d3453244bf9ea2314a25dc0b1208912d61a38964895b1454336864c89530d14537412b8cd618a208dc12b0235129e2a881a10a35045e14381170511126e1a380f68237046c0184481868e0d2c571446785c61ab431385db10bd115e2ed8cf0883f0ea41c9441d8a52218a08bc04f03f5038602b811681b7049406d80e0882b1d4c3ae85d4882717ac18581f303da192c41a8336882302cc8e8440f85560bb2009c013112a103c20a8e6c8137037404d4011802210721bfc0110959038600880e086c70044357435f80221da21a8c0110f7d0176008805c81970044065433780221dc219ac0111b9d0b9e0088f7085cb00448ba42c38022434a15dc0110c550a7600888d08417004419b417180220d8a0b2c01105cd056e008879e819300440644031802200c208bc011095103066aa809b01ba189205ec22f1d6102be2ef86b2813f050c10e409d869e0eea033c5df01260a2a032c01121bd018e3c1833480c30044093811680271044734401182e200440b2801300471534010c143061d004e0b88165002205c41bf85350976193c04e84fd013e008c03180af0026197431e88b711e6019c291815b20d9004e4528011017a019403080130042334c2df88bd03f21f7c1d082df0fc502be3018011017a335c48882e31fb1018e25d80c1015e231c24c847f122e0c64669806282df0f4486040238022027404f84fd114a05c425d864f0aa6030405780650046004c0108d7118c607e41d788bd0b720a7403183a1118e0c6423f90c0813f05c42538010813b00440b8837f097614ec05e80110bf622fc04e88a51fd2042490c863d02e20dfc45b8535013e077445e856f1062223c2918067096637d204fc0bd0022138c0b884bb06fe059404e853b199a2292044c3a11919004605e81bf002202242a988ad013e43b2044c4bb002211d404488fb116203fe2788d20811312ec23a84f70936156a033c5530182008c28a8cc30d3500460b8801080c7019c03180611a2e3a04105901e80230aec0b78011017a06d40b2808901fe0d043d740ff81fe02f215dc16f024a05920b7c06700c205bc0a1806100c605c4280814882df334c12c401180ce0184194817109760b94008816f058611e4450852d19a6140412c416f86520b943368171097611d487688f30a5a236445884a109e2156c3a48729170623ea008c21b06a2004430f82ba80230b940b884bb0652019c032835f08f222842968011044e33a2008c17109760ca4172835f08f2228429688b109e214c43e6866f0a4619b447b80bd06a20b7c008806500c2104c75c8e911cca05bc0a18e72882705c425d832905ca0d7c23c88a10a5a22c42788061043e104c2808ea68827) (q (ReplayFast.packedGroup 6 0xc1ae83db01aa0b0484f400380060c647fc435da14a34f47d740d98c8e04c427d80d904460d7476e85cf1d810366264847f14620e8450740458caa48640a1830b0c8a1d741ba81bb0c96192403581bf09520dac17f80d9015e01142cb80cb0de60214391801305ca224c23f889e808b194c17f8d4b0e02146c3f3804507f608bc113836712ad0116323813109f6115433b822306ba255c74980451db11d761d48863087203623a6d23501561ec400d806b01961e5a37cc1030b8906267388e8f1d3a3c547828f1f01a206222caceeb1d1e0c6c75f401f8b2a007c29fc53f044e05be0b783db07aa42f20b7c16f2191007e01b8035003d165637c874d0b2a0c5418c83cd20051d3674383171dc91c8e7348e6f079a39aa37cce651d6e034434e46f387f608bc11391210db70f6c84f46c79d963c6c2e78f088d3b39ec7488eb303123aea33bce650446399a098c1311d69154e125854f06e915066b888fd037e19342a984911b7a486405d845f0c7a18e431d802b0a820e4a081c1bf0205191e7618ef90b9e3bba2cace81062e3b7a29fc3310dee1a5c03685d101aa3e441e88f868a230f6c1e8901e880316541ba43fb8d8e1a5c37b83308737015402b830e85cb3b5474c8ec9119e39e2081c10304360dac17f83310dea1bdc37c86eb0d2e1f0c3268d7107e60b9490c854d191218f431d823f00560dd40d6839b04b21b541e4439b9b7a23f422f83928537091c14d85d100da0bd601d8f8885cb027c2a983fb0bc2191c32681bb013e02546b8821b06d6194c17f8375035a050c09e86850ce20c2c36385330f62495c0cf864b0c920bec172854f0a4e1fa417a87010a2210041cd80c901a20a3c29f42f585ea14722a9c1bb0c8e12a693684a906e90fee32681bb013e025410d843f010a1c0401583ff07f615242a98647847e00822a9c36b05fe0dd40d68143027a0aec07d87230d8e1fa414782b30736149c068853f8a7e3b4474a8ec5119e39d229fc3cd089a3a044628ef48a4f398c18c8e6487370e6c890885b1cdd040e6b890fd0752086c1b582ff0c9a06ec3c38331012a0ebc37986f50dee0e1c9da86eb0d2e1f0c08184e32432153431c823f048217dc1ba92010a82149c1eb83df0ba23e42293c4fb07a639ac768885b1d8913ee78a8f070b9e3b22274c6770cb9040e08183f38482058e0a3854c820719340dd83a90f0e02546b8821b06d6058c3348523085e040c90c854d0c7e08fc11a85f70616091c09a85d11e960c647b141038c9a0ebc329865b02060e2a0b1c64d075e0e1c1bb81bb075210340b1843123aa1acc36e869d0a7e0fcc362416383760ea43c3864d012a35c487e821b06d6058c2a6823f0bee099e12385d11f3e0f547c942479e1e3b5c2c28f1a82c719341d7838703760ea43c380950886199c1c4802d0ca6196c1c581630207040c010421388fe149a081c64d075e00a41d48103070e1e1c6b890fd072a07741838549042613a413384fb0aa5084e32385e50426191c23f8247020d1b1e14d86c38ba21d4400f46c1912e33f22d1c6c70d7e0f3436043a58bce168a08dc3a502351ad68ca91330c0a46320d3d07b034d1a6e32483928acb159434d45d38e8a1c9a2d3c3a11c462162128c25115391506218842f0d6514263048d4f0ef630846958c4284cf309c2848c6a834f311c2a08266825f069c36a812e8a4f40ec306421386160c3c325864903ba14741c98395042614242d38b868a133c2c4c68c3884272a64610821316c513ee42b87530e7613ec61f905a89f730645b48509183d13a64d4899b1e1a2642264ca17147e3c3451144b5903230ba258c0db037e12ae25584f109ce3112255cc17184912a636a8498883331c462786a11865104e23f8c45184a31a4205c3a120a636020ebc1011b7a031c23081d70b6d0bd6088839285c30e743a642db8eaa1dac42b90230ba50b3e1708097059d0a2e092841280cf0c9c033828b065212c4500428b80ce43aa0a7c08300fe0a2a07dc14f01f509c62b985ed20c5062e205891e824f049c19d84a880cf0c9c03341618eba062a053c527014e09c2033c65702c2019c25889788317194c2ee821d03de0b6c8ee82c702420a34170809680cf062c0b080670cae106417a87930cb213a425889c288330ca420c42f585ea127c25a4419896227da17ac5710eaa4e345b082f508310ab66ee86b483170584156818a84e313ec6a98149095606bc099418b80ce058419486c3233e19643c987550db6062c26488590f29062e8cf86590f261d54138872903151b6e32b897910b227da361c161233e019c07b81250cae08742f586db12f109c65dd8859174d062e10e8109106620420b0c0670646252208fc47f0ab5019e0db806681530d6c6be40678652019c32b83bd096227f2033c067200a19643c9876b0eaa047c0b087b316c21b0c0ee91250151047e03390050cb21e4c0c5811f1775062e32b806706521e7c80286590f261ca43c8832310f604243d9827103151e7e71989f7023a08743cf4127824e2a020b0c729021204741918adb10f62b7208fcba11dc62e9a033d19f00cd046e08d830a80cf19643c9876b0eaa047c32b87b30ae241fc42b816103ba0e5405480671ade16823d9c657098a374c10e897882c305841e247af85ca47e23c7c47915ed136e40682e701f90b862ee80b305c2) (ReplayFast.packedGroup 6 0x34c117816385921bb41984097a13e0f448504013800616e400281430156006c1e3804f020a46c469d8173002e0dac17f861b0c2a187c93b8529027a0654009402b86320c548008e7f044e1152009c65700e6011400f908308d20ff40158647002616542f68952808b0a64150829f21f500ae29f803500760a6a002c00305be2db40f681f30bba350c0dd8143066e0c2c32586450c9203c446b84cb0eba0a2421a842b086e26b41c940038006326c0028003008a025c0a281ef0056059a0a2c6ff1935025e001809701f7090464d40978006326c37f8002808b058c1f98144800701140018005012e05bc8fc824d04920bec16882190cbe03ea0b7c005000607bc3444097808a1f0a039c16f012d0116039830f000a050c2a6804501f726cc1a08b9a80e701140ee8005033601cc001821b06d60bfc002804506621bdc34b86f50dd608fc0df84ab03de07c40ee8541243217ec0dd83750c7e17dc04a834f0616091c08485d10832104c7cf40738006086c1b582ff008a0cc437a86eb047e06fc0f7823503e214042a08d7103760dd404a81ad028604f490083fb033e149c17280d10bee01ac1b4812f07920a3c34e81890b0a0c6473e4021a3b60522001c00305fe008403991f9061e0bec2e582a880e7000c01085cb01f50086186866280070084001839b00e605a685f83ae82cf26cc1a68abe80e701cc00183a902ce14040d5841c82cf13a4039c003073607740028653145617142e583a9075e19542bb84ff081a00bc016837707120e1c0fc82650fa605a40398645015e05cc0eb84391c1226943ae8001059a49dc36c85fd027a11241fa82550d461f740d38c3d0a0a104c7aa8789095101ce1d7838709fe1954039816721061dd461e86dc8007000c32b8d148007077400280030337314461a840b18f5000e27480450006172c2e2865502e613fc00b86530376050c0ca830b0c961914324874d03ae0dd4207819a8007000c322856c854f111c9c440038b9617140b9800509fe19542c181f303da099417f836b03ba138c32982a7076a1c042c9859705820c2c32582fd03ae0d9c1ba81a301e2067c09781ad000214741b4828f000612a42098c4f18f230cc0d3870889533c4474c845d8a0a30f21b3c30b05fa192c27f8653032a066a160c653060e044c1ae42a78caa050c185864905fa16dc06c8375059a17f43b681d082e7355c91a83748093430c1e890ca800b00140b982a7193600ae32b8049046606fc7ed850121ca1bfc644802b005a0b0418a915c858343940d18319206905ce002817323f20bec15382c10cbe093412482d104310b0617f80050cae05cc18791f905f60a9c154c36b037e050c09a8fdb206a3c6484982a9226633fc18c910f03a64392154c373100e457418d90e4854f0114002429b9ed63e142e78f8c82e7001432b8045035a06fc7ed850101f6197c0f881eb191200ac0168133206a0c6418b90e50a9e457207dc1bf0a023f6c78c81ad02e603ec00b81330552099e81a81ff0a8d03ee89980d3045e06fc0d6836b04ca07b407d90e505260b0437592bd0ea23f3c18c8135206903ee91a81d3042203ec06382b5227236f435a89f282e706fc2808fdb03760dcc8ae817305da0a9c18a90e482e714040d5865303e609fc1338671075e0ea421783850eed011632b85c10cbe172a002c173061e05040b98045061e048408491f905f600140d681bb037e050c7ed829b049a092464482d127ba0cdc10c83c10952356214dd0931e3208b414d4173837e0dac17f817304360cc437b86970dea1bac02281ef03e200147ed8501037602541b380a1236211721b3c5011fb6086c1b344a983221dda22ecfa1221e216c89943679e3217447d04173800a01140d681bb0dfe06fc7ed85011e3205cc899822f143228947868a4082e70dcc0b9915d221e03ec837913913462de47868b90853728642d38a4084cf3f6c28091771e320f6c8c68897020f118445c400586ce0014644864d00560c3c08491f90c92192c02285c1020e06fc7ed8501028209149a3826708ba26e47ad42678f0e0ea42e64107800a01141b3830f02120b5c0df8fdb020e147a002c04506ce17040f7824103e208fc10d836b0ca60bfc0df83311fb6140437a86f70da21bac34b8005035a06ec04a829b14560ebc016838902660524183859104cd0a6e14d859704b100160228367037e14041208fdb0da217040f88653092213bc6de80bb08c2117c0158577036618f41c9842f0009041e2d3810688bb2a742d38ab486cf01142e5435d8b36002c0e884d48207166c00540458206058c02287c282c71bfc0b140e7845e08b41139070812f025c75b40d980d62612022c0230df2195490c81dd0206194c0df804501b206b40a180e7027a0c2c07d864b0c8a192417e82fb1aae075c0cd859708ba07cc15582b90caa486427185fd0bc6192c235847103a214743b6839506ce0d7423f850886cf069c3ee435d8c1640a4284419ba65219542db87010cf6066c21f851d0a6619c413f85e081b30dcc02240979d620f3475940458df2195490c810306ea050c18580f10caa48640a1830b0c8a194c1ba81bb0c921d343ae806b03e6099491a819f037e12a409e81ad09c6160c1b582ff008a01fc04b820b13ba032c147842b01b2000e001822f044e1b6c852400386621bd437b86eb0d2e))))) (q (q (q (ReplayFast.packedGroup 6 0x2040cf8161033e087408481ef0bd600041b083a9040a019c0ed804d0b82081c2fb9178809b477417d863f0c8a192c10e81ef0c9a194c17f8583009a071c842404d83ce01340ad41e7828208320e3c26504360b2c7dd82631efa43bc01f81c703ce1b2436592710d2624342e890ad0a863b7a026c1e9009a040c0154081833e477413380010c9a0bec04081ef0bd608740848361040a019c14d41518b82054214dc5011fb6152460e915a85331adc3bd4205a3da44bc0fc8205074219fc25e4267833e07bc2f591dd05f6087400083610c9a019c167912f0752124413381db83ae076c6164267a276050c006425b89fe267a124c4b51865091e03381a6840b44bc27a81f986aa44720f5c57723f61aba040c0810612009419b41db873a0e8460541d7873e0e845f841a797220cfc55a416f82de2a720cfc00101ed066e1198706832b0f3489f4189a29e43d42e7915e82df0cfc5b5416980ce44ba0b3d0ff06150596773816387a2451a040c3090a460204018415f95820cfc5ce415ba4de0a1208dc11b074236cc612413198ea31cc1798c6c825f30ac1ce8c08823731ac1d08c26822b19a43328667001e342c153410587c628e2081c24d0b3a091200bc3a90229004e00b801281e7031c05a82ec81e3015c0b440e18d82471a015c0e100560f441ed914481c344ec76f83d5226d02ae21280ab07ba0f6478940ab9dee0f7c8b940978ff604a408d406b80a60ea437886e502520e0407084c680ab0e8480e40538a5e14c41d4404586c60dd2000c1b5000100ae77083cd1dc9000606d800080470c64010ce810a221e04741401f9d660f3c7584017802e3adc1ee90c0802f0f7c1ec8eb0801b46646078c371fca31d2001c055075d00060018001001a326c05086ff037e0dd40d68c89002e2704313401786c61b54233400d8002000c00b881d23f20bec006863f0cba0bfc154401780060004006801705c607ac2c58552801b0c2c31f865d0019005e00180010286198c0df813500a600147ed8266800b2db41624001800247fc64d4001800600040df82e30b7616fc28081ad004200148fc82fb080100160018001026a0c1c32681bb03de02546cf82350b7e06fc2808fdb035a0b8c00289c11caa176c1d4801300560c64484902c800b1b441b586530c32008c21783a88003000c3298001000a47e4187864b0c8a18fc0848121002e06fc1ba8fdb0a0206ec69b80f102c6204c04a8f5b139226fc34389bc802f00140018d3b061e04848fc82fb066e192431f80010c2a201c0d6816520220f042e34005800206fc28081ad0042014c0018001000a06fc2808fdb0da2194c1ba81bb002e007c0b489b9026a0c1c0b1836b00460964380843f08aa405c18c90c280471b443018653004623f4081877e80470124011802b86323a22011c205052605bc01a82f4803f0c1c0898053037606b41ba81bf0ca62db40f685dd02ce056c2e380c70be636442bb835d086e066c2db401783960acc8c382630b3207e421b85dd05120d5c265400580020014006c1bf0a0206b40104005826a000400186150c3e355c16f805302d200143808d3b26520ed408481ad037e0dcc0a181651fb611b412d800d087e089c18c8477141a281c26f8a0880273ae4006d0c307b64372002c00305be014c0b480128003008c00185b9000a06fc00684b1002e0dd41a7801f0156006c1e3804f02e60c2c0ed81050c8a192c0cf8d3b240206ec0158073025e01ac0af80cb008a0002015c375033e194c17f861302620004097802b008b16ac11382231cfa3b4476e8ed91d26161c079402b80560004097851d08ba0622015d04320820f44748401f8212014c0a181ff02c6285451086a11469001600684b1000616e400281d6802f000c2dc836b05fe0b7c30d86150c3e4ca455b82d5002e101c04b830b015649dc69d863f020a006c2949219078e04f40ca865700e6011400f908307fa00aa04bc00305be16e402981f902d200bc1e380138c3e050c12c400d800616e432b800d09c648640b986390c7e0c2c0298013026a069c0fc81691a8e26e401783c7012d04c60988618812f138c301836b0ca60bfc12c86130c3204c404b82470526088c19886f50dd60b2418c80d3019e398a123c4e3040a33ec32341318846387a04bc4e30262025c1eb89e30409069e1ba84e3243206ec0d686390ca6069a112c2251d6e0f4c759422587ae0f7c864401389c6486431f830b00a616e416f861f03f205a401783c704b100360018013243205cc31f830b00a6075c0fc81691a8e00bc006416382c6088c1138ed682c73ae411790a6801b486431f830b0b720f1c1128375137206b431e81bf0cae180c1b582ff04b2184c0248135029a04bc035836902be003414786c70446034c0b1404980923ae2112c61f04b107c60f88319062a40220f8c8c12169075e36886531a8606b40dd81a78daa059a006ced71ff644a48988f7b044e00320cdc63b0c7a121c46a841e82cf17745b682df0576032c144852106ae10da009c0030b7206fc32b860306d60bfc002801702e6050c18580ab2362192c082801b009e0f1c0098375035a04f40ca812f06d201ac0af828f056e059a0c4cfb12152411c7b288cf213105be069822500db0b249c0806c82cf025c0b3822306621bd437582c901a6033c2934167863212ba04bc131012e) (ReplayFast.packedGroup 6 0xc9c4dd406380c62d7204bc01500520ebc8e5408b9bde46fc28b40858cae3f6a040c47505b501ce1aa91e680d74d1c2d84061818e0862029c46111d901364d688fd0c41010627e899e804b01040128164808344dc76f83d7227900961ee83cf1dc100761ad83551685003602681b70019005e0638e02801b0134000800d00c2005400b90690cde019c3ff85310a4a46bc042802707560074012814b1ae203ec0204025809a00340308001235e41a429285310cde1ffc00a8067003a02ec0568493075616fc2de80fb0a7a022a00ec91311ba228c47884b71169003600e800d004a47746f981d90bfd0096000804d001a052c00b801d00ce44bc1b08025070a01ac0399162804b00bc130800100ce0d8405f814b225e069c7ed8501227a020487a401d801a005c0008361009a194c2df85bb003a415c03380530a62025c1c38385001e1864012811b00e72e5c039833f1575025e00680530bb60134298802f20ae000400b826100ce00742df85bb06c2194c05f81a7012e027c1d08de70c323f241c691370056126c2c3823b2159027e61a85ed1861025e8a090fb01030e8404f4053809a003482b8001002e00742df85bb06c2194c04b8387070a0ea4029800f078a186412080810237452c8ac83d51dd5025e0338361017e069c0eb91410103126c039c5ed0f39007600085bf02d1003600b804d001a0074040800106c2019c0a88e4709f10036006804d005e025c00084c5002e0034026802f012e01cc00e8385072a020400083610262452c89281dd0482160477587550ef60f5430385d4813f30d41288b6a80e70134006802f012e0004262804d002e00340178097003a0204000836100e604c48a0407381020034026801d017e00bc04b8001074244940ee807316c20922039c7550ef60e8408d86750492070c039408b80020d84045408180020134006802f012e0074040409783de1dc2040d1ed14da47ac2ea82690f39007600b801d009a000403383611ae244bc0358385017e3f6c280915c80d7356427c401d801a0134000801700ce0d842de912f00d600741c28181017e3f6c2808359034e062489e83a1186901ae000804d002e003403385bd225e0d84329806b012e0e1c0078cf11d5610c41ac815f1fb614040c4915508fe31ca035c5bd0aee006c014802f017e01ac1c9837f053501ae2de83ff05350036006806b070a020402680bf000200741c7802f002e027c82b804186c2098489f9163008204bc1d08da8813f000482b809e801b01ac1c2804d017e00041b0849100ce35c47ed85010019020602690570101027e07d852503f247b407d85150baa049c29a85f08103013400b806b003a0e1405f809f000217842488361001e194c3388cbb01f604a41208081026317543ce85e5093504a60bf830e81f747ac19f83450baa049c3ce819f09862d2204fc38500020d842de84911fb61404033800da25e00348aa40738e4a2eba035c04d00020d84035800f00e6194c04f407380d6013403984f8813f014c1d48129043a436a039c64b0d3501ae0268387017e000432980fb20ae12441b085e100e6027c1f484e3197601aa07dc04d20ae12441c380fb009a009412c40fb8bc212440268387017e0fa400083610ca6138c65d806b011703ec0154073a29206548ab406ba3da07e48f583a1067e0d140938507169100961209124802f00041b0804d002e007400780250a6241a40308385017e115c0008067071e0d842fb8d7100d500960268017003a00041b0808b00c2009c0418015004a2d6c3fc90690cde14943ff806700e635c448988dd1146205c5bb88688117005c045846f1ae20f22045c04d002e0e1405f838f003a00041b0806700d744bc0b0829a803b02141c68060802f00041b0804d002e01ac0078457003a35c42fb401d80020d84035800f009a005c298816d0436218c6788067003a17dc44c912f033605bc1ca843b0862057c27c811d224a192c31f864905fa061488a853508e23f54120813108fe43cc88b8f811dca09ac045416f809a13e408e864b0c923efc1c9806080d7005c026806b02de1e8431c8e4282df01340428061005e269400b806b1be600040338387017e0d84329912f09f24494322816f048e071c1d0913e80d70134000808500c2019c1ff802d08d617f42fb82b5034201ac2de865503d501ae0008361225e01ac67841a18a6210b408e818480d719143d283f1048247e200bc04d00d6005c0a5c14b1c85058629291150a3611c40d0407380c2074405c860080d700041b0804d224a005c033912f02c201ac03981e682c300040268161002e019c8978361000213e417d8067224a003c32981c703ce1bc40298503028e092c15a82190be60cd20f3c0bf03b644fa0e3c60f00e6014c338401780020134892905709f20d840b0800f0ca6071c00b85f6838f014c86d4017800202fc00b419b85560bba0b0c04d02c2047420d8161009a13e431f8e430b7a17da0b0c04d224a0214030838708d6066c42f8160833701340428061070e02fc28040738c2609040154017892201cc0cd801680e70d842cc824100560c54039419f8f061da20b0c2590482027a0adc35b06aa2d1a04fc9ef013e45cc1e99168813f0f641e7917e8047008c039404d833e07bc026854d013e067a040ceeb22820f6c8ac404d833e02048ee8645083a)) (q (ReplayFast.packedGroup 6 0x25e21f1c22d06c208bc0b49118845b0f9c1f1822f045a0b3c84043e78bf6359a1f1c3e30bf6085410b8019016603d21f1ced704523a9c167c5fb1abd0b2e16783e705950b3e1f18baa8597283c16783f1175635c41f48a9907020b2c61043f1941e003418f8afe87d30cfc5b142cf98520c8c19482ce871335c41c443e780020c8457f43e3863e0c94167caff001a283a165cc2718460b3c1658a0e859f003416743c5a26a3c841159094878317a42f38a42877711c489343b38ac645b21d5c4a70a91079e1398150839b09040f340079ae20e041dd85f7000d046618f89d081fb046415580fc823304640e687f08737139c0c643999ab62d021abcdbf245d0b9e17385d906ae0034523435785ce0c945f342e780022cec0da834b13610a8e34c91ce80cb019413ac929068227b2032ca31143a13ac5188a1d00ca1d1c8d3840913d9019651f8a31143a09d4151806514790a8e8d48a4084eb28fc5188a1d0a7609d450584eb0edd09d65188a1d0a62177c049826d04ea28448db86d684eb14ec3978a3d0f5a01947458efb147e178c51d87a10c8236aa0a2c00d028906ae0d5835683c306fc70641df86420ca458b41c7944a0c8c4e9418d838e23fa091c18d024506ae1ef83d7228904560fb8d7b01b3078406c81df2206298a06cca4103be2ad2007c01b005e045406c81ab001e22ac1b0919b0002034467a41ab8cca006c016802f23f60b9c2d182750356187c30986850dbe0fc433991c10db9036600d81150cca00b401780d913c2201c1f8800f06ea1aec8fd82e7228608a42d186a51fa613cc0ff40d98036045433286410c7200b401786a901b20e6445582a323f60b9c38285b70d7e168c1e780eb08be12640d586d109fe17221ccc01b022a1aa406c86df005e1aec1118399001e1b141a78361233600043558cf50b9e48c452482650c0a1c0c3c243998dbe1aa433286410c720fa48fd87050b6e161c97540d981b20c541f841158e4203d405a80e5246e04521c9c4dd062e4c821c7c4ff1796198c32a85c48713267c2df81470bf10e062df800486ff0c7c4e943778dde0284312436d8482019a1b4cc1d048212fa1b3d0ad044e3b7a1b1c70111fa43f421e435d8b2e26b2058c0c301620bc213fc27f05d50d5e77083d31dc90d360638d8c866b11cc2db4269873a09a2199c6650a4602ba186c6cd243e2dfa0ebc48103ae25ea184c8911a850c1e29d864285930b246f58ad685e714ec17942ff9d462cd2172c53b08fe0b9217dc0e321a10bd608883b3078e0e3c28a42f39df61de42c442ed8a760b962ab86cf1b5d0b6e173844285ab06d448742d38c9e3aaa168c33d16e50b3627882cc83c7078c20542cf95fe0cf45b1421d8a761b8c2c7821282cb17a40b2877d0c1208a410e42cb8bd20b2c25942cd8742212423f870b1a260f9a165c165045240ba110c3b904423602073c2cb01ce0ccc74f42cb8452087c1168eac85930cec19e8aea858b0e8457642c187420a6a15dc49f09ce3c2a15bc95b15ae0d2c4b942a7854e0aa6531833f15ad0a9e1a4833d14f10a8623f86e2853f127c316429b89e21ba2136c70104da1112133ccdb0ea61d548d3877b0bd2099a07fc47f01fd09a623c901c84cf0db46a8426389fa3ea2130c3a119b5094639080f50096111a124c22d02a107ee013801503f5091e1d0839f173d02062f38399074a02043d34241836a02a207ed1cd00ba353407e418ba0663882068c02f1bc102a632b80a9031617bc054c00101520c8c05bc1bf01a102a6191854b06d641fc05481dd08f6067c6a18773102502a605480b6843b088c42a40b78cb21e6434687930ed641fc2f3897d20ea181c11480b6841b15bc74241ef9caa477a0f5c5bb0009075e240834312a905860b0865703ae062e006818a83af05842f741c78646361a0e1c34b124d0586000832902c20c8c48d8341139505962b787570ec2371c457416182c200340eb416182c213dc0b281bf04360dac0d3c34b040106862b885e705a505960b081bf001a03420b0c16106960cf44b081bf04360dac0b0834b040219643cd874f0f321c343c9871b0eaa06820b0c00d0386058432c879b0e9e00340df81eb16ba343a0b0c6590f361d3c0d3800d037e05940e3816082cb19643cd874f0f321c343c9871b0eaa069c00681bf06d6367c1a787a302ca10144824165801a086c0d08164838f2bc420286cd15dd069e0e381ef034d08161cf895283df06fc0e3821b06d60cf41a582011a0a15f44b041c7837e003432b8ff3038e2c94579865908f21e6c3a7855a838f06fc00681c7158d07ae006847a83d315bc7d241e786463b6a0ecca57069a253a0ebc1a719c5054e8d5815281f715bc07d41b38366172a0e8c665095905960b28200838f070c2be8d0e8387252c1a08ac4834f0d2c19e896a834335d427b8c5b08f20e7c6b785390a76105c54f83e0833f18a42da834b121506562a891b908e21892003c2d7000d054e0a98a58830b0ca419189d682ff0c8c19487ce82df25341a58e3e82c305844a54165869a0d2c52c4161869a0d2c529415f8646034627b90c6811f034404741519a5a17420a5c149032e04ca098c187113504be194908e825302c481c40e181c2184c12c4031822604840184127882a2d8208dcba517d60fb45e740fb8406328c5b240bf801a08546af8d1c813f) (q (ReplayFast.packedGroup 6 0xc845db8adf0d061d7c3aa857f06160e840928ba881170c945e4407d815a02e4178406580fa265c0328ebd0b06358487290ab06d6050c7d98d3d0d2e1bdc181833080cb092c4cb800506a206fc18a82cf00c901f6000824b132e00140df817f030a0d4432c879b0e9e047a03dcad7064227d203cc1df038d01de2ee84270a4101d617f83a11c6500ce019832700ea00040198241064620b203ac03300ea2084194800d0fb501d6191803381b600cc03a87bd068220fa03ac3470066036c3db833b0f7900ce06d8033111201d441c800d064a1fd203ac0db00660c7c444403381b606dc019807510060cec3fe4075867e0d1441f403380f200cc03a86ad00ee01f403d8f6f01163dfc883835e811701f403a80770066022c07e8f9c811700cc03b807d00ea1ab41b28f7f018a06747a381b91f32022c26c8f8f135a01dc03e85a906363d8207ec1b9025101e6062803300ea06e403b807d018e1ab40ce8f471f3237bc7bf807908de06a47c7407980fa01dc0bc407583720314019807902f61fa403b807b19b201d41b28f6903921e8407e41c980f601dc3f4819d1e823dcc201887d03531364045417b86c200cc0dc817a80f303146e181a90b3e0e440dc803300f201dc40d41b9818a15220bdc07700f63dd47b986731ed105e67ce81298ce63e62062c66505a6199429288d7018a078c332852511ae0fea062c885067221d2045c86f06a62132019c08b0bba109c0bc81b90066024c20083ff00f201f42d285390e861eb406283ad107d031619d88432032211a045c09301160e5c200807d00ee0ff438c83b702f5022e0bc80930a4a1004094808b03922272045c525012601e403e807b06720dbc23f9065209a4154157859f01160314885436f81260dbc23e835310850dbe03c807b209a09dc1b7905082531c7409491bc867301e403d886b107e0f2c38c86fb0671100643a81e38676078a1fec3fd07ff21c419d885287fb1cec03c807d0b490fee0bd81c983920e5e442833b10c107261fe885d067622020bdc86b0676210a0bcc17902f6193c0e4867113ba0c3c1cb43919b7e37c491641c980fa01dc03d866503720e4466c81c919c90e4695b81b881b7036c1ff82dd89fe0c420e4cdf105b9036e20084070812232c203840108120fec03e807911b6036c45983910e7e1cd439584e5240a142c1e681c887f7100420384090a72236a06dc401080e102406d83fa881300042048829067a214a204c31109fa102439e874909c61b32204c07900fa0e448d188a6880f100447788cd11760c4403c807d0a1e1cfc39584fd05963604470440187fe100400087b48803193c65d8001072d0ffe00083fb87f620e21fec07d00ee01ec1db86310bad0fee19e886687ef2c0c0068a1287e7176c99142ff9ba60bfa0ebcdb90152075a1f4c7f702550a0e5538241154505ae141816a85030ea41d7805105010f9610190e886030d2c49141ab862a06aa024c30107c9007e024801f07ba0f5c85e4061878e0f24017806082a70dd40df834f0f92054a188c3112431041608281bf00cd057e00689c2820b04140af41d983b20d241a5893a820b003408280db2339041632b800d065204121f3c2d715610f8e1d080bc87830f0411182271cf90f0673d822f1fbd02f605e8ecf044e427a05ec22301790ece2ee85bf1c310e0617382410bb10a8627582a086af00bc7de42cf859e35421a8c35113be0d5c1a5892c86af0d444ef81b51b4d0d460008a03067627ca16ec66506ad0af607483b2839b07344e6416382c62d02142c2bd0f4108867748227217106860d081539bda020459581530702275c1a88b27161a2c94110828524562bc431c82dc871b357c373881286a302049098b2a810302042a541a19bda2cb41208b2481032c941a8808103422bc2040c1530bbe14b40f1835b01010d4658682bb05950b3e2b785e90f4e1ea43d587550ec22092110c2cb07422c346ce8220850b15bc42787530e8a1a0a135cb6510a209c2130c88d0999078e13081e3050a2e2a0f1c1e304c209ac5664261801a27ac000826083c70c440f1428586462b32135c31f1695078e0f1921884c30c945a541e396de13f413582cb03c60a145c4872d0eb209845c3426b96de13f41658001159a318c5c482cf0e4e09aa167cb6f0596127c742856f170d0a16165826b9b022e1a0f1c001159a0b2c0f185bd13d5078e0f18b86845b3304108ce2907a2384a0f4c5e903d21c7c30341ff8d72214466d41f183a648d4143418986422c8a08dc0670236063c2d083ed1eb105a640389e106e9058e599809f8482195c1df404f86c2013c09a81f0809f013c15992fe809f013c04f854d013e013c1f3816903a606248be81632432198c32a84ed22be0f044258a44831305a48a14163936e0c7c4dd409f859e013e0b481d31c1a0d848a182110af6072c11980b9056a3b9c02781f3066e019c525802d03120d441c681632279013e0b481d306c2450c1088d57223243d404f826b1f06013c0ff42119c1a44940b481d306c2450c1f4917d045a0844059809f050a1a041fb830e813f027c4e4422d8dc200641f14169845a38340b483f19aae0fa668e880687c700bc3d74169845a0d841f183e9045205a470683f112f105a61168361046605a477343f1a24a4224054912e87d338341b08ed7223208cc89791250152) (ReplayFast.packedGroup 6 0xca41908077064a007457585fb00ee0c94190801d000a007e5748ae502ca2b8a00ec01f00e6059c039801f00ee018468c821b000a050412f803d05d60d340a6811d0f1a2f2c20e86550a9a0fe4012827f0ace1acc71b82bf0aba022c1f587dd07da141400e80ec80e7050c10d8077000a051c01e834d00c2097c68c8325061e09fc2b286710f1a14c429781770a4a022c2a493890fba0fac25f848318221414166807301d901ee002832506422ba456d8ae3059a068203bc077003d00f603083c106320c5c01e40778642000418884ff0342001409480db09c6018410d81ad028e01dc5838b150a761d0413487dd062e2bdc2a883c1066603ca03bc321000206b4002831109fe0684094806108fe03f4150853b062a0c5c3ee91b91fcd018600f821b002600142e28655027a4862027c1f3135d00f6757822f21390096002832517c62f740b28be8803f004c002821b0b95005e062807a8027004c18c821f002e0de409d8fdc802f004c18c831504060c94190821b002e007c7068ae511ca1f4456e81a109fa344456d401f802e0d8400b8013062a088c00283290436048c110911b026e33cc185813f055618fc8b187c10cc2081a00bc0130632089c11180171ffa02847464017802e04ec4cb401786e6004c18a812302760882009c321002e01a46308997003e048c09a8fb30026099413e8f67019a00f429590488027005c034821b18c207dc0008012803f004c00b806906e6265a009c01700d2265c002821b01624cfc00b806906520884897801700d2048c10d8997000a0d3405882eb00fa3184192832111ca004c56e8551034214ec87340179d7a04ec00b83610245005e0dd821b1d7a0fbc0c4401383da07cc4c58336800b00140008013000a086c00b8125014e0ca41928bd916aa44bc445821b13861e2c29d93210f5a1d3c62d8ba505160cfc545401786520c940098bb50436004c4e18329064a2f8415d8bea80270014073863f0026198c35e92130026001409480fb002e02fc4cb401786c2086c6b3822102b629b403b81f8802703ec07380050252484c192865b003e051401283c9022243f447e8061002e393c0098247062a0d9a012c005003e0514073865b01f618e40949213000a194c19280bf058e091c1d482590c3e02f200fc0e70cb6001410d863f0616013c0949213064a02fc8fc801f07de04dc05a910709760f243ee815909a22e9c2788bb8803f0014073863f23f2484c05f865b04360c2c02784f90c7204a41b08da30792009400f820901e1009600f83a9085e05ea00fc01f062a00920bdc1ab044903ee19280e7177600140948bad0c7e086c27380fb09fe05fa07dc32517762f4429d872f0f5a47b433c40e7a4260c945e580e717762f445ed82f317b9039e90c84e302522f2c909832501ce2f4c5de8baf0a761cbc24f8d810f5a1c9c72f867881cf04a419280e7174e0e845df85ed03fd039e90c84e3179604a403b82cb0d060ee429d87650ec61ce43d590cd09c101de34185d31b0100161908329064a00145718aeb24262b9456e82030ade0ee434180fb0ebe1d9c52887550e521a3c2ee8d7515b2360456d84fd0a5a0d8c1b08ac305f20d6c289831d099e451a002c0050642086c0c285c7062213fc0d0807701ce05ec2a588570ea61d14138851882f70c8400281850436171c094831109fe068407380770a960e84581826b14a9054e1cf82c481cf2cbc0bd8b0e80ef0c84002821b030a171c094831109fe036c6a182df0bba0ccc1c680e7035a06ec37f813d00ee06541d481dd017a0f041c1829d0626364428e849d033a2c040a98b0e833b1ac410241858642036c194821b24262cd40c280d103ee101416f81731612365437f83e2830b484c0c280e78436350c16f85dd0fda07c439080e6830b0c8419482a8800b0c84194821b030a484c7068005055106161908325043606143898845042e08546af8d67017202cc06380190a5203d471783c4830b0c94190821b030a17740fb89a10c2206745728e2f07c9067610d81850bba07dc0c4c37913420dcc09d8122830b0c8419483250436061400281f70312036473b82e68313086c00281f706f2051c188418595ca080c56e804d195505fe027830a82f70bcc2a5417980020732094c4fd0621036e06d8321065206d4188895d0652036c18883211205036e06d84ff09fa138c04583210252484c0bc8b0f16222bec1d0856f094218b417c8ac882f3484c19081a10a6e128c190817b02f22cbc10183b9244e1cdc3b1858d0ae6152a0bdcb0116061a0c86a92268253036c27f8321034213f4271808b01fa14dc0948b07160211fc2ab82130e9208a43aa8b610a9504a606d84fd064213fc0d080fd011614dc25184e302522ccc0bccb830e4e469c3988392825314dc251847f0aae1d2c39a84dd062e0a8207ecb15161e0b3457d40db8642086c0e682d4818b0d040da895c81170c840628b1b0002022a062c3290642022c0008189062213f427f890516162bf40d085f107422c8414d8b1c81170c940458bcd06522f3c10d8bc7071e05945e28bc9059a19549158ba881170c94062832115be209c04540c586520c945e780c5179648ac5d48bc501162f341668bc681170ca41928bcf179648ac5d48bc52426022c5e382c1176d03161928bc706520c945e78655011615bc31f81dd064a)))) (q (q (ReplayFast.packedGroup 6 0x3eb41e3822c80470994013803d0436008c02180290efe1c0469f88fd0036160c03b8c87192a32a465886fd081a330411c835d193233141ab88f9193a028c3694077805234fc327865100ee0266061809587ba384a03bc77f003603ac336866b0c3e208c083826d036e0252014c043002a011c30f80291ac9011e6778a2d0459010e12180430c9e19446778e29145a0312021c237048618cc31788fd0b5e02ec0524023807a011c01182431c89008e0238027007a010c1328077196a38741eb8e451c7a08e40114047804e00f40218265008e01dc195803d04ca009c021804700ee08e404c80238ca2193c280803d04ca009c021807701ba06dc69c813d0045026606e865104b2057469c817d029501de06e866d0cd61c0483c843d0132026c00d83c723de031c3278651036e140405581b50b760bba023c66d0cd64bd402380770e0202f683c843c80ef090c71482430c9e19441e980bd1ca1012e1dc85d8808719b4328866b19ce010c66f83a904da110c670838707aa0ebc0258c8680870f6c6778243190d00f6013803d00ee0304021872119be339c1ec814719d503061328027007a02c43278653017300c464a40b180ee19b4328866b00e6339c1ea83db19c2337c13683a880e7193c2e586150ca601cc327865307aa0f6c1ef80b1006235b2058c66d0c9e1944335870120f210f470580bd018101de7228cef0e420cac660804fa0f200aa01ec26500f600f2013c0270c9e19440278265004e193c3288653014e03646bb8f451c19013e280864f0ca6078201ec653039a00f2013c02704ca02e404380b1016a38a403b8395009d02d6152877f005e0972027c2a50cda193c33582390c3e170402788eb04da11144048d64816302e4043866d0ca219ac0588e451c5209b41d48e1307b60f6466081471ca102c605c80870cda193c328866b048602c422380b5196a32a41ec81db197202fe0b080bd836e140205ac2a50c6618bc31b864f0ca218d47a18d070e023ef401783c7145247bc2dd81d1016a0bbc0df850100fa3932058c2a5010e19b4328866b016102e615280870cda194433583b501720f441ea80770162381a03bc2a501d602f403b8e1281730ed4043864f0ca202e405f8077018b384c1e780c39ca215a428040bf81d60a9405ec61f05de359405dc1bf032102e6152866d0ca219ac0568243196a0f3465480b18752110c1c383af00320972056c66d0ca219ac7228cc1079a384c1d4815d20e6012c16d4077854a1944839825c8053017405281b10321009e336866b010e194401383a904da00a403b82fb015a0f54058826f1af601ec6b940b19b8201ec6db40ad993a09bc64a407780ee009a041c39b1c6501de041826500ed020e1ca82b90ca60414033836d05c6130432c87930f321ca4346860d08fe06fc0584027810e19b43358027015a09b40418028815b193c32881db02c206d40334083804e0f3c1e8808304de35dc0a38c94810736ec0a38c9c805335b41378db0802b0054329867c804f35a41378dac802b02ec01491ef002a1944335866d012e02b43fb814f092a08fc11e832a802b0054041802700fe094c3d882e8816703646bb40b18ca20b2c9028c42814f194c0e6408ba25e37f203ec64f06d101ee3278fe080ef193c32982a680e7073406c8d7280b719b43358250809f19b4328866b01d6013c05d80970929013e319862f00ba0cd201ec64f0ca60452019c64f0bee081c72e4031839a0362015c3db1c25009664c8cad0b0e3312010cd950501007e00f82d11621007e0068005143d00765d6801d000a27dc0068e331766007c5d78fa909fe2e9c16581f90541007e00e8bb3000a27dc006804915b5007600f82cb003a2ebc5d382f31761007e00f8bb5000a096c4fb401f9bae0034097401d803a003400289f6803b484c71940178c661f82009c03300b5003e0198174801700cc9234005802e00041948325001e002c002801303ba44bc5f68beb1b662f82009c329064a003c005800500260ad405980170436074c1b0801d061e449409083c3003d003e00b8013043615ec0ea400b8026005c05f820f018e030c05980b90caa086c1b08653000a2f2c24c8025061647e408980310466003c1c5800b02660082012c01705fa19140028013017e19545e580c701661264094820f01860d8432e859d026600ac3378025002e004c10d804f10c624cc1d480208057005c00980bf0caa19145e5821b03a600743298025050e0a240b58410804b031c0618013002e02fc32a8bcb05fa04cc32e859d000a04a4059849906c2009489280f6804b004c10d823301e2008601583170041007e5f6912f16aa2a2c2528bea803b005c009821b07e1005e10d83290642007400b8e0c803b04a41908005003a058c583831109fe2c5459981a1093e416c2a5401d803e06fc002801f0642068423f801d0622138c10e80fc803b0ca4190801c803f0c84194832515d600941908005064a007a012c655179601ea00ecb09059a2cd2009c0050436004c00e81290b95007601281bf00e60c8401e801d069e00142a581a100ee2c541bd83a480ef0a84286407380ee0c8401e81a1003a0d3c00980050436172c89580fd066601cc3714077804a00f406d4073800a0c84030c47f0f1d00f6000802586c20076012832100ee0074194832515d613f427f807a804b) (q (ReplayFast.packedGroup 6 0xfd42e78db6807f193c329803e808700d401580150c9e194c6608cb50b3208d46628c95007f18142ba809f21b100e600a864f0b960caa01ac039005600542ce85a91c8a00d472e4039802a00e42cc832a807318cc317864f220100d63028033800a0d42015c0150012377c6ea8ca10b3a0f546e640299af60024327866b0ca60a34018401580520054004864f236a00ac2e085cb0b06086c0198cb9006a32a41e78103195900d664a8cb90012328433686510cd60ea4219840d012e0a34643803508821214246869f035e4bbc0648e1b05663262019c64f002a46d401585cb00121704081821b0012194401980391bb200fc710402b998235ec728802b007100f60048244805346d4014801500121944019803d19723764710822b007f0f4470583a9086610340f38cea807b0024328803919423294656829500be0f3c65483a9084210cc2068cb1190e114c01f80cf04e605540c98717197900e6004865107ba0f5c7008dcd075210cc115840d03ce3382019cc951ada0f5c6bb4029801200a400a80330c9e040c2e540358ca202140f2403399823944015c46111a60252014c029004e33042b48e5107ae02548e28e288053124400a80090c9e19ac014828d01be10cc24c85c108c208b2014cdbd081a1c5c00a80090c9e112423085c1008e33046ef8d7b1bf2395c01a80cf04e6016414a819302a9009e32785c08047045c0fb401583ba11d400a8027195200a41da84610046193c328865305fe38cc2c0875b0e1e0e6c1f040298c6618bc32782111c0206cc1eb81011c15009e328865300ae304c0148cad006607f413283a9000a103401340298072015c0158cb106fa114c0048ca1182600a40ee866d0c6618bc32786510cd6194c1d48d95081a025c21981fd0512321c1278cc1046a06cc64c85e3002e0ac41df82ff1c6636d409383bd07ea0b0c12a8130807319441d48653006607f4132805718260014319862f0c9e1034219815107ae33bc6758101036500ce02b8cf6805719441c384210761005600a80298ca607dc0fd80090c6618bc32780051c1a07340b980171482172c03285af0701005632786510ca6005403a40258c9e081a00ac00906ea066407480151326009411a81cb0566086474b84610191009600480150c6618bc327824b004611840d94023837e36f200ac3950cda19ac23280150036472c00b401b8c9e19443298074802f00240224015802a06fc24b40158c9e194432982ff1c660e8c2d040098012193c00a80170472409200bc0150052150c66040158012008c3278653002e00544d6801b1c52009416b828307720e0455840258c9e194c025818c8037002432786150b81005600b8029002a090c64c801b062a0dcc652401b8052193c328865305fe38cc1d08ca902ba00a418c8315191e068c6524015802e00241558029002a18cc317864f0ca2194c2d98fad198211bc1c292391c26010c00d82d700e9006e0148cc101c600240d6819a802f00a4319862f002e00e47d68cc1003604e200bc0090052193c4d685c71c52330439080ad0c2e11948e440098052193c3298009002e171c6608e5d01c603d400c801b089e0f1c6d08e290b0e073417340178052005c11c803c802f0024335801704860094026805b0065009600b82430012008c32786531c5239746d085870bb20e041f3401780b60024014866d0c9e19ac173802b06c60092004c029004619b4317864f0cd6160c0048053043608fc11c82430b76005c6628c9519321c040e288f919621b4c5528257193a016c015826d20f209dc05a843c80b7008c329806706da0b5c90e4053801200e6014864f0ca601ec2e587f703ee02e432981f70c9e038c17d872100b600e2004c0290c6618bc2d78e9700a60024660402b8052193c328802a8013038c07a801b0011014e014803d846e3302015c3a903b632a2014c0290cda19ac015826d20f21c0402981810ca600f416b85ee80a700a433587010cda00ac1369079087a021c03b803c805700f410d80290e0219b432786510cd6194c1d4802b047e08e41ae882300ba381402985830b820bd40f7811a80bb19441d480290056208c7a1864f07b6076c05f8e3c80a7381c6b48d8b1c2e03548c0402b8ca20ea4014805d00a600aa02ec03d0087193c32987f705c6019c763403d805200f403d864f0ca234fc04c403d80521c04336866b007a02f4136403d807a19441d4802b8056391201ec0290cda193c328866b0ca6172c3fb81f700e609b41d48039807200c466840398046193c3288a8d152a2a4466e8a928053008c32786510ca600a401e80431c3a341c1ef83a91c52388420685cb0a02180c3fb86150aaa07dc7168d6d0162114401c808e808700f401480230c9e194432983d507a2391470385cb07521fdc20681f7016209246b9403d805201ec002803c8053005410d803d0052187c6b2805d035e0642014c21b007a00a411c8d8f0ca2341c0ae83151bd2068c18c8d288053086c01e82390c9e19441ea83d707a200a47038d971c7a057428081af02660c64698402987a20f5c1ea821b007a008c00a82b90c9e1944329861f1aca178c02e88eb081a054401482d705fe0efc71982990c1500f603480230ca208441d4840d065610cc0a88cee804f10cc0a88ce0804718cc31786510ca6099401181fd03ee02846ca823f0462) (ReplayFast.packedGroup 6 0x194c0fe8235012232640b8831b1949008601a8025001e00bc10d8651075232e400480030c9e00841f985008043321c32883a9081a002465080030c0619b4335861308860e1c6ca80210062325201ac025198100be32785c71981003e012800f000a00ba007c5830ca20ea40048ca1002a000c335865308660144214812b0c4a32d41d78cb10b7611c42fa85990046112c0688c99192a003c0c3820a805f194433583a9081a009465c802b0006002432980351b2a07f4068802f051216ec0354035990e002465080030c0619ac64a828d00631ccc14982911932205464e402b802a000c004866b065a157c0154025804a00a6018802900060054245866d08da18d438083aa8063000c004866b005704ac1ae862480530af400a4025802a009401383db07a20af470e40278ca20ea400a82bd00510096013802500120f446e6800304220f6c70e86131c5a0a5c301800500120f446e6803b00560dac00d4025804a194400a864f005200b62af8500804f009c71086510c9e14042b08014804f00541ea80270ac219441ea80270c9e1402013c015000619b431a8e3d08c6122c21083aa804b062c1ee8e14802b009c01280150006180c004800516b600b41b581bf026a005c09e8031006e2abc7298dd9052e00aa018c64f0ca23f6c686402d8c9e194c3288e33000600540128027005a00c41d4813d026a382c68084e7133900c600180150012193c32886530916447c01885011bb100c6328864f0ca60054001848b223e123c0128027005a0014069840d027a065c09a8e0b1a1a070421980371a7a05b40468cea805b006c01d8b5b000a180c1b581bb002e04f4016802b051e0a5c0c184891ca500b600483dd1bb100ae069806c804f009400a8003004e00ac726802d1c4a193c328850107a2122c1d48e0e805b193c3288d3f0a02383c24581bf00ce076a015c027004a00541eb8e251a7e0f747074027804a0054016802700560f5c694402b9a7e0f746924027805a009400a80030c9e19440138d35005614041e8848b07523492016c01500060024335802709a613640158e210632366c07c87150c4500ae32786510a0211d432786510ca6122c0df85a105c238ca013c0270cda193c32886530c6a063403e85010a2e05340a44027837e193c329818c804b193c3288653197a009464780271972134c0188fda804f46d400a4025802a32f401281351915009609e8cb9021226740a584d1005a1dfc6564015804a005400180090cd61894095835d004e323c09e8cb8804f408409e8d3107aa34a2012c00900060094095866b0c4a0d740138029002a193c3288653005632f465c8035195900ae004812b0cd618941ae85bb0c9e1944329802b07aa38f472080358a021364018c1bf031900ae32786510cd638842808319035e06f46c782b5043209e401784588053380470383d51951009e0048003025619ac312835d0c9e1944329839501c214040df8074804b0094002864f0ca6009c0e68a40804f193c32880a714320aec52540258c9e194c03c40238012403c06b8ca0802b19b4271856b155d000e0128023001209143288027005232a40ae83a90006005465a80d700463264012821b0cda193c33586531b2a015c0178385070e07f4656844309b609ec22683d322d6327465c8cc1191617042c180ef03ea061c28081330ac2323c26c8cbc805300540138cb50006193c3288653079a32b466085c10b2e331430283bf0aea06d41d080a9186d009e01180150052365c0138f431c7a0c6409e8d30804f005401180291b2e00248078025043619b432786510cd6194c1d4815d1c8a17042c180271b2a015c017838703fa110c26d827b21c636dc684890d100a1d42014c003004a086c011865107b60f540148da11b16363c1d490790cf604342068cd51aba369414b86050e6500a61ea83df07b6000c012821b002a193c3288653004e0cbc2e085830052341c70585971c2e18141df8575036a02a40a183991a0100a633686510cd6194c1d4815d1b2a015c33d802f070e07f422184db04f604b46d88d03121a20143534027804a008c01e4003804a086c01180150012193c3288dd51942360c80780030d2249c41ed83d51b9237346ef867b021a17046b18de31151000e00483db1b9219441ea8dcd070a41e400186c2804b193c00a8025004e00a42e58e448053193c2e5832e804f193c01340258c9e0094013c5cb1981009632780150072172c722804f0051008e004864f0cd6194c01580250b862ae40118d7b050e00c2011c0090cd6194c0e58022804b0024012802b004e0932012c1cb046a00ac004864f0f8a153c2a98067004a022a015c0150012193c328866b0ca600ac01a803f0086330465a859d0b3208d46568cc5051a32541e686051952058c1df815d00a20c140da90ba808700fc132803500560054021859d0b3208d47d180451c920a5c1b8862a808b193c32983d51c5a0a5c302862b06d60efa021c015006a00ac72280431cba16a41954043843618cc31785e3008a16b201fc035043600ac00a8043007e16742d48e451cba0116022832f1af5011630282970ca20f6c70983a920f210343998cee807f0054021803500560cac2cc82351f4600fc71683d51c9100fe328803f1c3a116c1e88e0724c20ea43488693081a1c44978844119ce10a4718881506fa))) (q (ReplayFast.packedGroup 6 0x9400f85e9002e004c18884e3004e03fc1d38063000e00445fb4017801e0c440a18147001a06d400584e300360e741d0802d18862fdc00b80310d2a0c34008402d801e004c00680250622138c0168c67006202743a0402d801e0c4427182e50059009e007800b0622138c23f8579004d00c60da8e3b001500be0078029003600940da831109c626444c782e51311009e0da800108fe07640078025036a002c18884e3004e3d22016c00b036a0dac009800d0436069a014c00f0712004a008c011015d004e0da800b000a0c04002801b036a002c0168029000a06d4009800f0e4e127c014831109c61cc48d3853b072500a6007800500360b74012800b0622138c51980210596127c25c8727041a28c2009c00f00160c442718012804b003c6b892130066003c6b881b50016006c0028025005203fc016c34b124100a600780051ae206d400582dd038500960078d71036a001413a4021837e06d4005801b06d60b2c0858200802748146c283a11251002e007800100360b740d080210052002c57d8b1501fe2c3a005c00f00020b740d0800b004200a40308d7100360c442718013004a2bb40138af480530e240074025801e000416e81a1002600846b8801b0622138c0128b070dd22ce2012c00f05ba00040d08479001e000416e81a1002600846b8801b0622138c29d82ed0aae00a45814021800a003c009801b00160c442718001139e274c4e889d9240a1cb43ac8021242615144ed4021801e006c00089d105ba068407f83508027002c000801b02a62662005c1b500160004671400d85ba003a005c00f00160e240078001001a0e8418884e300260084057854b20ce0092010c001033d004e007800105ba068400683a10022000400289d3001e14dc18884e31a5e1c9c39884a11cb600aa006c00f0016000400682dd0341003600d800115f60c240b7400b801e000416e81a1001603fc007800100362bec23f831109c60872005c00f0002006c18884e3162a2c1c24f83a11c96152a000c00d0002001400580150676279a005c00b060e00340028001002627f40f180138016003c0a280011796195427f8361000a18e4094800d071e004c1d48455227a3b7c1eb83df226e23f489d400b80020034005401b8252003a00cc311001f003c0008020801f003c006800500320cec00d402b89e20a8a014d21f2409009e90284d7232d00262928008804b19940044021804206d4007402386aa1b8a007c00f0591008600782b68037003c4fa4019801e281200bc9950216305200ac017178200144fc800d15ba005400f80491775005600289f91ae2005200bc00513f2003456e82f7002a484c4cf80411776007c271801d0ade0e843168349055a29fc2ee834b084e25da00ac15f0319000e0018cf88027000c16340118a460022007c36d001e195c6e9800d12f1003e1918001001e06fc1208b33016e19643cd874f023e0202007c0010482003c52d833f159d003e0008179016e09042a58d4303d60d3c6cc8b2e801700148a140098016004c0088009001e06dc5e2847f179a11e45d182851bca2b7a007c01300222f1c00a8bcd0022004c007800b0026004412d8041178a2edc02a801c802b004c0088bc7176e00545e480170016004c00885bd04c6239400e80551789005e0088013001d0056009801103d22eda009c1b5001100460028011067627a2008c31f001a0cec565400b80160044009800d0482433a009c005064600044ea4011800a002c0c7800d212d002e004800b036a063a007c00513f5002e0068005145d00260058005001200344fd83471249002e000800980120cf44a8400992ce0d2c56540038006193c328865301063d3c001c0090276000a004c00f1ca200240078d350006193c00985ca8013002c00780091a6a000c33586230c4a0ddc0728011002708ec18c8d9a8023000c39080f521a200643358009051a193c3298005039a38348058a4101b205a4044400f828e000a005c00b036e194c327800b037e075a005c6510c9e140432786511fb6000c00580710012193c329800f06da0bfc4c98012801f000c00580710bc6193c329800f00fe004c0088ec68027000c0048375002e05c40a0813b019639346868d3508de03bc26c8e208023000c005806f0c9e1944329801b077a0bfc7198e0b1b6a0ea41d79079077e024c2198e21025a0fa4686815701de0ee4173400f8012000c00580710cd633ac008800f051900460048dd90006193c32980111aee09cc531830502823432008c003001f4ad4728400b800a000c004864f0ca219ac32987211fd607341468a390165000e01480110016003c1eb83dd07be000c013848b1c390046557800a801f002c001800f0022122c55740118016193c32883a9195204140ed400f8016000c004866b0256189465a83d307b232b40868ca8801700543278651004a32e40158cad001632a41e6802d1969002e01280150ca205740058c8f034a04ca005c6510752009465c802b195a017c0048ca1000619ac007802f006a008421980510852189465a83af004600c40058293052232643738c9c80173254658844b0436002465080150006180c0058359193a043c1dd868b00263292005c21b002a000c30180090cd6099416c82870016061c00840318ca201441d78003001219ac1d484330c4a00bc3368097002a) (q (ReplayFast.packedGroup 4 0x5e00c84e3000214ec30e8c9f08ea0d141dc800f14b9004e0058007003200342718001063e06845978b0f077214ec008cf79138e237a005c00d00360014165800b003a00041aa8017004e11d40078f1c8017006c006801d0596001c00c8001000a086c271800b00260b940084017863e0072003c03f000a00bc00b4005801a000400c8025005200840038005008e1f22010c0210039004e009801c806300c423f803c8093068423f8b38803f005400f804904ce012e00a831f161d012600a831f162900960128014801f0ecc0074007800e0982023c00722850116721800e8087001c8f64041800e364a01fc655001d00f60038bd2802b001c00a401d800e007201dc00717bd00e60038bd0806f001c5724035800e2b8a019c00717b500c60038be4805f16f4007402d800e2a12014c4fd001d009e57d912b0dc50096002837e8043001408c40178cba003a009c31f07ed004618f8b068017001c884801c800f006c006800b000e0b2c1a5802e800f00a40da800b000e00441a5899a8023003c0038029036a002c18884e3093e004429d85590e921ca49028d85074226a2008c00f0026003410d802500160c44271802118d631bc25c820d0e4d001e009800d043606d4005836b000e00b407f81a6800f004c006821b036a002c1b581a7001e) (ReplayFast.packedGroup 3 0x3800b00060014000804b00020e8400f4005801a000c005800700020014004834303410026002801909c614ec00483b90021002600c84e3001231dc23f80228013006427180010742187418f8048800b00642718005001200c401983a10c39002629d82e507721c2401d4005807a073c01c40038016001c00c800d000a138c00180150012003c01e80390ade0e8417b829e801f14ec00783a100660ee446f87390f5a010c990400f8a76187464f847506920ee4007802c801300642718001034200dc01a853b196d000e00280450c72002c003800d0002004c1d083430342005c1aa802b00820d1c0018009129d)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37359 : (runProg 6 (evenMask 217) (s37359,get4 s37359 0) p37359).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H4_R1_H1_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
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
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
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
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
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
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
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
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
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
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4378 := (m.poolC true [28, 37] [2] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4693 := (m.poolC true [50, 52] [2] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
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
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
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
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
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
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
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
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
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
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h27 h28 h30 h36 h46 h52 h54 h63 h64 h76 h80 h93 h94 h100 h107 h114 h117 h127 h128
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u16 := (R u80 Z758 80)
  have u91 := (R u27 Z1341 27)
  have u92 := (R u28 Z1394 28)
  have u57 := Z2931
  have u121 := Z2932
  have u59 := (R u63 (R u57 (R u27 Z3031 27) 57) 63)
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have good : Claims4 f s37359 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4202,Z7257,(R u1 Z5 1)⟩,⟨Z917,(R Z5123 u117 117),Z917,Z917⟩,⟨Z1908,Z5730,Z1908,Z1908⟩,⟨(R (R Z2877 u117 117) u127 127),Z6602,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4455 u117 117),Z7518,(R u71 (R u65 Z231 65) 71)⟩,⟨Z1118,Z5240,Z1118,Z1118⟩,⟨(R u36 Z2048 36),(R Z5864 u117 117),(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨Z3320,Z6756,Z3320,Z3320⟩⟩,⟨⟨(R u65 Z428 65),Z4698,Z7667,(R u65 Z428 65)⟩,⟨(R u30 (R u28 Z1299 28) 30),(R Z5376 u114 114),(R u30 (R u28 Z1299 28) 30),(R u30 (R u28 Z1299 28) 30)⟩,⟨(R (R Z2289 u100 100) u107 107),Z6138,(R (R Z2289 u100 100) u107 107),(R (R Z2289 u100 100) u107 107)⟩,⟨Z3642,Z6866,Z3642,Z3642⟩⟩,⟨⟨(R u80 Z693 80),Z4989,Z7827,(R u80 Z693 80)⟩,⟨(R u1 Z1675 1),(R (R Z5562 u93 93) u117 117),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z6404,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3830,Z7004,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4263,Z7274,(R u65 Z26 65)⟩,⟨Z973,(R (R Z5161 u107 107) u117 117),Z973,Z973⟩,⟨Z1951,(R Z5768 u114 114),Z1951,Z1951⟩,⟨(R Z2925 u128 128),Z6638,(R Z2925 u128 128),(R Z2925 u128 128)⟩⟩,⟨⟨(R u7 Z304 7),Z4546,Z7581,(R u7 Z304 7)⟩,⟨(R u7 Z1148 7),(R Z5278 u107 107),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u57 Z2089 57),Z5986,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3378,Z6795,Z3378,Z3378⟩⟩,⟨⟨(R u76 Z480 76),Z4911,Z7707,(R u76 Z480 76)⟩,⟨(R u28 (R u27 Z1396 27) 28),Z5394,(R u28 (R u27 Z1396 27) 28),(R u28 (R u27 Z1396 27) 28)⟩,⟨(R u126 Z2380 126),Z6198,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3677,(R Z6883 u52 52),Z3677,Z3677⟩⟩,⟨⟨(R u71 Z746 71),Z5037,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u36 Z1726 36),(R Z5599 u107 107),(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨Z2652,(R Z6442 u52 52),Z2652,Z2652⟩,⟨Z3875,(R Z7032 u52 52),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4378 u93 93),Z7324,(R u1 Z42 1)⟩,⟨Z1012,(R Z5181 u114 114),Z1012,Z1012⟩,⟨Z1973,(R Z5794 u107 107),Z1973,Z1973⟩,⟨(R u121 Z2958 121),Z6678,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4603 u107 107),Z7607,(R u71 Z329 71)⟩,⟨Z1203,Z5310,Z1203,Z1203⟩,⟨Z2177,(R Z6022 u52 52),Z2177,Z2177⟩,⟨Z3443,Z6818,Z3443,Z3443⟩⟩,⟨⟨(R u80 (R u76 Z583 76) 80),Z4932,Z7775,(R u80 (R u76 Z583 76) 80)⟩,⟨(R u62 (R u30 Z1510 30) 62),Z5415,(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,⟨(R u63 Z2413 63),Z6240,(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3738,Z6905,Z3738,Z3738⟩⟩,⟨⟨(R u80 Z808 80),Z5065,(R u80 Z808 80),(R u80 Z808 80)⟩,⟨Z1803,(R Z5622 u107 107),Z1803,Z1803⟩,⟨(R (R Z2713 u100 100) u114 114),(R Z6486 u52 52),(R (R Z2713 u100 100) u114 114),(R (R Z2713 u100 100) u114 114)⟩,⟨Z4094,Z7147,Z4094,Z4094⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4411 u93 93),(R Z7375 u52 52),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R Z1074 u93 93) u117 117),Z5205,(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u71 Z2010 71),Z5829,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R Z3121 u92 92),Z6713,(R Z3121 u92 92),(R Z3121 u92 92)⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),(R Z4651 u114 114),(R Z7625 u52 52),(R u80 (R u71 Z365 71) 80)⟩,⟨Z1224,Z5345,Z1224,Z1224⟩,⟨(R Z2214 u59 59),Z6074,(R Z2214 u59 59),(R Z2214 u59 59)⟩,⟨Z3521,Z6849,Z3521,Z3521⟩⟩,⟨⟨Z625,(R Z4968 u93 93),Z7795,Z625⟩,⟨(R (R (R Z1601 u91 91) u93 93) u127 127),(R (R Z5542 u93 93) u107 107),(R (R (R Z1601 u91 91) u93 93) u127 127),(R (R (R Z1601 u91 91) u93 93) u127 127)⟩,⟨(R u80 Z2487 80),Z6356,(R u80 Z2487 80),(R u80 Z2487 80)⟩,⟨Z3787,Z6965,Z3787,Z3787⟩⟩,⟨⟨Z877,Z5086,Z877,Z877⟩,⟨(R (R u36 Z1839 36) u52 52),(R Z5641 u114 114),(R (R u36 Z1839 36) u52 52),(R (R u36 Z1839 36) u52 52)⟩,⟨(R (R Z2821 u114 114) u117 117),(R Z6528 u52 52),(R (R Z2821 u114 114) u117 117),(R (R Z2821 u114 114) u117 117)⟩,⟨Z4162,Z7218,Z4162,Z4162⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4224,Z7261,(R u1 Z11 1)⟩,⟨Z940,(R Z5139 u107 107),Z940,Z940⟩,⟨(R Z1922 u117 117),(R (R Z5739 u114 114) u117 117),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z6612,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z267,Z4463,Z7535,Z267⟩,⟨(R Z1126 u94 94),Z5244,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2064,Z5956,Z2064,Z2064⟩,⟨Z3325,Z6760,Z3325,Z3325⟩⟩,⟨⟨Z440,Z4703,Z7674,Z440⟩,⟨(R (R Z1336 u92 92) u94 94),Z5380,(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6150,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3651,Z6870,Z3651,Z3651⟩⟩,⟨⟨(R u7 Z716 7),(R Z5012 u107 107),(R Z7838 u52 52),(R u7 Z716 7)⟩,⟨(R u65 Z1694 65),(R Z5567 u93 93),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2634 u52 52) u59 59),Z6416,(R (R Z2634 u52 52) u59 59),(R (R Z2634 u52 52) u59 59)⟩,⟨Z3837,Z7012,Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4283,Z7279,(R u65 Z30 65)⟩,⟨(R u28 Z981 28),Z5167,(R u28 Z981 28),(R u28 Z981 28)⟩,⟨Z1957,Z5772,Z1957,Z1957⟩,⟨(R Z2930 u128 128),(R Z6646 u52 52),(R Z2930 u128 128),(R Z2930 u128 128)⟩⟩,⟨⟨(R u7 Z316 7),Z4562,Z7585,(R u7 Z316 7)⟩,⟨(R u71 Z1163 71),Z5287,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u121 Z2117 121),Z5998,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3385,(R Z6804 u52 52),Z3385,Z3385⟩⟩,⟨⟨Z485,(R Z4915 u114 114),Z7714,Z485⟩,⟨(R u28 (R u27 Z1403 27) 28),(R Z5399 u117 117),(R u28 (R u27 Z1403 27) 28),(R u28 (R u27 Z1403 27) 28)⟩,⟨(R u126 Z2388 126),Z6206,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3708,Z6888,Z3708,Z3708⟩⟩,⟨⟨(R u80 (R u76 Z785 76) 80),(R Z5044 u114 114),(R u80 (R u76 Z785 76) 80),(R u80 (R u76 Z785 76) 80)⟩,⟨(R (R Z1759 u100 100) u114 114),Z5609,(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,⟨Z2658,Z6452,Z2658,Z2658⟩,⟨Z3883,Z7062,Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4384 u93 93),(R Z7330 u52 52),(R u65 Z64 65)⟩,⟨(R Z1020 u92 92),(R Z5187 u117 117),(R Z1020 u92 92),(R Z1020 u92 92)⟩,⟨Z1977,(R Z5800 u107 107),Z1977,Z1977⟩,⟨(R u121 Z2962 121),Z6686,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4614 u107 107),Z7613,(R u71 Z333 71)⟩,⟨Z1207,(R (R Z5331 u93 93) u107 107),Z1207,Z1207⟩,⟨Z2186,Z6030,Z2186,Z2186⟩,⟨Z3488,Z6824,Z3488,Z3488⟩⟩,⟨⟨(R (R u76 Z596 76) u92 92),Z4939,(R Z7780 u52 52),(R (R u76 Z596 76) u92 92)⟩,⟨(R u62 (R u30 Z1518 30) 62),(R Z5513 u93 93),(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨(R (R Z2448 u107 107) u127 127),Z6260,(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,⟨Z3759,Z6912,Z3759,Z3759⟩⟩,⟨⟨(R u1 Z823 1),Z5071,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R Z1816 u100 100) u107 107),Z5627,(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨(R Z2717 u100 100),Z6502,(R Z2717 u100 100),(R Z2717 u100 100)⟩,⟨Z4103,Z7158,Z4103,Z4103⟩⟩⟩,⟨⟨⟨Z141,(R Z4416 u93 93),(R Z7386 u52 52),Z141⟩,⟨(R u30 Z1078 30),(R Z5225 u93 93),(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨(R u71 Z2018 71),(R (R Z5839 u114 114) u117 117),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 Z3198 126),Z6723,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),(R Z4658 u117 117),(R Z7632 u52 52),(R u80 (R u71 Z369 71) 80)⟩,⟨Z1229,Z5349,Z1229,Z1229⟩,⟨Z2245,Z6084,Z2245,Z2245⟩,⟨Z3546,(R Z6854 u52 52),Z3546,Z3546⟩⟩,⟨⟨(R Z650 u93 93),(R Z4972 u93 93),(R Z7801 u52 52),(R Z650 u93 93)⟩,⟨(R (R (R Z1605 u91 91) u93 93) u127 127),(R Z5548 u93 93),(R (R (R Z1605 u91 91) u93 93) u127 127),(R (R (R Z1605 u91 91) u93 93) u127 127)⟩,⟨(R u80 Z2498 80),Z6370,(R u80 Z2498 80),(R u80 Z2498 80)⟩,⟨Z3801,Z6973,Z3801,Z3801⟩⟩,⟨⟨Z888,(R Z5107 u93 93),Z888,Z888⟩,⟨Z1871,(R Z5647 u117 117),Z1871,Z1871⟩,⟨(R u63 Z2830 63),Z6574,(R u63 Z2830 63),(R u63 Z2830 63)⟩,⟨Z4172,Z7223,Z4172,Z4172⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4235,Z7265,(R u1 Z18 1)⟩,⟨(R Z964 u91 91),(R Z5151 u114 114),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1928,(R Z5753 u107 107),Z1928,Z1928⟩,⟨Z2908,Z6620,Z2908,Z2908⟩⟩,⟨⟨Z289,Z4524,Z7553,Z289⟩,⟨(R u7 Z1132 7),(R Z5262 u114 114),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2077 u100 100),Z5964,(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨Z3351,Z6766,Z3351,Z3351⟩⟩,⟨⟨(R Z464 u12 12),(R Z4712 u117 117),(R Z7685 u52 52),(R Z464 u12 12)⟩,⟨(R u28 (R u27 Z1342 27) 28),(R Z5385 u107 107),(R u28 (R u27 Z1342 27) 28),(R u28 (R u27 Z1342 27) 28)⟩,⟨Z2323,Z6168,Z2323,Z2323⟩,⟨Z3661,Z6875,Z3661,Z3661⟩⟩,⟨⟨(R u7 Z723 7),Z5018,Z7847,(R u7 Z723 7)⟩,⟨(R u65 Z1701 65),(R (R Z5575 u93 93) u114 114),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2640,Z6424,Z2640,Z2640⟩,⟨Z3858,Z7017,Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4295,(R Z7285 u52 52),(R u65 Z34 65)⟩,⟨Z997,(R Z5172 u114 114),Z997,Z997⟩,⟨Z1962,Z5781,Z1962,Z1962⟩,⟨(R u121 Z2950 121),Z6654,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u71 Z320 71),Z4582,Z7599,(R u71 Z320 71)⟩,⟨(R u71 Z1171 71),(R Z5298 u114 114),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2136,Z6006,Z2136,Z2136⟩,⟨Z3412,Z6810,Z3412,Z3412⟩⟩,⟨⟨(R Z515 u12 12),Z4921,Z7727,(R Z515 u12 12)⟩,⟨(R u28 (R Z1420 u12 12) 28),(R (R Z5404 u114 114) u117 117),(R u28 (R Z1420 u12 12) 28),(R u28 (R Z1420 u12 12) 28)⟩,⟨(R u126 Z2394 126),Z6214,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3716,Z6893,Z3716,Z3716⟩⟩,⟨⟨(R u80 Z794 80),Z5049,(R u80 Z794 80),(R u80 Z794 80)⟩,⟨(R Z1763 u114 114),(R Z5613 u117 117),(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨Z2662,Z6466,Z2662,Z2662⟩,⟨Z4056,Z7104,Z4056,Z4056⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4390 u93 93),Z7348,(R u65 Z68 65)⟩,⟨Z1032,Z5195,Z1032,Z1032⟩,⟨(R u7 Z1987 7),(R (R Z5812 u107 107) u117 117),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6694 u52 52),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u7 Z338 7),Z4631,Z7617,(R u7 Z338 7)⟩,⟨Z1213,(R Z5335 u93 93),Z1213,Z1213⟩,⟨Z2194,Z6046,Z2194,Z2194⟩,⟨Z3498,Z6832,Z3498,Z3498⟩⟩,⟨⟨Z609,Z4944,Z7784,Z609⟩,⟨(R u27 Z1554 27),(R (R Z5517 u93 93) u117 117),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R (R Z2452 u107 107) u127 127),Z6272,(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3763,Z6923,Z3763,Z3763⟩⟩,⟨⟨(R u65 Z847 65),Z5078,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u36 Z1822 36),(R Z5632 u114 114),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨Z2738,Z6510,Z2738,Z2738⟩,⟨Z4123,Z7179,Z4123,Z4123⟩⟩⟩,⟨⟨⟨(R u76 Z184 76),Z4439,Z7490,(R u76 Z184 76)⟩,⟨(R u30 Z1087 30),(R (R Z5229 u93 93) u114 114),(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨(R u71 Z2023 71),(R Z5847 u117 117),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R u126 (R Z3210 u94 94) 126) u128 128),Z6730,(R (R u126 (R Z3210 u94 94) 126) u128 128),(R (R u126 (R Z3210 u94 94) 126) u128 128)⟩⟩,⟨⟨(R u1 Z392 1),Z4668,Z7654,(R u1 Z392 1)⟩,⟨Z1233,Z5366,Z1233,Z1233⟩,⟨(R u36 Z2253 36),(R Z6096 u52 52),(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨Z3579,Z6858,Z3579,Z3579⟩⟩,⟨⟨(R u30 Z669 30),(R Z4976 u93 93),Z7809,(R u30 Z669 30)⟩,⟨(R u30 (R u28 Z1617 28) 30),(R (R (R Z5553 u93 93) u107 107) u114 114),(R u30 (R u28 Z1617 28) 30),(R u30 (R u28 Z1617 28) 30)⟩,⟨(R u57 Z2512 57),Z6380,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3818,Z6978,Z3818,Z3818⟩⟩,⟨⟨Z904,(R (R Z5111 u93 93) u117 117),Z904,Z904⟩,⟨Z1888,Z5715,Z1888,Z1888⟩,⟨Z2848,Z6584,Z2848,Z2848⟩,⟨Z4180,Z7227,Z4180,Z4180⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4258 u93 93),Z7269,(R u65 Z22 65)⟩,⟨(R Z969 u91 91),Z5155,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R Z1946 u46 46),(R Z5758 u107 107),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨Z2916,Z6628,Z2916,Z2916⟩⟩,⟨⟨Z296,Z4535,Z7575,Z296⟩,⟨(R u7 Z1141 7),Z5270,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2081 u100 100),Z5978,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨Z3357,Z6774,Z3357,Z3357⟩⟩,⟨⟨Z473,Z4904,Z7701,Z473⟩,⟨(R u28 (R u27 Z1349 27) 28),Z5390,(R u28 (R u27 Z1349 27) 28),(R u28 (R u27 Z1349 27) 28)⟩,⟨Z2345,Z6182,Z2345,Z2345⟩,⟨Z3671,(R Z6879 u52 52),Z3671,Z3671⟩⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R (R Z5025 u107 107) u117 117),(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨Z1717,(R (R Z5581 u93 93) u117 117),Z1717,Z1717⟩,⟨Z2646,Z6432,Z2646,Z2646⟩,⟨Z3862,Z7024,Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4307,(R Z7292 u52 52),(R u1 Z38 1)⟩,⟨Z1003,Z5176,Z1003,Z1003⟩,⟨Z1968,(R Z5789 u107 107),Z1968,Z1968⟩,⟨(R u121 Z2954 121),(R Z6668 u52 52),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4594 u107 107),(R Z7603 u52 52),(R u71 Z325 71)⟩,⟨Z1182,Z5304,Z1182,Z1182⟩,⟨(R (R Z2159 u46 46) u58 58),Z6014,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3422,Z6814,Z3422,Z3422⟩⟩,⟨⟨(R u76 Z576 76),Z4927,Z7770,(R u76 Z576 76)⟩,⟨(R Z1473 u61 61),Z5409,(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R u63 Z2404 63),Z6224,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3722,Z6897,Z3722,Z3722⟩⟩,⟨⟨(R u80 Z800 80),(R Z5059 u93 93),(R u80 Z800 80),(R u80 Z800 80)⟩,⟨(R u36 Z1773 36),(R Z5618 u107 107),(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨Z2697,Z6476,Z2697,Z2697⟩,⟨(R Z4068 u93 93),Z7122,(R Z4068 u93 93),(R Z4068 u93 93)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4400 u93 93) u114 114),(R Z7368 u52 52),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1047,Z5201,Z1047,Z1047⟩,⟨(R u7 Z1995 7),Z5821,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R (R (R Z3092 u52 52) u58 58) u59 59) u64 64),(R Z6704 u52 52),(R (R (R (R Z3092 u52 52) u58 58) u59 59) u64 64),(R (R (R (R Z3092 u52 52) u58 58) u59 59) u64 64)⟩⟩,⟨⟨(R u71 Z361 71),Z4642,(R Z7621 u52 52),(R u71 Z361 71)⟩,⟨Z1220,Z5341,Z1220,Z1220⟩,⟨Z2207,Z6056,Z2207,Z2207⟩,⟨Z3505,Z6836,Z3505,Z3505⟩⟩,⟨⟨Z620,(R Z4948 u117 117),Z7790,Z620⟩,⟨(R u27 Z1565 27),(R Z5534 u93 93),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R (R (R Z2477 u16 16) u46 46) u64 64),(R Z6288 u52 52),(R (R (R Z2477 u16 16) u46 46) u64 64),(R (R (R Z2477 u16 16) u46 46) u64 64)⟩,⟨Z3780,Z6931,Z3780,Z3780⟩⟩,⟨⟨(R u65 Z854 65),(R Z5082 u114 114),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u36 Z1829 36),Z5636,(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨(R (R Z2744 u54 54) u61 61),Z6518,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z4138,Z7207,Z4138,Z4138⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4450,(R Z7499 u52 52),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1106,(R Z5233 u93 93),Z1106,Z1106⟩,⟨(R u36 Z2041 36),(R (R Z5857 u114 114) u117 117),(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64),Z6743,(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64),(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4684 u114 114),(R Z7658 u52 52),(R u65 Z415 65)⟩,⟨(R u57 (R u27 Z1248 27) 57),Z5371,(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,⟨Z2280,Z6120,Z2280,Z2280⟩,⟨Z3586,Z6862,Z3586,Z3586⟩⟩,⟨⟨Z683,Z4984,(R Z7817 u52 52),Z683⟩,⟨(R u1 Z1663 1),(R (R Z5557 u93 93) u107 107),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z6392,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3826,Z6987,Z3826,Z3826⟩⟩,⟨⟨(R Z913 u114 114),(R Z5118 u107 107),(R Z913 u114 114),(R Z913 u114 114)⟩,⟨Z1897,(R Z5722 u107 107),Z1897,Z1897⟩,⟨(R (R Z2873 u117 117) u127 127),(R Z6594 u52 52),(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩,⟨Z4191,Z7243,Z4191,Z4191⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4203,Z7258,(R u1 Z6 1)⟩,⟨(R u27 Z926 27),Z5124,(R u27 Z926 27),(R u27 Z926 27)⟩,⟨Z1919,(R Z5732 u114 114),Z1919,Z1919⟩,⟨Z2878,Z6604,Z2878,Z2878⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4458,(R Z7520 u52 52),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1121,(R Z5241 u114 114),Z1121,Z1121⟩,⟨Z2054,Z5866,Z2054,Z2054⟩,⟨Z3321,Z6757,Z3321,Z3321⟩⟩,⟨⟨(R u65 Z430 65),Z4699,Z7668,(R u65 Z430 65)⟩,⟨(R u30 (R u28 Z1300 28) 30),Z5377,(R u30 (R u28 Z1300 28) 30),(R u30 (R u28 Z1300 28) 30)⟩,⟨Z2295,Z6142,Z2295,Z2295⟩,⟨Z3644,(R Z6867 u52 52),Z3644,Z3644⟩⟩,⟨⟨Z696,Z5004,(R Z7828 u52 52),Z696⟩,⟨Z1680,(R Z5563 u93 93),Z1680,Z1680⟩,⟨Z2613,Z6406,Z2613,Z2613⟩,⟨Z3831,Z7005,Z3831,Z3831⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4271,Z7275,(R u65 Z27 65)⟩,⟨(R u28 Z975 28),(R Z5162 u107 107),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨Z1952,Z5769,Z1952,Z1952⟩,⟨(R Z2926 u128 128),Z6640,(R Z2926 u128 128),(R Z2926 u128 128)⟩⟩,⟨⟨(R u7 Z305 7),Z4548,Z7582,(R u7 Z305 7)⟩,⟨(R u7 Z1149 7),(R (R Z5279 u107 107) u114 114),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u57 Z2095 57),Z5988,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3380,Z6800,Z3380,Z3380⟩⟩,⟨⟨(R u76 Z481 76),(R Z4912 u107 107),Z7708,(R u76 Z481 76)⟩,⟨(R u28 (R u27 Z1398 27) 28),Z5395,(R u28 (R u27 Z1398 27) 28),(R u28 (R u27 Z1398 27) 28)⟩,⟨(R u126 Z2382 126),Z6200,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3689,Z6884,Z3689,Z3689⟩⟩,⟨⟨(R u71 Z748 71),(R Z5038 u117 117),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1729,Z5600,Z1729,Z1729⟩,⟨Z2655,(R Z6444 u52 52),Z2655,Z2655⟩,⟨Z3880,Z7046,Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4379 u93 93),Z7325,(R u1 Z43 1)⟩,⟨Z1015,(R Z5183 u117 117),Z1015,Z1015⟩,⟨Z1974,(R (R Z5796 u107 107) u114 114),Z1974,Z1974⟩,⟨(R u121 Z2959 121),Z6680,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4604 u107 107),Z7608,(R u71 Z330 71)⟩,⟨Z1204,(R Z5327 u93 93),Z1204,Z1204⟩,⟨Z2180,(R Z6024 u52 52),Z2180,Z2180⟩,⟨Z3445,Z6821,Z3445,Z3445⟩⟩,⟨⟨(R u80 (R u76 Z585 76) 80),(R Z4933 u117 117),Z7776,(R u80 (R u76 Z585 76) 80)⟩,⟨(R u62 (R u30 Z1513 30) 62),(R Z5510 u93 93),(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨(R u63 Z2415 63),Z6244,(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3739,Z6909,Z3739,Z3739⟩⟩,⟨⟨Z811,Z5068,Z811,Z811⟩,⟨(R (R Z1813 u100 100) u107 107),(R Z5623 u107 107),(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨(R Z2714 u114 114),(R Z6488 u52 52),(R Z2714 u114 114),(R Z2714 u114 114)⟩,⟨Z4095,Z7148,Z4095,Z4095⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4412 u93 93),Z7377,(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z1075 u93 93) u117 117),Z5206,(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R u71 Z2012 71),(R Z5832 u117 117),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R (R Z3123 u92 92) u128 128),Z6714,(R (R Z3123 u92 92) u128 128),(R (R Z3123 u92 92) u128 128)⟩⟩,⟨⟨(R u71 Z366 71),Z4654,Z7627,(R u71 Z366 71)⟩,⟨Z1226,(R Z5346 u114 114),Z1226,Z1226⟩,⟨Z2242,Z6076,Z2242,Z2242⟩,⟨Z3522,Z6850,Z3522,Z3522⟩⟩,⟨⟨(R Z646 u93 93),(R Z4969 u93 93),(R Z7796 u52 52),(R Z646 u93 93)⟩,⟨(R (R (R Z1602 u91 91) u93 93) u127 127),(R Z5544 u93 93),(R (R (R Z1602 u91 91) u93 93) u127 127),(R (R (R Z1602 u91 91) u93 93) u127 127)⟩,⟨(R u80 Z2489 80),Z6358,(R u80 Z2489 80),(R u80 Z2489 80)⟩,⟨Z3789,Z6967,Z3789,Z3789⟩⟩,⟨⟨Z879,(R Z5102 u93 93),Z879,Z879⟩,⟨(R (R u36 Z1842 36) u52 52),(R Z5643 u117 117),(R (R u36 Z1842 36) u52 52),(R (R u36 Z1842 36) u52 52)⟩,⟨Z2825,Z6530,Z2825,Z2825⟩,⟨(R Z4166 u114 114),Z7220,(R Z4166 u114 114),(R Z4166 u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4226,Z7262,(R u1 Z15 1)⟩,⟨Z947,(R Z5142 u114 114),Z947,Z947⟩,⟨(R Z1923 u117 117),(R Z5741 u114 114),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R (R Z2903 u52 52) u64 64),Z6614,(R (R Z2903 u52 52) u64 64),(R (R Z2903 u52 52) u64 64)⟩⟩,⟨⟨Z268,Z4464,Z7540,Z268⟩,⟨(R Z1127 u94 94),Z5245,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2070,Z5958,Z2070,Z2070⟩,⟨Z3326,Z6761,Z3326,Z3326⟩⟩,⟨⟨Z459,Z4704,Z7675,Z459⟩,⟨(R (R Z1337 u92 92) u94 94),(R Z5382 u107 107),(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6152,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3653,Z6871,Z3653,Z3653⟩⟩,⟨⟨(R u7 Z719 7),Z5014,(R Z7840 u52 52),(R u7 Z719 7)⟩,⟨(R u65 Z1695 65),(R Z5570 u93 93),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2635 u52 52) u59 59),Z6418,(R (R Z2635 u52 52) u59 59),(R (R Z2635 u52 52) u59 59)⟩,⟨Z3839,Z7013,Z3839,Z3839⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4286,(R Z7281 u52 52),(R u65 Z31 65)⟩,⟨Z982,(R Z5168 u117 117),Z982,Z982⟩,⟨Z1959,(R (R Z5775 u114 114) u117 117),Z1959,Z1959⟩,⟨(R u57 Z2945 57),(R Z6648 u52 52),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4566 u114 114),(R Z7586 u52 52),(R u7 Z317 7)⟩,⟨(R u71 Z1165 71),(R Z5288 u117 117),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 Z2119 121),Z6000,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3386,Z6806,Z3386,Z3386⟩⟩,⟨⟨Z486,(R Z4917 u117 117),Z7718,Z486⟩,⟨(R u28 Z1405 28),Z5400,(R u28 Z1405 28),(R u28 Z1405 28)⟩,⟨(R u126 Z2390 126),Z6208,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3710,Z6889,Z3710,Z3710⟩⟩,⟨⟨(R u80 Z787 80),(R Z5045 u114 114),(R u80 Z787 80),(R u80 Z787 80)⟩,⟨(R Z1760 u100 100),Z5610,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2659,Z6460,Z2659,Z2659⟩,⟨Z3884,Z7089,Z3884,Z3884⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4386 u93 93) u107 107),Z7337,(R u65 Z65 65)⟩,⟨(R Z1021 u92 92),(R Z5188 u117 117),(R Z1021 u92 92),(R Z1021 u92 92)⟩,⟨(R u7 Z1981 7),(R (R Z5804 u107 107) u114 114),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2963 121),Z6688,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z334,(R Z4615 u107 107),Z7614,Z334⟩,⟨Z1209,(R Z5332 u93 93),Z1209,Z1209⟩,⟨Z2187,Z6032,Z2187,Z2187⟩,⟨Z3489,Z6825,Z3489,Z3489⟩⟩,⟨⟨Z599,Z4941,Z7781,Z599⟩,⟨(R u62 (R u30 Z1519 30) 62),(R Z5514 u93 93),(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨(R Z2449 u107 107),Z6264,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3760,Z6913,Z3760,Z3760⟩⟩,⟨⟨(R u65 Z840 65),(R Z5074 u93 93),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1817 u107 107),(R Z5628 u117 117),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R (R Z2718 u100 100) u114 114),Z6504,(R (R Z2718 u100 100) u114 114),(R (R Z2718 u100 100) u114 114)⟩,⟨Z4110,Z7159,Z4110,Z4110⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),Z4427,(R Z7390 u52 52),(R u36 Z160 36)⟩,⟨Z1079,(R (R Z5226 u93 93) u107 107),Z1079,Z1079⟩,⟨(R u71 Z2019 71),(R Z5840 u114 114),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 Z3204 126),Z6724,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u71 Z370 71),Z4662,Z7637,(R u71 Z370 71)⟩,⟨Z1230,Z5350,Z1230,Z1230⟩,⟨(R u36 Z2247 36),Z6086,(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨Z3547,Z6855,Z3547,Z3547⟩⟩,⟨⟨(R Z651 u93 93),(R (R Z4973 u93 93) u114 114),Z7803,(R Z651 u93 93)⟩,⟨Z1606,(R Z5549 u93 93),Z1606,Z1606⟩,⟨(R Z2501 u128 128),Z6372,(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3803,Z6974,Z3803,Z3803⟩⟩,⟨⟨Z892,(R Z5108 u93 93),Z892,Z892⟩,⟨Z1876,(R Z5648 u117 117),Z1876,Z1876⟩,⟨(R u63 Z2834 63),Z6576,(R u63 Z2834 63),(R u63 Z2834 63)⟩,⟨(R Z4174 u117 117),Z7224,(R Z4174 u117 117),(R Z4174 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4239 u117 117),Z7266,(R u65 Z19 65)⟩,⟨Z966,Z5152,Z966,Z966⟩,⟨Z1931,(R Z5754 u107 107),Z1931,Z1931⟩,⟨Z2910,(R Z6622 u52 52),Z2910,Z2910⟩⟩,⟨⟨Z293,Z4528,(R Z7562 u52 52),Z293⟩,⟨(R u7 Z1135 7),(R Z5264 u117 117),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2078 u100 100),Z5968,(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨Z3352,Z6768,Z3352,Z3352⟩⟩,⟨⟨(R u76 Z469 76),(R Z4716 u117 117),Z7686,(R u76 Z469 76)⟩,⟨(R u28 (R u27 Z1344 27) 28),(R (R Z5386 u107 107) u117 117),(R u28 (R u27 Z1344 27) 28),(R u28 (R u27 Z1344 27) 28)⟩,⟨Z2336,Z6172,Z2336,Z2336⟩,⟨Z3663,(R Z6876 u52 52),Z3663,Z3663⟩⟩,⟨⟨(R u7 Z725 7),(R Z5022 u107 107),(R Z7849 u52 52),(R u7 Z725 7)⟩,⟨Z1706,(R (R Z5577 u93 93) u117 117),Z1706,Z1706⟩,⟨Z2642,Z6426,Z2642,Z2642⟩,⟨Z3859,Z7018,Z3859,Z3859⟩⟩⟩,⟨⟨⟨Z35,(R Z4299 u117 117),Z7287,Z35⟩,⟨Z999,Z5173,Z999,Z999⟩,⟨Z1963,(R Z5783 u117 117),Z1963,Z1963⟩,⟨(R u121 Z2951 121),Z6656,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z321 71),Z4583,Z7600,(R u71 Z321 71)⟩,⟨(R u71 Z1172 71),(R Z5300 u114 114),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2138,Z6008,Z2138,Z2138⟩,⟨Z3413,Z6811,Z3413,Z3413⟩⟩,⟨⟨(R (R Z545 u91 91) u107 107),(R Z4923 u93 93),(R Z7728 u52 52),(R (R Z545 u91 91) u107 107)⟩,⟨(R u30 Z1455 30),(R Z5405 u114 114),(R u30 Z1455 30),(R u30 Z1455 30)⟩,⟨Z2396,Z6216,Z2396,Z2396⟩,⟨Z3718,Z6894,Z3718,Z3718⟩⟩,⟨⟨(R u80 (R u76 Z795 76) 80),(R Z5052 u117 117),(R u80 (R u76 Z795 76) 80),(R u80 (R u76 Z795 76) 80)⟩,⟨(R (R Z1764 u100 100) u114 114),Z5614,(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,⟨Z2663,Z6468,Z2663,Z2663⟩,⟨Z4058,(R Z7105 u52 52),Z4058,Z4058⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4391 u93 93),Z7364,(R u65 Z69 65)⟩,⟨Z1038,Z5197,Z1038,Z1038⟩,⟨(R u7 Z1990 7),(R Z5817 u114 114),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6698,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u7 Z340 7),Z4632,Z7618,(R u7 Z340 7)⟩,⟨Z1215,(R (R Z5336 u93 93) u117 117),Z1215,Z1215⟩,⟨Z2196,Z6048,Z2196,Z2196⟩,⟨Z3500,Z6833,Z3500,Z3500⟩⟩,⟨⟨Z611,Z4945,(R Z7785 u52 52),Z611⟩,⟨(R u63 Z1557 63),(R Z5518 u93 93),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R (R Z2453 u107 107) u127 127),Z6276,(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,⟨Z3775,Z6926,Z3775,Z3775⟩⟩,⟨⟨(R u65 Z849 65),(R Z5079 u107 107),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u36 Z1823 36),Z5633,(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨(R (R Z2740 u54 54) u61 61),Z6512,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z4124,Z7181,Z4124,Z4124⟩⟩⟩,⟨⟨⟨(R Z190 u100 100),Z4442,Z7493,(R Z190 u100 100)⟩,⟨Z1088,(R Z5230 u93 93),Z1088,Z1088⟩,⟨Z2024,(R Z5848 u117 117),Z2024,Z2024⟩,⟨(R u63 Z3231 63),Z6735,(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4674 u114 114),Z7655,(R u1 Z398 1)⟩,⟨Z1234,(R Z5367 u114 114),Z1234,Z1234⟩,⟨Z2254,Z6100,Z2254,Z2254⟩,⟨Z3582,Z6859,Z3582,Z3582⟩⟩,⟨⟨(R u80 Z679 80),(R Z4977 u93 93),(R Z7810 u52 52),(R u80 Z679 80)⟩,⟨(R u80 Z1640 80),(R (R Z5554 u93 93) u107 107),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u57 Z2518 57),Z6382,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3821,Z6979,Z3821,Z3821⟩⟩,⟨⟨Z907,(R Z5112 u93 93),Z907,Z907⟩,⟨Z1893,(R Z5717 u107 107),Z1893,Z1893⟩,⟨Z2857,Z6586,Z2857,Z2857⟩,⟨Z4182,Z7232,Z4182,Z4182⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4259 u93 93),(R Z7270 u52 52),(R u65 Z23 65)⟩,⟨Z970,(R Z5158 u107 107),Z970,Z970⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z5759 u107 107),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z2917,Z6632,Z2917,Z2917⟩⟩,⟨⟨Z297,(R Z4539 u117 117),(R Z7576 u52 52),Z297⟩,⟨(R u7 Z1143 7),Z5274,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2082 u100 100),Z5980,(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨Z3372,(R Z6777 u52 52),Z3372,Z3372⟩⟩,⟨⟨Z476,Z4905,(R Z7703 u52 52),Z476⟩,⟨(R u27 Z1358 27),(R Z5391 u114 114),(R u27 Z1358 27),(R u27 Z1358 27)⟩,⟨Z2346,Z6184,Z2346,Z2346⟩,⟨Z3672,Z6880,Z3672,Z3672⟩⟩,⟨⟨(R u80 (R u71 Z740 71) 80),(R Z5026 u107 107),(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨Z1720,(R (R Z5582 u93 93) u117 117),Z1720,Z1720⟩,⟨Z2647,Z6434,Z2647,Z2647⟩,⟨Z3863,(R Z7025 u52 52),Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4369 u93 93),Z7314,(R u1 Z39 1)⟩,⟨Z1006,(R Z5178 u114 114),Z1006,Z1006⟩,⟨Z1969,(R (R Z5790 u107 107) u114 114),Z1969,Z1969⟩,⟨(R u121 Z2955 121),Z6672,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4595 u107 107),Z7604,(R u71 Z326 71)⟩,⟨Z1197,Z5305,Z1197,Z1197⟩,⟨(R (R Z2161 u46 46) u58 58),Z6016,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3425,Z6815,Z3425,Z3425⟩⟩,⟨⟨(R u80 (R u76 Z577 76) 80),(R Z4928 u107 107),Z7771,(R u80 (R u76 Z577 76) 80)⟩,⟨(R u62 (R u30 Z1504 30) 62),Z5410,(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,⟨(R u63 Z2407 63),(R Z6226 u52 52),(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3733,Z6898,Z3733,Z3733⟩⟩,⟨⟨(R u80 (R u76 Z801 76) 80),Z5060,(R u80 (R u76 Z801 76) 80),(R u80 (R u76 Z801 76) 80)⟩,⟨Z1777,(R (R Z5619 u107 107) u114 114),Z1777,Z1777⟩,⟨Z2699,Z6478,Z2699,Z2699⟩,⟨Z4070,Z7127,Z4070,Z4070⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4403 u93 93),Z7371,(R u7 (R u1 Z99 1) 7)⟩,⟨Z1049,(R Z5202 u114 114),Z1049,Z1049⟩,⟨(R u7 Z1996 7),(R (R Z5824 u114 114) u117 117),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3105,Z6708,Z3105,Z3105⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),Z4643,Z7622,(R u80 (R u71 Z362 71) 80)⟩,⟨Z1221,Z5342,Z1221,Z1221⟩,⟨(R Z2210 u59 59),Z6060,(R Z2210 u59 59),(R Z2210 u59 59)⟩,⟨Z3506,(R Z6837 u52 52),Z3506,Z3506⟩⟩,⟨⟨Z621,Z4949,Z7791,Z621⟩,⟨(R u63 (R u27 Z1566 27) 63),(R Z5537 u93 93),(R u63 (R u27 Z1566 27) 63),(R u63 (R u27 Z1566 27) 63)⟩,⟨(R (R (R Z2480 u16 16) u46 46) u64 64),Z6292,(R (R (R Z2480 u16 16) u46 46) u64 64),(R (R (R Z2480 u16 16) u46 46) u64 64)⟩,⟨Z3782,Z6955,Z3782,Z3782⟩⟩,⟨⟨(R u65 Z856 65),Z5083,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u36 Z1831 36),(R Z5638 u114 114),(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R u126 Z2812 126),Z6520,(R u126 Z2812 126),(R u126 Z2812 126)⟩,⟨Z4139,Z7209,Z4139,Z4139⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4451,Z7506,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1108,Z5236,Z1108,Z1108⟩,⟨(R u36 Z2042 36),(R (R Z5858 u114 114) u117 117),(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨Z3317,Z6751,Z3317,Z3317⟩⟩,⟨⟨(R u65 Z418 65),(R Z4686 u114 114),Z7659,(R u65 Z418 65)⟩,⟨(R u121 Z1270 121),(R Z5373 u107 107),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u76 Z2281 76),Z6124,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3589,Z6863,Z3589,Z3589⟩⟩,⟨⟨Z687,(R Z4985 u114 114),Z7823,Z687⟩,⟨(R u1 Z1666 1),(R Z5559 u93 93),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R Z6394 u52 52),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3827,Z6988,Z3827,Z3827⟩⟩,⟨⟨(R Z914 u114 114),Z5119,(R Z914 u114 114),(R Z914 u114 114)⟩,⟨Z1898,(R Z5723 u107 107),Z1898,Z1898⟩,⟨(R Z2874 u117 117),(R Z6596 u52 52),(R Z2874 u117 117),(R Z2874 u117 117)⟩,⟨Z4192,Z7244,Z4192,Z4192⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4221,Z7259,(R u1 Z7 1)⟩,⟨(R u27 Z932 27),Z5125,(R u27 Z932 27),(R u27 Z932 27)⟩,⟨(R Z1920 u117 117),Z5736,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨Z2888,Z6606,Z2888,Z2888⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4459,Z7531,(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1123 u94 94),Z5242,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2058,(R Z5869 u117 117),Z2058,Z2058⟩,⟨Z3322,Z6758,Z3322,Z3322⟩⟩,⟨⟨(R u65 Z431 65),Z4700,Z7672,(R u65 Z431 65)⟩,⟨(R u28 Z1302 28),(R Z5378 u117 117),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2310,Z6144,Z2310,Z2310⟩,⟨Z3645,Z6868,Z3645,Z3645⟩⟩,⟨⟨(R Z703 u94 94),Z5005,(R Z7830 u52 52),(R Z703 u94 94)⟩,⟨(R u65 Z1689 65),(R Z5564 u93 93),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2625,Z6408,Z2625,Z2625⟩,⟨Z3833,Z7010,Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4278 u107 107),(R Z7276 u52 52),(R u65 Z28 65)⟩,⟨Z976,(R Z5163 u107 107),Z976,Z976⟩,⟨Z1954,(R Z5770 u117 117),Z1954,Z1954⟩,⟨(R Z2928 u128 128),Z6642,(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4554 u107 107),Z7583,(R u7 Z306 7)⟩,⟨(R u71 Z1158 71),(R Z5280 u107 107),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u57 Z2100 57),Z5994,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3382,Z6801,Z3382,Z3382⟩⟩,⟨⟨(R u76 Z482 76),Z4913,Z7712,(R u76 Z482 76)⟩,⟨(R u28 (R u27 Z1399 27) 28),(R Z5397 u114 114),(R u28 (R u27 Z1399 27) 28),(R u28 (R u27 Z1399 27) 28)⟩,⟨(R u126 Z2384 126),Z6202,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3696,Z6885,Z3696,Z3696⟩⟩,⟨⟨(R u71 Z749 71),Z5039,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1743,Z5606,Z1743,Z1743⟩,⟨Z2656,Z6446,Z2656,Z2656⟩,⟨Z3881,Z7047,Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4380 u93 93),Z7326,(R u1 Z44 1)⟩,⟨(R Z1017 u92 92),Z5184,(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨Z1975,(R (R Z5798 u107 107) u117 117),Z1975,Z1975⟩,⟨(R u121 Z2960 121),(R Z6682 u52 52),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4608 u107 107) u117 117),Z7609,(R u71 Z331 71)⟩,⟨Z1205,(R Z5329 u93 93),Z1205,Z1205⟩,⟨Z2183,Z6026,Z2183,Z2183⟩,⟨Z3446,Z6822,Z3446,Z3446⟩⟩,⟨⟨(R u76 Z587 76),Z4935,Z7777,(R u76 Z587 76)⟩,⟨(R u62 (R u30 Z1515 30) 62),(R Z5511 u93 93),(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨(R u63 Z2417 63),Z6248,(R u63 Z2417 63),(R u63 Z2417 63)⟩,⟨Z3756,Z6910,Z3756,Z3756⟩⟩,⟨⟨(R u1 Z814 1),(R Z5069 u117 117),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1814 u100 100),Z5625,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R (R Z2715 u100 100) u114 114),Z6492,(R (R Z2715 u100 100) u114 114),(R (R Z2715 u100 100) u114 114)⟩,⟨Z4096,(R Z7150 u52 52),Z4096,Z4096⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4414 u93 93),Z7383,(R u71 (R u65 Z126 65) 71)⟩,⟨Z1076,(R Z5222 u93 93),Z1076,Z1076⟩,⟨(R u71 Z2013 71),(R Z5833 u117 117),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6718,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u71 Z367 71),Z4655,(R Z7628 u52 52),(R u71 Z367 71)⟩,⟨Z1227,Z5347,Z1227,Z1227⟩,⟨Z2243,Z6080,Z2243,Z2243⟩,⟨Z3524,Z6851,Z3524,Z3524⟩⟩,⟨⟨Z647,(R (R Z4970 u93 93) u107 107),Z7798,Z647⟩,⟨(R (R Z1603 u93 93) u127 127),(R (R Z5545 u93 93) u114 114),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨(R u80 Z2493 80),Z6360,(R u80 Z2493 80),(R u80 Z2493 80)⟩,⟨Z3791,Z6968,Z3791,Z3791⟩⟩,⟨⟨Z882,(R Z5104 u93 93),Z882,Z882⟩,⟨(R (R u36 Z1843 36) u52 52),Z5644,(R (R u36 Z1843 36) u52 52),(R (R u36 Z1843 36) u52 52)⟩,⟨Z2826,Z6532,Z2826,Z2826⟩,⟨Z4170,Z7221,Z4170,Z4170⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4231 u114 114),(R Z7263 u52 52),(R u1 Z16 1)⟩,⟨Z950,Z5146,Z950,Z950⟩,⟨Z1924,(R Z5748 u117 117),Z1924,Z1924⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),Z6616,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z269,Z4514,Z7542,Z269⟩,⟨(R Z1128 u94 94),Z5258,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2071,Z5960,Z2071,Z2071⟩,⟨Z3335,(R Z6762 u52 52),Z3335,Z3335⟩⟩,⟨⟨(R Z461 u12 12),(R Z4709 u117 117),Z7677,(R Z461 u12 12)⟩,⟨(R Z1339 u94 94),(R Z5383 u107 107),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6154,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3656,Z6873,Z3656,Z3656⟩⟩,⟨⟨(R u7 Z720 7),(R Z5015 u114 114),(R Z7844 u52 52),(R u7 Z720 7)⟩,⟨(R u65 Z1698 65),(R (R (R Z5573 u93 93) u114 114) u117 117),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2637 u52 52) u59 59),Z6420,(R (R Z2637 u52 52) u59 59),(R (R Z2637 u52 52) u59 59)⟩,⟨Z3840,Z7015,Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4291 u114 114),Z7283,(R u65 Z32 65)⟩,⟨(R u28 Z984 28),Z5169,(R u28 Z984 28),(R u28 Z984 28)⟩,⟨Z1960,(R Z5777 u114 114),Z1960,Z1960⟩,⟨(R (R (R (R u57 Z2948 57) u58 58) u59 59) u61 61),Z6650,(R (R (R (R u57 Z2948 57) u58 58) u59 59) u61 61),(R (R (R (R u57 Z2948 57) u58 58) u59 59) u61 61)⟩⟩,⟨⟨(R u71 Z318 71),Z4570,Z7597,(R u71 Z318 71)⟩,⟨(R u71 Z1167 71),(R Z5292 u114 114),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2126 121),Z6002,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3388,Z6807,Z3388,Z3388⟩⟩,⟨⟨Z491,Z4918,Z7720,Z491⟩,⟨(R u28 Z1407 28),Z5401,(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨(R u126 Z2391 126),Z6210,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3712,Z6890,Z3712,Z3712⟩⟩,⟨⟨(R u80 (R u76 Z790 76) 80),(R Z5047 u117 117),(R u80 (R u76 Z790 76) 80),(R u80 (R u76 Z790 76) 80)⟩,⟨(R (R Z1761 u100 100) u114 114),(R Z5611 u114 114),(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,⟨Z2660,Z6462,Z2660,Z2660⟩,⟨Z3885,Z7101,Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4387 u93 93) u107 107),Z7338,(R u65 Z66 65)⟩,⟨(R Z1022 u92 92),Z5190,(R Z1022 u92 92),(R Z1022 u92 92)⟩,⟨(R u7 Z1984 7),(R (R Z5805 u107 107) u114 114),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2964 121),Z6690,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u7 Z335 7),Z4623,Z7615,(R u7 Z335 7)⟩,⟨Z1210,(R Z5333 u93 93),Z1210,Z1210⟩,⟨Z2188,Z6036,Z2188,Z2188⟩,⟨Z3491,(R Z6827 u52 52),Z3491,Z3491⟩⟩,⟨⟨Z602,Z4942,Z7782,Z602⟩,⟨(R u62 (R u30 Z1520 30) 62),(R (R Z5515 u93 93) u114 114),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨(R (R Z2450 u107 107) u127 127),Z6268,(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,⟨Z3761,(R Z6915 u52 52),Z3761,Z3761⟩⟩,⟨⟨(R u65 Z843 65),Z5075,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u36 Z1819 36),Z5629,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨Z2731,Z6506,Z2731,Z2731⟩,⟨Z4114,(R Z7165 u52 52),Z4114,Z4114⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z4434 u107 107),Z7392,(R Z162 u12 12)⟩,⟨(R u30 Z1081 30),(R Z5227 u93 93),(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨(R u71 Z2021 71),(R Z5841 u114 114),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u126 Z3205 126),Z6725,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z387,Z4666,Z7639,Z387⟩,⟨Z1231,Z5363,Z1231,Z1231⟩,⟨Z2248,Z6092,Z2248,Z2248⟩,⟨Z3548,Z6856,Z3548,Z3548⟩⟩,⟨⟨Z652,(R Z4974 u93 93),Z7804,Z652⟩,⟨(R u30 Z1608 30),(R (R Z5551 u93 93) u107 107),(R u30 Z1608 30),(R u30 Z1608 30)⟩,⟨Z2507,Z6374,Z2507,Z2507⟩,⟨Z3805,Z6975,Z3805,Z3805⟩⟩,⟨⟨Z895,(R (R Z5109 u93 93) u114 114),Z895,Z895⟩,⟨Z1879,Z5650,Z1879,Z1879⟩,⟨(R u63 Z2836 63),Z6578,(R u63 Z2836 63),(R u63 Z2836 63)⟩,⟨(R Z4176 u117 117),(R Z7225 u52 52),(R Z4176 u117 117),(R Z4176 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4240 u117 117),Z7267,(R u65 Z20 65)⟩,⟨(R Z967 u91 91),(R Z5153 u117 117),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1937,(R (R Z5755 u107 107) u114 114),Z1937,Z1937⟩,⟨Z2911,(R Z6624 u52 52),Z2911,Z2911⟩⟩,⟨⟨Z294,(R Z4530 u114 114),(R Z7566 u52 52),Z294⟩,⟨(R u7 Z1137 7),Z5266,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2079 u100 100),Z5974,(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨Z3353,Z6772,Z3353,Z3353⟩⟩,⟨⟨(R u76 Z470 76),Z4722,Z7699,(R u76 Z470 76)⟩,⟨(R u28 (R u27 Z1346 27) 28),(R Z5387 u107 107),(R u28 (R u27 Z1346 27) 28),(R u28 (R u27 Z1346 27) 28)⟩,⟨Z2342,Z6178,Z2342,Z2342⟩,⟨Z3666,Z6877,Z3666,Z3666⟩⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R (R Z5023 u107 107) u114 114),(R Z7851 u52 52),(R u80 (R u71 Z733 71) 80)⟩,⟨Z1712,(R Z5578 u93 93),Z1712,Z1712⟩,⟨Z2644,Z6428,Z2644,Z2644⟩,⟨Z3860,Z7022,Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4303,(R Z7288 u52 52),(R u1 Z36 1)⟩,⟨Z1000,(R Z5174 u117 117),Z1000,Z1000⟩,⟨Z1965,(R Z5784 u117 117),Z1965,Z1965⟩,⟨(R u121 Z2952 121),Z6660,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 Z322 71),Z4584,Z7601,(R u71 Z322 71)⟩,⟨(R u71 Z1174 71),(R Z5301 u114 114),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2151,Z6010,Z2151,Z2151⟩,⟨Z3415,Z6812,Z3415,Z3415⟩⟩,⟨⟨(R u80 (R u76 Z573 76) 80),Z4924,(R Z7732 u52 52),(R u80 (R u76 Z573 76) 80)⟩,⟨Z1461,(R Z5406 u114 114),Z1461,Z1461⟩,⟨Z2401,Z6218,Z2401,Z2401⟩,⟨Z3719,Z6895,Z3719,Z3719⟩⟩,⟨⟨(R u80 (R u76 Z796 76) 80),Z5054,(R u80 (R u76 Z796 76) 80),(R u80 (R u76 Z796 76) 80)⟩,⟨Z1765,Z5615,Z1765,Z1765⟩,⟨Z2664,Z6472,Z2664,Z2664⟩,⟨Z4059,Z7107,Z4059,Z4059⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4392 u93 93),Z7365,(R u65 Z70 65)⟩,⟨Z1044,Z5198,Z1044,Z1044⟩,⟨(R u7 Z1992 7),(R Z5819 u117 117),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z3046 121),Z6700,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4633 u117 117),Z7619,(R u7 Z341 7)⟩,⟨Z1217,(R Z5337 u93 93),Z1217,Z1217⟩,⟨Z2198,Z6050,Z2198,Z2198⟩,⟨Z3501,Z6834,Z3501,Z3501⟩⟩,⟨⟨Z615,(R Z4946 u114 114),Z7787,Z615⟩,⟨(R u63 (R u27 Z1560 27) 63),(R Z5519 u93 93),(R u63 (R u27 Z1560 27) 63),(R u63 (R u27 Z1560 27) 63)⟩,⟨Z2454,Z6280,Z2454,Z2454⟩,⟨Z3776,Z6927,Z3776,Z3776⟩⟩,⟨⟨(R u65 Z851 65),Z5080,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u36 Z1825 36),(R Z5634 u117 117),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R (R Z2741 u54 54) u61 61),Z6514,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨(R Z4134 u93 93),Z7182,(R Z4134 u93 93),(R Z4134 u93 93)⟩⟩⟩,⟨⟨⟨Z194,Z4443,Z7495,Z194⟩,⟨Z1103,(R (R Z5231 u93 93) u117 117),Z1103,Z1103⟩,⟨Z2030,Z5850,Z2030,Z2030⟩,⟨(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64),Z6741,(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64),(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u1 Z404 1),(R Z4675 u114 114),Z7656,(R u1 Z404 1)⟩,⟨Z1235,Z5368,Z1235,Z1235⟩,⟨(R u36 Z2256 36),Z6104,(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨Z3583,Z6860,Z3583,Z3583⟩⟩,⟨⟨(R u80 Z680 80),Z4981,Z7812,(R u80 Z680 80)⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z5555 u93 93) u107 107) u117 117),(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,⟨(R u57 Z2521 57),Z6384,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3823,Z6981,Z3823,Z3823⟩⟩,⟨⟨Z911,(R Z5113 u93 93),Z911,Z911⟩,⟨Z1894,(R Z5718 u107 107),Z1894,Z1894⟩,⟨Z2858,Z6588,Z2858,Z2858⟩,⟨Z4183,Z7239,Z4183,Z4183⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4260 u93 93),Z7272,(R u65 Z24 65)⟩,⟨Z971,(R (R Z5159 u107 107) u114 114),Z971,Z971⟩,⟨(R (R Z1949 u46 46) u54 54),Z5761,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2920,Z6634,Z2920,Z2920⟩⟩,⟨⟨Z298,Z4543,Z7579,Z298⟩,⟨(R u7 Z1145 7),Z5275,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2083,Z5982,Z2083,Z2083⟩,⟨Z3373,Z6778,Z3373,Z3373⟩⟩,⟨⟨(R u76 Z478 76),(R Z4907 u93 93),Z7705,(R u76 Z478 76)⟩,⟨(R (R u27 Z1367 27) u59 59),Z5392,(R (R u27 Z1367 27) u59 59),(R (R u27 Z1367 27) u59 59)⟩,⟨Z2347,Z6188,Z2347,Z2347⟩,⟨Z3674,(R Z6881 u52 52),Z3674,Z3674⟩⟩,⟨⟨(R u71 Z742 71),(R Z5027 u107 107),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u36 Z1723 36),(R Z5584 u93 93),(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨Z2649,Z6436,Z2649,Z2649⟩,⟨Z3866,Z7026,Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4370 u93 93),Z7321,(R u1 Z40 1)⟩,⟨Z1008,(R (R Z5179 u114 114) u117 117),Z1008,Z1008⟩,⟨Z1971,(R (R Z5792 u107 107) u117 117),Z1971,Z1971⟩,⟨(R u121 Z2956 121),Z6674,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4598 u107 107) u114 114),Z7605,(R u71 Z327 71)⟩,⟨Z1198,(R Z5307 u117 117),Z1198,Z1198⟩,⟨(R (R Z2162 u46 46) u58 58),Z6018,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3427,(R Z6816 u52 52),Z3427,Z3427⟩⟩,⟨⟨(R u80 (R u76 Z579 76) 80),Z4930,Z7772,(R u80 (R u76 Z579 76) 80)⟩,⟨(R u62 (R u30 Z1507 30) 62),(R Z5412 u117 117),(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨(R u63 Z2411 63),(R Z6228 u52 52),(R u63 Z2411 63),(R u63 Z2411 63)⟩,⟨Z3735,(R Z6899 u52 52),Z3735,Z3735⟩⟩,⟨⟨(R u80 (R u76 Z802 76) 80),Z5063,(R u80 (R u76 Z802 76) 80),(R u80 (R u76 Z802 76) 80)⟩,⟨Z1782,(R Z5620 u107 107),Z1782,Z1782⟩,⟨Z2701,Z6480,Z2701,Z2701⟩,⟨Z4071,Z7139,Z4071,Z4071⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4407 u93 93) u117 117),Z7372,(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1072 u117 117),Z5203,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u7 Z1997 7),(R Z5826 u114 114),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R Z3119 u92 92) u128 128),(R Z6710 u52 52),(R (R Z3119 u92 92) u128 128),(R (R Z3119 u92 92) u128 128)⟩⟩,⟨⟨(R u71 Z363 71),Z4644,Z7623,(R u71 Z363 71)⟩,⟨Z1222,(R Z5343 u107 107),Z1222,Z1222⟩,⟨(R Z2212 u59 59),Z6068,(R Z2212 u59 59),(R Z2212 u59 59)⟩,⟨Z3517,Z6838,Z3517,Z3517⟩⟩,⟨⟨Z623,Z4950,(R Z7792 u52 52),Z623⟩,⟨(R u63 Z1569 63),(R (R Z5538 u93 93) u117 117),(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨(R u80 Z2484 80),Z6350,(R u80 Z2484 80),(R u80 Z2484 80)⟩,⟨Z3784,Z6960,Z3784,Z3784⟩⟩,⟨⟨Z864,(R Z5084 u117 117),Z864,Z864⟩,⟨(R u36 Z1833 36),(R (R Z5639 u114 114) u117 117),(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R u126 Z2813 126),Z6524,(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨Z4150,(R Z7213 u52 52),Z4150,Z4150⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4453 u117 117),Z7508,(R u7 (R u1 Z207 1) 7)⟩,⟨Z1114,Z5237,Z1114,Z1114⟩,⟨Z2044,(R Z5860 u114 114),Z2044,Z2044⟩,⟨Z3318,Z6753,Z3318,Z3318⟩⟩,⟨⟨(R u65 Z424 65),(R Z4693 u117 117),Z7661,(R u65 Z424 65)⟩,⟨(R u121 Z1271 121),Z5374,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u76 Z2284 76),Z6128,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3613,Z6864,Z3613,Z3613⟩⟩,⟨⟨(R u80 Z689 80),Z4986,Z7824,(R u80 Z689 80)⟩,⟨(R u1 Z1672 1),(R (R Z5560 u93 93) u114 114),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2583 u52 52) u54 54),(R Z6396 u52 52),(R (R Z2583 u52 52) u54 54),(R (R Z2583 u52 52) u54 54)⟩,⟨Z3828,Z7001,Z3828,Z3828⟩⟩,⟨⟨(R Z915 u114 114),Z5120,(R Z915 u114 114),(R Z915 u114 114)⟩,⟨Z1899,Z5725,Z1899,Z1899⟩,⟨(R (R Z2875 u117 117) u127 127),Z6598,(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩,⟨(R Z4199 u93 93),(R Z7246 u52 52),(R Z4199 u93 93),(R Z4199 u93 93)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4222,Z7260,(R u1 Z10 1)⟩,⟨(R u27 Z935 27),Z5138,(R u27 Z935 27),(R u27 Z935 27)⟩,⟨(R Z1921 u117 117),(R Z5738 u114 114),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),Z6610,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z247,Z4462,Z7533,Z247⟩,⟨(R Z1124 u94 94),(R Z5243 u117 117),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2059,Z5954,Z2059,Z2059⟩,⟨Z3324,Z6759,Z3324,Z3324⟩⟩,⟨⟨Z436,Z4702,Z7673,Z436⟩,⟨Z1322,Z5379,Z1322,Z1322⟩,⟨(R (R Z2316 u46 46) u61 61),Z6148,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3647,Z6869,Z3647,Z3647⟩⟩,⟨⟨Z705,Z5010,Z7834,Z705⟩,⟨(R u65 Z1692 65),(R (R Z5566 u93 93) u114 114),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2632,Z6414,Z2632,Z2632⟩,⟨Z3835,Z7011,Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4282,Z7278,(R u65 Z29 65)⟩,⟨(R u28 Z978 28),(R Z5166 u114 114),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨Z1956,Z5771,Z1956,Z1956⟩,⟨(R Z2929 u128 128),Z6644,(R Z2929 u128 128),(R Z2929 u128 128)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4555 u107 107),Z7584,(R u7 Z315 7)⟩,⟨(R u71 Z1161 71),(R Z5283 u107 107),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 Z2115 121),Z5996,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3384,Z6802,Z3384,Z3384⟩⟩,⟨⟨Z483,Z4914,Z7713,Z483⟩,⟨(R u28 (R u27 Z1401 27) 28),Z5398,(R u28 (R u27 Z1401 27) 28),(R u28 (R u27 Z1401 27) 28)⟩,⟨(R u126 Z2386 126),Z6204,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3707,Z6887,Z3707,Z3707⟩⟩,⟨⟨(R u71 Z751 71),Z5040,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1756,(R Z5608 u107 107),Z1756,Z1756⟩,⟨Z2657,Z6448,Z2657,Z2657⟩,⟨Z3882,(R Z7051 u52 52),Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4383 u93 93),Z7329,(R u65 Z62 65)⟩,⟨(R Z1018 u92 92),Z5185,(R Z1018 u92 92),(R Z1018 u92 92)⟩,⟨Z1976,(R Z5799 u107 107),Z1976,Z1976⟩,⟨(R u121 Z2961 121),(R Z6684 u52 52),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4610 u107 107),(R Z7610 u52 52),(R u71 Z332 71)⟩,⟨Z1206,(R Z5330 u93 93),Z1206,Z1206⟩,⟨Z2185,Z6028,Z2185,Z2185⟩,⟨Z3447,Z6823,Z3447,Z3447⟩⟩,⟨⟨(R u80 (R u76 Z590 76) 80),(R Z4938 u93 93),Z7778,(R u80 (R u76 Z590 76) 80)⟩,⟨(R u62 (R u30 Z1516 30) 62),(R (R Z5512 u93 93) u107 107),(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨Z2429,Z6252,Z2429,Z2429⟩,⟨Z3758,Z6911,Z3758,Z3758⟩⟩,⟨⟨(R u1 Z817 1),Z5070,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R Z1815 u100 100) u107 107),(R Z5626 u114 114),(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨(R (R Z2716 u100 100) u114 114),Z6500,(R (R Z2716 u100 100) u114 114),(R (R Z2716 u100 100) u114 114)⟩,⟨Z4102,Z7152,Z4102,Z4102⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4415 u93 93),Z7384,(R u71 (R u65 Z127 65) 71)⟩,⟨Z1077,(R Z5224 u93 93),Z1077,Z1077⟩,⟨(R u71 Z2016 71),(R Z5838 u114 114),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 Z3197 126),Z6720,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),Z4656,(R Z7630 u52 52),(R u80 (R u71 Z368 71) 80)⟩,⟨Z1228,(R Z5348 u117 117),Z1228,Z1228⟩,⟨(R u36 Z2244 36),Z6082,(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨Z3545,Z6852,Z3545,Z3545⟩⟩,⟨⟨(R Z649 u93 93),(R Z4971 u93 93),Z7799,(R Z649 u93 93)⟩,⟨(R (R Z1604 u91 91) u127 127),(R Z5546 u93 93),(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,⟨(R u80 Z2495 80),Z6368,(R u80 Z2495 80),(R u80 Z2495 80)⟩,⟨Z3792,(R Z6969 u52 52),Z3792,Z3792⟩⟩,⟨⟨Z885,(R (R Z5106 u93 93) u107 107),Z885,Z885⟩,⟨(R (R u36 Z1844 36) u52 52),Z5645,(R (R u36 Z1844 36) u52 52),(R (R u36 Z1844 36) u52 52)⟩,⟨(R u63 Z2827 63),Z6572,(R u63 Z2827 63),(R u63 Z2827 63)⟩,⟨Z4171,Z7222,Z4171,Z4171⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4234,Z7264,(R u1 Z17 1)⟩,⟨Z956,Z5150,Z956,Z956⟩,⟨Z1925,Z5750,Z1925,Z1925⟩,⟨Z2905,Z6618,Z2905,Z2905⟩⟩,⟨⟨Z270,(R Z4518 u107 107),Z7546,Z270⟩,⟨Z1129,(R Z5259 u107 107),Z1129,Z1129⟩,⟨Z2072,Z5962,Z2072,Z2072⟩,⟨Z3339,Z6763,Z3339,Z3339⟩⟩,⟨⟨(R Z462 u12 12),(R Z4711 u117 117),(R Z7683 u52 52),(R Z462 u12 12)⟩,⟨(R (R Z1340 u92 92) u94 94),(R (R Z5384 u107 107) u114 114),(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨(R Z2321 u61 61),Z6160,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3658,Z6874,Z3658,Z3658⟩⟩,⟨⟨(R u7 Z722 7),Z5016,(R Z7846 u52 52),(R u7 Z722 7)⟩,⟨(R u65 Z1700 65),(R (R Z5574 u93 93) u114 114),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2639 u59 59),Z6422,(R Z2639 u59 59),(R Z2639 u59 59)⟩,⟨Z3854,Z7016,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4294,Z7284,(R u65 Z33 65)⟩,⟨(R u28 Z987 28),Z5170,(R u28 Z987 28),(R u28 Z987 28)⟩,⟨Z1961,(R Z5779 u117 117),Z1961,Z1961⟩,⟨(R u121 Z2949 121),Z6652,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 Z319 71),Z4571,Z7598,(R u71 Z319 71)⟩,⟨(R u71 Z1169 71),Z5296,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2128 121),Z6004,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3390,Z6809,Z3390,Z3390⟩⟩,⟨⟨Z493,Z4919,Z7722,Z493⟩,⟨(R u28 Z1409 28),(R Z5403 u114 114),(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨(R u126 Z2393 126),Z6212,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3713,Z6892,Z3713,Z3713⟩⟩,⟨⟨(R u80 (R u76 Z791 76) 80),Z5048,(R u80 (R u76 Z791 76) 80),(R u80 (R u76 Z791 76) 80)⟩,⟨(R (R Z1762 u100 100) u114 114),Z5612,(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨Z2661,Z6464,Z2661,Z2661⟩,⟨Z4050,Z7102,Z4050,Z4050⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4388 u93 93) u107 107),Z7347,(R u65 Z67 65)⟩,⟨Z1023,(R Z5194 u93 93),Z1023,Z1023⟩,⟨(R u7 Z1986 7),(R (R Z5811 u107 107) u117 117),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6692,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u7 Z337 7),Z4630,(R Z7616 u52 52),(R u7 Z337 7)⟩,⟨Z1212,(R (R Z5334 u93 93) u114 114),Z1212,Z1212⟩,⟨Z2193,Z6040,Z2193,Z2193⟩,⟨Z3495,Z6831,Z3495,Z3495⟩⟩,⟨⟨Z606,(R Z4943 u107 107),Z7783,Z606⟩,⟨Z1553,(R Z5516 u93 93),Z1553,Z1553⟩,⟨(R Z2451 u127 127),Z6270,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3762,Z6920,Z3762,Z3762⟩⟩,⟨⟨(R u65 Z845 65),Z5077,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u36 Z1820 36),Z5630,(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨Z2735,Z6508,Z2735,Z2735⟩,⟨Z4121,(R Z7168 u52 52),Z4121,Z4121⟩⟩⟩,⟨⟨⟨(R u76 Z181 76),(R Z4435 u107 107),(R Z7393 u52 52),(R u76 Z181 76)⟩,⟨Z1082,(R Z5228 u93 93),Z1082,Z1082⟩,⟨(R u71 Z2022 71),Z5844,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u126 Z3207 126),Z6726,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u1 Z389 1),Z4667,Z7652,(R u1 Z389 1)⟩,⟨Z1232,Z5365,Z1232,Z1232⟩,⟨(R u36 Z2250 36),(R Z6094 u52 52),(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨Z3550,Z6857,Z3550,Z3550⟩⟩,⟨⟨Z657,(R (R Z4975 u93 93) u117 117),Z7808,Z657⟩,⟨(R u28 Z1611 28),(R (R Z5552 u93 93) u107 107),(R u28 Z1611 28),(R u28 Z1611 28)⟩,⟨(R u57 Z2509 57),Z6376,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3808,Z6976,Z3808,Z3808⟩⟩,⟨⟨Z901,(R Z5110 u93 93),Z901,Z901⟩,⟨Z1885,Z5712,Z1885,Z1885⟩,⟨(R u63 Z2839 63),Z6580,(R u63 Z2839 63),(R u63 Z2839 63)⟩,⟨Z4178,Z7226,Z4178,Z4178⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4248,Z7268,(R u65 Z21 65)⟩,⟨(R Z968 u91 91),Z5154,(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R (R Z1945 u46 46) u54 54),(R (R Z5757 u107 107) u117 117),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z2914,Z6626,Z2914,Z2914⟩⟩,⟨⟨Z295,(R Z4531 u114 114),Z7572,Z295⟩,⟨(R u7 Z1139 7),(R Z5268 u107 107),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2080,Z5976,Z2080,Z2080⟩,⟨Z3355,Z6773,Z3355,Z3355⟩⟩,⟨⟨Z472,Z4724,Z7700,Z472⟩,⟨(R u28 (R u27 Z1347 27) 28),(R Z5388 u107 107),(R u28 (R u27 Z1347 27) 28),(R u28 (R u27 Z1347 27) 28)⟩,⟨Z2344,Z6180,Z2344,Z2344⟩,⟨Z3670,Z6878,Z3670,Z3670⟩⟩,⟨⟨(R u80 (R u71 Z736 71) 80),(R Z5024 u107 107),(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨(R u36 Z1715 36),(R Z5579 u93 93),(R u36 Z1715 36),(R u36 Z1715 36)⟩,⟨Z2645,Z6430,Z2645,Z2645⟩,⟨Z3861,Z7023,Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4306,(R Z7290 u52 52),(R u1 Z37 1)⟩,⟨Z1002,Z5175,Z1002,Z1002⟩,⟨Z1966,Z5786,Z1966,Z1966⟩,⟨(R u121 Z2953 121),Z6664,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4590 u107 107),Z7602,(R u71 Z324 71)⟩,⟨(R u71 Z1175 71),(R Z5303 u117 117),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R Z2157 u46 46) u58 58),Z6012,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3418,Z6813,Z3418,Z3418⟩⟩,⟨⟨(R u76 Z574 76),Z4926,Z7769,(R u76 Z574 76)⟩,⟨Z1464,(R Z5408 u117 117),Z1464,Z1464⟩,⟨Z2402,Z6220,Z2402,Z2402⟩,⟨Z3721,Z6896,Z3721,Z3721⟩⟩,⟨⟨(R u80 (R u76 Z797 76) 80),Z5057,(R u80 (R u76 Z797 76) 80),(R u80 (R u76 Z797 76) 80)⟩,⟨(R u36 Z1771 36),(R Z5617 u107 107),(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨Z2665,Z6474,Z2665,Z2665⟩,⟨(R Z4067 u93 93),Z7112,(R Z4067 u93 93),(R Z4067 u93 93)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4396 u93 93),Z7366,(R u65 Z71 65)⟩,⟨Z1046,(R Z5199 u107 107),Z1046,Z1046⟩,⟨(R u7 Z1993 7),Z5820,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3071,(R Z6702 u52 52),Z3071,Z3071⟩⟩,⟨⟨(R u7 Z344 7),(R Z4636 u117 117),Z7620,(R u7 Z344 7)⟩,⟨Z1219,(R Z5338 u93 93),Z1219,Z1219⟩,⟨Z2204,Z6052,Z2204,Z2204⟩,⟨Z3503,Z6835,Z3503,Z3503⟩⟩,⟨⟨Z618,Z4947,(R Z7789 u52 52),Z618⟩,⟨(R u63 Z1563 63),(R (R Z5533 u93 93) u107 107),(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6284,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3778,Z6929,Z3778,Z3778⟩⟩,⟨⟨(R u65 Z853 65),Z5081,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u36 Z1827 36),Z5635,(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R (R Z2743 u54 54) u61 61),Z6516,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨(R Z4136 u93 93),(R Z7186 u52 52),(R Z4136 u93 93),(R Z4136 u93 93)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4446 u114 114),Z7496,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1105,(R Z5232 u93 93),Z1105,Z1105⟩,⟨Z2033,(R Z5854 u114 114),Z2033,Z2033⟩,⟨(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64),Z6742,(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64),(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4683 u114 114),Z7657,(R u1 Z405 1)⟩,⟨(R u57 (R u27 Z1239 27) 57),Z5370,(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩,⟨(R u36 Z2259 36),Z6108,(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨Z3585,(R Z6861 u52 52),Z3585,Z3585⟩⟩,⟨⟨(R u80 Z682 80),(R Z4982 u107 107),(R Z7813 u52 52),(R u80 Z682 80)⟩,⟨Z1659,(R (R Z5556 u93 93) u107 107),Z1659,Z1659⟩,⟨(R u121 Z2547 121),Z6386,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3825,Z6986,Z3825,Z3825⟩⟩,⟨⟨(R Z912 u114 114),Z5117,(R Z912 u114 114),(R Z912 u114 114)⟩,⟨Z1895,(R (R Z5719 u107 107) u114 114),Z1895,Z1895⟩,⟨(R (R Z2872 u117 117) u127 127),Z6592,(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩,⟨Z4184,Z7242,Z4184,Z4184⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4262,Z7273,(R u65 Z25 65)⟩,⟨(R u28 Z972 28),(R Z5160 u107 107),(R u28 Z972 28),(R u28 Z972 28)⟩,⟨(R (R Z1950 u46 46) u54 54),Z5765,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨Z2923,Z6636,Z2923,Z2923⟩⟩,⟨⟨(R u7 Z302 7),Z4544,Z7580,(R u7 Z302 7)⟩,⟨(R u7 Z1146 7),(R Z5277 u107 107),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u57 Z2086 57),Z5984,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3375,Z6793,Z3375,Z3375⟩⟩,⟨⟨(R u76 Z479 76),Z4908,Z7706,(R u76 Z479 76)⟩,⟨(R u28 (R u27 Z1395 27) 28),(R Z5393 u117 117),(R u28 (R u27 Z1395 27) 28),(R u28 (R u27 Z1395 27) 28)⟩,⟨(R u126 Z2377 126),Z6192,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3675,Z6882,Z3675,Z3675⟩⟩,⟨⟨(R u71 Z745 71),(R Z5036 u114 114),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u36 Z1724 36),Z5598,(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨Z2651,Z6440,Z2651,Z2651⟩,⟨Z3868,Z7027,Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4371 u93 93),Z7323,(R u1 Z41 1)⟩,⟨Z1009,(R Z5180 u114 114),Z1009,Z1009⟩,⟨Z1972,(R Z5793 u107 107),Z1972,Z1972⟩,⟨(R u121 Z2957 121),Z6676,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4602 u107 107),Z7606,(R u71 Z328 71)⟩,⟨Z1202,(R Z5308 u117 117),Z1202,Z1202⟩,⟨Z2173,Z6020,Z2173,Z2173⟩,⟨Z3441,Z6817,Z3441,Z3441⟩⟩,⟨⟨(R u76 Z581 76),(R Z4931 u114 114),(R Z7774 u52 52),(R u76 Z581 76)⟩,⟨(R u62 (R u30 Z1509 30) 62),(R Z5413 u117 117),(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨Z2412,Z6232,Z2412,Z2412⟩,⟨Z3737,Z6900,Z3737,Z3737⟩⟩,⟨⟨(R u80 (R u76 Z803 76) 80),(R Z5064 u107 107),(R u80 (R u76 Z803 76) 80),(R u80 (R u76 Z803 76) 80)⟩,⟨Z1791,(R (R Z5621 u107 107) u117 117),Z1791,Z1791⟩,⟨Z2710,Z6484,Z2710,Z2710⟩,⟨(R Z4086 u107 107),Z7146,(R Z4086 u107 107),(R Z4086 u107 107)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4408 u93 93) u117 117),Z7373,(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z1073 u93 93) u117 117),(R Z5204 u117 117),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R u71 Z2007 71),(R Z5828 u117 117),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R Z3120 u92 92) u128 128),(R Z6712 u52 52),(R (R Z3120 u92 92) u128 128),(R (R Z3120 u92 92) u128 128)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4650 u114 114),Z7624,(R u71 Z364 71)⟩,⟨Z1223,Z5344,Z1223,Z1223⟩,⟨(R Z2213 u59 59),Z6070,(R Z2213 u59 59),(R Z2213 u59 59)⟩,⟨Z3519,Z6848,Z3519,Z3519⟩⟩,⟨⟨Z624,(R Z4966 u93 93),Z7793,Z624⟩,⟨(R (R Z1600 u91 91) u93 93),(R Z5540 u93 93),(R (R Z1600 u91 91) u93 93),(R (R Z1600 u91 91) u93 93)⟩,⟨Z2485,Z6352,Z2485,Z2485⟩,⟨Z3786,Z6963,Z3786,Z3786⟩⟩,⟨⟨Z875,Z5085,Z875,Z875⟩,⟨(R u36 Z1836 36),(R Z5640 u114 114),(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨(R u126 Z2818 126),(R Z6526 u52 52),(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨(R Z4154 u107 107),Z7216,(R Z4154 u107 107),(R Z4154 u107 107)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4454 u117 117),Z7516,(R u71 (R u65 Z221 65) 71)⟩,⟨Z1115,(R Z5238 u107 107),Z1115,Z1115⟩,⟨(R u36 Z2047 36),(R Z5863 u117 117),(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨Z3319,Z6755,Z3319,Z3319⟩⟩,⟨⟨(R u65 Z427 65),(R Z4695 u117 117),Z7662,(R u65 Z427 65)⟩,⟨Z1288,Z5375,Z1288,Z1288⟩,⟨(R u76 Z2287 76),Z6136,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3627,Z6865,Z3627,Z3627⟩⟩,⟨⟨(R u80 Z691 80),(R Z4987 u117 117),(R Z7825 u52 52),(R u80 Z691 80)⟩,⟨(R u1 Z1674 1),(R Z5561 u93 93),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6400,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3829,Z7003,Z3829,Z3829⟩⟩,⟨⟨(R Z916 u114 114),(R Z5121 u114 114),(R Z916 u114 114),(R Z916 u114 114)⟩,⟨Z1902,Z5729,Z1902,Z1902⟩,⟨(R Z2876 u127 127),Z6600,(R Z2876 u127 127),(R Z2876 u127 127)⟩,⟨(R Z4200 u93 93),Z7247,(R Z4200 u93 93),(R Z4200 u93 93)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37359 ok37359)
