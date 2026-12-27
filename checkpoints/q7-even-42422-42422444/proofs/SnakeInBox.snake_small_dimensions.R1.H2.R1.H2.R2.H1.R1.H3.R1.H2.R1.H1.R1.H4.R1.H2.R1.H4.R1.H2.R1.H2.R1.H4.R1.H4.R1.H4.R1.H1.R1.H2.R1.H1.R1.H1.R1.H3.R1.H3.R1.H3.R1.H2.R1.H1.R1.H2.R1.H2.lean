import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1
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
private def s23754 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 123152148201483) (lf 90117) (lf 90117)) (node (lf 12148056197) (lf 98963160776756) (lf 12148056197) (lf 12148056197)) (node (lf 123709085556881) (lf 1130522265135022122) (lf 123709085556881) (lf 123709085556881)) (lf 3522861)) (node (node (lf 1400971) (lf 864774698184474648) (lf 1400971) (lf 1400971)) (node (lf 11879702699) (lf 116556286296122) (lf 11879702699) (lf 11879702699)) (node (lf 8120901657) (lf 8191246156226359771144) (lf 8120901657) (lf 8120901657)) (lf 3375473)) (node (node (lf 46731190542357) (lf 1008892084880883740) (lf 46731190542357) (lf 46731190542357)) (node (lf 11584834534455804051482) (lf 117654590013526) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 59930564976683) (lf 936838889829171236) (lf 59930564976683) (lf 59930564976683)) (lf 100066028216348)) (node (node (lf 85232590957989897477251082) (lf 8265096202707324796972) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 5973270597) (lf 1130517865075179532) (lf 5973270597) (lf 5973270597)) (lf 208914994790460) (lf 12214681611))) (node (node (node (lf 1335429) (lf 9329049706) (lf 1335429) (lf 1335429)) (node (lf 11879620745) (lf 12214550586) (lf 11879620745) (lf 11879620745)) (node (lf 12544308436063486623764) (lf 1130525565012131902) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 3522875)) (node (node (lf 7527046280383705464964) (lf 963853890657894424) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11879702701) (lf 7896161332227578953792) (lf 11879702701) (lf 11879702701)) (node (lf 15101305037) (lf 8191020978444014092300) (lf 15101305037) (lf 15101305037)) (lf 3506553)) (node (node (lf 99516339626117) (lf 963856090218020892) (lf 99516339626117) (lf 99516339626117)) (node (lf 4228341807) (lf 7114375258) (lf 4228341807) (lf 4228341807)) (node (lf 62129856929895) (lf 7969885260326791331908) (lf 62129856929895) (lf 62129856929895)) (lf 100067101990956)) (node (node (lf 2080595991) (lf 94565517017132) (lf 2080595991) (lf 2080595991)) (node (lf 58829979607107) (lf 1130496975025029142) (lf 58829979607107) (lf 58829979607107)) (lf 3219847) (lf 9060614202))) (node (node (node (lf 1409392645) (lf 774702704831594520) (lf 1409392645) (lf 1409392645)) (node (lf 95668988559498) (lf 112162400583756) (lf 95668988559498) (lf 95668988559498)) (node (lf 103367511432038939215151174) (lf 1130525565817438282) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3342667)) (node (node (lf 1140957193) (lf 7084324429206577840156) (lf 1140957193) (lf 1140957193)) (node (lf 1482805) (lf 1008911877164236864) (lf 1482805) (lf 1482805)) (node (lf 15034212566) (lf 693635713857699860) (lf 15034212566) (lf 15034212566)) (lf 3506559)) (node (node (lf 10256777031044682629126) (lf 8264952087519248678956) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 4765294659) (lf 137998105485324) (lf 4765294659) (lf 4765294659)) (lf 958563) (lf 918833289358835764)) (node (node (lf 123158188490904) (lf 864790088797077556) (lf 123158188490904) (lf 123158188490904)) (node (lf 12249124496039062568972) (lf 1130511268944838682) (lf 12249124496039062568972) (lf 12249124496039062568972)) (lf 3195149) (lf 112157031759883))) (node (node (node (lf 319495) (lf 864791194214334488) (lf 319495) (lf 319495)) (node (lf 792728653582860428) (lf 12214681690) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 66526426882133) (lf 7969660047360073564168) (lf 66526426882133) (lf 66526426882133)) (lf 3277151)) (node (node (lf 1204243) (lf 8264952078723155656732) (lf 1204243) (lf 1204243)) (node (lf 1107989974220161174) (lf 112158239965260) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 7181492323) (lf 7969759134248457289750) (lf 7181492323) (lf 7181492323)) (lf 954846693215076376)) (node (node (lf 5972893705) (lf 963864884029112364) (lf 5972893705) (lf 5972893705)) (node (lf 117111747289283) (lf 1130512367248523272) (lf 117111747289283) (lf 117111747289283)) (lf 1728691) (lf 105565331185728)) (node (node (lf 1351717) (lf 918833287144243252) (lf 1351717) (lf 1351717)) (node (lf 5436465223) (lf 1130496976098770982) (lf 5436465223) (lf 5436465223)) (lf 3375389) (lf 117654589980683)))) (node (node (node (node (lf 286727) (lf 123154362990688) (lf 286727) (lf 286727)) (node (lf 1324114368157466630) (lf 1008905279691817012) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 15034097808) (lf 1130511270421233712) (lf 15034097808) (lf 15034097808)) (lf 3309873)) (node (node (lf 24740957921293) (lf 7896125281440327368728) (lf 24740957921293) (lf 24740957921293)) (node (lf 12819226795) (lf 8053801018) (lf 12819226795) (lf 12819226795)) (node (lf 123709622493337) (lf 5534689831825006821388) (lf 123709622493337) (lf 123709622493337)) (lf 3482023)) (node (node (lf 83417800140907063963435012) (lf 8265006121918684200988) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 4094124085) (lf 1008923971121053782) (lf 4094124085) (lf 4094124085)) (node (lf 13355938164705535475754) (lf 792727000287936554) (lf 13355938164705535475754) (lf 13355938164705535475754)) (lf 963856091224653852)) (node (node (lf 85772310036618) (lf 963864884297777196) (lf 85772310036618) (lf 85772310036618)) (node (lf 5973270537) (lf 1130485979774369812) (lf 5973270537) (lf 5973270537)) (lf 16779149532) (lf 12214952048))) (node (node (node (lf 1597575) (lf 6641530511643681980440) (lf 1597575) (lf 1597575)) (node (lf 96768164659336) (lf 12214796346) (lf 96768164659336) (lf 96768164659336)) (node (lf 121510330671253) (lf 1130517868833275972) (lf 121510330671253) (lf 121510330671253)) (lf 3408193)) (node (node (lf 253969) (lf 1008889886260592664) (lf 253969) (lf 253969)) (node (lf 106114751766673) (lf 954868681635692608) (lf 106114751766673) (lf 106114751766673)) (node (lf 1008927826794610844) (lf 6493929530858903093260) (lf 1008927826794610844) (lf 1008927826794610844)) (lf 3375485)) (node (node (lf 6641530511650192507012) (lf 1008892085954936860) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 105565935550638) (lf 8053932122) (lf 105565935550638) (lf 105565935550638)) (node (lf 7449960551) (lf 972886378545872966) (lf 7449960551) (lf 7449960551)) (lf 94564845453323)) (node (node (lf 6375596055) (lf 94566053969964) (lf 6375596055) (lf 6375596055)) (node (lf 99740291233317385788735498) (lf 1130512368188047382) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 3293443) (lf 918839886428602432))) (node (node (node (lf 10000343173) (lf 774702706844860440) (lf 10000343173) (lf 10000343173)) (node (lf 26941055131661) (lf 112162400763980) (lf 26941055131661) (lf 26941055131661)) (node (lf 119311441649815) (lf 138002668830800) (lf 119311441649815) (lf 119311441649815)) (lf 3375445)) (node (node (lf 5435957257) (lf 774704903854850076) (lf 5435957257) (lf 5435957257)) (node (lf 4094074901) (lf 105561170198592) (lf 4094074901) (lf 4094074901)) (node (lf 1843297) (lf 7969786154746709934100) (lf 1843297) (lf 1843297)) (lf 702645113813434392)) (node (node (lf 819738705199775878) (lf 810742498980167724) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 6644392003) (lf 138001460928574) (lf 6644392003) (lf 6644392003)) (lf 811091) (lf 963869285632622644)) (node (node (lf 2617548835) (lf 98963160514612) (lf 2617548835) (lf 2617548835)) (node (lf 112713566560397) (lf 1130522264061280282) (lf 112713566560397) (lf 112713566560397)) (lf 3244303) (lf 112159515148364))) (node (node (node (lf 1368199) (lf 100065759412248) (lf 1368199) (lf 1368199)) (node (lf 1062946280693858444) (lf 123157516992608) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 8120901719) (lf 8191029983444245594120) (lf 8120901719) (lf 8120901719)) (lf 3440993)) (node (node (lf 3422773267) (lf 810733702887145500) (lf 3422773267) (lf 3422773267)) (node (lf 4362510361) (lf 963886876006727764) (lf 4362510361) (lf 4362510361)) (node (lf 1613989) (lf 7969885235038023893014) (lf 1613989) (lf 1613989)) (lf 83572212580376)) (node (node (lf 119307280507017) (lf 94565516656684) (lf 119307280507017) (lf 119307280507017)) (node (lf 117111747289221) (lf 137997836992520) (lf 117111747289221) (lf 117111747289221)) (lf 958517) (lf 116560447463508)) (node (node (lf 1351843) (lf 8265096207105371308084) (lf 1351843) (lf 1351843)) (node (lf 6375989323) (lf 1130512369261789222) (lf 6375989323) (lf 6375989323)) (lf 3195173) (lf 117657073287254)))) (node (node (node (node (lf 548875) (lf 9329000550) (lf 548875) (lf 548875)) (node (lf 12282355879) (lf 98963563528244) (lf 12282355879) (lf 12282355879)) (node (lf 6107619411) (lf 1130522265537675312) (lf 6107619411) (lf 6107619411)) (lf 3178809)) (node (node (lf 81000833945388945089052676) (lf 7896161310237346398232) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 62125695688749) (lf 7517061178) (lf 62125695688749) (lf 62125695688749)) (node (lf 123159866671256) (lf 6272559594774731063308) (lf 123159866671256) (lf 123159866671256)) (lf 3473779)) (node (node (lf 99516339626131) (lf 864776898415689756) (lf 99516339626131) (lf 99516339626131)) (node (lf 4362575917) (lf 117655261200470) (lf 4362575917) (lf 4362575917)) (node (lf 7315742797) (lf 8191327239711350259754) (lf 7315742797) (lf 7315742797)) (lf 85770967580700)) (node (node (lf 10478020865789331144716) (lf 94564845830188) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 5973352457) (lf 1130500273425743892) (lf 5973352457) (lf 5973352457)) (lf 7449862207) (lf 116557292929082))) (node (node (node (lf 1597587) (lf 8264843990133075312664) (lf 1597587) (lf 1597587)) (node (lf 58827831877675) (lf 105565330817088) (lf 58827831877675) (lf 58827831877675)) (node (lf 990909030104334484) (lf 1130514570432561222) (lf 990909030104334484) (lf 990909030104334484)) (lf 3342663)) (node (node (lf 81605370723245044590002182) (lf 83570400739352) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 3959857203) (lf 963875880219361344) (lf 3959857203) (lf 3959857203)) (node (lf 6510338135) (lf 855760902396821516) (lf 6510338135) (lf 6510338135)) (lf 3473789)) (node (node (lf 7822230220957683957892) (lf 85769960865820) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1581121) (lf 123153356210272) (lf 1581121) (lf 1581121)) (lf 62129856946257) (lf 94567060668460)) (node (node (lf 15100780697) (lf 954863188640956468) (lf 15100780697) (lf 15100780697)) (node (lf 13624688778) (lf 1130525562327777302) (lf 13624688778) (lf 13624688778)) (lf 3514795) (lf 1008911876090232839))) (node (node (node (lf 11074117765) (lf 7822230218754297856024) (lf 11074117765) (lf 11074117765)) (node (lf 33538393350157) (lf 116560447225940) (lf 33538393350157) (lf 33538393350157)) (node (lf 8191327264458147414166) (lf 5460866824533992112136) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3490133)) (node (node (lf 11879456909) (lf 774704905331245084) (lf 11879456909) (lf 11879456909)) (node (lf 12148162708) (lf 8265105227498765598796) (lf 12148162708) (lf 12148162708)) (node (lf 193520556769360) (lf 8191246162823429537812) (lf 193520556769360) (lf 193520556769360)) (lf 810731504870522904)) (node (node (lf 13745439023113) (lf 954863188104085548) (lf 13745439023113) (lf 13745439023113)) (node (lf 14161600707) (lf 1130480481410842632) (lf 14161600707) (lf 14161600707)) (lf 2023651) (lf 98962892029963)) (node (node (lf 6644097059) (lf 7822284277342989189172) (lf 6644097059) (lf 6644097059)) (node (lf 121509793800333) (lf 1130496975964553252) (lf 121509793800333) (lf 121509793800333)) (lf 3195157) (lf 116557561512020))) (node (node (node (lf 684626317392527492) (lf 100065759658008) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 4228259887) (lf 12214730854) (lf 4228259887) (lf 4228259887)) (node (lf 66526963769429) (lf 6494019600652427411464) (lf 66526963769429) (lf 66526963769429)) (lf 3424615)) (node (node (lf 12013707411) (lf 954863187030343708) (lf 12013707411) (lf 12013707411)) (node (lf 171528109326360) (lf 1008922872280514644) (lf 171528109326360) (lf 171528109326360)) (node (lf 65428391780423) (lf 7969759136447480545306) (lf 65428391780423) (lf 65428391780423)) (lf 83569729011723)) (node (node (lf 972861642219094152) (lf 864785693971841068) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1630279) (lf 1130493675819008012) (lf 1630279) (lf 1630279)) (lf 974951) (lf 117659959124054)) (node (node (lf 11611185285) (lf 954862085102796852) (lf 11611185285) (lf 11611185285)) (node (lf 7449862223) (lf 1130525563401519142) (lf 7449862223) (lf 7449862223)) (lf 3260711) (lf 6845841419)))) (node (node (node (node (lf 77978150488493595035746308) (lf 9060679782) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1368229) (lf 98964100481076) (lf 1368229) (lf 1368229)) (node (lf 14430134467) (lf 1130512370872401982) (lf 14430134467) (lf 14430134467)) (lf 3359035)) (node (node (lf 112711552835717) (lf 954846691940007960) (lf 112711552835717) (lf 112711552835717)) (node (lf 11216124835161333678124) (lf 918839883140268096) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 1558297154224275482) (lf 7305577262904345001996) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3408249)) (node (node (lf 117108525703317) (lf 954848890426392604) (lf 117108525703317) (lf 117108525703317)) (node (lf 4094009373) (lf 123152148201562) (lf 4094009373) (lf 4094009373)) (node (lf 7315497005) (lf 7969903271426765963326) (lf 7315497005) (lf 7315497005)) (lf 810742494416699403)) (node (node (lf 86322065875085) (lf 1008900881645305900) (lf 86322065875085) (lf 86322065875085)) (node (lf 1663051) (lf 137998642298900) (lf 1663051) (lf 1663051)) (lf 210014103650366) (lf 123154631229498))) (node (node (node (lf 872488965) (lf 7084324427007554584600) (lf 872488965) (lf 872488965)) (node (lf 90068884532267569981440010) (lf 105565330997312) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 52232775720983) (lf 108859503788102) (lf 52232775720983) (lf 52232775720983)) (lf 3195211)) (node (node (lf 1433739) (lf 83570937692184) (lf 1433739) (lf 1433739)) (node (lf 12148170915) (lf 105560230543424) (lf 12148170915) (lf 12148170915)) (node (lf 6376054863) (lf 7674521155976508391444) (lf 6376054863) (lf 6376054863)) (lf 3383707)) (node (node (lf 10256524826167014998022) (lf 7084360466799689891884) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 1441187619047702576) (lf 7517061222) (lf 1441187619047702576) (lf 1441187619047702576)) (lf 1657386792662171696) (lf 100067638861876)) (node (node (lf 15101075609) (lf 100067638558772) (lf 15101075609) (lf 15101075609)) (node (lf 44535388921869) (lf 765696606900404250) (lf 44535388921869) (lf 44535388921869)) (lf 3227913) (lf 105562445234240))) (node (node (node (lf 13221798021) (lf 810731502924365848) (lf 13221798021) (lf 13221798021)) (node (lf 97318390292645) (lf 117659958853718) (lf 97318390292645) (lf 97318390292645)) (node (lf 9076798001593970114710) (lf 5534689829625983565832) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3359067)) (node (node (lf 14026940553) (lf 7084360458003596869660) (lf 14026940553) (lf 14026940553)) (node (lf 105015642742935) (lf 1008918473831350348) (lf 105015642742935) (lf 105015642742935)) (node (lf 15101305041) (lf 6272631657866327261206) (lf 15101305041) (lf 15101305041)) (lf 100065759813656)) (node (node (lf 5972893719) (lf 100067101769772) (lf 5972893719) (lf 5972893719)) (node (lf 1613893) (lf 1130494775062216712) (lf 1613893) (lf 1613893)) (lf 2056403) (lf 12214288391)) (node (node (lf 11476983971) (lf 864790091615698996) (lf 11476983971) (lf 11476983971)) (node (lf 8707854109071898132620) (lf 1130514568150859812) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 3293463) (lf 117656804606038))) (node (node (node (lf 352267) (lf 7527136356769936703512) (lf 352267) (lf 352267)) (node (lf 7449468971) (lf 12214796400) (lf 7449468971) (lf 7449468971)) (node (lf 66526426865689) (lf 7674728314962298044424) (lf 66526426865689) (lf 66526426865689)) (lf 3441003)) (node (node (lf 7748434236364146507923) (lf 100066027946012) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 34638576115739) (lf 116556286443604) (lf 34638576115739) (lf 34638576115739)) (node (lf 13208400242012121219110) (lf 909811794506760218) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 83571944390680)) (node (node (lf 50031738724379) (lf 918828889097732140) (lf 50031738724379) (lf 50031738724379)) (node (lf 117661100425350) (lf 1130507969470382092) (lf 117661100425350) (lf 117661100425350)) (lf 16577642678) (lf 123157517262944)) (node (node (lf 1351813) (lf 963869283820683316) (lf 1351813) (lf 1351813)) (node (lf 7583965261) (lf 1130511270018580522) (lf 7583965261) (lf 7583965261)) (lf 3195179) (lf 9060679770))))) (node (node (node (node (node (lf 155653) (lf 123154631278688) (lf 155653) (lf 155653)) (node (lf 1368103) (lf 98963563429940) (lf 1368103) (lf 1368103)) (node (lf 15034097868) (lf 1130525563669954602) (lf 15034097868) (lf 15034097868)) (lf 3178801)) (node (node (lf 1663115) (lf 864774698452910104) (lf 1663115) (lf 1663115)) (node (lf 11879702695) (lf 6845841466) (lf 11879702695) (lf 11879702695)) (node (lf 123709622509781) (lf 7969930263337716285448) (lf 123709622509781) (lf 123709622509781)) (lf 3408241)) (node (node (lf 46732801155093) (lf 85769020981276) (lf 46732801155093) (lf 46732801155093)) (node (lf 11584834534455803985946) (lf 117654858448982) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 61030076801099) (lf 972867686848200740) (lf 61030076801099) (lf 61030076801099)) (lf 100066028249116)) (node (node (lf 85232590957988797898440714) (lf 954857686116761644) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 4765294601) (lf 1130522263121756172) (lf 4765294601) (lf 4765294601)) (lf 2056429) (lf 12214952042))) (node (node (node (lf 1597573) (lf 9329115242) (lf 1597573) (lf 1597573)) (node (lf 1450149) (lf 12214648890) (lf 1450149) (lf 1450149)) (node (lf 12544308436063486509076) (lf 104461457276990) (lf 12544308436063486509076) (lf 12544308436063486509076)) (lf 3244351)) (node (node (lf 7527046286980976582794) (lf 963853891194765336) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 12953460911) (lf 8265096213702441074752) (lf 12953460911) (lf 12953460911)) (node (lf 14832804045) (lf 666609718046916620) (lf 14832804045) (lf 14832804045)) (lf 3539321)) (node (node (lf 117108525670533) (lf 1008892084881145884) (lf 117108525670533) (lf 117108525670533)) (node (lf 4228341791) (lf 7517028442) (lf 4228341791) (lf 4228341791)) (node (lf 7584211051) (lf 7969930296323065118788) (lf 7584211051) (lf 7584211051)) (lf 94567328596012)) (node (node (lf 4228112411) (lf 94566053888044) (lf 4228112411) (lf 4228112411)) (node (lf 99739700883462732043010058) (lf 1130500273559961622) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 3252619) (lf 7516667915))) (node (node (node (lf 2483134469) (lf 8264916047727113371672) (lf 2483134469) (lf 2483134469)) (node (lf 1417261) (lf 1008918478931624012) (lf 1417261) (lf 1417261)) (node (lf 103367511405016791359471638) (lf 138002266177610) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 3391821)) (node (node (lf 3288473613) (lf 7527046286976412385308) (lf 3288473613) (lf 3288473613)) (node (lf 3557187621) (lf 1008911877701107776) (lf 3557187621) (lf 3557187621)) (node (lf 1835231) (lf 738671710131486740) (lf 1835231) (lf 1835231)) (lf 3539327)) (node (node (lf 100615582834835) (lf 810742497772208172) (lf 100615582834835) (lf 100615582834835)) (node (lf 5033730115) (lf 137999716098084) (lf 5033730115) (lf 5033730115)) (lf 974947) (lf 954862086109429812)) (node (node (lf 123158188490896) (lf 918833285130829876) (lf 123158188490896) (lf 123158188490896)) (node (lf 12249124497688531337228) (lf 1130512368456482842) (lf 12249124497688531337228) (lf 12249124497688531337228)) (lf 3293453) (lf 112159515000908))) (node (node (node (lf 581639) (lf 918834389742878744) (lf 581639) (lf 581639)) (node (lf 1062946280693907620) (lf 12214730842) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 6510288983) (lf 7305586267904576503816) (lf 6510288983) (lf 6510288983)) (lf 3318163)) (node (node (lf 1543675923) (lf 810733701679185948) (lf 1543675923) (lf 1543675923)) (node (lf 1107986125593821334) (lf 112158240014412) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1859779) (lf 765694407407386646) (lf 1859779) (lf 1859779)) (lf 963853892201398296)) (node (node (lf 10268893333) (lf 1008900880973905964) (lf 10268893333) (lf 10268893333)) (node (lf 13758931139) (lf 1130514566271811592) (lf 13758931139) (lf 13758931139)) (lf 1126035161941164210) (lf 105565330604043)) (node (node (lf 1315079681447600162) (lf 918833287546896436) (lf 1315079681447600162) (lf 1315079681447600162)) (node (lf 6376005711) (lf 1130500274633703462) (lf 6376005711) (lf 6376005711)) (lf 3391773) (lf 117657073139798)))) (node (node (node (node (lf 548871) (lf 123153356161035) (lf 548871) (lf 548871)) (node (lf 1324114368627269638) (lf 1008905280094470196) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 5839167571) (lf 1130512369932877872) (lf 5839167571) (lf 5839167571)) (lf 3375413)) (node (node (lf 24740957888517) (lf 8265060162915189489688) (lf 24740957888517) (lf 24740957888517)) (node (lf 12819226791) (lf 123152819290170) (lf 12819226791) (lf 12819226791)) (node (lf 123159866687700) (lf 5682263784414951669772) (lf 123159866687700) (lf 123159866687700)) (lf 3506545)) (node (node (lf 86321931657363) (lf 864776897207730204) (lf 86321931657363) (lf 86321931657363)) (node (lf 4094124077) (lf 1008923971792142422) (lf 4094124077) (lf 4094124077)) (node (lf 13355938164705535279146) (lf 855777395071238186) (lf 13355938164705535279146) (lf 13355938164705535279146)) (lf 1008892087498440732)) (node (node (lf 10403070090) (lf 8265105209906579554348) (lf 10403070090) (lf 10403070090)) (node (lf 5973352517) (lf 1130488178797658132) (lf 5973352517) (lf 5973352517)) (lf 7986864223) (lf 12214919288))) (node (node (node (lf 1204363) (lf 819740904289173528) (lf 1204363) (lf 1204363)) (node (lf 1400875) (lf 918839889314283584) (lf 1400875) (lf 1400875)) (node (lf 990910679573217476) (lf 1130522266879852612) (lf 990910679573217476) (lf 990910679573217476)) (lf 3547567)) (node (node (lf 385041) (lf 1008889886529028120) (lf 385041) (lf 385041)) (node (lf 12953460881) (lf 954868682172563520) (lf 12953460881) (lf 12953460881)) (node (lf 1826911) (lf 7453160222693544607756) (lf 1826911) (lf 1826911)) (lf 3391869)) (node (node (lf 7822122132367603810436) (lf 1008892086491807772) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12886466742) (lf 8053981274) (lf 12886466742) (lf 12886466742)) (node (lf 7449960527) (lf 999907976310145094) (lf 7449960527) (lf 7449960527)) (lf 94567328956460)) (node (node (lf 6375858207) (lf 100067638198324) (lf 6375858207) (lf 6375858207)) (node (lf 112163810721930) (lf 1130514567211335702) (lf 112163810721930) (lf 112163810721930)) (lf 3318163) (lf 954868683447631936))) (node (node (node (lf 11074084997) (lf 819754098428903448) (lf 11074084997) (lf 11074084997)) (node (lf 59926672416811) (lf 116560447094868) (lf 59926672416811) (lf 59926672416811)) (node (lf 122609976631495) (lf 1130525566756962392) (lf 122609976631495) (lf 122609976631495)) (lf 3391829)) (node (node (lf 5436219409) (lf 8264916049926136627228) (lf 5436219409) (lf 5436219409)) (node (lf 3557072917) (lf 105561170247744) (lf 3557072917) (lf 3557072917)) (node (lf 53332690018385) (lf 7305793440084505690132) (lf 53332690018385) (lf 53332690018385)) (lf 702645114081869848)) (node (node (lf 963853893275631750) (lf 100067101327404) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 13356277955) (lf 138001997799494) (lf 13356277955) (lf 13356277955)) (lf 679987) (lf 98965106933812)) (node (node (lf 2885984291) (lf 98963563167796) (lf 2885984291) (lf 2885984291)) (node (lf 130306155323589) (lf 1130525562596212762) (lf 130306155323589) (lf 130306155323589)) (lf 3260687) (lf 963886877550231636))) (node (node (node (lf 1630343) (lf 1008906382290452504) (lf 1630343) (lf 1630343)) (node (lf 1433647) (lf 123157517041760) (lf 1433647) (lf 1433647)) (node (lf 5973401625) (lf 7969687068957837836296) (lf 5973401625) (lf 5973401625)) (lf 3490145)) (node (node (lf 5570256915) (lf 100066027585564) (lf 5570256915) (lf 5570256915)) (node (lf 8120705077) (lf 963886876543598676) (lf 8120705077) (lf 8120705077)) (node (lf 15906414757) (lf 8191246163922941165590) (lf 15906414757) (lf 15906414757)) (lf 1008889888475185176)) (node (node (lf 10268876937) (lf 94566053527596) (lf 10268876937) (lf 10268876937)) (node (lf 13758931077) (lf 1130484879725854732) (lf 13758931077) (lf 13758931077)) (lf 991351) (lf 116560447045643)) (node (node (lf 11611185315) (lf 954862083894837300) (lf 11611185315) (lf 11611185315)) (node (lf 7449731147) (lf 1130514568285077542) (lf 7449731147) (lf 7449731147)) (lf 3162407) (lf 123154362794074)))) (node (node (node (node (lf 286739) (lf 7517028363) (lf 286739) (lf 286739)) (node (lf 819750800901554310) (lf 98964100399156) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 14430150867) (lf 1130525564072607792) (lf 14430150867) (lf 14430150867)) (lf 3211577)) (node (node (lf 81000834017446539126980612) (lf 8265096191712208519192) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 62126769446957) (lf 8053981242) (lf 62126769446957) (lf 62126769446957)) (node (lf 52232909840411) (lf 6493920523659648335884) (lf 52232909840411) (lf 52232909840411)) (lf 3506547)) (node (node (lf 117108525670547) (lf 8265060165114212745244) (lf 117108525670547) (lf 117108525670547)) (node (lf 4362575901) (lf 117655798071382) (lf 4362575901) (lf 4362575901)) (node (lf 7315742765) (lf 8191327243009885143088) (lf 7315742765) (lf 7315742765)) (lf 85770967646236)) (node (node (lf 1279055281468375052) (lf 94565114265644) (lf 1279055281468375052) (lf 1279055281468375052)) (node (lf 1477229061658427460) (lf 1130507970007253012) (lf 1477229061658427460) (lf 1477229061658427460)) (lf 210014640652382) (lf 117656804573242))) (node (node (node (lf 1597603) (lf 702645112269930520) (lf 1597603) (lf 1597603)) (node (lf 90067113590792198824411146) (lf 1008911881861857344) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 990910679573102740) (lf 1130517868967493702) (lf 990910679573102740) (lf 990910679573102740)) (lf 3408201)) (node (node (lf 1187979) (lf 83570937610264) (lf 1187979) (lf 1187979)) (node (lf 3959840803) (lf 963875880487796800) (lf 3959840803) (lf 3959840803)) (node (lf 6510338079) (lf 891789699415851020) (lf 6510338079) (lf 6510338079)) (lf 3506557)) (node (node (lf 7822230220957885309060) (lf 85769960947740) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 4362592317) (lf 123152819372128) (lf 4362592317) (lf 4362592317)) (lf 62129856946225) (lf 94567329103916)) (node (node (lf 12953297041) (lf 963870387895713844) (lf 12953297041) (lf 12953297041)) (node (lf 1679437) (lf 137998776516630) (lf 1679437) (lf 1679437)) (lf 3383707) (lf 1008911878707740736))) (node (node (node (lf 13221601413) (lf 7896017195049270280216) (lf 13221601413) (lf 13221601413)) (node (lf 90673421238059478307651620) (lf 116560447275092) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 9076798002144061571222) (lf 6051162634893771505672) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3359063)) (node (node (lf 14026940557) (lf 774704905868115996) (lf 14026940557) (lf 14026940557)) (node (lf 99517749035156) (lf 963882478497087564) (lf 99517749035156) (lf 99517749035156)) (node (lf 123710025179345) (lf 8191327227616722354196) (lf 123710025179345) (lf 123710025179345)) (lf 810731505138958360)) (node (node (lf 1677910037) (lf 100067101589548) (lf 1677910037) (lf 1677910037)) (node (lf 15235342531) (lf 1130484879457419272) (lf 15235342531) (lf 15235342531)) (lf 2023635) (lf 98965375467572)) (node (node (lf 3422904355) (lf 7896071253637961613364) (lf 3422904355) (lf 3422904355)) (node (lf 8707854109071898132676) (lf 1130500274499485732) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 3162391) (lf 116557293158484))) (node (node (node (lf 1138699) (lf 83568923983896) (lf 1138699) (lf 1138699)) (node (lf 7449485359) (lf 12214796390) (lf 7449485359) (lf 7449485359)) (node (lf 53332287332377) (lf 7969849198544423469064) (lf 53332287332377) (lf 53332287332377)) (lf 3457383)) (node (node (lf 14161191059) (lf 963870386285101084) (lf 14161191059) (lf 14161191059)) (node (lf 171531867521048) (lf 1008922872817385556) (lf 171531867521048) (lf 171531867521048)) (node (lf 65428391780391) (lf 765696606430642202) (lf 65428391780391) (lf 65428391780391)) (lf 83572212678680)) (node (node (lf 1269787) (lf 864785694508711980) (lf 1269787) (lf 1269787)) (node (lf 6912794691) (lf 1130494775330652172) (lf 6912794691) (lf 6912794691)) (lf 974935) (lf 12214919258)) (node (node (lf 1417381) (lf 8265105214304626065460) (lf 1417381) (lf 1417381)) (node (lf 1712209) (lf 137999850258470) (lf 1712209) (lf 1712209)) (lf 3309863) (lf 9328967770)))) (node (node (node (node (lf 1106053) (lf 8053899275) (lf 1106053) (lf 1106053)) (node (lf 11879637129) (lf 105565330604090) (lf 11879637129) (lf 11879637129)) (node (lf 14430134419) (lf 1130514569895690302) (lf 14430134419) (lf 14430134419)) (lf 3391803)) (node (node (lf 112711552966797) (lf 8265105198911463276568) (lf 112711552966797) (lf 112711552966797)) (node (lf 11216124826914795126800) (lf 918839884214009920) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1558297154224209946) (lf 7453151215494289850380) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3424633)) (node (node (lf 99516071190661) (lf 954848890963263516) (lf 99516071190661) (lf 99516071190661)) (node (lf 1564735) (lf 123152416637018) (lf 1564735) (lf 1564735)) (node (lf 1941709) (lf 936853183480332350) (lf 1941709) (lf 1941709)) (lf 810742500255236140)) (node (node (lf 121506572230797) (lf 1008900882047959084) (lf 121506572230797) (lf 121506572230797)) (node (lf 50032947060803) (lf 1130488178931875862) (lf 50032947060803) (lf 50032947060803)) (lf 3162371) (lf 6845579275))) (node (node (node (lf 1409359877) (lf 7527046284777389129752) (lf 1409359877) (lf 1409359877)) (node (lf 783720904639398026) (lf 105565331062848) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 48934106488855) (lf 138001997742150) (lf 48934106488855) (lf 48934106488855)) (lf 3244363)) (node (node (lf 1433735) (lf 6641602571436743295004) (lf 1433735) (lf 1433735)) (node (lf 12148170899) (lf 105560633196608) (lf 12148170899) (lf 12148170899)) (node (lf 6376054815) (lf 7969669061156398088212) (lf 6376054815) (lf 6376054815)) (lf 3408255)) (node (node (lf 84023517438318590189256710) (lf 7527082324569524437036) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12953575601) (lf 8053932134) (lf 12953575601) (lf 12953575601)) (lf 13577312605488510795824) (lf 98965106671668)) (node (node (lf 15101075601) (lf 100067638591540) (lf 15101075601) (lf 15101075601)) (node (lf 42336231399437) (lf 1130496975293464602) (lf 42336231399437) (lf 42336231399437)) (lf 3260681) (lf 105561169854471))) (node (node (node (lf 1105927) (lf 810731503327019032) (lf 1105927) (lf 1105927)) (node (lf 97318390292621) (lf 117659958968406) (lf 97318390292621) (lf 97318390292621)) (node (lf 1777753) (lf 7231790284410349322248) (lf 1777753) (lf 1777753)) (lf 3391835)) (node (node (lf 1450129) (lf 7527082315773431414812) (lf 1450129) (lf 1450129)) (node (lf 135802505322663) (lf 1008918474770874444) (lf 135802505322663) (lf 135802505322663)) (node (lf 15101272273) (lf 6493992586751244533782) (lf 15101272273) (lf 15101272273)) (lf 83572212318232)) (node (node (lf 1677893641) (lf 100067101835308) (lf 1677893641) (lf 1677893641)) (node (lf 5704818755) (lf 1130496974085505032) (lf 5704818755) (lf 5704818755)) (lf 2056371) (lf 12214919226)) (node (node (lf 12013887651) (lf 864790092018352180) (lf 12013887651) (lf 12013887651)) (node (lf 8707854107422429315212) (lf 1130517866685792292) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 3195163) (lf 1008923973335646294))) (node (node (node (lf 614411) (lf 7822284261949826400280) (lf 614411) (lf 614411)) (node (lf 4228243495) (lf 105560230330426) (lf 4228243495) (lf 4228243495)) (node (lf 8120967257) (lf 7969876220142187741192) (lf 8120967257) (lf 8120967257)) (lf 3457387)) (node (node (lf 1220629) (lf 100066027978780) (lf 1220629) (lf 1220629)) (node (lf 34638576050203) (lf 116555749605460) (lf 34638576050203) (lf 34638576050203)) (node (lf 13208400242012120989734) (lf 8191327230915257237530) (lf 13208400242012120989734) (lf 13208400242012120989734)) (lf 83572212826136)) (node (node (lf 50031738740763) (lf 918828889500385324) (lf 50031738740763) (lf 50031738740763)) (node (lf 13356253318) (lf 891789699885613068) (lf 13356253318) (lf 13356253318)) (lf 8121147481) (lf 12214919270)) (node (node (lf 99517413499013) (lf 963869284357554228) (lf 99517413499013) (lf 99517413499013)) (node (lf 62128917192781) (lf 1130512369530224682) (lf 62128917192781) (lf 62128917192781)) (lf 3244331) (lf 9329115226))))) (node (node (node (node (node (lf 286725) (lf 123154362925152) (lf 286725) (lf 286725)) (node (lf 1324083581831888902) (lf 98964100300852) (lf 1324083581831888902) (lf 1324083581831888902)) (node (lf 123159329734800) (lf 138000118693930) (lf 123159329734800) (lf 123159329734800)) (lf 3211569)) (node (node (lf 1155085) (lf 864774698855563288) (lf 1155085) (lf 1155085)) (node (lf 12819243183) (lf 7114276922) (lf 12819243183) (lf 12819243183)) (node (lf 119311441764505) (lf 8191327221019652587528) (lf 119311441764505) (lf 119311441764505)) (lf 3441009)) (node (node (lf 46731190509573) (lf 7527136358968959959068) (lf 46731190509573) (lf 46731190509573)) (node (lf 11584825526706189451290) (lf 117655261102166) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 61030076604459) (lf 8191246172719034187814) (lf 61030076604459) (lf 61030076604459)) (lf 954848891969896476)) (node (node (lf 85232590957989897410068490) (lf 954857686519414828) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 5973352519) (lf 1130525561656688652) (lf 5973352519) (lf 5973352519)) (lf 2056413) (lf 12214919280))) (node (node (node (lf 1204359) (lf 9329115248) (lf 1204359) (lf 1204359)) (node (lf 1351817) (lf 12214681658) (lf 1351817) (lf 1351817)) (node (lf 119311307530389) (lf 138001460871230) (lf 119311307530389) (lf 119311307530389)) (lf 3309887)) (node (node (lf 7527046286980775231620) (lf 83569997987864) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 12953460909) (lf 954868680964603968) (lf 12953460909) (lf 12953460909)) (node (lf 14832803997) (lf 6051207673089068548108) (lf 14832803997) (lf 14832803997)) (lf 3187075)) (node (node (lf 117110136348821) (lf 1008892085283848220) (lf 117110136348821) (lf 117110136348821)) (node (lf 11732417495893935505438) (lf 8053899354) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 7584211047) (lf 7969930297422576746566) (lf 7584211047) (lf 7584211047)) (lf 954857688062918700)) (node (node (lf 6375596059) (lf 94565517049900) (lf 6375596059) (lf 6375596059)) (node (lf 99740291179273090748661770) (lf 1130507970141470742) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 3260675) (lf 9060679738))) (node (node (node (lf 4630618117) (lf 774702705905336344) (lf 4630618117) (lf 4630618117)) (node (lf 26941055131685) (lf 112162400682060) (lf 26941055131685) (lf 26941055131685)) (node (lf 122610110881991) (lf 1130525566220091472) (lf 122610110881991) (lf 122610110881991)) (lf 3457357)) (node (node (lf 5435957261) (lf 7822194192156302082076) (lf 5435957261) (lf 5435957261)) (node (lf 3557187605) (lf 105561170165824) (lf 3557187605) (lf 3557187605)) (node (lf 15034212566) (lf 747678909386244116) (lf 15034212566) (lf 15034212566)) (lf 12214951943)) (node (node (lf 118209782161559) (lf 810742498040643628) (lf 118209782161559) (lf 118209782161559)) (node (lf 5033746499) (lf 137999850315814) (lf 5033746499) (lf 5033746499)) (lf 974931) (lf 954862086377865268)) (node (node (lf 123158188458128) (lf 1008905279020417076) (lf 123158188458128) (lf 123158188458128)) (node (lf 114912724082885) (lf 1130514567479771162) (lf 114912724082885) (lf 114912724082885)) (lf 3162383) (lf 112159515033676))) (node (node (node (lf 1122439) (lf 954863186761908248) (lf 1122439) (lf 1122439)) (node (lf 1062946280693907596) (lf 12214796378) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 66526963769431) (lf 7674521149379438624776) (lf 66526963769431) (lf 66526963769431)) (lf 3375457)) (node (node (lf 1812111379) (lf 810733701947621404) (lf 1812111379) (lf 1812111379)) (node (lf 1107989974220062870) (lf 8265105231896812109908) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1859747) (lf 7305703369191469744150) (lf 1859747) (lf 1859747)) (lf 963853892469833752)) (node (node (lf 10268893321) (lf 94564845568044) (lf 10268893321) (lf 10268893321)) (node (lf 14295802051) (lf 1130517864806744072) (lf 14295802051) (lf 14295802051)) (lf 991349) (lf 105565331218496)) (node (node (lf 1315079681447600132) (lf 918833288083767348) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 7449747535) (lf 1130507971215212582) (lf 7449747535) (lf 7449747535)) (lf 3490077) (lf 117656804786262)))) (node (node (node (node (lf 155659) (lf 123154631426144) (lf 155659) (lf 155659)) (node (lf 10847144907794593103878) (lf 1008905280631341108) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 6107603027) (lf 1130514568956166192) (lf 6107603027) (lf 6107603027)) (lf 3391797)) (node (node (lf 42334217805837) (lf 918817894384107544) (lf 42334217805837) (lf 42334217805837)) (node (lf 855780697969082534) (lf 7114375226) (lf 855780697969082534) (lf 855780697969082534)) (node (lf 119311374647448) (lf 6051198665889813790732) (lf 119311374647448) (lf 119311374647448)) (lf 3359091)) (node (node (lf 99516071190675) (lf 864776897476165660) (lf 99516071190675) (lf 99516071190675)) (node (lf 4094124061) (lf 1008923972329013334) (lf 4094124061) (lf 4094124061)) (node (lf 1941613) (lf 7969903260431649685546) (lf 1941613) (lf 1941613)) (lf 1008892087766876188)) (node (node (lf 1286173) (lf 963864885103083564) (lf 1286173) (lf 1286173)) (node (lf 5436383241) (lf 1130494775867523092) (lf 5436383241) (lf 5436383241)) (lf 7986864191) (lf 12214796299))) (node (node (node (lf 1597579) (lf 7084252369413516525592) (lf 1597579) (lf 1597579)) (node (lf 32438747504683) (lf 954868686333313088) (lf 32438747504683) (lf 32438747504683)) (node (lf 990910679573217428) (lf 1130525565414785092) (lf 990910679573217428) (lf 990910679573217428)) (lf 3227975)) (node (node (lf 385055) (lf 1008889886931681304) (lf 385055) (lf 385055)) (node (lf 864788446912544912) (lf 963875879414054976) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 53332690034775) (lf 6272586616372495335436) (lf 53332690034775) (lf 53332690034775)) (lf 3416479)) (node (node (lf 7822230220957885309074) (lf 85769021341724) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 12886466734) (lf 123152416686176) (lf 12886466734) (lf 12886466734)) (node (lf 7449960495) (lf 8191327260602071187536) (lf 7449960495) (lf 7449960495)) (lf 94567328989228)) (node (node (lf 10537345169) (lf 864791196093382708) (lf 10537345169) (lf 10537345169)) (node (lf 13691871370) (lf 1130517865746268182) (lf 13691871370) (lf 13691871370)) (lf 3449251) (lf 963875882433953856))) (node (node (node (lf 13221568645) (lf 810731499703140376) (lf 13221568645) (lf 13221568645)) (node (lf 24741897609229) (lf 1008922876978135124) (lf 24741897609229) (lf 24741897609229)) (node (lf 122609976533143) (lf 138003205701720) (lf 122609976533143) (lf 122609976533143)) (lf 3424597)) (node (node (lf 9731940489) (lf 774704904660156444) (lf 9731940489) (lf 9731940489)) (node (lf 93091568025196665124454420) (lf 954875278302806092) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1585320401457315920) (lf 7674728321559367811092) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 774702707851493400)) (node (node (lf 963870385950048390) (lf 864791195556511788) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 13624713411) (lf 138003608412254) (lf 13624713411) (lf 13624713411)) (lf 13651122103079349665842) (lf 98965375369268)) (node (node (lf 2886000675) (lf 98964100038708) (lf 2886000675) (lf 2886000675)) (node (lf 114912724033677) (lf 137999044952090) (lf 114912724033677) (lf 114912724033677)) (lf 3293455) (lf 1008922873824018516))) (node (node (node (lf 9739988966106397196292) (lf 100065759510552) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 3288719403) (lf 123157517107296) (lf 3288719403) (lf 3288719403)) (node (lf 66526426882073) (lf 6272631650169745866760) (lf 66526426882073) (lf 66526426882073)) (lf 3514795)) (node (node (lf 10134659219) (lf 864791194482769948) (lf 10134659219) (lf 10134659219)) (node (lf 8120606745) (lf 1008922871609426004) (lf 8120606745) (lf 8120606745)) (node (lf 129757540286628) (lf 8191327228716233981974) (lf 129757540286628) (lf 129757540286628)) (lf 1008889888743620632)) (node (node (lf 14563877013) (lf 7527136367765052981292) (lf 14563877013) (lf 14563877013)) (node (lf 14295801989) (lf 1130485979237498892) (lf 14295801989) (lf 14295801989)) (lf 8121147495) (lf 116560447496276)) (node (node (lf 12148056227) (lf 954862084163272756) (lf 12148056227) (lf 12148056227)) (node (lf 6375989319) (lf 1130517866820010022) (lf 6375989319) (lf 6375989319)) (lf 3211559) (lf 123154631229530)))) (node (node (node (node (lf 548883) (lf 9329049702) (lf 548883) (lf 548883)) (node (lf 11879637157) (lf 98963563561012) (lf 11879637157) (lf 11879637157)) (node (lf 14295916739) (lf 138000521347120) (lf 14295916739) (lf 14295916739)) (lf 3277113)) (node (node (lf 112711552868493) (lf 954846691000483864) (lf 112711552868493) (lf 112711552868493)) (node (lf 62125695672337) (lf 7822338327135587500096) (lf 62125695672337) (lf 62125695672337)) (node (lf 50033349713947) (lf 7010429357724455305228) (lf 50033349713947) (lf 50033349713947)) (lf 3252619)) (node (node (lf 117110136283283) (lf 918820093944234012) (lf 117110136283283) (lf 117110136283283)) (node (lf 4094074925) (lf 117655798104150) (lf 4094074925) (lf 4094074925)) (node (lf 7584194637) (lf 972874283917967408) (lf 7584194637) (lf 7584194637)) (lf 85771236081692)) (node (node (lf 10537361557) (lf 94565516918828) (lf 10537361557) (lf 10537361557)) (node (lf 1477229060987322376) (lf 1130514567077117972) (lf 1477229060987322376) (lf 1477229060987322376)) (lf 210014640652350) (lf 9328869434))) (node (node (node (lf 7158066364012550996100) (lf 702645112806801432) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 90068884478223274941366282) (lf 105565330915392) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1761367) (lf 1130522267014070342) (lf 1761367) (lf 1761367)) (lf 3457353)) (node (node (lf 1187975) (lf 83570400772120) (lf 1187975) (lf 1187975)) (node (lf 3959840787) (lf 963875880890449984) (lf 3959840787) (lf 3959840787)) (node (lf 6376087639) (lf 8191327223218675843084) (lf 6376087639) (lf 6376087639)) (lf 3539325)) (node (node (lf 1237015) (lf 819754099771080748) (lf 1237015) (lf 1237015)) (node (lf 4362592305) (lf 123153356243040) (lf 4362592305) (lf 4362592305)) (lf 62129856716849) (lf 100067638829108)) (node (node (lf 15101075613) (lf 100067638460468) (lf 15101075613) (lf 15101075613)) (node (lf 44535388921925) (lf 1130493676758532122) (lf 44535388921925) (lf 44535388921925)) (lf 3178761) (lf 1008911876090232843))) (node (node (node (lf 11074183301) (lf 8264952076524132401176) (lf 11074183301) (lf 11074183301)) (node (lf 90673421238057828838834188) (lf 116560447340628) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 9076770979996205891734) (lf 6272523563778688778248) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3424599)) (node (node (lf 1187977) (lf 819754098697338908) (lf 1187977) (lf 1187977)) (node (lf 12148048020) (lf 1008918473160212556) (lf 12148048020) (lf 12148048020)) (node (lf 15101321433) (lf 972858890755178516) (lf 15101321433) (lf 15101321433)) (lf 100065759780888)) (node (node (lf 1677910025) (lf 100067101687852) (lf 1677910025) (lf 1677910025)) (node (lf 14161633475) (lf 1130485978969063432) (lf 14161633475) (lf 14161633475)) (lf 2023603) (lf 98965107179572)) (node (node (lf 6644129827) (lf 8265006135112823734324) (lf 6644129827) (lf 6644129827)) (node (lf 8117504253868195217548) (lf 1130507971080994852) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 3227927) (lf 116557293224020))) (node (node (node (lf 106507) (lf 83569997725720) (lf 106507) (lf 106507)) (node (lf 3154468903) (lf 12214730858) (lf 3154468903) (lf 3154468903)) (node (lf 8120901717) (lf 855758703373565960) (lf 8120901717) (lf 8120901717)) (lf 3359083)) (node (node (lf 10403111059) (lf 100066027847708) (lf 10403111059) (lf 10403111059)) (node (lf 34638710399003) (lf 116555346919508) (lf 34638710399003) (lf 34638710399003)) (node (lf 61029808136231) (lf 7969849208440028119066) (lf 61029808136231) (lf 61029808136231)) (lf 83571944325144)) (node (node (lf 32437673631771) (lf 7822338316140471222316) (lf 32437673631771) (lf 32437673631771)) (node (lf 6912925767) (lf 1130496974353940492) (lf 6912925767) (lf 6912925767)) (lf 7986798679) (lf 12214952026)) (node (node (lf 12148056197) (lf 963869283149594676) (lf 12148056197) (lf 12148056197)) (node (lf 7583965263) (lf 1130500274902138922) (lf 7583965263) (lf 7583965263)) (lf 3326247) (lf 7114276871)))) (node (node (node (node (lf 1138821) (lf 9329115238) (lf 1138821) (lf 1138821)) (node (lf 1450151) (lf 112162400469050) (lf 1450151) (lf 1450151)) (node (lf 1744981) (lf 1130517868430622782) (lf 1744981) (lf 1744981)) (lf 3473723)) (node (node (lf 6346382602072256233604) (lf 963853889986805784) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 91882494649641645491191824) (lf 918839884616663104) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 1558295504352788506) (lf 7674512144379207122956) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3449251)) (node (node (lf 117108257235077) (lf 8265105201110486532124) (lf 117108257235077) (lf 117108257235077)) (node (lf 4362592315) (lf 123152819290202) (lf 4362592315) (lf 4362592315)) (node (lf 1941677) (lf 972881980499361854) (lf 1941677) (lf 1941677)) (lf 100067101958188)) (node (node (lf 10537312397) (lf 1008900882584829996) (lf 10537312397) (lf 10537312397)) (node (lf 58829979623499) (lf 1130493676490096662) (lf 58829979623499) (lf 58829979623499)) (lf 3187075) (lf 9060565050))) (node (node (node (lf 2483101701) (lf 7822194189957278826520) (lf 2483101701) (lf 2483101701)) (node (lf 95669055742090) (lf 954875283403079756) (lf 95669055742090) (lf 95669055742090)) (node (lf 47834326425623) (lf 1130517869235929162) (lf 47834326425623) (lf 47834326425623)) (lf 3260747)) (node (node (lf 95667176423558) (lf 819749700650762268) (lf 95667176423558) (lf 95667176423558)) (node (lf 12282388643) (lf 105561170067520) (lf 12282388643) (lf 12282388643)) (node (lf 105784551419033653416149022) (lf 8191029990041315360788) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3441023)) (node (node (lf 10256777027746147745798) (lf 7822230229749414133804) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 12953567408) (lf 8053981286) (lf 12953567408) (lf 12953567408)) (lf 1657386792527724592) (lf 98965375107124)) (node (node (lf 105563586494608) (lf 100067638640692) (lf 105563586494608) (lf 105563586494608)) (node (lf 44535388872717) (lf 1130500273828397082) (lf 44535388872717) (lf 44535388872717)) (lf 3293449) (lf 105561169854475))) (node (node (node (lf 73735) (lf 810731503863889944) (lf 73735) (lf 73735)) (node (lf 95119232770189) (lf 123157516910682) (lf 95119232770189) (lf 95119232770189)) (node (lf 53332287348821) (lf 7305577260705321746440) (lf 53332287348821) (lf 53332287348821)) (lf 3473755)) (node (node (lf 1712273) (lf 7822230220953321111580) (lf 1712273) (lf 1712273)) (node (lf 855784546461073558) (lf 112158239932492) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1013431976714764496) (lf 7305658333195195957270) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 864774700667502616)) (node (node (lf 48929945329673) (lf 864785690750566444) (lf 48929945329673) (lf 48929945329673)) (node (lf 5704884293) (lf 1130500272620437512) (lf 5704884293) (lf 5704884293)) (lf 1859795) (lf 12214951994)) (node (node (lf 15235113123) (lf 864790092555223092) (lf 15235113123) (lf 15235113123)) (node (lf 8707854109071898083468) (lf 1130525563267301412) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 3244315) (lf 1008923973604081750))) (node (node (node (lf 1155211) (lf 7896071238244798824472) (lf 1155211) (lf 1155211)) (node (lf 7449468967) (lf 105561169854522) (lf 7449468967) (lf 7449468967)) (node (lf 6510288921) (lf 7674737322161552801800) (lf 6510288921) (lf 6510288921)) (lf 3244399)) (node (node (lf 46732801122323) (lf 100066028027932) (lf 46732801122323) (lf 46732801122323)) (node (lf 32439015923739) (lf 116556286476372) (lf 32439015923739) (lf 32439015923739)) (node (lf 61030211084363) (lf 855774096536354852) (lf 61030211084363) (lf 61030211084363)) (lf 810733703893778460)) (node (node (lf 85231410240267290920763402) (lf 918828890037256236) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 14362927238) (lf 1130512367516958732) (lf 14362927238) (lf 14362927238)) (lf 1693419988264583256) (lf 12214648843)) (node (node (lf 12148121765) (lf 1008905279020679220) (lf 12148121765) (lf 12148121765)) (node (lf 7584096337) (lf 1130514568553513002) (lf 7584096337) (lf 7584096337)) (lf 3260715) (lf 123152148201479))))) (node (node (node (node (node (lf 548869) (lf 123153356161031) (lf 548869) (lf 548869)) (node (lf 10847144907794593103878) (lf 1008905279423381556) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 14027423888) (lf 1130507971886301232) (lf 14027423888) (lf 14027423888)) (lf 3244337)) (node (node (lf 24740152582149) (lf 864774699392434200) (lf 24740152582149) (lf 24740152582149)) (node (lf 11745452199) (lf 7516930106) (lf 11745452199) (lf 11745452199)) (node (lf 123709622509721) (lf 972852293685411848) (lf 123709622509721) (lf 123709622509721)) (lf 3457393)) (node (node (lf 46732801187861) (lf 7822284264148849655836) (lf 46732801187861) (lf 46732801187861)) (node (lf 4362575931) (lf 117655797973078) (lf 4362575931) (lf 4362575931)) (node (lf 13355938164705535475786) (lf 8191327237512327004198) (lf 13355938164705535475786) (lf 13355938164705535475786)) (lf 954848892238331932)) (node (node (lf 10470252682) (lf 954857687056285740) (lf 10470252682) (lf 10470252682)) (node (lf 5436399625) (lf 137998105427980) (lf 5436399625) (lf 5436399625)) (lf 1941725) (lf 12214730763))) (node (node (node (lf 1335431) (lf 6346382606463792283672) (lf 1335431) (lf 1335431)) (node (lf 1450121) (lf 12214730810) (lf 1450121) (lf 1450121)) (node (lf 119311307415701) (lf 1130512371275055172) (lf 119311307415701) (lf 119311307415701)) (lf 3350935)) (node (node (lf 139275) (lf 83570937511960) (lf 139275) (lf 139275)) (node (lf 11879686289) (lf 954868681233039424) (lf 11879686289) (lf 11879686289)) (node (lf 14832738461) (lf 6272568601973985820684) (lf 14832738461) (lf 14832738461)) (lf 3219847)) (node (node (lf 117110136283269) (lf 1008892085552283676) (lf 117110136283269) (lf 117110136283269)) (node (lf 106115691372719) (lf 7517061210) (lf 106115691372719) (lf 106115691372719)) (node (lf 7584211023) (lf 8191327255104513048646) (lf 7584211023) (lf 7584211023)) (lf 963864887317676076)) (node (node (lf 4228112407) (lf 94566053920812) (lf 4228112407) (lf 4228112407)) (node (lf 99740291233317385855918090) (lf 1130511268676403222) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 3285391) (lf 9329115194))) (node (node (node (lf 9463472261) (lf 774702706307989528) (lf 9463472261) (lf 9463472261)) (node (lf 33538393350187) (lf 112162400714828) (lf 33538393350187) (lf 33538393350187)) (node (lf 122610110881943) (lf 114357061926992) (lf 122610110881943) (lf 122610110881943)) (lf 3490125)) (node (node (lf 3288473609) (lf 7895981168451274506268) (lf 3288473609) (lf 3288473609)) (node (lf 4094074917) (lf 105560633327680) (lf 4094074917) (lf 4094074917)) (node (lf 1827030) (lf 7969759133148945661972) (lf 1827030) (lf 1827030)) (lf 123154362793995)) (node (node (lf 118209782145171) (lf 810742498443296812) (lf 118209782145171) (lf 118209782145171)) (node (lf 5570650179) (lf 138000521404464) (lf 5570650179) (lf 5570650179)) (lf 974899) (lf 963869285364187188)) (node (node (lf 1335331) (lf 98962892079156) (lf 1335331) (lf 1335331)) (node (lf 114912724082829) (lf 1130517866014703642) (lf 114912724082829) (lf 114912724082829)) (lf 3211535) (lf 112159515082828))) (node (node (node (lf 1237127) (lf 963870386016665624) (lf 1237127) (lf 1237127)) (node (lf 1062944631225090188) (lf 123157516959840) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 53332287348761) (lf 7969669054559328321544) (lf 53332287348761) (lf 53332287348761)) (lf 3408225)) (node (node (lf 1812127763) (lf 810733702350274588) (lf 1812127763) (lf 1812127763)) (node (lf 9076653868811560468630) (lf 963886875604074580) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1859781) (lf 855766399954960406) (lf 1859781) (lf 1859781)) (lf 83571944144920)) (node (node (lf 14563877015) (lf 94565114003500) (lf 14563877015) (lf 14563877015)) (node (lf 14295867589) (lf 1130525561388253192) (lf 14295867589) (lf 14295867589)) (lf 958549) (lf 112162400985164)) (node (node (lf 11611185315) (lf 7896161325630509187124) (lf 11611185315) (lf 11611185315)) (node (lf 5302214727) (lf 1130511269750145062) (lf 5302214727) (lf 5302214727)) (lf 3522845) (lf 117656804851798)))) (node (node (node (node (lf 286731) (lf 7114375179) (lf 286731) (lf 286731)) (node (lf 12282290339) (lf 98963160875060) (lf 12282290339) (lf 12282290339)) (node (lf 5704933395) (lf 1130517867491098672) (lf 5704933395) (lf 5704933395)) (lf 3522869)) (node (node (lf 80999653353768227677749252) (lf 918817894920978456) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1450033) (lf 7517028410) (lf 1450033) (lf 1450033)) (node (lf 123159866687640) (lf 6124985642184786214924) (lf 123159866687640) (lf 123159866687640)) (lf 3391859)) (node (node (lf 117108257235091) (lf 864776897878818844) (lf 117108257235091) (lf 117108257235091)) (node (lf 4362575925) (lf 117654858547286) (lf 4362575925) (lf 4362575925)) (node (lf 7584194667) (lf 936842188364054570) (lf 7584194667) (lf 7584194667)) (lf 85768752300043)) (node (node (lf 1279055281468424212) (lf 963864886311043116) (lf 1279055281468424212) (lf 1279055281468424212)) (node (lf 5973254153) (lf 1130496974890811412) (lf 5973254153) (lf 5973254153)) (lf 7986733119) (lf 12214952056))) (node (node (node (lf 1335443) (lf 7895909108658213191704) (lf 1335443) (lf 1335443)) (node (lf 58827026571307) (lf 963875885588070464) (lf 58827026571307) (lf 58827026571307)) (node (lf 972894631594852500) (lf 138001863524420) (lf 972894631594852500) (lf 972894631594852500)) (lf 3293511)) (node (node (lf 647199) (lf 1008889887468552216) (lf 647199) (lf 647199)) (node (lf 1466419) (lf 8265105220901695832128) (lf 1466419) (lf 1466419)) (node (lf 6510338139) (lf 7969687071156861091852) (lf 6510338139) (lf 6510338139)) (lf 3441021)) (node (node (lf 7822230218758660702340) (lf 85769423994908) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12819284142) (lf 123152819339360) (lf 12819284142) (lf 12819284142)) (lf 110620845065368920025317422) (lf 94567329038380)) (node (node (lf 12953297049) (lf 918834391621926964) (lf 12953297049) (lf 12953297049)) (node (lf 112163810721930) (lf 1130522263792844822) (lf 112163810721930) (lf 112163810721930)) (lf 3482023) (lf 963875882702389312))) (node (node (node (lf 10000375941) (lf 7527082313574408159256) (lf 10000375941) (lf 10000375941)) (node (lf 26941055082509) (lf 116560447193172) (lf 26941055082509) (lf 26941055082509)) (node (lf 9076798002144061571270) (lf 138003608354910) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3473749)) (node (node (lf 1187981) (lf 774704904928591900) (lf 1187981) (lf 1187981)) (node (lf 12148162724) (lf 954875279242330188) (lf 12148162724) (lf 12148162724)) (node (lf 193520556818520) (lf 7674737328758622568468) (lf 193520556818520) (lf 193520556818520)) (lf 774702708119928856)) (node (node (lf 1253401) (lf 918834391085056044) (lf 1253401) (lf 1253401)) (node (lf 13624729795) (lf 16845283438) (lf 13624729795) (lf 13624729795)) (lf 2056439) (lf 1008905281637974068)) (node (node (lf 3422871587) (lf 7527136372163099492404) (lf 3422871587) (lf 3422871587)) (node (lf 121510062301325) (lf 1130494776941264932) (lf 121510062301325) (lf 121510062301325)) (lf 3326223) (lf 116555078336523))) (node (node (node (lf 10268778629) (lf 100065759543320) (lf 10268778629) (lf 10268778629)) (node (lf 3288719399) (lf 12214681702) (lf 3288719399) (lf 3288719399)) (node (lf 6510288981) (lf 6493992579054663139336) (lf 6510288981) (lf 6510288981)) (lf 3359079)) (node (node (lf 10403094675) (lf 918834390011314204) (lf 10403094675) (lf 10403094675)) (node (lf 8120705049) (lf 1008922871877861460) (lf 8120705049) (lf 8120705049)) (node (lf 56631493189671) (lf 7453250302382673575962) (lf 56631493189671) (lf 56631493189671)) (lf 83571944243224)) (node (node (lf 14563877001) (lf 864785693569187884) (lf 14563877001) (lf 14563877001)) (node (lf 954875284410613892) (lf 1130488178260787212) (lf 954875284410613892) (lf 954875284410613892)) (lf 8121147479) (lf 117659959091286)) (node (node (lf 12148121765) (lf 954862084565925940) (lf 12148121765) (lf 12148121765)) (node (lf 7449731143) (lf 1130522264866586662) (lf 7449731143) (lf 7449731143)) (lf 3227943) (lf 9060532314)))) (node (node (node (node (lf 548899) (lf 8053899271) (lf 548899) (lf 548899)) (node (lf 11208532105) (lf 98964100431924) (lf 11208532105) (lf 11208532105)) (node (lf 14295916691) (lf 1130511271360757822) (lf 14295916691) (lf 14295916691)) (lf 3309881)) (node (node (lf 95118293049477) (lf 954846691403137048) (lf 95118293049477) (lf 95118293049477)) (node (lf 11215908654132681342992) (lf 7896125303430559924288) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1558297154224275530) (lf 7231790286609372577804) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3375481)) (node (node (lf 99516339658901) (lf 8265096193911231774748) (lf 99516339658901) (lf 99516339658901)) (node (lf 4094074909) (lf 117655798153302) (lf 4094074909) (lf 4094074909)) (node (lf 7584194605) (lf 882809987951788094) (lf 7584194605) (lf 7584194605)) (lf 810742494416699399)) (node (node (lf 10537361549) (lf 94566053789740) (lf 10537361549) (lf 10537361549)) (node (lf 1477229061658411016) (lf 1130525562193559572) (lf 1477229061658411016) (lf 1477229061658411016)) (lf 210014640521278) (lf 123154362794042))) (node (node (node (lf 1089541) (lf 6641602569237720039448) (lf 1089541) (lf 1089541)) (node (lf 90068884532267570048622602) (lf 105565330948160) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 52232775721031) (lf 1130525565549002822) (lf 52232775721031) (lf 52232775721031)) (lf 3162443)) (node (node (lf 1433745) (lf 83570937643032) (lf 1433745) (lf 1433745)) (node (lf 12282405043) (lf 963875881427320896) (lf 12282405043) (lf 12282405043)) (node (lf 6376087583) (lf 7305586274501646270484) (lf 6376087583) (lf 6376087583)) (lf 3359103)) (node (node (lf 47830836387863) (lf 810742494819418156) (lf 47830836387863) (lf 47830836387863)) (node (lf 4362575921) (lf 123153356292192) (lf 4362575921) (lf 4362575921)) (lf 1657386792662171728) (lf 100067638149131)) (node (node (lf 15100747921) (lf 1008906384169500724) (lf 15100747921) (lf 15100747921)) (node (lf 59928820162635) (lf 1130494776270176282) (lf 59928820162635) (lf 59928820162635)) (lf 3211529) (lf 105559961894923))) (node (node (node (lf 13221666949) (lf 810731502655930392) (lf 13221666949) (lf 13221666949)) (node (lf 90673421238059478307602444) (lf 1008923976489762902) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 9076798002144061472918) (lf 6493884492663606050824) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3490135)) (node (node (lf 11879456905) (lf 810733698726395932) (lf 11879456905) (lf 11879456905)) (node (lf 105015642841255) (lf 112158239834188) (lf 105015642841255) (lf 105015642841255)) (node (lf 15101321425) (lf 6272586621870053474326) (lf 15101321425) (lf 15101321425)) (lf 100065758871563)) (node (node (lf 48929945346057) (lf 100067101720620) (lf 48929945346057) (lf 48929945346057)) (node (lf 8338874188302428700867) (lf 1130488177992351752) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 2056419) (lf 98965375615028)) (node (node (lf 11476967587) (lf 864790091347263540) (lf 11476967587) (lf 11476967587)) (node (lf 8707800064226900869260) (lf 1130512369127571492) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 3277079) (lf 116557561659476))) (node (node (node (lf 221195) (lf 83570937249816) (lf 221195) (lf 221195)) (node (lf 4228243499) (lf 12214796394) (lf 4228243499) (lf 4228243499)) (node (lf 5973385241) (lf 7305793433487435923464) (lf 5973385241) (lf 5973385241)) (lf 3391851)) (node (node (lf 12013723795) (lf 1008906382558887964) (lf 12013723795) (lf 12013723795)) (node (lf 33539064422427) (lf 116555749572692) (lf 33539064422427) (lf 33539064422427)) (node (lf 13208400242012121219142) (lf 7969903251635556663322) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 83572212760600)) (node (node (lf 50029725442067) (lf 8265060173910305767468) (lf 50029725442067) (lf 50029725442067)) (node (lf 98531217821735768159698950) (lf 1130500272888872972) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 16577650871) (lf 123157517230176)) (node (node (lf 1482917) (lf 963869283418030132) (lf 1482917) (lf 1482917)) (node (lf 6510223437) (lf 1130507971483648042) (lf 6510223437) (lf 6510223437)) (lf 3162411) (lf 9329000538)))) (node (node (node (node (lf 1204357) (lf 7517061127) (lf 1204357) (lf 1204357)) (node (lf 1368201) (lf 116560447045690) (lf 1368201) (lf 1368201)) (node (lf 12544308436063486623812) (lf 1130522266477199422) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 3506491)) (node (node (lf 7526974222789667537028) (lf 963853890255241240) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 11216124835161333678096) (lf 918839885153534016) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 15101305045) (lf 7969660049559096819724) (lf 15101305045) (lf 15101305045)) (lf 3473785)) (node (node (lf 117110136316053) (lf 963856089681149980) (lf 117110136316053) (lf 117110136316053)) (node (lf 4362592303) (lf 123153356161114) (lf 4362592303) (lf 4362592303)) (node (lf 15906480301) (lf 7674737355146901635140) (lf 15906480301) (lf 15906480301)) (lf 100067101212683)) (node (node (lf 990878240020267148) (lf 94565114363948) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 58829979639883) (lf 1130494776001740822) (lf 58829979639883) (lf 58829979639883)) (lf 3195139) (lf 9329000506))) (node (node (node (lf 4630585349) (lf 7895981166252251250712) (lf 4630585349) (lf 4630585349)) (node (lf 94569476931722) (lf 963882482657837132) (lf 94569476931722) (lf 94569476931722)) (node (lf 52232641372183) (lf 1130522267282505802) (lf 52232641372183) (lf 52232641372183)) (lf 3293515)) (node (node (lf 1187857) (lf 774704901707366428) (lf 1187857) (lf 1187857)) (node (lf 12282388627) (lf 1008911876493148224) (lf 12282388627) (lf 12282388627)) (node (lf 15034212566) (lf 7969687075554907602964) (lf 15034212566) (lf 15034212566)) (lf 3473791)) (node (node (lf 10256777031044749778950) (lf 810742496966901804) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 1597507) (lf 8053981290) (lf 1597507) (lf 1597507)) (lf 974965) (lf 864790093830291508)) (node (node (lf 123155772539024) (lf 100067638706228) (lf 123155772539024) (lf 123155772539024)) (node (lf 12249124497688531386380) (lf 1130507970409906202) (lf 12249124497688531386380) (lf 12249124497688531386380)) (lf 3178765) (lf 105562445381696))) (node (node (node (lf 188423) (lf 100065759150104) (lf 188423) (lf 188423)) (node (lf 97318390243469) (lf 12214648922) (lf 97318390243469) (lf 97318390243469)) (node (lf 5973401685) (lf 7674512142180183867400) (lf 5973401685) (lf 5973401685)) (lf 3490139)) (node (node (lf 14027202705) (lf 810733700873879580) (lf 14027202705) (lf 14027202705)) (node (lf 1107989974220161190) (lf 112157703094348) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1859683) (lf 6494019608349008805910) (lf 1859683) (lf 1859683)) (lf 954846692946640920)) (node (node (lf 5972893717) (lf 918828887084318764) (lf 5972893717) (lf 5972893717)) (node (lf 5704818693) (lf 1130507969201946632) (lf 5704818693) (lf 5704818693)) (lf 1859763) (lf 105565330604039)) (node (node (lf 8338730055520019054755) (lf 8265060178308352278580) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 5436465227) (lf 137999716040740) (lf 5436465227) (lf 5436465227)) (lf 3277083) (lf 117654589980679))) (node (node (node (lf 1269899) (lf 8265006119719660945432) (lf 1269899) (lf 1269899)) (node (lf 7449600047) (lf 1008922871206674490) (lf 7449600047) (lf 7449600047)) (node (lf 66526963769369) (lf 7969885227341442498568) (lf 66526963769369) (lf 66526963769369)) (lf 3285391)) (node (node (lf 29139004497941) (lf 864776894657544220) (lf 29139004497941) (lf 29139004497941)) (node (lf 11584834534455804051498) (lf 116556286525524) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 61030211084331) (lf 891802893555384356) (lf 61030211084331) (lf 61030211084331)) (lf 810733704162213916)) (node (node (lf 85232590831888008332066826) (lf 7896161321232462676012) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 5436399685) (lf 1130514566540247052) (lf 5436399685) (lf 5436399685)) (lf 892989) (lf 12214952038)) (node (node (lf 11611185285) (lf 98962892341300) (lf 11611185285) (lf 11611185285)) (node (lf 7583965201) (lf 1130517867088445482) (lf 7583965201) (lf 7583965201)) (lf 3457325) (lf 123154362843232))))))
set_option maxRecDepth 524288 in
private def p23754 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x177c6f38bcd1ae205bc5b4805d0016097c60a825d180a09b46e2859d0ba617ac6d48bf305b22ecc4b08def834204e26e2cde91ae2177c005825f182a05bc5b480c704ba301413682430ab6153c2da860311e60a5c1988dc49bd3177c005825f182a05bc5b4805d04ba301413682a9048637a4196828b17e636a42f5859d1ae937a62ef8d7100fa0aa46f44deb8e6202f26f3c1971bc935d6063805d0b6a180c14b8331037a06746ba4d718bbe002c12f8c1502de2da4063805d04ba3014136824306560cbc198828b17e607346b84d75973200ec0ad806c91e701740a7816300da00ec5cc416f8bbe014415485590a9e35d41958db902ca06bc0b781b9176631342618c4f08a610e44794db980ca01c26bac5df00a2085c03282a90ab6153c6e982e29ae30a5c6ba8204914b1a942f545df801616b4142832d00160a942d6c58304ca09a404082890b590aa60058583016602dc19682a9019e099413485ad83ae0902005cdbd180a16b46f68c1504922e1c0678dbd180a37b460a85ad04922e1c03e824517be0144398809d033a2e640cb8bcd0bbe063400545df80a2053c0ad807116d1002e2d68dbd180a37b460a8249170e01f41228bdf00a202740ce8b99014209b403c80e51bd6002c5d9805f034204e42ea85a30b9202c42ef8d57188621ce627863d87be373a005cdeb0b5a36f46028ded182a09245c3807d048a2f7c028809d0142002c2ef8c430926313c6aa8c49098e111c6268385089a30ea005cc1504922e1c0058c430bbf35dc1e483c7187630bc1bf8c4883071a9c2e3400b982a09245c3819d173203941d9826d00fa01e46f38c4907be002c6dc8c4f10e618f42d385df030608c44528b27035e0a4c55c487380f20e9c1d18231068a21cc61d81b11ae1002e0bf85db0bbe16842d385c70c7a02c400583a29bcf0ecc6aa83cd189e30bc6ab81a51bcd37ae6f685ad1b7a37ac6024ded850a0cec1964deb982a09140638bdf044a2da26f4c731064e02f26f3c34302fe0e8c2ef867f0c7937260588dc90b99379603f81868e63156c2a7806700d20b8c3984de38b3a16d40364de181da05226efc139040a37762eb867f0be1376e09c806d1bb3174c6ebc6a50b6936f60408dbc9bab011c6e9c16500e137461e383ac92c3038407389609b9f35546244dcd81060ec26e5c5d9039a37261028dc78b5617ca6e2c32d1b870a2c1714dc18d7619de35686769b7f17cc05885ab0b9936f6144823c9b7735546274db780fe36da6d4c1cd040926266dc84c3189d16b62d6832b06621a1c3988da9017209ac145828505122fcc60a8c0500c2073403c898901520a5c301859d0bee08cc6dc8c4f098636ec5e6817b02ea06d44644dbb836a061a6dcc1a9034a2ecc5e68db781ea062a4c4c3311b5631246aa8c4f1aae36cc06180c7170e2da44c4809d1b6b06bc0384db3852e36c605886031b5f1a942e24dab81960a5c301859d0b8a02c41ef83e11a8136a62d6832e9b4b013c04e4d5787da0fa46a0cc3b1aee310a398c0bb065d1a1e05b832e8b6714e42d7c5af0d0d16b66a089a70e620c6c6ab8b691352268c28784e10ae2165435b86bd0b6616b434086710a6e0e1c27b4d579312359a6a0c73108b60c6c4bf49898b06155c025804d09d925fe2b58595107735042be47319076269c41d89a91076265c18d85590a9e143c39885370d0216cc33a86b70b32165425584b50a86263c28384530926051c4b0cda717991cc63988c4d070a0e2c61d8d57185d20ee6d2883b189a12046d481431b4e2f342c2855908d211d44c4896112fe05e42168119118d36a6234883e907731340a281471b5630ec41d8c4301060ec41a68381185d20ee6268da9090221141ce8475070220ec41e8367185d36b60fb82ce9b57369c5e68c4d1aee11346218c4f092636a624088409b4f01fc0c54da59b4601a42c18557043e08645b484ed1aae31341c48c3a9b47156c2a782e29b43128c21545b18b621a826cfc14505c536762b6857c831f05e40c74d9b8ad6165a6ccc50d0b11365e34c860d8d5a18326cac57506ea11026c9c2b705a13646266864b0d5a199a6c7c413090a129408c842c9b1b047c168464d8d3a19326c5c6491b131ae432c46538d72194a6c3c28704750f4e251851b06ce0f4a6c2c5930a6e1adc35c86809b071a6c34e86689b03159c22f840b083d35fe00f803106dd35f6144823a8897113422580f89af7127c0df4d79869e0eaa6bbc083069e0ec26bac5eb1ae71a943014d71889a12fa0b5c06501aa05ac0384d6f8cfe175a6b6c06b06f135ae03280dd1ac9334e06a81650379334625083d8997b334c65e843b19a135a606a8165037d359e06a80651acb05bc0384d639aaa35726b0c16d0921357e25083dc88af02d40e143ab81060eaa228c4570aa6114226cc4d90b1135765b1849316cd356e6ac84509a9f020c1a68d4e9ab301ac6abc34b06f5355626b84c29aa701941bd4d5180ca03640384d4f878a0eaa6a6c419083615846a5c2cf03db08040f680349a93129c2c44d478d721aa26a2c5810bfe1a243584d43894216226a0c6971a7f1ae435b4d3d882a105c01a4d3b8a2e0a4c29e4d3983b20a1c1094d37895a104424b4d3588d211ec5574a5788d211ec52b4d33956e118c5614d318526145c129457d8aca15f256dc3f907fa2b6a697c3750725) (q (ReplayFast.packedGroup 6 0x204144823d048216b40108169819a374a06cc0430b4e36dc00580a71bea2f845dd8bfb07de05a406c8e2902ea24ba496c07d008e02720bac2730b0608941318bd10392081c2f785a30b9238ac0ba8523125905d60ba817901620a544c84e2b8a462a32497cb23151e05e44974e2980ce374c5edc585008e01240cf416980162fec1f78db71bea010c2d38067014e09cc5ff80cb0a6a2c8c54783bb070a0dfc05b8c0117f205a45ed4e2787d60fbc6184e258b4605ec7084e2380ce02f2710c20b1806387e2f781a51c33168c708c5c90161097603e8289047a09741144da38d2a18b21ddcdb7065a0cc414f86030b3a17142f580b104160eea458c5f30cc618ba2d3c06100c62fa21ddc17b176d0a760e68206814f010c00583bb053a02fc2d380671baa2f8c7088bf5039a36dc5de80bf014e01f413e8b5d0192303c6aa8229182601446d185a10bda22c26d1c07d1b4617e431c8dd1181a14142498235074e090c6f8c3b30141374603e8dd08b4f0a7405483bb0016010c5f1827d00c22e8c7088bf5039a37c45ae8de7177a081407385f10b4e175c0aa81389be3010c5f1800b077638445fa81cd17460a7405f80a904fa018403280471bce08145de85f101ce169c2eb81391aa7053c0384bd384622a3a395c345087e0dda14ec3bb00fa010c5f1800b1be238445fa8e1901760a743958bd2853b07346d1827d00c236dc5de829d040e13d46058d771aa6303405885050b8e168431c8c091826124c1d48e1d867e0dea14ecdb7177a368c13e80610bde168c2e4829d016138661dd807d0e6237a2708c07d0ab6153c144823d04ba0cbc1208021004e033c1718dd3045137c603b8079177a2fd46d382891bbf00bc1204bd39b4609f403080b10b92168c2f788b180c208146d481c717ea0a24120472b9bce377a1ddc00b1b46010c5f1827d00c216b45bb8dbd00ea2fd4458832b07762f4c058872b1b6e2ef414ec1a51826355414e8c0e9aa736dc5de81a51826302622684c697a709f403089558b92168c2f78da8877722c42d68dbd17ea2ddc0218be3001603045ae822516ee2f4c12683bb181613d44aa43bb96ee16142c18d771ab2303460483db0a0a0eec4bc4bdb809a01c2458c043001622c46078be30b5a36f45fa81cd04fa018410285ef0b4617242ad854f17b6354c1714da387d60fbc6068d771815354e0338b7700ea15642a78d5501ba304c1f880b101822d740b28da3064e02f400e802b005a35ac0a58d53089d368e6db858519a605ac0cf4bdb9b4636dc5de81a51aaa304a458cbe30b5a36f45fa81cd04fa018410285ef0b4617245bb8075018a0f940588da31b6e2ef40d28c13053b130c26384d5089a30441c28c0a8087002c1458df10b5a384414e832d065e0b64021872b9746377c0d48de51c1e304a021c33104f201e403488b104921cac70d8dc50a6a2eb40d08219178e2f6c6f2818d008537164d08529134922c65b681a103522dbc5c28de5032a35540d78b6b1702054c29a88b10a5222d214ec00b1c2209e403c8df10b5a36f41458069065a0cbc19882d91b8a38645b6829d048a2dc410b8b511c120f941f88b811aaa2e1214ecb6d00be09e403c872b053a2e0470dc0dd01793866198824900120f941f8872b017a03740dd84c318891cae39685290e55371613c807916ee2e8c6e28d55181e0f9470b821f16b937165d1827900f2304c1f88e1716ba085c6e28bd31b4e37940ca80e11b5e2e4270bc05f0072030470ac15512c1371610b8dc502d701240b5400980f2092406180089c2735dc61b4e119be216b46de800b17ea2dd470880c300ea09cc1458e0d065a0cbc19882d917420024704824f16b6085c5e84e119be216b46de828b065a0cbc16c8ba11bae06a46f28c031c1f06d42614e0d87ca0fc45ff8d551805382e07080e71b4e2eea304c0e70c11382602f80c702aa02c42e285c90b3a168c2da85d51c0f01b40018138853b032c1f2829c8087030c0218e05811e0a5c701c5c11c031a9c3024dff810602f26feca2712b208c453a46098c1202c26fdc6950ba937e62ea86950b9118262e58d6f02710a7605885350b9a0a742d5c5ab0c1137de6fb8bcb03522e6a6fbc1a1034a2ec2004c273052e36cc301800900be018c2ce8ba1175217dc6bb82350a0a2eaa6fac07700f22eea6f9c0cb018e2d926f8c28b00fa01a46f4c0cf0179377e5de81a11745375e5dd81a1174137165de8bd317462e440738dae9b4b01f40ce8da49b5f017c165815305e204e44c486109aeb18e41d249898d4a174a4b0c06d0bbf02c46d785b4855314ac058416f83b20902005c00b02de305414282a5065905be0b785df00fa0aa40058583051e098c1448241004e02f2479c44f0295097e13780611b9105be2ef800b04be305412e8c0504da01e4121816f031a37945e688f305160cbc19682d906622ecc10b805f03422da40638d7091e7177c005825f182a25845b480c704ba30145f981cd00c205bc136807900fa0aa41218d7511e60cac19881b9131235c2479cbf300c2156c2a782e3040a23cc6d5cdd70bd535d6063818d1bca2f341368079037a35d4198859d0bee08cc0ba8d719b5636cc6248d571b7525862ef800b04ba30145f981cd02de06346f28bcd00a20aa412f8c1504da01940388061029e05945d989610342377a0b7cde9029e) (ReplayFast.packedGroup 6 0x2c029804302d20a242d18ba10a0a153c2ad82e30656029c2788de51bce06d42d68b6d098609245d884b7132513c6054800b00a6010c0b482890b462e84282825f07d601ec0538273173637dc6aa84f11759168e021805302d20a242a7855b05c60cac053800b0b4606840d489551bae37dc2828d55178e14d453a49559b4e379407781b5035e130c6018b970a0a19f60a9886e89e314d427845a38086014c0b482890a9e156c171832b0662097c030800b07d60e6403d80a704e6382433e8b5b0a0a00246d48a6116a217bc6f385a316ae17246b18df3016119f60b482890a9e156c171832b06621a1c39883eb0b060894131863702d619f4282800912ae1abe1228b708cfb382c5e88daf171d18de0238db51259169e53a852514dd097e00583eb00f6014c05382730086156c2a78b9f04962f8428282e306561a1c198825f0966169c1128b588b4f017c0638155016236cc70b85c504862dcc2ce8da50b6a2e34279c03b00d912ce0d081a9176e2fc47078de484bf2f842c18263179e09144ab424b851205a62ad854f05c60cba029c04302d2014a06ccbeb09ea30c2029c0531b6e002c0218df501b2092c259825f17d614a427945a19c06024a299cdb1053513ce02180a70a5e002c29284f28a5f032c0618bed1ba22dca279c00b008635dc5f483ef0b4e029c13984f30536180c2ce867d164d13ce6bb8be9048a09245e78b73044a37445ac838717d9097e00580431b6e014c12584b301b237d4053825f001613d40e68061014e09cc61884f30b4214a400544f3801613d40538273048a09245eb8b7d044a37446198df307ca14d429484f180c22c9c548817b12aa02c2259cbb7178a13d46bb8bc2849703646db8df500a6029c021800b0a0a092c5db84f5178612cc1228bb5044a2d5c0338d5906fa2f04224838f179112ce0e680610d5d092e00580d90a0a0fac6db8df500a6029c1398043063613cc2978bf11812169c5f483450966092c29984f10536180c2ce86370cfa0ea2278c0cb1aaa2fb2259cdb71bea14142978bf118122fa427885a7168a14141f582730b0612cc4c8824705ee19f44b3859d04c607bc292860313920c3c14c467d8b8a17dc11a8237039605ec5e780b1044a031c5ac44f3801603646db8df500a6029c18d84f309ea19f43fa824b048e26445a58c0916992c6e2a685811a8e1a324c8c8f30b2d26362b28d9b11e716046a386b6903f30cc6048c448feb073403085050d5f09cc2d0c2350bf216842f68da88cfb014c00580d90a0a14be24984b38a4a2c9a14ac6af0b0103666db8df500a6002c053827300862f845dd806109ea2fec6bb8c09052a2ff460183eb034a124c05885c70b9216842d186390bde081427a8bfb1aee2ff41f580170a520ea2029cdb70016029c139804300a635dc60480d902d22f846018bbb17fa0fc403d829500c23024710417582ea02c214ac067017e031c0618b5b1baa2dd20bac5c90b4617bc105416981020a2411e81750b5a019c023816881b3014c6048db70016029c139804301b2097c28284b3176e0a545f844b380f201840e6829d046a17b41ddc6a70bf10a560058043014e014c12f850509262c8212fc079181235dc6db8067178a2fac62081a5039a0fc412f80bf018e030c5b18dd516fd036603c8c091aee36dc1398243048a092406c853505260a541dd8bc517d631040d28061053a0fc46df43bb87d6141429783bb00c223cc3fa43bb87d614142978079077601f425985a30bde0a745f68bb7179e034c2498051081219f455c44b380fa172405881a5096612dc5da8bc716362ae402880d30cfb06d404e452f80f22e145ee8bf1188a01f4028806101a6028414e83b3079a17b461685a1068635d206ccc091b6e09cc06c83eb0a0a14bc33e85a30bde207c5f8892f80c20a7240fc81f164e0a74479c493176d03661248245048601e46048d771b6e09cc5bf8bc517d62f646208061053a01441f881a50bda17bc2d085a30bb6172433e80b10a5e032c1188c3d00fa35dc6db8bc501a60274604818d188206940be80e51b4a2e52029cdb70016029c021805301b223cc4978245048601e42d382730a6a38ac14a82311642263429380d31ba22644058817b096e35545e5499180fa01e42d385c70b9216842d186390bde0a745f48beb179e0d141d280511be1263603c85a717da30cc5e3829d07de38942f7492f97a62ce2479c58300a608ac12e899100150366053800b11e603641f283f107de30cc6aa8c3691e736dc03385590a9e02fc06580c701862e045a88d5502ca38a40388d69003e136c47940d98b5a014c03c80430b4e36dc00580a704e624bc05b832d01b206ec12484c3077524be2d68053008636dc053800b131a26441248b7d16de2e0429a8387125e38a45a84991933e148c6e2498d80f2169c6db82730ab2153c6aa83bb0492264406c8e2d089e268c4c684b508d2312a1ddc07916e62dbc5c28e1f05390366139899112ca267c29183ba80a7010c6db80d902ea2eec5fd8b5b00a60e1c1c4838317fe30045fc8d4f17fa03746aa8e2d1c46300c24987f29c5b36dc033858502ce136c0e281bf064e37840cf40539c5a0364021817516b62fec03e838707062ffc5fc80d3079a014c0504e2d81b2010c0ba8dd38b0609760f9826282eb0204144823d04ba16b206cc06701b2))) (q (ReplayFast.packedGroup 6 0x1a6e0ec8287048116a633185a88cb7160434c86ad0d5516c62d886508cb3360c267464b8d5a196a2e6c69d0d3516b62e680b0832f2efc6db8ba4830f37b42d6416f8d5a192a084c109032e19640c3816e8c0b0ec460d41878d5e1cc46db8ba500be301c0c581871bce00bc01880ef031a2de45c980750186010404785c10d4e171c3028875048209ac1d8829b184a306c29a83eb183a02c46aa81a9184121d62ad854f0b06099417089568e6336dc43a87310ab6153c17048758ab6153c17086a882df19645df816f10ea1aa619886a9144921d632c8bbf02de065c398c33d0d8517de2fb8d73052d05be0b786590ab6153c10882de8bd714d4548416f8cb2065c084816f0bd62eda0b7cbbf0d5e05bc6e98967063a0cf44b746c38d5229ea2f5c1970cb2080c19e85ea8d5f160c040807d04ca1cb22f5c197177a19645df85eb0cb22efc2ad854f05be1aa232cc1970212196447c8bbc8cb32df42c1807f1b6e1abc6d38187065a00bc1208de7035e23e413288451746054c5c841978212065c5be832d054a26945b8899e842b2df41964197832e156c2a78659177e1b0c15282150d511b0e2ad854f042a255a354c31d146d19666db855b0a9e0b8432c82a512ad19662ad854f05c228dc2ad854f05c2255c0f9855b059e26ec1758a76832f259c15282a1065a1962084c109032e2a445b88a8c832f065c08486598ab6153c10a8a24832f04240cb86591b6e156c2a782e1144919660848197177e2ef419e85eb866a29ea0cbc2431b7a065c5dd8bbd048a09245da8b6f00a22df4196879f019e02740d7865910e9065e5be879f1b6e1abc47c8187065a2e8c5c88153035e21d2084c55b0a9e04240cb8db70bd60b8c33ec21d001119665a58b8b02b6057c5ab8d67179108b62b984b10b2d065e0848b7d065a0cec1218dbd17761cc45be8bbd04922dbc03e8de88213065c5df8da7032e2efc6db8ba500be090c2e88bf7045a19645f28da90be6198c2ec81090c4218ac36180e101de2e4c0a98139027a06a42b985968cb3090c2e88bf7043a301c1248de716f118fe60d83eb1849174603f85d08bd72df419745d1847e0f360178da6832f065c18d82430ab6153c18e83cd00fe36dc1708a37067a0a8c0c58187047a03bc0d78ba10cfa2e3a1e6c24317760f3404081c7047d042618581090636065c18282b305620f346db807f0ab6153c17089bb05a203bc0c543cd84862eec040823f047a008401981d703b202dc135828107622ed45db8bbd179a2f141278061040a01ec1f58b6f0be6028433183b30b9a18fc1d2834317820f345e380cb064602c20cbc31b032e0c742e882230ba2156c2a7833d146e086416f45d18486156c2a78bb5048a09345de8b6f059e08544dd82cb16962e2a10ac21d05bd065e18d830b063a065c6db855b0a9e0b8451b82230679065e6db807f048616142ad854f0ab20b8416789bb14c228dc2b48dfd0316061c28b80ef036a29a425785810d521aac35c86ad0cb2199c24c84cf081a116c2168a5082130c2c1808303056a0ac41168109032e2e5c5ab85d1042a2dbc1268249176a08845de45d181aa2df41218ded177a09245b7892d0ab62d2c19682d1035e216210ac047019a01946a9419784862efc5af821516f203340cb892c842b09341248bd50442301a084cb9d177e01fc6db8ba50316379c0778b79172603040a88ba700ba01b42da85b70d4a1a9c2f585d11b522f940848b79049a09245ea8215180d042603f8199172604240c68186833301fc0cc4ba780fe00e401d8b7917260666077819903112e765be8b97065a0cec1218bbd049209145b78bb500a201f42ad80cf169602745c582d1035e056c42c4b9796fa156c03f86af1b6e061c47c832d05a237b40d78b911746054c42c4b7d850a00225b8c52500152d2e0678da4968b1aa42c046b78d721adc6cd4a5f977614145e249919aba2d5a4aac0e700a523e614780088d5f03bc6d344b389661abc5ba47f597fa35dc5fd4687875a0f1c1d98039012116e60e684f5041916760308da9041613d45fd452f8d2a17ba279c151027113c606380c316a112ce127824917a1097e34a85b88497018427940a78a0a2faa029c05f016237e40a040098086002c053805304be092c0048bea853310d421f84c717e100266bb8be907de2e7c02f852f04e6156c2a782e3065605a4198828909662f84004807916e602c46e885c517da167429a8603053d092e27880530016029c021855b0a9e1cc4171832b0d0e05a405c8289049635dc1d8802300620d346d3829917522e9c1c1838116aa35945d74637819602c214ccdf51aee0cc4139829917f6375c5dd8e0d09ea382452f8a2316b605e46da88f8853301841398da90bd6167430187f50196030c1e384f51446148c11882988497010c02981690512153c2ad82e306560cc4343873100c213c412f800b014e09cc2c1824b039a08142f5859d0c061fd406380c316c62dfc11282630c6d1fd613986198a460a7a2d3c6b90c31168e06e84db0389092e1258bfc89e3010c029800b0a9e156c17185a6878f020c6bb83ad16fa0f1c61944b78392081a12fc25f00160fac02980a70086156c2a782e306561a1c0b4833101720a242d18ba10a0a12dc0048b6d1bce2e6c2788243048a2e74028809d036a130c5d8849314c113c603d87f4896f) (q (ReplayFast.packedGroup 6 0x68c02e80b10b921a542f783711c6a2fac06c820a9c6b01dc70c84c307120e1c717cbef09a62fb270cc34500ba02c42e486950c5a3862716c081050209040138e2781b602f25fcc27f00ee068c02e80b10b921a543168bfd17c2389c5fd8c0917f22e82713c05d068a386627a8dd586ee10d42634da584fa310c31e8c0501021a6c18d8d73034601dc5f18c3b18122ecc5fcc4c701ce10d40294be387120e1c6268c4917bb134c2614a918b921a542f78c0501021a6c5f9831b1ae601745ee879d8392081233ec27104f62f8a1cdcbff09a6300214ecc4f0cfa09e41f7807700ba073427a820684fb09f4616827d189e01dc620839b017e031c0608c13170a37b403e8c2104b6300c28282fb0f3a0a742fdc28301790a760638c1301822e1412d8c030156313c5f881cd047217ec34a85ef053a1494548429d8156017414e4b7d89ea2a3212dc28104b50e6e13e8c4107361004610467d8cfa2fc2200cded00110e6e13e8c4f07d601dc02e81a304fe02c42e386a70bb617e431c839b16e2300c28282fb1baa08e4009817c873709f462783eb00ee068c02e827f0162171c35385f917e20e6c601850505f6073411c439b84fa2fc462783eb00ee068c02e827f01620e6c60984010a6a311471280b7080e0ecc1f580b10b8e1a9c31c85230a4a0e9400b82068803020413f80b10b921a542f78533075f090c11f81c704090e6e04085c70d4e167c2e286a50b7e09f403b805d0502096c11e8241170a090c0e3803916fa023c1cd8177003109f613e8bf9075e100470c80c1019219f46d24e1997f209f41d78401184a09e40418b9d034a01dc02e80b10b8a1a942df8e190086301c6fb83871bb6369270ccbf904fa0ebc20082831c4238fc707cded183910060d2807708020a0c71b84010506383a200c4011c32383e2c88b9d04ee017405885c50d4a16fc6bb8c3b182a0e1c0418e0f1bb709246ed8b7c9c33164471343af84fa0ebc7178e19018e03040648da5050a38d270cc27d17f20ebc7178c2501060ec41a6826b1aee069403b8e2d050a390470c8be789ea0e0c5f34e2d9c7237da200c0c10192164470743af84fa0ebc20080c7018203246d28ded1c6910065fc83af184a09e413e8d77173a069403b805d0162172434a8e3d1c8217bc13c8083095e0e1c71d8d4f075a0ec401480bd1c5a10042948525166539060048c189c7b2e7403b81a517f20ebc612827900ba02c42e486950bde09f46bb8e211c7a38fe6bb83871bda306271ece3b186538860418e209c7709e402e85b917d90ebe13e8bf9034a01dc17d8591075d38ce1a680d107b90ebe1d780c10192383a1d7cbf3039a09dc6bb8083173a017405885c70d4e17e41198e27182a2dfc124834d170e0f241d74e279aee30ec04183871892388606f8e2707612fe6719827d01062fe47108289076237dc1a68e398706305a710cbf904fa020c7104c25801630925fcc27d01060ec41a68bf89c6f031c0648e3596ee37446074e3384fa38be6bb808307620d342c88b7f98760e0c6174b7d8072024a13ec49304fa2df42498e2e84fb124c621827d17fa09e45ce81a500ee01745bf80b1018e30346f68e3296ff124c621827d17fa09e42e486950bde38bc60d8e310cfa2faa13ec49318862e740d2807704fa031c0608c0d04b62dfa5becb7d183538ce2c88c1a84fb0174040869b04822fac0138033038e09f4103837b01b138c602e8da89c5f16446214c2d810635dc1d88c37069a0e0c6164e1980ba0fb470c8e2c96ef031c0608b769c5b01742f78383053a2f9a5fcc4930fea0e0c5fc4e25810209040138583010208f412080bd03ae3892713c0290179389606982689c43090401983b09c3f2dc47094e17989e10fc5d94e1397ee354e6a98c029c1f2e1c6e88c489c1b310c705c591188136966108c1d16f2124c6d24e079766309407382fb0309380e5d28bab1b8a0ea25e9c59117a5173e2e780b09bab0bec2828493092a371411b8239074a2d342c683191ba937f65b88dfc9be3380c13b8df09c072dc45e78bf69bfb1fd41f58c049be72f3c6f94df7983230846bb8493183537ce5fb8df184f230926f1c5911805376e1d983ac9baf054409d4dd583aa074c28c8b1a9ba7042452f8bcc875314141d44bcf84ee2f3a6e2c27705f6005400b8185074208e26dfc591182536f66bb8c409b6b389c61d83e7188536c62e280b09b4b374460d4bd797ae09c45fb4d759aee30626b9cd7304fa09fc5f24d7397e609ec6124d699c2631026b2c59117ed35762828a85046a0e9c1d482f705fa162c6ae4d638a0a2a12103cdbf040d357628c834706922c6a6abc6630be6081a6a9c5911809351e0aa8bc8989714145fb468f8d5a1a3c2a645c3811e170c2f9460780ba312a12fc25f0c0d312e01e806c97bb301412c8bde971701745c54bd784ee09b46034bd38a0a31020ccc03900762dcc0cc8b8c979f09fc6024bc980ba2eec33185f3040a004c0028dda977701742de85d91c0d2e761f88d56972f0c745104b8b9bc617120c1c0190162060c2cf4b8997122f3212cc1d704b12e2617d8c048c63189c318425b80fa096c11e4b7181021a6a12cc08104b208fa5b7c0e702712d5e20884ad093129ee03c823282bb05740ab8b8890eb160c13482670e630a04120461b8d5a186a357c55b0a9e0b7a2e1c6630b85) (ReplayFast.packedGroup 6 0x30825a0cb7301d2307406f8b4917ca010c03b805d034a35cc61280b10b8e1a9c2fc863902ee30640358d77183613bc05e828117ee07346ae44ef8102312c3fb4177984a03ac5f240e996e6010c2ad854f01d213bc0bb869b18120b9c6e7852b14c11a6e2618db51866353c2698c27071e30d20bbc4c306e20fbc6da8c491a9e05da277cb9d189e0fbc1f58dbd080103a60748b73034601dc02e8d730162172434a862d0baa13bc1e484c7086a12ac4aa8d5517c513be2618c490d362d0a074cb41034601dc02e8b731ae602c402180e906e235dc2778b4f05f62f4c5424b4f80d6163e2c88c451806037c5f344ef834601dc02e80b10b8e1a9c31c85f90bb6010c6248a911a82037c17d81cd1b8a0e8c3ca818104660ecc046818d0486028c5c340e99ae6010c20080e901d713d45908523164503a62e386a70bf2176c0d1804300ee313c5a78a9105f607345428181030a08cc541858f01d603a418c851309de2c6a5b9cde9170a2dcc03b805d098e10d46b98387187d37e61c38c189bd71a9c31c4b85970a37a61f083e507be35025c2c1a316e6010c03b805d098e10d46b980b10b8e172435386950bb617e431c85d5070e2e145a1806b1aee30244aa8e0317f2369606d8be781020a0405e4b85898e10d41c389551752111c5f34b8181060eb25b9c04300ee01741c38b8116e6308460c81a500d635dc60d8d73184a02c42e386a70c72387412d4b8187c60f7c6b44b73870e35cc2008d7700ee068c02e80b10b8e1a9c31c804307222e145b98b81034601dc02185c70d4e176c17d818501c201ac7038c4d02ce11240a54b8580d638725b9c5c70d4e18e4021807716e62a4212dc3a907462fdc1dc825b16f12e061d48e0a96e716446208c030746096c1dc8b8496832fc42c88bf2880330dc2c88c3a84fb2f8412d8b7281272de412d8bf6808709f40498043017e031c06080c918522fa45c0828500fa37aa021cb410802010c6d24b4196820024200c40104fa024c5474b419682024c60c8de91aee18fa6d2c27d012630a4200c093080230941f28df90086301c1398da49bf337b40498401184a0f946f88da48803024c61283e5080237a66b98da5968209f42638435012601dc02e8c3f983230242228ba5183e039c0d08157185702c46fc813a96830e1c5a0809304fa0024614cd5518392ffe5b884c3098e153c2ac8bff17ee134c19782d908a92d06049827d070e2a3e6aa8e0e8793130c1e4833f068a373411b43c987de131c21a84c300ba0ddc1c484f51c5d074e7158a8e812709f404980bf018e03040648be90d0e0bec5c0807d03a617ec1e38d550791207e2828a2487930c6c255855b0a9e30f440f82e7144a141462441d384fa024c06080c9170201f40638be90d0e0bec05f84c30bf6074c1d683c9168117ee03485fa970335545c041d39aaa30f4624850503a52fa66aa8c0e8d0f355431ecb8104b62ffa1cdcc0504b62e1a0e9cb7d17d9024e0e98093010609f41d8834d1aee309c1c68e368127024c13e81d307c2020c1d8834d0c7a130a0bbc4d307120e0c615409384fa074c261808307620d341d683b31aee0e6c13b81a300ee017405885c50b921a9434a85bf0baa2d04613803f02ee2fbc2cf8c0b071a0f1c12480928b3f020c1d8834d00520eb42c182831c4202f40688d5e82ef074c041827d07620d346bb84c3067e131c21a839b04ee01dc0d1805d016217143528b41184e00fc2e386a70b3e16fc0e6895500322ea40bb84470d0e2f9e1c88c3496830e1c31ec389070630ac2698c2883a709f40e9863d18860f9471f463d84fa074c1f5863c83a70e6c13b81a304fa01dc02e80b10b8e172435386950bb617e431c85d516822f9c0e98c3118122eac26380e7086a111409d8157187d2f9e5a0839b04ee01dc0d1805d0162172434a85d504fa2d0e263843500ba30ec5a1844501ce04ec0ab8c4c97c7207c5d64b43987630245d94955834601dc4aa4b41873609dc03b81a300ba02c42e386a70c7217e42ed827d17c6074c261823787120e1c61f84d31879074e17d8277034601dc24a8dc50a0a0e9411c879f046e0ecc28c8013039607540e982430b1a05f40c68319011a2c6c5a08b4300a202925f1cbe304f91a6e26983891899168626183891892134c626439b834609f403b8da50732020c6bb83ad07620ecc019834d0d360e6c120823f0502090c5f38d411816309c1f2803f078e168471c4be79aee0fbc5bf469b898e10d404183b1069a0cfc0198d77063601741cd869b048235cc14080b10b921a543168b7f17ce38ec5f44be780ba2f9c1bb439b87320e6c3fa4da584fa36946f483e507d638fe6aa8c3c9bd3369413f81a304fa01dc02e80b10b921a542ea8de916e238d45fd8c091742131c0738435088a04ec0ab8c009c6b2dc41cdc4c307120e1c1cd4de99b4a09f45fc8e2d1c6a09f40d1827f00ee017405885c90d2a17546f48bef80ba2fa46048b9f098e039c21a84450276055c5f74de9810209fc02e80b10b921a542ea85c50d4a180c18d855b0a9e37a405d84c7086a38ec604844505ce38f471f823f04860a5c14d85230d5138fe019837a9c7b01746088ba302ae04fa71dc0810b921a542f785c50d4a180c13f805d18160ebc71cc27f053614d471bcd55186537a60408583047a090401381d71bd209a271ac27f00ee)))) (q (q (ReplayFast.packedGroup 6 0x312431e82fb06922a120abc55b0a9e0b7c51040eb8d5e0cf4074cb971461029e0538b9d01d236ec1f783eb1aaa35a2074c0a7173a055c6248c4507de0fac34d8d771879029e074800904b6055c074804300ee01742c580a716e22f5c05885c70d4e176c2fc863901d60bdc0c08c1d184a30646bb8c1b09de14141d483a7002a005c1d9817f046a0634121824916f2034c051418197ae162c03b82fb150a1e540c2818104fe004c07280e7031a08cc1218249048a0f1c1a18e030b22141417e8c0918610bde07581570b1601dc02e825b01d2029c5b88bd70162171c35386390b8a1a942df8043068e307461282f71836020c6e88ddb16f10d1e07581570b1601dc02e825b01d2029c5b88bd70162172434a862d0b8e1a9c31c85f90bb6010c17d8a850f2a06140c08015002603940c6823304860924122827f068616442948dd5068d0d0e5cc8b8717be01541e4427f950a0d2462440eb82ae162c03b805d04b603a40538b7117ae02c42e286a50c06010c6028bf717ae0cf419a86191571029e0ab858b04b6010c03b805d1ae602c42e385c90d4e1a542ed85f90c7217bc075827f014e30646128d7718360ea41a18d59182d029e02181571ae6162c03b82fb150a0614009823304920f1c71880a717e509fe07581570b1601dc02e8d730162172c33f86610b8e1a9c31c80e9008609fc60e8c1917ee01ac6bb8e25183602dc6ac8c1706860e8c1c783b306fa307c2028435088a132425e8c2084ff03ac0ab858b00ee01746b980b10b921a542ea827f17e62fbc581427f81d6055c2c5807700ba35cc05885c50d4a180c12d80430a5a09fc0ba80bb0a6614a42928b43150914ce61d8d59185e0e3c1be8b23189914b60758043180a1fd41cc8bf90a5909fe040827e81d7055c2c5807700ba35cc05885c90d2a17bc2e386a70bf2176c12d804306e2167c075853305f62f942dc8c248a67010c03b8a850f2a06140c08a83002603940c6852904662e645bf82430492015c5c383c981a60272075cd7302ae162c12d804300ee01740758be517ee309404084f51642081c0e38523076f08fc121853281d7055c2c5807700ba35cc05885c90d2a18b40758bf307922c0a075c04301d2055c2cf858b00ee01746b980b10b921a542f7859d1c4a02dc02180eb0086055c2cf837100ee017405885c70d4e18e45bf8d4f18860d141db459d86e21674602427f84fe09022cfcbed01d631222c5c1a318522d021dbc3a306f30ecc203427f838e2a4212dc0e9001203a403b805d180e068c60a827f0162172434a85d504b6302c6038c150346167a12dc0e9180e068c03b805d182a09fc05885c90d2a18b42e386a70c72055c607837916e2096c1c4834717ba30421bccc15079214aa0abcde901d200241c3804300ee01742d0837916e237cc1db81a30162172434a85d50b1614d42c88a8705fa0bec0ab84c68b170de45b88df300ee017402183870b420edc0d180b10b8e1a9c31c85f90bb605cc54743798b420e1c02187f706f2068c0d0858b16810de62d0804306f20a7461243799ae601dc02e80b10b8a1a9430185a100860de429a8a8716870c7414f43799ae6010c1c385a10fee01ac1c8838d189a30bc1a58379164710d4224895517650ede6128c1917ee14d46bb83b6960716445f84a9180ee01746e44a8f9a8230145c48dc5150e0fe41d147f7853a30ea2d0c0e9070e01dc02e8c07181630540d1827f0162172434a85d50b3f36fc263844d086a111471e458b98122e9214ec535053914ae6038dbf18290ede60d8505164d0d262918a86853b2c9c2948b2284b7301c2c88c1481d3010c07480690506096c6f483b71bfa2e741a48c2507d60a7406f80bd0a561fda1a4c04306910ede6f4828306e20f9c1f6829d1c4236d214ecc45187a167c261425b84b60a740d18ded151e2d0214ecded053a096c074828316e201a4021807700ba37c405885c90d2a17542c583b7169216822c5cc1d184a037c710858b017916866b28c048a5b164417e429d84b603a41418b71008601dc1b885a106360cbc16c800b1522039c296829d098e2ffc21a827900a514b61b8854f0ab212ac22c852c952316840748283065e0b6412d8b71008601dc02e8bad1742388413c8bab01620bdc6f585c68a5b01dc073843f160614b402945a184b603a41418b71008601dc02e8df30162171c353863916862a441a384c30b3e38d411b82f70b412a4603b805d01d22dc4141825b1be602c4034804315222d2617d87950b2202f406f8c4896872fdc60e8c251c420bdc60d425b84b6068c0d08ded16822e94263844d1bf1096e6f680e9050601a4021807700ba0e1c6f880b10b921a542ea825b076e309460c8d771c4e162e2778c1a876f0a0c5b8806900860bf4263815706930bec3ca8e2682af10d402e8bfb089a11145d08c0101ce055c09d42fd986e300c6278d7705f6358c620425b80ee017407483871be202c42e386a70c722dc402182fd16922fdc6128c191aee096c60d4347808601dc6278c03185a0bdc62042fd81d20a0c5b88069008605cc06d80bd0f2a16445c442f7868a0ea214ec29d1805096e282825b150a0e9c1a3834905fa0bdc2c583b716352a462c88a909683068c0d28c2081d337b4074463f89ea05d20bbc2751b5103a602180e9168218fc0bb8d7496832dcc0748b411852) (q (ReplayFast.packedGroup 6 0xde716803681af0be417a858d1635029e0b28148810f16445b34037806e374c0d181a11682306c5f28bf7184a2e9460485051832061427a817b151900de0538df50ab6153c09d82e71ba6054406c803718362f946128ba50a0a039c030837114c237dc26384351b96050201bc55b0a9e0b9c05382fb006e2fac5d58c4300c207340738a250b2214a4620820d098e17cc21a86630bb2050201bc55b0a9e0b9c05382fb02ae035c17d87590eba2884512839f09260d0c28283a101ce2fcc62781cd098e10d44aa81410bae175433f86950b4a17f42ee8019046605f401b80870486063404e8b8681b305442ad854f02760b9c06c8c1b17ca306461284f50a0a29ba06cc54f02a2374c2ad813b05ce0bec0ae8c4301b2288a0aec1511ba6156c2a7813b05ce0bec11381578086207c5b441519ba604ec053804316b62fdc5f08ba1180a01840738de3098e10d40a085d70cfe17c4110879d17a104ee09d8dd302ae035c0a8816501ae019c2ad854f05be052401582a30179055e0218b5916be2d8c5b482fb0a0a2a144c88c0916fa2d820a8ce2919a504ee053804316b62ff45f08061180a0fac7098c09098e2fec21a834505fa0ddc3178663044217cc25b8bd0814f029c13b827517c9029e12d8bf68087029c0048042814f37b4021c04302ae2efc03f818b0062181402181570212029c5f280ef96e22fdc2828c24814f01ec0218157032e2efc03f818b01de2e4c0a88de5031a029c12c8ba7049616dc35385c1027606a46108c291bce2de41dc80908277029c0ab8c070086065c5df807f031603bc5c9815104b2092c2da86a50ba61714137807b01c20174058813b07d210d42638c2082af055c6bb80431b9a00c41a68da717820e0c5e14157808604240ab8b71074e36dc1a4815716e20e9c03f818b01de029c12c8db7008604245e7818100ba05746a08bab172a2ff401d815100f22e2c154415d82ae2dc41d3807f031603bc05382591b6e2f3c02e807b02ba0664058415d808604245b8834300ba171435285b502ba14140bf8b8e82bb171435285b500ba05fc5cc41578302029c02185850b0635cc0e3807f1b6e37940c580ef02ae069c0498ba317662ea45d584c7098635546f3844503622eb41ec8b6d175e14d41dc815d1119055e05381811ae6071c03f818b01de09646db83a31ae6029c0c081c704fa055c0ccc3e907d621ca0abc5d100f601fc0c580ef01c209646db805d016217142e486a50d2a16d42ea839b04fe0a640cc8b9f02ae2e3214cc07b00ba02c42e486950bde171435286030486010c084829b0a42082a13fc05d174613cc5c8427d80fe062c018802507520f1a0e3c043179a0e9c5de8bc517862edc03d83eb038e069c0498c091735071e06380810086042402e80b10b921a542f78175040a14840e383b68303029c021810903022dc41d38db704b20d241d38bcf04fa36dc1b8854f0ab209fa13ec3a700fe062c07780e11b6e0dc46da80430212017414c807b0162172434a85d5068609f42828e171bae2e6213ec05d171e09f46014343868e2eca14cc05d17fa2eac5ca8c4100f2054421f8c2a846f30345fa8505182906061b880a71ae60eb46db8299014e35cc1d6854f1b6e09641b88db50ab2060426384c308aa134c1c3823718922fb403d8e18830335cc05383ad00fe36dc12c818b01c203bc1b88db500ba0ec405885c90d2a17540c080a71ae60eb46db83b104b20dc46da8342876315642a7837108b201ec6218bab1882036421f87e08687017431f8342875b0dc46da8043179a2f145db84f5075a0c8c0e943ad89ea01ec0218bbd018e01740ba43a397d62eac5ca815117910a66021854f0ab2024c13fc4c705ee130a12ccde716ed06065cf8b8d0532375a053c043021206045df8c2500fe062c01880a70a0a1812053c181014e0a045fb41818b0a160c12c8b71050606041d183a707e6020c1d683b11c6617ea12cc04304b209fc0418d7707622f0c018818a84ff09646b98043021209fc03f818b030200940188281078e0f24282837b18610f266db8bfd1742069c1d443c786f630ea1d4c07f031603bc0708db70086042402e807b07d614145c78ba102a204e42eb867f0b9602c40608de716e909fe0218bc3074e01ac6d242598086096404183b100620d346d383831781096613f84c7086a130c1b88d730a9e156412c8db705ef135422a425986e236d4021805d179a2edc5e283a709ea0d1412c8377176a18bc0e48d5684ff010c17b8083076200c46d3827e85ef0dc46b98043021236d417b81810502354c03c8bd3068701fc0c580e11b6e010c0498bb31c2e014c0608342874f010c6e943a3808604245e38bcd1c42297a1cdc05d176613cc5cc4349834e2ecc5d583478a0a2e821a1cde7170d0bf660284f517c10bde021827f979a16445e5427d887e375a12dc27b17c1060603f818b004a389a0bfc03b02af054403640a780862efc5fb807f1bbe062a049c1a703562ec46db8bca8087010c0048ded0087029c06480c7030208740498043014e031c06080c902fe055c5bc8c251ba2306c2828b270a4a2c820c2cbe5184a306427a8b2082af010c04982fb02ad024e05380c70192024c0c0cbe90a55024e05380c101921a1c0498e1f014e030413e80c90d0e0e6c0218181169e10020c0c4f50fde163a0bfcc0f183a) (ReplayFast.packedGroup 6 0x17be2f787ce8bfb204c40785fb8a46142a2fcc07700f20c0c18e81b50f6d17de17a823e8bd711ec2f545f38bde1c3a2f5c5eb0fe117be09281190ea20bb437845eb80ee01ec257849b0bd3192c33384ce8bcf19341db45e58a960c143cd459f8f360c2c18487290ea21df40f7859e8b5313942d445e385322d122eec07700f6127c2edc7f10baf171c3e745d5968a0ac42d383048ba7196c2be45d185620c122e5c5cd0cf11726152833c8b8f103424e45c585120cba2e1c0610c5e368c6e38e11001e05722e0c07b07d60e6a119c2a9046516e65c08dcd069a357a023c047013d16de28f83da8b53138c01a45a580ee018413d81a31b910d4e252858886a30d4c1a885628b43104c215459f856e0b3a2cec4a30b1103c6095813301e20b3a2cdc14b0b1f00c46b6458d8a660bfa2c5c0e71bba082a279c4f302ed160615882fe81230ef4048454d8a36334229ac44d1ad914ce2d38b448a5b0d2c2228d6c8a5710fc0a04503869635b2279c5f104b20bc2278c1771bba039a0b1c079048a072c0b144ef82b601b225bc2ed0d9d12ce0368dd901cd0f3e1e78588892b23cc2c94423881a0d741d84421809636e220fc52f02ed0b960a5857705bd0b7616e855505c9058e1368162880301d4702420780c2081a0bac06102e90fa603185b887930fa439543c7894a35ea036c05d00d908160308204846b01e411a43a580f60e921bbc06306ed0826030820884170184105414180be050209ec05f027904fe02f813e8273017c09c409180ea0242166c56905990ee62b38422876f159c210423980f208e21d8c567083d0ebe1888d30875b1a7433843a98d3a195211ec6ad04790e9e356864287471ab42f1439b8d4a36c200cc6a500310df6315862086f718ac30743718c5618021a7c62b0bcd0d26336866a868f19b432f43438cda195a17ec66d0ca10be6336864685eb19b42f242e78d1219ea154c6890ce50a76344864485371a2431a421b8d72086a14cc6b90ce909fe35c866e84fb198c30b425b8cfe198212cc67f0c29092e35385e884831ad42c0423f8d66160211ec6ab0b0108ee3588580846f1a4c2a642338d22153210dc68d0a9900662cd801882ef01840bb40e781ce017c6f742138102361a106c0811af9029603e80a4814301f405041d380d2084a0e3c08104810666040823a832f020411e418b810208fa0c4c06b06f505260338148829b019c0a6409f80fa027a04ec07d0139028e03e80a28297019c0a5418580fe06220c0c06b06f905fe1a78d6c82fb01346b3417b80d234e2021c04316b905ce02380cd1b71058e2fb823482a3146c2c4413b80ce058c6f040f98d1217fa077c0c70495029e03380a681d338042fc40e5804a00c41bd40d989aa06fa06bc6630c49024e0638d46811f17bc34a8622810f189c32040419bda00de01b8db701b201045d58c0d18360cd40d3804316c601fc6f2818b032a03845ca8daf044a2f62020c03702e6042404380ef006e379c0438b791bca06545c9804102e6065c02f80d9180e010c5af807f031600bc0c6807b17ca023c5fb85d1044a21d2047c26f018636a412485c2810f00dc6f3855b0a9e36dc17080d9067a160c047808716e209940498217096602c64a6831d1295024e01b80d902e604240438b71046d021e01b81730ab6153c6db82e10212036419e80e9073e023c03f818b01c2007c6f28de700f616142c18559010e19f406b83d907b635546b580e50126114c0a781b1027604e42eb867f0b9602c40a880c301f22e0a0a8cc13182210e452b8a5a82772e8c5d780f9866a295c69940eb803216a42f9408f80f637940ca818d1bce36dc0218b5d16aa13c45a88b5304e2017c0d3804101d6023c2e086a70b8e04ec0588b6507d235545b340eb8086090c12485d116b5036601b807f031600bc39881730212089c0218b6316b614145b440d781d20e7406c8a2a810f017c0308b9e806f00dc5b88dd3006e010c043821f16bd021e01b821f01ae00dc5b8804316ba2d8c5b480871aaa054206bc03701ae086c17d828300d2010c5b18b690a0a1e7c71340d7806e010c5b8821b16b501c60a180f8806f156c2a7803700e22efc5de8bcd05be0cf40be4071806e010c03b80d716be306c5f28c0700c209bc0758c2902f604ec2e4833d0d2a1754038814f02ca2dbc5d2417b984a2f940d08ba51812306414e84f502f6074a075c04316be156c2a78c2109260b7c112816b17aa0b3c5c982cb136903960268d5081af01dc01b8043034619f40758d5501ae2d8c5f58c0d188630f403083e5019602c42e486950baa0cf4038814f02ca2dbc5d5407181aa01940de8bdb00e1035e01b80eb1aaa156c2a7833d01ca035c16f817d866a28e429186c281af0cf42ad854f168e0b7c06b86a9063a05fa06cc31d01b1039633e81a300ee30545f98c4900c20f7c06580b10b8e172435386950bb617e42f780e501020cd41d78d7081cb010c5b480d5034601dc6028b89039a08cc1218249170e24b45a5818d01ca2e620a8c04316b62d9417d85050bd503ae7068181006e156c2a7817d02a203ac5a682df066a035a043c043010d060601b833c82ff148c51340d781d21b0c24a850309fa035c50d417d81d6313a0aec0610419055e2e580b082a303ac609413b87be18da072c0e502f903ae24980ea81b32894510839d1439))) (q (ReplayFast.packedGroup 6 0x157421846938c7214da348c52509ed16c62d8857c8c4f15842aa84588007031c137839b0c4e16d4001806c8d1b09d4497464b8aee192a344c4a106dd005600a8376843700a400d851b06dd07460b783b8839f07440e7821a8d0f15742a884548cff09ec5e4467d8ad6164a33dc51f01360f72338c6710eed19d603586750cf30e1c1c68cca8ceb01ac032867398ba0dfc62d467187fa1e12337c06b00ce0194640815519d519b637583fd0de919ae20583b08ccf05c408b84568cc701ac033841308a912b6035806700ca3214634843b190105060ae8ddd0281125e24b84ac8cc314740fe865f8bca0b3a32dc06900ce0adc1714657825e04a4252842a8c4b20d441682eb105116f613a815c8a9b069c0a0450185d627e2256c6c90dbe041c3684497892e1bf40818704892f040407f8742889f019c0a5802b01790ef620985770ac50e8628784af074215242a285071b82164a1d0c4af0a1e1894182439f8aee113a1b8c2bb022a0b4a182c4af092d0c0e29084e10a0d0ad619e82b3851e14e2039c07300fa020415982a504c10ace0f9807284fb01cc129c07d010214742de407380e61d720c8c08300fa15320c1c3f90a6d022e37484ad0dd901ce039878e811318b42674073814e1c841de85010e061dd40bc865b0d8a0c2c2b2808300fa01cc040807f04820d3c1b8837d0cae1ce40c88783046232b41828cef19ae0c0c129808901160ad4159839f074209c40d38182832305e418581e1059e0b5415780fb04fa09340c846578cb60c2c158865f04f9195669f85948a0306d43bc4237846e0bf41d843bd8e42029c28083bc88e7129c1ec43bd89920c2c2b2865b0e06195c32a876d047e0bf41a483bd035e1b621dec08300fa134433084a70ece1dd4206847307620ef41da81531955198603e807f033e03ec23987748caf01f403f84a5033e06bc09286d905da1ce2280c72106161594040807f0a02196c3b68b451b121dd40bc8b570ee211ec32b848519e2197e11887828caf0634264861d816606fa299c11f0bdd140639084710616159432d823d0efe1a646ce44ff893e120c2e344fd84621422239c473093710341db4347868e126c36981070dc1126e08080ff0e890d1e36586ff02061c1a053c0a70f1d0bc611d85af0a6d09f6040807f060a2ee4299426585ce1872082c5b30475029e32b875d0e06029c13e8703061a159409d86510f060414120837d060a08c439040a7814e02043ae865705e21c0c1868565010601fc32f87750f06099427e8cef09fe08fc1a38591093513f627e8505047e09041a3837d060a152c2c8849884cb01f42c3808104ca0a3c1868565010601fc67c8cf30a0208ec2d785390f11197e3ae865704fa1c0a2f1c5e30a110bc632b82f10e050ca6479859483bb0c2c0ee42f186521d7405c832f05e1197628785150f89194632888210a2e1cb2328c50f0a261cba178c13b05e20cf4152865b0e410bc61868565020a09041be82f08653029c2c3807d01021944194865b0e4216f60f7826686531d7432b87030ca20c342b2824106fa04ec16882af05e30c0413ec1790ee9029e015814902ce029a082c2af05620b4439c40a78eea00ac0a6813b0b8e195c3ae80b900fe029c19487030eda1d940bc831d08ea33d2053c02b029206e4198802b029a04ec2e386570eba05240a7807d00fe029c38181790eda195465f8caf18d6041c08280c105e201b413e85bc8cb7144c3c146578eba00ac0a4814d02ce1e3c32d86570056052405c81af0651196e03e807f0b0e04ec0cf4657810600dc6c785890362129c041808100fe1db43bc87670eea1e0c238839d1a1a346417d8cf68cab1db423887788ca31d9417587388c9b16c41db45e78bce0a522eec5dd0761192e0a284130856356422a458d8a2614a411e86bb0c81077628982310b19076e0ed81dd0ac517a669b8465095a17a2323c4d5098919161f5834509ea0dda321c11b05a919062b885948c7f1adc34b463780ce18da31ec5390c7316bc34f463780d6114231ac0dd019e3272317c26f04e63312316c349047d18ae04082890179189e02f8c2a81d309b414b80e914f508d613681cb048a08d2222c445030118961a386c10cba0b9c29185070a86164a311c2310a46342a310c40b08ba0eda30fc45d0c3312c411684cf0c2f0d243604133893e10aa096c133003e04b230ac5230b2918160fe82ce8bfb14742c445fb8ace17741dc45eb847616bc29e45e58abe13b22eec2fd047d0bd617a881a8bb712bc26745d78a1e17ea17ac2f50bca1a6432585eb1002177430287c10bae19dc2fe85888baf01dc03d85db0fe20d9c2eb46058bca1a6433b86050bfb01ec03c850d0bf918162f286990c9617ac40085dd074e0bd403d80750c0a0f041ac85db0b11183e0fe82d28bb701dc03d85590862176a302c511101d18060fe82d48bcb15ac2f2880108f615f22ffc57708b117e62bb82e08be7104c21745ef83ee0b522f2c56b0bca15f212acd4504a9179617a845b08ea11a43e787e1093e171e209842c8aff15ac2be449d86ce13b217ac0fb00ee01ec03a85eb10021fc417a857f093a0644387879b0bf2187c1a385c70bdd167e2bb814505c112762f085a705ea15fc03b80790fe201ec6c485e509390bd62cf87f101f6159403b807b00ea2d1411f8d8905ea171c0c885f30f9d) (q (ReplayFast.packedGroup 6 0x26164c28ab308fa2bca5c3c37105a60ae401a4b85894a34f401a811308592b7e55f82eb15bd2af655e8ac2903f369c0cf4419828a207c228841903112e0e2cc8641164a12bc5984b7f813611ca433c46910cd2df60a282dc96f3045c16a4b778ac20b7a5a3c5690ba929b655f8adf05d629565368a5495bf2b7c555846f15852b7e23a8ade957b2af45a34b75863a28a255ecabd095e2b0a2dbc4a70b6d2d1e54f8abd168e2aaa5b9c31d0de12dbe033832d05b92db628a85d296cf11a44fc4b6196c22aa2575caeb08ee2d9a44ac47509022252448c475090222425b4c469090220fa573c47508d22b9a550c46915412bae575846b11312d9e22f88a296cb052422a4aa585de2762486c90d154a0bbc4d64b638ae22c4a390c72105d626ea390c72113b12d8617589ee8c7b148c31e857e8e5b14843964b5f85d227c224cc49916892d76252842c96b70ba44574b5988d227ca5abc2ef10a92d561b0843096a70bbc41b4135826a0b72518c271019636ca438c871137d229e4538a048d0315dc6cf465594620bac4da44bd95460bac4f4425b8caa1a020abc15704b612f2582c4af09622c121a8c3511ad92d4626184528d171a2c2664b4f8c7215fa5a6c4190ac52d2614981048933362424c4b4786ba0fdc2378d910d392d0e258877c8d170d243454b41852614e213fc27f0d012c9e2b785b11b012c8e1ae8d80959b2894543c6391b39260e4c185190a22255a4c1ca470a26253a4bac9750a3214444c14975959a144c4ba481390262a1c4a240a1833e033c0504b218a4614da58dc02100660dba56cc5450bb925de56c85110a2625da56ccad90a322662581c36309d924b649689dd062225224c2c47715651abe357850f0a26261257dc5170ba52bde2b68a4e95eb13940f484ec94db11bc5364ae58276356a56fc47b15452afe55f8a0d08de27c255fc47b08ea27a255cc47514992ace457846f11312a96438884a95232a94237847b15212a96559847515492ace572846915e52a9e033806502e12a9622f8b0c9523118c5754a8f8aca08f2546c4e10a421422543c51913c12a1605981c491371204234889a950701fc03e819e94f713940ef487194f60cc448682e910e129ee4868a3a932b37341ed497b8a4619f2062c39d018925e64bc85110a26143c4bd460980be1822349c6930afd264e4c98b270a2626524c9c50f0a2e264a4d2c9a50a26143c4d449a7934e1444289897c934f269c28c8ae094bf144c287895894b7143c289899a944b149429b4a2394da0bac519486b85da21aa2a1c5230a0e150c2ca4a2188f61b3a182c40d0609269659f8517134d25e64bc8adf0a3226924bcc5150a2e25e250ec56d0ba52646027809c91070bb4441495585da2112497c315119d229e55e82e9114d24b6187831512e5243e25a84af1619215e1778856921b0bac17688608ba715942e947398e7227b2407c80f11760c4446c4903861e0c5c18a88c08db306c436c89d890eb0bac55f48738a5215c42c9484d858a2c6a41dc69f055213da416c4e10a521cb23b2c34906860bf42b9840b09621d922eec5670bb9152e2a582cc903f15dc0a28452903708ec17384e10a52141a409c5130a2224ea1e0c08d0781203e18c831312710be6046823f05f20f023e6ca550f9a26c2400c31b067918b61fb862c811312c404447f78a5219023fac4af01111fc6176887e8f6f133c6c1857c8d8b1edc56446c38d8a1b0a397c7350e5e1d823f7c5650ad21d523f0c30f061229f23e7c2eb05da21ea3e6c2eb14591f1617682eb11091f0615282688f6f0ba445b479f85321a02360c6c10b251b66177885888031b64200479d91c60c4c4eb479b8a4a25fa3cac2eb1549152e2a583b681bb0374204478f862e0c3c488478991d20c4c4ee477f8cee1a0c29b477d8ae214942c947758eea2bea3bcc317061e243a3bac52515e91dc62918529165d1db6291852915ed1d9e291852914211d961d8844106fe13323aec41b0ac50c161828d8b07611d6625a8b088ea3041c081882c8e730bac553473188e20ee22e8c3090ba11cbe175878a8e5b0dd427b472b85fa1a842bf47298a4625fa390c2eb146d1c3e1758ab28e0f239c18989da83ff0dac0ff84ec8e0715942b389f08de3149432046e186120c5c48046d986120c5c48146cf847a1a642bf46c5862e0c3c48646918d22270418688d88d87239418989d88d73041c3b445d58612175234dc309062e0c3c47f469186260c1c46b440193920c3447240c381861002325c5710d210e86242864a812709bc049418f861a063a062c52307410246062809087d3037c20343c984f20fa2031c063079119ee27f869a8baf129c33d43038a1e0c0a0b4c0bb00ce00a46e6806902d200da277c30900ee01e42e840e38ad20c2411d40ad80f601e42eb40a985ba1e2a01dc15501c600ec2778139015a02a41058dab00d913be01d85d91ade371c2dd820b015613ba35bc56105c51ad60e482048d67015409846b185de0bac42646af9306145c57d427b893e10b20afc15f18b103360e4827b0409011e06680468d5b15ac41d85928427076410946ab84f605d2354cc6102aa32ea026c04d1b711a9e35387cd08ca1f2a353c47108c21f6a352c4a308611a7620683b08c5b18b426844bf89a612fa34dc06700d6130c22846898052006c24f86888d2b) (ReplayFast.packedGroup 6 0x1bc20d0c523124d06663bf8506832b01645d3418d9a8606fa055c1a90a5500ee0b78632804f02ac01d80270ade016c22d806900ce063416e831b00b6116c30c418d88721eda055c03b004e01a4033876f05ba0c6c22d84570c7d00ee3f3802708b6016c03480670bbe133c3328d3f045a0c6c0544027898a016c0338065004e05c401d87e70df2119c354403b80ce01940b8803b0dc611fc354403b80ce01940b8806b00d21194354865b095a349c6838ced197a19bc01d4027898a016c012801b004e04c409780ab096212b43c7806719da053c0ca819d19f632d4060c0c1007212ca055c0250036009c09781310e8e1f9c17581af0f59009e22b80270e8e1f9c3ec80fb00d2019c176876f0dc60b7408c831b0f261c246cd818f07461aea013c457098a016c05a8067004a12b42e880270ff202ac37c81190e2606140e184f3031a10ec67d81790f490636033846319d902ae233815519d9009e256805b00d601a40338025003611946938d0719da19bc013818d025206140a78cfb01ce17646e3858b041202ac00284b2804f016c23280691a0e019c676806b1a4e19bc2e884ad0fde02ec012801b004e073c0948701030a053c67d81a101ce17646e3868d1a22024c0cc8b6f054a344a0e7c11900b611940348d0700ce33b40358d27087a12b40ca819d19f632d406081cf05da1b9a0e7c4650ae617a426783e70cca34fc0e785a50b2d1746256805b00ce1d542328ced0ba21bf408c86a28ba31d2c012818d030a33ec0bc873a85c70b8c39745798e9e1cd21efc3df0c110b8e39882e30d8e17442bc87430e151d3e16e8743863618fa398c05b08f61742385c06900ce0b72375c2ed0da90c06158830906011b1e17184568d470554368466f89ea1ab22e8c5d10ea9115e22b805a8cb712c437145d185c617422efc4b10fcd1746262805b0fce13cc1ba881889e712c433784b1066201ac034806719d634143c582dd05e60c6c308822d0f4a262445286bb01ce05dc30d85d0897305a42c44457896212bc3ec443989621dba171c5770f160b8c2bb873500b60bb43bd86d5090a18dc255847b0cb23672171c05b00ce0194012801b05c6115c3aa874308e210e4368812f0d5110e60338065004a006c21c445785c6115c2bb806700ca009400d84390da9115e17685770f150b8e2bb82e30f1510de08383b885c715dc39a805b08b615dc176877b0daa367434c86a102de0d240d78769004a006c0988701020e1cc426883590ce9016e02d87db05c615dc3bb42e3886e1584034806705c61dda21cc171035e04c221bc809100a1ffc02d87db00d6019c22a845908b612ac6ce86971a7e1df21bdc5551b590ade2bb865a841b12ac31f416d83ee08a202dc05b0ffd045e2af855105c5016e3bb806900ce0b7418d805b101210d4262880500d614943cd8439087634aa02dc80900b61bac17687770e9e03be15b8dac80b701a4033805b0eee0b7418d811708b62f04404897f09ea1ffa02dc06b00ce0194631814f178210d440486c700d2016c3bb82dd02da32dc6c9874f05d61ecc19d84c519ca33ac063826f01de12e425d85de82db05b408bc80900d6019c08b846919d1045e21a880900ce045c375846d098a33b425a87ea822f2f04404843500ce01940a7817106f61a9c21b811708ae0cc4160806700d2009c3bb84f3056e0b746708605041910de404802500361d3c09882eb035e1eca1bdc06700ca05c407d811f02321d3c22b870b062e1ddc404856f00d2019c03282dd06360cec3cb822905620784166860b06f634fc3518597086e15fa5e0c06700d601a466e83750ffd1936326857c977f027c1344903851e0cf2407c51d0d2a13b23c7c4350d4e1f5422e880883b7076c0e340eb839203ac06647898f1e1e222dbc09b0b6d1276481880e83ff147c0ff43d78a3612721eac3d70b0e0f52322c4f50c8a22c41054bbd83fa09a25dccd990ba521be51b82ef10dd2ede244827a86730c441498338976b0c3411e4aef88ea11ec5774bb397662cfc28a8ae09767143c2888ae28c7f18fc2bf4bb180fa020c1ed4b9f828e0b8a20dc41b16c715dc0a38b9e8ebb2e243ae414382860b8a5a6c6fb0f7e0ba43ab46d385de0bac369472f971e1cba58fcbb11555288e51189b690e3243443846ed88f6120437641df89ca07a410781de960f15ac5b14029803600a41b74a5595722952559c36d160d2a162528a8302322a12487c90f15662c7a100c577169901c60858070822308040884bb188be2ada27ec4e109f9175611885d4975f0c1c49b4aa188ea2a825d6c365082a10c22a3c5470b2d2eae28c851315352ea65c981c48c5b14643164ba781062e9a47cc31d0601010e02188f9006d02461408196808b011404846a98d52056c0a98c66974f0d3401a4a7f88f611d453f4ba58756138c1a684ec97470c5418489628b030c242c04ba18512071a5cfc18908a92e766e68036973715841684b9782960b8a5cac55d09d92ae623d8ab88e0715a43814b638ae62d8a228c45b08a22a42172c2e505b904460f68b9102212dd65ba8a3a913711ec44d4b93816e0cb2088c11105a11d762bb875c97230ae415d8034960f0d945834b89857a2e225c7c06901762dba5c6c99d08de261a5c5c577028a2d425c4c2bf0069000e0308002960f04945c34af387ee1342559c4b1160d))))) (q (q (q (ReplayFast.packedGroup 6 0x9ac01883bb047214140d1407780ee323c07a8c8b002e0a2c64a828719220bec19a829701d209d203bc29702fe32841f88076834b062464c4077834a03d4645807704d6039464c84f502e905fe018817f07de14d464c417f80c20a5c0d2801701ea322c03b826b0b5a371c1448c95034a03d46458077006214d40bf4289851205dc64841a581ea322c01881a519420054628853519320e2464f8447098d005e00b8c9507d6051c19743eb8a4e163c64c41a39b9a326a07bc0250056166a00bc0250056166c65180f51916068c26b8c8f00c201dc13580f70b5a38446e38da307d610d43a08c9909ea0ddc00b815c87d703d4645807704d6068c26b8c8f00c203dc2d68dc700620fac27a8d6d19310fae26b8c8f005e071c3468c9082ff326427a86aa81ef03dc07a83f107de0fac6508c991936112c0bf459b817e02f226bc4d71932149e3ae80250056386a26bc4d7028e163a26bc02f03a509e60e38c9084eb0864646426b84d6328c13c8b71192109ae6478275192209ac01781c68193032411a4297818e08d600a8c50844f031c3034213992e356464c41c9830232620bec49f086105066a78c9a827f0e1c64c40cd89ae131200ac0150e8e328c1128c8d0282325406685f104b235bc1138c93066a0724644817d027e327a0e4c141192a05943a0859a827f32540ac81a705e611a409f417d834e09c419a817d18a2031c6a38155191e2eec2d58297053e090c1098c9100f238242938ca282fb05f46508591194505060a0801599320054651414180ca03543158c91044a32341138c9304ea072410285ed077608d465185050e95003e006800f0281135665183ef07d61d2c64c44d38722314225fcc8905b232520e5c1cb0b79013621a843f0099076614581d8888b0e1c1c48c9d09a6327a0ecc1d9038d09de03c82771c210dfe0b28c5106fe327c2228389193111160a2818086ff0594628814506fe32741f08c990a0610ee1c68c9686ff05140c08c9907da12fc6504341830a322a0bec17d192e13542228c9901aa10241bf8c9c827b1d1431a404d829a322200ac43b0c5e32241138c93009a053c3a3827307de13d410585f10bea35bc3188015027901363bb80d5009a325c21d804b068118be651843b01aa05940268c97044a0d066468227043e324c647862f068222c435a443b886a10ec64481650296007c3bbcd510ebb1d1464e4747843e323a21dc435087610fc64f86478c8e32823a2c7450e8d192e1058175114a000432543c5878a325a3a5cd771935024e0498c888e8f0e1c628474586fe0e1464b817d193d1d0e2c88c94868313d41a083ef06ed1d06226859119410bde17b84588e7f1cfc63d83871a451cfe1bf838319051cee4c28475090211ec44946fd8dfa1cec17682e9153d1cee4e782ef13c91cc62ca856b17051cae385830b06222702122c72b049a0914654472b994a092466d45f9971217e2391c7230e56231408188ba8e5703fc080893c8e4720f44138107106d1c2e18783150612257237ec88f109e0bac43c405780ae04c2373c74105d61ea236ec6dd0e891b8609286e08d4f1a9c39e830b0e351b862528a828dbb0bac3d546d3881611841db46ad8a361ab2363c6f308f21f42356c4a306ce2ec2353c309062a1c8a351c6d30dba0bb439f45f78bee063a34ac51f1a9119fe01681888ba30a942e8467d811a0f0a337c66f0cfa314c1228c568cfb09241268c6e818b205440188110fe603143e1466f98aa31b41278c708ccb07bc5bc465b89460d9c34a83d681a3099c068809e83d713940f583d6820b1594082464b8b6a01b231fc9f305d62aba319c2eb0e91186635387e68c13246c08188e8838714840e183028bd30a9c13445df87f217aa2ecc2eb10fd17460f9851d04d116962518367085516363ae803484bf097c303458b882615262bb814508a9150e257867c869b2e741a680368a8313fc24f84830a57015c2154507828a05c2279c4a5086112ce2a98b76895b143c25682e70a0e150c2a088f2895b1afc11d853f0b2911fe2b3823c84bf097c14b43cb8b120f2c1f4426d86ca00d2074c1cb048a03a2103c07904da09146d940118022005c103446782e608a222bca2b05d626ba229c11f05a910f65c88035021a0b4221cc72b076d0ad62b0855508a5091e18d86830569002e49589250016143448485651252149428e851b1196249c48984e108720a3c19e831b0de21aec33b8509048e163221cc5250a721a0c33b8303073a248a1dac2090c29070e1da85368017002c0e181f711c1070e0058909038624a2119c23309ed070e49582ed11ee20c4492822512020ac437081e103861aec35e860d0b9a0b346ce80fb08b605c40a284691239070e11181c28017002c48441cf87c606ac51841a185521afa005c1cf125224ac492800b0aba157c6d6892711c2143c17688f7106206843cd863d04130c6c48141a188b611a45c5891c8017249449481a109da10e4489851507f22b3423a8209122e002c01b8365075510e61ac856b07ae245c23a857d0d3205bc34e892287470fe451242098e1a016c2348475123a245c209836d06ca158c5c488f6839f24a40d0892b0ad615542a88dad09da23841ac82ed124a23dc2bb891d08d20dd43cd857d0d5a1a7c34b81ab05360aa43298393072a192c27d83ff0cfe152422141c39002) (q (ReplayFast.packedGroup 6 0x149459d41a589c214a427c41a384b614da0cac4691121033e0678245194d063622a80ed16c905d615883090599059e114828b03a50596265877c82c703fc081890681b7036c0c6416182c2230418388be82c30c4418588fe819f02141228cd9049e337a051c0cf0145057e0b282dc82bb08c4026415b84220c9c5be415988d20dd441d8d9c82a7127c08f842d0ac2105420b81ed05a50536284826505fd052e2d481fd0079052618685f680bb07f42c3805d02831794169413f88e2174a09ec3fb0a6d04e65c882d2826f0da435240f78a8a179a025c055009605c207ac51f04d103a61fc82f081cf04042f340e58062008c09440e181c2040408188e681c3246407f89ee819b24cc07f8a188193032465c815b18c903260a9815518bd02fe58084b1163102be5828b1c8127154c2b082e0810f0dd427d407b8ad2175203bcc85190e1644639406d8e7e0e3463f40638826169202fc4850b8d01761b2836d08522e1a029c3190a320be2026c50f151900fe2908536807b1474276401586162712009c1fb024e0b4a008c51f16fd003e4878592801b157c2a882de800f1aa40ac816102bd000e1f181ab0735000600380db192600041398ca28003001c000863507ca328a000c03f191200546288155002200340008c8f00ee001c05f801518a2017401e896080030054628803f191205540098001001e16d2000c007017e0054628806d00220004001400f931200fc6448007001e06cc0738340802700345c980068023001c01f8c890c6a06a4650801518a20e3464b8745072232642968c9e80070044649803f1912001c05f801518a201747088961000614bc002843502ba0dd40e4401181b6001a006c007017e0054628805d007e322464a81a7001a38442978dfb0022325c0298c8f040a013400983870a9a326421a850280a700546288053007b00f413a4053807e322464a81a7002a314402e8007017e3854006c007016a003c03c807b1922326c0068c8d03ae06540088c96801b325400a8c51007e32240aa801518a2003401f8c89034e001c05f81391bb2181a008c007002218d2026c635000d00fe01f8007002a31440268c990892327c1c88634809b04f4003403f801e039400380e90c69001e01f8c9d002a314421d800719320d2c00381a4807f001c64c806b009a323c01f80630c563244029841f0c75014e0038c9903120cfc0298c9b194601ac01f80630c56324428284d506f20e9201fc053193601ec049805f009a323c137829700a6326c03d801518a2017426a85cf010e328c2e08603000e32646ac818901c2325c19f8c9f007e03244b0409389aa017c0268c8f04de0a5c0ba4063992a069c0d58c89194211340664053800e35dc64c4011802a0e346284007801e001c0578063002210d40a5837f0299001e0498745193a0054628805f009a323c1378ca30706325c00380530c8a0502029c14f001e10d409b8052800f013464781cd002a314402f826f041622942da85f50c62024c14b8389193e003c036800706ee10d40728c890352191a072c1670295024e0268c8f039a017c137801518a20a5c0078063002210d40a5814f0c95004600883e707da326c0498ca08023017c0268c8f04de0a5c0088ca281271d1464e801518a20e0c22283c50809018e02f804d191e0054049405382963222026c01518a2013464e813f009a076464e404d809a0a1c648828b192a328c02f8235193235dc64d85050432324414b8c8d066a058a026c0691bfe326c029804d1931014e03480f6809b014c64e804d194200546288445081101360298c9d00be0054628800f0712327c651804d01ca06a4644816702910136139834507ce01ec14b801518a201740078e111b4603d403183771912013416c874281eb09cc14b807b002a314402e85cf010e170430185b50432323430380c9829e09cc26d85a306620a7c290840307660e92029c17f00a5017e02f8c9d1926084c03581a3044608746468c8f019216d445281cb17ce3242064c01518a2032400786070722053c0aa80f5193d017e649801518a22dac00b840909b6327c1c7805e8427084c64c8235802a31441c4840909b6327a109c75d1931068e10e8c8f034632640e6c4f51945068e0e681d9193a0fa46ac8d770345076600a81d918a103d607a8c88839b005c64e801518a2073464c81d99ab210ea0e6c0170eb9068e28d83da82ff01ac07bc67f017903d6224814a81cb06a40d584be81c30e241c78212815713a411440938126314202fc3cb192d005e20384a10811003e0728c99001e0fb41f080171941014e3a28c98801f0054628800f1942039464c8387002f355464e400f801e323c02f828b002e32240d480e5193210fc13580e101ee014c03bc07903b2324202fc00f191e017c14b8c93050603da02fcc9501ca32640708017191202ac6fd800f191e06a421f805f04d6014c13b8c91050e05fa007c0f51926039464c8ca309ea01dc00b8c89035210fc13580e101ee003c029407781ca326400b8c8901c20a046488077015505fe017807904f103d607a8234802313d400840f5852e005c644826b0352351a008c5c300220dda074cc9f002a134a03bcddd0d19005e65180e90bda005c03b8c930506323c1408c9101ca0f2464c40e981ea322c00b807719260a1464a828119220bec1418c8f039a) (ReplayFast.packedGroup 6 0x1a403383ed06760b740ba8545085205420bac06700d20b7402d84710f6e12bc3b94151815211c421c40a9802e02ec0348067067602a2055c40b0291005e0558169016a101c00b81508263146c6a140ab80d20194055813102ea0714114849f00d2019c3c584e903da10c20e2c065017606e424f806900ce17bc11484e9086207b4375873482eb04c405d806900ca009400d81b507d208a40fb812882db120423486e2826302ac0348065026205b40e88413045202d40df84e909e505b609885ef004d04c6055806900ca04c411481e10f1603ec0b68027023e123c1f5416d80d2019c16e87a50636071415b84ab0eaa05d43058d3f0b2e15c440c413180b602ac035806900ce04c40e8841308f605b41718459095610641768578883301a4033874f0da905b60e880b5024a06fa098c0ab016a009c092811f037d02ae055806900ca05b405d8025003604c40d7812e841b01a403382dd038a0c6c10640ab815602ec0328067035e108c0b8848b08b601a411484e9083207dc034841f00ce10bc255874f085110be0e284298e6a1ae438040ab884601ac0348065092202aa211c06b00d2019421180ab815601b2211c3e9017606d421184970832086c34484b8884702ec035806705a215842aa81b905ee123220fc0bb00d201943ea822909d2108c0da8713083e02ec012801b037204aa211c06b00ca01a411484e900da02ec2488423035e1c4a211c7d500d60194034822909d201b46b0841f8832041c0fb8754883301ac0328675199e33341c18c5e83a312140e8867a880b1be437a879b0ddd100615d857c87e31e3c30c43ef80d6019c31343ed835e02ea1f4c1b90175063e0c786e308c21b7a17fc56104f50ab6290828481eb026c07a41d1823e0bfa0e2c06b00d2019c0f685fe831f11e423687ca81770fa4397818f08b62e3c0e283ed017602d4034806503ee08a4156877b0cc218046ce835908a603ec34c81d10ed10fb65c7878a831f2e3c0c743eb80d6019c03286f90fce2064235837518fe0554674418f87d2063c0e2c78b05de1b520c7c1c50e5e0fa4033806502e206c407d811f07d618dc25587010ee6063c3ad43eb81f61e2c15d876f0ed211a42d886d2838b1cbc03380650cce02d40e243e9971e1d8201fc50f007d0f9e4688317128d0aee2b7876e84db047c3004059823e364c553827d023e0b546c68561085e016415d826d057236320c1c51503050f9659b847515e10f8e5508b1e87c3148c25643cb8aee115434385590ac208021e4c49f08650f1669e8430840308042c640578d66015c27643bb87760c3c18b89048777273c18988da8767120423488a0874b0e4c1cdc29f110a0bb44ed429f85d60a7a1c9c8b915960ba450c439182f608a21c7c875140d0e263b88b32870f36742e5804c870b0c2445f42498002331c1248cc887030384419810710b5037e06f84088077117c6c0803b07250dfe2d2855d07ad0de628885fa80bf104c02f848504ee0a1c1a5842a84c301f413043778a1e14444f1433f8a1e04220c7c31d02f2063c2f08d3f0b4e0cfa1b4c5230a1e0bc21a1c6b106850d4e0c486868517024c14581ec868b02e45c4834483e3079c0f8803486a335fc02b43458aee370c2fc4101882604ca07fc3450c12040407f89f0868b226441a810710b90d0e4e682e910ed0d065ad8a0c867f151c13240cd819a22e2197c625065e23a417788d8865f189417682e912210c0610e8b7104c10bfe171866285f70bac56042f993b60a7e177885a852f0c74180429588f626da144c3fd07f22b52143c10f023a00d2142c517168106962b881a48507117c3b2428184861caa13cc4a316a909de242858a84eb104c2a0426f8ada2db211bc567046d09ae2b286ce84cb0c1c47c425d8d462d320cac19515d5093e2b285691409091632a8a6483db154c35b406d80da1cfc1c48385070231e2036c06d03da0e3c1c58c7c83db347c1c88c7680db01b469041d78aa2157c2ab83508213042450481d703da285c0848a090cb215fa11ccad9027d07ee28e835283db12bc50041d78212282423d8a16827b145409e41098212285a0a4c5670bcd04260f684ab0aca075c08481fb029208e4122414983ae04240fd88e50aca07b42558a01048a10344f689c909fe03ec0a4424591ca28044e48401046908e64fb8411140108d60bc849884270cd42d940e78ace039a0fdca150a2a366425089e083db285c0f6821313b206d4472810903f6216450a856b046a36645078481159908d624f89ed140211e420681010c99084e0fd885905de285a0fdc1fb13ee121c20c89ba83f7084c50b82350d2e34fc0fd8a150de2283a11ac57308d215f2109c1b913b1082e23a842283db285410583f303da06c40dc86c313b2285426e845b0912285c38186cf0a6225fc0fdc31d139107b642c8a1703da07ec4f6849f142a0fcc26e83f913c2084c084845b142e120c4fb85731771084e08488e50632162428f894483f70fcc50a81fb09ba082e25083f913c107ee42c845b142e15ac2be869902de07ec080849b1401081618c8517052907ee47281ed836a2a920eccae50265075e0da86d88213239408489c902f228020e9c573081611041a186c080db01b469241cd8a3a0a9412e41cb8a1e18f20e4c9bd14720bac53c41a98a5229c20d3c1a7167a14a459f41a78a46))) (q (ReplayFast.packedGroup 6 0x11d443244798a0a2184058845b0aca1424031886308f220ac189886d079621a2284c50510ce02c2282c481016111e622d847912191406234888889af11a44174137826e0b4225fc0c9059d058e3a8816310f5048e091811302d904462eb8111002102c6058886e856728d451c8d9d0a1e14841c3869f045616bc1598262892f0c4c18788d48163125c2bf86971a7e12fc26b80b10526072a058c0b10e51135e2828a26897f253451c8a35097e286a24bc2430ad615fc34f86970b5e34fc2808497060e135c282ca71063a1fda280c75f0ec628e40e7c50f0a46072c394897b039e14da27ac5130a1e25c21c0c51112d903861c080e1112d13ce1fc83c289af143c2e944d58936264a269c3fd007d132e2888a9c898f20e41768938897f08c41c3413d8a4204f225cc511149112b611e84998a2614444a7446786260c1c475442d86260c4445e43f18a42060a0bdc26304d205ec233437187ae1ab41f8865a80270dc40a5803d0abe004a13cc30b085908e620a827881d711c411c406180c203aa07bc53f01ed0666287819884bf159451040c7818e097a092c12517190176129805c8297094c0a5401b8aea006a0f8c3f91a75049623a847b130102f609281f109e607dc05e449785de217a23cc12503e22d72236c8ed06322532230ca1b061a23b205ec6e10179105e240841686031204234889e812b147c04a85e8809f013c024830104511166134826708330a840e3441788d221f2208c4750902225a13dc45b113609ec0ca42b7823e2e6c5db41378ac209e415c82b7026e03221dac5230d061aec1da8538805f03240174029882a00a20b4c419082d00be0b4802f005108d620884b5046907d60fa8642888b111445d830b11ad114e4db8471136111363ce8317061e242a0f3c69b0d21008601081e7177d02fe05f84af0eb1112e2b284490e4219541e58456889328d417589b8824304841858309126904864a583151355037e06f82cf05aa04840644447888e0c44183894a888f286c185894c85031c2c1408baf1271111618c830d126d11062208311061e251a220c971062a276a21fc1f716f110f66d6836505720ada21dc56b0b2910e634e8a02882f251c18589ca87cf0f9c20b831911cd10c61758812885f28bc17589b280f7292c50f89b112a223c452881790a2601ea216c319062a235a1bbc37702110fbe21683ee882f0b0418a83e6880b105c202442d8a1e145c4cf4429916a144c423442392860c2c4e3441f862a0c244b24419862a0c244b4440583f207a401a41bf80ce06fa200c51d17790fc627184e5056d0fbe59c851313410f9623d83e487db1f3c1f641bf837e2eda1f6c85105de2742060ccb5190a33b40608cfa87d71214031435389c60d4a1f4c88105da275a1e5c511073a206a1e2c317020e05221bdc2eb10ad0d1617589f482c305841a2830d063225721b0c56b06510ade09382b6868b0c4c0b042fb8a5610b2171c2fb14150aee2808ab4856f045401a4143857e050a153c31308fd0a1e291813c82a712240a941d98956104c0ec421b86b20406241810083b313fc24181d8841b0a9423387c0840b0a84153806884030a3c07a41f1824a2e6a00bc017078907b600b83ca83a3005c100405f802e017a0e2c01703e106fe00b8286831f005c1a24153802e054a02ec01700b904e600b81388297005c0a54175802e17e20b6c0170b5105a600b843c8223005c5d340df802e044206cc0171709032600b8b90817b005c55940bb802e2e2205ac01717cd02a600b862a80d7005c6a64069802e02f201ac0170069019e00b8d3c80cb147c04d826680b70c6c5be405985d60422014c0171a95009e1b08da0804b15f431c81828037138439640178176006c0da805b0152005c05d82a500b20a3c01286f50d9a19b428b847b169e14f2012c0170176037c01280a9003601a4033806505da0cec16e87350ce20494064402580b20094248801701be006c0b4806b00ca01b410d8d490051009600d81b50175006e02c816d004e0adc36a802700b2009400d816d01b204ac20980b500d6019c0df837b05ed036605a806700ca0b4400380d907dd05b6054802700b201ac034806702da1b4437581ed0aee071422d845482db0bb400b80bb00d2019c0a88734804f009c03380690176005c19d82dd0f09009e05480670036009402c816d0252009c032800708b6005c14781cb05da0422013c0a90036009402c816d0252009c034806702ea07b40e2845b04f6063a0e2c06900ce0b7418d8059080905d637586d082db03bc02c878b02ea1b240b684010b9a07120b6c05902d9071602c801701761bd415286cd0aca08120bac78b057602ec00b82a50e021c743b7878508da145c18c85d282a30cec16e405987d20544054801701760a94111817507da01640e881c480b302ec1f4815108b60fc402c802683a315fc34c856503a2047c01341d18fa61c943828517176a1e420bac017044602ec15283e902a202a41f6805b08e215fc34c816f0b9a05d407d81c585aa009a0bac5650c421f9439382050e1105461f481d100b602a40a8847b041a1da20a8c0a900b611c40a883ed0ad615f434c816f0aca005c0ba83fd04461c4416a80fb0f420ee45da83590a1a197a0bac0a908e215ac2be86a10692005c26684ab07de088c167415183a2016c05480170176) (q (ReplayFast.packedGroup 6 0x25e42bf869f0b5e0aa434c86770ad6174c08d80390436049c09d8315118e233400d88ce827704240e188e2824f0c6418b81090386250a08dc8ef01870c6418b893a807315f434f85af05361a641d3802507f20e5c29e83c3007209cc12880c3062e042401f8942822b11ec5ac410d95420bac29540f188ea25d205fc0bf0a4a02ba077cacf011a261a06fc4290a1e07f2052c0a5003e0612068c08d15ad032617e849a80d7145c035402981de00a205ec469016f11ec3ee40a7842a00da050c841093620f2035c3111691012622d85a102a500be6d380a0805300a4017806b01be06c4059816703520124053832b16ea069c37d8ce702aa31d2035c0330052059c0d4802f034e02f40fb843f05aa0b3c2b082af0aaa034419581a916ea00cc0c5806b1846032405b8477091a3472068c1f705aa14740ce8458816f06a45ba832b184600cc0c580c900d611dc68e813b02d6136c1a580d0813f1db43ba402f8052059c0d4832b16ea069c05e843f09221cec68e400583c600140f24029805200bc0fa81ef021a147405b8605057215542ad85610832027a068cc751a2e0e3468d40b781a2098a058c047072100be0148167065607d4058801303ee02dc0d38b75059e00bc61182af10461e9c0ee8732816300a40b38161065607d405281f7059e0ae400980b103162dd40d38c231962342c67e8b45049a34fc32089a2819303244c3406b916e21dc45c8623109100a60148167016606f2014c5ef00d600a40b3832b023607dc16785610aaa0624009818d16ea069c0ca8d1c81932bf40ee8a8080d717bc01482ad091a07dc03582cf01e215540118189027500a615680c900520bfc168402981920ab424f8115005210f421540298ac200a2064c5ef055a120c2138425024e04540fb837102da0b3c064818104f9033e3378155019d0ab60b381c084fb2e041ab400f960e003a111c03704460022024c4211b72012416a416782ce05ac2f7413b82760bda095c5850b0600dc1a6812a82cf03bc0b382a3055609f4034426f95b62b8c1fb8b3682cf07dc0b3426d8cf233341c18cce84cf19cc62f425384a622b41fc888a84cb10ac2c384ec84a70fdc1fe888c82a7226c0a94167859e0ae40b3423595ce2c5422f8afc813f147404f41fd916a145c42241db861a08d2095c3dd1701046e0188023025502de28d83630cbd027e16a811b021a1004131809f016e076a0b3c167067907ae29181a282a7054c23e84631145054e457846b161902be58280ae823f08c42f140af961612d405740d38d1614f2058c9a5021a2eca04ec50f016101460b680bb0779005e32d86ad06ce128c28d8bad132a014400b81eb013a034c6e683d281ef15b42b78ab080bb15bc02e40b181ee174a009c11f002628dc0d488fb062602c42b28153148e04344ab8a7514de145c2928b4882a7047c0fe8013146e06a447d83130f0602c40a98a5114ea29bc23a826e83fb004c51b81a911f60c4c058856514d207f408f810d12ae29d414983fd0a2e17aa0fec013146e06a447d8a690162291c08f81fd12ae0c4c2b2847b0c5907f61368a5108e207f46ce8a6e83fb1a841a48af28353004c058843f0e41047e009872082330cd429c410f8a4606a2009c0b10aca047c009810f021a094c52f823d0231043e0098565021e094c25681198d061a642bf8119029211d45168951055a293a0a4c47514a5043e22b8013023e04642b281fd0cc20b54167835904ce03ec1578b450b4e043c23a85fa828311d4135411f8232004c16987cd08ea0ec2009c013036202c208eca5f0ba5046600980b1056e02c400981b1085a04641f5844a823302c400981b1085a10bc23483b0821f28b44788a1f149605e413240eb8d5a196c1eb810f023a05b2009c0130162046408f8a5506f202c40098119021a0acc52f85d301d615b453340eb8a3603ac2e983590a8a052407d81f702810de6058801302320434159811f12a22ae42898af70ba5046608c853106f10ec60e484490a1e28721bcca230392112409bc5351b39046600980b107d60464511842f0ade11942e9850f039104661b384a3085a0a0408c85b7175a3732009c01314aa04dc009856506f2126411f85d305fa15142298a4d1486111c1d84453802604dc1bc84990ba615b42298a45088f174c1ae8af686f3004c09b844703fa198416a835901f61184526837914851186330835908a6115e28784b888a7174c0758af6888f288c22b87cd0a220d740754137816204dc159c2670cca111a09bc0130566114c22b8137150e1122229c2b308a611c41878a2c856728cc18789b6802702c400985331446115c288825e826f072409e8448802702c42168d8f0232111c52b80130a3a04dc0f982b2885b094c13682d3892e26b418b88ec84cf119c2304253885a11b209bc56b061e26cc4db846509621eda08fc6ad023e04da0ffc47109a1052e040807d04cd04e623a8386821b094c0fe8139023604340a58363097d04e60fe851f05a604e42af8b02827307f412982d30272157c0ff453587fa1a7c2d7803e84172aa454e820b1575141634185048a63288c23887cc8a5f0a042e9452d952a1a7454c452b88ea11a44f3452788f611a458445098a26251a282c5230305017627081588027017412981fd0026183c5d6836d019111e62918024816321bc058850508f2) (ReplayFast.packedGroup 6 0x6ce014800d02e20d6402381b305022b7c2e9856d01ee07763ca89ea836706cc0d8811e83670a041ac81b107da032c07b40a78a3a07ec5d280a682ab0554175820a80a30d941b6841309060eac5b18365014e014204bc51d007a13940b6809708b102fe1bd83e8808f003402380bf037a00a42b581b2837b00a4240847b0bb221520d9c113009103662348481082e0bac42940cb8dfa204c28a87c4808f011c006800b005202fc089802901aa02440ce8048817f0034014800b008e05240d980bf0226024436183bb089a032c1fc852909c211a40f5819906660e7455640bf822602442b2823b168a16bc69f80d905d604245b380bf066a18520d9c00d001600a4089804702920244024419d9a6a0bac08a4171886205c20cbc56f0ada1f8a099cb95026505fe32e87c682e32eac1c0896e81ab121406a4149893e0e840fe40d988d2036209ec8a1107e07c444440d9956a2ac454b80d90745011e014800d0226011c048810d009104ee38781088093079c2e94047809200a4006800b03ce044c1358adf008e047e23a83ec82270ddc175811309962b1a089c5150a1e2a6a07bc565047a1a6456c857c81b32ad428a8a96808f14740ec803d16360d44021804708b1032e3bc8706809301240068029093a0fb437e84750ad6174c40985110a322552048c56f0ada0d1407b404980920c6c0068029093a25e413580910af625e42b28328812311d404f4049801a00a400580b100922b7c04840bd893a09aa058c10d012315ac4bc849d0ba501262bb8145090e06dc5be8093042205fc22a4043828a121c0b8403989c2047a006c043054a02c422d8043001a06d40058091027a12940d786ed00920db41b280bb01b2087453d400d80860a9402180b108b6002c0148039019604ec0a480bd0dda226c0fb85850226003418d81bd08f612043b888aa8227104c1b28b6306da0d9402840bd8162032c01c804308b6002c15582a301aa02f4034400d843a12cc006826481ab104c13b814503120d4c1b28264819700e4021828f0162116c00580290aca127c0dc819d12f207dc0bd85df076500e6021828f016200a407880390196225405f8410819700a4058803901e2010c14781b915de0f9405fc5230209010e06580bf094a02c422d800b035e06d4376889b0092171c1b68365022601442c18ba5008606cc6dc40bf83de032c058845b001600a405f81971136104c2bb81f7067a0f1c5a880d505b208a20cbc029016202fc0ce80cb001615940fe8b6902f614641d9823d0d060fe42408469060200fc44e40bf819602c40058029037204ec0a4821b100202fa0a4c47b12ed032e065851d04c6002c0a485c8819702c406581b5027b06bc39d40cb816203c400580290aca00e409e8aef0e762a4455f812514fe0f942018241168a053c0a2815b056208c4291837d0532065c0ee8b471a1e338c2858d0909de0c8419180cb07bd04f6058856503722254208856b0a46200419440b181620a9409e824c84a3365c2bf424d81620a9401481f512f209aa0fac44504f20c5c1c240b1816207d4058813d836a25e409e40b183de00a42b589790162174a10dc413090a2e2a0fbc4130b8e0bec0fb41fd89fe09d4209848303ef03945b1812883eb14741318269035e05cc0fa4149864e052209ec0290aca15fc34c869f0b5e08f409e816883eb2dc4114415f82be08a20f7c51d04c609a45b88047045102c605883e683cb2dc45d082de83b305142438352837b15941b040bf8ad6159419480bf131906a624084d682f71204280400b801606a40de851d00160a940d7817a837b002c01481bd03ca07640f141e5837a295401481e38242260c13541d9852a295c6c7847b10d5070e08a8d8f08f621520dec00b030b06d40d44149838e2c6c57a413d82920c2418a8ba3083e259c09e895e8293042400a8149027a108a0b0c2a50011048e252803d0246203a0aac43913dd052649d830b1385005600a8940823724fc18c88de807311d401c40b182aa0cf418d87288017004c005851d0f82073415280b08073058418b83151189002e01c800b029200e44bc800b023606142b28475047a28f42828a50830b0c5c18a84751189046e01c89790016004c01481090ad6046c23a8161927a0c6446e411b8aca08f41da403992f200a401c801312f20cc4014826b02aa046c18b83151186049e2b58478823715ac2be81270236236a093c47902a9030e23d8a6a801700a4061800b14920f9c4bc856504760a7453a88fd12b2298c093808d073a0e2c1df40c3801625e40098029030a0584014800b002625e40c2813b018506160de8185148e11a42b2823d0d7628fc0ec897a837b06e40cec481031b063418b8315104d063641b8319105106160c283f90aca148c178418588d20fe42b2823b14b2255c47d829d02020d6433e416188f6290a09dc47b0276232c18a88e082770c6409d415582120c5c0b040c38186159411d82e702aa0e74181847b14cd055623d8a5c818711ec534400b92f200a4005803987ce09aa005c03912f200a4005857f11de1a644bc80c3151d002e0098331005215fc34f85af02aa002c135828702c324bc08441558d322a3c08dc6971a7e1a7c2d78319062e1c6438b811a82770c5c4a04039805200e42b583e712f2174a093c3c1073a298a08dc1cf021100e600980290662)))) (q (q (ReplayFast.packedGroup 6 0x6d409680ff019b069c66a40a3800626940da800304fa037c05180cd129228644fd8a1311d227941ba83f9011a09d40c08b7a819b000c06f80a304fa04fc4d48b171266033459e8ae306ea023400080e51ada069c659413f960e15a4198823b05520b9c2d780fd034e125419481ab027e060c56e413f811e01c457040fd92fa01c44d140df893e0d9c11c80170a3606ec4c88994815f252428b8a18811f069402680af011e05da065c56504d608f406540af82ba01341178324801f26942b4823d0d76069c0074003815e03f40018a0b05da22b4597899b01be086c54583e51b3a1a6433b8b330712296c27e40df965e15b458584691b3a1a7c154882d166502be07e856b015e037c001839b088205a409f81a11b1e2d820d0c00301fa05a42b5847b009105a615f805905d6142206fc0fd08f6068400181af02d2037a0d0c00307ce03f423d826b0afe1a841a485db1325037e135857f0d2e34fc06f899307de0bb42a18529021105961a48164815f000c07e847b0ad602bc3db40fd81fa000c59b41258ae621cc0d0882c81fb000c50c8003024a03f4237846315fe086c58b40fd800603f2092c00301fa11f445c40fd934a26a418a85690fea2caa06bc0eb0015000e07e800301ae04944a0851703aa080e55f820a83ab086c42a84810415049606b82ed03aa080c09283150aca09ac23a8a7f15da08ec173815d15dd0496092820b802a09aa101c21b1152210c18a856504d609d422d802704a5035e06b89f3140e04546ce869f055203da06bc0d703ab296c28b899881af035c18a81d5152209aa0eac56b0aca08f42e9868308b611a429380270415035e2b2898b0ade11a42be869902b2258a001c0fd141a26742b483150a2e035c5618289052607541018b31133a283418a851715860ba4001420387d609bc2f541d5933a145c18a8569047a1aec487877d1661035e4ce83150ad20cc44ce85171016201c11e8b4516621a0c35d829904ea149429c877d0de20ffc1fa8291035616b406b832502ba2cd202cc059057d03f61fe81d50406145c07e89488407080c23d83fd04be2b34211420387fa284c29285711b0a12bc50241d587fa075407ec47b01f907564d2856907fa09f40d382f082eb0ff413a40fd8afe1a841a484d0804f009c1bf84050b4903e623784b104060ea433484ce808b12bc02240038a4a15c407c856704ea1254194823b047a0ffc2d782ab0a721ec43da82f304e2000c30840f993d22a8c055c5690571011626686170ef9006622f840b078a15cc14985dd047609dc055835f06b603e407e82cb075e095c0ea80190b7e01142f541478a4a361200fc01f0062051c0c78174829b0ac418e814c857f13d44b78517158d0386391851701c10af62b4862c83b715a40ed40d386c60dac05d4011895e034c1f983fb13ca175c008835907320c12044c45d01120ccc30f42b9861e084a09ac31b02690ade183830913b909b615f8b9e84cf09b4133423981ca08e2159c4c1121e100c1378153091e34b2157c029055905460a88228855b06d40fe42ab8d061aec0fb42a3875a006a14fc34314f90a764fd88a305d22ada14ac8b3158a0ba4509428986822b0a143c6c502110a16424894905d225ca140c89916be2aaa13fc487028a06240498548846f117c11b425b84b60a1213ec27d12920c2c4e6427d862a0c244b5427988160f12118c23109a509de205884d0155084e2b885250476084c19442758a4a0bc211bc40b0aea08da0fbc52503ed09ce506830f15850996562830f14250986555830f13e10936565830f143100fe01f823184fe006a105c07115a1080e237840b096236520fbc1190de107c60f882ed0dfe1cf43a681db0e9107c637286e90db6076c36541ef80fa01fc253819e83d712dc38d41e788ca1e643f681db0e19070e24081c2827b0af409e41bd8ece042209ac2030269063e0c7832c836718cc3d7419b87aa1b9a049c32d012505c65748af102cb12c4267411381020982028c05102250566184823c82ab0c5c47d411b82360c5c08d8315119104f6107868082271fc44ea405b8422016a065c6bb0d06059451240a78956125200acba30029025e018841a804f1054013404f80aa013a042c56f02b101c62928182808f11d4593400d82120bac04b400b808e01c4005800d014d002e0068029010a1bf405f856d0736002c06c857d004a1a7c29082a90b5e044c04b400b80e2003401480850016032c05f856d020206f4297409791060422028c2eb16ad002e0058071010a0034014825d012e06f402880d882270bac177829f027a03de00d8108812f02fc2b680cb0a5d021603880471b1e0034014808503620672042c029001a01c40238d8f012205c4297407180e20034014811f01ee01c600680290aca01c41f686fd017e15b4089857d0d3205bc1ae823d07720b2408482f90a420092038c085008e002c0aa803d0aba157c272851d0aae17f422c814b012e066c0384155805200340b8828104d502160068029010a047c04280f7808e003401481b115bd02161ac800d005202141f686fd017e15b42be86990d3e05bc2d783b9022603dc164810907e20be2042c00d03ce06cc01481130a3a0d64135857f0d3207ac1d3816f051e0cdc0aa82690a5a021427941eb8d321a7c0b785af02aa14e429e809f0d3a0a220f3c1b1008d) (q (ReplayFast.packedGroup 6 0x17c2458a9103e600fc002857d0d2e1a8469f80590636022400b81dd05060e3a00bc1f3054a073400b815e811315f434b8d3f00b214945a1877d095601a425e80778816023a034cd030636053c1218331054a057c68a821f04e2031c03b40058002017c381851d03e6069c0028069158a2cec57c8b310a1e0222034ca910916025c27681d700d1025e2458a910a0601a61ba8d28800b017c548848b000207cc681803f029e090c19882a505e634543098259049616ec00282270596321c0b58cd480bf017c00081f3007e03ac0058069156e2b4c58b89fb161a2c4c18785150ad205d2034c03f000207cc075800b00d2017c0008b07007e07cc075800b04de100c5d981a71892311c0fd8789047a0ca40648683066a14ea02fc03f000207cc075800b04de017c5698b1713f62c4c28a856904ea0c5c0d7892080bf07cc075800b00be01a659b8b3d167e12c4092405f960e0a940f980eb001609bc5d981a71002068a02ec50f0bb901662b9822d0de21854596405788160dd4292857316e60c7435d86bd0c360ea41d682970b02110c27880868097143c055403f800207cc025800b0006013c14e83a50dfa0fe401f82868043147415281cd0b9206ec0108ba0809700040f98003009e0e94025818101ea0a3c2928057032a12346948375053a072c006405786ce048a025c0010006012c096848d032a0cbc02783a50a4a03342bf800d07da017466a86990a1e0a9c0b189d280970e94000804f03e6009c32d83d708b6157c2a8804b06361bc43cd86bd053a0a8c143404f817e0a52025c2df05c20874076804f0251000e28e80028087071c0e6402583e614740e6820d002f083c10881c6800707cc0e68b71041900060018017036202c4001801700b2051424380010016012c09e81ed1af2009424e805f036e1594111809703b21acc0e8805700860ad428680690442085c0c584ab047a0a3435d831b1b3502c60018059002e029e243809703b2039202cc003002e06c401280170002000c02c800b03f207a405880a1893e12240df806706ca10aa02cc025002e0004001809f014205a428780588143043405e409f8912009a047c56f08d215f434b86530d3e0aa41ba879b0a4a110c09a84fa804b000c0dc80178002005c1cd80170002029c05f808f0dfa149404f85170ad6000c1fc80251b0a11d425580af07d9023e0008017014215fc34b8d3f0d3e16bc15486990cee027c28b808e814f000400b80d90002005c04f839b0a2e15fc34b8d3f0d3e16bc15486990cee02fc047c1f70f361df40d5808f00190286000845b004e047a04fc4c705d62d4a035c565047a1aec29286f10412041200bc003036a01ac0fa800100060abc00b800b03c2159404f857b082203c411e83b5112901ae000801703ea01ac00581e1032a027e2b5857d0ba61a644ba881301c218340b7854a80d7000400b800b03ea07a40fc856500ce15ac4bc85d316d209ec0bd81a9048203ec046805b869e064a00bc003036a005c00081f508ea10742b2857f0d3205bc11e80e109a9005e00181b50002000c02d8017112e0bb44f7405b800612840fa80010aca016c157809f0d5e0bc411e83f30d3215fc22d857b014e137202dc003000215ac00b819503ea15942be869902de08f4070851701420bb449e40178a3612841b38239132a2d2c00b401983b2025c02b40018006000400c892d00d604f424381d900be025c38180e5134e032411d823d0b5e18a407381b700de01a402d833880df2cf45958ae307962cfa02bc05f028a121c02b804300de00d40f6834b01a1039e07e89a881cb04f402f84870a36037c28381b100ad037e28d806f006a0d8c068c22509d901ae0018001003224b41c98285052a145c2b8806b0dfa0fe40a384ab015e1c0c13a40af890604042098d59073d01ae1c98295050a10d449684c901461c0c14085250ae2145c11d823f04ea125403583290b5e0bf41ff83f513ba1eec3de8887035614e408184770522037a051c48300c5006600c8001014627c450c89dd142602bc496847f0555006606880a30006000400c81b1162e2bfc22f840b01ca24ca00cc703125a039c4d18b13158a2be417a88170a2e0062073c0e7131e2adc28b80aa81cf039c38181b10a2e03a40d3806a81d32aac1f182791221039e4c3845f0362261c20588d301cb26941e240d18002028c14e8393052a1494246819506ea060469440a38006028c4a48a19000227744fd8a1301a2122401389e507f234ec34283ad01ed034605189fb142628644a4800113ba15d4292825b063a0a7a051c001000624b40518489004e269c2b480c9134e15a407280d101562c5a072c9a713462cf456e82930bbd03462b489a704760aa40558b07105a2cfa064cac51596029454f40a3800224b414e8393050a0a542b985170a4a15a415c8329092a08ec0d582a905ce023c564405f893e017a000c003014606d413e814903721c0c07f812d027e269c000893112662454052c52501d100064d380d1000202940d380e501923302068c0ef01ce1034068899681cf269c0ab808d01ce223a0abc84901cf11dc073413f836a05240dc812d01fe128428d81a717321622072c1a7134a2ca4592899700722a22064c17910ee2a0411f84770191037e24d8156819b123407f8195025a0332051c0030372000c051848d032a) (ReplayFast.packedGroup 6 0x1ab400b40118022207200bc001000e0314008819d01222a14024401190461fa441282311019003e3d387570fd21c540ed87fa801b00140dc8001001a051404081cd04361a9c381800f0ca200b40c484c308a209aa007c651103a1e9c4118733034e00e2006c0010102073432886a7035e00342b281970ba6079c05b400d8d4e003c3ab40058052001412e8000800b059c00240078cba05fc2888820800b000404081cd000a001c15681b5068e00ac00e8129016600b46dc8189001a101c1b78266801b1c0c0da83470056007409486510d4e01f404081910a360fcc26d80db001a07ac12486c700d61042006c8250ca209d440e4007800202040e686510d4e00b4015801d000e04bc3568413098606241cf845b04d61d5c399880d057a1f22003c00101020734059802d003a36e40c48409000e124430e81ef06de01b2003c01d00561ab430e84a5005d00160008081039a1a9c015801d0ca200140978019025100160008081039a194400381b5002200040028561000e00740598db90172113c356849f02fa003416b8016801b000405c80b3089e003416e4005800202040e686a700560074002812f0252194400cc6ad036a0acc0a9826a800b000404081cd0ca2001c0da800500231c0c0f880cc800b00040028553000e00740598db90172113c356849f02fa004416d80178b1213ac0a84011800202e4059844f00560b94006c081039a13a410e800c800f00740598db90172113c03e807f091e13140a980070182022c3724005800202e4059844f05c20c6c0158b970102073432886a7000a06d400880cd032a09aa008c01d016636e405c844f01020734356833b0432003603e808100161bec0678732800b00740598db90172113c2478153000e1bec37b879b0de5000601480050002004400b81b5003207cc0d8800b073602fc051806507da003411581388033004400b81b503620e940088017036a001400c86fd0a2a013c2b8807107f216bc0a384ab015e1c0c02f823a803300440008017036a013c29281f301ea0194143828f0456143c29c879f0099005e0088001000a005c01081f30a3a002c00c80a3073602fc1f6800d08ea15b428780488043005c00280110002147400c802107490066243813d003100860108017000a004437e8515009e1e240fe87030149008600081f3002e001400880a3034e029c1d287030f12013c09680ff050e330c2b8850f09c208ec11e832904ea0aac24a85e30b5e06ac1fa83ff0f76081c29c4017800a00440008017004100460088001000a07cc0058017004a04f400fc1f30a3a007c22c809902da2c0c01a402580a20e6c05f800d08f604da00bc1f30a3a0a942e880990076083400b8229027a05b406f4011800200140f98025007e0354021805904de100c5d98703034e340455e805d04c209cc12682c7066e11bc0088a0480bb069c5d9823d00de1a0c35d853b066a1cc202cc1f304de100c06a81a7189212a42fe404383e604f40a2851d008613b408b821d0422071c1314043804a0514069836306d6063c2cf403f80020014012803f009e1bf41378393050e13842908199073a229a01fc001000a00940f98095038203d403282a1043a02a471182dc804b0734012813d02b6071a01dc20f0422010a00dc28b0125005e2bb826c800b00040f9803f000a06e400b800b01d60434048800b0a3a006c09d82bb0a1e072c1008048803715fc34c816f0aca006c5b0866b0da6102c1ac84ed09be1a3c16281bd010a284200dc57f0d2e34fc34c816f0aca006c0ee866b0da6102c1ac84ed09be1a3c16281bd13ae042421d83350395006e2bf869f055201dc02e4017807e000400281b903e6005c50c824d00b22cf459f84e1162e2bfc28e81a708160dd42ba8569007613b40eb801a80770dd41ac8503007608da02cc1b915962cf428e81f30912027c0998bb3167e0db41b284e1014202ec0ef822b034e0534549404b8456013200dc03b0465005e01f800500d200040dc851d03e6053c00b8b1513f62c4c0258ab6802f069c583801709da137c0eb80590036022202cc70300362cec57c8a1304ca016200dc703011e0dd42058cff09ee08cc15483ad05861afc34289dd0212143c0fb4017834e2c1c1ac8017046a2c7c044850f08be006a01dc2c319fd006e05589f0802f006c59d8af904ca005a00dc375011e102c33581d30076193c32484bb07fe0a6c1548d3f0ca60e5400d80870de2110c5e4831f1591023e3818aab04c22bf428782128113117c57c4069807e0014583808900d215a44fd4089800207cc28e8005007e12240998503160e069c034856918720dd45094069834e027c5d981b900be08f419480c90d06046202fc2b70fc22732002c001007e017c548800500d22c5c5748b1113f20aec6ce81af0d32247c0b7843706b20222034c08f000a017c2458a91000207cc01f824300d215fc34b8d3f0d3e16bc58782f50fbe27d417581ce80d315fc34b8d3f0d3e16bc3cd85250efa12ac034813b09a618fa047c00500be122c5488703000227ec5868b1303e6149458a850f1a060b1c0ba405d80361ce202cc50f04ed005e205805c800b017c5488001000a005c583857d0d420d2434c816f00b20d64044816505c5022628e81f309da15442af8af503ca073202cc66b02e1005e57f8b3701f22cf2002c001160e))) (q (q (ReplayFast.packedGroup 5 0x430d87a302ce13bc39b403580021a643c08677015900be0148736805b00043b1401180021e32006c00d00220bb400d400d80020044176814f14f215c40068003005e145c18a85690a4a00d2008c0011372000400888d5029e00b42b28481005624d401285171b3a1a645da89aa8023053c0068001005a001449a80251372145c2408acd07fa06d4008403b867e009201ac329047a091a007c035093e00e400684e902ce003c1e4403980020612007c055001d00de000885e801f003c219403586fe002a019c6ad013d009e356802680630004122400583e60014005401983e600c200ac001136d004600a89410212144c019856b0aca174c22d8011157e045447085f300c603ec00c89de80672504084851300660d9c10140338212277c0198011024e282a019c9df128204241ac856511c2014c1ce89fc80630024005402f8002256a016c029000226fa015c0030019009600089bc804700040e440218a1e148c349401f8002212a00bc0011499003e096812901e610aa004c01700460022003c31d000d0026007813103e600340758009003600a40008a6d00420722004c01709ca07cc28e80090296008c00f8012804713940e68ba10b910026007851d0b3a008c245848d03720022011c023054a0022011c1f30a3a09a40f98113002e138c6b684e70aa2003c28e809902da008c1e7806c804705cc10f8143002617242e281cc802f07cc007851d007a005c2c483d104d1005e0f9851d002d0086511824507fa011200ec00f0261005e0a58204801f15642a785570ab607cc00b834d02c20852002c51d000a07cc253809b033e0f3422c4005800a06b428e801d0bae0d8c253800f0216071403280b501e9007600281b1035a1022002c09b094e0014014801d006600c40118363022216dc26d83550cae207a00ec0050136147400e84d9030e2e7200ec09b0a3a11cc002851d0b710016002809b0d2a2ea406e812a803700045394019811a146402d8240802f13b42c185628023070c55f400f80fa020c1ec400d8052000443840098002004a003c569060e143c29183e102b22d1435d85a70b32124c14b4005854a07cc07a400180020014041803700820022002c029000a0034003800f000202e4016827e801f00040168189028a006c26185fe800f00340028011000e00040a7800f010601f4086809103661b742be86990d3e05bc14d8b230dce128428d819107b60fcc1ac8d2f0ea60bac3dc400f904a1d5c3df881d0fd21e9c3eb845f00ad001e00086ad03620004003800f012206cc23480488023003400b80010166020c03e8409002206cc36e804706b20d740cd40178002) (ReplayFast.packedGroup 4 0x90c00281cd0afe08ac34f86970b5e34fc008800f004a0c5c47e401182aa0422007c01306620e1c010801107fa1ff2006c01d0241000e01780028017006400581e903e607e40f08013005200340398067024200ac050802d003e00dc00780fb0562116c12882cc805700a400581f302421594015847b018629a452183f906d100ae00581f303c5006600581f312f200a400c803f024209aa00cc013001607cc01481b5037200340c689830282219200ac01500020064014800d035e21a200ac015003300a401840158002299401a801900660114015801511ea292c0dc810714aa02745304015805200cc01a80190086007400a89ff0076032a022c033005e00aa021c1f3001500ce01a89530a2e00cc2b58029049e006411e86990afa11d45254033806a00cc2b5801914ba254c23d8afa806700d4014824f136a254c02182ed006621a2021c5170032290411e83f90d062c8453040198052010c18b811b00322812021c00111e901060e6804b003500fe23a847b002d004600881ce807b004403040358002298a017c1f301ad00b6274817c80230004016801105d600ba016c0010f0e00b40088035000200a400686d7007a035c2be84750ed500f601487370022159403a807903c207cc38f8517062a095201ac56b002100b601680350d32)) (q (ReplayFast.packedGroup 3 0x6e001801a8033000c4df4017800629da009c003147500460018a28801f000c4ad400d800629e2005c003176500164d28003800200a4005800d001e005c0018011000a00ec135400584d6143c52f856b14a600142be810f14e223f434c869f12fe1384083860d02de0aa427c84f70772152c1db837306be103c01e40118ad615f45288a6914ea1a841fe834903fd000e014800f0016003400980030ad60044005856b0026000c014800f001a047200bc00b003a003c014800d002e297c13540178ad600464ab8afb14e9003e005802908b611ec23a8027002e007401c807a801b0034007845b004e00fa007c0130242) (ReplayFast.packedGroup 2 0x1c0008167003900060008011000615a40028309001208ec1738001002e002c0074003800a038c17380070012000c00b400980020032003c00100260044004801f002a001c00b400b82ba006a004c0290031001600580090009007e1608022803b000400c40178002005a001c0030081))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23754 : (runProg 6 (evenMask 217) (s23754,get4 s23754 0) p23754).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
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
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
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
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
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
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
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
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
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
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4189 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4317 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4601 := (m.poolC true [42, 50] [2] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [2] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6073 := (m.poolC false [5, 34] [57] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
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
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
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
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6649 := (m.poolC false [34, 54] [57] 0 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6685 := (m.poolC false [39, 54] [57] 0 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  intro h27 h28 h36 h46 h63 h64 h79 h80 h84 h93 h94 h100 h103 h109 h114 h116 h117 h127 h128
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u20 := (R u84 Z970 84)
  have u92 := (R u28 Z1394 28)
  have u50 := (R u114 Z2560 114)
  have u52 := (R u116 Z2666 116)
  have u115 := (R u116 (R u114 (R u84 Z2696 84) 114) 116)
  have u120 := (R u116 (R u114 (R u84 Z2705 84) 114) 116)
  have u124 := (R u116 (R u114 (R u84 Z2707 84) 114) 116)
  have u119 := (R (R (R (R (R Z2872 u103 103) u115 115) u117 117) u120 120) u127 127)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u114 Z2996 114) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s23754 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4655 u115 115),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u114 Z910 114),(R (R Z5393 u109 109) u117 117),(R u114 Z910 114),(R u114 Z910 114)⟩,⟨Z2071,Z6480,Z2071,Z2071⟩,Z3534⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4833 u115 115),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1158 71),(R (R Z5549 u93 93) u124 124),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u36 Z2262 36),Z6866,(R u36 Z2262 36),(R u36 Z2262 36)⟩,Z3826⟩,⟨⟨Z453,(R Z4972 u93 93),Z453,Z453⟩,⟨(R Z1470 u61 61),(R (R Z5791 u109 109) u115 115),(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨Z2729,(R Z7560 u119 119),Z2729,Z2729⟩,(R Z4062 u27 27)⟩,⟨⟨Z623,Z5270,Z623,Z623⟩,⟨(R u36 Z1820 36),Z6084,(R u36 Z1820 36),(R u36 Z1820 36)⟩,(R (R u62 (R (R Z3194 u46 46) u61 61) 62) u64 64),(R (R Z4355 u27 27) u117 117)⟩⟩,⟨⟨⟨(R u65 Z22 65),(R (R Z4712 u117 117) u120 120),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z1008 84),(R (R (R Z5423 u27 27) u93 93) u109 109),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R Z2159 u46 46),Z6592,(R Z2159 u46 46),(R Z2159 u46 46)⟩,Z3596⟩,⟨⟨Z296,(R Z4873 u120 120),Z296,Z296⟩,⟨(R u84 Z1209 84),Z5608,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u126 Z2388 126),Z6898,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3863⟩,⟨⟨Z483,(R Z5027 u124 124),Z483,Z483⟩,⟨(R u63 Z1568 63),(R (R (R Z5828 u109 109) u115 115) u117 117),(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨Z2826,Z7799,Z2826,Z2826⟩,(R Z4196 u27 27)⟩,⟨⟨(R u7 Z716 7),(R (R Z5304 u115 115) u120 120),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1888,Z6188,Z1888,Z1888⟩,Z3320,(R (R Z4410 u93 93) u120 120)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4776 u109 109),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z1075 u93 93) u117 117),(R (R Z5456 u27 27) u109 109),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨Z2210,Z6664,Z2210,Z2210⟩,Z3670⟩,⟨⟨(R u7 Z335 7),Z4924,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1288,(R Z5635 u120 120),Z1288,Z1288⟩,⟨(R (R (R Z2450 u79 79) u109 109) u127 127),(R Z7067 u119 119),(R (R (R Z2450 u79 79) u109 109) u127 127),(R (R (R Z2450 u79 79) u109 109) u127 127)⟩,Z3885⟩,⟨⟨(R Z519 u27 27),Z5201,(R Z519 u27 27),(R Z519 u27 27)⟩,⟨(R u1 Z1663 1),Z5878,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u57 Z2935 57),Z4272⟩,⟨⟨(R u80 (R Z807 u79 79) 80),(R Z5327 u93 93),(R u80 (R Z807 u79 79) 80),(R u80 (R Z807 u79 79) 80)⟩,⟨(R Z1949 u46 46),Z6264,(R Z1949 u46 46),(R Z1949 u46 46)⟩,Z3373,(R Z4535 u115 115)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4800 u27 27),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1123 u94 94),(R (R (R Z5484 u27 27) u109 109) u117 117),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2245,Z6744,Z2245,Z2245⟩,Z3754⟩,⟨⟨Z387,Z4945,Z387,Z387⟩,⟨(R Z1390 u92 92),(R (R Z5748 u117 117) u124 124),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u57 Z2518 57),Z7234,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z4012⟩,⟨⟨(R u28 Z566 28),(R Z5226 u93 93),(R u28 Z566 28),(R u28 Z566 28)⟩,⟨Z1743,Z6004,Z1743,Z1743⟩,(R u121 Z2963 121),(R Z4318 u27 27)⟩,⟨⟨Z864,(R Z5369 u117 117),Z864,Z864⟩,⟨(R u7 Z1984 7),Z6404,(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3451,(R Z4603 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z4666 u124 124),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R (R Z941 u20 20) u27 27),(R Z5399 u117 117),(R (R Z941 u20 20) u27 27),(R (R Z941 u20 20) u27 27)⟩,⟨(R (R (R Z2081 u100 100) u103 103) u120 120),Z6504,(R (R (R Z2081 u100 100) u103 103) u120 120),(R (R (R Z2081 u100 100) u103 103) u120 120)⟩,Z3550⟩,⟨⟨Z261,Z4850,Z261,Z261⟩,⟨(R u71 Z1169 71),(R (R (R Z5564 u93 93) u109 109) u124 124),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2281,Z6884,Z2281,Z2281⟩,Z3830⟩,⟨⟨Z461,Z4984,Z461,Z461⟩,⟨(R u62 Z1507 62),(R Z5797 u115 115),(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨(R Z2741 u61 61),(R Z7642 u119 119),(R Z2741 u61 61),(R Z2741 u61 61)⟩,Z4086⟩,⟨⟨(R (R Z650 u93 93) u109 109),(R Z5277 u109 109),(R (R Z650 u93 93) u109 109),(R (R Z650 u93 93) u109 109)⟩,⟨(R u36 Z1827 36),Z6104,(R u36 Z1827 36),(R u36 Z1827 36)⟩,(R (R u126 (R (R Z3210 u94 94) u122 122) 126) u128 128),(R (R Z4360 u27 27) u120 120)⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4735,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R u84 Z1017 84) u92 92),(R (R (R Z5429 u27 27) u93 93) u124 124),(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,⟨Z2180,Z6612,Z2180,Z2180⟩,Z3615⟩,⟨⟨(R u7 Z304 7),(R Z4884 u115 115),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1222,(R Z5614 u120 120),Z1222,Z1222⟩,⟨(R Z2396 u109 109),Z6906,(R Z2396 u109 109),(R Z2396 u109 109)⟩,Z3873⟩,⟨⟨Z487,(R Z5039 u120 120),Z487,Z487⟩,⟨(R (R Z1600 u79 79) u93 93),(R (R (R Z5833 u109 109) u117 117) u124 124),(R (R Z1600 u79 79) u93 93),(R (R Z1600 u79 79) u93 93)⟩,⟨(R u63 Z2836 63),(R Z7829 u119 119),(R u63 Z2836 63),(R u63 Z2836 63)⟩,(R Z4235 u115 115)⟩,⟨⟨(R u7 Z723 7),(R (R Z5310 u120 120) u124 124),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1897,Z6208,Z1897,Z1897⟩,Z3325,Z4428⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4782 u124 124),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1079,(R (R Z5461 u27 27) u120 120),Z1079,Z1079⟩,⟨Z2224,(R Z6688 u119 119),Z2224,Z2224⟩,Z3707⟩,⟨⟨(R u7 Z341 7),(R Z4929 u109 109),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u28 Z1300 28),(R (R Z5648 u117 117) u124 124),(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨Z2454,Z7124,Z2454,Z2454⟩,Z3974⟩,⟨⟨(R Z540 u79 79),(R Z5206 u124 124),(R Z540 u79 79),(R Z540 u79 79)⟩,⟨(R u1 Z1678 1),Z5918,(R u1 Z1678 1),(R u1 Z1678 1)⟩,(R u57 Z2945 57),Z4280⟩,⟨⟨(R u1 Z814 1),(R (R Z5336 u93 93) u117 117),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1957,Z6280,Z1957,Z1957⟩,Z3385,(R Z4548 u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4805 u27 27) u109 109),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1128 u94 94),(R (R Z5490 u27 27) u117 117),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u36 Z2250 36),Z6761,(R u36 Z2250 36),(R u36 Z2250 36)⟩,Z3760⟩,⟨⟨(R u1 Z404 1),(R Z4950 u124 124),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u28 Z1406 28),(R Z5758 u120 120),(R u28 Z1406 28),(R u28 Z1406 28)⟩,⟨(R u116 (R u114 Z2602 114) 116),Z7274,(R u116 (R u114 Z2602 114) 116),(R u116 (R u114 Z2602 114) 116)⟩,(R Z4020 u109 109)⟩,⟨⟨Z581,(R (R Z5232 u93 93) u120 120),Z581,Z581⟩,⟨Z1756,(R Z6028 u119 119),Z1756,Z1756⟩,(R u62 (R u57 Z2972 57) 62),(R Z4330 u27 27)⟩,⟨⟨(R u114 (R u84 Z894 84) 114),Z5375,(R u114 (R u84 Z894 84) 114),(R u114 (R u84 Z894 84) 114)⟩,⟨(R u7 Z1992 7),Z6424,(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3489,(R Z4616 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4696 u115 115) u117 117),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u84 Z948 84),(R (R Z5409 u115 115) u120 120),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u57 Z2095 57),Z6520,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3581⟩,⟨⟨Z269,Z4859,Z269,Z269⟩,⟨Z1186,(R (R (R Z5581 u93 93) u117 117) u120 120),Z1186,Z1186⟩,⟨(R (R Z2294 u100 100) u124 124),Z6889,(R (R Z2294 u100 100) u124 124),(R (R Z2294 u100 100) u124 124)⟩,Z3839⟩,⟨⟨Z472,(R Z4989 u124 124),Z472,Z472⟩,⟨(R u62 Z1515 62),(R (R Z5808 u115 115) u120 120),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R u62 Z2780 62),Z7682,(R u62 Z2780 62),(R u62 Z2780 62)⟩,(R Z4110 u120 120)⟩,⟨⟨(R Z677 u46 46),(R (R Z5287 u109 109) u115 115),(R Z677 u46 46),(R Z677 u46 46)⟩,⟨(R u36 Z1836 36),Z6128,(R u36 Z1836 36),(R u36 Z1836 36)⟩,(R u63 Z3231 63),(R Z4382 u93 93)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4744,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1032,(R (R Z5435 u27 27) u109 109),Z1032,Z1032⟩,⟨(R Z2187 u122 122),Z6632,(R Z2187 u122 122),(R Z2187 u122 122)⟩,Z3651⟩,⟨⟨(R u7 Z317 7),(R (R Z4895 u115 115) u120 120),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u57 Z1242 57),(R Z5620 u115 115),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u63 Z2407 63),(R Z7008 u119 119),(R u63 Z2407 63),(R u63 Z2407 63)⟩,Z3877⟩,⟨⟨Z491,(R (R Z5049 u115 115) u124 124),Z491,Z491⟩,⟨Z1606,(R (R Z5845 u115 115) u124 124),Z1606,Z1606⟩,Z2881,(R Z4246 u124 124)⟩,⟨⟨(R u80 Z797 80),(R Z5317 u27 27),(R u80 Z797 80),(R u80 Z797 80)⟩,⟨(R (R (R Z1923 u103 103) u109 109) u117 117),Z6224,(R (R (R Z1923 u103 103) u109 109) u117 117),(R (R (R Z1923 u103 103) u109 109) u117 117)⟩,Z3337,Z4441⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4789,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1090,(R (R Z5469 u27 27) u117 117),Z1090,Z1090⟩,⟨Z2237,Z6713,Z2237,Z2237⟩,Z3713⟩,⟨⟨(R u71 Z363 71),(R Z4934 u120 120),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R (R Z1337 u92 92) u94 94) u122 122),Z5718,(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R (R Z1337 u92 92) u94 94) u122 122)⟩,⟨(R (R (R Z2480 u16 16) u46 46) u64 64),Z7155,(R (R (R Z2480 u16 16) u46 46) u64 64),(R (R (R Z2480 u16 16) u46 46) u64 64)⟩,Z3986⟩,⟨⟨Z548,(R Z5212 u27 27),Z548,Z548⟩,⟨(R u65 Z1700 65),Z5956,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u121 Z2955 121),(R Z4295 u115 115)⟩,⟨⟨(R u1 Z827 1),Z5342,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1968,Z6356,Z1968,Z1968⟩,Z3413,(R Z4572 u115 115)⟩⟩,⟨⟨⟨(R Z189 u100 100),(R (R Z4811 u27 27) u124 124),(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R u7 Z1137 7),(R (R (R Z5500 u27 27) u115 115) u120 120),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2254,Z6818,Z2254,Z2254⟩,Z3787⟩,⟨⟨(R u65 Z421 65),(R Z4956 u27 27),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u28 (R (R Z1415 u20 20) u27 27) 28),(R Z5771 u120 120),(R u28 (R (R Z1415 u20 20) u27 27) 28),(R u28 (R (R Z1415 u20 20) u27 27) 28)⟩,⟨Z2630,Z7339,Z2630,Z2630⟩,(R Z4031 u115 115)⟩,⟨⟨(R Z596 u92 92),(R Z5244 u120 120),(R Z596 u92 92),(R Z596 u92 92)⟩,⟨Z1765,Z6048,Z1765,Z1765⟩,(R u63 (R u57 Z3029 57) 63),(R Z4336 u27 27)⟩,⟨⟨(R u84 Z902 84),(R Z5380 u124 124),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u7 Z1997 7),Z6440,(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3503,(R (R Z4631 u109 109) u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4702 u115 115) u124 124),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u116 (R u84 Z1000 84) 116),(R (R Z5415 u120 120) u124 124),(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨(R u121 Z2123 121),Z6576,(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3589⟩,⟨⟨Z292,(R Z4866 u124 124),Z292,Z292⟩,⟨(R Z1204 u20 20),(R Z5600 u109 109),(R Z1204 u20 20),(R Z1204 u20 20)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6894,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3859⟩,⟨⟨Z479,(R Z5018 u120 120),Z479,Z479⟩,⟨(R u62 Z1520 62),(R (R Z5818 u109 109) u115 115),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u62 Z2792 62),Z7783,(R u62 Z2792 62),(R u62 Z2792 62)⟩,Z4191⟩,⟨⟨Z683,(R Z5294 u117 117),Z683,Z683⟩,⟨Z1871,(R Z6168 u119 119),Z1871,Z1871⟩,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R Z4396 u93 93)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4771,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1049,(R (R Z5440 u27 27) u120 120),Z1049,Z1049⟩,⟨Z2196,(R Z6649 u119 119),Z2196,Z2196⟩,Z3663⟩,⟨⟨(R u71 Z325 71),(R (R Z4901 u120 120) u124 124),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u121 Z1270 121),(R (R Z5628 u109 109) u117 117),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u63 Z2418 63),Z7048,(R u63 Z2418 63),(R u63 Z2418 63)⟩,Z3881⟩,⟨⟨(R Z514 u27 27),Z5195,(R Z514 u27 27),(R Z514 u27 27)⟩,⟨(R (R Z1630 u16 16) u64 64),(R (R (R Z5863 u115 115) u117 117) u120 120),(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,(R (R Z2900 u52 52) u64 64),(R Z4256 u27 27)⟩,⟨⟨(R u80 Z803 80),(R (R Z5322 u27 27) u115 115),(R u80 Z803 80),(R u80 Z803 80)⟩,⟨Z1928,Z6245,Z1928,Z1928⟩,Z3353,(R Z4452 u115 115)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4795 u117 117),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1103,(R (R Z5477 u27 27) u117 117),Z1103,Z1103⟩,⟨Z2241,Z6731,Z2241,Z2241⟩,Z3733⟩,⟨⟨(R u71 Z367 71),Z4939,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1384,(R Z5734 u117 117),Z1384,Z1384⟩,⟨(R u80 Z2495 80),Z7203,(R u80 Z2495 80),(R u80 Z2495 80)⟩,(R Z3992 u27 27)⟩,⟨⟨(R u28 Z556 28),(R (R Z5219 u27 27) u120 120),(R u28 Z556 28),(R u28 Z556 28)⟩,⟨Z1712,Z5980,Z1712,Z1712⟩,(R u121 Z2959 121),(R (R Z4313 u27 27) u93 93)⟩,⟨⟨(R u65 Z849 65),(R Z5348 u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1974,Z6380,Z1974,Z1974⟩,Z3428,(R Z4590 u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4827,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1145 7),(R (R (R Z5506 u27 27) u120 120) u124 124),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2258,Z6858,Z2258,Z2258⟩,Z3805⟩,⟨⟨Z436,(R (R Z4961 u27 27) u115 115),Z436,Z436⟩,⟨Z1459,(R (R Z5781 u115 115) u124 124),Z1459,Z1459⟩,⟨(R Z2635 u52 52),(R Z7387 u119 119),(R Z2635 u52 52),(R Z2635 u52 52)⟩,(R Z4042 u124 124)⟩,⟨⟨Z609,(R Z5264 u117 117),Z609,Z609⟩,⟨(R (R Z1813 u100 100) u103 103),Z6068,(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,(R (R (R Z3069 u115 115) u124 124) u127 127),(R Z4344 u27 27)⟩,⟨⟨(R u114 (R u84 Z906 84) 114),(R Z5387 u120 120),(R u114 (R u84 Z906 84) 114),(R u114 (R u84 Z906 84) 114)⟩,⟨(R u36 Z2042 36),Z6464,(R u36 Z2042 36),(R u36 Z2042 36)⟩,Z3519,(R (R Z4642 u109 109) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4656 u115 115),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z917,(R (R Z5394 u109 109) u120 120),Z917,Z917⟩,⟨(R (R (R Z2077 u100 100) u103 103) u120 120),Z6484,(R (R (R Z2077 u100 100) u103 103) u120 120),(R (R (R Z2077 u100 100) u103 103) u120 120)⟩,Z3545⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4834 u117 117),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1161 71),(R (R (R Z5561 u93 93) u109 109) u115 115),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2269,Z6874,Z2269,Z2269⟩,Z3827⟩,⟨⟨Z456,(R (R Z4975 u93 93) u117 117),Z456,Z456⟩,⟨(R Z1471 u61 61),(R (R Z5792 u109 109) u117 117),(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨Z2731,(R Z7563 u119 119),Z2731,Z2731⟩,(R Z4064 u27 27)⟩,⟨⟨Z624,(R Z5273 u117 117),Z624,Z624⟩,⟨(R u36 Z1822 36),Z6088,(R u36 Z1822 36),(R u36 Z1822 36)⟩,(R u126 Z3197 126),(R (R Z4356 u27 27) u117 117)⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R Z4716 u117 117) u124 124),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u116 (R u84 Z1009 84) 116),(R (R (R Z5426 u27 27) u93 93) u115 115),(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨(R Z2162 u46 46),(R Z6597 u119 119),(R Z2162 u46 46),(R Z2162 u46 46)⟩,Z3609⟩,⟨⟨Z297,(R Z4874 u124 124),Z297,Z297⟩,⟨(R u84 Z1213 84),Z5610,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u126 Z2391 126),(R Z6900 u119 119),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3864⟩,⟨⟨Z484,(R Z5029 u109 109),Z484,Z484⟩,⟨(R u63 Z1569 63),(R (R (R Z5829 u109 109) u115 115) u120 120),(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨(R u63 Z2827 63),Z7808,(R u63 Z2827 63),(R u63 Z2827 63)⟩,(R Z4200 u93 93)⟩,⟨⟨(R u7 Z719 7),(R (R Z5305 u115 115) u124 124),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1893,Z6192,Z1893,Z1893⟩,Z3322,(R (R Z4411 u93 93) u120 120)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4777,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1076,(R Z5457 u27 27),Z1076,Z1076⟩,⟨Z2213,(R Z6672 u119 119),Z2213,Z2213⟩,Z3672⟩,⟨⟨(R u7 Z337 7),Z4926,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u28 Z1290 28),(R Z5636 u124 124),(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨(R (R (R (R Z2451 u79 79) u103 103) u109 109) u127 127),(R Z7094 u119 119),(R (R (R (R Z2451 u79 79) u103 103) u109 109) u127 127),(R (R (R (R Z2451 u79 79) u103 103) u109 109) u127 127)⟩,Z3886⟩,⟨⟨Z522,(R Z5203 u115 115),Z522,Z522⟩,⟨(R u1 Z1666 1),Z5898,(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u57 Z2939 57),Z4274⟩,⟨⟨(R u80 (R Z808 u79 79) 80),(R Z5329 u93 93),(R u80 (R Z808 u79 79) 80),(R u80 (R Z808 u79 79) 80)⟩,⟨(R Z1950 u46 46),Z6268,(R Z1950 u46 46),(R Z1950 u46 46)⟩,Z3378,(R Z4536 u115 115)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4802 u27 27),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1124 u94 94),(R (R (R Z5485 u27 27) u109 109) u120 120),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u36 Z2247 36),Z6757,(R u36 Z2247 36),(R u36 Z2247 36)⟩,Z3756⟩,⟨⟨(R u1 Z389 1),(R Z4947 u115 115),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1391 u92 92),(R (R Z5750 u120 120) u124 124),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R u121 (R u114 Z2541 114) 121),(R Z7237 u119 119),(R u121 (R u114 Z2541 114) 121),(R u121 (R u114 Z2541 114) 121)⟩,Z4014⟩,⟨⟨(R u80 Z573 80),(R Z5228 u93 93),(R u80 Z573 80),(R u80 Z573 80)⟩,⟨(R u114 Z1744 114),Z6008,(R u114 Z1744 114),(R u114 Z1744 114)⟩,(R (R u121 Z2964 121) u122 122),(R Z4319 u27 27)⟩,⟨⟨(R (R Z886 u20 20) u50 50),(R Z5370 u120 120),(R (R Z886 u20 20) u50 50),(R (R Z886 u20 20) u50 50)⟩,⟨(R u7 Z1986 7),Z6408,(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3452,(R Z4604 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4667 u124 124),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R (R Z942 u20 20) u27 27),(R Z5400 u120 120),(R (R Z942 u20 20) u27 27),(R (R Z942 u20 20) u27 27)⟩,⟨(R u57 Z2086 57),Z6508,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3563⟩,⟨⟨Z264,Z4852,Z264,Z264⟩,⟨(R u71 Z1172 71),(R (R Z5569 u93 93) u120 120),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R Z2289 u100 100) u124 124),Z6885,(R (R Z2289 u100 100) u124 124),(R (R Z2289 u100 100) u124 124)⟩,Z3831⟩,⟨⟨Z467,(R Z4986 u115 115),Z467,Z467⟩,⟨(R u62 Z1509 62),(R Z5799 u120 120),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R Z2743 u61 61),(R Z7659 u119 119),(R Z2743 u61 61),(R Z2743 u61 61)⟩,Z4094⟩,⟨⟨(R (R (R Z651 u79 79) u93 93) u109 109),Z5278,(R (R (R Z651 u79 79) u93 93) u109 109),(R (R (R Z651 u79 79) u93 93) u109 109)⟩,⟨(R u36 Z1829 36),Z6108,(R u36 Z1829 36),(R u36 Z1829 36)⟩,(R u63 Z3228 63),(R (R Z4362 u27 27) u124 124)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4736 u27 27),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1023,(R Z5432 u27 27),Z1023,Z1023⟩,⟨(R Z2183 u122 122),Z6616,(R Z2183 u122 122),(R Z2183 u122 122)⟩,Z3620⟩,⟨⟨(R u7 Z305 7),(R Z4885 u117 117),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u84 Z1225 84),(R Z5615 u124 124),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2401,Z6911,Z2401,Z2401⟩,Z3874⟩,⟨⟨Z488,(R Z5040 u124 124),Z488,Z488⟩,⟨(R (R (R Z1602 u79 79) u93 93) u127 127),(R (R (R Z5835 u109 109) u120 120) u124 124),(R (R (R Z1602 u79 79) u93 93) u127 127),(R (R (R Z1602 u79 79) u93 93) u127 127)⟩,⟨(R u63 Z2839 63),(R Z7831 u119 119),(R u63 Z2839 63),(R u63 Z2839 63)⟩,(R Z4236 u115 115)⟩,⟨⟨(R u7 Z725 7),(R (R Z5313 u27 27) u93 93),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R Z1919 u103 103) u109 109),Z6212,(R (R Z1919 u103 103) u109 109),(R (R Z1919 u103 103) u109 109)⟩,Z3326,Z4432⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4784 u27 27),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1080,(R (R Z5465 u27 27) u109 109),Z1080,Z1080⟩,⟨Z2226,Z6692,Z2226,Z2226⟩,Z3708⟩,⟨⟨(R u7 Z344 7),Z4930,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u28 Z1302 28),(R (R Z5650 u120 120) u124 124),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2459,Z7145,Z2459,Z2459⟩,Z3976⟩,⟨⟨(R Z541 u79 79),(R (R Z5208 u27 27) u93 93),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R u65 Z1689 65),Z5926,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u57 Z2947 57),(R Z4282 u109 109)⟩,⟨⟨(R u1 Z817 1),(R (R Z5337 u93 93) u120 120),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1962,Z6284,Z1962,Z1962⟩,Z3386,Z4554⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4806 u27 27),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1129,(R (R Z5491 u27 27) u120 120),Z1129,Z1129⟩,⟨(R u36 Z2251 36),Z6775,(R u36 Z2251 36),(R u36 Z2251 36)⟩,Z3762⟩,⟨⟨(R u1 Z405 1),(R (R Z4952 u27 27) u93 93),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u28 Z1407 28),(R Z5759 u124 124),(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨(R u114 Z2605 114),Z7275,(R u114 Z2605 114),(R u114 Z2605 114)⟩,Z4022⟩,⟨⟨(R u80 Z583 80),(R (R Z5233 u93 93) u124 124),(R u80 Z583 80),(R u80 Z583 80)⟩,⟨(R u114 Z1757 114),Z6032,(R u114 Z1757 114),(R u114 Z1757 114)⟩,(R u63 (R u57 Z3019 57) 63),(R Z4331 u27 27)⟩,⟨⟨(R u114 Z897 114),(R Z5377 u115 115),(R u114 Z897 114),(R u114 Z897 114)⟩,⟨(R u7 Z1993 7),Z6428,(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3498,(R Z4622 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4699 u115 115) u120 120),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z969 u115 115),(R (R Z5410 u115 115) u124 124),(R Z969 u115 115),(R Z969 u115 115)⟩,⟨(R u121 Z2112 121),Z6524,(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3582⟩,⟨⟨Z270,Z4861,Z270,Z270⟩,⟨Z1197,(R (R (R Z5584 u93 93) u120 120) u124 124),Z1197,Z1197⟩,⟨Z2310,Z6890,Z2310,Z2310⟩,Z3840⟩,⟨⟨Z473,Z5005,Z473,Z473⟩,⟨(R u62 Z1516 62),(R (R Z5809 u115 115) u124 124),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R u62 Z2781 62),Z7727,(R u62 Z2781 62),(R u62 Z2781 62)⟩,(R Z4114 u124 124)⟩,⟨⟨(R (R Z678 u16 16) u46 46),(R (R Z5288 u109 109) u117 117),(R (R Z678 u16 16) u46 46),(R (R Z678 u16 16) u46 46)⟩,⟨(R (R u36 Z1839 36) u52 52),Z6136,(R (R u36 Z1839 36) u52 52),(R (R u36 Z1839 36) u52 52)⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z4386 u93 93)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4748 u120 120),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1044,(R Z5436 u27 27),Z1044,Z1044⟩,⟨(R Z2188 u122 122),Z6636,(R Z2188 u122 122),(R Z2188 u122 122)⟩,Z3653⟩,⟨⟨(R u71 Z318 71),(R (R Z4896 u115 115) u124 124),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u57 Z1253 57),(R Z5621 u117 117),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u63 Z2411 63),(R Z7021 u119 119),(R u63 Z2411 63),(R u63 Z2411 63)⟩,Z3878⟩,⟨⟨Z492,(R (R Z5054 u120 120) u124 124),Z492,Z492⟩,⟨(R u28 Z1607 28),(R (R Z5847 u117 117) u120 120),(R u28 Z1607 28),(R u28 Z1607 28)⟩,Z2882,(R Z4248 u124 124)⟩,⟨⟨(R u80 Z798 80),(R Z5318 u27 27),(R u80 Z798 80),(R u80 Z798 80)⟩,⟨Z1924,(R Z6232 u119 119),Z1924,Z1924⟩,Z3341,Z4442⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4790,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1098,(R (R Z5470 u27 27) u120 120),Z1098,Z1098⟩,⟨Z2238,Z6717,Z2238,Z2238⟩,Z3716⟩,⟨⟨(R u71 Z364 71),(R Z4935 u124 124),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R Z1339 u94 94) u122 122),(R Z5723 u124 124),(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨Z2485,Z7167,Z2485,Z2485⟩,Z3988⟩,⟨⟨(R u28 Z549 28),(R (R Z5214 u27 27) u109 109),(R u28 Z549 28),(R u28 Z549 28)⟩,⟨(R u65 Z1701 65),Z5960,(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R u121 Z2956 121),(R Z4296 u115 115)⟩,⟨⟨(R u1 Z828 1),Z5343,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1971,Z6360,Z1971,Z1971⟩,Z3422,(R Z4578 u120 120)⟩⟩,⟨⟨⟨Z194,(R (R Z4818 u93 93) u109 109),Z194,Z194⟩,⟨(R u7 Z1139 7),(R (R (R Z5501 u27 27) u115 115) u124 124),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2255,Z6852,Z2255,Z2255⟩,Z3789⟩,⟨⟨(R u65 Z422 65),(R Z4957 u27 27),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u28 (R (R Z1419 u20 20) u27 27) 28),(R Z5772 u124 124),(R u28 (R (R Z1419 u20 20) u27 27) 28),(R u28 (R (R Z1419 u20 20) u27 27) 28)⟩,⟨Z2631,(R Z7342 u119 119),Z2631,Z2631⟩,(R Z4032 u115 115)⟩,⟨⟨Z599,(R Z5245 u124 124),Z599,Z599⟩,⟨(R u36 Z1768 36),Z6052,(R u36 Z1768 36),(R u36 Z1768 36)⟩,(R u63 (R u57 Z3030 57) 63),(R (R Z4338 u27 27) u109 109)⟩,⟨⟨(R u114 (R u84 Z903 84) 114),Z5383,(R u114 (R u84 Z903 84) 114),(R u114 (R u84 Z903 84) 114)⟩,⟨Z2030,(R Z6448 u119 119),Z2030,Z2030⟩,Z3505,(R (R Z4632 u109 109) u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4703 u115 115) u124 124),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z1002 84),(R (R Z5418 u27 27) u93 93),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u121 Z2125 121),Z6580,(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3591⟩,⟨⟨Z293,Z4869,Z293,Z293⟩,⟨(R Z1205 u20 20),(R Z5604 u117 117),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6895,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3860⟩,⟨⟨Z480,(R Z5019 u124 124),Z480,Z480⟩,⟨Z1553,(R (R Z5819 u109 109) u117 117),Z1553,Z1553⟩,⟨(R u126 (R u114 Z2815 114) 126),(R Z7790 u119 119),(R u126 (R u114 Z2815 114) 126),(R u126 (R u114 Z2815 114) 126)⟩,Z4192⟩,⟨⟨Z687,(R Z5295 u120 120),Z687,Z687⟩,⟨Z1876,Z6172,Z1876,Z1876⟩,Z3317,(R (R Z4403 u93 93) u115 115)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4773,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1072 u117 117),(R (R Z5441 u27 27) u124 124),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z2198,(R Z6652 u119 119),Z2198,Z2198⟩,Z3665⟩,⟨⟨(R u71 Z328 71),Z4921,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u121 Z1271 121),(R (R Z5629 u109 109) u120 120),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u63 Z2420 63),Z7049,(R u63 Z2420 63),(R u63 Z2420 63)⟩,Z3882⟩,⟨⟨Z515,Z5197,Z515,Z515⟩,⟨(R u80 Z1640 80),(R (R (R Z5864 u115 115) u117 117) u124 124),(R u80 Z1640 80),(R u80 Z1640 80)⟩,(R Z2902 u64 64),(R Z4258 u93 93)⟩,⟨⟨(R u80 Z804 80),(R (R Z5323 u27 27) u117 117),(R u80 Z804 80),(R u80 Z804 80)⟩,⟨Z1931,Z6248,Z1931,Z1931⟩,Z3355,(R Z4461 u124 124)⟩⟩,⟨⟨⟨Z88,(R Z4796 u120 120),Z88,Z88⟩,⟨Z1105,(R (R Z5479 u27 27) u124 124),Z1105,Z1105⟩,⟨Z2242,Z6740,Z2242,Z2242⟩,Z3735⟩,⟨⟨(R u80 (R u71 Z368 71) 80),Z4941,(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨Z1385,(R Z5736 u124 124),Z1385,Z1385⟩,⟨(R u80 Z2498 80),Z7204,(R u80 Z2498 80),(R u80 Z2498 80)⟩,(R Z3996 u93 93)⟩,⟨⟨(R u28 Z560 28),(R (R Z5220 u27 27) u124 124),(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R u36 Z1714 36),Z5984,(R u36 Z1714 36),(R u36 Z1714 36)⟩,(R u121 Z2960 121),(R (R Z4314 u27 27) u93 93)⟩,⟨⟨(R u65 Z854 65),(R Z5349 u120 120),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1975,Z6384,Z1975,Z1975⟩,Z3443,Z4594⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4828,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1146 7),(R (R Z5517 u93 93) u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u36 Z2259 36),Z6859,(R u36 Z2259 36),(R u36 Z2259 36)⟩,Z3806⟩,⟨⟨Z440,(R (R Z4962 u27 27) u117 117),Z440,Z440⟩,⟨Z1461,(R (R Z5783 u117 117) u120 120),Z1461,Z1461⟩,⟨(R Z2638 u52 52),Z7392,(R Z2638 u52 52),(R Z2638 u52 52)⟩,(R Z4044 u124 124)⟩,⟨⟨Z615,(R Z5265 u120 120),Z615,Z615⟩,⟨(R (R (R Z1814 u100 100) u103 103) u115 115),Z6073,(R (R (R Z1814 u100 100) u103 103) u115 115),(R (R (R Z1814 u100 100) u103 103) u115 115)⟩,(R u28 Z3081 28),(R (R Z4350 u27 27) u115 115)⟩,⟨⟨Z907,(R Z5388 u124 124),Z907,Z907⟩,⟨Z2044,Z6468,Z2044,Z2044⟩,Z3521,(R (R Z4644 u109 109) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4662 u120 120),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z938 u20 20) u27 27),(R (R Z5395 u109 109) u124 124),(R (R Z938 u20 20) u27 27),(R (R Z938 u20 20) u27 27)⟩,⟨(R (R Z2078 u100 100) u103 103),(R Z6492 u119 119),(R (R Z2078 u100 100) u103 103),(R (R Z2078 u100 100) u103 103)⟩,Z3546⟩,⟨⟨Z247,(R Z4835 u120 120),Z247,Z247⟩,⟨(R u71 Z1163 71),(R (R (R Z5562 u93 93) u109 109) u117 117),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2272,Z6878,Z2272,Z2272⟩,Z3828⟩,⟨⟨Z458,Z4980,Z458,Z458⟩,⟨(R Z1472 u61 61),(R (R Z5793 u109 109) u120 120),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨Z2735,Z7615,Z2735,Z2735⟩,Z4082⟩,⟨⟨Z625,(R Z5274 u120 120),Z625,Z625⟩,⟨(R u36 Z1823 36),Z6092,(R u36 Z1823 36),(R u36 Z1823 36)⟩,(R u126 Z3198 126),(R (R Z4358 u27 27) u120 120)⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4724 u120 120) u124 124),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u116 (R u84 Z1012 84) 116),(R (R (R Z5427 u27 27) u93 93) u117 117),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨Z2166,(R Z6600 u119 119),Z2166,Z2166⟩,Z3611⟩,⟨⟨Z298,(R (R Z4879 u109 109) u117 117),Z298,Z298⟩,⟨(R u84 Z1219 84),(R Z5612 u115 115),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u126 Z2393 126),Z6903,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3866⟩,⟨⟨Z485,(R Z5037 u115 115),Z485,Z485⟩,⟨(R Z1574 u27 27),(R (R (R Z5830 u109 109) u115 115) u124 124),(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨(R u63 Z2830 63),Z7823,(R u63 Z2830 63),(R u63 Z2830 63)⟩,Z4214⟩,⟨⟨(R u7 Z720 7),(R (R Z5307 u117 117) u120 120),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1894,Z6200,Z1894,Z1894⟩,Z3323,(R (R Z4414 u93 93) u124 124)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4780 u117 117),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1077,(R (R Z5459 u27 27) u115 115),Z1077,Z1077⟩,⟨Z2220,Z6680,Z2220,Z2220⟩,Z3675⟩,⟨⟨(R u7 Z338 7),Z4927,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u28 Z1291 28),(R (R Z5645 u115 115) u124 124),(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨(R (R (R Z2452 u79 79) u103 103) u127 127),(R Z7106 u119 119),(R (R (R Z2452 u79 79) u103 103) u127 127),(R (R (R Z2452 u79 79) u103 103) u127 127)⟩,(R Z3914 u27 27)⟩,⟨⟨Z529,(R Z5204 u117 117),Z529,Z529⟩,⟨(R u1 Z1672 1),Z5902,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u57 Z2940 57),Z4276⟩,⟨⟨(R u80 (R Z809 u79 79) 80),(R Z5333 u93 93),(R u80 (R Z809 u79 79) 80),(R u80 (R Z809 u79 79) 80)⟩,⟨Z1951,Z6272,Z1951,Z1951⟩,Z3382,(R Z4540 u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4803 u27 27),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1126 u94 94),(R (R (R Z5486 u27 27) u109 109) u124 124),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2248,Z6759,Z2248,Z2248⟩,Z3758⟩,⟨⟨(R u1 Z392 1),(R Z4948 u117 117),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1392 u92 92),Z5754,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u121 (R u114 Z2542 114) 121),Z7241,(R u121 (R u114 Z2542 114) 121),(R u121 (R u114 Z2542 114) 121)⟩,Z4016⟩,⟨⟨(R u80 Z577 80),(R (R Z5230 u93 93) u115 115),(R u80 Z577 80),(R u80 Z577 80)⟩,⟨(R u114 Z1746 114),Z6012,(R u114 Z1746 114),(R u114 Z1746 114)⟩,(R u62 (R u57 Z2966 57) 62),(R Z4320 u27 27)⟩,⟨⟨(R (R Z890 u20 20) u50 50),(R Z5371 u124 124),(R (R Z890 u20 20) u50 50),(R (R Z890 u20 20) u50 50)⟩,⟨(R u7 Z1987 7),Z6416,(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3456,(R Z4610 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4668 u124 124),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z943 u27 27),(R Z5401 u124 124),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨(R u57 Z2089 57),Z6512,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3564⟩,⟨⟨Z267,(R Z4856 u120 120),Z267,Z267⟩,⟨(R Z1177 u119 119),(R (R (R Z5577 u93 93) u115 115) u117 117),(R Z1177 u119 119),(R Z1177 u119 119)⟩,⟨(R (R Z2292 u100 100) u124 124),Z6887,(R (R Z2292 u100 100) u124 124),(R (R Z2292 u100 100) u124 124)⟩,Z3833⟩,⟨⟨Z469,(R Z4987 u117 117),Z469,Z469⟩,⟨(R u62 Z1510 62),(R Z5800 u124 124),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2772,Z7674,Z2772,Z2772⟩,Z4096⟩,⟨⟨Z652,(R Z5280 u115 115),Z652,Z652⟩,⟨(R u36 Z1831 36),Z6120,(R u36 Z1831 36),(R u36 Z1831 36)⟩,(R u63 Z3229 63),(R (R Z4363 u27 27) u124 124)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4738,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1025,(R Z5433 u27 27),Z1025,Z1025⟩,⟨(R Z2185 u122 122),Z6620,(R Z2185 u122 122),(R Z2185 u122 122)⟩,Z3645⟩,⟨⟨(R u7 Z314 7),(R Z4886 u120 120),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R Z1232 u120 120),(R Z5617 u109 109),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨Z2402,Z6920,Z2402,Z2402⟩,Z3875⟩,⟨⟨Z489,(R (R Z5047 u115 115) u117 117),Z489,Z489⟩,⟨(R (R (R Z1603 u79 79) u93 93) u127 127),(R (R Z5843 u115 115) u117 117),(R (R (R Z1603 u79 79) u93 93) u127 127),(R (R (R Z1603 u79 79) u93 93) u127 127)⟩,⟨(R u63 Z2840 63),Z7843,(R u63 Z2840 63),(R u63 Z2840 63)⟩,(R Z4240 u117 117)⟩,⟨⟨(R u80 Z795 80),(R Z5314 u27 27),(R u80 Z795 80),(R u80 Z795 80)⟩,⟨(R (R (R Z1921 u103 103) u109 109) u117 117),Z6216,(R (R (R Z1921 u103 103) u109 109) u117 117),(R (R (R Z1921 u103 103) u109 109) u117 117)⟩,Z3333,Z4434⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4785 u93 93),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1082,(R Z5466 u27 27),Z1082,Z1082⟩,⟨Z2233,(R Z6700 u119 119),Z2233,Z2233⟩,Z3710⟩,⟨⟨(R u71 Z361 71),(R Z4932 u115 115),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1313,(R Z5713 u117 117),Z1313,Z1313⟩,⟨(R (R Z2475 u46 46) u64 64),Z7147,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3982⟩,⟨⟨(R Z545 u79 79),(R Z5209 u27 27),(R Z545 u79 79),(R Z545 u79 79)⟩,⟨(R u65 Z1692 65),Z5942,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R (R u57 Z2948 57) u61 61),(R Z4284 u109 109)⟩,⟨⟨(R u1 Z823 1),(R (R Z5338 u93 93) u124 124),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1963,(R Z6292 u119 119),Z1963,Z1963⟩,Z3388,Z4562⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z4808 u27 27) u115 115),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u7 Z1132 7),(R (R Z5492 u27 27) u124 124),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2252,Z6794,Z2252,Z2252⟩,Z3763⟩,⟨⟨(R u65 Z415 65),(R Z4953 u27 27),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u28 Z1410 28),(R Z5769 u115 115),(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨(R (R u114 Z2611 114) u122 122),Z7287,(R (R u114 Z2611 114) u122 122),(R (R u114 Z2611 114) u122 122)⟩,Z4024⟩,⟨⟨(R u80 Z585 80),Z5236,(R u80 Z585 80),(R u80 Z585 80)⟩,⟨(R u114 Z1758 114),Z6036,(R u114 Z1758 114),(R u114 Z1758 114)⟩,(R u57 Z3020 57),(R Z4332 u27 27)⟩,⟨⟨(R u114 Z899 114),(R Z5378 u117 117),(R u114 Z899 114),(R u114 Z899 114)⟩,⟨(R u7 Z1995 7),Z6432,(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3500,(R Z4624 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4700 u115 115) u120 120),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u84 Z997 84),(R (R Z5412 u117 117) u120 120),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u121 Z2117 121),(R Z6532 u119 119),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3585⟩,⟨⟨Z289,(R Z4864 u117 117),Z289,Z289⟩,⟨Z1198,Z5598,Z1198,Z1198⟩,⟨Z2313,Z6892,Z2313,Z2313⟩,Z3854⟩,⟨⟨Z476,(R Z5010 u124 124),Z476,Z476⟩,⟨(R u62 Z1518 62),(R (R Z5812 u117 117) u124 124),(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨(R u62 Z2786 62),(R Z7729 u119 119),(R u62 Z2786 62),(R u62 Z2786 62)⟩,(R Z4116 u124 124)⟩,⟨⟨(R u80 Z679 80),(R (R Z5289 u109 109) u120 120),(R u80 Z679 80),(R u80 Z679 80)⟩,⟨(R (R u36 Z1842 36) u52 52),Z6148,(R (R u36 Z1842 36) u52 52),(R (R u36 Z1842 36) u52 52)⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R Z4392 u93 93) u109 109)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4749 u124 124),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1046,(R (R Z5438 u27 27) u115 115),Z1046,Z1046⟩,⟨Z2189,Z6640,Z2189,Z2189⟩,Z3656⟩,⟨⟨(R u71 Z319 71),(R (R Z4898 u117 117) u120 120),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u57 Z1254 57),(R Z5622 u120 120),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u63 Z2413 63),Z7031,(R u63 Z2413 63),(R u63 Z2413 63)⟩,Z3879⟩,⟨⟨Z493,(R Z5193 u27 27),Z493,Z493⟩,⟨(R u28 Z1611 28),(R (R Z5848 u117 117) u124 124),(R u28 Z1611 28),(R u28 Z1611 28)⟩,Z2888,(R Z4254 u27 27)⟩,⟨⟨(R u80 Z800 80),(R (R Z5319 u27 27) u109 109),(R u80 Z800 80),(R u80 Z800 80)⟩,⟨Z1925,Z6240,Z1925,Z1925⟩,Z3351,Z4443⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4792,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1101,(R (R Z5471 u27 27) u124 124),Z1101,Z1101⟩,⟨Z2239,Z6719,Z2239,Z2239⟩,Z3719⟩,⟨⟨(R u80 (R u71 Z365 71) 80),(R Z4937 u27 27),(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨(R (R (R Z1340 u92 92) u94 94) u122 122),(R Z5725 u109 109),(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R (R Z1340 u92 92) u94 94) u122 122)⟩,⟨(R u80 Z2487 80),(R Z7169 u119 119),(R u80 Z2487 80),(R u80 Z2487 80)⟩,(R Z3990 u27 27)⟩,⟨⟨(R u28 Z554 28),(R (R Z5217 u27 27) u115 115),(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R u65 Z1703 65),Z5964,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u121 Z2957 121),(R Z4306 u124 124)⟩,⟨⟨(R u1 Z830 1),Z5345,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1972,Z6368,Z1972,Z1972⟩,Z3425,(R Z4582 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4822 u93 93) u117 117),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1141 7),(R (R (R Z5503 u27 27) u117 117) u120 120),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u36 Z2256 36),(R Z6855 u119 119),(R u36 Z2256 36),(R u36 Z2256 36)⟩,Z3801⟩,⟨⟨(R u65 Z424 65),(R (R Z4958 u27 27) u109 109),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1450,(R (R Z5779 u115 115) u117 117),Z1450,Z1450⟩,⟨Z2632,Z7366,Z2632,Z2632⟩,(R Z4038 u120 120)⟩,⟨⟨Z602,Z5258,Z602,Z602⟩,⟨(R u36 Z1773 36),Z6056,(R u36 Z1773 36),(R u36 Z1773 36)⟩,(R u57 Z3032 57),(R (R Z4340 u27 27) u109 109)⟩,⟨⟨(R u84 Z904 84),(R Z5385 u115 115),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u36 Z2036 36),Z6452,(R u36 Z2036 36),(R u36 Z2036 36)⟩,Z3506,(R (R Z4633 u109 109) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4704 u115 115) u124 124),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u116 (R u84 Z1003 84) 116),(R (R Z5420 u27 27) u93 93),(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨Z2136,Z6584,Z2136,Z2136⟩,Z3594⟩,⟨⟨Z294,(R Z4871 u115 115),Z294,Z294⟩,⟨Z1206,(R Z5605 u120 120),Z1206,Z1206⟩,⟨(R (R Z2320 u46 46) u61 61),Z6896,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3861⟩,⟨⟨Z481,Z5022,Z481,Z481⟩,⟨(R u63 Z1557 63),(R (R Z5820 u109 109) u120 120),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R u126 (R u114 Z2816 114) 126),(R Z7793 u119 119),(R u126 (R u114 Z2816 114) 126),(R u126 (R u114 Z2816 114) 126)⟩,(R Z4194 u27 27)⟩,⟨⟨(R u80 Z689 80),(R Z5296 u124 124),(R u80 Z689 80),(R u80 Z689 80)⟩,⟨Z1879,Z6180,Z1879,Z1879⟩,Z3318,(R (R Z4406 u93 93) u117 117)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4774,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z1073 u93 93) u117 117),(R Z5454 u27 27),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨Z2204,Z6656,Z2204,Z2204⟩,Z3666⟩,⟨⟨(R (R (R u71 Z333 71) u79 79) u103 103),(R Z4922 u27 27),(R (R (R u71 Z333 71) u79 79) u103 103),(R (R (R u71 Z333 71) u79 79) u103 103)⟩,⟨(R u121 Z1276 121),(R (R Z5630 u109 109) u124 124),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2423,Z7050,Z2423,Z2423⟩,Z3883⟩,⟨⟨(R Z517 u27 27),Z5198,(R Z517 u27 27),(R Z517 u27 27)⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z5866 u115 115) u120 120) u124 124),(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,(R (R Z2904 u52 52) u64 64),(R Z4260 u93 93)⟩,⟨⟨(R u80 (R Z805 u79 79) 80),(R (R Z5324 u27 27) u120 120),(R u80 (R Z805 u79 79) 80),(R u80 (R Z805 u79 79) 80)⟩,⟨Z1937,Z6252,Z1937,Z1937⟩,Z3357,(R Z4463 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4797 u124 124),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1108,(R (R Z5481 u27 27) u109 109),Z1108,Z1108⟩,⟨Z2243,Z6741,Z2243,Z2243⟩,Z3738⟩,⟨⟨(R u80 (R u71 Z369 71) 80),Z4942,(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨(R Z1388 u92 92),(R (R Z5745 u115 115) u124 124),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R Z2501 u128 128),Z7220,(R Z2501 u128 128),(R Z2501 u128 128)⟩,Z4000⟩,⟨⟨Z561,(R Z5222 u93 93),Z561,Z561⟩,⟨(R u36 Z1723 36),Z5988,(R u36 Z1723 36),(R u36 Z1723 36)⟩,(R u121 Z2961 121),(R (R Z4316 u27 27) u93 93)⟩,⟨⟨(R u65 Z856 65),(R Z5350 u124 124),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1976,Z6392,Z1976,Z1976⟩,Z3445,Z4596⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4829,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1148 7),(R (R Z5519 u93 93) u124 124),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u36 Z2260 36),Z6864,(R u36 Z2260 36),(R u36 Z2260 36)⟩,Z3821⟩,⟨⟨Z450,(R (R Z4963 u27 27) u120 120),Z450,Z450⟩,⟨Z1464,(R (R Z5784 u117 117) u124 124),Z1464,Z1464⟩,⟨Z2722,(R Z7538 u119 119),Z2722,Z2722⟩,Z4058⟩,⟨⟨Z620,(R Z5266 u124 124),Z620,Z620⟩,⟨(R (R (R Z1816 u100 100) u103 103) u115 115),Z6076,(R (R (R Z1816 u100 100) u103 103) u115 115),(R (R (R Z1816 u100 100) u103 103) u115 115)⟩,(R (R Z3092 u52 52) u64 64),(R (R Z4351 u27 27) u115 115)⟩,⟨⟨(R u114 Z908 114),(R Z5390 u109 109),(R u114 Z908 114),(R u114 Z908 114)⟩,⟨(R u36 Z2047 36),Z6472,(R u36 Z2047 36),(R u36 Z2047 36)⟩,Z3522,(R Z4653 u115 115)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4665 u124 124),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z940 u20 20),(R Z5398 u115 115),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R (R (R Z2079 u100 100) u103 103) u120 120),Z6500,(R (R (R Z2079 u100 100) u103 103) u120 120),(R (R (R Z2079 u100 100) u103 103) u120 120)⟩,Z3547⟩,⟨⟨Z259,(R Z4836 u124 124),Z259,Z259⟩,⟨(R u71 Z1167 71),(R (R (R Z5563 u93 93) u109 109) u120 120),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2275,(R Z6880 u119 119),Z2275,Z2275⟩,Z3829⟩,⟨⟨Z459,Z4981,Z459,Z459⟩,⟨(R u62 Z1504 62),(R (R Z5794 u109 109) u124 124),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R Z2740 u61 61),Z7627,(R Z2740 u61 61),(R Z2740 u61 61)⟩,Z4084⟩,⟨⟨(R (R (R Z649 u79 79) u93 93) u109 109),(R Z5275 u124 124),(R (R (R Z649 u79 79) u93 93) u109 109),(R (R (R Z649 u79 79) u93 93) u109 109)⟩,⟨(R u36 Z1825 36),(R Z6100 u119 119),(R u36 Z1825 36),(R u36 Z1825 36)⟩,(R u126 Z3207 126),(R (R Z4359 u27 27) u120 120)⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4734,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u116 (R u84 Z1015 84) 116),(R (R (R Z5428 u27 27) u93 93) u120 120),(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨Z2177,Z6604,Z2177,Z2177⟩,Z3613⟩,⟨⟨(R u7 Z302 7),(R (R Z4881 u109 109) u124 124),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u84 Z1220 84),(R Z5613 u117 117),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u126 Z2394 126),Z6905,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3868⟩,⟨⟨Z486,(R Z5038 u117 117),Z486,Z486⟩,⟨Z1584,(R (R (R Z5832 u109 109) u117 117) u120 120),Z1584,Z1584⟩,⟨(R u63 Z2833 63),Z7827,(R u63 Z2833 63),(R u63 Z2833 63)⟩,Z4218⟩,⟨⟨(R u7 Z722 7),(R (R Z5308 u117 117) u124 124),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1895,Z6204,Z1895,Z1895⟩,Z3324,(R (R Z4416 u93 93) u124 124)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4781 u120 120),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1078,(R (R Z5460 u27 27) u117 117),Z1078,Z1078⟩,⟨Z2222,(R Z6685 u119 119),Z2222,Z2222⟩,Z3677⟩,⟨⟨(R u7 Z340 7),Z4928,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u28 Z1299 28),(R (R Z5647 u117 117) u120 120),(R u28 Z1299 28),(R u28 Z1299 28)⟩,⟨(R (R (R (R Z2453 u79 79) u103 103) u109 109) u127 127),Z7114,(R (R (R (R Z2453 u79 79) u103 103) u109 109) u127 127),(R (R (R (R Z2453 u79 79) u103 103) u109 109) u127 127)⟩,Z3947⟩,⟨⟨Z535,(R Z5205 u120 120),Z535,Z535⟩,⟨(R u1 Z1677 1),Z5910,(R u1 Z1677 1),(R u1 Z1677 1)⟩,(R u57 Z2941 57),Z4278⟩,⟨⟨Z811,(R (R Z5335 u93 93) u115 115),Z811,Z811⟩,⟨Z1954,Z6276,Z1954,Z1954⟩,Z3384,(R Z4544 u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4804 u27 27),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1127 u94 94),(R (R Z5489 u27 27) u115 115),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2249,Z6760,Z2249,Z2249⟩,Z3759⟩,⟨⟨(R u1 Z398 1),(R Z4949 u120 120),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1393,(R Z5757 u117 117),Z1393,Z1393⟩,⟨(R u116 (R u114 Z2589 114) 116),(R Z7264 u119 119),(R u116 (R u114 Z2589 114) 116),(R u116 (R u114 Z2589 114) 116)⟩,(R Z4018 u109 109)⟩,⟨⟨(R u80 Z579 80),(R (R Z5231 u93 93) u117 117),(R u80 Z579 80),(R u80 Z579 80)⟩,⟨(R u114 Z1755 114),Z6020,(R u114 Z1755 114),(R u114 Z1755 114)⟩,(R u62 (R u57 Z2971 57) 62),(R Z4328 u27 27)⟩,⟨⟨(R u84 Z891 84),Z5373,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u7 Z1990 7),Z6420,(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3458,(R Z4614 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4695 u115 115) u117 117),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u84 Z945 84),(R (R Z5408 u115 115) u117 117),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u57 Z2093 57),Z6516,(R u57 Z2093 57),(R u57 Z2093 57)⟩,Z3570⟩,⟨⟨Z268,(R Z4857 u124 124),Z268,Z268⟩,⟨Z1182,(R (R (R Z5578 u93 93) u115 115) u120 120),Z1182,Z1182⟩,⟨(R (R Z2293 u100 100) u124 124),Z6888,(R (R Z2293 u100 100) u124 124),(R (R Z2293 u100 100) u124 124)⟩,Z3835⟩,⟨⟨Z470,(R Z4988 u120 120),Z470,Z470⟩,⟨(R u62 Z1513 62),(R (R Z5807 u115 115) u117 117),(R u62 Z1513 62),(R u62 Z1513 62)⟩,⟨(R u62 Z2774 62),(R Z7681 u119 119),(R u62 Z2774 62),(R u62 Z2774 62)⟩,(R Z4103 u115 115)⟩,⟨⟨(R (R Z675 u16 16) u46 46),(R Z5283 u124 124),(R (R Z675 u16 16) u46 46),(R (R Z675 u16 16) u46 46)⟩,⟨(R u36 Z1833 36),Z6124,(R u36 Z1833 36),(R u36 Z1833 36)⟩,(R u63 Z3230 63),(R (R Z4364 u27 27) u124 124)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4742,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1027,(R Z5434 u27 27),Z1027,Z1027⟩,⟨(R Z2186 u122 122),(R Z6628 u119 119),(R Z2186 u122 122),(R Z2186 u122 122)⟩,Z3649⟩,⟨⟨(R u7 Z315 7),(R Z4887 u124 124),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1235,Z5618,Z1235,Z1235⟩,⟨(R u63 Z2404 63),Z6928,(R u63 Z2404 63),(R u63 Z2404 63)⟩,Z3876⟩,⟨⟨Z490,(R (R Z5048 u115 115) u120 120),Z490,Z490⟩,⟨(R (R (R Z1605 u79 79) u93 93) u127 127),(R (R Z5844 u115 115) u120 120),(R (R (R Z1605 u79 79) u93 93) u127 127),(R (R (R Z1605 u79 79) u93 93) u127 127)⟩,Z2848,(R Z4244 u120 120)⟩,⟨⟨(R u80 Z796 80),(R Z5316 u27 27),(R u80 Z796 80),(R u80 Z796 80)⟩,⟨(R (R Z1922 u109 109) u117 117),Z6220,(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,Z3335,Z4436⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4788,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1088,(R (R Z5468 u27 27) u115 115),Z1088,Z1088⟩,⟨Z2236,(R Z6708 u119 119),Z2236,Z2236⟩,Z3712⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R Z4933 u117 117),(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨(R (R (R Z1336 u92 92) u94 94) u122 122),(R Z5715 u124 124),(R (R (R Z1336 u92 92) u94 94) u122 122),(R (R (R Z1336 u92 92) u94 94) u122 122)⟩,⟨(R (R (R Z2477 u16 16) u46 46) u64 64),Z7153,(R (R (R Z2477 u16 16) u46 46) u64 64),(R (R (R Z2477 u16 16) u46 46) u64 64)⟩,Z3984⟩,⟨⟨Z546,(R Z5211 u27 27),Z546,Z546⟩,⟨(R u65 Z1698 65),(R Z5950 u119 119),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u121 Z2954 121),Z4286⟩,⟨⟨(R u1 Z825 1),Z5341,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1965,Z6352,Z1965,Z1965⟩,Z3390,(R Z4571 u115 115)⟩⟩,⟨⟨⟨(R u84 Z181 84),(R (R Z4809 u27 27) u117 117),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u7 Z1135 7),(R (R (R Z5499 u27 27) u115 115) u117 117),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u36 Z2253 36),Z6795,(R u36 Z2253 36),(R u36 Z2253 36)⟩,Z3784⟩,⟨⟨(R u65 Z418 65),(R Z4955 u27 27),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u28 Z1413 28),(R Z5770 u117 117),(R u28 Z1413 28),(R u28 Z1413 28)⟩,⟨Z2629,Z7337,Z2629,Z2629⟩,(R Z4030 u115 115)⟩,⟨⟨(R u80 Z590 80),(R Z5243 u117 117),(R u80 Z590 80),(R u80 Z590 80)⟩,⟨(R Z1760 u100 100),Z6040,(R Z1760 u100 100),(R Z1760 u100 100)⟩,(R u57 Z3021 57),(R Z4334 u27 27)⟩,⟨⟨(R u84 Z901 84),(R Z5379 u120 120),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u7 Z1996 7),Z6436,(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3501,(R (R Z4630 u109 109) u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4701 u115 115) u124 124),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u84 Z999 84),(R (R Z5413 u117 117) u124 124),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u121 Z2119 121),Z6572,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3586⟩,⟨⟨Z290,(R Z4865 u120 120),Z290,Z290⟩,⟨(R Z1203 u20 20),Z5599,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6893,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3858⟩,⟨⟨Z478,Z5014,Z478,Z478⟩,⟨(R u62 Z1519 62),(R (R Z5814 u120 120) u124 124),(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨(R u62 Z2787 62),(R Z7775 u119 119),(R u62 Z2787 62),(R u62 Z2787 62)⟩,Z4189⟩,⟨⟨(R u80 Z680 80),(R (R Z5290 u109 109) u124 124),(R u80 Z680 80),(R u80 Z680 80)⟩,⟨(R (R u36 Z1844 36) u52 52),Z6160,(R (R u36 Z1844 36) u52 52),(R (R u36 Z1844 36) u52 52)⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z4394 u93 93)⟩⟩,⟨⟨⟨Z35,Z4768,Z35,Z35⟩,⟨Z1047,(R (R Z5439 u27 27) u117 117),Z1047,Z1047⟩,⟨Z2194,Z6644,Z2194,Z2194⟩,Z3661⟩,⟨⟨(R u71 Z321 71),(R (R Z4899 u117 117) u124 124),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u121 Z1265 121),(R Z5623 u124 124),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u63 Z2417 63),Z7046,(R u63 Z2417 63),(R u63 Z2417 63)⟩,Z3880⟩,⟨⟨Z500,(R Z5194 u93 93),Z500,Z500⟩,⟨(R u28 Z1617 28),(R (R Z5850 u120 120) u124 124),(R u28 Z1617 28),(R u28 Z1617 28)⟩,(R (R Z2899 u52 52) u64 64),(R Z4255 u27 27)⟩,⟨⟨(R u80 Z802 80),(R Z5320 u27 27),(R u80 Z802 80),(R u80 Z802 80)⟩,⟨Z1927,Z6244,Z1927,Z1927⟩,Z3352,(R Z4451 u115 115)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4794 u115 115),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1102,(R Z5474 u27 27),Z1102,Z1102⟩,⟨Z2240,Z6720,Z2240,Z2240⟩,Z3722⟩,⟨⟨(R u71 Z366 71),(R Z4938 u93 93),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1378,(R (R Z5730 u109 109) u124 124),Z1378,Z1378⟩,⟨(R u80 Z2489 80),Z7176,(R u80 Z2489 80),(R u80 Z2489 80)⟩,(R Z3991 u27 27)⟩,⟨⟨Z555,(R (R Z5218 u27 27) u117 117),Z555,Z555⟩,⟨Z1706,Z5968,Z1706,Z1706⟩,(R u121 Z2958 121),(R Z4308 u124 124)⟩,⟨⟨(R u65 Z843 65),(R Z5347 u115 115),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1973,Z6376,Z1973,Z1973⟩,Z3427,(R Z4584 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4824 u93 93) u124 124),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1143 7),(R (R (R Z5504 u27 27) u117 117) u124 124),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u36 Z2257 36),Z6856,(R u36 Z2257 36),(R u36 Z2257 36)⟩,Z3803⟩,⟨⟨(R u65 Z427 65),(R Z4959 u27 27),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1455,(R (R Z5780 u115 115) u120 120),Z1455,Z1455⟩,⟨(R Z2634 u52 52),Z7384,(R Z2634 u52 52),(R Z2634 u52 52)⟩,(R Z4040 u120 120)⟩,⟨⟨Z606,Z5261,Z606,Z606⟩,⟨Z1791,Z6060,Z1791,Z1791⟩,(R u121 Z3060 121),(R Z4342 u27 27)⟩,⟨⟨(R u114 (R u84 Z905 84) 114),(R Z5386 u117 117),(R u114 (R u84 Z905 84) 114),(R u114 (R u84 Z905 84) 114)⟩,⟨(R u36 Z2041 36),Z6460,(R u36 Z2041 36),(R u36 Z2041 36)⟩,Z3517,(R (R Z4636 u109 109) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4709 u117 117) u120 120),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u116 (R u84 Z1006 84) 116),(R (R Z5421 u27 27) u93 93),(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨(R Z2157 u46 46),Z6588,(R Z2157 u46 46),(R Z2157 u46 46)⟩,Z3595⟩,⟨⟨Z295,(R Z4872 u117 117),Z295,Z295⟩,⟨(R Z1207 u20 20),(R Z5606 u124 124),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u126 Z2386 126),Z6897,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3862⟩,⟨⟨Z482,(R Z5026 u120 120),Z482,Z482⟩,⟨(R u63 Z1562 63),(R (R Z5821 u109 109) u124 124),(R u63 Z1562 63),(R u63 Z1562 63)⟩,⟨(R u126 Z2818 126),Z7798,(R u126 Z2818 126),(R u126 Z2818 126)⟩,(R Z4195 u27 27)⟩,⟨⟨(R Z703 u94 94),(R (R Z5303 u115 115) u117 117),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1885,Z6184,Z1885,Z1885⟩,Z3319,(R (R Z4408 u93 93) u117 117)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4775,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z1074 u93 93) u117 117),(R Z5455 u27 27),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨Z2207,Z6660,Z2207,Z2207⟩,Z3668⟩,⟨⟨Z334,(R Z4923 u93 93),Z334,Z334⟩,⟨(R u121 Z1277 121),(R Z5633 u115 115),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R (R Z2449 u79 79) u103 103) u109 109),Z7064,(R (R (R Z2449 u79 79) u103 103) u109 109),(R (R (R Z2449 u79 79) u103 103) u109 109)⟩,Z3884⟩,⟨⟨(R Z518 u27 27),(R Z5200 u109 109),(R Z518 u27 27),(R Z518 u27 27)⟩,⟨Z1659,(R (R (R Z5869 u117 117) u120 120) u124 124),Z1659,Z1659⟩,(R u57 Z2933 57),Z4264⟩,⟨⟨(R u80 (R Z806 u79 79) 80),(R (R Z5325 u27 27) u124 124),(R u80 (R Z806 u79 79) 80),(R u80 (R Z806 u79 79) 80)⟩,⟨(R Z1948 u46 46),Z6260,(R Z1948 u46 46),(R Z1948 u46 46)⟩,Z3372,(R Z4464 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4799 u27 27) u93 93),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1114,(R (R (R Z5483 u27 27) u109 109) u115 115),Z1114,Z1114⟩,⟨(R u36 Z2244 36),Z6743,(R u36 Z2244 36),(R u36 Z2244 36)⟩,Z3739⟩,⟨⟨(R u71 Z370 71),(R Z4944 u109 109),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z1389 u92 92),(R (R Z5747 u117 117) u120 120),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2507,Z7227,Z2507,Z2507⟩,Z4010⟩,⟨⟨(R u28 Z562 28),(R Z5224 u93 93),(R u28 Z562 28),(R u28 Z562 28)⟩,⟨(R u36 Z1727 36),Z5996,(R u36 Z1727 36),(R u36 Z1727 36)⟩,(R u121 Z2962 121),(R Z4317 u27 27)⟩,⟨⟨Z859,Z5366,Z859,Z859⟩,⟨(R u7 Z1981 7),(R Z6400 u119 119),(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3446,(R Z4601 u115 115)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4831,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1149 7),(R Z5544 u93 93),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2261,Z6865,Z2261,Z2261⟩,Z3823⟩,⟨⟨Z452,(R Z4966 u93 93),Z452,Z452⟩,⟨(R Z1469 u61 61),(R (R Z5786 u120 120) u124 124),(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨Z2723,(R Z7551 u119 119),Z2723,Z2723⟩,Z4060⟩,⟨⟨Z621,Z5268,Z621,Z621⟩,⟨(R u36 Z1819 36),Z6080,(R u36 Z1819 36),(R u36 Z1819 36)⟩,(R u62 Z3192 62),(R (R Z4352 u27 27) u115 115)⟩,⟨⟨(R u114 Z909 114),(R (R Z5392 u109 109) u115 115),(R u114 Z909 114),(R u114 Z909 114)⟩,⟨(R u36 Z2049 36),Z6476,(R u36 Z2049 36),(R u36 Z2049 36)⟩,Z3531,(R Z4654 u115 115)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23754 ok23754)
