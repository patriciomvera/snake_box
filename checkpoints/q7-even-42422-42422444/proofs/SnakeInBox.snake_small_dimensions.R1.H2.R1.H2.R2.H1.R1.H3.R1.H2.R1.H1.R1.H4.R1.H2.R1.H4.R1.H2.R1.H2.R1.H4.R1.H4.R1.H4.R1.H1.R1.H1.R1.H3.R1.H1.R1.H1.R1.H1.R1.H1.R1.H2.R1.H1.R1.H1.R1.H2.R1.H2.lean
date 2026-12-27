import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s29649 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 14227947604) (lf 57349) (lf 57349)) (node (lf 11208532105) (lf 1035940071326974006) (lf 11208532105) (lf 11208532105)) (node (lf 5369339916) (lf 1130512368053829652) (lf 5369339916) (lf 5369339916)) (node (lf 1040503) (lf 8191327236412815376420) (lf 1040503) (lf 1040503))) (node (node (lf 81000833945388945089052676) (lf 9371810766343270563868) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 16040452267) (lf 102262635315258) (lf 16040452267) (lf 16040452267)) (node (lf 8120967257) (lf 138000521297968) (lf 8120967257) (lf 8120967257)) (node (lf 3244321) (lf 8781623061066245931070) (lf 3244321) (lf 3244321))) (node (node (lf 10182836931262867980292) (lf 8265096202707324796972) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 34088820293674) (lf 8043735291414593568844) (lf 34088820293674) (lf 34088820293674)) (node (lf 15369789635) (lf 7969660049559096819724) (lf 15369789635) (lf 15369789635)) (lf 954857684640038923)) (node (node (lf 10625612834976808796176) (lf 8412670159695316156468) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 14295867593) (lf 1035951067651424352) (lf 14295867593) (lf 14295867593)) (node (lf 69826438324327) (lf 7305658332095684329492) (lf 69826438324327) (lf 69826438324327)) (lf 123156845821996))) (node (node (node (lf 1204359) (lf 15301689444) (lf 1204359) (lf 1204359)) (node (lf 58827831877675) (lf 1144034160575987766) (lf 58827831877675) (lf 58827831877675)) (node (lf 13893198023) (lf 1130534358420930582) (lf 13893198023) (lf 13893198023)) (node (lf 16779215084) (lf 7305703380186586021930) (lf 16779215084) (lf 16779215084))) (node (node (lf 647179) (lf 8486529180390187106332) (lf 647179) (lf 647179)) (node (lf 12953460911) (lf 9371900858127027437632) (lf 12953460911) (lf 12953460911)) (node (lf 6308978762) (lf 138001997496390) (lf 6308978762) (lf 6308978762)) (node (lf 3211569) (lf 1071978764487688286) (lf 3211569) (lf 3211569))) (node (node (lf 10256632915856606773254) (lf 8855473077860397006892) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 69823350956063) (lf 1026932873280389196) (lf 69823350956063) (lf 69823350956063)) (node (lf 61029942616103) (lf 738667310071709708) (lf 61029942616103) (lf 61029942616103)) (lf 900825487650652224)) (node (node (lf 1008911880453062800) (lf 8486529193584326639668) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 6912811079) (lf 126451891126374) (lf 6912811079) (lf 6912811079)) (node (lf 1080995317645164718) (lf 891794097059708948) (lf 1080995317645164718) (lf 1080995317645164718)) (lf 12482723894))) (node (node (node (lf 11074084997) (lf 7084324429206577840156) (lf 11074084997) (lf 11074084997)) (node (lf 24741897609229) (lf 131949449314358) (lf 24741897609229) (lf 24741897609229)) (node (lf 101553901350691461164236816) (lf 1130507971080994852) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 3252619) (lf 972874283515314224) (lf 3252619) (lf 3252619))) (node (node (lf 1140957193) (lf 8486313016404165951532) (lf 1140957193) (lf 1140957193)) (node (lf 3959873587) (lf 1144019866924957760) (lf 3959873587) (lf 3959873587)) (node (lf 123710025195727) (lf 7305577260705321746440) (lf 123710025195727) (lf 123710025195727)) (lf 3244369)) (node (node (lf 119859250954386) (lf 98963160481844) (lf 119859250954386) (lf 119859250954386)) (node (lf 1581121) (lf 9371954912317672259668) (lf 1581121) (lf 1581121)) (node (lf 62129454243941) (lf 7969786150348663422988) (lf 62129454243941) (lf 62129454243941)) (lf 981901276059746388)) (node (node (lf 29140078338083) (lf 918836583665713206) (lf 29140078338083) (lf 29140078338083)) (node (lf 57729259986953) (lf 1130507969201946632) (lf 57729259986953) (lf 57729259986953)) (node (lf 16175169712) (lf 792716004769005590) (lf 16175169712) (lf 16175169712)) (lf 12483117114))) (node (node (node (lf 1630343) (lf 8486313007608072929308) (lf 1630343) (lf 1630343)) (node (lf 3288719403) (lf 9371900854828492554298) (lf 3288719403) (lf 3288719403)) (node (lf 5704925204) (lf 1130534359494672422) (lf 5704925204) (lf 5704925204)) (node (lf 3326221) (lf 118759604682840) (lf 3326221) (lf 3326221))) (node (node (lf 792721505079361672) (lf 837764096744439852) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 101716973625493) (lf 1008916275747618888) (lf 101716973625493) (lf 101716973625493)) (node (lf 53332689952801) (lf 891787499989942280) (lf 53332689952801) (lf 53332689952801)) (lf 3342703)) (node (node (lf 6375612447) (lf 8043681235024925491252) (lf 6375612447) (lf 6375612447)) (node (lf 5033746499) (lf 1008926171352268890) (lf 5033746499) (lf 5033746499)) (node (lf 58830449360938) (lf 6051207677487115059220) (lf 58830449360938) (lf 58830449360938)) (lf 109961632350236)) (node (node (lf 125906229502117) (lf 105560230330422) (lf 125906229502117) (lf 125906229502117)) (node (lf 99739700883462732043010058) (lf 1130496974353940492) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2056419) (lf 972878685319921696) (lf 2056419) (lf 2056419)) (lf 126457259802696)))) (node (node (node (node (lf 548869) (lf 123159932829786) (lf 548869) (lf 548869)) (node (lf 12416589989) (lf 1008922871206674486) (lf 12416589989) (lf 12416589989)) (node (lf 129756131049612) (lf 1130491477466808342) (lf 129756131049612) (lf 129756131049612)) (node (lf 17114783975) (lf 855785095410728998) (lf 17114783975) (lf 17114783975))) (node (node (lf 112711552868493) (lf 8486421093999130017820) (lf 112711552868493) (lf 112711552868493)) (node (lf 8781505959783715651750) (lf 8265042170506912530496) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 66526426865737) (lf 138002266783818) (lf 66526426865737) (lf 66526426865737)) (node (lf 3162407) (lf 972886377069412422) (lf 3162407) (lf 3162407))) (node (node (lf 117110136283283) (lf 954857687056285740) (lf 117110136283283) (lf 117110136283283)) (node (lf 105015911276715) (lf 8855392030659290234956) (lf 105015911276715) (lf 105015911276715)) (node (lf 1035953273856082082) (lf 6051207673089068548108) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 98959670804487)) (node (node (lf 10625756967207516209168) (lf 954862085102796852) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 15369576581) (lf 1144037459111116896) (lf 15369576581) (lf 15369576581)) (node (lf 110621361578709332567638062) (lf 7453250299084138692628) (lf 110621361578709332567638062) (lf 110621361578709332567638062)) (lf 139649520484396))) (node (node (node (lf 1597587) (lf 15435907174) (lf 1597587) (lf 1597587)) (node (lf 90068884532267569981440010) (lf 1035953265466703926) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 16040714439) (lf 1130500274231050272) (lf 16040714439) (lf 16040714439)) (node (lf 69826908110910) (lf 855777394668585002) (lf 69826908110910) (lf 69826908110910))) (node (node (lf 1187975) (lf 1035913683316555804) (lf 1187975) (lf 1187975)) (node (lf 11879686289) (lf 9371927879724791709760) (lf 11879686289) (lf 11879686289)) (node (lf 14698569931) (lf 138002265931850) (lf 14698569931) (lf 14698569931)) (lf 3326257)) (node (node (lf 10604437638) (lf 94566053920812) (lf 10604437638) (lf 10604437638)) (node (lf 106115691405471) (lf 112158239965260) (lf 106115691405471) (lf 106115691405471)) (node (lf 131407143526567) (lf 828753600296828940) (lf 131407143526567) (lf 131407143526567)) (lf 1144019866924613643)) (node (node (lf 2886000675) (lf 9371972909123995729972) (lf 2886000675) (lf 2886000675)) (node (lf 127007486173379) (lf 131949449314410) (lf 127007486173379) (lf 127007486173379)) (node (lf 62129856913489) (lf 6493992586751244533782) (lf 62129856913489) (lf 62129856913489)) (lf 14227767350))) (node (node (node (lf 1155205) (lf 8412490002516081475612) (lf 1155205) (lf 1155205)) (node (lf 24741830492172) (lf 8043645209526441345082) (lf 24741830492172) (lf 24741830492172)) (node (lf 745555) (lf 137999715991588) (lf 745555) (lf 745555)) (node (lf 3350935) (lf 104465953325118) (lf 3350935) (lf 3350935))) (node (node (lf 2214731785) (lf 864785690750533676) (lf 2214731785) (lf 2214731785)) (node (lf 12148170899) (lf 7822338331533634011208) (lf 12148170899) (lf 12148170899)) (node (lf 140202833862815) (lf 7453160220494521352200) (lf 140202833862815) (lf 140202833862815)) (lf 3162463)) (node (node (lf 2147721236) (lf 7379535397975390371892) (lf 2147721236) (lf 2147721236)) (node (lf 35738289045536) (lf 1035944469642133588) (lf 35738289045536) (lf 35738289045536)) (node (lf 62129454243913) (lf 101164465651724) (lf 62129454243913) (lf 62129454243913)) (lf 116557293109332)) (node (node (lf 10773348923200854310916) (lf 1026922976333217846) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 57730333745161) (lf 137997836746760) (lf 57730333745161) (lf 57730333745161)) (node (lf 811091) (lf 101165136740374) (lf 811091) (lf 811091)) (lf 109964048269376))) (node (node (node (lf 9740205138888510980100) (lf 900805692213346332) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 3154468903) (lf 8412724206189379584058) (lf 3154468903) (lf 3154468903)) (node (lf 1098997070630109332) (lf 1130512369530224682) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 3260687) (lf 130854232637544) (lf 3260687) (lf 3260687))) (node (node (lf 1220755) (lf 8265006130714777223212) (lf 1220755) (lf 1220755)) (node (lf 1098977826827436180) (lf 8855464086054305038408) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 53332220182560) (lf 972852293282758664) (lf 53332220182560) (lf 53332220182560)) (lf 1105931)) (node (node (lf 1319071) (lf 8855337974269622157364) (lf 1319071) (lf 1319071)) (node (lf 1859779) (lf 9371972930014716657754) (lf 1859779) (lf 1859779)) (node (lf 15906676941) (lf 8781325800401094754324) (lf 15906676941) (lf 15906676941)) (lf 125354795368476)) (node (node (lf 1368103) (lf 954873077803057206) (lf 1368103) (lf 1368103)) (node (lf 120410416455883) (lf 1130514566540247052) (lf 120410416455883) (lf 120410416455883)) (node (lf 1859763) (lf 891800692518862880) (lf 1859763) (lf 1859763)) (lf 139651399532616)))) (node (node (node (node (lf 548875) (lf 139652607492186) (lf 548875) (lf 548875)) (node (lf 828759099600830600) (lf 1080980466318344246) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 6376005711) (lf 1130500273559961622) (lf 6376005711) (lf 6376005711)) (node (lf 8121139304) (lf 972878685722574886) (lf 8121139304) (lf 8121139304))) (node (node (lf 774704907479523460) (lf 8486457122796149047324) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 62126769446957) (lf 918839884214009920) (lf 62126769446957) (lf 62126769446957)) (node (lf 123159866671304) (lf 138004682702958) (lf 123159866671304) (lf 123159866671304)) (node (lf 3309863) (lf 999907975907491910) (lf 3309863) (lf 3309863))) (node (node (lf 117110136283269) (lf 8412724198492798189612) (lf 117110136283269) (lf 117110136283269)) (node (lf 1126004372998078634) (lf 8412724216084984234060) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 57181383442468) (lf 675616915288408076) (lf 57181383442468) (lf 57181383442468)) (lf 105557411676171)) (node (node (lf 123705863938193) (lf 981883682867068980) (lf 123705863938193) (lf 123705863938193)) (node (lf 15369674885) (lf 9371981942711529554020) (lf 15369674885) (lf 15369674885)) (node (lf 132507192058063) (lf 792714903646765076) (lf 132507192058063) (lf 132507192058063)) (lf 119858847760436))) (node (node (node (lf 872488965) (lf 16107044970) (lf 872488965) (lf 872488965)) (node (lf 837765199746654370) (lf 1144039658134208566) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 53331750395977) (lf 1130514567882424352) (lf 53331750395977) (lf 53331750395977)) (node (lf 140203773386943) (lf 891806191687614506) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 1302663) (lf 1080949680529866780) (lf 1302663) (lf 1302663)) (node (lf 12953460881) (lf 1026926276210622528) (lf 12953460881) (lf 12953460881)) (node (lf 69825498701915) (lf 138003608223824) (lf 69825498701915) (lf 69825498701915)) (lf 3227975)) (node (node (lf 12550643859) (lf 1144008871808794668) (lf 12550643859) (lf 12550643859)) (node (lf 140200551866543) (lf 8265123246295321624660) (lf 140200551866543) (lf 140200551866543)) (node (lf 131407143297191) (lf 8781397853597086302220) (lf 131407143297191) (lf 131407143297191)) (lf 1008916276754251848)) (node (node (lf 15235063971) (lf 9371981916323250487348) (lf 15235063971) (lf 15235063971)) (node (lf 1035941177416278150) (lf 1130484879457419272) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 62129789796400) (lf 8781388851895389683734) (lf 62129789796400) (lf 62129789796400)) (lf 15435874358))) (node (node (node (lf 1105927) (lf 9371720694350722990108) (lf 1105927) (lf 1105927)) (node (lf 95119232770189) (lf 864793390150582330) (lf 95119232770189) (lf 95119232770189)) (node (lf 14295916691) (lf 134702523793446) (lf 14295916691) (lf 14295916691)) (node (lf 3260681) (lf 108863999836230) (lf 3260681) (lf 3260681))) (node (node (lf 5436088337) (lf 981879282806997036) (lf 5436088337) (lf 5436088337)) (node (lf 1482805) (lf 954873079279550536) (lf 1482805) (lf 1482805)) (node (lf 1008928926708908190) (lf 891813890416492552) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3178857)) (node (node (lf 10805813397) (lf 7822284277342989189172) (lf 10805813397) (lf 10805813397)) (node (lf 106115691323553) (lf 1144030862041235540) (lf 106115691323553) (lf 106115691323553)) (node (lf 66527500738633) (lf 891789699013197836) (lf 66527500738633) (lf 66527500738633)) (lf 119855828107354)) (node (node (lf 125905692565667) (lf 1144016568389681206) (lf 125905692565667) (lf 125905692565667)) (node (lf 14564270217) (lf 137997836943368) (lf 14564270217) (lf 14564270217)) (node (lf 2023669) (lf 1071957876451164182) (lf 2023669) (lf 2023669)) (lf 12885770304))) (node (node (node (lf 900799099506311300) (lf 85769020948508) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 7449468967) (lf 8486529196882861523002) (lf 7449468967) (lf 7449468967)) (node (lf 6375923735) (lf 138000118644778) (lf 6375923735) (lf 6375923735)) (node (lf 3195157) (lf 8191246185913173721150) (lf 3195157) (lf 3195157))) (node (node (lf 12013723795) (lf 9371810775139363586092) (lf 12013723795) (lf 12013723795)) (node (lf 30239992635415) (lf 8855473093253559795784) (lf 30239992635415) (lf 30239992635415)) (node (lf 15101313184) (lf 6124985642184786214924) (lf 15101313184) (lf 15101313184)) (lf 15301927012)) (node (node (lf 1302679) (lf 8265060178308352278580) (lf 1302679) (lf 1302679)) (node (lf 14161633475) (lf 1080983765390327898) (lf 14161633475) (lf 14161633475)) (node (lf 1957999) (lf 6272631656766815633428) (lf 1957999) (lf 1957999)) (lf 139648446742556)) (node (node (lf 88859811120685952352403462) (lf 1035937872303685686) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 113263389532354) (lf 1130485979774369812) (lf 113263389532354) (lf 113263389532354)) (node (lf 2007253) (lf 828753601907441700) (lf 2007253) (lf 2007253)) (lf 126457528238156)))) (node (node (node (node (lf 1106053) (lf 131956428636256) (lf 1106053) (lf 1106053)) (node (lf 101166882275464) (lf 1035947767908483126) (lf 101166882275464) (lf 101166882275464)) (node (lf 7449731147) (lf 1130514567211335702) (lf 7449731147) (lf 7449731147)) (node (lf 2056411) (lf 855775195645329446) (lf 2056411) (lf 2056411))) (node (node (lf 918828892453707908) (lf 9371900838335818137628) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 11216124835161333661712) (lf 8265096213702441074752) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 123159866671304) (lf 1130525565012131902) (lf 123159866671304) (lf 123159866671304)) (node (lf 3244331) (lf 118754235842640) (lf 3244331) (lf 3244331))) (node (node (lf 954862087049461892) (lf 1026915280154820652) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 69823350956091) (lf 1008918474770874444) (lf 69823350956091) (lf 69823350956091)) (node (lf 15906676901) (lf 6125057699778824273932) (lf 15906676901) (lf 15906676901)) (lf 126452897726518)) (node (node (lf 1008894837821505680) (lf 1008905279691817012) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 1026937276696379524) (lf 1080989262948466788) (lf 1026937276696379524) (lf 1026937276696379524)) (node (lf 140203773452495) (lf 909828289731313684) (lf 140203773452495) (lf 140203773452495)) (lf 12080463924))) (node (node (node (lf 2483134469) (lf 139654083887216) (lf 2483134469) (lf 2483134469)) (node (lf 102266259726498) (lf 1144040757645852726) (lf 102266259726498) (lf 102266259726498)) (node (lf 101553310987325458780586000) (lf 1130534359092019232) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1148555359906676926) (lf 855780693203468336) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 1695903) (lf 7527082324569524437036) (lf 1695903) (lf 1695903)) (node (lf 8855301943827497320592) (lf 1035933475465379904) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 69825498701855) (lf 1130534363252768862) (lf 69825498701855) (lf 69825498701855)) (lf 3244363)) (node (node (lf 14698373267) (lf 981883680853508148) (lf 14698373267) (lf 14698373267)) (node (lf 1144019871287689374) (lf 8486511196778003169364) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 1071983720075411622) (lf 828759097855049740) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 1144024265575612488)) (node (node (lf 12013887651) (lf 1080962874669400116) (lf 12013887651) (lf 12013887651)) (node (lf 57729796874311) (lf 1130494775062216712) (lf 57729796874311) (lf 57729796874311)) (node (lf 16175186156) (lf 747680008495218710) (lf 16175186156) (lf 16175186156)) (lf 17046683702))) (node (node (node (lf 581639) (lf 7379508363183486566428) (lf 581639) (lf 581639)) (node (lf 1062946280693907596) (lf 8265042167208377647162) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1744981) (lf 1130514568285077542) (lf 1744981) (lf 1744981)) (node (lf 3195149) (lf 972888582535184458) (lf 3195149) (lf 3195149))) (node (node (lf 11879456909) (lf 94566053494828) (lf 11879456909) (lf 11879456909)) (node (lf 3557064724) (lf 8412724213885960978504) (lf 3557064724) (lf 3557064724)) (node (lf 1144036915530023070) (lf 7969849198544423469064) (lf 1144036915530023070) (lf 1144036915530023070)) (lf 3162479)) (node (node (lf 87971467526284) (lf 8855301945472603127860) (lf 87971467526284) (lf 87971467526284)) (node (lf 106115624206496) (lf 8412724223781565628506) (lf 106115624206496) (lf 106115624206496)) (node (lf 61030076604459) (lf 1071933684510752780) (lf 61030076604459) (lf 61030076604459)) (lf 131950456012912)) (node (node (lf 15369347237) (lf 981890277923356726) (lf 15369347237) (lf 15369347237)) (node (lf 58829979623499) (lf 1130485979237498892) (lf 58829979623499) (lf 58829979623499)) (node (lf 2056439) (lf 82470352060438) (lf 2056439) (lf 2056439)) (lf 116561655005256))) (node (node (node (lf 1155085) (lf 837755300651417628) (lf 1155085) (lf 1155085)) (node (lf 12819243183) (lf 9371972912422530613306) (lf 12819243183) (lf 12819243183)) (node (lf 6510288981) (lf 1130512369932877872) (lf 6510288981) (lf 6510288981)) (node (lf 3277079) (lf 999903577189777470) (lf 3277079) (lf 3277079))) (node (node (lf 1220629) (lf 8486403088396713525292) (lf 1220629) (lf 1220629)) (node (lf 531454995955236886) (lf 1144024264971468872) (lf 531454995955236886) (lf 531454995955236886)) (node (lf 6913040483) (lf 7010429357724455305228) (lf 6913040483) (lf 6913040483)) (lf 16107233392)) (node (node (lf 14966579351) (lf 8855355988668131672116) (lf 14966579351) (lf 14966579351)) (node (lf 15369576643) (lf 1026943867457142880) (lf 15369576643) (lf 15369576643)) (node (lf 62129856929839) (lf 738671708118220820) (lf 62129856929839) (lf 62129856929839)) (lf 105564659515436)) (node (node (lf 127005338427555) (lf 1144024264971190326) (lf 127005338427555) (lf 127005338427555)) (node (lf 1679437) (lf 1130500273425743892) (lf 1679437) (lf 1679437)) (node (lf 8121147495) (lf 855785095276511268) (lf 8121147495) (lf 8121147495)) (lf 119860995244116))))) (node (node (node (node (node (lf 90117) (lf 131955623329876) (lf 90117) (lf 90117)) (node (lf 12416589991) (lf 112157300195382) (lf 12416589991) (lf 12416589991)) (node (lf 15906480331) (lf 1130514567077117972) (lf 15906480331) (lf 15906480331)) (node (lf 8523800631) (lf 972867686445547556) (lf 8523800631) (lf 8523800631))) (node (node (lf 81000834017446539126980612) (lf 7822320292945868685340) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12819226791) (lf 1144016568390074426) (lf 12819226791) (lf 12819226791)) (node (lf 8120901705) (lf 1130534360165761072) (lf 8120901705) (lf 8120901705)) (node (lf 3277089) (lf 999903577860980798) (lf 3277089) (lf 3277089))) (node (node (lf 10182981046450943836164) (lf 8412670155297269645356) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 4161232946) (lf 8265096220299510841420) (lf 4161232946) (lf 4161232946)) (node (lf 15369789603) (lf 8191020978444014092300) (lf 15369789603) (lf 15369789603)) (lf 981879282806915079)) (node (node (lf 10625756950164884652048) (lf 8486457135990288580660) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 15369609417) (lf 123153356243040) (lf 15369609417) (lf 15369609417)) (node (lf 69826438324271) (lf 8781397857995132813332) (lf 69826438324271) (lf 69826438324271)) (lf 125355869110316))) (node (node (node (lf 1335431) (lf 131956697071716) (lf 1335431) (lf 1335431)) (node (lf 58827831894059) (lf 1026943867054456886) (lf 58827831894059) (lf 58827831894059)) (node (lf 14966972619) (lf 1130493677161185312) (lf 14966972619) (lf 14966972619)) (node (lf 2089087) (lf 7969786166841337839658) (lf 2089087) (lf 2089087))) (node (node (lf 385055) (lf 1026906484061798428) (lf 385055) (lf 385055)) (node (lf 16174686383) (lf 8265123235300205346880) (lf 16174686383) (lf 16174686383)) (node (lf 6107578442) (lf 1130525565549002822) (lf 6107578442) (lf 6107578442)) (lf 3244337)) (node (node (lf 86871553228934) (lf 1035922480349102124) (lf 86871553228934) (lf 86871553228934)) (node (lf 69823216705591) (lf 9371972922318135263308) (lf 69823216705591) (lf 69823216705591)) (node (lf 57731273252903) (lf 7969732107153134878732) (lf 57731273252903) (lf 57731273252903)) (lf 900825483422728203)) (node (node (lf 1335331) (lf 1026919678201331764) (lf 1335331) (lf 1335331)) (node (lf 98531217785703672605851654) (lf 1080990362460094566) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1144046262788145326) (lf 8781541973183208931348) (lf 1144046262788145326) (lf 1144046262788145326)) (lf 12885426230))) (node (node (node (lf 1122437) (lf 7527046286976412385308) (lf 1122437) (lf 1122437)) (node (lf 26941055082509) (lf 1144046255204073526) (lf 26941055082509) (lf 26941055082509)) (node (lf 1728595) (lf 1130512369127571492) (lf 1728595) (lf 1728595)) (node (lf 3285391) (lf 8781623053369664536624) (lf 3285391) (lf 3285391))) (node (node (lf 2214731789) (lf 810742498040643628) (lf 2214731789) (lf 2214731789)) (node (lf 3959840787) (lf 1080969471739166784) (lf 3959840787) (lf 3959840787)) (node (lf 140202833862875) (lf 666607517010395144) (lf 140202833862875) (lf 140202833862875)) (lf 3260753)) (node (node (lf 119859250970770) (lf 1080962874132054068) (lf 119859250970770) (lf 119859250970770)) (node (lf 35738356162593) (lf 8486529211176512684116) (lf 35738356162593) (lf 35738356162593)) (node (lf 66527500755045) (lf 792710507210866700) (lf 66527500755045) (lf 66527500755045)) (lf 1008922873824018516)) (node (node (lf 55528894341157) (lf 954865381221548086) (lf 55528894341157) (lf 55528894341157)) (node (lf 57730333810761) (lf 1103490769484300296) (lf 57730333810761) (lf 57730333810761)) (node (lf 974947) (lf 8781442895090918227990) (lf 974947) (lf 974947)) (lf 131953878499386))) (node (node (node (lf 1122313) (lf 810733701947621404) (lf 1122313) (lf 1122313)) (node (lf 3288719399) (lf 8265123232001670463546) (lf 3288719399) (lf 3288719399)) (node (lf 119311307530389) (lf 1130500274902138922) (lf 119311307530389) (lf 119311307530389)) (node (lf 3162383) (lf 1071975470918910040) (lf 3162383) (lf 3162383))) (node (node (lf 1204243) (lf 9371783753541599313964) (lf 1204243) (lf 1204243)) (node (lf 1098979476296319140) (lf 9371954905720602493000) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 53332287299617) (lf 972852292208951304) (lf 53332287299617) (lf 53332287299617)) (lf 3252619)) (node (node (lf 4228112407) (lf 8265042163909842763828) (lf 4228112407) (lf 4228112407)) (node (lf 1630403) (lf 9371954915616207143002) (lf 1630403) (lf 1630403)) (node (lf 16175177957) (lf 828744804740546580) (lf 16175177957) (lf 16175177957)) (lf 112160655638556)) (node (node (lf 125905692565637) (lf 105561169854518) (lf 125905692565637) (lf 125905692565637)) (node (lf 99740291233317385855918090) (lf 1130500272888872972) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 2056403) (lf 855771895499833376) (lf 2056403) (lf 2056403)) (lf 13422641224)))) (node (node (node (node (lf 286727) (lf 125358956118106) (lf 286727) (lf 286727)) (node (lf 11879620745) (lf 1026937269984591926) (lf 11879620745) (lf 11879620745)) (node (lf 1695823) (lf 1130493676490096662) (lf 1695823) (lf 1695823)) (node (lf 17047675110) (lf 891813892429758502) (lf 17047675110) (lf 17047675110))) (node (node (lf 95118293049477) (lf 918820093944234012) (lf 95118293049477) (lf 95118293049477)) (node (lf 1450033) (lf 900825486644019264) (lf 1450033) (lf 1450033)) (node (lf 66526963769417) (lf 138003206307928) (lf 66526963769417) (lf 66526963769417)) (node (lf 3211559) (lf 999907975236288582) (lf 3211559) (lf 3211559))) (node (node (lf 99516339626117) (lf 9371900847131911159852) (lf 99516339626117) (lf 99516339626117)) (node (lf 12819325107) (lf 954875279242330188) (lf 12819325107) (lf 12819325107)) (node (lf 1876069) (lf 6124994649384040972300) (lf 1876069) (lf 1876069)) (lf 98959670804491)) (node (node (lf 123705863954589) (lf 9371900851529957670964) (lf 123705863954589) (lf 123705863954589)) (node (lf 15369674957) (lf 1035953265735155812) (lf 15369674957) (lf 15369674957)) (node (lf 110621361578709332299202606) (lf 765693305882492948) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (lf 105565196386356))) (node (node (node (lf 1597603) (lf 131956831289446) (lf 1597603) (lf 1597603)) (node (lf 102816082665643) (lf 125351439925302) (lf 102816082665643) (lf 102816082665643)) (node (lf 16040845519) (lf 138001058627616) (lf 16040845519) (lf 16040845519)) (node (lf 69826907979838) (lf 8781505956480817807402) (lf 69826907979838) (lf 69826907979838))) (node (node (lf 1302673) (lf 8855473069064303984668) (lf 1302673) (lf 1302673)) (node (lf 16174686381) (lf 8412724209487914467392) (lf 16174686381) (lf 16174686381)) (node (lf 1126021967331868874) (lf 1130525565817438282) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 3162431)) (node (node (lf 10671595667) (lf 1144008871808679980) (lf 10671595667) (lf 10671595667)) (node (lf 140200686117051) (lf 1144026463994724428) (lf 140200686117051) (lf 140200686117051)) (node (lf 127008828350631) (lf 7305658327697637818380) (lf 127008828350631) (lf 127008828350631)) (lf 918844284206678088)) (node (node (lf 11208532131) (lf 1035926877456089140) (lf 11208532131) (lf 11208532131)) (node (lf 927851487757353094) (lf 139646433427562) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 62129856913457) (lf 7305649325995941199894) (lf 62129856913457) (lf 62129856913457)) (lf 14630469686))) (node (node (node (lf 11074183301) (lf 8486276978811053899804) (lf 11074183301) (lf 11074183301)) (node (lf 26391299260428) (lf 8265006138411358617658) (lf 26391299260428) (lf 26391299260428)) (node (lf 6107586627) (lf 1130534359360454692) (lf 6107586627) (lf 6107586627)) (node (lf 3178761) (lf 972881985465417790) (lf 3178761) (lf 3178761))) (node (node (lf 3288473609) (lf 900814488306368556) (lf 3288473609) (lf 3288473609)) (node (lf 12550824099) (lf 8265060189303468556360) (lf 12550824099) (lf 12550824099)) (node (lf 140202699612367) (lf 675614716265152520) (lf 140202699612367) (lf 140202699612367)) (lf 3244383)) (node (node (lf 2147721228) (lf 8264979113515059462196) (lf 2147721228) (lf 2147721228)) (node (lf 4362469408) (lf 1035944470581657684) (lf 4362469408) (lf 4362469408)) (node (lf 66527500755017) (lf 972878683977744396) (lf 66527500755017) (lf 66527500755017)) (lf 116557293224020)) (node (node (lf 11611185315) (lf 1035930175722176566) (lf 11611185315) (lf 11611185315)) (node (lf 14564270279) (lf 1130522262853320712) (lf 14564270279) (lf 14564270279)) (node (lf 811059) (lf 972878684648833046) (lf 811059) (lf 811059)) (lf 116561118134336))) (node (node (node (lf 1188989885118226438) (lf 918820090991263772) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 4228243499) (lf 8486511182484352008250) (lf 4228243499) (lf 4228243499)) (node (lf 6376071239) (lf 1130514568553513002) (lf 6376071239) (lf 6376071239)) (node (lf 3293455) (lf 7453376422963449479230) (lf 3293455) (lf 3293455))) (node (node (lf 12013707411) (lf 8412580083304722071596) (lf 12013707411) (lf 12013707411)) (node (lf 1098979476296204436) (lf 1026930674257133640) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 123710025179297) (lf 5534689831825006821388) (lf 123710025179297) (lf 123710025179297)) (lf 13422878792)) (node (node (lf 10805829783) (lf 900818889574252596) (lf 10805829783) (lf 10805829783)) (node (lf 13624729795) (lf 1035947769116541018) (lf 13624729795) (lf 13624729795)) (node (lf 15906676909) (lf 828750302298767380) (lf 15906676909) (lf 15906676909)) (lf 126454307012636)) (node (node (lf 10846928735012479320070) (lf 981894675969933366) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 120410282221763) (lf 137998105182220) (lf 120410282221763) (lf 120410282221763)) (node (lf 1728691) (lf 891800694129475616) (lf 1728691) (lf 1728691)) (lf 116561923440716)))) (node (node (node (node (lf 286739) (lf 125359358771296) (lf 286739) (lf 286739)) (node (lf 101166882275492) (lf 116556286296118) (lf 101166882275492) (lf 101166882275492)) (node (lf 7449747535) (lf 138001058545686) (lf 7449747535) (lf 7449747535)) (node (lf 8121139288) (lf 999900283486847014) (lf 8121139288) (lf 8121139288))) (node (node (lf 918820095555379332) (lf 954848890023739420) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 11215908654132681342992) (lf 918839885153534016) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 15034163412) (lf 1130512370872401982) (lf 15034163412) (lf 15034163412)) (node (lf 3326247) (lf 972888576092667978) (lf 3326247) (lf 3326247))) (node (node (lf 810733704834072708) (lf 8486511174787770613804) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1564735) (lf 8486511192379956658252) (lf 1564735) (lf 1564735)) (node (lf 6778798116) (lf 675616916899020812) (lf 6778798116) (lf 6778798116)) (lf 109960223064118)) (node (node (lf 123708011454621) (lf 9371927873127721943092) (lf 123708011454621) (lf 123708011454621)) (node (lf 1026937276964864194) (lf 1080989262411546724) (lf 1026937276964864194) (lf 1026937276964864194)) (node (lf 132507192058031) (lf 792714905257377812) (lf 132507192058031) (lf 132507192058031)) (lf 123157382692916))) (node (node (node (lf 1409359877) (lf 983146) (lf 1409359877) (lf 1409359877)) (node (lf 95669055742114) (lf 126450951569462) (lf 95669055742114) (lf 95669055742114)) (node (lf 62127843418185) (lf 137999447359520) (lf 62127843418185) (lf 62127843418185)) (node (lf 1148555360443678942) (lf 855785096081817648) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 1433735) (lf 810742494550982700) (lf 1433735) (lf 1433735)) (node (lf 16174817457) (lf 9371972915721065496640) (lf 16174817457) (lf 16174817457)) (node (lf 8523620447) (lf 16845176912) (lf 8523620447) (lf 8523620447)) (lf 3293511)) (node (node (lf 14698127507) (lf 864790088797044788) (lf 14698127507) (lf 14698127507)) (node (lf 140200551866527) (lf 8855419056655101018196) (lf 140200551866527) (lf 140200551866527)) (node (lf 135805189808295) (lf 6494019602851450667020) (lf 135805189808295) (lf 135805189808295)) (lf 109960223342664)) (node (node (lf 11476983971) (lf 1080962874132480052) (lf 11476983971) (lf 11476983971)) (node (lf 1035941177349128326) (lf 1130485978969063432) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 62129789599792) (lf 6494001593950499291158) (lf 62129789599792) (lf 62129789599792)) (lf 868406))) (node (node (node (lf 73735) (lf 810733698457960476) (lf 73735) (lf 73735)) (node (lf 97318390243469) (lf 864793391090106426) (lf 97318390243469) (lf 97318390243469)) (node (lf 14698569923) (lf 138001058676774) (lf 14698569923) (lf 14698569923)) (node (lf 3293449) (lf 972886383511928902) (lf 3293449) (lf 3293449))) (node (node (lf 5436219409) (lf 1008900880973873196) (lf 5436219409) (lf 5436219409)) (node (lf 3557179428) (lf 8265123239698251857992) (lf 3557179428) (lf 3557179428)) (node (lf 1144037465621479582) (lf 101164197216264) (lf 1144037465621479582) (lf 1144037465621479582)) (lf 3211625)) (node (node (lf 10805813389) (lf 8265006135112823734324) (lf 10805813389) (lf 10805813389)) (node (lf 106115288670369) (lf 1080980466855444564) (lf 106115288670369) (lf 106115288670369)) (node (lf 66528037642313) (lf 8781541968785162420236) (lf 66528037642313) (lf 66528037642313)) (lf 1144034161180262490)) (node (node (lf 125906229436579) (lf 900825483422728246) (lf 125906229436579) (lf 125906229436579)) (node (lf 118760746303624) (lf 1130534357481406472) (lf 118760746303624) (lf 118760746303624)) (node (lf 2056437) (lf 891795194960723990) (lf 2056437) (lf 2056437)) (lf 131954281152576))) (node (node (node (lf 106507) (lf 1080949679992520732) (lf 106507) (lf 106507)) (node (lf 7449600047) (lf 1026922976736215098) (lf 7449600047) (lf 7449600047)) (node (lf 7986536471) (lf 1130534359763107882) (lf 7986536471) (lf 7986536471)) (node (lf 3227925) (lf 891817186803892286) (lf 3227925) (lf 3227925))) (node (node (lf 14161207443) (lf 7527172396562072010796) (lf 14161207443) (lf 14161207443)) (node (lf 34638307581975) (lf 1035937873511891016) (lf 34638307581975) (lf 34638307581975)) (node (lf 123709958062240) (lf 6272559594774731063308) (lf 123709958062240) (lf 123709958062240)) (lf 15301640203)) (node (node (lf 1564831) (lf 8412634130898297126964) (lf 1564831) (lf 1564831)) (node (lf 15235375299) (lf 9372026973210245202010) (lf 15235375299) (lf 15235375299)) (node (lf 62129856929895) (lf 6493992585651732906004) (lf 62129856929895) (lf 62129856929895)) (lf 98967589650476)) (node (node (lf 11745419427) (lf 109958276907062) (lf 11745419427) (lf 11745419427)) (node (lf 119860593524939) (lf 1130491477332590612) (lf 119860593524939) (lf 119860593524939)) (node (lf 2007221) (lf 747687703466000420) (lf 2007221) (lf 2007221)) (lf 131955086458956)))) (node (node (node (node (lf 1204357) (lf 15033368672) (lf 1204357) (lf 1204357)) (node (lf 101166882259080) (lf 119853881704502) (lf 101166882259080) (lf 101166882259080)) (node (lf 6375989319) (lf 137998776270870) (lf 6375989319) (lf 6375989319)) (node (lf 2056379) (lf 891803991053746214) (lf 2056379) (lf 2056379))) (node (node (lf 253969) (lf 8412724189696705167388) (lf 253969) (lf 253969)) (node (lf 11879702701) (lf 8412670166292385923136) (lf 11879702701) (lf 11879702701)) (node (lf 1794139) (lf 138001460822078) (lf 1794139) (lf 1794139)) (node (lf 3309867) (lf 1071975465952673872) (lf 3309867) (lf 3309867))) (node (node (lf 7822230220957683957892) (lf 1026915281094344748) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 35738356211759) (lf 9371954907919625748556) (lf 35738356211759) (lf 35738356211759)) (node (lf 1099008066820260004) (lf 6272631652368769122316) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 139646432886795)) (node (node (lf 1008911880453079196) (lf 8855446060660679245876) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 1026937276964814980) (lf 9372026978707803340900) (lf 1026937276964814980) (lf 1026937276964814980)) (node (lf 140203773452463) (lf 101165002522644) (lf 140203773452463) (lf 140203773452463)) (lf 131953475846196))) (node (node (node (lf 2483200005) (lf 17046683768) (lf 2483200005) (lf 2483200005)) (node (lf 1417261) (lf 131948912394294) (lf 1417261) (lf 1417261)) (node (lf 101553901283135817486237712) (lf 1130496975964553252) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 3162371) (lf 891809488611885104) (lf 3162371) (lf 3162371))) (node (node (lf 1695919) (lf 7822230229749414133804) (lf 1695919) (lf 1695919)) (node (lf 1466419) (lf 9371981922920320254016) (lf 1466419) (lf 1466419)) (node (lf 6376087631) (lf 138004682096744) (lf 6376087631) (lf 6376087631)) (lf 3342667)) (node (node (lf 102265185861778) (lf 1008905279020384308) (lf 102265185861778) (lf 102265185861778)) (node (lf 9371810785588751483038) (lf 1008922871877861460) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 1108012517094375590) (lf 7305703363693911605260) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 1008918475777507404)) (node (node (lf 15235113123) (lf 1144013269855305780) (lf 15235113123) (lf 15235113123)) (node (lf 44535120453641) (lf 1130496974085505032) (lf 44535120453641) (lf 44535120453641)) (node (lf 132507124990128) (lf 8781397859094644441110) (lf 132507124990128) (lf 132507124990128)) (lf 105565599039546))) (node (node (node (lf 1122439) (lf 7822230220953321111580) (lf 1122439) (lf 1122439)) (node (lf 1062944631225090188) (lf 900822188109135930) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 48933972369429) (lf 137999850012710) (lf 48933972369429) (lf 48933972369429)) (node (lf 3244301) (lf 118759604551760) (lf 3244301) (lf 3244301))) (node (node (lf 10805715081) (lf 1144008871808253996) (lf 10805715081) (lf 10805715081)) (node (lf 101716973740197) (lf 8486511190180933402696) (lf 101716973740197) (lf 101716973740197)) (node (lf 1843297) (lf 855758702970912776) (lf 1843297) (lf 1843297)) (lf 3244399)) (node (node (lf 1302559) (lf 864790092555223092) (lf 1302559) (lf 1302559)) (node (lf 869299194036617376) (lf 8486511200076538052698) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 60480320979018) (lf 8191327223218675843084) (lf 60480320979018) (lf 60480320979018)) (lf 94568469331996)) (node (node (lf 12148056197) (lf 1008911876090232886) (lf 12148056197) (lf 12148056197)) (node (lf 58829174300739) (lf 1130491476795719692) (lf 58829174300739) (lf 58829174300739)) (node (lf 2023651) (lf 8191327228716233981974) (lf 2023651) (lf 2023651)) (lf 119860189937736))) (node (node (node (lf 42333143932933) (lf 9371783744745506291740) (lf 42333143932933) (lf 42333143932933)) (node (lf 16040468655) (lf 1035930175990972474) (lf 16040468655) (lf 16040468655)) (node (lf 5973385289) (lf 1130514568956166192) (lf 5973385289) (lf 5973385289)) (node (lf 3293463) (lf 104460584615998) (lf 3293463) (lf 3293463))) (node (node (lf 29139004465171) (lf 900814490588217388) (lf 29139004465171) (lf 29139004465171)) (node (lf 12953526453) (lf 1080973869785677896) (lf 12953526453) (lf 12953526453)) (node (lf 7181475939) (lf 7305577262904345001996) (lf 7181475939) (lf 7181475939)) (lf 1106040)) (node (node (lf 14966841503) (lf 918833288083767348) (lf 14966841503) (lf 14966841503)) (node (lf 14295867587) (lf 1026943868396666976) (lf 14295867587) (lf 14295867587)) (node (lf 69826572574823) (lf 8781388850795878055956) (lf 69826572574823) (lf 69826572574823)) (lf 109962706092076)) (node (node (lf 1035923583015338118) (lf 954875276826345526) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 44535388921869) (lf 134702523645972) (lf 44535388921869) (lf 44535388921869)) (node (lf 991351) (lf 855774096133701668) (lf 991351) (lf 991351)) (lf 123159530176596))))) (node (node (node (node (node (lf 155653) (lf 14228062292) (lf 155653) (lf 155653)) (node (lf 11879637129) (lf 112158239719478) (lf 11879637129) (lf 11879637129)) (node (lf 13758980237) (lf 137998642053140) (lf 13758980237) (lf 13758980237)) (node (lf 7986798647) (lf 828755801064947750) (lf 7986798647) (lf 7986798647))) (node (node (lf 81000834017453136398098442) (lf 8412616103305648078876) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 16040452263) (lf 1080966173204283450) (lf 16040452263) (lf 16040452263)) (node (lf 53332287332425) (lf 138001461477438) (lf 53332287332425) (lf 53332287332425)) (node (lf 3326241) (lf 1071961172301643838) (lf 3326241) (lf 3326241))) (node (node (lf 99516339626131) (lf 8486457131592242069548) (lf 99516339626131) (lf 99516339626131)) (node (lf 4161232938) (lf 8412670172889455689804) (lf 4161232938) (lf 4161232938)) (node (lf 15504007363) (lf 666609717644263436) (lf 15504007363) (lf 15504007363)) (lf 94567060668460)) (node (node (lf 87046201075363972919820304) (lf 954862084163272756) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 15369674953) (lf 1144037459111002208) (lf 15369674953) (lf 15369674953)) (node (lf 69826438291535) (lf 6494019607249497178132) (lf 69826438291535) (lf 69826438291535)) (lf 126455380754476))) (node (node (node (lf 1597575) (lf 15301804132) (lf 1597575) (lf 1597575)) (node (lf 90067113590792198824411146) (lf 123152416636982) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 16040714443) (lf 1130494776672829472) (lf 16040714443) (lf 16040714443)) (node (lf 69826438225983) (lf 855785095679164458) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 647199) (lf 1026906485001322524) (lf 647199) (lf 647199)) (node (lf 132504104607919) (lf 8412697187890150195264) (lf 132504104607919) (lf 132504104607919)) (node (lf 14967070931) (lf 138001997692998) (lf 14967070931) (lf 14967070931)) (lf 3260721)) (node (node (lf 86871553228934) (lf 9371981911925203976236) (lf 86871553228934) (lf 86871553228934)) (node (lf 96114251527134608856825886) (lf 8855473095452583051340) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 61029808136231) (lf 6272640659568023879692) (lf 61029808136231) (lf 61029808136231)) (lf 105560230330375)) (node (node (lf 2617548835) (lf 8855464075059188760628) (lf 2617548835) (lf 2617548835)) (node (lf 127007083520195) (lf 9372026979807314968678) (lf 127007083520195) (lf 127007083520195)) (node (lf 1144045712428351662) (lf 81370840432660) (lf 1144045712428351662) (lf 1144045712428351662)) (lf 13422362678))) (node (node (node (lf 10000375941) (lf 7822194192156302082076) (lf 10000375941) (lf 10000375941)) (node (lf 26391299309604) (lf 139646433427510) (lf 26391299309604) (lf 26391299309604)) (node (lf 696403) (lf 1130514568150859812) (lf 696403) (lf 696403)) (node (lf 3293443) (lf 891817192172601406) (lf 3293443) (lf 3293443))) (node (node (lf 3288473613) (lf 810742498980167724) (lf 3288473613) (lf 3288473613)) (node (lf 12550840499) (lf 9372026958916594040896) (lf 12550840499) (lf 12550840499)) (node (lf 123710025195679) (lf 666607518621007880) (lf 123710025195679) (lf 123710025195679)) (lf 3293521)) (node (node (lf 1286173) (lf 98964100005940) (lf 1286173) (lf 1286173)) (node (lf 4362584112) (lf 1026937271326900308) (lf 4362584112) (lf 4362584112)) (node (lf 57731273498697) (lf 8781442889593360089100) (lf 57731273498697) (lf 57731273498697)) (lf 1026937269984591879)) (node (node (lf 55528894275589) (lf 981886979388424246) (lf 55528894275589) (lf 55528894275589)) (node (lf 48933703852041) (lf 1130512367248523272) (lf 48933703852041) (lf 48933703852041)) (node (lf 974931) (lf 855785094336987158) (lf 974931) (lf 974931)) (lf 12483231802))) (node (node (node (lf 1188959098322862084) (lf 810733702887145500) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 4228259887) (lf 981886980462428218) (lf 4228259887) (lf 4228259887)) (node (lf 14295916693) (lf 138001058709546) (lf 14295916693) (lf 14295916693)) (node (lf 3211535) (lf 122058139566174) (lf 3211535) (lf 3211535))) (node (node (lf 1543675923) (lf 7379562415175108132908) (lf 1543675923) (lf 1543675923)) (node (lf 1098979476296319124) (lf 8486529204579442917448) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 53332622901328) (lf 74773770665992) (lf 53332622901328) (lf 53332622901328)) (lf 3187075)) (node (node (lf 6375596055) (lf 8486403092794760036404) (lf 6375596055) (lf 6375596055)) (node (lf 1663171) (lf 8486529214475047567450) (lf 1663171) (lf 1663171)) (node (lf 16175177933) (lf 7305586274501646270484) (lf 16175177933) (lf 16175177933)) (lf 116558702215196)) (node (node (lf 125906229436549) (lf 1144019866924613686) (lf 125906229436549) (lf 125906229436549)) (node (lf 99740291233317385788735498) (lf 138001058463756) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2056371) (lf 7969849211738563002400) (lf 2056371) (lf 2056371)) (lf 131954818023496)))) (node (node (node (node (lf 155659) (lf 131956025983066) (lf 155659) (lf 155659)) (node (lf 12416491657) (lf 1035944469373550646) (lf 12416491657) (lf 12416491657)) (node (lf 5436465227) (lf 1130494776001740822) (lf 5436465227) (lf 5436465227)) (node (lf 66528440295513) (lf 909828290939273254) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 112711552835717) (lf 8265096193911231774748) (lf 112711552835717) (lf 112711552835717)) (node (lf 35737416622125) (lf 8265060184905422045248) (lf 35737416622125) (lf 35737416622125)) (node (lf 123709622493385) (lf 138003608961118) (lf 123709622493385) (lf 123709622493385)) (node (lf 3227943) (lf 108858631127110) (lf 3227943) (lf 3227943))) (node (node (lf 117108525670533) (lf 981879283881033772) (lf 117108525670533) (lf 117108525670533)) (node (lf 12819325099) (lf 9371900864724097204300) (lf 12819325099) (lf 12819325099)) (node (lf 57731139264549) (lf 6493929530858903093260) (lf 57731139264549) (lf 57731139264549)) (lf 954862086109429812)) (node (node (lf 123708011454623) (lf 8265123228703135580212) (lf 123708011454623) (lf 123708011454623)) (node (lf 14295867525) (lf 8855473108646722584676) (lf 14295867525) (lf 14295867525)) (node (lf 110621361574202983892762670) (lf 828759098391920660) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (lf 109963242962996))) (node (node (node (lf 873787397950718084) (lf 15436021862) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 102815948431523) (lf 1080989262411497526) (lf 102815948431523) (lf 102815948431523)) (node (lf 1071978770998051014) (lf 1130507970812559392) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 140204310388959) (lf 7453376411968333201450) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 1433745) (lf 85769960898588) (lf 1433745) (lf 1433745)) (node (lf 106114751766673) (lf 1008911877701107776) (lf 106114751766673) (lf 106114751766673)) (node (lf 1826911) (lf 138002266128458) (lf 1826911) (lf 1826911)) (lf 3350935)) (node (node (lf 12550660253) (lf 1080958476622889004) (lf 12550660253) (lf 12550660253)) (node (lf 140200686117039) (lf 1080976068808933452) (lf 140200686117039) (lf 140200686117039)) (node (lf 135805726941383) (lf 747674509326467084) (lf 135805726941383) (lf 135805726941383)) (lf 954873081225707592)) (node (node (lf 11476967587) (lf 8855473082258443518004) (lf 11476967587) (lf 11476967587)) (node (lf 8486430125394151096454) (lf 1144046255204139120) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 62129856716849) (lf 738672807629848598) (lf 62129856716849) (lf 62129856716849)) (lf 15033172022))) (node (node (node (lf 1220741) (lf 774704904928591900) (lf 1220741) (lf 1220741)) (node (lf 97318390292645) (lf 8412580091001303466042) (lf 97318390292645) (lf 97318390292645)) (node (lf 14698586323) (lf 1130496976098770982) (lf 14698586323) (lf 14698586323)) (node (lf 3211529) (lf 999903583229689918) (lf 3211529) (lf 3211529))) (node (node (lf 5435957257) (lf 918828887084285996) (lf 5435957257) (lf 5435957257)) (node (lf 12550824083) (lf 9371864833728054919240) (lf 12550824083) (lf 12550824083)) (node (lf 140202699612319) (lf 675614717875765256) (lf 140202699612319) (lf 140202699612319)) (lf 3277151)) (node (node (lf 1946320908) (lf 7379562419573154644020) (lf 1946320908) (lf 1946320908)) (node (lf 106115691389105) (lf 1080980466318524500) (lf 106115691389105) (lf 106115691389105)) (node (lf 66528037642341) (lf 855760901994168332) (lf 66528037642341) (lf 66528037642341)) (lf 1144030862645379156)) (node (node (lf 12148056227) (lf 102261695397942) (lf 12148056227) (lf 12148056227)) (node (lf 13490512009) (lf 1130525561388253192) (lf 13490512009) (lf 13490512009)) (node (lf 679987) (lf 999900282413105174) (lf 679987) (lf 679987)) (lf 125357211287616))) (node (node (node (lf 13490004101) (lf 954848888547098652) (lf 13490004101) (lf 13490004101)) (node (lf 7449468971) (lf 1008908578226700346) (lf 7449468971) (lf 7449468971)) (node (lf 6376071191) (lf 138000118448170) (lf 6376071191) (lf 6376071191)) (node (lf 3326223) (lf 891817185193279550) (lf 3326223) (lf 3326223))) (node (node (lf 14161191059) (lf 864785693569187884) (lf 14161191059) (lf 14161191059)) (node (lf 34638307680295) (lf 9371972920119112007752) (lf 34638307680295) (lf 34638307680295)) (node (lf 15101313240) (lf 5903624713299868942348) (lf 15101313240) (lf 15101313240)) (lf 13691314252)) (node (node (lf 12819112095) (lf 9371846808334429126708) (lf 12819112095) (lf 12819112095)) (node (lf 14161600707) (lf 9371981937213971415130) (lf 14161600707) (lf 14161600707)) (node (lf 15906480301) (lf 7969714097152671875092) (lf 15906480301) (lf 15906480301)) (lf 10469851164)) (node (node (lf 10847144907794593103878) (lf 1008916274136809526) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 120410416439491) (lf 137998105378828) (lf 120410416439491) (lf 120410416439491)) (node (lf 9224480056518695862450) (lf 8191327234213792120864) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 123158993305676)))) (node (node (node (node (lf 548899) (lf 126458870415456) (lf 548899) (lf 548899)) (node (lf 96768164659336) (lf 1144030862041055286) (lf 96768164659336) (lf 96768164659336)) (node (lf 5302214727) (lf 1130507970141470742) (lf 5302214727) (lf 5302214727)) (node (lf 8121024600) (lf 101166210678822) (lf 8121024600) (lf 8121024600))) (node (node (lf 918828891648401540) (lf 8855392004271011168284) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 11216124826914795126800) (lf 9371864829330008408128) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 14564360392) (lf 1130514569895690302) (lf 14564360392) (lf 14564360392)) (node (lf 3162411) (lf 8191327257303536304202) (lf 3162411) (lf 3162411))) (node (node (lf 954848892909928580) (lf 1008900881645305900) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 35738356244535) (lf 1008918473831350348) (lf 35738356244535) (lf 35738356244535)) (node (lf 6980149284) (lf 8781325796003048243212) (lf 6980149284) (lf 6980149284)) (lf 116557292929078)) (node (node (lf 123708011454609) (lf 8412724202890844700724) (lf 123708011454609) (lf 123708011454609)) (node (lf 954875284611940484) (lf 125352379498596) (lf 954875284611940484) (lf 954875284611940484)) (node (lf 140203907735759) (lf 8781442893991406600212) (lf 140203907735759) (lf 140203907735759)) (lf 125356405981236))) (node (node (node (lf 2483101701) (lf 17046683754) (lf 2483101701) (lf 2483101701)) (node (lf 102266259734699) (lf 1080990361923141686) (lf 102266259734699) (lf 102266259734699)) (node (lf 62128917192781) (lf 1130525562998865952) (lf 62128917192781) (lf 62128917192781)) (node (lf 1148555360443678910) (lf 101166881570864) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 1695879) (lf 7084360466799689891884) (lf 1695879) (lf 1695879)) (node (lf 16174686353) (lf 1035933474525855808) (lf 16174686353) (lf 16174686353)) (node (lf 6510338079) (lf 138004682096720) (lf 6510338079) (lf 6510338079)) (lf 3342663)) (node (node (lf 14698373277) (lf 918833285130797108) (lf 14698373277) (lf 14698373277)) (node (lf 864796144299262110) (lf 981901275053113428) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 1108016365720846534) (lf 765688907835981836) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 1080973870792310856)) (node (node (lf 12013854883) (lf 98964100431924) (lf 12013854883) (lf 12013854883)) (node (lf 1646665) (lf 1130491476527284232) (lf 1646665) (lf 1646665)) (node (lf 62129386946608) (lf 828753600967917590) (lf 62129386946608) (lf 62129386946608)) (lf 16107044918))) (node (node (node (lf 188423) (lf 6862999529118679597084) (lf 188423) (lf 188423)) (node (lf 792728653582860428) (lf 9371810782835944980538) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14698569875) (lf 1130507971215212582) (lf 14698569875) (lf 14698569875)) (node (lf 3326217) (lf 108864000032838) (lf 3326217) (lf 3326217))) (node (node (lf 9731940489) (lf 1026915279751790636) (lf 9731940489) (lf 9731940489)) (node (lf 3557179412) (lf 8855419050058031251528) (lf 3557179412) (lf 3557179412)) (node (lf 9371954918371161129118) (lf 972878683709308936) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3228009)) (node (node (lf 10537312397) (lf 8412580087702768582708) (lf 10537312397) (lf 10537312397)) (node (lf 106115624272048) (lf 9372026969911710318676) (lf 106115624272048) (lf 106115624272048)) (node (lf 13282160193960349040712) (lf 972854491232206860) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 123154362876000)) (node (node (lf 12148121765) (lf 918839882200645686) (lf 12148121765) (lf 12148121765)) (node (lf 1663051) (lf 1103463281961631756) (lf 1663051) (lf 1663051)) (node (lf 2007251) (lf 891795196571336726) (lf 2007251) (lf 2007251)) (lf 12885884992))) (node (node (node (lf 352267) (lf 85769960472604) (lf 352267) (lf 352267)) (node (lf 11879702699) (lf 8855464078357723643962) (lf 11879702699) (lf 11879702699)) (node (lf 531476438579724310) (lf 138001058758704) (lf 531476438579724310) (lf 531476438579724310)) (node (lf 3162391) (lf 909831585313407038) (lf 3162391) (lf 3162391))) (node (node (lf 1466515) (lf 8043681230626878980140) (lf 1466515) (lf 1466515)) (node (lf 65425170161687) (lf 1080973869248757832) (lf 65425170161687) (lf 65425170161687)) (node (lf 15101264032) (lf 6493920523659648335884) (lf 15101264032) (lf 15101264032)) (lf 15436144742)) (node (node (lf 1826975) (lf 8486421107193269551156) (lf 1826975) (lf 1826975)) (node (lf 13758963907) (lf 1144034160576233562) (lf 13758963907) (lf 13758963907)) (node (lf 69826572574827) (lf 7305649324896429572116) (lf 69826572574827) (lf 69826572574827)) (lf 11543167020)) (node (node (lf 15503515811) (lf 1080973869248479286) (lf 15503515811) (lf 15503515811)) (node (lf 119860459299010) (lf 1130494775867523092) (lf 119860459299010) (lf 119860459299010)) (node (lf 2023543) (lf 7969759141945038684196) (lf 2023543) (lf 2023543)) (lf 13691191372)))) (node (node (node (node (lf 1335429) (lf 139653010145376) (lf 1335429) (lf 1335429)) (node (lf 1400875) (lf 1080983764853276726) (lf 1400875) (lf 1400875)) (node (lf 7449731143) (lf 1130525562327777302) (lf 7449731143) (lf 7449731143)) (node (lf 2056429) (lf 891803992664358950) (lf 2056429) (lf 2056429))) (node (node (lf 647185) (lf 1008892085552283676) (lf 647185) (lf 647185)) (node (lf 106114751783085) (lf 954868681233039424) (lf 106114751783085) (lf 106114751783085)) (node (lf 51683154083914) (lf 1130534361105285182) (lf 51683154083914) (lf 51683154083914)) (node (lf 3326251) (lf 8781650096957661364312) (lf 3326251) (lf 3326251))) (node (node (lf 954862087519248516) (lf 9371972904725949218860) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 69823350956087) (lf 8486529206778466173004) (lf 69823350956087) (lf 69823350956087)) (node (lf 1892455) (lf 6493992581253686394892) (lf 1892455) (lf 1892455)) (lf 864793387331960843)) (node (node (lf 8265006124671624773776) (lf 1008905280631341108) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 1026937276964864132) (lf 1144039658134372452) (lf 1026937276964864132) (lf 1026937276964864132)) (node (lf 1144046262788341966) (lf 999900282278887444) (lf 1144046262788341966) (lf 1144046262788341966)) (lf 12080578612))) (node (node (node (lf 9463472261) (lf 6641602571436743295004) (lf 9463472261) (lf 9463472261)) (node (lf 26941055131685) (lf 8053932086) (lf 26941055131685) (lf 26941055131685)) (node (lf 101553901350691461298487312) (lf 1130500274499485732) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 3187075) (lf 891809490222497840) (lf 3187075) (lf 3187075))) (node (node (lf 927837191354318982) (lf 8264952087519248678956) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 3691421747) (lf 1080969471202246720) (lf 3691421747) (lf 3691421747)) (node (lf 8523604059) (lf 5460866824533992112136) (lf 8523604059) (lf 8523604059)) (lf 3178833)) (node (node (lf 119857371906194) (lf 1026919677798301748) (lf 119857371906194) (lf 119857371906194)) (node (lf 1144019871287591070) (lf 8855446078252865290324) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 1108016365720617126) (lf 7453277316283856453644) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 112159246712908)) (node (node (lf 8338730055520019054755) (lf 864793387331960886) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 57730333745223) (lf 1130500272620437512) (lf 57730333745223) (lf 57730333745223)) (node (lf 132507124990128) (lf 7305703369191469744150) (lf 132507124990128) (lf 132507124990128)) (lf 109963645616186))) (node (node (node (lf 1237127) (lf 8264952078723155656732) (lf 1237127) (lf 1237127)) (node (lf 1062946280693858444) (lf 8265096210403906191418) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 5906276434) (lf 1130525563401519142) (lf 5906276434) (lf 5906276434)) (node (lf 3260685) (lf 12348883024) (lf 3260685) (lf 3260685))) (node (node (lf 11879456905) (lf 8043618180232095678508) (lf 11879456905) (lf 11879456905)) (node (lf 101716973740181) (lf 1008916274808094792) (lf 101716973740181) (lf 101716973740181)) (node (lf 53332690018385) (lf 891787498379329544) (lf 53332690018385) (lf 53332690018385)) (lf 3285391)) (node (node (lf 2214846487) (lf 7527172400960118521908) (lf 2214846487) (lf 2214846487)) (node (lf 106115221553312) (lf 1008926170412744794) (lf 106115221553312) (lf 106115221553312)) (node (lf 60480320978986) (lf 972854492306014220) (lf 60480320978986) (lf 60480320978986)) (lf 10469425180)) (node (node (lf 15369412773) (lf 1026926274868150326) (lf 15369412773) (lf 15369412773)) (node (lf 58829979639883) (lf 1130493675819008012) (lf 58829979639883) (lf 58829979639883)) (node (lf 2023635) (lf 828753601639006240) (lf 2023635) (lf 2023635)) (lf 123158724870216))) (node (node (node (lf 42334217805837) (lf 8412580074508629049372) (lf 42334217805837) (lf 42334217805837)) (node (lf 11745452199) (lf 8855473085556978401338) (lf 11745452199) (lf 11745452199)) (node (lf 8120901717) (lf 138000521101360) (lf 8120901717) (lf 8120901717)) (node (lf 3178785) (lf 8191327250706466537534) (lf 3178785) (lf 3178785))) (node (node (lf 29139004465157) (lf 9371846803936382615596) (lf 29139004465157) (lf 29139004465157)) (node (lf 12886417588) (lf 9372026963314640552008) (lf 12886417588) (lf 12886417588)) (node (lf 7181492323) (lf 7453151215494289850380) (lf 7181492323) (lf 7181492323)) (lf 17046757502)) (node (node (lf 1318945) (lf 8043735278220454035508) (lf 1318945) (lf 1318945)) (node (lf 15369609411) (lf 9371972933313251541088) (lf 15369609411) (lf 15369609411)) (node (lf 62129856897071) (lf 6494001592850987663380) (lf 62129856897071) (lf 62129856897071)) (lf 112161729380396)) (node (node (lf 11879637157) (lf 1008918473160097846) (lf 11879637157) (lf 11879637157)) (node (lf 5369339978) (lf 138001058529300) (lf 5369339978) (lf 5369339978)) (node (lf 8121147447) (lf 891802891542118436) (lf 8121147447) (lf 8121147447)) (lf 125358553464916))))) (node (node (node (node (node (lf 286725) (lf 139652204838996) (lf 286725) (lf 286725)) (node (lf 12416508041) (lf 1144026463994478646) (lf 12416508041) (lf 12416508041)) (node (lf 15906480269) (lf 1130534358286712852) (lf 15906480269) (lf 15906480269)) (node (lf 974903) (lf 828759099599880230) (lf 974903) (lf 974903))) (node (node (lf 81000834017453136196747268) (lf 9371846795140289593372) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 16040583343) (lf 1144016568390189114) (lf 16040583343) (lf 16040583343)) (node (lf 66526963769429) (lf 138001998348358) (lf 66526963769429) (lf 66526963769429)) (node (lf 3227941) (lf 909835983359918150) (lf 3227941) (lf 3227941))) (node (node (lf 117108525670547) (lf 954857686116761644) (lf 117108525670547) (lf 117108525670547)) (node (lf 3959832618) (lf 954875278302806092) (lf 3959832618) (lf 3959832618)) (node (lf 15504007331) (lf 8781316788803793485836) (lf 15504007331) (lf 15504007331)) (lf 1144008871808172039)) (node (node (lf 10625756967207516225552) (lf 8855392017465150701620) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 14295834757) (lf 1080987063925211232) (lf 14295834757) (lf 14295834757)) (node (lf 110620845065368920025317422) (lf 828755799856988180) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 11543707692))) (node (node (node (lf 1335443) (lf 139653278580836) (lf 1335443) (lf 1335443)) (node (lf 90068884478223274941366282) (lf 123153356161078) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14966972615) (lf 1130496975696117792) (lf 14966972615) (lf 14966972615)) (node (lf 69826908110942) (lf 972878685991010346) (lf 69826908110942) (lf 69826908110942))) (node (node (lf 81605370723245044590002182) (lf 9371972895929856196636) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12953460909) (lf 981890279936835648) (lf 12953460909) (lf 12953460909)) (node (lf 14967070923) (lf 1130534361642156102) (lf 14967070923) (lf 14967070923)) (lf 3309873)) (node (node (lf 10134634630) (lf 1080958476085968940) (lf 10134634630) (lf 10134634630)) (node (lf 106115691405487) (lf 1035940072535146572) (lf 106115691405487) (lf 106115691405487)) (node (lf 131407143526599) (lf 6494001588452941152268) (lf 131407143526599) (lf 131407143526599)) (lf 105562176946240)) (node (node (lf 2885984291) (lf 1026919679140855860) (lf 2885984291) (lf 2885984291)) (node (lf 127007486189767) (lf 1144040757646000230) (lf 127007486189767) (lf 127007486189767)) (node (lf 1974385) (lf 1071938082557263892) (lf 1974385) (lf 1974385)) (lf 13690830902))) (node (node (node (lf 11074117765) (lf 8264916049926136627228) (lf 11074117765) (lf 11074117765)) (node (lf 26391299309580) (lf 7822284280641524072506) (lf 26391299309580) (lf 26391299309580)) (node (lf 6107603027) (lf 1130525563267301412) (lf 6107603027) (lf 6107603027)) (node (lf 3318163) (lf 909831590682116158) (lf 3318163) (lf 3318163))) (node (node (lf 5435957261) (lf 9371756731943835041836) (lf 5435957261) (lf 5435957261)) (node (lf 12148170915) (lf 1144019866925072448) (lf 12148170915) (lf 12148170915)) (node (lf 140202833862863) (lf 7305586267904576503816) (lf 140202833862863) (lf 140202833862863)) (lf 3342673)) (node (node (lf 18143888187405) (lf 1144013269854765108) (lf 18143888187405) (lf 18143888187405)) (node (lf 4362584096) (lf 9371972926716181774420) (lf 4362584096) (lf 4362584096)) (node (lf 66528037642343) (lf 855785093665898508) (lf 66528037642343) (lf 66528037642343)) (lf 1026937269984591883)) (node (node (lf 10773132750418740527108) (lf 1008908577555300406) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 57729796874249) (lf 1130514566271811592) (lf 57729796874249) (lf 57729796874249)) (node (lf 974899) (lf 909828289865531414) (lf 974899) (lf 974899)) (lf 139650460008506))) (node (node (node (lf 9740205138888510980100) (lf 9371756723147742019612) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 7449485359) (lf 9371927876426256826426) (lf 7449485359) (lf 7449485359)) (node (lf 14564368533) (lf 1130507971483648042) (lf 14564368533) (lf 14564368533)) (node (lf 3244303) (lf 1071978769453793374) (lf 3244303) (lf 3244303))) (node (node (lf 10134659219) (lf 7822284272944942678060) (lf 10134659219) (lf 10134659219)) (node (lf 9002839869819446395028) (lf 1026930673317609544) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 53332622901280) (lf 8191327221019652587528) (lf 53332622901280) (lf 53332622901280)) (lf 3219847)) (node (node (lf 6375858207) (lf 900818888634728500) (lf 6375858207) (lf 6375858207)) (node (lf 1728707) (lf 1026940569861783642) (lf 1728707) (lf 1728707)) (node (lf 16175177901) (lf 675621313334919188) (lf 16175177901) (lf 16175177901)) (lf 123155772080156)) (node (node (lf 8412526040113556504708) (lf 918844280247222326) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 113813212455107) (lf 1130507969470382092) (lf 113813212455107) (lf 113813212455107)) (node (lf 1859795) (lf 8191210140623480274976) (lf 1859795) (lf 1859795)) (lf 13422755912)))) (node (node (node (node (lf 286731) (lf 14630715482) (lf 286731) (lf 286731)) (node (lf 12416589961) (lf 116555346772022) (lf 12416589961) (lf 12416589961)) (node (lf 5436465223) (lf 1130496975025029142) (lf 5436465223) (lf 5436465223)) (node (lf 66528373178456) (lf 101166210482214) (lf 66528373178456) (lf 66528373178456))) (node (node (lf 112711552966797) (lf 8412670146501176623132) (lf 112711552966797) (lf 112711552966797)) (node (lf 35737416605713) (lf 8412634137495366893632) (lf 35737416605713) (lf 35737416605713)) (node (lf 123159866671304) (lf 16845832296) (lf 123159866671304) (lf 123159866671304)) (node (lf 3260711) (lf 972886378143219782) (lf 3260711) (lf 3260711))) (node (node (lf 117110136348821) (lf 981879284820557868) (lf 117110136348821) (lf 117110136348821)) (node (lf 12550824107) (lf 981896877006602316) (lf 12550824107) (lf 12550824107)) (node (lf 6980149346) (lf 828744804203675660) (lf 6980149346) (lf 6980149346)) (lf 1026919680147488820)) (node (node (lf 106113677893777) (lf 8855419039062914973748) (lf 106113677893777) (lf 106113677893777)) (node (lf 15369609349) (lf 1035953266674679908) (lf 15369609349) (lf 15369609349)) (node (lf 140203907735783) (lf 7305703368091958116372) (lf 140203907735783) (lf 140203907735783)) (lf 116560312827956))) (node (node (node (lf 1089541) (lf 139653412798566) (lf 1089541) (lf 1089541)) (node (lf 102816082649251) (lf 125352379449398) (lf 102816082649251) (lf 102816082649251)) (node (lf 62127843434569) (lf 1130512368859136032) (lf 62127843434569) (lf 62127843434569)) (node (lf 140204310257855) (lf 891806190077001770) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 1695889) (lf 1144000075715657756) (lf 1695889) (lf 1695889)) (node (lf 132504104607917) (lf 1026926275271098432) (lf 132504104607917) (lf 132504104607917)) (node (lf 6510338139) (lf 1130534361910591562) (lf 6510338139) (lf 6510338139)) (lf 3162439)) (node (node (lf 14698143901) (lf 9372026947921477763116) (lf 14698143901) (lf 14698143901)) (node (lf 140200686117023) (lf 1144026463994839116) (lf 140200686117023) (lf 140200686117023)) (node (lf 135805726941351) (lf 747674510937079820) (lf 135805726941351) (lf 135805726941351)) (lf 981894678989979720)) (node (node (lf 12013838499) (lf 1035926878395613236) (lf 12013838499) (lf 12013838499)) (node (lf 1035937878814244998) (lf 1130480481410842632) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 62129454063665) (lf 738672809240461334) (lf 62129454063665) (lf 62129454063665)) (lf 15301640246))) (node (node (node (lf 1351813) (lf 774704905868115996) (lf 1351813) (lf 1351813)) (node (lf 97318390292621) (lf 8486367067296275890234) (lf 97318390292621) (lf 97318390292621)) (node (lf 14295916739) (lf 1130500274633703462) (lf 14295916739) (lf 14295916739)) (node (lf 3227913) (lf 104465953521726) (lf 3227913) (lf 3227913))) (node (node (lf 3288604689) (lf 954857684640120876) (lf 3288604689) (lf 3288604689)) (node (lf 837768498751226002) (lf 8265096218100487585864) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 1144037465621479630) (lf 828753600028393480) (lf 1144037465621479630) (lf 1144037465621479630)) (lf 3318163)) (node (node (lf 17594132365324) (lf 7527136372163099492404) (lf 17594132365324) (lf 17594132365324)) (node (lf 106115691389089) (lf 116556286476372) (lf 106115691389089) (lf 106115691389089)) (node (lf 62129454227529) (lf 891789697402585100) (lf 62129454227529) (lf 62129454227529)) (lf 1008926172358901850)) (node (node (lf 15369281699) (lf 102262634922038) (lf 15369281699) (lf 15369281699)) (node (lf 119310502125705) (lf 134699302060040) (lf 119310502125705) (lf 119310502125705)) (node (lf 64877763379250) (lf 101165136936982) (lf 64877763379250) (lf 64877763379250)) (lf 126456722931776))) (node (node (node (lf 13490069641) (lf 1026906483658768412) (lf 13490069641) (lf 13490069641)) (node (lf 4228243495) (lf 9371954898024021098554) (lf 4228243495) (lf 4228243495)) (node (lf 5973270551) (lf 1130525563669954602) (lf 5973270551) (lf 5973270551)) (node (lf 3178773) (lf 7969885257028256448574) (lf 3178773) (lf 3178773))) (node (node (lf 1237139) (lf 864785694508711980) (lf 1237139) (lf 1237139)) (node (lf 34638307680279) (lf 1035937872572366920) (lf 34638307680279) (lf 34638307680279)) (node (lf 123709958062240) (lf 6051198665889813790732) (lf 123709958062240) (lf 123709958062240)) (lf 14630838362)) (node (node (lf 14966595743) (lf 7822338320538517733428) (lf 14966595743) (lf 14966595743)) (node (lf 15235342531) (lf 119854821359706) (lf 15235342531) (lf 15235342531)) (node (lf 1080994217999302828) (lf 6125057704176870785044) (lf 1080994217999302828) (lf 1080994217999302828)) (lf 10469965852)) (node (node (lf 10847144912193109417990) (lf 1026930672914726966) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 981897982156300482) (lf 1130534357749841932) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 2007269) (lf 972865487422292000) (lf 2007269) (lf 2007269)) (lf 125358016593996)))) (node (node (node (node (lf 77978150488493595035746308) (lf 15033253984) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 101166211170440) (lf 1008926169741606966) (lf 101166211170440) (lf 101166211170440)) (node (lf 6375989323) (lf 1130512368188047382) (lf 6375989323) (lf 6375989323)) (node (lf 2089211) (lf 1071957877524906022) (lf 2089211) (lf 2089211))) (node (node (lf 918828892453732493) (lf 954848890963263516) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 11216124835161333678096) (lf 8043735284817523802176) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 15034163400) (lf 138001460625470) (lf 15034163400) (lf 15034163400)) (node (lf 3195179) (lf 999917870841004112) (lf 3195179) (lf 3195179))) (node (node (lf 954862087519248530) (lf 1008900882584829996) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 35738356244511) (lf 8855446073854818779212) (lf 35738356244511) (lf 35738356244511)) (node (lf 15369789605) (lf 7969714092754625363980) (lf 15369789605) (lf 15369789605)) (lf 119855827861558)) (node (node (lf 864779649745649808) (lf 8486511179185817124916) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 1026932878649868420) (lf 1144039658134257764) (lf 1026932878649868420) (lf 1026932878649868420)) (node (lf 140203907735727) (lf 891813891221798932) (lf 140203907735727) (lf 140203907735727)) (lf 126455917625396))) (node (node (node (lf 1409392645) (lf 16107110512) (lf 1409392645) (lf 1409392645)) (node (lf 102266125508770) (lf 126451891093558) (lf 102266125508770) (lf 102266125508770)) (node (lf 62128917192777) (lf 137999447556128) (lf 62128917192777) (lf 62128917192777)) (node (lf 1148555360443547838) (lf 7305766433879904206896) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 1433759) (lf 7379508371979579588652) (lf 1433759) (lf 1433759)) (node (lf 132504104607889) (lf 8855473088855513284672) (lf 132504104607889) (lf 132504104607889)) (node (lf 69825498701903) (lf 138003608305758) (lf 69825498701903) (lf 69825498701903)) (lf 3195211)) (node (node (lf 14698373279) (lf 954862082686631988) (lf 14698373279) (lf 14698373279)) (node (lf 1144019871287689390) (lf 8412724220483030745172) (lf 1144019871287689390) (lf 1144019871287689390)) (node (lf 1108016365720846502) (lf 7969759128750899150860) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 109960223457352)) (node (node (lf 15235080355) (lf 1144013269855191092) (lf 15235080355) (lf 15235080355)) (node (lf 48933703852103) (lf 1130493675550572552) (lf 48933703852103) (lf 48933703852103)) (node (lf 132507192107185) (lf 7305658333195195957270) (lf 132507192107185) (lf 132507192107185)) (lf 983094))) (node (node (node (lf 319495) (lf 7084360458003596869660) (lf 319495) (lf 319495)) (node (lf 1062946280693907620) (lf 7822320309438543102010) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 981901281160872082) (lf 1130512369261789222) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 3178765) (lf 1071965575314260038) (lf 3178765) (lf 3178765))) (node (node (lf 10805715085) (lf 94565113970732) (lf 10805715085) (lf 10805715085)) (node (lf 29140413874196) (lf 981894677983346760) (lf 29140413874196) (lf 29140413874196)) (node (lf 1144037465621381278) (lf 101164197412872) (lf 1144037465621381278) (lf 1144037465621381278)) (lf 3309929)) (node (node (lf 88521223348365) (lf 8486367063997741006900) (lf 88521223348365) (lf 88521223348365)) (node (lf 106115624272032) (lf 1144030862041350228) (lf 106115624272032) (lf 106115624272032)) (node (lf 13282196226605860044872) (lf 76972793921548) (lf 13282196226605860044872) (lf 13282196226605860044872)) (lf 123154362990688)) (node (node (lf 11611185285) (lf 954868679756480566) (lf 11611185285) (lf 11611185285)) (node (lf 58829040083011) (lf 1130484879725854732) (lf 58829040083011) (lf 58829040083011)) (node (lf 2007219) (lf 8781541974282720559126) (lf 2007219) (lf 2007219)) (lf 139650862661696))) (node (node (node (lf 614411) (lf 1144000075715231772) (lf 614411) (lf 614411)) (node (lf 11879702695) (lf 1026922977675739194) (lf 11879702695) (lf 11879702695)) (node (lf 1777753) (lf 1130507971886301232) (lf 1777753) (lf 1777753)) (node (lf 3227927) (lf 972881979022901310) (lf 3227927) (lf 3227927))) (node (node (lf 1728659) (lf 8265042159511796252716) (lf 1728659) (lf 1728659)) (node (lf 531458844581576742) (lf 109959216709704) (lf 531458844581576742) (lf 531458844581576742)) (node (lf 1859683) (lf 828743704692031500) (lf 1859683) (lf 1859683)) (lf 15435874315)) (node (node (lf 12819095703) (lf 918833287144243252) (lf 12819095703) (lf 12819095703)) (node (lf 14295834819) (lf 8486529217773582450784) (lf 14295834819) (lf 14295834819)) (node (lf 62129856929871) (lf 7453223277486374420500) (lf 62129856929871) (lf 62129856929871)) (lf 102266124582956)) (node (node (lf 15503581351) (lf 109959216431158) (lf 15503581351) (lf 15503581351)) (node (lf 119860593516738) (lf 1130496974890811412) (lf 119860593516738) (lf 119860593516738)) (node (lf 8523817079) (lf 7969786163542802956324) (lf 8523817079) (lf 8523817079)) (lf 139651667968076)))) (node (node (node (node (lf 1597573) (lf 126459138850916) (lf 1597573) (lf 1597573)) (node (lf 32438747504683) (lf 119854821228598) (lf 32438747504683) (lf 32438747504683)) (node (lf 7449862223) (lf 137998776467478) (lf 7449862223) (lf 7449862223)) (node (lf 2007277) (lf 8191327237512327004198) (lf 2007277) (lf 2007277))) (node (node (lf 385035) (lf 9371954881531346681884) (lf 385035) (lf 385035)) (node (lf 132503030849709) (lf 954868682172563520) (lf 132503030849709) (lf 132503030849709)) (node (lf 6308978770) (lf 1130514570432561222) (lf 6308978770) (lf 6308978770)) (node (lf 3178801) (lf 1071975465952804952) (lf 3178801) (lf 3178801))) (node (node (lf 3691175955) (lf 1035922479409578028) (lf 3691175955) (lf 3691175955)) (node (lf 69823350956079) (lf 8855464088253328293964) (lf 69823350956079) (lf 69823350956079)) (node (lf 61029942616135) (lf 7453223273088327909388) (lf 61029942616135) (lf 61029942616135)) (lf 900822189115768890)) (node (node (lf 1008911880453079184) (lf 9371954894725486215220) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 1630279) (lf 1080990361923174502) (lf 1630279) (lf 1630279)) (node (lf 1144046262788341934) (lf 891794095449096212) (lf 1144046262788341934) (lf 1144046262788341934)) (lf 139650057355316))) (node (node (node (lf 10000343173) (lf 774704901438930972) (lf 10000343173) (lf 10000343173)) (node (lf 26941055131661) (lf 139646433312822) (lf 26941055131661) (lf 26941055131661)) (node (lf 101553901350691461298454544) (lf 138001058660388) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 3195139) (lf 972874282441506864) (lf 3195139) (lf 3195139))) (node (node (lf 1187857) (lf 8412526040109193527340) (lf 1187857) (lf 1187857)) (node (lf 3959857203) (lf 105561170198592) (lf 3959857203) (lf 3959857203)) (node (lf 105785658228184424664121374) (lf 828743704423596040) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3211601)) (node (node (lf 119859250970780) (lf 1035926877187260468) (lf 119859250970780) (lf 119859250970780)) (node (lf 1144019321196232862) (lf 1008922872817385556) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 9076870067985174806694) (lf 792710505600253964) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 1144026464598868044)) (node (node (lf 1351717) (lf 900822184887795766) (lf 1351717) (lf 1351717)) (node (lf 48933166964745) (lf 138001058430984) (lf 48933166964745) (lf 48933166964745)) (node (lf 16175186096) (lf 792716003158392854) (lf 16175186096) (lf 16175186096)) (lf 125356808634426))) (node (node (node (lf 1368199) (lf 8412526031313100505116) (lf 1368199) (lf 1368199)) (node (lf 1433647) (lf 954865383637680186) (lf 1433647) (lf 1433647)) (node (lf 48384216547348) (lf 137999850209318) (lf 48384216547348) (lf 48384216547348)) (node (lf 3293453) (lf 999917876880851032) (lf 3293453) (lf 3293453))) (node (node (lf 11879587985) (lf 837764095804915756) (lf 11879587985) (lf 11879587985)) (node (lf 99517816152213) (lf 8855446071655795523656) (lf 99517816152213) (lf 99517816152213)) (node (lf 53332690018337) (lf 7969885227341442498568) (lf 53332690018337) (lf 53332690018337)) (lf 3309935)) (node (node (lf 4228128799) (lf 7822320306140008218676) (lf 4228128799) (lf 4228128799)) (node (lf 1597507) (lf 8855446081551400173658) (lf 1597507) (lf 1597507)) (node (lf 60480320782378) (lf 1071933684510949388) (lf 60480320782378) (lf 60480320782378)) (lf 105563585773596)) (node (node (lf 15369281669) (lf 1035933474257109046) (lf 15369281669) (lf 15369281669)) (node (lf 58829979607107) (lf 1130494775330652172) (lf 58829979607107) (lf 58829979607107)) (node (lf 2023603) (lf 855785095008075808) (lf 2023603) (lf 2023603)) (lf 125357748158536))) (node (node (node (lf 80999653353768227677749252) (lf 864776898415689756) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12819226795) (lf 9371981919621785370682) (lf 12819226795) (lf 12819226795)) (node (lf 6510288969) (lf 1130525564072607792) (lf 6510288969) (lf 6510288969)) (node (lf 3211553) (lf 972881980096708670) (lf 3211553) (lf 3211553))) (node (node (lf 46732801187861) (lf 8043735273822407524396) (lf 46732801187861) (lf 46732801187861)) (node (lf 1531963) (lf 1144024264971583560) (lf 1531963) (lf 1531963)) (node (lf 15504023779) (lf 666609716033650700) (lf 15504023779) (lf 15504023779)) (lf 900805696441352220)) (node (node (lf 53330676293661) (lf 8265096207105371308084) (lf 53330676293661) (lf 53330676293661)) (node (lf 15369674947) (lf 1035951066711900256) (lf 15369674947) (lf 15369674947)) (node (lf 69826572574767) (lf 828753600833699860) (lf 69826572574767) (lf 69826572574767)) (lf 116559775957036)) (node (node (lf 12416508069) (lf 1026932871938015286) (lf 12416508069) (lf 12416508069)) (node (lf 5167988748) (lf 1130507970007253012) (lf 5167988748) (lf 5167988748)) (node (lf 8523800679) (lf 891802893152731172) (lf 8523800679) (lf 8523800679)) (lf 126458065109076))))))
set_option maxRecDepth 524288 in
private def p29649 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1a3432086db18fa16a449085871f2b088453e4f939f1a05b461480d118f93dde30d86171eed3e360b98f8d1ed2313c1118f9d1f2a3e4a7cdc61b1f353e7630d807518c63e6e786827f1f2f009c11c4f939f1609c402b861b0c2e029c33386410d1a0cfc13f8c6303523e4a7c7c61b0c2e3e3c19b4f959f2e3e467998c289f1b088c7c58f69189e09c402b861b0c32185c7af8be31e6e01cc63183371f223e547c680a7067e02ec7cb8c291e7230440b28f4f18fe3e660c984d49f2f057479c8c109f2b06a413880570cce19043468f9383da14846404f918c36185c19b8be3018630a47c7c34f18e93e36039815b02da029c0618c289f17186420c841d18f331ec5938c789f13186430b84d89f0f16b42d58cb2925f185c490892f124d3e160b6833e925f16044974f8380ea08fc062800a9f032c9c6514f7f8cee04827bec065000a04827bdc07f052619647bcc6e70d413dde1ae83369eeb3dcc0534f6f9ede029a562c6e30ced2ade30b8ac5157a160455b4f738cee3dc637186669edf19a47b6ced502411a9e32386a69ed700241d1400b84ce18641498f290d3e002c02a80590c7a303c60b8695164e089c2ac8c189ed30a0c79f4f6782e60cfa7b2cc3f047a31927b0c055006a03247a6c0651e63029c791cf230c950cee30d81b30471088e1118c830c36185c7a6833684470cec111861d0c360a2c12b8f2184fe3d82217c26300ae186c30b8f171e510cee217815b0676088c1288c7300ea094c641826102f632e478d8177184201540b68c39019e029c331863d0d3e08ec149861b0c2e3c5e1a08336885f186c30b842f05060cfa217c42f028a3c5c6488f2118720d3c0cb4f218676088c1298c8304a231cc630805704c201d411d861b0c2e3cc419b83411e41237646e86889e67054c7a7442f9e6610bc7b28bd2885f0cec111825118e63d241418c6104a6320c13080750c36185c19b8341085d3d961068c909ec71b94344433b82e6088c7af82790c36185c7a6833a9ec308e401386a49ebf187430d825904ba09fc7ad4f5d84ba3d6e0d682389eb3108c26c4f578dca1aba7aac0a70cc618f435e84af0871088e1118c909ea719f40c14f518302029c791867c9e9f186c30c813e9e9718f432580648447088c79fc1731e911a960b98f0c8447088c79b8c7300ea186c30b80ad04be0a0c13c8c61190608f411f8c4b17de011c0488145066e0d041a78c39085e08345e9464381ce048a217c0cf1e62015c0c0867d0d021a0c31e86410c86198c32786a5014e01ac14b842f19693cd60f58f1f8cf21b74347490d82420194471c67511bb1b9432547078cfe1c0e37386708447186c30b8173066e186c30b833f06823cdc63986190c361c1c46e890d04461c0c79a80751e3d1c1e79a8f3718e601d430d86171e7e1c1c471892b044605cc79d83411e963c7e05d827919063c7c61c834f19213d2e79b8c731e7e3d2c7a6c34d19213d2e1a08f3718e6186c30b88e31256088c3838f3500ea320c7a4817b02da32e461c8f1b019e3ca279bc61b1e6d3cfe03a8f3b06823cfc79a861b0c2e0cfc12f828304f2318464180571e433c8465a4f498c363d1e30b833e9e8b19ec0d481eb1e87191c3484f4189f6156a79fc17b097a32e279ec691014e191c3354f3b8c36185c19b4f398c3618647954f3784fe08d279acf311e6730e4648861b0c2e0d3c19b4f3182b6186c30c815d1e563082797c1a903d53cb626c8cb89e5703bc0a14f2985263c9e0538f258d3e3c8e37286629e43186406982930d3e18f433180a7081a103c78c4f1f8c36186430b80cf05261a7c352863d0c86198c34180a71e3632e426a84db030a051409f4f1d808a024278dc6190836105c78ccca7164e32ba78bc61b0c2e02ac78ac0ad067d3c4e2ff86289e23120c3bd4f0f83ba2c92786c61b0c32050a785c42709b13c262fb86108673109c2764337867202dc19b4f078b1e18d20dbc5530c1d06d60da81b70bd9375e6eb8db70a423752782c5f70c553c0e14583449e03111422f4eff836200b277ec6030c553bee0bf83469df303dc07a85ec9def064c27a4ef58a1217b2152c2b7054a02f2284c02700521422779c1bb050208ca778c27f04613bbe13e82329ddb180c18e82f69dd711ec774c44508b93b9e00d80290729134e1b584d2964f10841b583f6964b17cc17d82e2963f2c7c59285410a9a2c9a592cb2d0a862c9258fcb21163e151c58e4ce39dce338c1dc8cde9dcf3b6467283bd19b93b9614a86891dc71b9434f4ee181563b7e05784d08d571b943554edd8c2e188276dc0af0172066276cc3c3076e33821d5c06107553b5e02d80db00e13b5636e86789da70b141714ed1816a00b20d8c1af036217b2767c06108420eaa766c42307ed3b2e2dc85c104f63b2621580bc9d8f05bc2684ec581b605ac0cc46c981b6016c1e8807083431b94364419b834202ac0cd4a838c2e186c5414ec38dca1af2269c42107dd133e26980b9099d3b060f281d300593afe1ec849c9d7b0a0411a4ebb836608c275cc56d0c413ade1ec84a29d6b14c47534eb381ee04f2758c48108fa2cf2757c5fd0c253ab6227845100593aae30985c705a515e62bb8579014d3aa6160831506013a9e0d9827d03f53a96257844909392a26240848315112ab6240848313d92a2e556847f15153a8e21984371631) (ReplayFast.packedGroup 6 0x40479f87c10c2e246449382a7156b24ac19188d6924f185c493831506462b02493c617147e0c644f049199f5e0a2c64d83450bc2174c104861d0a36246410185d90c2e23b455782ab05362af42a08f991569246615382b3124e24642a689289f5f1f0430b8faf054e24ac7d888d69f5f1f0430b8faf13c22b047d8c32319093ebe3e08617190a0c6418a8a3e9f3314dc29d84290b453e5618e89cc9f0f064c1ac410182021f0630d87c09f0b180461bc4b30c5519c620b841b082230dc64a466f8c3608dc11a8027016e3c32080c1010f660c8c182c61710690b0e0b48f32843f150c308410186060c1416182c1057e087c3388f3f04762f047c28be71e72305406a8fa302a630b40ae8f7717fe015409086750cf21b9436e866f0d1e0404797803b18aa08046204f85848208fc620820b18ed19c679f8f85185a05a47998be7018219c27c2c0c90ce13ce60b88f388ce33e0c029823b00ca192c32686e50dce1a243388f2f18aa04045f38241047e31040fe8c768203186430d8f7717fe04040a2813f028202ac00d80909eef186430d8f769f07186430d803100662f9c5ff8f7781d205540a04f3f9e7e002e143827900153db6160832306053da615f83029ebf17842ec86170a7616927a4c28b0c2e187400582871e9202e479dc5c10b4510be20d8417085d3cde06a8fa2824701740bb81228b0b3db402b86690d1e029c2c281f098931b9434a4bdd98922f745f04f218c3231ac5938c689e2f1b8c3464c5f8242303a62dc0cb018a2eba624c243047e30ea490c681123f1b8c327464180ae3ef231ec55918b110be62c8b2718ad0bc630c861705e1002e30d861700160cda178c47109b23172005c42f1ed2190462c822312423e2c31e8f17189a01d430c8b2718ae10742ec85e10a7e3ebc60682f10c3a186c1a0834f184a057400585bb18be08842d5851f14f918f630c8b2718ae107460680551f5e099c30d86171eee0cdc0b68f85068202ec13f8fbb189a01d4053866318b618f42d6869f052d20a606980a6885f0bc4320822312423da430e85e10bb210bc2dd853710523f346564829837e186c30c8b271f6220a448f81d51f0e29f44d6892f857e0b4a414c619164e3ec478b882b0b5629fc1108c70885f0bc432089211ed2088c30e85e10bb216ec29b842f188a312478b85ab0a42095c61d8f95123d10be30e8215105210bc78b8257125e16ac2b98c71047a247a497c92f047a090c5f080d5007a101404a4f178c36186430b8f16885f069402b82670c3a3ed4656842f03da247c2d5868904ae18f413f869f1f0a0a540678c309053016c30c8b27195a10bc2d5892f1ebe035401e83cd00e110be11d823d1e6e31aa178c61b0c2e0cdc3208f8b0c36186430b82f1085e306478b8c0e885f0bc43208f690446186c30c86170bc217642178b270a7e20a46268f1784fe08e401583f7194b02e419f48298c322c9c652827f18d214944144ca58c322c9c30d8617067e02e40bd83f7005608e46348b9f88e231ba217c61b1e4231aa178c64105e232241788f771f0a02ec30c83f700521a92178c0750c823e2c4908f690446187430c85e10bb20d3c2dd8537173e3f0c7cc842f02ba32b406782f1164e10746524c378c322fb65938ca0973f186462c8c5f164e16ac62b851f173d2ade06780cb176919064908f6904463ee47c18fb70ab219040678f3b069e10ba320c2231f6e15647e48f831f72106403b892104ce3da4178815b02ba190411f842f069e18742f085d90b7614dc55b8291173e14847998bec956f185c55a8ab70af62b02320c1a90c36185c11386950c7a1a7c78b8292885f18742f085d90b7614dc7cc8c3685e3015c133861b0c2e10bc053823d0cc6199c31e86410d3e1a347c68f2f05e20cdc1a082fb052e15ec16989b69f6f088c4908fb91f6e3cdc7b4861d0bc217642dd853718e23f362d58fcb8a4220aa7dbcfc91f063ee402b8223083201dc49082670c3a08ec7af8fb704ae08346388bbb0b56032c793815b02ba3ccc6134fc99f72088c7c589211ed2186c7e48f21181d3f262ac8fc29f8f1a5c7e2cf7905293f0e30e85e10bb216ec29b8c1f1f3316ac2908b9e9f073e2c6098f771f0a02ec0b6861b0c2e0cdc7c181650c32185c7cc8c8c9f073e2c7bb8f8504fe186c30b8337068205b41118419124231947c18f3317c92f7611e8bdc9f8300fc76b4fbf8c2e28fc51d857b14653ef601980649f77186430b816518ba3e667cc8f4e9f73088c7b489211f6e31342ac861d0b76317c2d588309f6f186c7904f858c36185c7c24fb598b2149464f4fb38dce1962793cf2705293ec6292852119493ebe0698c5a9f5b011c048468b80ea015c0d48f8d044e1a2c7d5c6e70d2d3dc67b8868c9f53064c1ae4fa780ae3e327c4c4271f113e5630d8f95173d247e30b891f124a15d44974fa58cc61b9432b4fa3807a02427d0c84b10c2070c4504a7f8c36185c53f857514f53e7e20c841d193d1ad635a8649814e192433646478d121a4431e86470c961acc7b54f9d8cce029a7cdc0a70cc6199c31e86410c961ac47b5cf6b00d13e4e37186b09f1f068c11c4f8d835207b27c5c1771903017409449219f1a24845de80c91f1e30a2490cf6904463e4c7cd8c75189e318c0d48f8b04e2015c30e861b0bc2176410685bb0a6e320412b852103da)) (q (ReplayFast.packedGroup 6 0x310e30c8c45164e11c46214c3b9f2a31940ff8c3a985f193c0b98c1519223e546178f6b88e23c82648c619192a2c9c5394c2f80ea3054327816902b618641358f6118622c9c2388c2e982b3e54327810102d205cc0ad8077182a15646338c2704e631940ff8f61187530563278c151ed611c46258531188607fc6434c4b989607fc6484f6b817202dc058861703f616940d58c4a982b01dc7ca864f02d205cc0ad80b9016e185c7b585a500ee3e542388531192630bc60a8c689ed7327461c8c73182b09ac7b0464f813e04040b4817502e63ce40ad8053181a302460a8c1d1f2a03247ec8c0f00ea09ac05386630cce1b94371864b0d623dac60c85590c9e30827b5c0b90c321c461b283f68c9f02e405b80530c2e1694298851d182e307c1e08f6a8af3138421f409f82d205d40b98f3902b602dc029809f0af2302460a8c1d019209bc7ec864f1fba029c33386e30d1a02dc30d8f2f03d63e3c607464f9e7205cc2bc8c1504de05a460480c9013e0404029835918220d0c3888a648af305a403185790c9e032455b8c288c9f027c0ad864f1e3f09bc38d490d816e186c79781eb1f1e309a38dc0530e521b3c34881eb0026001c4864579813e05d40ad80b700a6186c327826f0e3615e439486cf0d223cbc0f58f8f18dd1ca602986530cf63df238dc64f04de027c0b4815b016e014c06480c117b63ddc7e78bf3184e03947978f1f024115e6327826f013e056c05c80b700a6185c2bc86dd0cd21a3c0f581ef001e147405385a50ceb107c78d45798c9e09bc04f810102d2056c05c80b700a6185c33a8fdb097a1c6c39482ab0b46290c61c85730af23dc67b881ee8e53185c30d89d10cde236c1108c268ceb1a0c33c864f013e05a405c80b70c32185c5108fdf0c4a276438e82b30b4630e2327c09f02e605a40ba815b00a6186430b861b1f0630b464c80c900ca192c32786510dca1b8c36e86750d023f6c0908a2101c612cc3944fdf8c32185c30d8a21063227127edc6830cf2056c02986190c36048407184af0e5305040a281828e3b056c02986190c3604840c080e31fb5027e04f810102d205cc79c80530c2e186c6048c15019209bc7ef83591fae0d0c532871d06461ca2532cf3902d230240b98c15068605d460e8fd902b602dc30b861b014e3ca4331823b0dca19bc34f8c0f052e08842d38a6514a93f7e79c8fdf17b200c40ba8c1d1fb205cc60a826f02d23024064815b00a602dc7ee8f4c9e973d2c3314fdf9e7205d460e8fd902e630541378169181203240ad8053016e3f7405386630dca192c7bb8fbd17e13f7603a8073181e3f3c5ec4fd98c32105c20d8c19164e305a04fc16902e602dc02986190c360bcc7c18c2d01920194325864d0dca1b9c33186591fb2027c131826918ee319c3378fcf047208ec5f3802700fe3f6e0a281409fb305cc0b48c2d019205d464c815b00a618642388c93164e325403b8417014d3f5e63b82f318211a6e367869a9fab039c7e84fd384f616927ddc1ad1f753f4602e817902493f3e30d824f04693e967d280a69f9b19940534ec3814e10fc76186629f9309ec2dc42c38192030461282c317bd3f160728f3918193f0e1bc8ec09f77186c12682369f7324840c04f998bc2176430b8f989f6f014c060807f00ce3ec648f865a9f5f1124257849e963b2d941ec8b1c844b01d41124fad84ea08e27cac61b1d412b1602980c902ba06040908ac50d013cfe36386ad0cc13c8e34d86cf0cbd3b8e06c82531f59192632486c69d4306cc13e8238957b1e6455ac80101fe1db2541c6cf0c89299679c8617017205d42d18c1d0c4a308250dc3bb124f029c79180669233006c01e815902811f0636e86688d2b19ac053433b9e723052182c2bf05a9040630c86170c3604043e08f3f1e720c1463b8c1500aa1a5461680cf02ba249c05b80b902ea326448c8c6704720cec0158c5507ee098c64a8077082e3c9c2d385a314352466067861700ea098448c8c9d0b4616942d3851d1e4e1a2c20d8c550a62324a48cc41f1231249e79c8305182a1a54616815d00aa31dc30c861b028604fc013802901d205645328c67124e2a0c64e8919081610641fb8c949233098403a80cf12312a0e60a8a6d14f710ac2148c9914e711c46494a6d8c2e187479d492798ee319c1308075019e186430b80bb07ee3254493828518aa1a2c0d4851d044e167434b85a71f89249e63b8c6704c201d406789271939299679c8c1502ba033c02a86190c3619bc11c808f0176097c14083f3193a325403b8927883224664938f268d2b0c1463b86190c3605a40a1813f1e66009c074814517ce2ffc03980c5006e01fc32c86570dce1b943508695123208e412f8281052a286e64e89278b5a325a48ccbe700e631dc6338261044e06a40d38c55188207fc64248df98ee186430d834106b205a40a1813f1e66009c074814517ce2ffc03980c5006e01fc32c86e70d420a4c12f82610472319a182c6190bc2176430b861d0c36249c46f891906aa0d640b48143027e3ccc013819304b2097411c81ff03b202ec140853709aa16ec1828a650c320c8c50d8a3d144a28ac5198fbf0962150c7504a658c32186c5418a65150229b45398a7b0962150c65b49278682186c4938f951505294634a8ee30525246630d891891bf185c30d8ab511bd24664938a508f83) (ReplayFast.packedGroup 6 0x1af421d843909b613845318221010a2db42b98c3998723ccc5f74b6d8c32185c2598b6c9eab3fdc1cf85d90bc214fc62580530c2e32e46378c5d183a01d429281a90b0b0bcc2c28a388d63312c1dd80cd00a61ac464e80751ea93276639852518991ac61cf85d90bc214fc62580cd00a6324403a86b09923185c6398c4d181e18941798a388d63029c33186670dca1b8c35e86b1193929ee00286190c3609ec53d827b000a186430d9005200232447f5500188563fdc214840b186609ec0298c6900ea09ac05386630dca192c8014c91885610948008c911f2a10ac7fb840b016a30cc13d80050c32186c79c8143004e07ec28e86b504d63c6a648c42b084a40042158ff7081609ec00286190c363ce40a18027047232441358fff84de3132648cc3319221ad253dcf4f028600840748fff14f60cea802cf4f028600840748fff9ffe02f2619c005019203040668c331e662faa801c00500a6186430d814301d23ef4600500199563ce478f4fff81b2037c0ac4ffd9eae192a7cbc0050c32186c7cb8c669fd73fac7fdcf3908e2306a634c0050c32186c7cb8c689ff3001430c861b18d63e5e7cb81429fef058c0b38f3918391ad602980770d6a3e7a7fac4d91931193e32e864e958b18645624ff399422c9c654463d8c7a318263cc61918f13fc630c86170b5a18945b94f3b8c2e187479d4c7f98fe11c46084fef8b82167a7f6ccb5085232827f5c42b1961299e1b083e494c7186430b861b14ce12cc5314f719ee2029a7f4c2691e5d1ade37386b69fcf09d405e406980a6029c33186e50c9601a40038aa8992332442918c5d08e230327f2c61907ed047e01883fb0102196437386bf023d3f8e02f827701791abe14286ae9eff014c7bf4ca7884e10ac6534fb5877632a260acfb518293cee1428f3a9fc310ac65a411f8c32185c1dd811f08711c6e179871a9fbf09941378c4e9fbb10ac26c4fcf84ea3f3a79ec6070b9d32761dd86191f8a0d7c2578f3d07e9088e1118c9c9fb700c40414fd9923e1a6217ac0cb082a0bd27cfc40d00a60d847cf4fc580a63e7e1dd83a29f37032c0608be29f1f03642e04f818c360a0411c802b0c3210941fb4f7f8a3a2aa2792cf2519713df62388cb08cdb19b40534f75881a32d27b5cc4b1ed53c6630c8f189ed7319c1368c9c9e970eec0334f3d87f210e2792c47118413c7e2388c1887cb15641f24f1b973e303a625c26b189532de2708ec29947247c36046af8c2e1aba648ccb708e2307a17ac3c100a63e6a177c2f505de173a647cf9f194e10546574c8d847a319a643c663014d30ee61a826518cd30560d48aa8949302dc30d81a3035229225facf25052d2f7e5ef827104e631525efcc6104de3272562cf8119552aa679e81ec94e70bcc78f4a498472309a32ec6190c2e186c7ef8315063a299a327c6190c2e186c4ec8aa90646292204fc053013d0c6e48f86a285870324035c05300d5047e26d84ce813f00d4032400582b602e405b86190c3605cc0ba8169013e193c08f80050586315462e8c25185e30ec626866f047208ec013802b02820fdc0a28c5900ee0c6c1a18fdf189e3f6c7e786dd17be197403f431b985e0b0c0c08ac50d063f1436e8bf50cba3ddc03f8bde800b193c05c80b70c2e3e5418d863b182a001231dc07500ee3daa002c31b1f2a047c327816902e6056c029863b18ce309c0648c87014e199c53986e3000a3dfa643cf95017202dc30b827318e61694298847118d129ce0b48f95184e03245ed463b8c76047c327817302b6014c53980051f0604841358f74988f014c7a64c3584d6098463b4a738636193c0b9815b017202dc02986170c762f6c053826b04da32742d2853114e52f6e0298f4a8e3b2f6c7bb8bf28c7705a406480cd18650c6e7ca811f0c9e05a40ba817302b6014c64c8c3518de032403a826b0636029c33186670dca1b8c33e86770e3a0d0c646820318fd0c6e0ba8619190e32ac5938ca3081e32c208fc64f013e05a40ba817302b602e402986190636317464c8c351f2a03246378c8d00ea09ac0ff8c47006a069c7b080650c961b9431d8c8719560fdc1af811f002d321e05c80b70c2e105420c8ca319721abe29885a48637027c0b4817302b602e405b80530c32186c35782c318aa30942178c2f1876313433782390476009c015814107ee051462c807706361b9c32c807f17be3f3c627834304ca3ca218dc6650cfe029c18d81809877027c617842f02e63154161815b00a601d41358f4c985f00c40198bdf1eee2fd2217c619085d1abe05c80b70c2e1abc60ac41f0822106c78d85a50a623282357c16902e6014c60a86af0dca192c61780351876321c6164c3b985e00d460a86af0dca192c7ca816900a630ec6138c8781920192625c27318e530ee60a86b10dc6199c0b4815b00a6018c03a826b191e029c0648ab7040630a2617cc150d621b8c333816902e6056c0298c2f03fe30ec6208c2300ea09ac6434c2f982a1ac437186671f2a05a40b9815b18ca30bc03a8c8f188130be7ca8c65020202e405b80b10c2e18740d581fb03fa30bc64485591e76312a647c05304d630ac643c0c9014d310e1a18296985f02e405b86190bc2176430b861d164e3cec29a4c158c9e02e405b80b100a6186460a8c2f188606ac0ff81fb1912147459383f7191e321c1af83c10745))) (q (q (ReplayFast.packedGroup 6 0xa7c53d8c4b00a6185c1788c0318d600cc03a8bdb014e102c33a84d919550bc6217811f1f2a186430d8005028603a414f8a7b1896014c30b807705e2029c205841708323cb2178c1011f2a014c33186e50c960bc42ac8fbd17ed0bc633186e50c96014c7de8c06823f047c00286190c2e3ce417881631fee3c2c60b42f1853e10bc5ef8a7b1e72309c2178bdf053e0bc421684191ee910b633780770c32186c002814301c629ec79c8053014e198c33386e50dc6192c33b8caf085a14fc61780648a7f01dc02980a70cce1b8c34686630dca1a7c32b823b02020a5479485730cba2aa40f783d9000e06941798083181609445ec442d80a630445318c4e85e3186430d80050286038c79c8be10cf1047e217829f02020bc47ca8f3914f614fc5b686190c3600140a180e918960e7c64780530c7e047c6358c0300ea00cc05386630dca192c7da8066823f1864002861709b2312c0298077014e198c372867d0c96040430c861b000a050c0748f4f028a31c4216811f0ab230e41a181808c7f3ce40808c9d0c7a2e7c2ac8f248c7b18f4610453f98f6318c2ac8c8285e310bc1788ff717da161463842f1853e10bc5ef86190c3600140a180e3004e3ce453d86170d1e13642178bdf053e3ce453d86190c3600140a1802701c61a3c178842f053e2f7c79c86b114f60e7c647863f18fe19bc11d853e8d6301dc64e45d988e232aa29fc39f0bb2178429f805319223ca4793852514fe0c547b8463f9e7229ec30c861b000a050c01380e30d1e0e7c64780530c7e1ac4634807518291a3e30d80bb0472317a217c29f0d1e3cec3478bed0d1e001430c861709b20a7c3478a7b14da0a047ef80530d6a31346178c5d00ea10bc7a646b5853e1a3c35a8f39000a29ec30c861b02860084536828100523f7c6198c35076630040d4807500a614747bf8f8d082e1a4460e86cf05e61ca261ac71b182d30ce38d8c0e8d6b1a3c14f8f3b0d1e3ce45f6829f14f63f7c35a82810c7e309e62c8c018e3630625f6c0050c32185c26c8ff694f7001406480cb1f223e6a31fc361082a01dc7ef80051e72014c05386630cca199c37286e70dc6192c31f868d14f62fb4178c2f118192fb630c861b000a050c07480e31e72014c0d4801700662fc41798f2e94f7186430d8005028603a45fb864118991ad61cf8f5e8d1f0a7c00280530c32186c05d840b085610a46198ff70286009c074823913a21a3c64f8c0100ee00cc7a6468f853e186c05d8619000a050c013823913a203a42158ff70d1e147435a49d1986a30ec63146b58d6a32cc6368ca918fa01d417a468f8c2e18747f7442d9866014c5fb8c6d00663d2a14fc101000a014c30c861b14f60a7c19d822302863e0c014842d00ea09b42ac8c95164e0fdc649840b084630cc64b8c9907760594493442d853e3e5c13a8c66853f0014216829f04ee2fb214fc42d000a186430d829f07ee00a40a1429f994e29ec5ef842d000a186430b8bed09b20a7a33cc053184231cc630816305e63d14657429f84ea186430d80050286038c79c810100a6185c7fb8c6917c23c845628c59183206a431282f313a20484110867911b61b7414f868f148615cc0f84be18c32186c002814301c63ce4080805300ee10642ac8c4d181e0bcc09086790dba19a405380c90182309c7998be098d33fdc30c861b000a050c0718f3900a631cc65c8caf00ea19d433c86dd0cd231a40534ca7885a001430c861709b210b40028619194e0fdc656c0291e19329e53d842d0202001479c8bed04ea1ac46488559193b3c7c6554c919e723c92634c0c9018230e25f6c6190c364012216c1010c3210b45f68f9518d23fb463685591fe531a605d80b514f6186430d80050286009c0fd85e10bb20e7c29a4bed885a31c47fb80bb14f6001430c861b17be31a479c8143004e038c11c8bed1866317a638c0bb0202001430c861b1fc2108c65481430ab2009c11c8c6c98d310b47fd8cb08d6317642f0839f0a7e31bc64e8c90885b02ec05a8a7b000a18642f085d90c361ac46348ca70286009c07481fb085a2c9c29a442d8a3a3e546258ff7019a102c0808053085a0e9c6388075014e198c33586e50d9e192c36f8f1b0ab22b1465686250b52162a78dc0cd00a6301c65d8033078e019a638c61d0b72185c6398c6f18e218942d483c715f9329e3588c691fee29ec5ef8f1a98d302ec0808005194e3e242118c690ab2327a78dc0cd081602ec00280530c32186c79c8143004e038c11c8c5f07aa2c9c7908c57182e01d41798f6e98bf102c080805318be01d405386670dc619dc657855918b2298c60c4caf80a630845318c6098bf102c05d80531ff23134607807705e6029c7b98c5e8d6b0eec066840b0176014c35a8ff9180601d401989268d63176453d8585016a186430d80050286009c2f0839f017614d40fd45858c3602ec30c80050286009c11c80e31e72040435884230b0a2db60b18c21183218f62ac8c0e8b0b312c066840b0202014c2c28c9d00ea029c33386e30cee18f402985251842298e17981208b0b0e7c2ec85e10a7e033420580bb00a6185c35a8caf18b23fe460c81a900ea1612358cf390bb20e7c2f0853f0c3602ec30c80050286009c11c8c4b01c600a47a7814507760334205810100a63fdc21683f507f23d543588f1b00ea029c33186e50cae) (ReplayFast.packedGroup 6 0x26f41498221047619bc635408782023ce42e985e50c3a01dc2c28207041a288419d81691e663d3c12e814502a219bc17482f10392021c5ee82fd0682064c46f80770c32185c0b181ed1e52102c20b83dd09aa317417988d083db034c0628bea810f0bc430e825d144201dc30c8c4f17f22f8c61e8c631fae00ec12081a503d6234434883d90d9e197c04341c9944230346088c1f18162f645f88bdd034a031401b807f0cb6196437186e70d0e1a3435081c903da150414a433b9e72288403b861707be0cec62a8c2d18ee326c620815d04c6033c0d283db1e1a02dc05c8175193219c4554851d0a42169411143db834a098c03b810101c603a45ff803b085a2aa40f683db0d1d10b603b85210a46088c64984291436325a1efc3591e7228842c2807702023f7c32783dd07be0f6433281630cea02dc05586631852309461182f31492243434886cf0cd6191405380c50e3a0394216466382c63f7c79c8a210d5e3ddc33480cf0686029c794866304761b947d1867d028a0602357ca330e521abc1a18bdd1e511abe5f18c3d18c6090401c85d88ceb3ce45108fdf0cca186430d814301c603a433a8c2518462fcc17981a5007607ac347c01715061a4233ac6190c36050c0748f4f028a058c7ef8f39144219a406783431ea119a65108c4f17f230f47eb81a51e6a14fa332cf3918123044605815f019e0d0c794823b047a19bc6074585800a2f045de863d04ca0d642c2463d80ee05a47a78151028a3ccc79c8005177a2ecc62d8baf1762099402a8163006e18f403f86590dce19943588bc88c7b001411d823f0cde2eea31dcf9500b21c9460b86af0c79161603b8f39000a2ef455b8bb3176a01540b183430b0a05d45e68417014e198c372867d030e12bc3274585800a3ce45d9805500ee186430b8f4f028a060434186dd0cd2029c205841709b22f3229fc0e50241047e002811f040608145df442d8076005a08fc005085a161430c861b02d2050c0138b6d01be3ccc0808f390cea29b408f853f0c3a10245cf411f8ba63ce408081691e6619d456285e10416187428d8a6d05420acc08f8f9919121874204863b0d1d19d61a9820f0ce92db630d8fac8a7f186430d81430042040479c861d04f602f4204842b085214fc53dca7b0c9d29b65368c12958b00145df46758c9e001430e8bb9178e2ecc17983d9081219d2216c0050b0a3ce4080842d041e0d5c5b68fcf0c3a10245624a7f94fe193a5b6c42d041e2db25dbc0e90059246601f8918973f2e7c64449198c32186c48c4b9f8c9e18f41ec867505e631342ac8c6096db0d5c1788c890c9e3ce451081010c3a01dc1ee83d918ca304c0b18a6d0cea10247bb8c531e5e1a44367866b0cf6029c09080e517e60344602411f8c2e047a562c64f191229fe1ec8c1314da19d253dc3d90ce929b61798c528ceb19d44ea4a2180aa015c606442d82023ce400286190c2e186c5dc8bc7176a2ecc02b826f00ee057c179842d17a610642ac8bbb0cde3eec7e78275047208ec5db8baf004e030c01c85d91e1a0f640ba8a210c4a2f32216c07700ae001430d827b179210b420680a70cce1b8c3468a6d03e2068c0d48239177529b613d80050c2e14742d2842917a2148c5e24a6382d602f2519c0cf01862f8a357c4290d5d286e0d280d3081a098c02b86170d622aa4331851d0dca16742d2869f0b4e0a0464682949433180c2e74a01850216924e2c6010c5119d630b86750632281a4e0c0a70b5a2fd2414c243018a3ca23e0c05703d91ca630e861b1eba08d2366c4bf014e1f0436646b58cd2029a358c40d10511a3e30e85b9196a2fbc65d83fb163d19e602b82f31ee119d630c861b139a27141ec89c08c77185c31d8fbf0b0215cc521465d88923afa31dc619143228cc1ec8a008a7f14fc60c45d99f4a020a2c2cbc1041e321229fc5d9193d10be15180bc885b00145da80d117910bc6178826b04d23152178cfff18cd047e7cc859e801702ec19f4005823e002c30d80051e8e047a14fc279067d047e00280530c32186c14f811f18ee0cec79c814314f6009c01482f1192a2c9c1fb83f5192602ec205842508460fe47cb82391ed6088c64c807502ca10b405342f1823e0cec14f8a7b1f06040403b82f118aa3e5463389d10ab2088c2178c4702ca32642158f3a885f102c20a86af19250bc603b811f0676186430d8005028603a45ff8f4f028a0a7c53d8f830c821934373865905e205746168c971e662f9c1fd808085e30a7c08f8c770c32186c002814301d22ffc53d86410c961b94331826300ee014c30b80a70816105c7fa411f853e001430c8617023e0bc47ca89d10a7e10bc30c8b2707aa0014029861d0c36161478c8c791e42032c0a1807500520fdc1fa840b08460fe40538ca10b7a2b1433185ad1fe21b9435e84af0879161630c800500a6186c79c814314f600a407483f707ea102c21183f918fe161421680a700ea303c31d8c6e885b198c37286bd085a0eec31fc5ad087516160298c73180e32d403a8033143514fe2128f3a85e3186408f80050c2e0bc4217cf591fed0bc614f8fdf0c32047c59383d505e231e462b80cb1e7230d2178c11f05e21864002861b1e72050c01483f70b0a108c216cf7d18350bc60028425195a3f9208fc101085e047c7ca8f3916da10bc08f8f950c32186c002814301d2)) (q (ReplayFast.packedGroup 6 0x89263cc261034e08f41134c77883a147c1d14c758b5a0a5a639c171190131762108c5c98e305cc186827f066931be1868ef098db1574635c313043a0c42634c0d90129319e11085751c553196047815898c713e42884c6183aa0b8a08ec0e90275045e08e801b022d317e2ba862898bb0dac1d6439d8ac617021c9c393003e0e7262dc5e10c4131661b2839498af11342344c5583c20ba2627c2b30b7531362fb8c28989707741754c47839e00b2622c47709d9310e23e845e988315d42af4c3f83260d5a61ec5030059128625884a0987717dc3094c3985660d722e2c45f0b8a184a61ac44d095530ce2cb8595186330b42784c2f8b2e02f2616c191031602f2615c0df032d30a623b8612984f05f42784c25821e0ba2611c0ff029930860be814a983f11f43094c1d83ba0b8a60dc2bf060d30660d68232982f01dc03a8c10982b17d43094c1382fe052a608c4fb0ac1303e22384a2981b09fc1868f669817015c3598f931e863e7400787c09813035c05e4c0786c60f2c1d54c058092024a601c36107823002252c42702d22fe4252819109a130061d18ffd00cd2ffe01e809297fb05c4077813a97f312947594bf7815e02b42d14bf58b52147c2c34bbf80fe2efc0c14bf381ea0b1409d4bf18686057c0324bef82c60bcc0904bed81d205a40a8813a97d704ec09f80f70955274611e81a713a12fa62e8862097cf149c29685ec97cb17c4310436f86de0db42f648dd91ba1f02053c0a71c8d2f8e1b4839497c33b2c2764bdf8b2a18ca5eec64b17b710443504bd982da0cd25e9c0671f620202532c269035201d402b86950d362992531c05d14c52f4605b8196979b09b47ce4bcb8aca1882194c32901792f260bd8bb8978f045408e80eb05c52f162718438978314741d64bbf9f6619fa5dec7c1002a0e8a5ddc2630a4216ac2c34bb9850e3b225dac42707612ece0358ca308712ec64908182975f0d8c5cfc42707552ade271818295530d8c1d54a8b80560e5a544c2c106052a0e13185210b563b943e04a7f8d423d4a53dc105039a00b2519ca33066929b61b181ec94cf3c8c03f4a6584520bfc19a41e78a3a07b20d8c1b103cd294648f8066949317cc17e4a33850e18ca510c287143710a405e49d184c23f1c11349198c620a1c19e490d804e03c417281e691bf0bfc1a0833491a3247c035482986c60e622e9c075047a069c2e947298cb61a6648f833a86d30da41b385ec8d0f0af416941c7838e1a1c34c472584c61b8e062803904861b8a38ec43307f91b9e223845c8dcb0ed424b43df808a0f7a2e9c2610ba51b8e0398f7a8dc301cc41446df80ae2aa236ec0571ee10bd603b82f48c8f016432346d982ba3d822bcc4110af11b5e1328c4287cb01dc1f246d580ee299a367c0731f6d1b265448a8a8d8f103c7e246bb80e63f6a345c2690d151ac61e28ed880cf014c03341eb80ae07aa041c0730105089e03a8226874701641d1407f80e601fa0f8c05703e107be02b81ee8243015409043e180ee0f821f1c07707c502060398080810b01cc04246af886a0ff2114c07504511ab637186d48d0f1b8c34346738dc619ca350c6e5190d1a5e37286d88d231ab4370468f8d5a1b1a346c6cf0dbd1a0e36786d68c8b1b7434140178c8a005a032c0c900a60192344c0571fd119de30b8f068a3717bc28d42e78be60b9a174c5f305d119d602f8eb483f7017c0fd46398c2e18e231ac6170c6918ce30b86328c6f185c31b44698be211a2255c61909550eb603083ac80e3016c038412580ba0492172c5f305c90bae2f982ea85c717cc17143118c360c421d7c061075d0ec603083b08ce317cc769466b86d63b3a334c0430d91199e02f8ea68ccb00145e54663800a2f2232fc005178d19660028bc48c9f00145de4643800a2ed2320c005176118f60028bae8c7700145e045d9800a2f421efc15707bd174e52882268b0b15a431040659f7201920b5c16b0a7f017432144d581ce049e02e8126885b032c32043df81ae024c75c809087bb15b412b43db84ca033c1a18292825301740b5812887673de434b433b80a60192178c16f09d606620f6c061076507260b784d8823f13ac080c16f09ad029e70682f31b8d021e35686ba8077021c644803b010e321201dc0a702d23d3c0a88f3300ee3ce40438101023e0d5431e864f07ba0f640e48f9513a2304c02a816303da08045ee8c3f17fa2f9401d80c50bb107b608f808718e9072679c80870202047c1aa80a702d23ccc30e8a6d081229ea053c087190a047c0438ac500ee04041aa864f07ba029c7ca820113a207244e88c751856058c02a80cf06863d9479441c980ee3ce46048c110cca0d0c31d40a79e72021c080811f06aa193c1ee8ac500ee186c5108a6d1fbe29fc1ef81c9016e056c0f68c7505e230ac7ad861b019e0d0c79480a7137a199c11086e317ee19dc29f42f18c3a3ddc20441ed9e72302460880cf14c9072679c810114fe246402d85d30c32179430d8f4f0286009c074815905ca035404781e7070601c2043c11f1e7200140438bc7192a31ec60c8207041a3f7c02a8c59188a0bcc0d281eb0d221b3c32f81c902d23ccc7a78be9028a01cc0628243007201fa0e4c11f010e00145e3820718b2083462281a5192a3f7c79c8c1900aa0bcc0f586890dca1a7c63d81010c360d6461880cf0686) (ReplayFast.packedGroup 6 0x115c2f64005836e0184744800519c206da002c005036e1b9429e80b3016202a4030805f00a21bb437486f9069e3fc40cb84eb17620f1c70d8e3b1d16098c065842d02ca192c35084bb066a04d43774bb180c2017c0288e1d1d1a38f47488263019a10b40b28bdc8df31bb4030805f0df238747468e3d1ce6098c0668bce8df3018402f83c71c3638ec736826301962f3a376c06100ba1bb2331c291069514f637c853d0cc51be61a983b5016602a401280191fea0ae42b6856b072d14f61da853c8dcb06dc37280611bd201841e38dea8ddb374c1e38dd48dcb2ec437281b7078e1be400280c900661bb45e146e589b61b925e1c06100ba37525d8c6f9036e001402e80611ba6057407280c900660ed41df833b1762193426d87030206116424846f9836e001406480b10152018402f805d004200640a281470df2386c6e98d4f02ba024409d823b05fe2f0c771824f1bfa38bc04f81a504d232125e1c021016204ec17f805d00c2374c02f8e1b1c763374216871b0c9639b46248cb1190638ba37cc1b700c201741e38dd5036e0f1c030805f1c3a00140a281b7078e051c0308d51036e00140548019012602445e18ee3049e0f1c0308e21080a337c6ff8e3100ee1be2710c40d080a337e0308e869787057401080b102760f1c064806119ba388466f8bc3081a3a1a710c0a9003210140494cdf80ea01dc716830d0e3639aa66ec0610042098c13782691c6e32c47104bc382ba032401980511e991be613486d88ddb05745d846998d321a0232cc147018602020dbc05b00c233740db86b119bd06de23b805b00c233745e18659076a18840db86ed08663fd437c41b78df617ec2b281b70df12ec65d8833a998b090c04146498772331221ec6490879400e1108ea8a00315ec7fdc31d1e253a268018e508cc7018402d86590c410efe030805b0cc61ac41df8ce119b90efe1de83bf19c9198e331900119c1198e030805b1d1100163318ffb000a3692804c1a90dbd401e0e182d8a0030f041dd8e989ff7001467086629f4f09a47d347598eb20a443934ce180c233325e7c1630e35198e002806100b6338c670806100b6338c674806100b6338c1db8ce48bb3159c310453d804a00642f885ef0731001629e8005200e198c1da85d908ce40022ecc05b0bb2016c5e786208cc70ed402d802500320ee43318ffaa00f14f41da806100b6009400c86591ff540162fd860ea0070f1c72a4005800a14f2800c02500320e642b48394800b00141da802500323fee2338399072a15a47fd4fff8bde16126d2c3bb07823692744cce319d136862e382d4999b33341e283c71d1d333674483c91d1914f6030805b0a7a33046cf83c71b4114f666683bb0a79333602d8ccd19853ff627f851a9ff7008400c8ec9023136961df8e988a7b0f046d245398a7a176c29c4ff1816202a40cf46e58dca0f1c1e28ff1076a018424b8e8e9ff317dc31346e588fe01847f8805b0dca337a7fbc1a51fc13fd601280190aca158c1cb4ff180b60ee41dd83b70dca33a205ac0b5004a3fc27f9c36107c13fc62b283f0999b018402d8cc507723302600c015000e3002663c06100ba016c66683b9198d3fbe2b586209fdb018402d83d29fd70c7477e46f58dea0e843754fe980c2017c7f2c4ff0a753f8613186de8c8f191c3e04fdf8bce17ac0de4fdb8902226a7ecc1a51faf09c43e04fcf8872294652886c09f8f00f406a80709f8b10a41d64fbf817202bc0cf4fbd815e02b431885a487df0d941f74fbb80aa059434a4fb9869e0c421b9c3730bd907c613481f09f6f01341cb839b08ce0f4a7dac1b304653ec60ca84f09f5b10941b983f09f4b0f542ad4fa38f2a1da407f87fc9f371dd403e875c9f331ec42a187ae9f2f186c3104f958b1e3e4630486329f1b17e43074f8989f6143a7c1c5510a1d127624e85c90ab53dfe2fb860e9efb17242894c598a36013c62c4f7b80fa10027bcc2c902120ba224ec4b109393dde2b98f7589fa156a7b9c379071200b27b8c31d068d3dae02480989ecf381470685591c2d3d960ea82549ec3075417548dd91ba019a7aec48b0c253d6e30284fd0b9d3d662b284088cef182433b4f5585820c8c1804f5389f2173a7a8c43509c93d3e2a686109e9715c431c4f478ac618827a2c1c3125d3a961ec8ea49e730acc2e04f358516091a799c5fd1e5f12043094f2d890e3c962fd86129e4317f460f4f1f81f23c3278dc2bd05a937ee6a682411bf53c6627d85109e1b121c2e24f0787b2156a778c0f905a93b9627d822107b2158276cc4491d6d3b4e11083069d9f00c4601c41518053b262f986209d6b12c424f4ea78062019c7d886ba9c8f121c7574e2b809202526e3c5811e250c061108300997706e40dd85ec997301d41308694996b09bc0b38f9c996703641278094996305cc186813a995f037c656c16d017932ae20186209953037c0b780bc994f10a41d8424d84ea09340d68230994305b413c83510669327e0208070993b15442a68af095d3151c2a5854315d1326e223849e8a2b153428a4c9989f6144a64bc2910689325606b8cfe93a315644e84c9180620fec0404c8f84c2098c692469d8d221a72646c5a915e13226651843a990f09fc05e4c859fb20892641c1a9044931fe027802c98fb069c120822498f702bc05686310b450ece13082930766)))) (q (q (q (ReplayFast.packedGroup 6 0x240c48381c711cd0c7e1ea8e2120b2157c5a3828f07d21c344c289810e1e2542147cb5121460a3c8278b4e851f428c8558701214e17dc308828f09022cdc2a88ace851f17dc30890710b4e0ed4856834706960c7c190828b051e16fc2b88f411ff21d1459b8555096e1ab47ce50ad82fe1fea855c9090902240280ed01d0b7d428e85190a998762d3a851d0a31876429e5a290a583863262851cc3b12112d464c2898112fe26240bf8f4109020d262b884e70c4a0d242df4b4796a241ac5a34fc99f9217027e9c5b91fa61702850c0df0b81157e7fa855e988f0e3c623506d895217b22afce910abe41b409a88aca0db41b4850470f9e8215c438750a1826a22927c2c31d1f09427e1598deaa13b0ad405e50999d5e04d4429505d856a16fa2afd0591c42157c82e908b81fe422c84c909b838638ea84ccf1b11ad422e78d8a2aa0bb41642af83d521164164621855f8abe26d44a08eaf188a417284bc17d0695157e836855ea0c30a04188470f826e0a942de455f87aa41841f489a90e1e24f44aa86031f2e175c09b82a50b7615c42af8c6b0c51418683589a9127a418480c442f856a10ba84ac9630aa23e22849cb45142641f44844b05960a419c48150919302260c49b8989211f181410f508d914221bc27e8605057a11cc309845b88b60b52845d06b01fe422678d8a2e92eb25d425d8972918322fc25d88c0a10f011c04c41c7838e3d02842d06b1689420e8338b0503860b4c15e89fa9ddb07a446782bd1dd9420614585bea0ff070c45685130b9211f422e4a19857a2862445c88b20f6229283ec1c30d0d41ee60883ff06e7090464c437186e20dca83ccffd0a7207f42df5077837e3ff283ac07d18453b0e8398ec2a00f401c5914ec381fe3b0c16c81c3162141ce6228612a0b30d9482c507189fa16042ad506fa0d6269a03dc07b1821071e2b88c4e80f73d0413683ff193201f403d81a7038e31f2836c3d520d741847a05069851617024bbc4250179092603e82489187230c4bb906780fa0ffa82ac2bd20a9419677d897ea0c70a2c12b493f927a24fc7c6c5431f19118607f82d50b9a11821a4c28b069141862b885b8a0bf16047a0505d9332391e7238940a0b70d1c2b883130c7141661f89057884a16e282ac1bf05a5414e10d90518de209725f4c61b06562fa2827c477090213b459d504d888a1182825cb9d063a28ba824c5511efd411e25984e6a08b0dac21083f0a08710942d24ccd999a18da820c2bd0892173a81fc5f7183d40f62588f04a07711e461d5039855e170281bc17f102540d62f88f96a06702e419e503182fe1db25dbc46906ca2eda817c4bb16fd2bde2a6854f15ed40b60748112a057065c278502997da13ba813c4830c2540962458eaea04718645f25021800a1cda390c0050e41405680a89b4a03f009c0a14a3b9d5e28ea80ec28b0695406e155825ca033180c18e8628a02f17f430850159822269a809c5f70912184a808c6210ba218ca807c48709122b72806c31d1479402e0b880ef02793fd630d8e2c9c5f0cac7174ff1884a168a7ebc17f029d13e627c85410a1d2ba607f87708d632ba43584c43888a310a5f4cbe90c6d3f3e2408f249e1b15d47fc4eef88f61f8a621c0ff18853b0e07f8f0c9d7718643104e9188fa3c92746c0ff08bd3a2e07f8f1a9d133c845124e87892a13b2736c57b1e2539ae0b480bc9c7b152c5bb4e3b81fe0b62396c0050e5938de2a78f889c6305fc0a44e1b9c3614e2717c6390c6e18245e74d6d81fe05fc6b64e2d8bde188208dc0e9023506760b4819c9c430aac2e04e1d8552097270dc2810b4537fe242848712d513a60bf84e8977f03347e74a7b81862efa486c1db14f5039e073890c8deb033437a44bb8a8612ea63ac0d318e932d602b8cb49bfb03240c14bf5883a2fd2662c039198912762ba849c993b150c64e4caf84f232ba6f5c5650b8115e606885788daf033c36b43e588320f9236ac4150da91b3e01886ce9bd305d40db424f81b2093a32cc0370cb1318e2a08c62923305ec48c46bb85f6312a0a0c0c10d7504fe30c861b028200a409f80b907ee05cc01d4dd9858a0c425fcc17517f11d1e13e8eba8e031d1c039807504921c023a3c70103861d1a6eac233050209d42df4dd386ca0fc26d2c20f0b7d33a6292864699cb02b4057823300560fc2671c42b050202f2670c423094e0fca66fc4fd0ac133762138c06999b177c1884cc781f20b62642c48d09d9320e0c984f0980318043134bd381822f4a5ffc5e90a752f764718066979f109414085a08c8f300432341f1835207c2538c54d0a8e29c25e1c54d0a8e2e2a5dcc4bd0cb92ec62a785490aa62e3a579c7e70a8e1f82574cae919c51ac65748ce50d6233a2574cda519992b962a0854f0a9a2bca37ecaeb15d22b9237cc05b01aa2ee237ac3c509c610fa378c0d517fd1bbe0ba811c8ddb17b41b486e98a0e00b2372c1b31ddd167e0d581fa8b3b167405d859e8c1f16bc761424f849e14f60248090897717e43084473857a173a1dfc5251fad001602e805b077e00146638cca800b00141df805d07760f046ec442d82a6024a1dfc3b5077e1bec24a842d077e11dc002838b08e61bc42a8860e885b00141da806100be009400c83970dea11c423985391fd215c430486270df906de253813c8163089434d8cb880a3) (ReplayFast.packedGroup 6 0x21944ad890312f6267430ac07d18250fae85081968693233403d834907d6185403d8135089a0e041ea86ff0d3a235c60884bb08ee08741c68c99176e06fc7d082cb03ea141c0de469d910a1a7423b848b09da226a30ac3810c2a1f347c48c990aa2070c47246158aca0f5442c8f410ae2223430a847718ae03e47c48c991c6205242a881c302fa13cc47b461598763aac30a81c30aa223f242cc85909e213b40be847702960d2c75582430f05216622688bf01f211a423b86131d5e21642fc8f95145122fe0a68e3105b20b5448885cb0482158242ccc3b0c2624745be85c302fe304c2b0823f06950fae03d8135119a0d2409b813912060fac45f88d708ee216246bc4bb18763aac0e18fa11f2a214245fcfdb0d3b30ec3098eab114e17e47ca8fa087d723341a483d500f604d409c813712060fac34e8f410ae2216423b8861182a18ca430c47710bf30ec3eb469d951e419c47543eb80f604e409a83d507d63d042b8869d10b211dc7558eaf0386234a42ccc570f170134089469d82fe40721f5c3d507d62c44833891087d7113477d817f182638c4189834b01f211a46e98477084a30ec7558639048624721a4c07b026a0d2442f84fb07d60e043c543eb826a0f5434e88611e8215c427d83eb0f173e0c42c469da11e214a1f5d0450a7216fc10283eb21310d26466807b026a113409b82ff0d3a1e2c2b28137026a0f541a487951e8215c445f85bd185613c245fc38121290d262b2844d07aa05fc71880f908d211dc1c08eaf127a3d047c4857106921544446896c8d3b169c1ea890311ae24140bf8c131c6222fc07c8f41182211a46e9826d08ee102c7c683491932162c34e8c7c920b253c83388b49207374c473c0af2055235e45e906712e122fe4b9807d117d1bfe00283810dfd23362b3903500f5139e0bf8e3101f211a423b84e7096620ea461cb8920e22e02460c0f9117311dc23448a983860b4c2e5851291430c741a24899863a371a44bc5630b71224e84083449123120459c488f867a0c42445c5bf0a7208141e948898bee3cba425c28b212d01ee03d884b00f6220e1b283f490d73abc0e188d690c715942dc484b8e22159482b48498bf2184a422c5810bfe189a421c4850dcd1d8e11983108e8b070c78c43eb88ee0f4a147cfc92085071e2ef85e90a6901ee1ea81c70ace158c2b2807b051e3e5409a83eb111e2244436908f112d0fae7ca909121263e54582908311310a3e03d81c70aca159c09a83eb051e2c1c449890700fa2ad40a6428f87d6071c09a807b051e158c4478567108a070c3a2470f88e2340a147c3eb00f6071c2b28563051e0f54841428f8ace158c2b2870f208a0f544858f41051e15c429c8eed0e2a239a387c3d52106240a1f5c1c70ace159409a807b117625bc42d807d0aca25bc1ea83fe80f7071c2b285630ace0f5403d8f95026a0fac2af870f114622b4396c4bb11511c3e6218b290b07419c494455f9186218a1f5c1c700f604d438783eb0abe15942b183d511163e542b283d50b0641ec444908f10d5160e7ca8563026a42322afc5670abe04d4427455f8abe3e542b384bb026a212a2afc5630ace04d442443eb8aca3e542b1856707aa0fac2af897b20f6269a2afc55f20f625d22afc13510bd0fae46088c4816b159405a85670c723334212859719ca02f20e2c32b199901ee0e385630ace0f5409a807b038a228c431907f109907162b2856708c2230a03dc3d5038a0fac83d81c70ac604d42af807b10de0af47d182d48abf0fac03d907503890fae0e3813507d615943b143eb80f607140e385650ac60fac84d8b210bee3b0a1f5c5650ac603fc80341c580f6071c2b3813507d6157c387885105fe0f547a08c110b0632641ff83fd038a31f40638a668e1f118403d455f838e159c2b2813500f6210c07f8f1b11990fae0e38567026a01ec2b188491886246a03dc1c70aca04d42b183d500f60fac2af907b0e1d1c5615985be8e1f1594790897a8abf25cc833885e87d701ec0e385650ac60f5449a907b127901ee09a81c70ace0f5417f85630aca20f445f807b1171071e82c83eb07d204e40e3888d0b2e157c441813711420e0c387872d20aa1c02387c7150e1d228682c81c7026e157c446859707d222843a4870e914322342b88f9507aa3d047ba8b42913312ec48248838abe071c44685711f2a0f544c28f751305157e7fa81c7026a38842af888310c62134451907d10e1220e4468571026a0f547ca8f411eea22822afc1c720b238842af83d5211622342b88f411105223630d9010910703fc62190888abf3e542af89a3110626aa387c70f0179220e25d89b48e1f0ad42e0455f97d23e541ea855f09da11dc7ca83d520de3abc49f455f8abe256c4a9895512ae121c7c6455f9bd616e4145857106963d040bf8994838f41642af81c70e1e0e0c09a88831132225c18f888d189a13b23a2c68710d91c3e0e3855f07aa04d4449906b111d1c362b885be838f071c2af905902720e0c1f5872d188e1c0628d838f187912de2df83131e050c7e2fb8f5c838f157c0e384ed08ee0f545a390a918764212147c90320be24120e3c3d51c4241642af8b47051e0c7c1f483d5038e1c3425b8701169d12de25b904e8e1b1c3484f8a9c8e1b0fa41ea8c3b0e032d143a5870f153d1ab61598354896f429484f8a9a838f)) (q (ReplayFast.packedGroup 6 0x2674242898892bf25c46ff848b12bd25c64b1848912fd2586504848913d9257640d87e7090a20124abc0050dd52226013845712ad1cce50b83108e5f008c0de822f01791b26364847909022012364c72f08fa1b22398c88915291cbe59f8483159d16d62da8b3c8e5702ec37fc3ab0a711b2623d8ae087eb3ebc3fc40b5826a0e441c2837f071602d4162810f05d2074c54a80050e561ccc3988ea50e5d02d61c583850c3604d44ba837f07ea02d437f8497131e25e44ae8e931d321b244da897b07b22642364c6c912f11bfe4c689711332266c37f89628d931b242a9896092bb10d421b895c9273250475289389367077417449ab8ae615724c9c53b0a6a07dc2d1498f88fe1e324c0c4b3095e264a4b0c95d1d4a25824bcc979131e3a944d94967874a14e2444c0b3046521d624087928d9326cc2a98966816b04d444489810716186c05a8975070a125c3648a8f01f221d424089aa90eb03e443a89b68d93125c16886c913b20bf45618a93086a396a547c32b08d217744c18635151e10ac763498187220e141bf838b0c3625d4444898109022a6e7d7880e93030b441a082fd092e3c948108a17152a009c0938981136f03e44d5c2d50b9a0af44d549819b9611a422189ab136e0c4c17983110dca3842444c38b070a186c4ba898111122a447924a95826200b2548c4830fb92a3e0ac8e2b025a3b7a444c88916c1299e5338e7909c6379a533c4df09ba378a512cde51cee138473e4a1785960b34016498193022e0a4fec32b06ad27662408eaf13b2275475289e0936f0d147d78b710522243a4d5ca1f140a28f44d3c4af1d7d268e268842b0c6926561888ef30bd9260e195863693030ff456e49758bde3d1a05ac135016925ce2ba86030c4d256e1c58dd289430f6425049578bde186c16585030bd922265c38b1915c21bfe1ec871c816b1bfc05a8fcf071620445978ea517551bfe05a888912ae23dc4ad83850dfe12cc300847f0c4e15d456a46ff92e60e1437f843508622b524b9c38b161d256e25083d90962256c2ba8c0092b70e2c5964957911220ca49fc4fd0b0231b4789492b8aea12cc60048f78bde186c7a34889911202d2461c3d920e102d605a838515c62e241fec5fb204d02d6404892b07fa02d45c38575097a30021fec0b507160e141fe88c307b2170c6208f090576154c16983ff048223da461c8c315950ff658b8adf07b20ff22e1c3d91882087418883130b8524ae5ae8915897a240e224849e9187154c2418f7e816b158c05a8b61070a2b4c4618b5b1ffa06fc3438a169147406450b40b5871602d42b188a307b22c641c28acb11862c4c7fe81bf0d0e27f2461c54b1e11228e2b188a3144e1a1c83b88c29147158c1c288a31ffa06fc61d82d3057a2ab2451d071114523b629d853711cb10a41d548a396262b6c1fecc3b1e120f0c1fe40b5970630ec1c280b48b8715d42ad85c30c5122762f38536911b11e477448618bde15a47cb484d80fa3f5a396c2910e5916ce14885b28edb241c54e8b0716920a4421a85470b691bb630486ec8e5b05fc1a544e788663dea1f5c3eb0a9a154c57343eb9726154457a41c59c5e07121a4c151027901ee472807b110502d62418adc80f701ec2f884e7026e04d41a483eb11ae3e5c2b180b5190a221423b872d136a268c4db904912cd1cb63b688d70be23e5c2b1888508ee235c396883287d7139c09b813507d6240a2c1cb790abf24540e186871449139e03d8135069217c41ea88e509ce3e5c2b3855f0be23e5c2b3813507aa22744268b290b0622b2426c1370be23e5c05a85630ace04d443088af114621342fb81c30c2611dc6638c5690c304dc2f88f97016a1204396c5f11f2e159c1ea872d1876419c495472d889a2cac4468a0289cf01ec09a834911ca17c443084e70e5a239e2b38f968e5b1cb459488ad157e255c5c1472d9f2a24fc473872d1145239e47680f918ae374c23b8c1517bd21861a4807b11ca218441981370272256c23b8c57009a0d941f880bb1da208b4473495b987620d2430c349026a23941ea889d10c22ca44568abf12af1854494486187aa0d2409a88e5113a120443048ed9c620534548807d11d921861ea8349026a239444e83651ed60fc4057819d10c2253e61d88ae90c3253c54888ed00fa21846aa8d5b09c2345a4a7cc3b129e1854495489d962a2274833891492ab10c47bd494f98762caa49fd02f16f124f6494907d1479245e13886de9217287c553831d16e92416038821a86930d24472888291cf0b2c44748e580f6235e2f888cd8aca3e5a462c0b911cd230685288a486930d2403d85f11f2e159438a88bf884a374a446c5f71e362304309488598ae0d940268396816b0cac05a469d8a06073c28d43498d3a0d2243acda10c251a7603d8563204513a654a807d11e1139e2b1905886e7140c0e8851a869301ec09a88cd026e0d241b9869d09ce13a442781c30d0e21d242cc66b0a7113a627490a511dd1bfe25984e489d30f5409a844d026e0fac1fc82ff09d2429448b44e99e8230441368c131c6203e407e846908ee13a464c80c7038631f4791808289cf04d41a4876f06921f5403d8135026e240c34e834907aa206c22684e702fe416c7a0469d869220921b9c3d5118a1a741b983eb8aca0fac278437390ca269c4ad899d202a05fc1b9814a8d3b) (ReplayFast.packedGroup 6 0x23343938311043a1d545d4849f095a3d2c2da47558eae0a441a5849f02fa12b427847278c1217cc46683130c5e309c1a3875715851c162f988cd026a04c41fa875506261e4c39387050eb20d123c9c5f3026204d41fa876d0c3623341b48a95106e1e1c30d85ed1976141c1888313192e1d5e55f871715711d5618f86348e9318245b78811121e2dac38bc5410ae620d22c1c135153d0fd630d85dd06d2115a05ac3f5016a1d222afc2bd0e2e3aba05acfcf07ea02d444443f58b060fd416287550abe26623aac5830eaa42943c0475587ea0b143c985838b061d5424088328eab0fd42c187550eae0aec43582d28eaf1d542c1893c8eab160c1fa82c5128226d238bc4771de211a22c1cfcf0b0613ec38b88d90c0e04d4820890e8e2f42942c1c3f5058a1e721fac3f50e2e1d5405a85828eab1c5c3c090a507e91ba628286e88a77141c29d475388d2113c059474f88fa1fea1fac71702621d4c3ab874f07ea21d427d810f05d206fc289475393321d543a983f48eaf3c943a74753821e25c4174474f8e2e267438b83f5021e0ba43ab813112e11c5e7e789790e2e1e7424d875308921d3a3a9c5c90ea525e638b8135121e2dbc85289908e2f1c5c1fa40b3839a076c05947179f5e25e4240810f05d204d40988eaf0e2e25c24bcc10f05d204c437d897183b6073449c8ead08d20ddc24b4939839a076c016490782a20b9247fc33d050e0a0c29c48a3826a203a444c1351f5e2d9a430cf3f087120d678c85b1047a16d2408cb71119a2c3a3b6c10b03b60ba2058c26101611d4e3a784fb1f5e2dba3a7c7410e9d1d462c785b887eb1d4474883f510351d463fd83f587ea04d47488a9a8e9f3ebc50f474d992e1e1a1fac13507e91d2e2b786208e9302d44094743884e14e23a0c2bd1e791cfe25788108e7b12b4315473b87b2304239ac31d1455170e7e382148b6b13ec2ae45b388461342250c0611435127608782e9009e0da41cb431f8c36265205ac13510c2186c4ba8939058a3c3c24e84a1016a0c7c7448b3a863f127425082c5016a0c7c2d9874316622c0c59e83d903ba16d47bb82e9167204143048f7306f222222d9ce91094112761628f0f09420b1456d80b5063e17bc30d87350e76170c4838749160e2a744b884350b661db42b886090a6e14d42f681f509391cee05a8b4d090e28ea39ac4a1016a1cd42e187f88e6b1cec05a87350e961faa39dc4a1016a1cec59984871d5e287239dc0b50e6a3a9458447358942170e16281dd1e3e0ba2250ca8f101d12761b68a94888f0c4c10e8dd887ff001439a431f90c212741ff831f016a111c25087430e761d3c4db8754888f12741ff82c5088e2d745b18b5f0b863c3c55145c38aea228a223c0b5093a111c5a0897d1709111e24e80b5088e17dc2e18c1f1675170e24e80b5088e0ffc39e82c50b861fb239ec5f71d62184a24ec861088e02d424e88352076200224ec0b5088e0ffc1628adb063e12742508023004a1cc46ec83130e7a1d042438c3b0ea51cf681e873f136e1d3224ec0b5088e0ffc24e873d10220b142ba903b11fe2c0421a85b31e1e2a5a39ecb3320762dca24ec0b5088e127439e8b0d16aa1d2e1ec86ae8e7b121c7528eaf140d127681d84b11e1a2b3c5844447888e205c22380b5169e2dbc23c86e6888f111c5b08861088e0c7c1ff8b0f121e2dd43a8849d09422dc224ec2c50aea10d42d98f0f154d111e4308447063e0ffc58c875709420b145c485c3170d111e43080b5088e27645ab4447863e02d41ff844716161d2c1ec849d09422d4a223c3ff09620c7c2238ac912f2128475f873c959312744c7c3d90fe925e62238ebf165912861628adb12e2158c250851a9087108c1f944a182623f0a18fc861016a0c7c2508b3b16822cc45dc8b0289430c7c421897909422e0c80786e692f32b4c8098b609087263c5c444a1863e12844db9013163112864db8aca863f02d442188070ff20c7c2588b0715a22d3c218848b09c90c7e2508979063e2c2a4bcc4b108621b2427244a189422b22421c8431022210c775903b15ad210e4bc884315aa2b32059c02d0e6202cc19e8dd895ab26dc56a4adb821607941744ad592f2210c57c4acf96aa12845994ab58aea4062513c3d91eed269e2b98985852216c24becb1b136e2d8a4bdc0af09ad24e609a83fe9203108c1f845b5959e24045818a99167a10cc2a982910b690ffe1ff8939132202d4748897c927302d41ff8939131221844bd899d088e269c4da493990c20ffc55a80b5130a2b5451384871d5e24e2513c487144d2b56752896e930b02d4723898492833abc4a04ab5816a3a444bf4aad8b2a16e21ffc0b510c20ffc5478b3516c211e4556445b88b63d6a556c0b5151e2a7e7748b34951f2a3c54f8479155914ee0fa853a955b2a3c54f8aad088e3adc58c4aad88f22e0a54fc6e7151f02d459f8b4f1d4a2c2a1ffc3ff151e3cb405a87f8951f02d47488b3087ff218474883fe941f158c7fe4a098ae215862568ff887ff02d41ff85611d4a3ccc507456187fe02d479989fa87ff02d44808b3b16060f6450482bd05a63adc2e4856104820ffa513ceaf126927664bc8c0f165e0f645d549b7888e3ada4cdc01d00560e524c7cae316c612243734979888e3ad24b8c5030a022a52242ca27090a27da4b5c2bd0bfa0bda4afc95f12d6))) (q (q (ReplayFast.packedGroup 6 0x62e2b1848f0b820ad424a818a891f073c1c58957039e2b2c1c785630d3a123c27f851705fa1e8405682a312091e8617e81fb0f420ad4109448f891e073c2b1869d071e0df4099802c891f158c28d81bf1522123c4af895d125e26d2247ca910ac61a740e7838f15960df401680f701ea03bc09584990bde27dc17e848f191617d42f649f7899e158c34e82370bde2b3c28e82fd066e389c7258dcb1cbe322c4fb807504d6058c2f688e50b2614bc2c88e531c2202f420d81a9017e1b7a567c5ef05fa182c64585ec959b0a8c2c985be891f184c2474acb8ac63ce2548c1cf0bde23320e7c5630bde073c4d6c1d9125b316c28d48f7832630e20e7c5630b82158c0e78ffd041608245628e2c839f158c2f781cf041608245628620839f0a8c15a82b3039e158c28d83910a0607ec3d0c2fd00e2085a2f0c47709e9123e4d6892c839f158c0e785c0891714bc2f642cf832605620efc4ad09dd073e15a81cf11ee158c24581df0a2e082c0fe8209072a31640128363059e11dc0c5c4f503162f82167ce2b15221254167448586321e82167ce611ca6389c6a58cd51cb2384420a83c10a4603041348646839f0e74773856311ee17bc15a8e2b091606fc0ef8517039e082c1048485072a31641678ac506c60da4305851d091e352c7308e591ca6335472d80c71d9d122e15982a30ac617bc7fe851b0bc217a42ed850317c607ec021848a890b257c343848489170bf410b4485891612124bcc39112f12b260b481428233013408c4a1b94362b1a1f9c3f3007525c62818aa283cb07944b84aa784420912383c7070205193e7a4864e9547158c28d4a9fa03e08c254eca9d1c4635041208df6953b2a7411e82431a6d2a76691823f1be92a4613a8234951f25f42dd4a5d835a08da52cc2c505c9295e0b98142948f088460d49cf86ca00b24dac9b514b2122452e49b5890e26d2113c559044d258625e84b316c1122e4b0848b139d17fe3158efd0bfd1c9e055872694770a1c2d249ad935a24c250dca87062a2912503c319068d27de7258e5f0c4a398a4f4c5df1fd2285a4e7c9e913da121c4fb49719d8226444e7486b90d625c24ecceaf13f1273e08282e4938700cc03349bb86c626424dbc481152126d62458a5681e703cc2f649ad97560884543499d87720f1c66849998a3617a4280850305d22656082802c93230b1c164802c92f30dfc4bc497d815a02bc2d24979821e25124b8ca530646278a4a2cf7905d20b1c0164941821e0baa389c7130fa924f6756802d020e11a2496ca87183626ea487c08f081112162428a129207121c4e145ff8bfe28da3e3c3150f8d202625984bd10112226523832313ad21ae18e8319139d1f2e07580ed0bd91d4e18c8e6c86530c9c194471388fa1f2a1ffc0b308ee21ac1ff4515884e0f4a241ceef10010ffe0598477016a0ffc2b284f509da04d40a983e788121c441f38ecc87ff02cc444851507023c44059847711120ffc28a87530702120a28ac8890a2a02ca1ffc3ff0a2a0e04788848389061f943f187130f191db623e877e8a2b11f428a47138a9a1d1228ac5fb1e9e200a1ffc477058a1db4481810f0e260ba40df851507fd240e23b876d114711f424187d88edb0b1405a876d09ea054417282e9041a07341e9837500c22a52444c0b308ee02d427684ad026a240c407447b900a11ec3f3473789b213b2059cf250e6e02cc3ce486b9dee02d241ac5430a9a26b23c9c17d09e91c4e05a87130662151239bc793193224f2398c0ad01560cf2389c0b506221c4c117838d06f61cc2389c8350a8b13b427a84c7185912761b183ae87eb086464f821281670fd4162810f05ca0bec05944738a8a2e8a059c3f50e6e21ac05985f1119a0b1408782e905ca186c0ed820d039a1274162810f05d217c405a81310c361234389847290d70fd439b886b0167186c05a85f1058a043c1748135025a0b9409881ff016600941b483630c1614e42c8859309b230c2435c5f1119a0b1408782e905ca186c0ed820d039a21ac24ec4690bba3ab424e806107a521ae162810f05d202d409885f10c3612348108473927211cc1b447378e6e0fd4162810f05d204c42f8861b0c4215bc43583810e27001475787128e6f0fd439b88888ea70b1408782e9025a04c43a948898be2186c310856f058a043c174812d026221ac01280b28e6f0b1408782e905ca04c405a85f10c3618842b7888908d213b42278381098e0eac10689390d621cda444c2c5021e0ba409880b5091a4084435c37b127120d6011823290230bec61c47fb9f2a163c33b84c70b7e0cc484e43f59e4a0fd23acc93905c50fd61fa82c5057604d43ac82d30f27070c3c34759932226d44a2844909f63cf23abc4ad09d91d56774880487eb0fd441d891511451d261ea8c108e4f02bc26c4705863a325a2c1c3310b2e18d2251c4c70c7111ce05a82e505d208242df862d18650fd62c1844907ea11745a743f58b060fd437384491d6e2c2a1fac13507f21c141fa85d10e9211242fa84a31252236427d84728947070c22e8c99169d0fd638288a30f0e112409a80b50262070c24f84a3095a0f541fa861f09e2054c20443f58c360fd42f684f70a251c162c187050dce2622382c0b50e0a064c19582fb06ad1c1638284490c1217cc4668727125224b449185411f111c9e05a86090be6) (ReplayFast.packedGroup 6 0x11a25a3c20304a92d0e2ef8bfe96830c8c31547018ad21c022e9c5d309552cfe59f822d0e652cfe09c802c967b096c06c80929677075412b4b39903610d43fa49a58aea180a4d0c0db193d187e30f85c0906b20d44d0854713492cde2538ec69667064c2774b3188222efa595c3fb177d2c6e3f2854d0fbd2c5e3ce81c310492bc6243881490131c842dc473f90121cfc40e477181a61dc2301c603064618a2570c2fb0d592b4618a8ea9068a08748314abb85162b8255bc7cb00592a4619583548ddf1bbc2554a8b895a1972527c01d1515277e0ec856b0a351c8621587209383032c2d78b30830b13840c2494f80a6032c13086b48dc70d0c13286e286370c6c04f491789623fe2460c5750ab922ae30d906c910f15ac54847f79c8a148c704477d9cda20ea383c523162d1b8655d8a4f0646277a34cc41d19d119260608066859f057c068866c83130a0411c40c3850e168a009c17d002601e623384f480cb0dfc2b74019997608c2009c0c30026006403c82cf00ca00dc22c84db06821df4324817d03121a0433f86731f66040c04080e309e23f4466583fb1bd23322324c4db0682030c032803700321a640c4406582fa006427a848d0dc219240be84f109ea3374018806502ba31cc3838d6680cb0d0403246498186004c00c817d09ea123437084f119ba1922370c079059e1d8218dc31b052519060188066803305f427a848d0dc21f9c2f880c3002605f427a848d08ce1904278814500f205d43fb856b0ada00623fbc0c3002605f427a84670be21b8432087f7071615943c4c825106e38dc4194649998219246614641828e1904310472580fa1e1a383c3bb1ac91b860be8ad08033006409d802580362cda00cc1750ad615b400c8397004a00a4370401982ea006400d86e1827a130414e80e106520d622e9c17502750ece0bc8c80852f1a9c36b401382fa13d42468b1b02fa2adc27a848d01aa119c16784f119ba03741a084db08b22ccc103820d052e369429c83b30026174c370815d1b8236fc6de8db30a460ee464646e180e61b846c88d731b2635f46c7840f034a148c48b46e1828e1df40c28dc11b7a36a46d986810a463c5c7ec45d39b861df46ca40138ba61e2402b826300261c1c3708da28e0f051c3be87251b611b866d38d7b081e1b82009c26300ae01cc4438525083a3f843b886e1002636b43838d78910f098c02b8887028e1df43928daa910f35d46cf84130dc11e263c488871b021df46db488784ce01cc02c841d0dc21dc46f947899b761df46c1477184ce27022e9c539014a05743c485d315be16b435488870d1e1dc421f83b91b71221e29c8d651bae051c45545d382ba028c6d685d31acd1e260ae80a31b6235a42e9c1470dc50ece29c83b3110e098c3c485d302ba344468a8d130b5a0ee42928af0910f34b46978d2b1a6216b41dc87e48ba7174c207841d1ab11e266a78d511aa616b47e545d38ba6355c6af87718b5a149441545d38a461bdc58b8ff7077234821d9cd0d1a7634fc6a28d431a4e057420783b90a3e09c458b429782fa2adc27a848d1666083417d820701aa119c167847709e2337406e80af015602b41a084db0be211647af83590c621884393833f181a129c17f82550ee2174c63d85a712fa14743c482971a1a34ec69f8d3d1a66349c0ae840f00ee069c13486de852f323c14b86a31e2e0ecc5958d248767069c11e83b28f13342468f8d1b1a42347468c815d00ee2ce23b8c56518f5174e318834118f6158c4be851d110e174c3b8878918761fde3c3807d0fe91e263c4807d0fed1dc64608c3b0ee1221e0a3877d129e221c460c84f11822192443cc3b10a2229c44388670aa2070c6d7494f929e22b23bec0e50e0d174e039877d167a2cec2e982410d1635f259ecd8b07f636223becb3d1ae23614121877c967b01cc59d82410ef92cee6b08d6f1af235dc6b9815d167306a42068fe0966f00a41cb4b3382fa2adc06e835c8e0f05740a380370e0e061a55bc17d156d2cc61308296965706943e04b299c160bcc7224ab7808601c41e884f494cf034455b4a2594ce2892590c0db033d2c6e64081270156006c0384b1988420dac0f64b1798160e8c00880150dbd2c563eb881d02fe1dc2588c3b7178916362b18c4e883f107c2c642f980aa015c17c4b0f898213b2586c3291bb23f9c1aa4b098b1e14d2583cacd06691e063c084870efd2b8627d8ae10a212c1629285211ca9249e0b4813a8c7f034c31f46fb80a6249a375c0ef1bd1001600286fb0dd52c0e70882f31c951bee7f684771e4a1bea580c5671db92be6065806695eb11dc7924ae3857e173a17bc2c1062a0bda570c5b5037e087412b44638be217b423182e895bf099c63a4add8c2e25d237cc17b0df12b5e0628cc486e715ac1b94ad5964e00ea569c0551edd01060208efe855b0aac0ea821a853b0ab414e80bc95a317ec61484f4959f01347738114952307647fe49f7807e01c24dac6090b3618d24afc1f70a6d25762b1875092af1a747b9492d809a0e52482c4c909e11e860ca871e8e731654617472184f632a238fc32f065a02f228bc19506b1123e26184f0839f02dc05c85a2831717bc2b1818b03ba24b20c5c563039e062c04781d92035062e0e785630bde3e5c56585b90ae2123c1c5818a891f1c8481080050e721c7c2fb83190c51)) (q (ReplayFast.packedGroup 6 0x12e2011c02702b60d7c28e802303ea33c2011c02318b6068c0ad82710d6a01d403b8cf319fa09d40d6842119de300465e87c11ec6192c04f46b584e2104c62d81a30dbd008e011816502ba058c6818ced19f2109c65746a38a3a14c43638cfa8cf3104c1398f9c88830ed42718c5b1a0a16bc31f844086372eec6768429079e0c6c28e83b08637098c06781a50f823d0c66e8d0308223eec03b86a2844f0324033417984da089a0adc31b197a056c1da8cb702f233ea18dc15b19fe32dc67d80b9078a309a0bbc3cf0cd5056e67f815b0822323a0adc15b19f205dc0bd8ceb1a060c6c2368d0086372f7465e8cb719f60f3c0bcc0b9015633120adccff18b631ec5ee8cbd18fe05a4676831b19e2015c0ad826f0d6a191433c8ceb02f2340c2708cc3030d33161d5801f00e1330e1a18bb68cf30c6c6788cff18b631fc0ad826f0cf131fe65b8cfb017201dc67e836b02e205d46758d0308da0eac1e78d0097bb33fc62d831b19e231fc001800d02e205cc6758cf917ba2fba63fc16919da33fc62d8c7b063633c40ad8c7f00d2340c137826309c201ac3288645068a061a660c68f0871316e06680d118b531ee28e8cb719f631ec65e83cd196e33ec05c83b098f731ec18d8cf104de05cc67c4cb7996e05c46754cb788e2323e0ba8d02991b0ec467d4c7b863633c40ad817102e631ea645ccbb047131fe18d8cf102b605e40bd8ceb18fb29cc67c4c7b896a33e2627c3c7189d31d606780cb18b733b45dd8cbc98b334046038cfa989f104437d431b82e62fa418d816919d9311e46e8cf48637237405b8cf5197a33e41a1826501922cec677831b047608f47da8cf291bb080c67b46f580c202f4643828304f233cc6788cf500ea06a437a80cb11ba3f8225cc2710816109c210858b1a0633fc67e83c7019a1c6c25c843e9883033437d4c3d8a6210a40f64a6381be298a617c205170e33d25f4c20719ed2eee3348d010086036c03883cd178a33ea510c3b507611bd6291852119f62884683429584fa33cc03a827719ea0a14683805504be02ec05b80d3082616b433686910b0e162c2ac86230c4a33f468184a709b103ce03a853119f6016468280bf015e02ac05680f3197a036c6008cff19da33d420785af04c208f45f48f2681e714c467d8d05017e00d41e080670ca603cc3538cf504c208f414a85af19fd03ce67f80f3081e104c67d85311a0d03ce06f8ced19fe02fc05780ab006a01d45eb8bd50dea33ec1dd8bcf0ca219145dd80a304d609b467c8d070a5214bc0798ceb08e2340c318891909ae0d0460fc4db030d03ce09280f101e52eee36c8bba8deb037c6768cff015e00d468283c7179e147432586551ec61a3c60f8cf10a62341c68285a90dea309e6038d00983f069c13487c0982f0d3448c48df84c208f418d88df04493056238835e9823104465b4c0f80d632f2605ccf703fe33ba600c05b01ba02f25ffc15f04ca1a822abc09d014a103c2068411082633ec67e8d031a0e2c64390855719e92fd61b48c7e97d3056c0ae8c8119d52f8e2918d0497c305945dd4bcf819a019a5e2c46f177731cc6754bb799ea083c67b4b9381a616bc21f4b87801234125c2c3bb076e32f43348d0097070a042128bcf07e200ac11c88e704652e0611e829496e701d48044b6f98e233ca34cc0d304e20eec34c4b27894e2c9a46ec5211f4e1a4c3488b6f0ab2237467e4b6f97762dae2098cfe950716ac2908b6300ea003c6798a83061a09fc11d823496c7098c02b86df1e4e068c0d4823b18de33ca5b0c20d19ed237667f800919f62c9c5b088dd19f12d860b384a71a052d7e34686c491bb129c68181651f1633aa34fc003001e23722abc51d02de109c030853119e23414131869f017a33fc06d8cbd078e1c6c2ab8cfc8e3701dc20680688d3f34142988cf104c61474140859b19e601d40d48fa70dbe1a4c347869f0db733fc354c40d0d4719ac67e469f82de109c1da84d709b633fc2d7840d088233f431fc3f92089155e1b1890117ae2f5465544b58e3633aa1afc12519d50c8631184d680130d7c56f851f0772099c2d680d3081e016400483a30d663e4c341868d0d8215542ab8bf50b1610fc60b8f9d064212e47824009802216b413380d30a3e0ee4207805900121b0436d8f9d087e162c25a8601064218aa004c015001216b413380d306be0a5411d851f0772247c78b80670f8232f4678820119de08f43728cf286bf147c1dc82670b5a034c20786a30d3e1aa47c986970d1e31dc2c5863f087e0d7c1b084b307f233f44808d02954333d413380d307761a646788aa1167707fc67b4aa199ea341428f83bb0b5a103c0698cef006a019c32986550d061a3c2ab8fcf087d29362078cfe94370b0418049cb8ace0aac59d49c994622acc18a8a788faf1f5c4ee832314991f5e18e831913911b86370831d0632272a3e3c7b90f8e1f5a481c59f04351ee624287b8911321ac50d479f8f3e0c64550831d12051e7e444848713b60c8c5254181819206023c0c7810f0d1dfe7cc87b68ee71e7c403475b8efe1d6c07f877296bb103c27183b7087d2d5e0608ea694a303341e28a51087d2ba60b98310890b12143d1479f95d21e7a550c319063a271a530c0f50275285650a8a61062a2a825aac2b304352c262f385dd16112d460ee8a0e969b123427a4b49891a) (ReplayFast.packedGroup 6 0x28465e815b04f633fc05e8c5b081610a4212842b19f633f46818f9f00ee1acc7c98f43180600d467781fd19e232d47d38cf919e60c3412641e786c600b20d9c2671f3902865db80a119fd0676179835e814307c4010815b01420d7a0bbc263081e0ee42918b930d823e4c78b8bbc8143098c63a8d05177633b40ae80a119f6103c1dc8706814306745dd8ced02ba098c02b8d050b5e31d405081771a020f3c35486950d4e1b5c67c8cf715060834683831b19dd05de0508bbb19da057413180571a0a16bc63a805b078630446818baf00de05dc209840d1a0e33f45e4844119f20a5c362417784c6015c30740a184c6341403b80a1001e33f41b5842102ee34041e18b930d823c5c0f387c082ef01dc0bb8cfc833b2eec676815b09b61384681819d00ee33f421184a709a106765dd8ced02ba2d845dd8ced09c634042708d0318ea341467781a5033a337467d419d881e148c7f040e39a0e10ac0718d02823f33d42d78c75085210846838cfd03f606ac0d98cef13a233ca07bc3c700ee099c20586fb005e0d8c76840f3884e29b200acf631eae0efc00a8c76810f31d4468406999d6058c25a405594e633c2010c02900d233ec010840b0836105413b8d02804331fc0348cfb187a33ac2378d01010e33c40f58d03004201540ae816319da33e45dd84eb0a4e32f468380f319fe1a6467a8ca906a23efa079c4eb015a02ec08f8ec7065a04cc0ce405583de021c67880f719f201a467d8be3010e33c461e8ceb00aa03cc0138b730dbe33cc0d2830d18de31c4677824d04760d047948cf481ef01a467d8c3d19d6021c67882f301ee149468381ed17c603cc04386dd19e114960438cf100d233ec07985250dba07be0f58d03005201dc67e842303dd03de0f58d03005202ec07b807704ef33f40f7c4a707ed03de0438cf1187a33ac02a80f31f3a3c5c07b8d0705021a2467940f780d233ec079852503dd021e0f58d0301ee09f467982851a0e01d4079827719ea31d461e8ceb00aa0a0c67c81630cda021c33d86a10cfa02ec0ad852d19da0d0c0b18c1f09a119ee0348cfb0936129c36a8cfc8a5b03dc13e8cf300ea03cc13b8cf518ea30f46758055050633e40b1866d010e0a1468380bb03d6340c0348cfb08de340427584a51d8e33f424d86d481ef03dc07a802717ae2f5433d8cff0a5a32f40348cfb11ba2a8233dcbdd1a0d14b60348c2f19f5149e2158631023d12962118b3686433e4460641ed8052009c03a807719e633f4212823902720fda0f5c06919f6038e61e847119d5026e13b81fa80d32f5c5ea81eb00d2026c678409d863a162a04dc0f501ee309a034c1ed197a07ac28e80e3187a33ac01482f300d233e467b809b02ca05746818ced084e0d3c6388cf31f4e3d8c3258c8e80d330f467580e305e633e407981eb0a3a027467b806919ea0d3467f8c5b16e62dba034c1ed197a02740f5851d01e600a463a832108520eac1da869f00d10c8663a809d187a33ac07182f319f2320468341ed81c630f4675832103e207ac04e8c3d19d62eec676815d19fe316c5eb8bd519ee083c67a8d051506341c29685271df1027604e8cbd01c630f467581ed064333e417981f197d233c20f6c09d197a102c010815b03da02f41438b6b1a0d07b603786da813b07b404e840b0052323a0f6c0630816038c61e8ceb0042192c7b18cff082610442ab8d071a060c8467882f303da33e467b8c1701c107b60f5851d01c630f4675802102b60bcc7d38cf9190e33ca0f5c02903da30f467584271a0600a423683af07963402071cc3d19d600a407184271a0611b468081eb07960eba0f5c0e3084e340c61e8ceb0816059467f8c5b01e6108467e807700aa19b434786950d1a10a468380af003614741d38071197a34141e385a9087e12cc2c540e380520eac1da80e31daa19441e68cbd03d633c40f88cf518ea01aa190c4130d8d07c60f88b6b0d8d07ae1e68cbd01c63b54328867b1e860ed4079832103d633d404e81f083d70ed407981eb00cd0c8657c81eb800e07aa071c3b5187a33ac014815b17ae2f545698cf901c6026c052816502ba340c6768bbb01ea03dc65e84a519e207b41908be7192a1a4637a8d06864307c467a80f30052056c5eb8bd503da14745f381ef1a0e1a4c2d6868f0d2210fc2c584db0641129614184a481c730f467580e302412b4e61e8ceb01c6058c09041f1987a33ac0718ad304f609dc13c82751a0e33c467c8cf31a0a14840f88f430cf62fba569cc3d19d603cc071802102b602f460080bf01be33fc65e8ced02ba04845698ed50006194403383c71a091296010815b017a30f4675802917ae2f540b2815d1a0633b425280f51985331646e8cf08d8f1b1c6834cc3984e07b265bc2f303d5323e03583b5075532065418d048deb1bd46824c7f98b633fa63dc5211a0930f60ad8c80984f14ac29985ec8d8f00a461e40f38d8e03cc6838267188d03ce363825f004e07ec3638029003600845eb8bd501e6285c07b848a81e703cc2cc825f004e056c11c8cf304d60cfc67c40f38d8e097c010802702b602f4613823919e6098467a8c7b01e6302a63dc2b50b41309e12f80210d8e00a400d802717ae2f5450b80f717bb07ec245c52909151b1e678826919e609bc67c825f004e0c3411c46b582c2304225cc52104e21f04349868f0d22))))) (q (q (q (q (ReplayFast.packedGroup 6 0x33dc006826919e609bc67c826319ea0d346384009801a002406f8cf504ca33e41338d07187a33ac0088cfb178a11c468085271a050046006826119e6099c68382630cea33c2006c009015200340088557192900460508011002b03840044011801a029461e8ceb001202fc0508cbd16d633fc68384110022340c6788cf7182e31f2008ca4d19f610442098d031a0e14c4079400f858a0ba2006cc3d19d6003c07b8009001e01543258c49001a0054678802f002233d405f80ad014232f4010815b00ba33cc01a8c0a80bb32c40c78c70806b069c46f400f801a0054678802f002233d400480bf014232f4029800f1e9900be03a8cf3061a3a8200ac00d187a33ac00480bf015a028465e802102b6005467781a5006a192c3288c490c8a33dc0178cf511be33cc02e8341069e33b40ae8181028a32c202ec0a1197a056c00a8cef034a002405f80ad001a00d43258c49005e33d446f8b6e802b003461e8ceb014232f400a8341006a194402e864519da05740a68180806b002405f80a1197a0cec02a8003006901761a78cf6802b00bc67a800d187a33ac00480a1197a005401a816502ba340c6768c9500aa192c7b1805d19f61a6448c8d0680bb002405780a90042013c1b1802d03461f0428e8a6c80ab002461e8ceb02ba33b464a81651a0602fc0508cbd00d62e141e28cfb19ba340201ac009017e02bc0508cbd00a61a847ce8f4d0c963c5c003806b0f820ed41d0851d191900be0068cf7069a004400ac07516dd004661e8ceb0012037c676815d19fe02fc05780a1197a014c350864b00d600541dd8c58801b30f46758009017e028465e8cf902c601546238009017e028465e8c3d19d633e40b18055187a33ac67c8163014232f4006800f805e00d467781ab001202b405480a1197a00840fd851d005a273c1b18cfd19f60bd4682400d987a33ac67c8163014232f40298009017e3d3467c8c3d19d6000c007800d19de00443258f63196e2cec6784011801202fc050833b1979003614580a1037e08540048cf9010e33b464a807519e6199c28e80a1197a00440068c3d19d6058c00480bf013e017432586531eae1a5c35386a31a0e34142d5809d15bd021e0508cbd00ee33f40018c3d19d6058c00480bf0042056c1a18bf1013e05143258651027637a4355864505fe340c0c384b3064901a627584a480bb0484471809e802b0f14035400980ba33ec0048015084e2f84681401580ba33ec0508cbd001230f4675816319f201a40ad806102ca340c5e486908013047c679806900ba33ec0308015001233c413180a1197a31d4029815b06c6021c7ce807719fa108405e82811a0e038c28e869f024b0ed433540e3801233c463d86f6810f017467d80870756021c67f806900ba33ec00a800919e231d421484211a0e33f42d68077075e14740718b6319f1047e67f806900ba33ec00a800919e2098c0508cbd18ea014c0ad807503522dcc65c8f9d0a3a1a6c3468363010e31747e283ad19fa341c05d85590b5a1dc4114858906820c645328cf8810f028465e8015076a021a07bc15d19d9038e0348015001233c41318c750042056c0ce86dc80d333fc0718d03002a0024678826318ea028465e8c3d00d233e402e8cfb00c2104c5e48d0681c7104467f405d99fe00540048cf104c6028465e8c750776103c5f186468013005414580a1197a00241428d0719fe01745508cfa80bb03dc00482851a0e005467f828319f209f4679825f18ea028465e8d05078e038c0fb8cef18ba017207bc009050a341c00a8cff04fa33cc03a828319f2097c02f8c75014232f4010815b076a038c67781ab170e33ec68280f71a0603cc28e812519d6058c14a40f7814232f40108167189e00bc0f340e380ea014c01a823d034e019c325865318921a9c63c822503d60a4c18b85770d4101760d580a1197a002413e8cf3050a341c02f802119fa1564027802d06c633ec1e0851f03ee2bba004ccff00be0054145815b1a0a02f402e811f19f60024071405d814232f4682801518ea00840ad81ed19f614c421384211a0e340c67e81f5024a017407b41ed8a3a102c0508cbd078e00542d78c7502b60024683842b084a340c67e8f9f0d663e4c35386c1172615e426d8ced033e0d044e0829919e608ec37241eb84c22e0202ec16519d5005667a8d05198a00540ad85210a46341c67d802384f6128200ac0a1197a008c02e805f00c233ac63f8cf119f60f040f5871905e633e467b820919de00d4033864b002a07b468341eb99ee008c0f5806100be14e467d805d19d607b660b870e83d7028465e805f19e2017463f8cf904de01a2011c1eb1a0e028465e815b03da008c678853903de3f9c05e8cf318fe09e403a8fa719f23c5c7b1864b00d6028465e83c91a0233745b58cb51a05008e0f681eb1a0e056c7f1802319f607f46778c7f03e1008e2058021084e0ea41d38cff1a06093401780231da109360508cbd19fe0f1c2d48c5b179e1954347843f09b6137424b8d0083db07b466241f1814232f401a802102b6300c67e8423182a340a0f6c1eb1a0e028465e815b04e207bc7f38cf318fe3e9c7b1864b03e233ec20e81ec83e328840508c0e83df09c40508cbd081631fc0f68cfb084e108467f8d0319fa16a41e3871b0972059c0d48cf919e60c3412681a519dd07b61e0864683d7) (ReplayFast.packedGroup 6 0x7d47ef49a395b207d44764517842e084c06e80708947132415285170e710ade13b82e8854b0adc15287390945260e19589a31305021e17d8087152227f409b82b103312d8604381c589860712043c6fd058a0bec54889fd18c20a8404347fb9f2a13243fd4b5f81b2025a002c00519c52d760028e6a920f001448347b9800a1ee23c8c0050f211b5600286d48c6b001431a41cb800a072a36ec0050db9041e002810685270014149435f800a0d7a217c005085d079e00281e684c700141314b41800a30c2374c0050dd10936002824c864b0014192400d800a003259fc00517e900d60028034813b001404e4b3b800a2cfa399c0050e650a76002829c8e3f001438f47a1800a1e82586c00516191ce6002873892af00144ab4999800a266254ac0051529273e00289ce83cb00140f24329800a0ca249ec00512791fee00287fa932300144c84979800a25e24a2c005128924e60028938942f001450b4589800a1622380c0050e012cde0028f72960700146544aff800a321a57dc005195d2be60028c0895ef00146164af1800a30ca486c00512192bbe0028bc8854b00141524ae5800a3b2a56fc0051d8102f600280bc805b00140164ad9800a3ab256ac5d901651f663ec8e910fcd1516002854495a73f3c56c44b989863a1a24fcf950cee12b418984b9093d2aee10e8c1a956f17cc5e54aa1854e03da54fc56d1db92a5e2638c82951317cc75c4a858a9a1a7a541c56d011e096a2d8cabb0b6129ce1608f5a94db1e340e187de859b0b34162811294cb130c2764633898618ca3acc0050eb107164c185d10bba0cac0f88639199a12ac76e81c50aca2e0a52dcac902b12656002810b13292936013822d159128ee2248f52946711dc7574a2193820b92500c56517c9274608789c1184927264e082e88dfb0b1437e49c18bd611a24ddc56b17c903de04780f6931b05840c149819ac6365c2388d9c92ef2c0c6e5494f8ace3b22487c44d1d6500662f6830f0031241e38f829284ff09fc33a490385820afc49d45599d0a39d42ac8e2882830fec0a048e39cca39542388dce91bf16a42d78e4291bb3a8412b4891950a153c52d43eb87d62e5457b8ba88e1f2604387898c818b03146a480d31a71031606280c71c69205e5dc88f2901315a47fe47f986c60f3405783aa8b171cbc5af84138826099c2d6858a8faf10341fd84391e7e020a3e3c3a5038d1f062248a968f7318642f6879188aa114c01647718aea3a023a7c36507060fc2397c4130b5a10fa390c4f502de13b238dc47d10051c6621283f0861705cc1858a608e1f12f44cf4707897a2df237ec32b06211bee03d8c3480b7016c01f8ab68def11f44c546f58f5211f43db45ab9d3616ac71f46f1974e2eb42a08b9c8c6b18d439086368ddb01d41308f9c875b26dc3f343a9875a0ea236fc5c10812036429e46dd86e63dca36dc2fb11ed1b562f5844f08a224e461246c78bbe17a429b453d8a7a1022359c0af0172065a355c2ab07391aa60b681ee8d471bc412a469f8bf618420ebc0111cc1072e0e581d700591a6e3fc80ff0f211a661898f688d2720143b780ff0f391a2e70c868b1c511a4618a8a8884df298477a813a84d709bc1358e0489d713ac40b46899f5a12aa33dc7d7139119d62ef85d70bca17ac645412381e2048a336c5e90bbe17942f58cbb1d42062429b46078c02181c522464992c22dd2323c0d116b9183e03a894e8197032c03543ff8a160ffa059c50b016517fe20a8ff28b9b00c432441a982ae06a20d5c151035516ce0b88f2a8b47324c30c8ad48b13185c376404180b601022bdc2cb0e5d15de78285fe8aaf0b1448340e78036039a23dc8a308f514b633584088a4f240c10c442d81ae10b2071c4a701c514960248365080a0e5a086c5630b220e9c83c4107821a041c37444eba0621f4226bc54315dd12e62e68302896b159c5f244a5879e02d2250c2b1031e0d72239c2b7073911062598b408853132c5ef441d94da0f4a0dac1b50429106e21585a2879f15b47cb43c98bde3fba1dfc0d907cd0ebe1ab866706210eb61d68ba30b022ea21d6c5750af62e821d4cba7175a15cc5d5436f80fa092a1afc8090b810b5e15f82d686af0a0c0fd434d82e60cf2149c2930c6d0d2680088d8864b0a941ac43238a9e153457f431b85620d7218bc63102f60a1c21584d9026a0cfa17ac631085628ea14cc15d03050a5e2db8620852b182426385990c650a4e1ab83550e4218d2030c061137509f61b783aa84ef0074013811484d302b45e84263804e00ac4cd87010731093608581050dd108f63b587ff01fe1e5a114c0d7012d07c6304863683df28cc31b41ed940228ec18841eb8ace408a0f3c1e1128906ce074813c835703a40b4813c8353035c0cec0450125060658a819b1bc1058e4b08b88802300445d881630aa2152c5c6416397622e642858bb108e5056e2b390388243036410c411f8552085207bc56d04b9017e02f828512ed03ce5788890815302a440d84791009038e0ba85b2815312043a740a58592041462a40a182f6135a04fc111009e003a04ec37b0059021e0b48a9f14b203a41a4405d8ada243a02ac41102ce1a8201ac287195900be06781b280431ee43e3831d06461eea00ac0d117b5004637e8c9d15ca2bea006c049139d00260068cf111ba02840048014801b)) (q (ReplayFast.packedGroup 6 0x7a430882970f4a17f4309847707220dfc49e82f70c122fbc0fc854483d30ff46058611052e07a421a85fb0c2611dc29a8a6509da132439581b30ead14d61fe8535086a1e942fd861308ee1f2425d87e88eaf11a41bf8949001d1cae60583fd0c2207a43958296886b0ff43088c0b052e0e2c3bd843483d307a430d886907fa302c308829709fe17c41c8837f13d20bdc3048bef0bda07d456c42f78c220ff4605829707161f8c29a83fd0c221f7c4a689690e0a25b20f4c86907fa184414b85350bf61d5c3048bef03d21ef417b87c88fc71f8c40b88fc90d30ff46058611052e0e2c29a89f3119627d44e9886913ce268c148807d0626091c1c8837f043a088439989be886b232c4fa886913ce10d44f649a3919627d464b89d292c7043c1bf89d108d225262288ade916f11dc77b474998aa17f41fe87488a6b302c1fe8611052e30c445b8c0b07fa31542fe8611052e13fc3ab8609052a184c23b84ed06fe13241d585350b3602f40ca84f48eaf22dc62a85fd0c2611dc1fe86110fbe1e644b4896d0eae3c323efcc0b07fa184414b837f072213fc3ef48b798aa17f430983fd1816184414b84ff07220dfc4b187df9346157a21ac4351ef518463088a0f03ba18444ae83fd18160e2c50781bf0ac617c47cb88b70fbd23ee3778c56916f1a1c3cc88b712da3d544a447df8316232c43489e706de0a2c1ce4611988e184423b860d0fbe0ff404387a50f9212ec5c347df8fbe311c1fe89eb0b611f7e1fe87df07fa315460585b111ae021c3c68b8720fa1f8c40bc81711f531561fe87a493d7204417d89eb035629624f5c2b313d616442df414f82fa03e40a74c4f9fd60c7426f8346988f26dc308c3fd0c2130f62b68be49867130c619472b89fe07741c8837f128a264457e81f5037a3af43958234934717744d14c33861618da618c6bb1e1e30be1bf82c715f926764a789cb1f0200ea1e0c99d19a60f047284c2d9f8e086a25dc31d0975307e4ee886f1df6288a60dc5ef0ad23b7260bcb6f025e130c0f74c15839e0cfa404c1dd1011304608b8008981f37640b988fe981b0a4c48387a10635302e4518f24981324e40074959815a07dc1fa45378dd214da4a6c94d0aa62562601c4c7032e01bc20e46898bce130c344863295e72bcc3f24c01815e0ae25fad05104292fc63e5811497df13fc7f2836311d92fa62fd8fd3085641ca0f3cafd03cd2f8e05c842b2055131626284f097c330a42344a8d88f6184a474c8e900fa2a325c5c73f1cbd2a66240847d1531218e3b5817f10291b7e431856517161b7a5efc5430f9d2f765a6848d0e421acc2178b4d0b7e09a42d24bdb9f46045c00487690fde01f43c14bd988fa1ffa5ebc61b156d2f562a187ff0a861dac3cb909b0f090a3e4318565051e1b7a4cbc543132e244c7a28a6a97a3154471e4bcf8c2e28025c5c5711f492c7658e8b8a8ffb10bc10a44879026121c3fe4b5983320d62576caed0a962e42383c62b186e1c1c5ac46ef889a1bba5e4cfa303861d6a5e2cfb1017925ee055897a977b164429a4aab8be2186422685ec8c3f187c2df4aa5845a095a48bcaab122e2a9230fcf3b0c3e122a22ac455124d2bf60888afc97770d8c47241078bce041c23443bf8aca0efc6f54bb9809a11a25dbc793068d0d7e2b284ed06be13d25d8c4d909e1201e23e8806971b2bdc27a4b898b220e9c29c4b87904e15443f4481d890220725c1c3d518692c6e215827b01792c06240881895fb04240164ad388fa1ff2536c4c1190506c62f88619009e06c208fc06f023d27e62228e8c93d70bec09b8b0d13b3065418d4965858a2c9417d88f983b62964479c0e902290ca6194873291730b1417d8c608fb70a2c45047d995c2204439ec16d1e2a06622d8c7a50b623db43de44bb868e05f425d41df83be3c12308cc3b010e2762191c10f064516c604387e889771cf4277449f83ee0cfa14bcb1b052d0c8e36a8468852f3c2404389f9052e405a152c5750b610a5e0438aed06462bf210fc5671c41021e3f3821f0c222a14195867711720a9404384bb0fb623ca043ca85043e1f6430882970c2e127c04342a5950a087c3ec861115a60a5e46b832b0be2071414b82a51f0e23d6012813c852f0cac30b84c902d218e414b835891e712ec4f848b9950a22e43ec47e3916e23d4226855e8fb7259483e88f88c231e94308877b8bfa1d261d686128c231f7c3de87d90be22a145808617179618443bd8749058217c458087e30ef51d264f989eb0442130c3a48c348c2317c458086110fb60b043f1ced30fc51f6e4f38ee513e518464798ed911f5087e3f3821f0f91127e25a80b4843f127c10f87db150a1f643ee88b9016a18443b047db95a6087e3ef8a85093e17ec3fd821f0fc1127e24f8a850fb21ef43ed877b1173185c25a47db8f1a29b4497449f9172127c54287c90fbe1f74308cefb09760c4c33b87e0893f1f643ef8a850bf61ef4309861108ee150c5c187e1093e1f6a45cc7d90ec2043c79286d511712d8611085b4810f2d840434a858fca1f7c54287e6970b2b642344b8398ae130c81442a985360aa405e4b8197b218e22d0c6b30b412dd662b846908a2296a5b9c5a10c712dbe52b8143099218da5b5c10f14b12d8e2b78edc90971a1c78d81bf01f2212a4b1c48112c52a464428c349097319442580f693fb) (ReplayFast.packedGroup 6 0x65c487861f00de08520a4c05503d203f456684db0a3a0ed411a81a508ee0d7c7b5814914aa2acc4788ac109d213ec11082471a6a1574069858a829301540e08148834b015442f4149937a27744f088c909f6088436f855d13aa15c403e8f350b7d03f602a801703d203f40d28149015220741c0828b04931f6c124428b8f5a304c0fccf9b0f4d05261628c3b162a0d1c1898311029203e400781cd1ba9069602a80fd0f4617f43098477153207a41c0801700aa069407c800f039a076c5c241a5829a3f3c47440fd80aa03f40fc81a50516092458a8021068d0926386901883f303f402a80211df61eb20d2c8a1068a0d2c18a817f14dd03f602a81e9034a1e8c2fe80210b8603f20d2c1f9051606942fe861307020924101802101fa3bf431484ad0ae214e48228c350e7d092619b819b004203f477e8ddf09be3db452541f983f217f454c861283f327944ed903b13ad077e3388a5901f603a42c981f712ce24e20e0c7d10ef23d543dd41a5919226f44f08221048e01f41c089d481fb29544f288f114362b0207dc34d058a19c460c83108097012c0164055802e07a42fc881105f62b84159816d00aa07340ed80fb052e2b6476d8199015a01bc07e414f815a0c9c5ac40e1846602f47dc80e08297375460c810d858e0ada07ec33f04320b1430f40fb90222b840b68acd12ca0cfa02ac2130ce2127a00bc1e9002e0e0c4ae8a0f037e0ed428e85a70a16155436886d30d6e03f43cc805501f6219c08688571d5e3dc4627831d08ee05f40ef885c821b2574433883d0f320de41c48a0f021a11cc2c6859318320ca47aa885481f707a400b83850706257450781bf076a14742d3850b0aaa1b4436986b701fa1e6402a85fd0ac603ec2e0828b0c2607e437b88a11169015649a88530e161c24459894700fa17dc200906706de092406983d907ae0f941308ff900aa18a207ec1e9002e283c0df895d070a03f4343886d207e21da07ec1e9002e283c0df8383070a158c34381bf0b820a2c71d88cf06de27ea07dcacb002f005c07e80fb10ae052c2c784b70ced052e07e801701f6215c4298eaf08ee17f41fe814b0976219a07dc01701fa03ec2c7867709ae0c4c7e7889312a503ee0f4844707fa005c07e80fb0bfa184c23b814b169a0be40be80f90291052e2fe86130296231c45a8c4f1179052e3cc8fcf133e254c7aa8feb129612b403d8c350e1d03ee49a88b3126601f407d867709ae0c4c77d893a81f7251c61d847701f62d340a782f881fb005c0f483fd01fa17f4309829710e903f614b80fb9f9e24ea00bc01707fa03f40a582bd03d2069443e8eaf05aa03e407d8477114e0be4627889a834b07a407d85fd20fa21444208c3b189e11dc25d88468297005c0f483fd052e3f3c3b340fd8a02005e1fe81e90296005c2c7871501f7135c268855e802f052c1fe844708960af428e85a703d20ed42e785550d063abc16a847701f203ec07e82d318ae0be400b81a5038225ac475831d12390be662b8b4d190a1c845a481c91e1617742f38bbc802f0af42fe82f9002e3f3c5be444b83d20ff414b814b057a17f4223851d0b4e0ed42e785550c261a0c16a847701f203ec07e82f905a6315c413801703821e0a00bc7ef1042204c379880b0962005c2258ebe8b9f0af42fe82d30a1a10d63a485ce82970ff421a814b0cee135c1898c1f03d222a44648611068d134633b8f9502f62c2422683a709a1052e21a83fd088e07a434489ff11aa277403e814b02fa05fc5a68a228d1310d41fe81e91152232446d861106960a2c7e788d3190a28242df461182fa05fc5a688d2886b10d42fcc58f0e2910d60f483fd052e111c21a8fcf14450a5e159848d169a1c8456685bf032a0a5a21ac7750566070c21a8a030bf628fc124821d125e0b4c4e682bb0bf20c4221ac1c305660b6475580f908ee315c3d3870d1e820f643d543fd888e3a441fe885b086a163c33b83130e2a135c8328950886b22ec4b78937131618444a88c3b063a11dc5db84348c2301f449b85fd056617e461083588bf30c4c2e1c70d0c51152e18e8bb68a0321bc43890a5107d135e33b8f9502f61fec583444783d20e0484f85650ea23a443d485fd0c2611dc1af83fd086b262c4a88c4f12fd0ff674887a90d0e3a443d482bd17920b520fcc61308fa25bc834836e83d307a41fe81f915e50ff62a981f90a9607a441541f983d20ff40fc84350ac61a740ee8aa30bce14043f085f9151a2bf45f0443583f207a41fe80870b62135c3f0854309fa2bb42c08dc7088e15720fcc1e907fa10d40fc86890ac607744cc8aa30bd22b6a21ac5671396075415586670b8609720fcc1f903d2184479241f983f20e2c21a854b0aa207a40fc838b145228cc1af44358a9615440f48a29204a2f421fec3fd086a07a45794435886a0ff43c644d783d2135c57344358e5610d462a855f0bce1a1c0df8aa28e571cac2a183fd086a2b9c4f78757857a3d6c3a4c4430abd1cae1fe81e90fc11a262a5855103d2207a308c54b07861dac3f88f7b0f0910d645181f9086912262ed868883f307a42a581f909121ffa29acadd031510d675781e9109227c20fcc54b03d23abc7748a0c83d307a444381f8852f164405e41f998160ff40f482970ace40d42d841e987fa302c308829703d207e417bc1dd12f107e63a483fd1816))) (q (q (ReplayFast.packedGroup 6 0x3c6c0f481b10706221c1c48099022e0be41a580ff08ee063c55e875b0fd613b483384ad07b23c3434d84c30ee503fe07f80091e3607e21a5c1b1110e07a41c1838901320d2c7578ee910d90d2e08b834b1d5e07e4004434b81fe0d2a17cc0170e363c920d8c2f90a9a3e8c0d882f90a9a2b4a0d8c5c5002e3abc0d8418f86be07a41c2818e86bf0d7c0ef826e86bf09bc2a68eaf0f5d0d6600b8eaf0f690d2e75787a8867b28b42a18a3486573a443c7431f88fa1d9217cc01705f20c7c7488986863f3abc18f847d11290c7e745880285f3250c5088c4310e50b2e3cd828f857a20c441184fb086909be79280171601072600b81c88483177429d8ad8845308b44fe41df8a9a120440941c995a6153438d41b19422153450540f38556159c4e5866703aa2fd200bc21f002d038646e8214814f11f450a401783d2029c12080e10362005c2ca842901e5005e00b81e9039201bc2fd8c290839072607081e9014e09040d880b501e62f3c08784291ba61ce4715832f02b204ac56441b1891a15142cb82a30b7d03ce0f4824101c20e1400b80b51e4a120407940e18482029c00b81e901c207241c281b0839332142468b4d0992300a0d8c0171f9e204c2a18814829f0bf429340f3932e204a070c2b3073a07a405382b3069a005c07982f904820e0414781c906560d640b4822903be053c487806f20ba06c44c1813d0bbe009c07041b18be21bec31681b1063e085416581fa8393005c0f480a7048203cc17c82b3069a0e047e781c90696240c055905d067a17c430b844d1ba630d4316826e8697029c159834b069b16542df434b814e03cc159871f03be05a41ac433d867a150c4898b1316b63b945bf433d92223b4c5bc432f899a30d2120c0a70482158c556818f0b8210bc2648c451e490a3e12386ad00de1c5419787388483005c7928ad30a862f62079c2b30b7e165c2ca80f2839329a42a18a6a81e703cc5e2818d09e103ce31884a2814f005c0538563080207a4053838501e6207479240f3814e158c00b8401014e0a3c2b181e901e60ca456d81dd133103ce0e480a70bde158c7cb80170bf607a461d878101e60d344ab869d003608dc04a8acb066e0bf43cf86291a8e3894290823f0482382471981fd1bf10ca6163832585922cda0e4c0a7070607a2053c28f002e07a41a580a706be0d341948381190a12345a68387095a0c8c04a8325026a05445a481c90886150c5cb8b231d7e2da2192c35f16ea072407c854314f20c144d441c987fa2492053c28f0696005c0f48329070232142468b4d0e423bdc256832305fa0c9409a8c731086072478580bb08560f4c19e85bf040a3e64053836f0f9a2c7418e87f686df3fac5ef4329851e0d2c00b81e9016a3c9423b83811f320d341b7810f06510dbe22383d706dd111e2a1878520fa1e5a214c10f056e16fc1c38377041225121f2c2fb056d0d2e00b83e5051e005c1a58429187611dc27684ad1f32111c2a18ad2888f3fac3e74325864a15da214cc4d1ded0d2e00b834b18750c9633d85430dc10a3e00b8325051e158c200cbe90b710ff65c8907d13610a3e00b828f07cb20bc2a18826851f30ec23b8017064a0f9414783fd0a861f345db867b063a0b1449f8a2a87fb11dc7cc854b0f9d0a3e1f28017064a07a45ee8017051e0d3404b8bd517b50f961928c3b08ee0acc2df85710ac213b2192c5fb064a2074309435f9462150c51c432583d2063c1c28c3b002e063c1af8f9907ca150c1929071108a16041ea84ad203230d448b43e58f9e0c74431834686bf005c61d81e91f320be40c7835f0a860f5e3ca875710410d7e7cc835f06df12045bb435f85f2173c3cb434d92fa41721a5c0f30a86121a192c3250e6a2aba193c1dd01d2003a192cc1f16f2313c55742f990220bec570816d048e01bc0cc42478566086c10c859f05060d520efc199064905261858173023a0b9200bc1e9002e091c0ef8609029202d42c1848d0a8905262fc814883bf07a400b824705f212340ef42f9802e091c7928477064607a41238f25002e0e1417c881d016a11dc3068875064e0c1449780f918ae11a42218ae30a1a19ec38343278f7e0c9c83e877685f307a41238f2508ee0e0400b80b500aa207419480f910ea0c1417c43299c562dd217cc875070a1efc17c8443064e1a1c2868a18864f12044e342f98abe22a43ba42b7821e0a5e172828b870e0ddc4c842498382076c0e681a481fb14e482280fc848f005c0c781e91e4a11dc0efcacd171a16441d3888a83830b8c175810b132106964ca899105c9063e0548f2482970acc356835d02da2b3419f40fd8956177444e4055815a02ac057818f067e0c9200bc01716a2005c0f4805501fa052c0a48f950cee05ec2c7905d0c12160c05e85bf04062e220a5cf950cee05ec2c7905d0c1205242c18a59017a10a40d941499f2a19dc0bd8b0681fb07a40e08acd00aa03f400b81491102214443b88af0bfa184c23b9003176e21ec18981df1bb206940a541c181fa05247e7889e8293052407e82490eb9052602a875f01fb03f402a801703d205240e08f25048e077c0d28806848f11dc0108bb68383005c02a80fd029207a461d8477176e0c740e081df034a1bd20e0c31d0909052607e8055002e07a40a481df034a1c4c42f41a5858a32142468b4d05f205d435982e1085e) (ReplayFast.packedGroup 6 0x11a42d282df06b117260eb849703ba076c0e684350b8b0d8c23fc6b115090eb623f83ac83a7074c1bf8434842308440eb41a986aa0d740d4827f04a9148e2af835a886f3b6c1ae4435932210d2218c431086e1fca23fc9b708fd08161028b428a43082c4d0835c8a3f147c29085231cad147e705851f1c2d16ae70584838776383a0ebc1d7090616ac40882fb0b873f0417545ab8906075c17d8b548b3f01345f8458d809a0e62241c1d7090608344d08c3889070bec24a81d7056607744b282190b7e120c298c6b10b61120e2988ca686f300ac1d542f39c9a37341798e1283af075c17d8483092a0de473041d783ae11ec24a801705f639822c5c3950b130d8c35845838052007c08a4581978e0baa2bbc00f0ac30134479455f815a02dc0cc455d8be60b143dc4555812602b4645454b850e3052004c033006200222a2c0c9030d150e1ae873d06a914ee29d854f16ce12f45ce453b96e212f45d64501993e01c408882ea87830f04280449f88ce0dec24f447f88fe206a287c1e908d20dec0848327864e1d620d8c1b11d3e39042d68e988a1b11c472b450199ae39741dd8e54886b2bf417241d788f61f9c0eb8837086a259428644298a9e20920ebc2fb0a0209bc24a842903ad14362868e370f5d143671b8827134a1efa280c2fb0fce20dc3648491103610dc72d44ff81763292005c17b00160282243ce571c2e148c73443eb8752121a1bcc3eb186210d20f0c1e106f20baa274c50f0b92117226fc4f50e4230aa26bc6190791134609684d90b221d0a13ac0f7150609d4645434b8696315a266c3090bd912ee22287c0896f130c7c844b186fe0e444c844a395d206ca0e5c02b0556072c2b38aa4877f0efc572449f864e0b9202ec9cf00b9121e2ce8e62890b1c840cb44818be63e5a23ec26915f111d62b18adb1331029605286dc88e70ca4171445b8ace0aac2f888e71dba0cdc4ce85bc83cf0dfc1b9839103cd115e3b490370f99034e069872e88a317ec303444b8bae19b20f2c0d103c906160688184888f0df438043098bbe30ca13fc30904fd096e30e825d16da096a131c01d04c5033e0678bfe802b058400a41e5881e2c420c2c161030907060f281c0857b043c35d82fb06be1b6c15e443585f610a60ee86bb06f301345e342a789aa049c16482e484230bec7b0811111720a9c1088ea106f103fe57480fe880315b40448e1c87fb07d40de43d795d2223a11cc25d04b60a6c11c421198c207541088fc700e23d940568674823b1bbc1f880b902390e361b48387809a0e6a1bcc1d5185a3d921b7c599120d0d7e1bd824886b33b6c0cc80db0c3e08621a5c381092d0d1e0e681db05c22e12199c1db009a0baa195c37b064f0e344c8432588ee13d4054431f91f219c217cc33302ea07c2114c4c3091e1aa431b41e985f617ac228844f0eb1077e1c3837715fa2b645a441c9802e1a7a0d8c8df0b55063e0c78324820f29f42a18a7481ff23fc18840a783ea08a200bc1e9002e029c1c286f51e49029e0d8854d0f5e005e2fe86130362029c0ef81e90392029c24685fd0362151c2a6801701fe207c4108107104e3c3462f84ad063a2ccc3e64017836207a40e480a70a9a0e0400b882105f2123453284ed095a1534405865d0fdd005e0d8854d014e07a40e480170a8e207c19582fb047a0c9c3df4107891a041c304831f12be1512193cf6d104d0be641087cd156a209a0e4c0a703923aba053c0a7070a07a2053c0a701523aba053c1e9014e03fc17c81b10bfa0e143098477110e1db477b87130f26198a17cc1e9070a0be218fc48d0b361512053c0a703d20e140ee832905d2041456d8f0f05f20c7c75784770e26152c403431f86f217bc2c4833d08ad0be60d8854717b23aba053c1e9070a0ca478781dd0bde06c475782f909fe221c1c48ffd0c3a0ba408a87cb064e1c4c3b6860908ee17f425d80a7192d0be60d8854717b10b2e5cd8543174906c600b831f002e1ed40f4801705f20d2c0d883470bf60b2a1a5c1e9070a0be21a3c48d06450cf626182951f22166c5a042bd85f63ea461f8249054e00a42b786a51d91063e35d8f0f0216063a129c25318d106c615e8017036207a41c2871b1d5d0c9635d8f0f04ee0c92137c2fb047909063748aaa8363005c3da81e905f209bc00b848d0bf6090441888230fa613ec2a5883914ca321427a8721101a12b40be819708920d1c03782ef036211d2120c0ff05f60be400b81e904de0cac1a58241067a287411e89151485090600b81e901fe0be4137832b09b60bec120434b891a0e0458788fb06ee0fc2120c2411eda1f0a195c5f31f2e22e41c0856e863f2c041ac428f80520fc2120c823103220e42a1882b047b182414a8c0c831f0de44c840ff83d2063c07f83850655063e07f818f0a9a1e520c7c0ff002e1e6a07fc18f047a15342a380ff03d2005c1c28bc314520e042af8b1f0886113475b8b64831f08f42a680ff031e07a42468387070a1ebc2af868704822b640df83cd03ea085c10a82fd06a613d211ec01703d203fc2fd8385051e0af2114c22d037907e61148ad881ff03fc0fc8547063e283411e8f1a863f151c3d88e8b0ed507e600b8803002e17ec07f82bd105607e441842bd802e1ed20fcc2bd08b6184a0d8c39f07a503fe1a5831f022e06c444381e907060e2404c80ff0f52)) (q (ReplayFast.packedGroup 6 0x76c49c899101d20b92076c833101e1f1441287f51dca1e1a02dc01300160bec00b826f0c2e17cc1758b250bbe17a4163829300b60cb415e401380160bec009801713b20a2430b802b0052007c07e8115031e3d841ba81b0802f002c00982fb01ee07340ea81dd03b603b43048149086a069405484930296091c7308017106e1e1c412882d0e2e20ca0a4c2fb001603dc0ea81dd0026185c2f9814909420814144c2b30d5a0d3438f414985f6002c076860901ee07540ee80130be6052c1238617040903b600582fb01ee07340ed81dd0026185c2f98293029200b421a81a51322124c0a582e517e203b428483d3074e309c38f82b10431052600582fb052603dc0ea81cd0026185c2f98029029212844838375167e38ac16f815906a20d3400580f703aa07740ebc617036317cc3a5414985f603dc00581d5039a172437e8149052506a640d8199911a20120a5c06f041610dc38f835480ab2e742ba8b94806b0b2c2a3854d1721002e17d80350d5a30e40b682b3001616fc14381d7039a23dc19f80fd12c900d617d80130be600d435d8f6105d60b940ed85e5040a264201ac05503ba07540e682fb0016004c2f9814b132a00d40d48f96829701540ed800b039a23cc07ec1df0025015617d800b0ce2004c2f98b250bd20b1c0ef85df0bca167c01acc3f1f52064c14f817b09e1002e17d805514b2002c1598c390d5a00d43ec400b85f6015417282c901ee076c4c885eb14b203f40058a5706ca12aa07ec2fb00aa0a9c00982e501ee07540ed899114b207740e680fd056e124c0a58493033208dc2ce81b101760a24100841c83631674054849303f625dc0d88a35145a3e34520419983fa0a820a5c3a5168608041e940fd85f60154153801305ca03dc0ed899103ba073407e814b033207ec150c377015225dc3bf8e60833317a42ef83a51686264c0fe843682970bec02a801305ca0a2c24940fd8542148a02ac0f703aa0bec07e82b318721ab40a580b5006b015427f80350b7d052e17d80fd0d5a30e40b682b301ee0b7c0ed81cd002617cc3ec814b0c3617742f38ad917e1052e0cc855f06b201bc29340fd81ee07540a580b501ee07340a5899501fa0ca416f81db05f617cc19986190f222fb41ad800b0c160dc425540fd81ee052c0ea80b501ee052c486801306520bec199812f06ea05441ad800b0a960cfc14180fc8667004c0a583e505f602a42498398865303dc0ea814b016a03dc0a5801307ca07f40ee82fb054e0ca40548e61073204bc14f89770f6e1ed42a687ae8653004c0a583e5092508160d48620829703dc0a580e91271055e1998b9c829703dc0ed8029022a0ddc00940f785f6004c2f9867105d60b8c2f285df0bd20b1c1b7805b01ee0acc570821306ae052c2c787c681ef17cc17d82eb05c617942ef85e9058e0dbc02d801300de0ca42f58671040a03dc149832d120e0d7421b81571d920d7c0d4c3750add03de10282fb05d60b8c1ef844101ee06a20b1c163095e1922220c2fb089d0f7e10285f305f60bac17185e50bbe17a4163836f00b6004c03786710a02084c1ef844106ae2fb41ad44418bd607dc1d281c7025e02f402f842b09550f7e17d8205002614041f282e30152124c1b7832908820bec33882130e8e17cc17582e30bca177c2f482c700b6004c1d281c70a9607241ad83df153a1e1a280c2fb040a113e3388542840b17cc17d82eb05c617942ef85e9058e0dbc02d801300de0b242f58671040a0a4c4838a5707d70fb426584aa840b004c22783e505f60b8c1b785f305d617942ef85e9058e016c10284930152398400b83ea888302a4249859d099e1104054849308631674218444f85f6004c1b7806d05c60bac1458bc68883005c1d486f112c23a72218ce9f200a0ea2102c3a504090dbe17d836f04350e662678b8a86df0ac415082fb05c6177c00982bd0732241c1b783a7038d0e6617d867103921f1441d87b710361144220437d993e01c401f82ea86bf322c12a433394ee3db4517431b83d21ac215ec2e3042e0b1c0fd423d8b120e620f4c467159d07064d085c28027004c17d81c10a420baa009c2fb0382004c0858fc1063601c20ebc671067d07060f48013047a0bec0eb837d0381075e15e804f002608f417d835f07320d8c0eb847e857b004c11e82fb05d6041422382fb0666004c4e88671073216242d8423d80260af44b1847b05f60ccc2c5823c857b0c8c1c9423d9e4a1f9a108c0bb046a06f20ebc1e9002614d4108810f13a2075c2344211802614d423d83930cca2ada0f4c013092a0af424b401385f6004a0ebc5e3089e013c500839683a706ac27a401383ae004c28082b101b60d7201dc4cf00761cfc74b403b8862206421987ec8027075c108801305c60bac2f282c702223b2421a837b185e2d542b7401383ae14c40098ae1056607a4327803b043101962d58cce80770acc57081cd0be60d5c11e814b058a0d5c24585be8027075c02781d30422075c298804f00ca07344ec850f086a024c2b783651d9218f401d80130c9e0d44321406588ce0b942f28991093e019476445c9846608dc05680b701762c32214c429106d169640784bd107514c60eb85a505c619c417582c7022210d42338363185e14c22d2c1d70b92125c0ee81db039a204457082b30abe3b6c0b681e9086a0d8c2df86b1010e) (ReplayFast.packedGroup 6 0x188204ec021002e002c2f9810b034a1b540e481bd066e16c4444863b040607340ed81ff05b602743a540fb986a03ea04eca5d013a04ac09981b101f63f7429c41b18c762f9c0d842038c7617cc174832b0e9506f601081c9034a0c8c23b810b007602cc1018aea834b008400581bd0392222419b85b1092a11ec193410b8042002c087810b1052125423d81c904220cdc2d888890349084601081c9021e042c24a882907260ffc3588aea837b002c0e4847b0166246c1ac904b156100860058a85007600840de81d5047a272417485df0bd208440e3899317ee2f8a11ec1d50016044423386b106c60e5c200826e846f403455f41bd807600840e4800b150a06f41018337111218ec13e821102960a9a108ccdd118a301a101c0170016186c162800f04fa07340ff8201180e0d72100c0bb05961d8a0dec017001617cc17082dd0222042423384650d620d8c0ab8337111218ec3748afd184e08441d5415786c6002c2f9861b0572309c37483ab037a08bc6008214822b04540ab40fb854e14ec07d40e190761edc7f587d480430e4c1008339002e00840ea856d04c60ba40708239040601240308b4280430ce40e4849500162a140108337047a00740ed80490f0e08dc0a5834c86bb386c60743599732325c55843398402003c0ed8a85092a08f213ec5f308d21ac42ee85eb067209f202ac05517310a1641981f50b6a20920fac833106e15d441d4149906e325c3ea403b8076125c0a4417f82fe1dba0a4c011075a10c201dc01700160524107820d040e0a1401d8c251686010c030403b83ea3f1c01d82e90d8e05640e78b208077126436481450b620cdc7e38fc1029600ec7018def1c821b8c6ae42858016005c0a4820d03ea0d6414282e9092e2702142c1f5033616c419b803f00e2125c1d6897b050a2224512881a850b0cdc0a585fb050a39fa0fac5f3001e00fc03881f5094a043c1c941f581d202ac09e88f32046125c4bd8a91080630d20c7c559031d052624b800b029207d2193ce7719b20f1c73f41f58b620eb4193414982920d5c24b814903ea293c01285c505732bf460441f5858a186c00b800b17ca0d1c544800f1ef20444374846506f6100c57e81f5037a08bc10a8013057204f44bd84aa8293002c0a483598d92126419385b082930d640df86c903922a140a5814910490d661c985f3094a08040074357892e0c8a1aac1dd154617a4173434d9bf638a2199c06f07a209ba181c3d101350a260e4893103922eac5438ac720062912142c613111109265da88c5076108062c1858c831f0a2434541158aa222442a78bad1eda290207dce791ce20ee4741403b89321b2473f4017801617cc00b818f0076045447380fb0aae04b409a80bb176107f641981c1993220920a1c14314b500ee005803b02ef07240e087b710760c743ea4143812a02ac0a140e78136145c073837c8077005c005803b058a2dac1248c61183a072407d81f7018614e41d2847b01662092061c0bb0186418201dc0170492005c14282e5021e31841718c1d0076002c19b85f3039222240bb839f06da0e942d1847b092a2f9c6138977060505de005828518c20b8c0fe818f0392222452e833709b617cc199820102ed0cfe41987c5104a2d843c343338c7608640d88367091507f60fe82b18a722fdc1584285802e09241b182c90bd6071c5a18285039e106c7f884ab02850ca64e2883a864f0cdc010814b1cfd0c0e19b81c9111228f4520877114890bee40286e7101d063e00b818f058a318405a42cb817640ca160c42f0b7d0af67c48ba085673df422e418f8016063a158c27b05710ab648c800506210a9e66d8e7b077639ca150cb3d04ad0a4e64c8292843729dc5cc8ab1173a1d4c5c7409b8436026c10b429f83920ea45d38ab9203228da149cee9169d005e00b831f022b002c08a8c61057600840e483030f8909be24284f4838320dc3be882c82ef38cc7278e091c9205dc7224035806a1bc20d8c8330f8a20dc3c38c671075005e00b81c103620734137824705c90a267148e39047e3532137c5eb05be11a20d8c1b10382002c0ea80fc848f0ddc57e42058556159c829417f903605fc3ea41c1802e0a2c171418f8392222440d883b08a230da093c45716f6411c5ce4017802e049c0e0820509e9052e0a58428824f049c52c867103b623cc0938671039a0b14630800b031e049c52c8671039a081457e836303ba11fa102c495024e06c62338a58831f03ec151821912b20eba093c18f024e002c19b802108f6392a0c7c1270929052e2a985511045049e005812708b63d846308c2f0b6207243c44127824e28840938109029606040c7805a834b39dc66c83bb1cdd06066178c1c82970dec193412788ce0bac17281cd03ba076c2f582c9139e127c2e9805b839203b200bc00b0392049c63082c5002e052c2488017824e31842f281d50bd60b142ef805b055a0b1c7b08afd030230bc1bd8017031f22143774181824e119c7b0414b8d920cdc725886b030105262748f191001049e00581c9022a296407c876f103638c43ea4115801603f60e480f78f8a1edc16081c900421e1c3e283011065039e05681fa80b717cc1be8fc701ba02b41af403b81ce049a00bc3ad092e2a141bd803a802702dc05582b88017002c17d801713b2004c61f8a970e3d004e17d801300b6)))) (q (q (q (ReplayFast.packedGroup 6 0x182c5554035839200d2059c667016502961d7820100c21ff204ec4a3037601b2045c4f504d20f5c5278232806b04f405c83f7006901b603081b28043186c00985f30bb20084009800b058a027405a808b0b2616440368b408117004c010800b058a027429c808b20ba0e9c566812d0179022e009800b058a02740108017016e02d4162800f184a054424a84ef00db04d426840218026087c010801316a20b1430d800b013a02942c9859107ae306410e8233008a00ac50083f100da2f942db8333042901b60e4806d011630d409b897b0559022e0e481631076180404540a580160b1404e802100262d4400b905d0a7202941d385bf04de08242468044814b004c00b80a5016f08242df40a5801607240108013058a027429c806d074e0e9482e800f008a3de457e81110a6e1ba41fe857b0bea08740ba838107e230d40b1808b839220ec315823701161cec485406d96f628bc5ce8f851561011600782c5021a0184479842f00d9008600982c50c3617cc01080a503aa0aac2b3825d001e3f1c02282150a5e122c29481f917e1029600582c5002600842c983d70ae2072430d809d183208cc779800f0056043447685f5014a2f942db82151f8213c425686271075029600582c5013a004c010859307ae08cc0158ef3183223b42fa8a0f043a15c40e4883b075a02940e485b5046e18a2052c1c9024d008600985f311ce004c162861b0016027429c885900422f5c0528be50ac602dc47a8c3509820b0205bc0b906f20182052c1c908f61d52030c0b704662ba2010c00b058a027400b8021092e0d1c42c80130a72002c0e4800f1ef2044401a8c3502ea109c1604035892e0eb40cd8c73027a133c0b180ab1c3e3a5474e8ded1c02376c038827100ee106436c8ce68043002c162809d0a7207243648021037e20140ee806080430b14007810d0b0608041d54013839220dc00581c90042004c44480c3006a16741d48223014a042c14440a583ba0e0c2f9856b014a277c1b983890bce176c11c85550541042e0e4888902ad030e0058013066e072444480350b3a0ea40c787e70a923a1201ac0130042002c44381c911120a240618035192e238430188d8806b07240fa40138016072401082c50256042c0bb8383014a004c1d48035174e2eac49884fd18da325a01ac1c9022a3c4c11b831d011604d44618a1e802700840ee80a5058a002c009809d006905de0e4883b001604ac08581a5039205dc14f41a580420bdc162800b1012221c4cd80b5040204d409684950e6d042e0e4883b0042042c1c2810b00420774007838911e5063e0e4882c82af39b414f410b8392042c09581771059042e01081dd001e0b140058809110e0134567809d06fe3de408584650dfe14e4057807102ad04ae00581c90fa900d61e883cb05620852010c00b004207241d48035111204ac5d18f13175904ae010800b03920ea401a8337111216740c7812b053d063e0e4821a8257150474240358042002c0e483a9006a063c10e812b175216d45cc412b8016008401a818f043a07241d4812b175616d45ce412b8016008401a818f043a0b140e483a9025606940d881c9200216d451e41b18b6a2e820d2cb95156a28ba0c7c1d5001e0b1400583d7015a0a6c1ee825502aa0672095c1c900ab2afc49f8ab8806b07241d4803517462b0c5208ffb175900d602a81c9025600d45d58ba71262269c563412b83920ea40954177a0021eda095c1c9025615040ac89850691056655f871711dd04ae55c8ba3022b28dc382892281ff003c0ed81cd152902ce0f983d6814f083c35140218016072401088890229008605981d500160084162800f014e04ac4ca83a501fd0386070883a825702cc0ea82c5014e003c0108247058a002c09580ff82b203fa053c507014d04ae05981d5001e186c2f9812b0a6614ac2cf412b80420e9c05981d5001e0b140958159843a0724142412b95d223cc154806c81c320cc41b89730f6d030e0e48abf13c623bc7aa8a528167038400b80b305b607fc010800b01fa030c29c83a5127204e40e4883b0c0207d42d28626822b07d419440fd98320f5a070c1c901c102ce00580b301f903860fa833e80db01b410a40b38016015401080e1002611dc0594055839201545178b9d20322ac2009c00b058a003c05a8151013a004c03781150a72030c20d84f2822b003c12683a5074e265427981750af5004e005800f02a2085400983d309e604d41d384d881c3002c162809d001e15dc08480e10a72042e06181cf1fe2106c07dcc3502790386010800b058a02742bb800f02120e040e49045079a0854009813d186a12b4070409d83ee1b941eb40618566209201dc60b06d1008600581770076005c0108fc7041a081c030809d02b20ba40c885df0bd201c400f88ec813b00fc087807117ee20a429c4061802e0084106820700c20ba436381cf17e50186005801700760084107820d040e2a147e3803f1f820b7403880ad015e1cc45fb8061080207a427a408b940a2a4c18e8b2e80c314e40e4851d00c2222411a866b022a063a030c31106f208ca010c017001617cc010809d03aa042c00782e9066e16c42f585e50bbe17a416382c9039209d444483930896022c03089cf038e264c21580fa8117007c0458b4711d9042e04e81d5004217cc087858d072600ac2b6808f04b6) (ReplayFast.packedGroup 6 0x3b427a84f10c5e118a076c1b3017205d45b940e7801607243c3876f0faa20dc396881a8187005c60d8012814f2d2c5a784fd16962d4c4d58b4e803b00740094099885e170203ecee30b81015600581c90faa1f1434887b6804b0e0424e80110336021c24b83ad004a03fc7474025892e0eb46f7401d8be60074010ca9f002d00760058017039217cc30b8bcb00aa1f5200bc01d002e072400e8025058a318433881dd0042186c2f98557016a3b74412856f0bc22b52012c01d004a005a03cc51508390096010801d004a3d840ea894101e5009603c81dd037e009403e408b8782021a03ec1c900420074412807d056e02a4149407d804207241d6849706460a4a03cc025039200740108941035100962f980211dba00740e4800b00f207742b7807d021e0b7c07c86170726029c012847709da131c20e820b0b7e18b41c6407d85ca177c164808a80f30074010800b05d60b8c08280788043007400b807d003a0c7c010407d803a008452c82c518c203e40e4800b021600740108a59022a008400e8671039a0b14630806d14b1016e189874c8043007400b807d003a0724005805b0042030c04c81d50409030e0e4801d001602640f0813c813303e4085402180fa008408e802b021204444e786ee80fb00840e4805b0352007462b8297092d016e03e80218042072406140218392016c010801d013209dc07681d5020e160204cc1c9004200747b080ec80b7007402d81d518c23d84163811103be039a02dc05b0043007400581dd021a00841aa856312e22b3c2e0830309bd0086086801d189603e40e481dd003a0264010847308f5043600e818103ba007425882e681cf0b1c0734107807e026a07fc7d50742218a010cf01166a2d3c5858a271695007600e8021021e03ce0e480f901fd029e0a8848e804b029c7808024814f278c55c8a53097629cc55f402594262d3c484900314bd008600e81c9004a075417482c9014e00840d440a7803a00940ea82e90592177c00780130016022e0458b6e804b00740128135024d022e09980798bbe305a012c1c9004a030a010c02106ad009600e8013004a0b14007812d039a082403c8dd50b7e0c445788fbd0e7101e6012800f03ba075c0094025803a01e40e681dd03b6050c0148025073501e600982e90bbe0b245b7401d8026072400e80f3011601e4086812b02b2041c0d4815905ba075400985f3026e058c0538311066205dc57e83af023e085405e83ed02ad05de0158177208a3eda0bbc44d0c2e30d40ab862f0369058e22681d50026199c115822d023e02f41f58afc82af30d419784cb055104ae0e4810d0352022c03c86ef06ca0472086c07901160b7400e81d50026002c0ab81370256043425c83af023e065c247412b94ca185c1e484c3186a1234822812a82af004c03ec00b00f901e60e48079018502ce059881a820f0044083883680f3022c0b18157011606ac03c4163803a022c0acc1e70ac1041e0438497075a3a8c74c408b803a075400981c905d2022c18481a918ae0a2c24b408b803a07540e482e90bd2277c15d88250f6e20b440786051475007600e81070116055e2c183868117022c08380f90392007400580130216130c64282490257021c2478fc10635022e045810705ba0b84095810d00d904ae005810705ba022c0d580f9039200740368a4f169a042a083c01d0392022c00781bf03f902963fa880f1db220ca012c1df0049022e0e4801d0016004c02d80a500fb123c26186b308aa12ac1478926803b004c56e8107025609dc26a82dd0392007400588370f0e1edc3ea87f5105a2014419876f01160a4427e84451eb601f41d7834505de0bb4685412b839204ac09ec837105a13e4412412b8392002c0ee800f0115041e0e4810701f2002c00984670256042e08587d4825704540e941278392002c045411588ce2992085c7870fea1dbc426881a80ab015441b4107802617cc0838b6281332ea45968ed916e1025e0078139127100768438b5f1e6e025c04c8215015a00740fd4107896226ca07fd04d100903f627c82bc81f72b0c5588159157103de4948f891235030e40d80b78fea203c059cea5106502963ea881b0ede014477d408b8f8a1e1c3db87d5200620ca02ac74d00a31f1418a87b6808b0da4028403b94e2041a010c10f06ee0a2c49c82e880270084009812b039200ec0ea85670f8a2b443db403b8392008400580f6806b07243e240218042004c30d894e80430b1400980350042077423a4021806a0084162861b0be60114087803b01fd01160098035016a17cc01082c50c36002c0458ad508ee01140f6842b09d9011600980350be6186c05a800b002e00840458ad508ee11ec2df8da507a613b43908427085d00d6010800b006a0b140f680bb01720804212842b01fa009c07d810c806b004c01a905d00420b14005804500aa12341374055839220ec02a882d127e28f42758f70811707245ca8b8f145e2e7444c8ab0808b005c0098045016e003a022c03500420b14009801700160b8413b83af0402011201ac021058a004c00b800b1b4a00d40ee85630d3a029201ac0170026369401a80b700262f5c01082c50c36002c052810d01660854151860b01160f5c0dd8462806b005c00980b7002e002c0098da500420b14052810d0166085415183d7037600ac013801d006a)) (q (ReplayFast.packedGroup 6 0x3812047cccf00bb04141614025801603ac07640038096023c0578003015a00946ee8b031c0e01746678105021a2d5a050c40d1c19023e001811d1c1d009602e8ccf006200947088003020a383c27182270c9a19547d9868f023a041470780bf0156196404084391afe10340834087811e35fa02ec05d0ff2382a02ec0d51a52000c707811d1c1e036c6ee80d51a52009470880ab03ca1afc7d986591afe11bc29f8db4804b02846948e0f0006047401280dd1c0e02846948e0f00ba382c2078105017e021c6f88ad70cc21a3c051843a810f00941e880dd1c0e01747058003020a383c08580870a3238542d785c10fc9042e707840f020a02fc4bd872709b6126c21c86bf0d6e17fc0854025814234a4707805d1c16103c00180af015a333c0848ddd1606381c01283f90006028469481191c1d04266948ccf0062383c2078105017e043c32d86b90d82042421c811d87f204661fd811599c23832084ce0f09b63b8424d810907f6042e2538e0c821302fc0558659010217fc08440a1820a035406b8ccf1bba0b0c707800300ba382c06b8ddd01b2381c2078105017e02bc32586530caa1a5c353868f021610fc26d8e150dae382405086230c62385c28f84128217036470380a31c1d032e1898343019e0d6c391404b809634a202eccdd000500960828e0f017e38542e685af1911000e0018e0f1c2613846ee80db01be0862001ce130006382c0258d29004a377406d805d0216383202ec0db199e00c47078411020a2efc05783f91ba5009603980591c1e104408280bf02c201740128f9d021e333c06e80a31c0d017602e8e0f0822032c66780dd1c0e09941308e091c0a045435f86b71f660464706836107f60f84238849b1b6a0c342d9411982322b5c6f881ad061a062208cc3f9117d032e02e8e0f0822041405f810f0d8210e41fc83fb117e383202ece0f0822041405f8e170196381c06e8ccf00ba38341fd8439021e1b0202ece170196381c06e8ccf01be377402c81051c1e017408e81190af104760658e0701be37740b080dd199e383c2088105017e02bc2bf810f0d821b2c21c84bf07f2126c1f7410f820a043a02ecddd00e6383c08280150c960172065c07300b2383c2088105017e099c06986bd0d42059406140a38b5e3852025c0d901aa0862001ce130006032c706836b009634a406c8e0704ce385c20287188097384c7078411020a012c32d8661123e1a3c08a8e0701ba0172025ce130006032c706836b0146333c06e80db1c0e377413382611c2e381438c83f915ae19646f88d7f01d206b402541198d82043e48f85cc8147032c70680a31c1e104408280bf18a2314c087864b0caa06843478439087e0fe4269849b097e15fc58c8e1709522f9a087c1050b99032e7078411020a01bc360891f0196381c06c80dd00ba34a2065c105019634a42e687f9199d032e08280d50196333a037c1051c1e02fc21c83fb1a5203640878e068007383c7098411020a01bc69480d501b2035c703810f199e37747078105017e014c36086bd123e00540018066822b04140878e0e80df384c057806f1b6a11b4088cc071c2101be7078e130822041405f80af015a01bc6ee80db14c6333c703803100ce1954347810f97263852085cccf0062383c2088105165501be0398e0f1c26104408280ad021600540298001199e0374703806f1c1a0084086c23b048608fc6f88c191c0901be0298ccf00de19aa085c1051c1e02fc32586bd08720fec706866b079a190466741059c1e02bc1da81051c220edc5548e0a821335fc083c08f1c1904160578c071c1e382c1dc8e14818731cc6da408f828a03a40db405d8b9a333a015c5ef0ad626b200fc01f18ca03a40ec8446804f072455f8a3d062a2a0200fc027005600a400f805c804f07640618027011e17bc12d85848187023c2b58409071e04141f480c31da2293454141058ad617bc75d871081ff0c4c39940fd87e6188207dce670a1a374207bc1c90d2503ce3e2883b140e1f52076c467023101ae035800b0f29039e03a8bcc8187078c0e8802c814f002c17e409f8706062a04ec78704421f1204bcb170f0d01b659c883680d726e42a089ae80c3072c016405b994601aa02ac4cb0b323e42023c5f1089a122426640458c2e2f9200cc66f0031009606886b48043031c3eb401d81ba097200bc98f101d004e0238252801f0cb44da400b80aa005c09a85f300aa186c00580130c120b140078017049a04140878044802f004c00780170016182400e82770b06015409c804d0059007602a82c50016027c0848240802f0154007800b00260be40d9400f8016004c3048055058a186c2f9800f039a007400b8131167d007602a800f03b60734005855d0a0a025a00bc5f300aa186c00580130c120b1400781d5039a018475985ed09ee07240ee81bf0a262092008cf891065002e00b801d0be6233400e8017001615b4240400b803a002c06181c9002e0ffc412400b801617cc01080128017039c00885610186004400581c90026007400781bf004a2ac455c8c6315850096007883700b6376410e8c19050218e425684c3014e326c4074011801600440e480170026030c0124011818601b40e681df0022072441b81c9001603ec07e80f7171e269c5ca406d802600740078115001e004c162861b013a128c036822f0356) (ReplayFast.packedGroup 6 0x384470783c5008235fc019806708da36d40b886550d1e137420883d300463852018c0411afe01e470780411afe00dc0188e1100d20d94037805b199e2f4c2e683f90c9a1c0c081845900ca085c02783d3072901960208d7f006e383c0188e1100d201bc02d8ccf0c7e2f4a02dc06900ea01941fc8e0b00623844034836508d6016a032ce0f1c16103c0188e1100d201bc06380411afe00dc040865b0cc219cc3478065020501be1db81251c1501a60188e111c1e031c0208d7f006e38341fd80810cb619cc081806f008235fc01b8e0f1c2238341fd80c701021984347840d00cb11e421c40319c1e031c0208d7f006e018c66780311c1a1ca4648403180c6333c02e8e0b00ca00c400ccddd00d2006202dc9011c2500c6707805b0062384c26d80e280f303940614075879a19aa00cce1308e20062031c001000501761e5866a80b701046bf814709c200c2026c4710185010e02180828047000421f8b930b52381c0118e1680830104705807900b901060268001011e383c02d8d2901d201041fc83fb00c5010603c8e11078a173432a868f018201d402084db087210442068e131bd2383202dc0791c22383c0508ccf019a0f1402d8084814301340008082810b01d47078001033a01e4708804109b603341e2808680ff0ed41e68ccf019a01fa03cc079010a0284026846706c620a449685690a590216233800100ea067478e8c531512045a03cc001008201d40428ccf09b6382c0508e0f00ca103c066846701460fe421c80790d81028e06680750082136c0008c05125a34a41b285cd1c1a19541fd8cc08143010424680750ac102164fb848d0ac101d60428074811f020c667408787f210140508438810b01040a284db010a333c0a88ddd1c1e021c018c0c10b9a00c43288e130c8a2632043c4f509e2337403240858002000c70880851bba3f041e68e0b02d6012a042c0410002000c3c94083879a01c2031d0451c1901060318e11008202a203fc3f9080a38342068bb28063034401885cd0c9a3ecc0408c9107f20452017c001005e099470b8aef1c1101e64688cce80eb055469440638926010670784671c22010403787dd00c6382c1b18e0f08ce384402084dd173e384a037c3c31c29018e233805d80ba3842020c4671c22383c0008063079a01041d3806f09c613746ee8e1302de067c0808609120d01be0e4881a8083384420e80790172384c29f804080c7119c7088e0b00bb11bc2358db51faa384a025c46f1b6901062368db4807f0ef470a403988d6382a012c1531bb900660948db4800f2c9c709400387a2010c28b820b07e9000602580071c2600646ee8e0f09c2104408280bf00e6009421c86bf0d7a1b0c7d98645000606140408001007200c400a8df1199e082c703828d0109000e01f8d7f000602ac0a281b2807f383c0038e13003237742708411020a02fc01b8147004a218404040258006383c05783f907f60fbc7064019815e02ac0568af901be34a47038019004a196c05580ad015e2be469480db199e00c40018e0f017e05040418e0d07f20fba012c0ab015a02bc57c8d2901b6043c6674003893600fc0a28e0f000e384c2088003015603d4185813b1c120c3c0b38e05004a34a406a80d901ae333c7038ddd0c1e13841a186450a890096001803f028a03d4055813b061e381403a830b1c1209ac0038e1302ce010466780db1bba051c0128d7e8083383c0038e13082204140188c40807f00fc69480411bba037c70380db199e041400c86ce8083000c0208e09024636d40038e13015e11c423681111c1501060038e1302c2383c27080bf0306001c70981611c1e138420881050cfa1a140d0868f097e15e431186250b4e2fdc70b403f98e6383c0038e1301ae377427080d5017e36d414c8681123e023a012c03f0599001e00180a31bba018c0828e0f017e017466780dd01aa010c7038d2900e6001c7088cdd07a2382c02c840f008201bc0128d7f006e006403f865701961a847048267062e385a037c0a31bba0174667804301aa34a40038e1100820f4408287608083000c0558145028e35fc5f984670235001e02e8ccf01aa34a406e8e070006028c6ee8063020a383c05f80ab09c601040a280871c1a0064530840d00420bfc1878001000e02c4702404180ba333c06a8d290006028c6ee80631c1e299c342868f00de01041b183651c1638341fd81e480df383c0518ddd0006018c533867f1f66138c02e8ccf01aa34a406e8e07017e29ec040810707f60d94706406382be057470481231b69010606a8d290006177c2f58c5118a600e401b8df11afe03ac020405d8146377470780ab00c603c46da815d00ba3844271808f0ca21954322868f1bfa01bc7068087024234a2043c147010d01be707840d00dd01760518ddd01e236d40ae806300a6000c70780bf19ba382c207810901b2381c02e891f0dda38140dc80cf00ee383407a800c819f000c03180a31bba3374705810901b2381c02980f11b6a0574707840f017e017448f86ed1c0a033c13f8e08819f018c0518ddd19ba382c08480d91c0e383c2078053019e192c04740f1800603c47e840a3815e02b45818e0701562be469480db199e383c08e80a2820f000c056823b048608fc6f88e05035e013c50b8230814704145ab8019800617a42ef85eb015a314411d823f0032))) (q (q (ReplayFast.packedGroup 6 0x249c1a78351003600cc76b852680670f44293400f801e13d2017c02f043e2bd44198af500160e14018c097038100be57a8837091a206c1c28825005e00c425684b3186a20ec1ea88331e8215c42b98f91105900c60178af5070a123423b803110361394036834b01f2002c00a809705b100c657a848d103620dc23b80311ea21fd2018caf50be22a7c070402f95ea203c57a848d1f5e206a016c7b700163c6c00a40238046158c01684f10982131404c4017802e20ca011c023005a13c2015c92f0f89008e2b185c1056a16e4011802b09921ce2015c5630b7210ac2f78fdd02f603f2011c02d0046123c48284f10ac60efa011c09f005e283c2b18031004600ac1c78090806300bc01684f10ac6283c20484231fa500be01684f10ac617bc75d807d07cd00b62b185c1005a08241058ac512e900b61ce802d06a6029a016c897141e158c28d8503005a0bd42768669013500b62b1839d159605f42f7802d1f2e0724079402d8ac6146c2ed8634804b1fd4392876e8047036454740058aca001430c84a70c4217cc03d40058aca102409a80050aca3e3c29e40058aca008c09b82ab004a097412b8089000a16f2012c0250aca18643108023005a0944204402d8556175c2b282590622022457785ba804b129c011c023027212ac2298f59011a0182011c00b00f5003e0ca818d001e0a5405e40198d26304200ac1c90f39004e55d8a82801b20d40354007898618cc14386368003000458284868007000c6ee801307f2383c0038e0d07f6003469440138002333c00a83b5008235fc0198e0f019a019c32a868f000e38342068e15002638440018ddd087210ec26e8e1302de0062009c0150796004a00ac01306c60eac472849d000637740948013084e384c707840b0a3a36d400a81650002333c0668e1700a6001c7068077008235fc7028f6701ce09b448f8fbb1f9a270c34686b7083e161c25e843307c5005600984271c2636d40b28001199e033470b8053000e383403b8015123e19e41908e08802b000466780cd008235fc019833a8003004c00080428027000c6ee81291c16000c6ee80011b6a11c42378e131c220bc40a28025006234a2006c0490859000e009805b1a52000400183f9009202540068363072e221c24e400380b634a4006800300a6008a001c0031c1e138406880071c1a105c0b08077006e00547e68a7f087a19f47d58145030e004c02d8d290092383c0038003095a0d8c0168db508da00bc7088e17180e16b405c8e07068a2fac12780fe805b000402d8d290092024411d80ef20162ff40168b3b05fe0c340d182251c0900de00680131776385c13380371c0d004e0098e0a805f00340178002806f016c694804918a2314c1368e051966101c310402f88e22eec705400d8026382c1da805b1a52000c70784e102c201046bf8001079a333c006807f028a3012011cfc7199d004e0268002801b00cc11389211bf9000e0038e0d0006103470740038006384400683b51c262ebc01c400d805e385c0068e0902be384c0038e0d00ee01046bf80010026333c01980c9004600fa009ce13005e385c000800d1c12004c01b803d0047008c13540379c26016401b8e0a807b384c0178e1708560034704815f000638440038e0d00ee000434a86a700b634a401e804b028a024411d8175017a09ec1ed8e068097057c0038e0d00ee1a8433e8a671c1d00be017805b1a5100fe029804a807300fc705402f8006384c01c802f1c1d00e60068e0904e6057c0038e0d00ee01046bf8039199e014c01980c900973cc41134039801a382413980031c22384c01b8e0b00b2383c0af80071c1a01dc00080d109c60b3c53f868f028a021c6024037879a2eba009c0d11c1d00360018e111c26001c70680411afe0004707805b01a2138c6948aef1c2e00346678033078a089c528864b0caa16b40248c490d1e381c04380951966004c11d8e051be2069c0bc400d8006384470780011c26016c6948aef1c2e00bc271800d1c16001c70683611c2a16a463b8f930d82191a006c00115de385c0bd8427001a02f412f82791c0e034c2d686c50d1a161c1b183cd178100be70883b5076e2ebc705400d800e000437c817b15fe3d9a001ce130002003466e8e0b0006120c667400d808235fc7098063199e00cc06480670caa1a3c325891f19ba382c707805b1a5201246398db502ba05d40038e0d082a0d847ab83a300b201dc00086a104be00bc05e8e070856385c073857d1c0a003421d402382ea001200cc0010b5e16a47038b1b1c2d00361fc8cb2800f001c0208d7f001a34a402e8e0b0062051c00c400d86ca01046bf8001080a012404981450046333c0198037076a383c06680670c9a1c0c006839b08b201e4081400d800210147158373001a01240008405012604cc4414037809200042028e2b06ca314c1ca89bb0a49008e0008003000f38440038e13004636d42378b271c15008e00383b31c25001e0038d291c220f540118405006e0fc2011c36b0071001e0208d7f000e013c6ee400787aa01940118e131c22001c7058031028a1bac025400787aa0194011800680cb01a47088031028a01946da846d000d01a67058e110062051402580658dd613b4762405b808235fc027c1470061008e66780c10046383201bce0d084200e2011ce11004619ac01c4023999e) (ReplayFast.packedGroup 6 0x4401287870fea1dbc00580151846053440280f9089a2d242738002802700143ea8833001600540098a6d025e04d401a8a470f0e0a7434c8f8680270294008c007000a1f54005801500222a843c3801b104a0ffc009401b800a1f5400885ef0ad23aec407838b100a22dc3734011801600540088f1b0f6d004600580150d260e2c4128011006a3d143c3813f18790046419800b0d260e2c41284fb070217c41e788d7012e00a428840078016004400a4005800a203c4198007104a13ec005801508921d043db40078036001c41b800b002a0d04011881b00561fd400f876f03360e2c4028117070612643648d6c805700144078007106e008c059401b800a1e1c01587f5002e006c833876e8037006c4198007106e002c05a8023006100b604b8c988037001401580171066001c41b800b002a00d404e801b125e337c41281bf141e20b2015c8330f0e001c41b800b002a159401588250bde3e5c01a82bf00a20c02015c833000e20dc27d801b07fe1b7a00dc78700160054009cf450069001e419800b002a004c412802b00361e1c04b8291000e2a9c3b783ff006900ae00988250b4e20cc002880f0fea005c7a0857103ea15cc4168a8b1f21006e016800b106615b400988250b4e006c34985f1070200a41528edd1075006e00580430029004e0058013005600cc00d800b002a004c015883300660b542e382bb0b9615ac2f78edd107623046358c5e8067007c1c586928057004c4198005002e3ddc02040139066004c01a809d1d521eda009c7870522169c0058015068200ac3fa803302920914189821d00260b4a019c569106606fc7fe8383105a000c2b98549130900ae3c38833000a203c1ec866302fa1c743f38385064a0bea009c2bb062100460df803e800b00f441d8011000a00ac4028013006a002c00a804713f21dba002c011000a0e2c412402b800202a2009c005104a20cc00984d70f0d004e0058a47002900160028011807a20ec000800b00720052002c03d1076000400580150026001401a82bf1de20d2a002c0050a160e0401480108027142c00580150066011c01a802b037e004c04b4047807a20ec000800b002a02d4021c84b0f6d00ce005803d107600041a080a7006500f601e883710662ad43db4041910e20b201ec03d006a00143fa80410046206c0218787008e18543b74047804602d2021c6ab008300f401a8619001600540208787026a1dbc23084b510090106412800b002a070c01fc6870f6d00f618c800b1ed20052019c117033605fc019403b90661fd440785a50cb900e640d819905a2206c00c80b7089a315c5dc80f901d2044c01bc135003500767e3801d00e100ce3498d6a8053052c001402797f22ee4816846880430874183401b802a0c1401a4019805e125a006c3850315002631384ad1706156a003c1c30522092c16c81470cc5000630c84c3000e00042f88cab186900060e4800d00160004349801b0986001c25580270016186417e8bfb1955000600480070baa0f3c0008609003608a2004c019000e0fe400680270016000425b859b0986299414a84db004204dc05e848f15f2036c34984951b3a32fc6cd83b500122cc2010c443001a002c00d80070986000453284771f2a18647ff80210d2600cc0148e8d121100ce22f8988805300a416b81c31d1a2d12014ce8d14bd008643c887f1162219445688a5109e0a440e18aa68033002c00d82fc800f00a40008295096e166c26181f102e602f4003801b001a072463886090c32011c013800b14ca136c2478af901b61a4c17e8019092a366465f8d871b1a366c1da8009047e0082014c001098607c4304800d003605cc0f781c90c32011c2448309004e002c455869314922fea013c0e9001603b4532400d867a0002003c0df091d0006247800102a2000400580e90f15000e0e487e68003006c00081c90986002c416800702da009c319800d0bba12ac03d8b19066a0a0c17e8b050005009e003816d0016006c0008595050e1ce457d80db029d0036005801b098618cc2ee84ab163231cc17e80fa800f002c00084c30c6e18e401b85dd0b2a165c2558af700f6249c0148deb07e100060038001001a130c31b85dd09562c6402084c30c7218dc2ee84ab084a2d7412f801b02d2072402f8c7307aa15c4005849b032e00f417e8135007239341798033004d00e60018057018a188c26d80391b92343c6e2841100e6059c366403988e22ca43d980339e8228ba006c001098618dc2ee8c7309562c6400580070036064406d82fd0116321407b89808003010400080ad01b600e2000c16d003600041438033066900060b68007008200fc14183310036002c17e82190986002c00d82fd0c66177463984ab1632084c00088e3037e20b4006892f007500fe261801b007e02f2020c01b01be00dc650816d006500de06f84c30c6e18e42ee827b095610945ae40078046006c2618037095605a42ee81ef000e18cc09a85a0807b054c23e4037898600dc00d803f12b600f201fc0bb0d6604d45c0403d8036130c01b800b05fa13b40e48c731632125401e8135170202ec3a7403d8d26260201cc00b0036053a01bc4251836374a019c135032d006e2618619038a006c2478193031a1e845f586370ba2249c0148cab07e1006e2478055017202ec26181c503262fac21284ed0c72)) (q (ReplayFast.packedGroup 3 0x1e1c49782af037e00841ee400f906620dc007883b000224ac40d400f80120e2c00580090be22a7c412800f002a1e1c4198745070200a2007cbcf001300040d44007800a056c3ea4001800e1e1c0088001002e004c3b790670fe9001e0088001002e203c3fa8013000e00143ea88330012006c41284fb003a159c41b801f005e00ec007882d0ae63c1a00fc71d0005007609f8be4803715ac1c283c91106197c1c8801c8013004c3b7800b002a201474587b68003002c00088370046002410f80968013000441b802303f90006000883b0c32004c3b7800b002a20cc2ba801b0792209427d845108c20024402401b8026) (q (ReplayFast.packedGroup 2 0x3400183d5186a006462b802701f200da001c001103600143fa80030d5e20da001c003104a20cc0058007005900360008a9b1035000e000881b000a0024006800303d602da006c563008a0032001c76f0f0e00143fa80090002206c1c2895500050016419800b002a002400287d5001e235c01a82bf148e) (ReplayFast.packedGroup 0 0x724000800b0012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29649 : (runProg 6 (evenMask 217) (s29649,get4 s29649 0) p29649).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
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
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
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
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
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
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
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
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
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
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4253 := (m.poolC true [25, 26] [2] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4565 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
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
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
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
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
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
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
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
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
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
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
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
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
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
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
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
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h12 h28 h30 h43 h46 h54 h58 h61 h64 h76 h77 h84 h91 h94 h98 h104 h107 h110 h116 h117 h124 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u13 := (R u77 Z599 77)
  have u20 := (R u84 Z970 84)
  have u34 := (R u98 Z1712 98)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u214 := (R u190 Z3878 190)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3882 u208 208)
  have u69 := (R u77 (R u71 (R u65 Z231 65) 71) 77)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s29649 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R (R Z4864 u12 12) u76 76) u117 117),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u84 Z999 84),(R Z5459 u91 91),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R (R (R (R Z1950 u34 34) u46 46) u54 54) u166 166),Z6144,(R (R (R (R Z1950 u34 34) u46 46) u54 54) u166 166),(R (R (R (R Z1950 u34 34) u46 46) u54 54) u166 166)⟩,⟨(R u57 (R u43 Z3030 43) 57),Z7561,(R u57 (R u43 Z3030 43) 57),(R u57 (R u43 Z3030 43) 57)⟩⟩,⟨⟨Z269,Z4990,Z269,Z269⟩,⟨(R u71 Z1171 71),(R (R Z5582 u117 117) u124 124),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u43 Z2248 43),(R Z6528 u116 116),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z3471,Z7793,Z3471,Z3471⟩⟩,⟨⟨(R Z461 u12 12),Z5270,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),Z5709,(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨(R u121 Z2541 121),Z6897,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z4215⟩,⟨⟨(R Z779 u12 12),Z5376,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u98 Z1749 98),(R Z5845 u124 124),(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨Z2836,Z7100,Z2836,Z2836⟩,(R (R Z4777 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R (R Z4890 u12 12) u76 76) u117 117),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1032,(R Z5487 u91 91),Z1032,Z1032⟩,⟨(R u71 Z2016 71),Z6232,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128),Z7636,(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128)⟩⟩,⟨⟨(R u7 Z310 7),Z5042,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u84 Z1213 84),Z5616,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R (R (R (R Z2319 u13 13) u46 46) u61 61) u173 173),(R Z6636 u104 104),(R (R (R (R Z2319 u13 13) u46 46) u61 61) u173 173),(R (R (R (R Z2319 u13 13) u46 46) u61 61) u173 173)⟩,⟨Z3546,(R Z7852 u116 116),Z3546,Z3546⟩⟩,⟨⟨(R Z514 u12 12),Z5304,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1563,(R Z5741 u124 124),Z1563,Z1563⟩,⟨Z2620,(R Z6954 u104 104),Z2620,Z2620⟩,Z4422⟩,⟨⟨(R Z810 u76 76),Z5403,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R u43 Z1773 43),(R (R Z5864 u117 117) u124 124),(R u43 Z1773 43),(R u43 Z1773 43)⟩,⟨(R Z2874 u117 117),(R Z7156 u116 116),(R Z2874 u117 117),(R Z2874 u117 117)⟩,(R (R (R Z4799 u12 12) u76 76) u91 91)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4924,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1082,(R (R Z5506 u91 91) u124 124),Z1082,Z1082⟩,⟨Z2056,Z6368,Z2056,Z2056⟩,⟨Z3322,(R Z7728 u116 116),Z3322,Z3322⟩⟩,⟨⟨(R u7 Z335 7),Z5203,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u57 Z1248 57),(R Z5649 u117 117),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2429,Z6741,Z2429,Z2429⟩,Z3691⟩,⟨⟨(R u77 (R Z650 u69 69) 77),(R (R Z5323 u91 91) u117 117),(R u77 (R Z650 u69 69) 77),(R u77 (R Z650 u69 69) 77)⟩,⟨Z1606,Z5773,Z1606,Z1606⟩,⟨Z2667,Z6988,Z2667,Z2667⟩,Z4558⟩,⟨⟨Z869,(R Z5420 u91 91),Z869,Z869⟩,⟨Z1828,Z5996,Z1828,Z1828⟩,⟨(R (R (R Z2930 u104 104) u116 116) u128 128),(R Z7246 u116 116),(R (R (R Z2930 u104 104) u116 116) u128 128),(R (R (R Z2930 u104 104) u116 116) u128 128)⟩,(R (R (R Z4822 u12 12) u76 76) u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4947,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u7 Z1132 7),Z5550,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R (R (R Z2161 u34 34) u46 46) u58 58) u170 170),Z6448,(R (R (R (R Z2161 u34 34) u46 46) u58 58) u170 170),(R (R (R (R Z2161 u34 34) u46 46) u58 58) u170 170)⟩,⟨Z3380,(R (R Z7764 u28 28) u116 116),Z3380,Z3380⟩⟩,⟨⟨(R Z386 u104 104),(R Z5233 u124 124),(R Z386 u104 104),(R Z386 u104 104)⟩,⟨Z1328,(R Z5691 u124 124),Z1328,Z1328⟩,⟨Z2463,(R Z6867 u116 116),Z2463,Z2463⟩,Z3825⟩,⟨⟨(R u7 Z714 7),Z5355,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u1 Z1672 1),(R Z5821 u124 124),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R (R Z2744 u54 54) u61 61) u181 181),Z7039,(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z2744 u54 54) u61 61) u181 181)⟩,(R (R Z4739 u12 12) u76 76)⟩,⟨⟨Z908,(R (R Z5439 u91 91) u117 117),Z908,Z908⟩,⟨Z1893,Z6056,Z1893,Z1893⟩,⟨(R u121 Z2958 121),(R Z7449 u28 28),(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R (R Z4844 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4876 u12 12) u76 76),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u84 Z1007 84),(R Z5466 u91 91),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R (R Z1974 u104 104) u110 110),Z6176,(R (R Z1974 u104 104) u110 110),(R (R Z1974 u104 104) u110 110)⟩,⟨(R u121 Z3055 121),(R Z7588 u28 28),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z289,Z5007,Z289,Z289⟩,⟨Z1177,Z5591,Z1177,Z1177⟩,⟨Z2256,(R Z6548 u28 28),Z2256,Z2256⟩,⟨Z3498,(R Z7823 u104 104),Z3498,Z3498⟩⟩,⟨⟨Z476,(R Z5275 u124 124),Z476,Z476⟩,⟨Z1484,Z5714,Z1484,Z1484⟩,⟨(R Z2556 u117 117),Z6903,(R Z2556 u117 117),(R Z2556 u117 117)⟩,(R Z4253 u91 91)⟩,⟨⟨(R Z784 u12 12),(R Z5380 u124 124),(R Z784 u12 12),(R Z784 u12 12)⟩,⟨(R u98 Z1754 98),(R Z5852 u124 124),(R u98 Z1754 98),(R u98 Z1754 98)⟩,⟨Z2849,Z7112,Z2849,Z2849⟩,(R (R Z4783 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z4894 u12 12) u76 76) u117 117),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1049,(R Z5494 u91 91),Z1049,Z1049⟩,⟨(R u71 Z2022 71),Z6308,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R (R Z3233 u61 61) u64 64) u191 191),(R Z7658 u116 116),(R (R (R Z3233 u61 61) u64 64) u191 191),(R (R (R Z3233 u61 61) u64 64) u191 191)⟩⟩,⟨⟨(R u71 Z319 71),(R Z5047 u117 117),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u84 Z1220 84),Z5631,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u77 Z2339 77),(R Z6656 u104 104),(R u77 Z2339 77),(R u77 Z2339 77)⟩,Z3551⟩,⟨⟨(R (R (R Z544 u76 76) u91 91) u107 107),(R (R Z5308 u117 117) u124 124),(R (R (R Z544 u76 76) u91 91) u107 107),(R (R (R Z544 u76 76) u91 91) u107 107)⟩,⟨Z1582,(R (R Z5748 u117 117) u124 124),Z1582,Z1582⟩,⟨Z2652,(R Z6961 u28 28),Z2652,Z2652⟩,Z4467⟩,⟨⟨(R u1 Z823 1),Z5407,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1803,(R (R Z5869 u117 117) u124 124),Z1803,Z1803⟩,⟨Z2884,Z7204,Z2884,Z2884⟩,(R (R (R Z4803 u12 12) u76 76) u91 91)⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z4931,(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),Z5513,(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨(R u57 (R u43 Z2095 43) 57),(R Z6396 u116 116),(R u57 (R u43 Z2095 43) 57),(R u57 (R u43 Z2095 43) 57)⟩,⟨Z3328,(R (R Z7736 u28 28) u104 104),Z3328,Z3328⟩⟩,⟨⟨(R u7 Z339 7),(R Z5209 u91 91),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u121 Z1271 121),Z5653,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2437,Z6758,Z2437,Z2437⟩,Z3750⟩,⟨⟨(R (R (R (R Z675 u13 13) u30 30) u46 46) u142 142),Z5328,(R (R (R (R Z675 u13 13) u30 30) u46 46) u142 142),(R (R (R (R Z675 u13 13) u30 30) u46 46) u142 142)⟩,⟨(R (R (R Z1630 u30 30) u64 64) u160 160),(R Z5779 u117 117),(R (R (R Z1630 u30 30) u64 64) u160 160),(R (R (R Z1630 u30 30) u64 64) u160 160)⟩,⟨Z2672,(R (R Z6996 u28 28) u104 104),Z2672,Z2672⟩,(R Z4574 u117 117)⟩,⟨⟨(R Z887 u20 20),(R Z5425 u91 91),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1838,(R Z6012 u104 104),Z1838,Z1838⟩,⟨(R u57 Z2945 57),(R (R Z7252 u28 28) u104 104),(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R (R Z4826 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4954 u91 91),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u7 Z1141 7),Z5566,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2185 u110 110),Z6468,(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨Z3386,(R (R Z7768 u28 28) u116 116),Z3386,Z3386⟩⟩,⟨⟨(R u77 (R u65 Z418 65) 77),Z5240,(R u77 (R u65 Z418 65) 77),(R u77 (R u65 Z418 65) 77)⟩,⟨(R Z1339 u94 94),Z5695,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R (R (R Z2480 u46 46) u64 64) u176 176),(R Z6879 u116 116),(R (R (R Z2480 u46 46) u64 64) u176 176),(R (R (R Z2480 u46 46) u64 64) u176 176)⟩,(R (R Z3895 u12 12) u76 76)⟩,⟨⟨(R u77 (R u71 Z733 71) 77),Z5360,(R u77 (R u71 Z733 71) 77),(R u77 (R u71 Z733 71) 77)⟩,⟨(R u98 (R u65 Z1695 65) 98),Z5827,(R u98 (R u65 Z1695 65) 98),(R u98 (R u65 Z1695 65) 98)⟩,⟨(R u126 Z2815 126),Z7052,(R u126 Z2815 126),(R u126 Z2815 126)⟩,(R (R Z4745 u12 12) u76 76)⟩,⟨⟨Z917,(R Z5444 u91 91),Z917,Z917⟩,⟨Z1899,Z6080,Z1899,Z1899⟩,⟨(R u121 Z2962 121),(R Z7469 u104 104),(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R (R Z4848 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4882 u12 12) u76 76),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u84 Z1017 84),(R Z5470 u91 91),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u7 Z1986 7),Z6192,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R Z7593 u28 28),(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R Z294 u69 69),Z5016,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1197,(R Z5604 u117 117),Z1197,Z1197⟩,⟨(R (R Z2290 u76 76) u107 107),(R Z6568 u28 28),(R (R Z2290 u76 76) u107 107),(R (R Z2290 u76 76) u107 107)⟩,⟨Z3505,(R Z7830 u116 116),Z3505,Z3505⟩⟩,⟨⟨Z486,Z5292,Z486,Z486⟩,⟨(R Z1495 u94 94),Z5732,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R (R (R Z2582 u54 54) u58 58) u178 178),(R Z6912 u104 104),(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R (R Z2582 u54 54) u58 58) u178 178)⟩,(R Z4319 u91 91)⟩,⟨⟨Z799,(R Z5395 u124 124),Z799,Z799⟩,⟨(R u98 Z1758 98),Z5856,(R u98 Z1758 98),(R u98 Z1758 98)⟩,⟨Z2857,(R Z7123 u104 104),Z2857,Z2857⟩,(R (R Z4791 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z4898 u12 12) u76 76) u117 117),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1070 u69 69),(R Z5498 u91 91),(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨Z2041,Z6328,Z2041,Z2041⟩,⟨Z3257,(R Z7671 u116 116),Z3257,Z3257⟩⟩,⟨⟨(R u71 Z327 71),(R Z5054 u124 124),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u84 Z1225 84),(R Z5641 u124 124),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2404,(R Z6680 u104 104),Z2404,Z2404⟩,Z3645⟩,⟨⟨(R u77 Z631 77),(R Z5312 u124 124),(R u77 Z631 77),(R u77 Z631 77)⟩,⟨Z1594,Z5761,Z1594,Z1594⟩,⟨Z2658,Z6970,Z2658,Z2658⟩,Z4486⟩,⟨⟨(R u65 Z847 65),Z5411,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1816 u107 107),Z5960,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R (R (R Z2900 u54 54) u64 64) u184 184),Z7214,(R (R (R Z2900 u54 54) u64 64) u184 184),(R (R (R Z2900 u54 54) u64 64) u184 184)⟩,(R (R (R Z4808 u12 12) u76 76) u91 91)⟩⟩,⟨⟨⟨Z88,Z4936,Z88,Z88⟩,⟨Z1108,(R Z5517 u117 117),Z1108,Z1108⟩,⟨(R u121 Z2119 121),(R Z6410 u28 28),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3355,(R (R Z7749 u28 28) u104 104),Z3355,Z3355⟩⟩,⟨⟨(R u7 Z343 7),(R Z5214 u91 91),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1288,(R Z5668 u117 117),Z1288,Z1288⟩,⟨(R Z2449 u107 107),(R Z6841 u28 28),(R Z2449 u107 107),(R Z2449 u107 107)⟩,Z3793⟩,⟨⟨(R u77 Z679 77),Z5342,(R u77 Z679 77),(R u77 Z679 77)⟩,⟨Z1640,(R Z5785 u117 117),Z1640,Z1640⟩,⟨Z2680,(R Z7020 u116 116),Z2680,Z2680⟩,(R Z4642 u124 124)⟩,⟨⟨Z897,(R Z5430 u91 91),Z897,Z897⟩,⟨(R u98 Z1859 98),(R Z6024 u116 116),(R u98 Z1859 98),(R u98 Z1859 98)⟩,⟨(R u121 Z2949 121),(R Z7256 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R (R (R Z4834 u12 12) u76 76) u117 117)⟩⟩,⟨⟨⟨(R Z189 u76 76),(R (R Z4962 u91 91) u117 117),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u7 Z1148 7),Z5572,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u43 Z2207 43),(R Z6488 u116 116),(R u43 Z2207 43),(R u43 Z2207 43)⟩,⟨Z3413,Z7779,Z3413,Z3413⟩⟩,⟨⟨(R u65 Z427 65),Z5246,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1355,Z5699,Z1355,Z1355⟩,⟨(R (R (R Z2504 u104 104) u110 110) u128 128),Z6888,(R (R (R Z2504 u104 104) u110 110) u128 128),(R (R (R Z2504 u104 104) u110 110) u128 128)⟩,(R (R Z4026 u12 12) u76 76)⟩,⟨⟨(R u77 (R u71 Z742 71) 77),Z5366,(R u77 (R u71 Z742 71) 77),(R u77 (R u71 Z742 71) 77)⟩,⟨(R u65 Z1703 65),(R Z5835 u124 124),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2825,Z7083,Z2825,Z2825⟩,(R (R Z4750 u12 12) u76 76)⟩,⟨⟨Z943,(R Z5449 u91 91),Z943,Z943⟩,⟨(R (R Z1920 u69 69) u117 117),Z6104,(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7491 u28 28),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,(R (R Z4854 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4886 u12 12) u76 76),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R u84 Z1021 84) u116 116),(R Z5483 u91 91),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R u7 Z1993 7),Z6212,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z7603 u116 116),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R Z298 u69 69),Z5020,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R Z1208 u20 20),Z5610,(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨(R (R Z2294 u76 76) u124 124),Z6592,(R (R Z2294 u76 76) u124 124),(R (R Z2294 u76 76) u124 124)⟩,⟨Z3521,(R (R Z7844 u104 104) u116 116),Z3521,Z3521⟩⟩,⟨⟨(R Z490 u76 76),(R Z5299 u117 117),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨Z1557,(R Z5736 u124 124),Z1557,Z1557⟩,⟨(R u98 Z2605 98),Z6946,(R u98 Z2605 98),(R u98 Z2605 98)⟩,(R Z4350 u91 91)⟩,⟨⟨(R Z806 u76 76),(R Z5399 u117 117),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R u98 Z1762 98),(R Z5860 u124 124),(R u98 Z1762 98),(R u98 Z1762 98)⟩,⟨Z2868,(R Z7131 u28 28),Z2868,Z2868⟩,(R (R (R Z4795 u12 12) u76 76) u117 117)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4902 u12 12) u76 76),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z1075 u69 69) u117 117),(R Z5502 u91 91),(R (R Z1075 u69 69) u117 117),(R (R Z1075 u69 69) u117 117)⟩,⟨Z2052,Z6348,Z2052,Z2052⟩,⟨(R Z3261 u128 128),(R Z7703 u116 116),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R u71 Z331 71),Z5197,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1232,(R Z5645 u124 124),Z1232,Z1232⟩,⟨Z2411,Z6708,Z2411,Z2411⟩,Z3665⟩,⟨⟨(R u77 Z644 77),(R Z5319 u91 91),(R u77 Z644 77),(R u77 Z644 77)⟩,⟨(R Z1602 u91 91),Z5769,(R Z1602 u91 91),(R Z1602 u91 91)⟩,⟨(R Z2662 u116 116),(R Z6982 u28 28),(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z4510⟩,⟨⟨(R u65 Z854 65),(R Z5415 u124 124),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1824,Z5980,Z1824,Z1824⟩,⟨(R (R (R Z2925 u104 104) u116 116) u128 128),(R Z7225 u116 116),(R (R (R Z2925 u104 104) u116 116) u128 128),(R (R (R Z2925 u104 104) u116 116) u128 128)⟩,(R (R (R Z4812 u12 12) u76 76) u91 91)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4940,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1126 u94 94),Z5525,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2136,Z6428,Z2136,Z2136⟩,⟨Z3373,(R Z7755 u28 28),Z3373,Z3373⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z5220 u91 91) u124 124),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z5687,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R Z2453 u107 107),Z6852,(R Z2453 u107 107),(R Z2453 u107 107)⟩,Z3818⟩,⟨⟨(R (R Z704 u94 94) u110 110),Z5349,(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨(R (R Z1656 u94 94) u128 128),Z5817,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨Z2735,(R Z7030 u104 104),Z2735,Z2735⟩,(R Z4722 u124 124)⟩,⟨⟨(R u84 Z903 84),(R Z5435 u91 91),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1879,Z6036,Z1879,Z1879⟩,⟨(R u121 Z2954 121),(R (R Z7285 u104 104) u116 116),(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R (R Z4839 u12 12) u76 76)⟩⟩,⟨⟨⟨Z247,(R Z4977 u124 124),Z247,Z247⟩,⟨(R u71 Z1163 71),Z5576,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u43 Z2243 43),Z6508,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3427,(R Z7788 u104 104),Z3427,Z3427⟩⟩,⟨⟨Z440,Z5253,Z440,Z440⟩,⟨(R (R Z1365 u28 28) u155 155),(R Z5704 u117 117),(R (R Z1365 u28 28) u155 155),(R (R Z1365 u28 28) u155 155)⟩,⟨(R u57 Z2509 57),Z6892,(R u57 Z2509 57),(R u57 Z2509 57)⟩,(R (R Z4038 u12 12) u76 76)⟩,⟨⟨(R u71 Z749 71),Z5370,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u98 Z1741 98),(R Z5839 u117 117),(R u98 Z1741 98),(R u98 Z1741 98)⟩,⟨Z2829,(R Z7090 u104 104),Z2829,Z2829⟩,(R (R Z4771 u12 12) u76 76)⟩,⟨⟨Z956,(R Z5453 u91 91),Z956,Z956⟩,⟨Z1924,Z6128,Z1924,Z1924⟩,⟨(R u57 Z3020 57),(R Z7522 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R (R Z4860 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4865 u12 12) u76 76),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u84 Z1001 84),(R (R Z5460 u91 91) u117 117),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u98 Z1956 98),Z6148,(R u98 Z1956 98),(R u98 Z1956 98)⟩,⟨(R u57 Z3031 57),(R Z7562 u116 116),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z270,Z4992,Z270,Z270⟩,⟨(R u71 Z1172 71),(R Z5583 u117 117),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u43 Z2250 43),Z6532,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z3472,(R Z7794 u116 116),Z3472,Z3472⟩⟩,⟨⟨(R Z462 u12 12),Z5271,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R (R (R (R Z1470 u13 13) u30 30) u61 61) u157 157),Z5710,(R (R (R (R Z1470 u13 13) u30 30) u61 61) u157 157),(R (R (R (R Z1470 u13 13) u30 30) u61 61) u157 157)⟩,⟨(R u121 Z2542 121),Z6898,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z4221⟩,⟨⟨(R Z780 u12 12),Z5377,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u98 Z1750 98),(R (R Z5848 u117 117) u124 124),(R u98 Z1750 98),(R u98 Z1750 98)⟩,⟨Z2840,Z7106,Z2840,Z2840⟩,(R (R Z4778 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4891 u12 12) u76 76),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1038,(R Z5488 u91 91),Z1038,Z1038⟩,⟨(R u71 Z2018 71),Z6296,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3211,Z7639,Z3211,Z3211⟩⟩,⟨⟨(R u7 Z314 7),(R Z5043 u117 117),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u84 Z1215 84),Z5625,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R (R (R (R Z2320 u13 13) u46 46) u61 61) u173 173),Z6644,(R (R (R (R Z2320 u13 13) u46 46) u61 61) u173 173),(R (R (R (R Z2320 u13 13) u46 46) u61 61) u173 173)⟩,Z3547⟩,⟨⟨(R (R Z540 u76 76) u91 91),(R Z5305 u124 124),(R (R Z540 u76 76) u91 91),(R (R Z540 u76 76) u91 91)⟩,⟨Z1566,Z5742,Z1566,Z1566⟩,⟨Z2623,Z6955,Z2623,Z2623⟩,Z4423⟩,⟨⟨Z811,(R Z5404 u117 117),Z811,Z811⟩,⟨Z1788,(R Z5866 u124 124),Z1788,Z1788⟩,⟨(R Z2875 u117 117),Z7157,(R Z2875 u117 117),(R Z2875 u117 117)⟩,(R (R (R Z4800 u12 12) u76 76) u91 91)⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z4926,(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨Z1088,(R Z5507 u91 91),Z1088,Z1088⟩,⟨Z2083,Z6376,Z2083,Z2083⟩,⟨Z3324,Z7729,Z3324,Z3324⟩⟩,⟨⟨(R u7 Z336 7),(R Z5204 u117 117),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u57 Z1254 57),(R Z5650 u124 124),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2430,(R Z6743 u104 104),Z2430,Z2430⟩,Z3692⟩,⟨⟨(R u77 (R Z651 u69 69) 77),(R Z5324 u91 91),(R u77 (R Z651 u69 69) 77),(R u77 (R Z651 u69 69) 77)⟩,⟨Z1614,Z5774,Z1614,Z1614⟩,⟨Z2668,(R Z6990 u116 116),Z2668,Z2668⟩,Z4562⟩,⟨⟨Z882,(R Z5421 u91 91),Z882,Z882⟩,⟨Z1835,Z6002,Z1835,Z1835⟩,⟨(R u57 Z2939 57),Z7247,(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R (R Z4823 u12 12) u76 76)⟩⟩,⟨⟨⟨Z141,(R Z4948 u117 117),Z141,Z141⟩,⟨(R u7 Z1135 7),Z5559,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2166,Z6452,Z2166,Z2166⟩,⟨Z3382,(R Z7765 u28 28),Z3382,Z3382⟩⟩,⟨⟨Z387,Z5234,Z387,Z387⟩,⟨(R Z1336 u94 94),Z5692,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2472,(R Z6874 u104 104),Z2472,Z2472⟩,Z3854⟩,⟨⟨(R u7 Z722 7),Z5356,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u98 (R u65 Z1689 65) 98),Z5822,(R u98 (R u65 Z1689 65) 98),(R u98 (R u65 Z1689 65) 98)⟩,⟨(R u126 Z2809 126),(R Z7043 u28 28),(R u126 Z2809 126),(R u126 Z2809 126)⟩,(R (R Z4740 u12 12) u76 76)⟩,⟨⟨Z909,(R (R Z5441 u91 91) u124 124),Z909,Z909⟩,⟨Z1895,Z6060,Z1895,Z1895⟩,⟨(R u121 Z2959 121),(R Z7456 u104 104),(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R (R (R Z4845 u12 12) u76 76) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R (R Z4877 u12 12) u76 76),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u84 Z1008 84),(R Z5467 u91 91),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1977,Z6180,Z1977,Z1977⟩,⟨(R (R (R Z3069 u91 91) u107 107) u124 124),(R Z7590 u28 28),(R (R (R Z3069 u91 91) u107 107) u124 124),(R (R (R Z3069 u91 91) u107 107) u124 124)⟩⟩,⟨⟨Z290,(R Z5010 u124 124),Z290,Z290⟩,⟨Z1182,(R Z5596 u124 124),Z1182,Z1182⟩,⟨Z2259,(R Z6556 u28 28),Z2259,Z2259⟩,⟨Z3500,(R Z7824 u104 104),Z3500,Z3500⟩⟩,⟨⟨Z483,Z5276,Z483,Z483⟩,⟨(R u77 Z1485 77),(R Z5715 u124 124),(R u77 Z1485 77),(R u77 Z1485 77)⟩,⟨Z2560,Z6904,Z2560,Z2560⟩,(R Z4255 u91 91)⟩,⟨⟨Z788,Z5381,Z788,Z788⟩,⟨(R u98 Z1755 98),(R Z5853 u117 117),(R u98 Z1755 98),(R u98 Z1755 98)⟩,⟨Z2850,(R Z7113 u104 104),Z2850,Z2850⟩,(R (R Z4786 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4895 u12 12) u76 76),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1051,(R (R Z5495 u91 91) u117 117),Z1051,Z1051⟩,⟨(R u71 Z2023 71),(R Z6312 u28 28),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R (R Z3234 u61 61) u64 64) u191 191),Z7659,(R (R (R Z3234 u61 61) u64 64) u191 191),(R (R (R Z3234 u61 61) u64 64) u191 191)⟩⟩,⟨⟨(R u71 Z320 71),Z5048,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u84 Z1221 84),Z5632,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R Z2342 u110 110),Z6664,(R Z2342 u110 110),(R Z2342 u110 110)⟩,Z3606⟩,⟨⟨(R u77 Z626 77),(R Z5309 u117 117),(R u77 Z626 77),(R u77 Z626 77)⟩,⟨Z1583,(R Z5749 u117 117),Z1583,Z1583⟩,⟨Z2655,Z6964,Z2655,Z2655⟩,Z4470⟩,⟨⟨(R u65 Z840 65),(R Z5408 u117 117),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1813 u107 107),(R (R Z5871 u117 117) u124 124),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2885,Z7208,Z2885,Z2885⟩,(R (R (R Z4805 u12 12) u76 76) u91 91)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4932,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),Z5514,(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨(R u57 Z2100 57),Z6400,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3351,(R Z7737 u28 28),Z3351,Z3351⟩⟩,⟨⟨(R u7 Z340 7),(R Z5210 u91 91),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u121 Z1279 121),Z5656,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2441,(R Z6759 u104 104),Z2441,Z2441⟩,Z3753⟩,⟨⟨(R (R (R (R Z676 u13 13) u30 30) u46 46) u142 142),Z5333,(R (R (R (R Z676 u13 13) u30 30) u46 46) u142 142),(R (R (R (R Z676 u13 13) u30 30) u46 46) u142 142)⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R Z5781 u124 124),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2674,(R Z6997 u28 28),Z2674,Z2674⟩,(R Z4582 u124 124)⟩,⟨⟨(R u84 Z891 84),(R Z5426 u91 91),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u98 Z1846 98),Z6016,(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨(R u57 Z2946 57),(R Z7253 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R (R Z4828 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),(R Z4955 u91 91),(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨(R u7 Z1143 7),Z5567,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u43 Z2194 43),Z6472,(R u43 Z2194 43),(R u43 Z2194 43)⟩,⟨Z3388,Z7776,Z3388,Z3388⟩⟩,⟨⟨(R u65 Z421 65),Z5241,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1340 u94 94),(R Z5696 u124 124),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2487,Z6884,Z2487,Z2487⟩,(R (R Z4002 u12 12) u76 76)⟩,⟨⟨(R u71 Z736 71),(R Z5361 u124 124),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u65 Z1698 65),(R Z5830 u124 124),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u126 Z2816 126),(R Z7072 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩,(R (R Z4746 u12 12) u76 76)⟩,⟨⟨(R Z938 u20 20),(R Z5446 u91 91),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1902,(R Z6084 u104 104),Z1902,Z1902⟩,⟨(R u121 Z2963 121),(R Z7472 u116 116),(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R (R Z4849 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4883 u12 12) u76 76),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R u84 Z1018 84) u116 116),(R (R Z5471 u91 91) u124 124),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R u7 Z1987 7),(R Z6196 u28 28),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R Z7594 u28 28),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R Z295 u69 69),(R Z5017 u117 117),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R Z1203 u20 20),(R Z5606 u124 124),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R (R (R Z2291 u76 76) u107 107) u124 124),Z6576,(R (R (R Z2291 u76 76) u107 107) u124 124),(R (R (R Z2291 u76 76) u107 107) u124 124)⟩,⟨Z3506,(R Z7833 u104 104),Z3506,Z3506⟩⟩,⟨⟨(R Z487 u76 76),Z5293,(R Z487 u76 76),(R Z487 u76 76)⟩,⟨Z1553,Z5733,Z1553,Z1553⟩,⟨(R (R (R (R Z2585 u34 34) u54 54) u58 58) u178 178),(R Z6915 u116 116),(R (R (R (R Z2585 u34 34) u54 54) u58 58) u178 178),(R (R (R (R Z2585 u34 34) u54 54) u58 58) u178 178)⟩,(R Z4322 u91 91)⟩,⟨⟨Z800,Z5396,Z800,Z800⟩,⟨(R u98 Z1759 98),(R Z5857 u117 117),(R u98 Z1759 98),(R u98 Z1759 98)⟩,⟨Z2858,(R Z7126 u116 116),Z2858,Z2858⟩,(R (R Z4792 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R (R Z4899 u12 12) u76 76) u117 117) u124 124),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z1072 u69 69) u117 117),(R (R Z5499 u91 91) u117 117),(R (R Z1072 u69 69) u117 117),(R (R Z1072 u69 69) u117 117)⟩,⟨Z2042,(R Z6332 u104 104),Z2042,Z2042⟩,⟨(R Z3258 u128 128),(R Z7688 u28 28),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R u71 Z328 71),(R Z5193 u91 91),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u84 Z1226 84),Z5642,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u43 Z2407 43),(R (R Z6684 u104 104) u116 116),(R u43 Z2407 43),(R u43 Z2407 43)⟩,Z3649⟩,⟨⟨(R u77 Z632 77),(R Z5314 u91 91),(R u77 Z632 77),(R u77 Z632 77)⟩,⟨Z1595,Z5765,Z1595,Z1595⟩,⟨Z2659,Z6971,Z2659,Z2659⟩,(R Z4498 u117 117)⟩,⟨⟨(R u65 Z849 65),(R Z5412 u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1817 u107 107),Z5964,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R (R (R Z2902 u54 54) u64 64) u184 184),Z7216,(R (R (R Z2902 u54 54) u64 64) u184 184),(R (R (R Z2902 u54 54) u64 64) u184 184)⟩,(R (R (R (R Z4809 u12 12) u76 76) u91 91) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4937 u91 91),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1114,(R Z5519 u124 124),Z1114,Z1114⟩,⟨(R u121 Z2126 121),(R Z6412 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3357,(R Z7750 u28 28),Z3357,Z3357⟩⟩,⟨⟨(R u7 Z344 7),(R Z5215 u91 91),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z5680,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R Z2450 u107 107),(R (R Z6843 u28 28) u104 104),(R Z2450 u107 107),(R Z2450 u107 107)⟩,Z3794⟩,⟨⟨(R u77 Z680 77),Z5345,(R u77 Z680 77),(R u77 Z680 77)⟩,⟨Z1649,(R Z5786 u124 124),Z1649,Z1649⟩,⟨Z2683,Z7021,Z2683,Z2683⟩,Z4646⟩,⟨⟨Z899,(R Z5431 u91 91),Z899,Z899⟩,⟨(R (R Z1869 u104 104) u116 116),Z6028,(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,⟨(R u121 Z2950 121),(R Z7273 u104 104),(R u121 Z2950 121),(R u121 Z2950 121)⟩,(R (R Z4835 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4963 u91 91),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1149 7),(R Z5573 u117 117),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u43 Z2209 43),Z6492,(R u43 Z2209 43),(R u43 Z2209 43)⟩,⟨Z3415,(R Z7780 u116 116),Z3415,Z3415⟩⟩,⟨⟨(R u65 Z428 65),Z5247,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1358,(R Z5700 u124 124),Z1358,Z1358⟩,⟨(R (R Z2505 u104 104) u128 128),Z6889,(R (R Z2505 u104 104) u128 128),(R (R Z2505 u104 104) u128 128)⟩,(R (R Z4027 u12 12) u76 76)⟩,⟨⟨(R u77 (R u71 Z745 71) 77),Z5367,(R u77 (R u71 Z745 71) 77),(R u77 (R u71 Z745 71) 77)⟩,⟨(R u65 Z1704 65),Z5836,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2826,Z7084,Z2826,Z2826⟩,(R (R Z4768 u12 12) u76 76)⟩,⟨⟨(R u84 Z944 84),(R (R Z5450 u91 91) u117 117),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨(R (R Z1921 u69 69) u117 117),Z6112,(R (R Z1921 u69 69) u117 117),(R (R Z1921 u69 69) u117 117)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z7496 u104 104),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩,(R (R Z4856 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z4887 u12 12) u76 76) u124 124),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R u84 Z1022 84) u116 116),(R (R Z5484 u91 91) u117 117),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R u7 Z1995 7),(R Z6216 u104 104),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z7613 u104 104),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u7 Z304 7),Z5036,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u84 Z1209 84),Z5611,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2295,(R Z6596 u116 116),Z2295,Z2295⟩,⟨Z3524,(R Z7845 u104 104),Z3524,Z3524⟩⟩,⟨⟨Z491,(R Z5301 u124 124),Z491,Z491⟩,⟨Z1558,Z5737,Z1558,Z1558⟩,⟨(R Z2608 u116 116),Z6947,(R Z2608 u116 116),(R Z2608 u116 116)⟩,(R Z4367 u91 91)⟩,⟨⟨(R Z807 u76 76),Z5400,(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R u98 Z1763 98),Z5861,(R u98 Z1763 98),(R u98 Z1763 98)⟩,⟨Z2869,(R (R Z7132 u28 28) u104 104),Z2869,Z2869⟩,(R (R Z4796 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z4903 u12 12) u76 76) u124 124),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1076,(R (R Z5503 u91 91) u117 117),Z1076,Z1076⟩,⟨Z2053,Z6356,Z2053,Z2053⟩,⟨Z3317,(R Z7713 u104 104),Z3317,Z3317⟩⟩,⟨⟨(R u71 Z332 71),Z5198,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1235,Z5646,Z1235,Z1235⟩,⟨(R u43 Z2412 43),(R Z6712 u116 116),(R u43 Z2412 43),(R u43 Z2412 43)⟩,Z3670⟩,⟨⟨(R u77 (R Z646 u69 69) 77),(R Z5320 u91 91),(R u77 (R Z646 u69 69) 77),(R u77 (R Z646 u69 69) 77)⟩,⟨Z1603,(R Z5770 u117 117),Z1603,Z1603⟩,⟨(R Z2663 u116 116),Z6985,(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z4526⟩,⟨⟨(R u65 Z856 65),(R Z5417 u124 124),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1825,Z5984,Z1825,Z1825⟩,⟨(R (R Z2926 u116 116) u128 128),Z7226,(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩,(R (R Z4813 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4942,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1127 u94 94),(R Z5530 u124 124),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2140,(R Z6432 u104 104),Z2140,Z2140⟩,⟨Z3375,(R (R Z7759 u28 28) u104 104),Z3375,Z3375⟩⟩,⟨⟨(R u71 Z365 71),(R Z5221 u91 91),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1316,Z5688,Z1316,Z1316⟩,⟨Z2454,(R Z6854 u116 116),Z2454,Z2454⟩,Z3821⟩,⟨⟨Z705,(R Z5350 u124 124),Z705,Z705⟩,⟨(R Z1657 u128 128),Z5818,(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R (R (R Z2740 u54 54) u61 61) u181 181),Z7031,(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z2740 u54 54) u61 61) u181 181)⟩,(R (R Z4734 u12 12) u76 76)⟩,⟨⟨(R u84 Z904 84),(R Z5436 u91 91),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1883,Z6044,Z1883,Z1883⟩,⟨(R u121 Z2955 121),Z7287,(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R (R Z4841 u12 12) u76 76)⟩⟩,⟨⟨⟨Z265,Z4978,Z265,Z265⟩,⟨(R u71 Z1165 71),(R Z5577 u117 117),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u43 Z2244 43),Z6512,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3428,(R (R Z7789 u104 104) u116 116),Z3428,Z3428⟩⟩,⟨⟨Z446,(R Z5254 u117 117),Z446,Z446⟩,⟨(R u84 Z1431 84),(R Z5705 u124 124),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u57 Z2512 57),Z6894,(R u57 Z2512 57),(R u57 Z2512 57)⟩,(R (R (R Z4042 u12 12) u76 76) u124 124)⟩,⟨⟨(R u71 Z751 71),(R Z5371 u124 124),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u98 Z1743 98),(R Z5841 u124 124),(R u98 Z1743 98),(R u98 Z1743 98)⟩,⟨Z2830,Z7094,Z2830,Z2830⟩,(R (R Z4772 u12 12) u76 76)⟩,⟨⟨(R Z969 u91 91),(R Z5454 u91 91),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1928,(R Z6130 u28 28),Z1928,Z1928⟩,⟨(R u57 (R u43 Z3021 43) 57),(R Z7537 u116 116),(R u57 (R u43 Z3021 43) 57),(R u57 (R u43 Z3021 43) 57)⟩,(R (R Z4861 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z4866 u12 12) u76 76) u124 124),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u84 Z1002 84),(R (R Z5462 u91 91) u124 124),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u98 Z1957 98),(R Z6152 u104 104),(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨(R u57 Z3033 57),(R Z7568 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z271,Z4996,Z271,Z271⟩,⟨(R u71 Z1174 71),(R Z5584 u124 124),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2253,(R Z6536 u28 28),Z2253,Z2253⟩,⟨Z3475,(R Z7796 u116 116),Z3475,Z3475⟩⟩,⟨⟨Z472,Z5272,Z472,Z472⟩,⟨(R (R (R (R Z1471 u13 13) u30 30) u61 61) u157 157),Z5711,(R (R (R (R Z1471 u13 13) u30 30) u61 61) u157 157),(R (R (R (R Z1471 u13 13) u30 30) u61 61) u157 157)⟩,⟨(R u121 Z2547 121),(R Z6899 u116 116),(R u121 Z2547 121),(R u121 Z2547 121)⟩,(R Z4246 u124 124)⟩,⟨⟨Z782,(R Z5378 u117 117),Z782,Z782⟩,⟨(R u98 Z1752 98),(R Z5849 u117 117),(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨Z2842,Z7107,Z2842,Z2842⟩,(R (R Z4779 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R (R Z4892 u12 12) u76 76) u124 124),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1044,(R (R Z5490 u91 91) u117 117),Z1044,Z1044⟩,⟨(R u71 Z2019 71),Z6300,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3231,(R Z7643 u28 28),Z3231,Z3231⟩⟩,⟨⟨(R u7 Z315 7),(R Z5045 u124 124),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1217,Z5626,Z1217,Z1217⟩,⟨(R u77 Z2334 77),(R Z6648 u116 116),(R u77 Z2334 77),(R u77 Z2334 77)⟩,Z3548⟩,⟨⟨(R (R Z541 u76 76) u107 107),Z5306,(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨Z1577,Z5744,Z1577,Z1577⟩,⟨Z2632,Z6959,Z2632,Z2632⟩,(R Z4453 u117 117)⟩,⟨⟨(R u1 Z814 1),Z5405,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1794,Z5867,Z1794,Z1794⟩,⟨(R Z2877 u117 117),(R (R Z7165 u104 104) u116 116),(R Z2877 u117 117),(R Z2877 u117 117)⟩,(R (R (R Z4801 u12 12) u76 76) u91 91)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4927,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R Z5508 u91 91) u124 124),(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨(R u57 (R u43 Z2086 43) 57),Z6380,(R u57 (R u43 Z2086 43) 57),(R u57 (R u43 Z2086 43) 57)⟩,⟨Z3325,(R Z7734 u28 28),Z3325,Z3325⟩⟩,⟨⟨(R u7 Z337 7),(R Z5206 u124 124),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u121 Z1268 121),Z5651,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2431,(R Z6746 u116 116),Z2431,Z2431⟩,Z3694⟩,⟨⟨Z652,(R (R Z5325 u91 91) u124 124),Z652,Z652⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R Z5777 u124 124),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2669,Z6991,Z2669,Z2669⟩,Z4565⟩,⟨⟨Z884,(R Z5423 u91 91),Z884,Z884⟩,⟨Z1836,Z6004,Z1836,Z1836⟩,⟨(R u57 Z2940 57),(R Z7248 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R (R (R Z4824 u12 12) u76 76) u124 124)⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),(R Z4950 u124 124),(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨(R u7 Z1137 7),(R Z5562 u117 117),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u98 Z2171 98),(R Z6456 u28 28),(R u98 Z2171 98),(R u98 Z2171 98)⟩,⟨Z3384,(R (R Z7766 u28 28) u116 116),Z3384,Z3384⟩⟩,⟨⟨(R u1 Z389 1),Z5235,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1337 u94 94),Z5693,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R (R (R Z2475 u46 46) u64 64) u176 176),(R (R Z6876 u104 104) u116 116),(R (R (R Z2475 u46 46) u64 64) u176 176),(R (R (R Z2475 u46 46) u64 64) u176 176)⟩,Z3866⟩,⟨⟨(R u7 Z723 7),Z5358,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u98 (R u65 Z1692 65) 98),Z5823,(R u98 (R u65 Z1692 65) 98),(R u98 (R u65 Z1692 65) 98)⟩,⟨(R u126 Z2812 126),Z7046,(R u126 Z2812 126),(R u126 Z2812 126)⟩,(R (R Z4741 u12 12) u76 76)⟩,⟨⟨Z910,(R Z5442 u91 91),Z910,Z910⟩,⟨Z1897,(R Z6064 u28 28),Z1897,Z1897⟩,⟨(R u121 Z2960 121),Z7457,(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R (R Z4846 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4880 u12 12) u76 76),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u84 Z1010 84),(R Z5468 u91 91),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u7 Z1981 7),Z6184,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3079,(R Z7591 u28 28),Z3079,Z3079⟩⟩,⟨⟨Z292,Z5014,Z292,Z292⟩,⟨Z1184,Z5601,Z1184,Z1184⟩,⟨Z2279,(R Z6560 u28 28),Z2279,Z2279⟩,⟨Z3501,(R (R Z7825 u104 104) u116 116),Z3501,Z3501⟩⟩,⟨⟨Z484,(R Z5288 u117 117),Z484,Z484⟩,⟨(R u77 Z1487 77),Z5716,(R u77 Z1487 77),(R u77 Z1487 77)⟩,⟨Z2564,Z6906,Z2564,Z2564⟩,Z4274⟩,⟨⟨Z794,Z5390,Z794,Z794⟩,⟨(R u98 Z1756 98),Z5854,(R u98 Z1756 98),(R u98 Z1756 98)⟩,⟨Z2851,(R Z7118 u28 28),Z2851,Z2851⟩,(R (R Z4787 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R (R Z4896 u12 12) u76 76) u124 124),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z1054,(R Z5496 u91 91),Z1054,Z1054⟩,⟨(R Z2024 u104 104),Z6316,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z3254,Z7667,Z3254,Z3254⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z5052 u117 117) u124 124),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1222,(R Z5636 u124 124),Z1222,Z1222⟩,⟨Z2401,(R Z6668 u116 116),Z2401,Z2401⟩,Z3613⟩,⟨⟨(R u77 Z628 77),(R Z5310 u124 124),(R u77 Z628 77),(R u77 Z628 77)⟩,⟨Z1588,(R Z5750 u124 124),Z1588,Z1588⟩,⟨Z2656,(R Z6966 u104 104),Z2656,Z2656⟩,Z4474⟩,⟨⟨(R u65 Z843 65),Z5409,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1814,(R Z5872 u124 124),Z1814,Z1814⟩,⟨Z2888,(R Z7210 u104 104),Z2888,Z2888⟩,(R (R (R Z4806 u12 12) u76 76) u91 91)⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),(R Z4933 u117 117),(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨Z1103,Z5515,Z1103,Z1103⟩,⟨(R u121 Z2115 121),Z6404,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3352,(R Z7738 u28 28),Z3352,Z3352⟩⟩,⟨⟨(R u7 Z341 7),(R Z5211 u91 91),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u121 Z1280 121),Z5662,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2443,(R Z6762 u116 116),Z2443,Z2443⟩,Z3754⟩,⟨⟨(R (R (R (R Z677 u13 13) u30 30) u46 46) u142 142),Z5340,(R (R (R (R Z677 u13 13) u30 30) u46 46) u142 142),(R (R (R (R Z677 u13 13) u30 30) u46 46) u142 142)⟩,⟨Z1637,(R Z5783 u117 117),Z1637,Z1637⟩,⟨Z2677,(R Z7007 u116 116),Z2677,Z2677⟩,Z4586⟩,⟨⟨(R u84 Z892 84),(R (R Z5427 u91 91) u117 117),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u98 Z1848 98),Z6020,(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨(R u57 Z2947 57),(R Z7254 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R (R Z4832 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u84 Z183 84),(R Z4956 u91 91),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u7 Z1145 7),(R Z5568 u117 117),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u43 Z2196 43),(R Z6476 u104 104),(R u43 Z2196 43),(R u43 Z2196 43)⟩,⟨Z3390,(R Z7777 u104 104),Z3390,Z3390⟩⟩,⟨⟨(R u65 Z422 65),(R Z5243 u117 117),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1352,Z5697,Z1352,Z1352⟩,⟨(R (R (R Z2501 u104 104) u110 110) u128 128),Z6886,(R (R (R Z2501 u104 104) u110 110) u128 128),(R (R (R Z2501 u104 104) u110 110) u128 128)⟩,(R (R Z4006 u12 12) u76 76)⟩,⟨⟨(R u71 Z739 71),Z5362,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u65 Z1700 65),Z5831,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u126 Z2818 126),Z7078,(R u126 Z2818 126),(R u126 Z2818 126)⟩,(R (R (R Z4747 u12 12) u76 76) u117 117)⟩,⟨⟨(R Z940 u20 20),(R Z5447 u91 91),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1908,(R Z6096 u116 116),Z1908,Z1908⟩,⟨(R u121 Z2964 121),Z7483,(R u121 Z2964 121),(R u121 Z2964 121)⟩,(R (R Z4852 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4884 u12 12) u76 76),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R u84 Z1019 84) u116 116),(R Z5472 u91 91),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R u7 Z1990 7),Z6200,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),(R (R Z7595 u28 28) u116 116),(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R Z296 u69 69),Z5018,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R Z1205 u20 20),Z5607,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R (R (R Z2292 u76 76) u107 107) u124 124),Z6580,(R (R (R Z2292 u76 76) u107 107) u124 124),(R (R (R Z2292 u76 76) u107 107) u124 124)⟩,⟨Z3517,Z7837,Z3517,Z3517⟩⟩,⟨⟨(R Z488 u76 76),(R Z5294 u117 117),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1554,(R Z5734 u117 117),Z1554,Z1554⟩,⟨(R (R (R (R Z2586 u34 34) u54 54) u58 58) u178 178),Z6916,(R (R (R (R Z2586 u34 34) u54 54) u58 58) u178 178),(R (R (R (R Z2586 u34 34) u54 54) u58 58) u178 178)⟩,(R Z4330 u91 91)⟩,⟨⟨Z804,Z5397,Z804,Z804⟩,⟨(R u98 Z1760 98),(R (R Z5858 u117 117) u124 124),(R u98 Z1760 98),(R u98 Z1760 98)⟩,⟨Z2859,Z7127,Z2859,Z2859⟩,(R (R Z4793 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z4900 u12 12) u76 76) u117 117),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z1073 u69 69) u117 117),(R Z5500 u91 91),(R (R Z1073 u69 69) u117 117),(R (R Z1073 u69 69) u117 117)⟩,⟨Z2044,Z6340,Z2044,Z2044⟩,⟨(R Z3259 u128 128),(R (R Z7692 u28 28) u104 104),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R u71 Z329 71),Z5195,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u84 Z1227 84),(R Z5643 u117 117),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u43 Z2408 43),(R Z6688 u104 104),(R u43 Z2408 43),(R u43 Z2408 43)⟩,Z3651⟩,⟨⟨(R u77 Z635 77),(R Z5316 u91 91),(R u77 Z635 77),(R u77 Z635 77)⟩,⟨(R Z1600 u91 91),(R Z5766 u124 124),(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨(R Z2660 u116 116),(R Z6977 u104 104),(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z4502⟩,⟨⟨(R u65 Z851 65),(R (R Z5413 u117 117) u124 124),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1818,Z5972,Z1818,Z1818⟩,⟨(R (R (R Z2904 u54 54) u64 64) u184 184),(R Z7217 u28 28),(R (R (R Z2904 u54 54) u64 64) u184 184),(R (R (R Z2904 u54 54) u64 64) u184 184)⟩,(R (R (R Z4810 u12 12) u76 76) u91 91)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4938,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1123 u94 94),Z5520,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u121 Z2128 121),Z6416,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3359,(R (R Z7752 u28 28) u116 116),Z3359,Z3359⟩⟩,⟨⟨(R u71 Z361 71),(R Z5216 u91 91),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z5684,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2451,(R Z6844 u28 28),Z2451,Z2451⟩,Z3795⟩,⟨⟨(R u77 Z683 77),Z5346,(R u77 Z683 77),(R u77 Z683 77)⟩,⟨(R (R Z1654 u94 94) u128 128),Z5787,(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R Z2689 u20 20),(R Z7027 u104 104),(R Z2689 u20 20),(R Z2689 u20 20)⟩,(R Z4658 u117 117)⟩,⟨⟨(R u84 Z901 84),(R Z5432 u91 91),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1871,Z6030,Z1871,Z1871⟩,⟨(R u121 Z2952 121),(R Z7276 u116 116),(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R (R (R Z4836 u12 12) u76 76) u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4964 u91 91) u124 124),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1158 71),Z5574,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R u43 Z2215 43) u171 171),(R Z6496 u28 28),(R (R u43 Z2215 43) u171 171),(R (R u43 Z2215 43) u171 171)⟩,⟨Z3422,(R Z7785 u116 116),Z3422,Z3422⟩⟩,⟨⟨(R u77 (R u65 Z430 65) 77),Z5250,(R u77 (R u65 Z430 65) 77),(R u77 (R u65 Z430 65) 77)⟩,⟨Z1360,(R Z5702 u117 117),Z1360,Z1360⟩,⟨(R (R (R Z2506 u104 104) u110 110) u128 128),Z6890,(R (R (R Z2506 u104 104) u110 110) u128 128),(R (R (R Z2506 u104 104) u110 110) u128 128)⟩,(R (R Z4030 u12 12) u76 76)⟩,⟨⟨(R u77 (R u71 Z746 71) 77),Z5368,(R u77 (R u71 Z746 71) 77),(R u77 (R u71 Z746 71) 77)⟩,⟨(R u98 Z1739 98),(R Z5837 u124 124),(R u98 Z1739 98),(R u98 Z1739 98)⟩,⟨Z2827,Z7088,Z2827,Z2827⟩,(R (R (R Z4769 u12 12) u76 76) u91 91)⟩,⟨⟨(R u84 Z947 84),(R Z5451 u91 91),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R (R Z1922 u69 69) u117 117),Z6120,(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,⟨Z3018,Z7508,Z3018,Z3018⟩,(R (R (R Z4857 u12 12) u76 76) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4888 u12 12) u76 76),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1023,(R Z5485 u91 91),Z1023,Z1023⟩,⟨(R u7 Z1996 7),Z6224,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 Z3197 126),(R Z7616 u116 116),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u7 Z306 7),(R Z5038 u117 117),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1210,(R Z5613 u117 117),Z1210,Z1210⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),Z6600,(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,⟨Z3525,Z7850,Z3525,Z3525⟩⟩,⟨⟨(R Z492 u76 76),Z5302,(R Z492 u76 76),(R Z492 u76 76)⟩,⟨Z1560,Z5738,Z1560,Z1560⟩,⟨Z2613,Z6948,Z2613,Z2613⟩,Z4371⟩,⟨⟨Z808,(R Z5401 u124 124),Z808,Z808⟩,⟨(R u98 Z1764 98),(R Z5862 u124 124),(R u98 Z1764 98),(R u98 Z1764 98)⟩,⟨(R Z2872 u117 117),(R Z7134 u28 28),(R Z2872 u117 117),(R Z2872 u117 117)⟩,(R (R (R Z4797 u12 12) u76 76) u124 124)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4921,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1077,(R (R (R Z5504 u91 91) u117 117) u124 124),Z1077,Z1077⟩,⟨Z2054,Z6360,Z2054,Z2054⟩,⟨Z3318,(R Z7716 u116 116),Z3318,Z3318⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z5201,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨(R u57 Z1239 57),(R Z5647 u117 117),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u43 Z2413 43),Z6713,(R u43 Z2413 43),(R u43 Z2413 43)⟩,Z3689⟩,⟨⟨(R u77 (R Z647 u69 69) 77),(R Z5321 u91 91),(R u77 (R Z647 u69 69) 77),(R u77 (R Z647 u69 69) 77)⟩,⟨(R Z1604 u91 91),Z5771,(R Z1604 u91 91),(R Z1604 u91 91)⟩,⟨(R Z2664 u116 116),Z6986,(R Z2664 u116 116),(R Z2664 u116 116)⟩,(R Z4546 u124 124)⟩,⟨⟨Z859,(R Z5418 u91 91),Z859,Z859⟩,⟨Z1826,Z5988,Z1826,Z1826⟩,⟨(R (R Z2928 u104 104) u128 128),Z7241,(R (R Z2928 u104 104) u128 128),(R (R Z2928 u104 104) u128 128)⟩,(R (R Z4814 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4945,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1128 u94 94),Z5544,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R (R (R (R Z2157 u34 34) u46 46) u58 58) u170 170),Z6440,(R (R (R (R Z2157 u34 34) u46 46) u58 58) u170 170),(R (R (R (R Z2157 u34 34) u46 46) u58 58) u170 170)⟩,⟨Z3376,(R (R (R Z7761 u28 28) u104 104) u116 116),Z3376,Z3376⟩⟩,⟨⟨(R u71 Z366 71),Z5227,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1317,(R Z5689 u117 117),Z1317,Z1317⟩,⟨Z2459,(R Z6864 u104 104),Z2459,Z2459⟩,Z3823⟩,⟨⟨(R u7 Z710 7),Z5352,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R Z1658 u94 94) u128 128),(R Z5819 u117 117),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨(R (R (R Z2741 u54 54) u61 61) u181 181),(R Z7032 u116 116),(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R (R Z2741 u54 54) u61 61) u181 181)⟩,(R (R (R Z4736 u12 12) u76 76) u91 91)⟩,⟨⟨(R u84 Z905 84),(R Z5437 u91 91),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1885,Z6048,Z1885,Z1885⟩,⟨(R u121 Z2956 121),(R Z7413 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R (R Z4842 u12 12) u76 76)⟩⟩,⟨⟨⟨Z267,Z4985,Z267,Z267⟩,⟨(R u71 Z1167 71),Z5578,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u43 Z2245 43),(R Z6516 u104 104),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z3469,Z7791,Z3469,Z3469⟩⟩,⟨⟨Z457,Z5257,Z457,Z457⟩,⟨(R (R (R Z1443 u76 76) u91 91) u124 124),Z5706,(R (R (R Z1443 u76 76) u91 91) u124 124),(R (R (R Z1443 u76 76) u91 91) u124 124)⟩,⟨(R u57 Z2518 57),Z6895,(R u57 Z2518 57),(R u57 Z2518 57)⟩,(R (R Z4046 u12 12) u76 76)⟩,⟨⟨Z758,Z5374,Z758,Z758⟩,⟨(R u98 Z1744 98),Z5842,(R u98 Z1744 98),(R u98 Z1744 98)⟩,⟨Z2832,Z7096,Z2832,Z2832⟩,(R (R Z4773 u12 12) u76 76)⟩,⟨⟨(R u84 Z997 84),(R Z5457 u91 91),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R (R (R (R Z1945 u34 34) u46 46) u54 54) u166 166),(R Z6132 u28 28),(R (R (R (R Z1945 u34 34) u46 46) u54 54) u166 166),(R (R (R (R Z1945 u34 34) u46 46) u54 54) u166 166)⟩,⟨(R u57 Z3022 57),(R Z7547 u104 104),(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R (R Z4862 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4867 u12 12) u76 76),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u84 Z1004 84),(R Z5463 u91 91),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u98 Z1969 98),Z6168,(R u98 Z1969 98),(R u98 Z1969 98)⟩,⟨(R u57 (R u43 Z3034 43) 57),(R Z7578 u28 28),(R u57 (R u43 Z3034 43) 57),(R u57 (R u43 Z3034 43) 57)⟩⟩,⟨⟨Z272,Z5001,Z272,Z272⟩,⟨(R u71 Z1175 71),(R Z5586 u124 124),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2254,(R Z6544 u28 28),Z2254,Z2254⟩,⟨Z3491,(R Z7821 u116 116),Z3491,Z3491⟩⟩,⟨⟨Z473,(R Z5273 u117 117),Z473,Z473⟩,⟨(R (R (R (R Z1472 u13 13) u30 30) u61 61) u157 157),(R Z5713 u117 117),(R (R (R (R Z1472 u13 13) u30 30) u61 61) u157 157),(R (R (R (R Z1472 u13 13) u30 30) u61 61) u157 157)⟩,⟨(R u121 Z2548 121),Z6900,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z4249⟩,⟨⟨(R Z783 u12 12),Z5379,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u98 Z1753 98),(R Z5850 u124 124),(R u98 Z1753 98),(R u98 Z1753 98)⟩,⟨Z2848,(R Z7108 u28 28),Z2848,Z2848⟩,(R (R (R Z4782 u12 12) u76 76) u124 124)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4893 u12 12) u76 76),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1046,(R (R Z5492 u91 91) u124 124),Z1046,Z1046⟩,⟨(R u71 Z2021 71),Z6304,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R (R Z3232 u61 61) u64 64) u191 191),(R Z7648 u28 28),(R (R (R Z3232 u61 61) u64 64) u191 191),(R (R (R Z3232 u61 61) u64 64) u191 191)⟩⟩,⟨⟨(R u7 Z317 7),Z5046,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u84 Z1219 84),(R Z5630 u124 124),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u77 Z2336 77),Z6652,(R u77 Z2336 77),(R u77 Z2336 77)⟩,Z3550⟩,⟨⟨(R (R (R Z543 u76 76) u91 91) u107 107),(R Z5307 u117 117),(R (R (R Z543 u76 76) u91 91) u107 107),(R (R (R Z543 u76 76) u91 91) u107 107)⟩,⟨Z1581,(R Z5745 u124 124),Z1581,Z1581⟩,⟨Z2651,Z6960,Z2651,Z2651⟩,(R Z4462 u124 124)⟩,⟨⟨(R u1 Z817 1),(R Z5406 u124 124),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1797,(R Z5868 u124 124),Z1797,Z1797⟩,⟨Z2878,(R Z7166 u104 104),Z2878,Z2878⟩,(R (R (R Z4802 u12 12) u76 76) u91 91)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4930,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),Z5511,(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨(R u57 Z2089 57),Z6392,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3326,(R Z7735 u28 28),Z3326,Z3326⟩⟩,⟨⟨(R u7 Z338 7),Z5207,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u121 Z1270 121),(R Z5652 u124 124),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2435,Z6757,Z2435,Z2435⟩,Z3696⟩,⟨⟨Z663,(R Z5326 u91 91),Z663,Z663⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z5778,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2671,(R Z6992 u28 28),Z2671,Z2671⟩,Z4567⟩,⟨⟨(R Z885 u20 20),(R Z5424 u91 91),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1837,Z6008,Z1837,Z1837⟩,⟨(R u57 Z2941 57),(R Z7251 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R (R Z4825 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4951,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u7 Z1139 7),Z5565,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u98 Z2177 98),Z6460,(R u98 Z2177 98),(R u98 Z2177 98)⟩,⟨Z3385,(R Z7767 u28 28),Z3385,Z3385⟩⟩,⟨⟨(R u65 Z415 65),Z5237,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1338,(R Z5694 u117 117),Z1338,Z1338⟩,⟨(R (R (R Z2477 u46 46) u64 64) u176 176),Z6878,(R (R (R Z2477 u46 46) u64 64) u176 176),(R (R (R Z2477 u46 46) u64 64) u176 176)⟩,Z3868⟩,⟨⟨(R u7 Z725 7),(R Z5359 u117 117),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u98 (R u65 Z1694 65) 98),(R Z5826 u124 124),(R u98 (R u65 Z1694 65) 98),(R u98 (R u65 Z1694 65) 98)⟩,⟨(R u126 Z2813 126),(R Z7048 u104 104),(R u126 Z2813 126),(R u126 Z2813 126)⟩,(R (R Z4744 u12 12) u76 76)⟩,⟨⟨Z915,(R Z5443 u91 91),Z915,Z915⟩,⟨Z1898,Z6068,Z1898,Z1898⟩,⟨(R u121 Z2961 121),Z7458,(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R (R (R Z4847 u12 12) u76 76) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R (R Z4881 u12 12) u76 76) u124 124),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u84 Z1013 84),(R (R Z5469 u91 91) u117 117),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u7 Z1984 7),Z6188,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R (R Z3092 u58 58) u64 64) u188 188),(R (R Z7592 u28 28) u104 104),(R (R (R Z3092 u58 58) u64 64) u188 188),(R (R (R Z3092 u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z293,Z5015,Z293,Z293⟩,⟨Z1196,Z5602,Z1196,Z1196⟩,⟨(R (R Z2289 u107 107) u124 124),(R (R Z6564 u28 28) u116 116),(R (R Z2289 u107 107) u124 124),(R (R Z2289 u107 107) u124 124)⟩,⟨Z3503,(R Z7828 u116 116),Z3503,Z3503⟩⟩,⟨⟨Z485,(R Z5290 u124 124),Z485,Z485⟩,⟨(R u77 Z1490 77),(R Z5730 u124 124),(R u77 Z1490 77),(R u77 Z1490 77)⟩,⟨(R (R (R (R Z2581 u34 34) u54 54) u58 58) u178 178),(R Z6907 u28 28),(R (R (R (R Z2581 u34 34) u54 54) u58 58) u178 178),(R (R (R (R Z2581 u34 34) u54 54) u58 58) u178 178)⟩,Z4290⟩,⟨⟨Z798,Z5394,Z798,Z798⟩,⟨(R u98 Z1757 98),(R Z5855 u124 124),(R u98 Z1757 98),(R u98 Z1757 98)⟩,⟨Z2856,Z7121,Z2856,Z2856⟩,(R (R Z4789 u12 12) u76 76)⟩⟩,⟨⟨⟨Z35,(R (R Z4897 u12 12) u76 76),Z35,Z35⟩,⟨Z1060,(R (R Z5497 u91 91) u124 124),Z1060,Z1060⟩,⟨Z2036,Z6324,Z2036,Z2036⟩,⟨Z3256,(R Z7668 u104 104),Z3256,Z3256⟩⟩,⟨⟨(R u71 Z322 71),(R Z5053 u117 117),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1223,(R Z5639 u117 117),Z1223,Z1223⟩,⟨(R u43 Z2402 43),Z6672,(R u43 Z2402 43),(R u43 Z2402 43)⟩,Z3642⟩,⟨⟨(R u77 Z629 77),Z5311,(R u77 Z629 77),(R u77 Z629 77)⟩,⟨Z1589,(R Z5752 u124 124),Z1589,Z1589⟩,⟨Z2657,(R Z6969 u116 116),Z2657,Z2657⟩,Z4482⟩,⟨⟨(R u65 Z845 65),(R Z5410 u124 124),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1815 u107 107),Z5956,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2897,(R Z7213 u116 116),Z2897,Z2897⟩,(R (R (R Z4807 u12 12) u76 76) u91 91)⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),(R Z4935 u124 124),(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨Z1105,Z5516,Z1105,Z1105⟩,⟨(R u121 Z2117 121),Z6408,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3353,(R (R Z7739 u28 28) u116 116),Z3353,Z3353⟩⟩,⟨⟨(R u7 Z342 7),(R Z5212 u91 91),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1282 u91 91),Z5665,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R Z2448 u107 107),(R Z6808 u28 28),(R Z2448 u107 107),(R Z2448 u107 107)⟩,Z3756⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),Z5341,(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨Z1638,(R (R Z5784 u117 117) u124 124),Z1638,Z1638⟩,⟨Z2678,(R Z7017 u104 104),Z2678,Z2678⟩,Z4622⟩,⟨⟨(R u84 Z894 84),(R (R Z5429 u91 91) u124 124),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1853,(R Z6022 u116 116),Z1853,Z1853⟩,⟨(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R Z7255 u28 28) u116 116),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩,(R (R Z4833 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u84 Z186 84),(R Z4960 u91 91),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u7 Z1146 7),Z5571,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u43 Z2198 43),Z6484,(R u43 Z2198 43),(R u43 Z2198 43)⟩,⟨Z3412,Z7778,Z3412,Z3412⟩⟩,⟨⟨(R u77 (R u65 Z424 65) 77),(R Z5245 u124 124),(R u77 (R u65 Z424 65) 77),(R u77 (R u65 Z424 65) 77)⟩,⟨Z1353,(R Z5698 u117 117),Z1353,Z1353⟩,⟨(R (R Z2503 u110 110) u128 128),Z6887,(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,(R (R Z4018 u12 12) u76 76)⟩,⟨⟨(R u71 Z740 71),Z5363,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u65 Z1701 65),(R (R Z5833 u117 117) u124 124),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2821 u117 117),Z7082,(R Z2821 u117 117),(R Z2821 u117 117)⟩,(R (R (R Z4749 u12 12) u76 76) u124 124)⟩,⟨⟨(R Z942 u20 20),(R Z5448 u91 91),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R Z1919 u69 69),Z6100,(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7484 u116 116),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,(R (R Z4853 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z4885 u12 12) u76 76) u117 117),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R u84 Z1020 84) u116 116),(R Z5481 u91 91),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R u7 Z1992 7),Z6208,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 (R u121 Z3151 121) 126),(R Z7596 u28 28),(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨(R Z297 u69 69),(R Z5019 u124 124),(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R Z1207 u20 20),Z5609,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R (R (R Z2293 u76 76) u107 107) u124 124),(R Z6584 u104 104),(R (R (R Z2293 u76 76) u107 107) u124 124),(R (R (R Z2293 u76 76) u107 107) u124 124)⟩,⟨Z3519,(R Z7843 u104 104),Z3519,Z3519⟩⟩,⟨⟨(R Z489 u76 76),(R Z5296 u124 124),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨Z1556,Z5735,Z1556,Z1556⟩,⟨(R u98 Z2596 98),Z6942,(R u98 Z2596 98),(R u98 Z2596 98)⟩,(R Z4338 u91 91)⟩,⟨⟨(R Z805 u76 76),Z5398,(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R u98 Z1761 98),(R Z5859 u117 117),(R u98 Z1761 98),(R u98 Z1761 98)⟩,⟨Z2860,(R Z7130 u28 28),Z2860,Z2860⟩,(R (R Z4794 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z4901 u12 12) u76 76) u124 124),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z1074 u69 69) u117 117),(R (R Z5501 u91 91) u124 124),(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,⟨Z2047,(R Z6344 u116 116),Z2047,Z2047⟩,⟨(R Z3260 u128 128),Z7698,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R u71 Z330 71),Z5196,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1228,Z5644,Z1228,Z1228⟩,⟨Z2409,(R Z6704 u116 116),Z2409,Z2409⟩,Z3663⟩,⟨⟨(R u77 Z641 77),(R Z5317 u91 91),(R u77 Z641 77),(R u77 Z641 77)⟩,⟨(R Z1601 u91 91),Z5768,(R Z1601 u91 91),(R Z1601 u91 91)⟩,⟨(R Z2661 u116 116),Z6978,(R Z2661 u116 116),(R Z2661 u116 116)⟩,(R Z4506 u124 124)⟩,⟨⟨(R u65 Z853 65),(R Z5414 u117 117),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1823,Z5976,Z1823,Z1823⟩,⟨Z2908,Z7220,Z2908,Z2908⟩,(R (R (R (R Z4811 u12 12) u76 76) u91 91) u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4939,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1124 u94 94),Z5522,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R Z2131 u107 107),Z6424,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3372,(R Z7753 u28 28),Z3372,Z3372⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z5218 u91 91) u117 117),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),(R Z5685 u124 124),(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨(R Z2452 u107 107),(R (R Z6846 u28 28) u116 116),(R Z2452 u107 107),(R Z2452 u107 107)⟩,Z3799⟩,⟨⟨Z689,Z5347,Z689,Z689⟩,⟨(R (R Z1655 u94 94) u128 128),(R Z5788 u124 124),(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨(R Z2691 u20 20),(R (R Z7029 u104 104) u116 116),(R Z2691 u20 20),(R Z2691 u20 20)⟩,(R Z4666 u124 124)⟩,⟨⟨(R u84 Z902 84),(R Z5433 u91 91),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1877,Z6032,Z1877,Z1877⟩,⟨(R u121 Z2953 121),Z7277,(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R (R Z4837 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4965 u91 91),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1161 71),(R Z5575 u124 124),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2242,Z6500,Z2242,Z2242⟩,⟨Z3425,(R Z7787 u104 104),Z3425,Z3425⟩⟩,⟨⟨(R u77 (R u65 Z431 65) 77),Z5251,(R u77 (R u65 Z431 65) 77),(R u77 (R u65 Z431 65) 77)⟩,⟨(R (R Z1363 u28 28) u155 155),(R (R Z5703 u117 117) u124 124),(R (R Z1363 u28 28) u155 155),(R (R Z1363 u28 28) u155 155)⟩,⟨Z2507,(R Z6891 u28 28),Z2507,Z2507⟩,(R (R Z4031 u12 12) u76 76)⟩,⟨⟨(R u71 Z748 71),(R Z5369 u117 117),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u98 Z1740 98),Z5838,(R u98 Z1740 98),(R u98 Z1740 98)⟩,⟨Z2828,Z7089,Z2828,Z2828⟩,(R (R Z4770 u12 12) u76 76)⟩,⟨⟨(R u84 Z950 84),(R (R Z5452 u91 91) u124 124),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R (R Z1923 u69 69) u117 117),Z6124,(R (R Z1923 u69 69) u117 117),(R (R Z1923 u69 69) u117 117)⟩,⟨(R u57 Z3019 57),Z7518,(R u57 Z3019 57),(R u57 Z3019 57)⟩,(R (R Z4858 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4889 u12 12) u76 76),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1025,(R (R Z5486 u91 91) u124 124),Z1025,Z1025⟩,⟨(R u7 Z1997 7),(R Z6228 u116 116),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 Z3204 126),Z7627,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u7 Z309 7),Z5041,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1212,(R Z5615 u124 124),Z1212,Z1212⟩,⟨(R (R (R (R Z2318 u13 13) u46 46) u61 61) u173 173),Z6632,(R (R (R (R Z2318 u13 13) u46 46) u61 61) u173 173),(R (R (R (R Z2318 u13 13) u46 46) u61 61) u173 173)⟩,⟨Z3545,(R Z7851 u116 116),Z3545,Z3545⟩⟩,⟨⟨(R u43 Z509 43),(R Z5303 u117 117),(R u43 Z509 43),(R u43 Z509 43)⟩,⟨Z1562,Z5740,Z1562,Z1562⟩,⟨Z2619,Z6953,Z2619,Z2619⟩,Z4374⟩,⟨⟨(R Z809 u76 76),Z5402,(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1765,(R Z5863 u117 117),Z1765,Z1765⟩,⟨(R Z2873 u117 117),(R Z7153 u104 104),(R Z2873 u117 117),(R Z2873 u117 117)⟩,(R (R Z4798 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4922 u91 91),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1079,(R (R Z5505 u91 91) u117 117),Z1079,Z1079⟩,⟨Z2055,(R Z6364 u28 28),Z2055,Z2055⟩,⟨Z3319,(R Z7723 u104 104),Z3319,Z3319⟩⟩,⟨⟨Z334,Z5202,Z334,Z334⟩,⟨(R u57 Z1242 57),(R (R Z5648 u117 117) u124 124),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2425,(R Z6738 u28 28),Z2425,Z2425⟩,Z3690⟩,⟨⟨(R u77 (R Z649 u69 69) 77),(R Z5322 u91 91),(R u77 (R Z649 u69 69) 77),(R u77 (R Z649 u69 69) 77)⟩,⟨(R Z1605 u91 91),(R Z5772 u124 124),(R Z1605 u91 91),(R Z1605 u91 91)⟩,⟨Z2665,(R Z6987 u104 104),Z2665,Z2665⟩,Z4550⟩,⟨⟨Z864,(R Z5419 u91 91),Z864,Z864⟩,⟨Z1827,(R Z5992 u28 28),Z1827,Z1827⟩,⟨(R (R (R Z2929 u104 104) u116 116) u128 128),(R Z7243 u104 104),(R (R (R Z2929 u104 104) u116 116) u128 128),(R (R (R Z2929 u104 104) u116 116) u128 128)⟩,(R (R Z4820 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4946,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1129,(R Z5549 u124 124),Z1129,Z1129⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),(R Z6444 u116 116),(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,⟨Z3378,(R Z7763 u28 28),Z3378,Z3378⟩⟩,⟨⟨(R u71 Z368 71),(R Z5231 u117 117),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1322,Z5690,Z1322,Z1322⟩,⟨Z2461,Z6865,Z2461,Z2461⟩,Z3824⟩,⟨⟨(R u7 Z713 7),Z5353,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1659,Z5820,Z1659,Z1659⟩,⟨(R (R (R Z2743 u54 54) u61 61) u181 181),(R Z7036 u116 116),(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R (R Z2743 u54 54) u61 61) u181 181)⟩,(R (R Z4738 u12 12) u76 76)⟩,⟨⟨(R u84 Z906 84),(R Z5438 u91 91),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1888,Z6052,Z1888,Z1888⟩,⟨(R u121 Z2957 121),(R Z7444 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R (R Z4843 u12 12) u76 76)⟩⟩,⟨⟨⟨Z268,(R Z4989 u124 124),Z268,Z268⟩,⟨(R u71 Z1169 71),Z5580,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u43 Z2247 43),Z6524,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3470,(R Z7792 u116 116),Z3470,Z3470⟩⟩,⟨⟨Z459,Z5269,Z459,Z459⟩,⟨Z1447,(R Z5707 u124 124),Z1447,Z1447⟩,⟨(R u121 Z2535 121),(R Z6896 u104 104),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z4074⟩,⟨⟨Z774,Z5375,Z774,Z774⟩,⟨(R u98 Z1746 98),(R Z5843 u117 117),(R u98 Z1746 98),(R u98 Z1746 98)⟩,⟨Z2834,(R Z7097 u28 28),Z2834,Z2834⟩,(R (R Z4774 u12 12) u76 76)⟩,⟨⟨(R u84 Z998 84),(R Z5458 u91 91),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R (R (R (R Z1949 u34 34) u46 46) u54 54) u166 166),Z6136,(R (R (R (R Z1949 u34 34) u46 46) u54 54) u166 166),(R (R (R (R Z1949 u34 34) u46 46) u54 54) u166 166)⟩,⟨(R u57 Z3029 57),(R Z7550 u116 116),(R u57 Z3029 57),(R u57 Z3029 57)⟩,(R (R Z4863 u12 12) u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29649 ok29649)
