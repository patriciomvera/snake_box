import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s29911 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1117012563684425818) (lf 90117) (lf 90117)) (node (lf 1368227) (lf 12482953274) (lf 1368227) (lf 1368227)) (node (lf 99740291233317385788735498) (lf 134700241584150) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1859795) (lf 972865486348091412) (lf 1859795) (lf 1859795))) (node (node (lf 352267) (lf 125351037157400) (lf 352267) (lf 352267)) (node (lf 7449485359) (lf 954875276960628812) (lf 7449485359) (lf 7449485359)) (node (lf 14295916691) (lf 134701315325990) (lf 14295916691) (lf 14295916691)) (node (lf 3277079) (lf 882793494874718240) (lf 3277079) (lf 3277079))) (node (node (lf 1812111379) (lf 1008892084881113116) (lf 1812111379) (lf 1812111379)) (node (lf 12416508055) (lf 15435874390) (lf 12416508055) (lf 12416508055)) (node (lf 122610245066955) (lf 134706147213382) (lf 122610245066955) (lf 122610245066955)) (lf 85771235328024)) (node (node (lf 2214846487) (lf 7822320306140008218676) (lf 2214846487) (lf 2214846487)) (node (lf 13624713411) (lf 1130514566271811592) (lf 13624713411) (lf 13624713411)) (node (lf 57731273498697) (lf 909801896486158344) (lf 57731273498697) (lf 57731273498697)) (lf 918836587893719098))) (node (node (node (lf 1138823) (lf 868363) (lf 1138823) (lf 1138823)) (node (lf 101166882275492) (lf 136351925076026) (lf 101166882275492) (lf 101166882275492)) (node (lf 15906480331) (lf 134700510019610) (lf 15906480331) (lf 15906480331)) (node (lf 66528373178456) (lf 107756837699604) (lf 66528373178456) (lf 66528373178456))) (node (node (lf 95118293049477) (lf 1117019159478976536) (lf 95118293049477) (lf 95118293049477)) (node (lf 16040583343) (lf 126457528238156) (lf 16040583343) (lf 16040583343)) (node (lf 52232775720983) (lf 138000118644778) (lf 52232775720983) (lf 52232775720983)) (node (lf 3260711) (lf 855785095410728998) (lf 3260711) (lf 3260711))) (node (node (lf 1237015) (lf 1035913683316555804) (lf 1237015) (lf 1237015)) (node (lf 16711622837) (lf 9150612004428334268512) (lf 16711622837) (lf 16711622837)) (node (lf 123160269373646) (lf 630578715964833800) (lf 123160269373646) (lf 123160269373646)) (lf 126452897726488)) (node (node (lf 53330676293657) (lf 8855392017465150701620) (lf 53330676293657) (lf 53330676293657)) (node (lf 125907840311491) (lf 1103478675124649996) (lf 125907840311491) (lf 125907840311491)) (node (lf 16175177933) (lf 882782497342128140) (lf 16175177933) (lf 16175177933)) (lf 954873081225707592))) (node (node (node (lf 1409392645) (lf 954857684640038936) (lf 1409392645) (lf 1409392645)) (node (lf 90068884532267569981440010) (lf 131954281152576) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1958095) (lf 1103500666699710496) (lf 1958095) (lf 1958095)) (node (lf 3195139) (lf 6494019608349008805910) (lf 3195139) (lf 3195139))) (node (node (lf 647199) (lf 9150359765465805717532) (lf 647199) (lf 647199)) (node (lf 11879686289) (lf 119860995244116) (lf 11879686289) (lf 11879686289)) (node (lf 48934106505241) (lf 16443179078) (lf 48934106505241) (lf 48934106505241)) (node (lf 3309887) (lf 999900284157935664) (lf 3309887) (lf 3309887))) (node (node (lf 1269787) (lf 837764095804915756) (lf 1269787) (lf 1269787)) (node (lf 1126004372998013082) (lf 136354743648356) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 15504023779) (lf 7969669054559328321544) (lf 15504023779) (lf 15504023779)) (lf 1026906486007955484)) (node (node (lf 2617548835) (lf 9150593965840568942644) (lf 2617548835) (lf 2617548835)) (node (lf 8412670172896167501956) (lf 134700912082964) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 1080995317645164718) (lf 7969687071156861091852) (lf 1080995317645164718) (lf 1080995317645164718)) (lf 1026932874287022156))) (node (node (node (lf 581639) (lf 109956934729752) (lf 581639) (lf 581639)) (node (lf 26391299260428) (lf 119860189937736) (lf 26391299260428) (lf 26391299260428)) (node (lf 16175079625) (lf 134701181108260) (lf 16175079625) (lf 16175079625)) (node (lf 3178765) (lf 999900282681540634) (lf 3178765) (lf 3178765))) (node (node (lf 3288473613) (lf 8043645193033766928412) (lf 3288473613) (lf 3288473613)) (node (lf 1466531) (lf 131955623329876) (lf 1466531) (lf 1466531)) (node (lf 123709622493385) (lf 138001460822078) (lf 123709622493385) (lf 123709622493385)) (node (lf 3178841) (lf 999906876395864132) (lf 3178841) (lf 3178841))) (node (node (lf 981886983751221386) (lf 9150593961442522431532) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 4362584112) (lf 1130488177992351752) (lf 4362584112) (lf 4362584112)) (node (lf 1099004218327990436) (lf 747672311913824264) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 864790093830291508)) (node (node (lf 15369281699) (lf 7527136375461634375738) (lf 15369281699) (lf 15369281699)) (node (lf 48933166948361) (lf 16442523668) (lf 48933166948361) (lf 48933166948361)) (node (lf 811091) (lf 101164465848332) (lf 811091) (lf 811091)) (lf 123154631229526)))) (node (node (node (node (lf 155659) (lf 123154631311456) (lf 155659) (lf 155659)) (node (lf 15503515811) (lf 8412724206189379584058) (lf 15503515811) (lf 15503515811)) (node (lf 8043708269824413548682) (lf 1130493676758532122) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 2040053) (lf 792723697592205332) (lf 2040053) (lf 2040053))) (node (node (lf 1400971) (lf 704536) (lf 1400971) (lf 1400971)) (node (lf 4228243495) (lf 13690912844) (lf 4228243495) (lf 4228243495)) (node (lf 1744981) (lf 1103478677137915946) (lf 1744981) (lf 1744981)) (node (lf 3195163) (lf 828753601907441700) (lf 3195163) (lf 3195163))) (node (node (lf 14161207443) (lf 8486484144393913319452) (lf 14161207443) (lf 14161207443)) (node (lf 12819161239) (lf 16107044950) (lf 12819161239) (lf 12819161239)) (node (lf 1126021967331868826) (lf 134703731245130) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 109960491499544)) (node (node (lf 4228112411) (lf 7822338320538517733428) (lf 4228112411) (lf 4228112411)) (node (lf 1017928978064244931) (lf 134699302060040) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 66528037642341) (lf 1071931485487415304) (lf 66528037642341) (lf 66528037642341)) (lf 1008908580441292858))) (node (node (node (lf 1204363) (lf 16643981323) (lf 1204363) (lf 1204363)) (node (lf 101166882259080) (lf 9150539929242110165056) (lf 101166882259080) (lf 101166882259080)) (node (lf 13758931085) (lf 1103473178908606496) (lf 13758931085) (lf 13758931085)) (node (lf 136905775325369) (lf 6979895316) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 7526974222789667537028) (lf 868376) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 35737416605713) (lf 131955086458956) (lf 35737416605713) (lf 35737416605713)) (node (lf 65427317907527) (lf 1130507971886301232) (lf 65427317907527) (lf 65427317907527)) (node (lf 3195179) (lf 972878685722574886) (lf 3195179) (lf 3195179))) (node (node (lf 10256777031044682629126) (lf 1116978477548781596) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 12953526453) (lf 15033253984) (lf 12953526453) (lf 12953526453)) (node (lf 53332690018337) (lf 630578719320277000) (lf 53332690018337) (lf 53332690018337)) (lf 131950724382744)) (node (node (lf 87046201075363972919820304) (lf 1008905279020646452) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 125908377215173) (lf 1130507969470382092) (lf 125908377215173) (lf 125908377215173)) (node (lf 15906480301) (lf 999876089398591500) (lf 15906480301) (lf 15906480301)) (lf 981894679258415176))) (node (node (node (lf 4630814725) (lf 900818886352863256) (lf 4630814725) (lf 4630814725)) (node (lf 6862972516324592599178) (lf 954873077937373256) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 13893214409) (lf 1130534359092019232) (lf 13893214409) (lf 13893214409)) (node (lf 3260675) (lf 882787997316579350) (lf 3260675) (lf 3260675))) (node (node (lf 1187975) (lf 8412526031313100505116) (lf 1187975) (lf 1187975)) (node (lf 132503030833297) (lf 9150593983432754987092) (lf 132503030833297) (lf 132503030833297)) (node (lf 53332287332377) (lf 134704671424600) (lf 53332287332377) (lf 53332287332377)) (node (lf 3342661) (lf 118759604551750) (lf 3342661) (lf 3342661))) (node (node (lf 50031738707987) (lf 9150485875051465343020) (lf 50031738707987) (lf 50031738707987)) (node (lf 35738356244511) (lf 131956831289446) (lf 35738356244511) (lf 35738356244511)) (node (lf 15504007331) (lf 7231844327605877866504) (lf 15504007331) (lf 15504007331)) (lf 1080949681804935196)) (node (node (lf 11476967587) (lf 8855464075059188760628) (lf 11476967587) (lf 11476967587)) (node (lf 98531217785703672605851654) (lf 137999849668628) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1974385) (lf 7969714092754625363980) (lf 1974385) (lf 1974385)) (lf 1008922874092453972))) (node (node (node (lf 1122313) (lf 13422362648) (lf 1122313) (lf 1122313)) (node (lf 97318390243469) (lf 8855464086054305038408) (lf 97318390243469) (lf 97318390243469)) (node (lf 1080987069697327304) (lf 1130500274633703462) (lf 1080987069697327304) (lf 1080987069697327304)) (node (lf 3162383) (lf 747685503771656224) (lf 3162383) (lf 3162383))) (node (node (lf 9731940489) (lf 900805694495195164) (lf 9731940489) (lf 9731940489)) (node (lf 1482805) (lf 1117012562409111638) (lf 1482805) (lf 1482805)) (node (lf 1117015867454554312) (lf 1103500669115629636) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 3277151)) (node (node (lf 15944730714125) (lf 125355869110316) (lf 15944730714125) (lf 15944730714125)) (node (lf 106115691389089) (lf 1103473177297993736) (lf 106115691389089) (lf 106115691389089)) (node (lf 61029942616135) (lf 792708305905909768) (lf 61029942616135) (lf 61029942616135)) (lf 98965106901044)) (node (node (lf 15369347237) (lf 105565599039546) (lf 15369347237) (lf 15369347237)) (node (lf 14564270277) (lf 1130491477466808342) (lf 14564270277) (lf 14564270277)) (node (lf 2023669) (lf 720658405899026452) (lf 2023669) (lf 2023669)) (lf 131950455947350)))) (node (node (node (node (lf 548883) (lf 1117018060974129252) (lf 548883) (lf 548883)) (node (lf 12416589991) (lf 9150611983537613340730) (lf 12416589991) (lf 12416589991)) (node (lf 981897982089117834) (lf 138001058578458) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 2023543) (lf 101166478606356) (lf 2023543) (lf 2023543))) (node (node (lf 42334217805837) (lf 1035951066443415576) (lf 42334217805837) (lf 42334217805837)) (node (lf 11879702695) (lf 8486529206778466173004) (lf 11879702695) (lf 11879702695)) (node (lf 46734747664404) (lf 1130507971483648042) (lf 46734747664404) (lf 46734747664404)) (node (lf 3178785) (lf 7969786163542802956324) (lf 3178785) (lf 3178785))) (node (node (lf 46732801122323) (lf 8412724189696705167388) (lf 46732801122323) (lf 46732801122323)) (node (lf 855785096216887446) (lf 125358956118106) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 53332690034775) (lf 134704670769240) (lf 53332690034775) (lf 53332690034775)) (lf 116557561364504)) (node (node (lf 6375858207) (lf 9150503893848021368884) (lf 6375858207) (lf 6375858207)) (node (lf 55530505183301) (lf 137998104690700) (lf 55530505183301) (lf 55530505183301)) (node (lf 13282196226605860044900) (lf 693631310173995020) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 1116994971498381370))) (node (node (node (lf 1597587) (lf 900805692213133336) (lf 1597587) (lf 1597587)) (node (lf 58826892337187) (lf 119859653066816) (lf 58826892337187) (lf 58826892337187)) (node (lf 5302214727) (lf 134702523744288) (lf 5302214727) (lf 5302214727)) (node (lf 1121531563521802424) (lf 720658408449245206) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 139275) (lf 6641602571436743295004) (lf 139275) (lf 139275)) (node (lf 11215908654132681342992) (lf 1035944469373567060) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 53332287348821) (lf 1103500667773452336) (lf 53332287348821) (lf 53332287348821)) (node (lf 3211569) (lf 828759099868315690) (lf 3211569) (lf 3211569))) (node (node (lf 48929945346069) (lf 7527082324569524437036) (lf 48929945346069) (lf 48929945346069)) (node (lf 34638576115739) (lf 1035953265735155812) (lf 34638576115739) (lf 34638576115739)) (node (lf 15101321433) (lf 882780298318872584) (lf 15101321433) (lf 15101321433)) (lf 774704907143184412)) (node (node (lf 123708011454621) (lf 1116991671688151092) (lf 123708011454621) (lf 123708011454621)) (node (lf 117111747289221) (lf 1103500665357533196) (lf 117111747289221) (lf 117111747289221)) (node (lf 62129856929871) (lf 6272568601973985820684) (lf 62129856929871) (lf 62129856929871)) (lf 1035937874518523976))) (node (node (node (lf 11074117765) (lf 1035926877187244056) (lf 11074117765) (lf 11074117765)) (node (lf 837765199679471754) (lf 116561655005256) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 16174932169) (lf 1103478676735262756) (lf 16174932169) (lf 16174932169)) (node (lf 3326211) (lf 82470351978518) (lf 3326211) (lf 3326211))) (node (node (lf 1695883) (lf 9150395794262824747036) (lf 1695883) (lf 1695883)) (node (lf 132504104607889) (lf 9150611997831264501844) (lf 132504104607889) (lf 132504104607889)) (node (lf 66526963769417) (lf 134706147819630) (lf 66526963769417) (lf 66526963769417)) (node (lf 3260743) (lf 118759604682840) (lf 3260743) (lf 3260743))) (node (node (lf 85232590957989897410068490) (lf 8043735273822407524396) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1432179320012783646) (lf 16643981418) (lf 1432179320012783646) (lf 1432179320012783646)) (node (lf 57181383442500) (lf 6272631650169745866760) (lf 57181383442500) (lf 57181383442500)) (lf 837764092583575559)) (node (node (lf 12013887651) (lf 9150620987438333214772) (lf 12013887651) (lf 12013887651)) (node (lf 1646665) (lf 16443179028) (lf 1646665) (lf 1646665)) (node (lf 7584153648) (lf 828755799320117260) (lf 7584153648) (lf 7584153648)) (lf 1080980467862077524))) (node (node (node (lf 9740205143286557491204) (lf 981901273039798296) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1062946280693907620) (lf 8855473093253559795784) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1080987069697294480) (lf 1103489671985922086) (lf 1080987069697294480) (lf 1080987069697294480)) (node (lf 3293455) (lf 7969786161343779700768) (lf 3293455) (lf 3293455))) (node (node (lf 10805715081) (lf 918820093004709916) (lf 10805715081) (lf 10805715081)) (node (lf 29140413874196) (lf 1080987063388209238) (lf 29140413874196) (lf 29140413874196)) (node (lf 136354476007624) (lf 138001863475268) (lf 136354476007624) (lf 136354476007624)) (lf 3244399)) (node (node (lf 17594132365324) (lf 9150666019036560490540) (lf 17594132365324) (lf 17594132365324)) (node (lf 106115624272032) (lf 1130500272620437512) (lf 106115624272032) (lf 106115624272032)) (node (lf 135255904018658) (lf 972878683709308936) (lf 135255904018658) (lf 135255904018658)) (lf 1035926879670681652)) (node (node (lf 125906229436549) (lf 109963645616186) (lf 125906229436549) (lf 125906229436549)) (node (lf 118760746287240) (lf 134702523662358) (lf 118760746287240) (lf 118760746287240)) (node (lf 2007219) (lf 101165404733460) (lf 2007219) (lf 2007219)) (lf 1106006)))) (node (node (node (node (lf 1138821) (lf 15436144742) (lf 1138821) (lf 1138821)) (node (lf 11879620745) (lf 126456320278586) (lf 11879620745) (lf 11879620745)) (node (lf 5167988748) (lf 137999044624410) (lf 5167988748) (lf 5167988748)) (node (lf 16712130791) (lf 111063023042580) (lf 16712130791) (lf 16712130791))) (node (node (lf 81000834017453136398098442) (lf 1080989262411497496) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 12819226795) (lf 125358016593996) (lf 12819226795) (lf 12819226795)) (node (lf 134154915848402) (lf 1130514568553513002) (lf 134154915848402) (lf 134154915848402)) (node (lf 3227941) (lf 1071957877390688292) (lf 3227941) (lf 3227941))) (node (node (lf 46732801155093) (lf 8486529180390187106332) (lf 46732801155093) (lf 46732801155093)) (node (lf 1107989974287171734) (lf 14630600794) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 12913148743045081579550) (lf 138003608305758) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 123154362794008)) (node (node (lf 53328528777241) (lf 8265096207105371308084) (lf 53328528777241) (lf 53328528777241)) (node (lf 97926681115941660810297348) (lf 1130493675819008012) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 60480320979018) (lf 765688905285664780) (lf 60480320979018) (lf 60480320979018)) (lf 105562445267008))) (node (node (node (lf 872488965) (lf 1080949679992307736) (lf 872488965) (lf 872488965)) (node (lf 58827831861283) (lf 126456722931776) (lf 58827831861283) (lf 58827831861283)) (node (lf 7449731143) (lf 1130511269347491872) (lf 7449731143) (lf 7449731143)) (node (lf 2056429) (lf 828753600967917590) (lf 2056429) (lf 2056429))) (node (node (lf 647185) (lf 8264916049926136627228) (lf 647185) (lf 647185)) (node (lf 12953460911) (lf 8265123246295321624660) (lf 12953460911) (lf 12953460911)) (node (lf 53332287348809) (lf 138000521297968) (lf 53332287348809) (lf 53332287348809)) (node (lf 3162431) (lf 101166479114282) (lf 3162431) (lf 3162431))) (node (node (lf 18143619751945) (lf 9150395803058917769260) (lf 18143619751945) (lf 18143619751945)) (node (lf 105015911211163) (lf 1117018059967381604) (lf 105015911211163) (lf 105015911211163)) (node (lf 123709958062240) (lf 5903633718300100444168) (lf 123709958062240) (lf 123709958062240)) (lf 954848892238331932)) (node (node (lf 123158188531868) (lf 9150566944242804670516) (lf 123158188531868) (lf 123158188531868)) (node (lf 7822338331541218279556) (lf 1130534357749841932) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 132507192058063) (lf 6125012663782550487052) (lf 132507192058063) (lf 132507192058063)) (lf 1117002667811340360))) (node (node (node (lf 1105927) (lf 102261695397912) (lf 1105927) (lf 1105927)) (node (lf 24741897609229) (lf 1117002666804428872) (lf 24741897609229) (lf 24741897609229)) (node (lf 13758963857) (lf 1130507971080994852) (lf 13758963857) (lf 13758963857)) (node (lf 3227913) (lf 7969714100451206758426) (lf 3227913) (lf 3227913))) (node (node (lf 927837190414745734) (lf 837755299711893532) (lf 927837190414745734) (lf 927837190414745734)) (node (lf 3959840803) (lf 126458065109076) (lf 3959840803) (lf 3959840803)) (node (lf 103972048137830297584173128) (lf 1130514569895690302) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (node (lf 3195211) (lf 130854232637544) (lf 3195211) (lf 3195211))) (node (node (lf 120409073868947) (lf 94565114232876) (lf 120409073868947) (lf 120409073868947)) (node (lf 12819325103) (lf 134699301371912) (lf 12819325103) (lf 12819325103)) (node (lf 125909316706469) (lf 828753600028393480) (lf 125909316706469) (lf 125909316706469)) (lf 94567328989228)) (node (node (lf 29140078338083) (lf 9150666023434607001652) (lf 29140078338083) (lf 29140078338083)) (node (lf 57730333745223) (lf 134703328296980) (lf 57730333745223) (lf 57730333745223)) (node (lf 132507124990128) (lf 828759097855049740) (lf 132507124990128) (lf 132507124990128)) (lf 14228185172))) (node (node (node (lf 13490069641) (lf 1080980466318344216) (lf 13490069641) (lf 13490069641)) (node (lf 1433647) (lf 13422641224) (lf 1433647) (lf 1433647)) (node (lf 6107603027) (lf 1130514568285077542) (lf 6107603027) (lf 6107603027)) (node (lf 3227925) (lf 999900283084193824) (lf 3227925) (lf 3227925))) (node (node (lf 1319057) (lf 8486457122796149047324) (lf 1319057) (lf 1319057)) (node (lf 134152566751396) (lf 125351439925334) (lf 134152566751396) (lf 134152566751396)) (node (lf 50033349713947) (lf 138003205521478) (lf 50033349713947) (lf 50033349713947)) (lf 3252619)) (node (node (lf 87971467575436) (lf 837768493851426868) (lf 87971467575436) (lf 87971467575436)) (node (lf 1597507) (lf 1103489669972656136) (lf 1597507) (lf 1597507)) (node (lf 135255904018598) (lf 882780298453483528) (lf 135255904018598) (lf 135255904018598)) (lf 1080962875944468532)) (node (node (lf 10847144907794593103878) (lf 9150539925943575281722) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 58829979639883) (lf 137998776188950) (lf 58829979639883) (lf 58829979639883)) (node (lf 2023603) (lf 765699900402040852) (lf 2023603) (lf 2023603)) (lf 1026940571136852058))))) (node (node (node (node (node (lf 155653) (lf 14630838362) (lf 155653) (lf 155653)) (node (lf 15503515811) (lf 8412697184591615311930) (lf 15503515811) (lf 15503515811)) (node (lf 120410416455883) (lf 137998776467478) (lf 120410416455883) (lf 120410416455883)) (node (lf 1859763) (lf 999887084514967572) (lf 1859763) (lf 1859763))) (node (node (lf 614411) (lf 126450683002904) (lf 614411) (lf 614411)) (node (lf 3154468903) (lf 8486457149184428113996) (lf 3154468903) (lf 3154468903)) (node (lf 14698569923) (lf 137999850209318) (lf 14698569923) (lf 14698569923)) (node (lf 3293463) (lf 972865486348402720) (lf 3293463) (lf 3293463))) (node (node (lf 1812127763) (lf 1026906483659030556) (lf 1812127763) (lf 1812127763)) (node (lf 16577405079) (lf 136347495776342) (lf 16577405079) (lf 16577405079)) (node (lf 122610245001371) (lf 138004682096710) (lf 122610245001371) (lf 122610245001371)) (lf 94567328481304)) (node (node (lf 4228128799) (lf 8265042163909842763828) (lf 4228128799) (lf 4228128799)) (node (lf 14161584323) (lf 1103500665089097736) (lf 14161584323) (lf 14161584323)) (node (lf 66528037642343) (lf 972852292208869384) (lf 66528037642343) (lf 66528037642343)) (lf 954865384912748602))) (node (node (node (lf 1204359) (lf 1138794) (lf 1204359) (lf 1204359)) (node (lf 96768164659336) (lf 109964048269376) (lf 96768164659336) (lf 96768164659336)) (node (lf 13758980237) (lf 137999044902938) (lf 13758980237) (lf 13758980237)) (node (lf 8121139304) (lf 107759119400980) (lf 8121139304) (lf 8121139304))) (node (node (lf 112710479093893) (lf 15435874328) (lf 112710479093893) (lf 112710479093893)) (node (lf 8781505959783715651750) (lf 1117004865827848268) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 48934106488855) (lf 1130534359763107882) (lf 48934106488855) (lf 48934106488855)) (node (lf 3309863) (lf 882806693175001126) (lf 3309863) (lf 3309863))) (node (node (lf 10256524826167014998022) (lf 8855473069064303984668) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 1581241) (lf 125359358771296) (lf 1581241) (lf 1581241)) (node (lf 15034212558) (lf 6051162634893771505672) (lf 15034212558) (lf 15034212558)) (lf 126453166161944)) (node (node (lf 53330676293649) (lf 9150539922645040398388) (lf 53330676293649) (lf 53330676293649)) (node (lf 125908377182403) (lf 1130500272888872972) (lf 125908377182403) (lf 125908377182403)) (node (lf 16175177901) (lf 76970511728652) (lf 16175177901) (lf 16175177901)) (lf 954873081494143048))) (node (node (node (lf 2483134469) (lf 94563771711512) (lf 2483134469) (lf 2483134469)) (node (lf 102816082665643) (lf 136352327729216) (lf 102816082665643) (lf 102816082665643)) (node (lf 14966972619) (lf 1130525562998865952) (lf 14966972619) (lf 14966972619)) (node (lf 3219847) (lf 972878684648833046) (lf 3219847) (lf 3219847))) (node (node (lf 647215) (lf 7379508363183486566428) (lf 647215) (lf 647215)) (node (lf 16174686381) (lf 8412724220483030745172) (lf 16174686381) (lf 16174686381)) (node (lf 66526426882073) (lf 16845832262) (lf 66526426882073) (lf 66526426882073)) (node (lf 3350935) (lf 101166881767472) (lf 3350935) (lf 3350935))) (node (node (lf 50029725442067) (lf 102266124582956) (lf 50029725442067) (lf 50029725442067)) (node (lf 1126002723126591642) (lf 1080990361923174502) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 15369789635) (lf 8191029983444245594120) (lf 15369789635) (lf 15369789635)) (lf 1026906486276390940)) (node (node (lf 2885984291) (lf 123157382692916) (lf 2885984291) (lf 2885984291)) (node (lf 56630151028807) (lf 137999446966292) (lf 56630151028807) (lf 56630151028807)) (node (lf 131957436039342) (lf 6272613637970259607564) (lf 131957436039342) (lf 131957436039342)) (lf 1117004867103031372))) (node (node (node (lf 1122439) (lf 1008916274136809496) (lf 1122439) (lf 1122439)) (node (lf 97318390292645) (lf 9150593976835685220424) (lf 97318390292645) (lf 97318390292645)) (node (lf 15101141137) (lf 137999715991588) (lf 15101141137) (lf 15101141137)) (node (lf 3195149) (lf 101165405372442) (lf 3195149) (lf 3195149))) (node (node (lf 2214731785) (lf 9150449837458353291292) (lf 2214731785) (lf 2214731785)) (node (lf 1466515) (lf 136353669906516) (lf 1466515) (lf 1466515)) (node (lf 136904298930389) (lf 1130534361105285182) (lf 136904298930389) (lf 136904298930389)) (node (lf 3227993) (lf 999917870841004102) (lf 3227993) (lf 3227993))) (node (node (lf 1286173) (lf 8486529189186280128556) (lf 1286173) (lf 1286173)) (node (lf 4362584096) (lf 1130491476527284232) (lf 4362584096) (lf 4362584096)) (node (lf 9003074083391570215076) (lf 6494019600652427411464) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 900818890849321012)) (node (node (lf 125905692565667) (lf 864793388808405050) (lf 125905692565667) (lf 125905692565667)) (node (lf 57729259970569) (lf 16845176852) (lf 57729259970569) (lf 57729259970569)) (node (lf 811059) (lf 1071957875780075532) (lf 811059) (lf 811059)) (lf 125353386082390)))) (node (node (node (node (lf 286731) (lf 1117015861950873696) (lf 286731) (lf 286731)) (node (lf 11879637157) (lf 1008908578226700346) (lf 11879637157) (lf 11879637157)) (node (lf 927853687049044106) (lf 1130494776270176282) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 2007269) (lf 90164651393044) (lf 2007269) (lf 2007269))) (node (node (lf 1663115) (lf 1117012562409111576) (lf 1663115) (lf 1663115)) (node (lf 7449468967) (lf 9150566957436944203852) (lf 7449468967) (lf 7449468967)) (node (lf 48933972254741) (lf 1130500274902138922) (lf 48933972254741) (lf 48933972254741)) (node (lf 3244315) (lf 828755800930730020) (lf 3244315) (lf 3244315))) (node (node (lf 12013756563) (lf 981870487788011548) (lf 12013756563) (lf 12013756563)) (node (lf 16577454247) (lf 16643981398) (lf 16577454247) (lf 16577454247)) (node (lf 1126021967331803290) (lf 138002266128458) (lf 1126021967331803290) (lf 1126021967331803290)) (lf 112159246352408)) (node (node (lf 6375596059) (lf 918833285802065972) (lf 6375596059) (lf 6375596059)) (node (lf 1613893) (lf 137997836943368) (lf 1613893) (lf 1613893)) (node (lf 62129454227529) (lf 972852293282758664) (lf 62129454227529) (lf 62129454227529)) (lf 1026922978950807610))) (node (node (node (lf 1335435) (lf 16644137080) (lf 1335435) (lf 1335435)) (node (lf 1400875) (lf 116561118134336) (lf 1400875) (lf 1400875)) (node (lf 15906480269) (lf 1130494776672829472) (lf 15906480269) (lf 15906480269)) (node (lf 136905708437720) (lf 118754235842580) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 7527046280383705464964) (lf 1117024657037197336) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 62126769446957) (lf 136353133035596) (lf 62126769446957) (lf 62126769446957)) (node (lf 52232641372183) (lf 1130511270421233712) (lf 52232641372183) (lf 52232641372183)) (node (lf 3244331) (lf 999900283486847014) (lf 3244331) (lf 3244331))) (node (node (lf 10134634630) (lf 10469851164) (lf 10134634630) (lf 10134634630)) (node (lf 16711622837) (lf 9150666047623862812768) (lf 16711622837) (lf 16711622837)) (node (lf 6510329944) (lf 675614712372822024) (lf 6510329944) (lf 6510329944)) (lf 136348502523928)) (node (node (lf 87046201075363972919787536) (lf 1026919677798563892) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 117111478853765) (lf 134699570216972) (lf 117111478853765) (lf 117111478853765)) (node (lf 1080994217999302828) (lf 76972793430028) (lf 1080994217999302828) (lf 1080994217999302828)) (lf 1008916276754251848))) (node (node (node (lf 9463472261) (lf 98961818288152) (lf 9463472261) (lf 9463472261)) (node (lf 783720904639398026) (lf 8043735289215570313288) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 15101190349) (lf 1130494776941264932) (lf 15101190349) (lf 15101190349)) (node (lf 3285391) (lf 909809593067552790) (lf 3285391) (lf 3285391))) (node (node (lf 1433745) (lf 8486313007608072929308) (lf 1433745) (lf 1433745)) (node (lf 12953460881) (lf 123159530176596) (lf 12953460881) (lf 12953460881)) (node (lf 66526426865737) (lf 138003206307928) (lf 66526426865737) (lf 66526426865737)) (node (lf 3162439) (lf 12348883014) (lf 3162439) (lf 3162439))) (node (node (lf 85231410240267290920763402) (lf 109962706092076) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 11732417495893935505438) (lf 136354877866086) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 1035953273856082082) (lf 720650711867850760) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 1116978478555529244)) (node (node (lf 12013838499) (lf 9150611980239078457396) (lf 12013838499) (lf 12013838499)) (node (lf 98531217821732469624815622) (lf 138000118136852) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 62129856913457) (lf 7969732107153134878732) (lf 62129856913457) (lf 62129856913457)) (lf 1026937272333533268))) (node (node (node (lf 9739988966106397196292) (lf 1117004865827602456) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 130304007577741) (lf 9150611991234194735176) (lf 130304007577741) (lf 130304007577741)) (node (lf 1008919579920498832) (lf 134702523793446) (lf 1008919579920498832) (lf 1008919579920498832)) (node (lf 3211535) (lf 7969741125347505913888) (lf 3211535) (lf 3211535))) (node (node (lf 10805715085) (lf 109961632350236) (lf 10805715085) (lf 10805715085)) (node (lf 29140480991253) (lf 14630469718) (lf 29140480991253) (lf 29140480991253)) (node (lf 123159866671304) (lf 1130522266879852612) (lf 123159866671304) (lf 123159866671304)) (lf 3318163)) (node (node (lf 18143888187405) (lf 1035922479409578028) (lf 18143888187405) (lf 18143888187405)) (node (lf 106115691323553) (lf 1130494775062216712) (lf 106115691323553) (lf 106115691323553)) (node (lf 61029942616103) (lf 792708308187611144) (lf 61029942616103) (lf 61029942616103)) (lf 981883684142137396)) (node (node (lf 15369412773) (lf 7822320309438543102010) (lf 15369412773) (lf 15369412773)) (node (lf 13490495625) (lf 1130494776001740822) (lf 13490495625) (lf 13490495625)) (node (lf 2056437) (lf 101165136265236) (lf 2056437) (lf 2056437)) (lf 131950724382806)))) (node (node (node (node (lf 548899) (lf 15301927012) (lf 548899) (lf 548899)) (node (lf 11879637129) (lf 125356808634426) (lf 11879637129) (lf 11879637129)) (node (lf 1679437) (lf 1130507970409906202) (lf 1679437) (lf 1679437)) (node (lf 8121147495) (lf 101166881308692) (lf 8121147495) (lf 8121147495))) (node (node (lf 80999653353768227677749252) (lf 1117015860944044056) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12819243183) (lf 1026932872340865100) (lf 12819243183) (lf 12819243183)) (node (lf 48384216432660) (lf 1130511270018580522) (lf 48384216432660) (lf 48384216432660)) (node (lf 3211553) (lf 792723701350400036) (lf 3211553) (lf 3211553))) (node (node (lf 29139004497941) (lf 1008892085552283676) (lf 29139004497941) (lf 29139004497941)) (node (lf 1107989974287270054) (lf 1035947768177016922) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 105784551419033653416149022) (lf 1103512765085892696) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 9060401176)) (node (node (lf 1318945) (lf 112162266251316) (lf 1318945) (lf 1318945)) (node (lf 55531042054213) (lf 1130488178260787212) (lf 55531042054213) (lf 55531042054213)) (node (lf 13282160193960349040712) (lf 720652908340871180) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 12483354682))) (node (node (node (lf 1597603) (lf 918820090991050776) (lf 1597603) (lf 1597603)) (node (lf 58827831877675) (lf 123158187999296) (lf 58827831877675) (lf 58827831877675)) (node (lf 6375989323) (lf 138001058627616) (lf 6375989323) (lf 6375989323)) (node (lf 136905573990584) (lf 7969714098252183502870) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 139271) (lf 7379472334386467536924) (lf 139271) (lf 139271)) (node (lf 11216124826914795126800) (lf 1080980466318360660) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 48934106603593) (lf 1130522265537675312) (lf 48934106603593) (lf 48934106603593)) (node (lf 3244337) (lf 7969786166841337839658) (lf 3244337) (lf 3244337))) (node (node (lf 18143619768329) (lf 7822230229749414133804) (lf 18143619768329) (lf 18143619768329)) (node (lf 34638576050203) (lf 8855473108646722584676) (lf 34638576050203) (lf 34638576050203)) (node (lf 123710025179297) (lf 74771488473096) (lf 123710025179297) (lf 123710025179297)) (lf 810733704162213916)) (node (node (lf 123708011454609) (lf 12080300084) (lf 123708011454609) (lf 123708011454609)) (node (lf 125907840311429) (lf 1130525561656688652) (lf 125907840311429) (lf 125907840311429)) (node (lf 61030076833839) (lf 6493929530858903093260) (lf 61030076833839) (lf 61030076833839)) (lf 1035937874786959432))) (node (node (node (lf 13221601413) (lf 1080962874132037656) (lf 13221601413) (lf 13221601413)) (node (lf 1417261) (lf 1008916274136924232) (lf 1417261) (lf 1417261)) (node (lf 16175079631) (lf 1130500274499485732) (lf 16175079631) (lf 16175079631)) (node (lf 3350935) (lf 6272613645666841002010) (lf 3350935) (lf 3350935))) (node (node (lf 1433735) (lf 98966515908636) (lf 1433735) (lf 1433735)) (node (lf 8855301943827497320592) (lf 125358553464916) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 53332287234073) (lf 138004682702958) (lf 53332287234073) (lf 53332287234073)) (node (lf 3293511) (lf 1071975470918910040) (lf 3293511) (lf 3293511))) (node (node (lf 102814874558611) (lf 9150539918246993887276) (lf 102814874558611) (lf 102814874558611)) (node (lf 12953575611) (lf 136355548954736) (lf 12953575611) (lf 12953575611)) (node (lf 57181383442468) (lf 6493992579054663139336) (lf 57181383442468) (lf 57181383442468)) (lf 837764098019508268)) (node (node (lf 15235113123) (lf 126455917625396) (lf 15235113123) (lf 15235113123)) (node (lf 48933166964805) (lf 16845832212) (lf 48933166964805) (lf 48933166964805)) (node (lf 16175194349) (lf 7453250294686092181516) (lf 16175194349) (lf 16175194349)) (lf 1117009264881107028))) (node (node (node (lf 9740205143287027277830) (lf 1008922871206674456) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 1062946280693907596) (lf 9150620998433449492552) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1080987069563076752) (lf 1130511269750145062) (lf 1080987069563076752) (lf 1080987069563076752)) (node (lf 3326223) (lf 101165807747104) (lf 3326223) (lf 3326223))) (node (node (lf 11879456905) (lf 9150503880653881835548) (lf 11879456905) (lf 11879456905)) (node (lf 3557064724) (lf 1117015860944044118) (lf 3557064724) (lf 3557064724)) (node (lf 1117015867454554312) (lf 1130534361507938372) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 3285391)) (node (node (lf 88521223397517) (lf 131952938975276) (lf 88521223397517) (lf 88521223397517)) (node (lf 106115624206496) (lf 134702523547656) (lf 106115624206496) (lf 106115624206496)) (node (lf 1108016365720846502) (lf 999900281473581064) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 98965107064884)) (node (node (lf 8412526040113556504708) (lf 918836585679126586) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1663051) (lf 138001058545686) (lf 1663051) (lf 1663051)) (node (lf 2056439) (lf 909811792090447892) (lf 2056439) (lf 2056439)) (lf 704523)))) (node (node (node (node (lf 1204357) (lf 15435874315) (lf 1204357) (lf 1204357)) (node (lf 12416491657) (lf 12483117114) (lf 12416491657) (lf 12416491657)) (node (lf 42336164282380) (lf 1130514567479771162) (lf 42336164282380) (lf 42336164282380)) (node (lf 2040055) (lf 118759604551700) (lf 2040055) (lf 2040055))) (node (node (lf 81000834017453136196747268) (lf 1117018059967332376) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 16040452267) (lf 1035940071595622476) (lf 16040452267) (lf 16040452267)) (node (lf 134154714497220) (lf 1130522265135022122) (lf 134154714497220) (lf 134154714497220)) (node (lf 3162407) (lf 828755801064947750) (lf 3162407) (lf 3162407))) (node (node (lf 46732801187861) (lf 1026906484061798428) (lf 46732801187861) (lf 46732801187861)) (node (lf 1107989973884518550) (lf 9150666044325327929434) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 123710025195727) (lf 1130534363252768862) (lf 123710025195727) (lf 123710025195727)) (lf 123154631229464)) (node (node (lf 53328528777233) (lf 8412670159695316156468) (lf 53328528777233) (lf 53328528777233)) (node (lf 117111478853827) (lf 1130494775330652172) (lf 117111478853827) (lf 117111478853827)) (node (lf 60480320978986) (lf 792710503452540940) (lf 60480320978986) (lf 60480320978986)) (lf 1080969471201902599))) (node (node (node (lf 1409359877) (lf 1116978477548142616) (lf 1409359877) (lf 1409359877)) (node (lf 90067113590792198824411146) (lf 1080969471202246720) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 7449862223) (lf 134700912394272) (lf 7449862223) (lf 7449862223)) (node (lf 2007277) (lf 7453232285785140805654) (lf 2007277) (lf 2007277))) (node (node (lf 253963) (lf 8412490002516081475612) (lf 253963) (lf 253963)) (node (lf 16174686383) (lf 8486484175180238897236) (lf 16174686383) (lf 16174686383)) (node (lf 66526963769431) (lf 1130534360165761072) (lf 66526963769431) (lf 66526963769431)) (node (lf 3211583) (lf 1071957877793341482) (lf 3211583) (lf 3211583))) (node (node (lf 48930482233365) (lf 7084387488397454164012) (lf 48930482233365) (lf 48930482233365)) (node (lf 102816351084699) (lf 15301689444) (lf 102816351084699) (lf 102816351084699)) (node (lf 6913040483) (lf 828744803935240200) (lf 6913040483) (lf 6913040483)) (lf 85771235803164)) (node (node (lf 1008911880453062800) (lf 119858847760436) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 8412634141899923931268) (lf 134700240912404) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 132507192058031) (lf 6272586616372495335436) (lf 132507192058031) (lf 132507192058031)) (lf 13422878792))) (node (node (node (lf 73735) (lf 981890277923356696) (lf 73735) (lf 73735)) (node (lf 26941055082509) (lf 13422477384) (lf 26941055082509) (lf 26941055082509)) (node (lf 16175079629) (lf 1103489671851704356) (lf 16175079629) (lf 16175079629)) (node (lf 3260681) (lf 828753601236353050) (lf 3260681) (lf 3260681))) (node (node (lf 1187857) (lf 9150422815860589019164) (lf 1187857) (lf 1187857)) (node (lf 1482931) (lf 1117009263874359380) (lf 1482931) (lf 1482931)) (node (lf 103971162662587912732344344) (lf 1103500668712976446) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 3260747) (lf 972885277557702724) (lf 3260747) (lf 3260747))) (node (node (lf 837755303000948874) (lf 11543429164) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 105565935583406) (lf 137997836255240) (lf 105565935583406) (lf 105565935583406)) (node (lf 130307497435301) (lf 7231871349203642138632) (lf 130307497435301) (lf 130307497435301)) (lf 1116987274916986924)) (node (node (lf 55528894341157) (lf 131953475846196) (lf 55528894341157) (lf 55528894341157)) (node (lf 48933166964745) (lf 16844898324) (lf 48933166964745) (lf 48933166964745)) (node (lf 974947) (lf 7969786150348663422988) (lf 974947) (lf 974947)) (lf 14227767307))) (node (node (node (lf 900799099506311300) (lf 1117009263874179096) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 3288719403) (lf 9150666034429723279432) (lf 3288719403) (lf 3288719403)) (node (lf 6107619411) (lf 1103500667102363686) (lf 6107619411) (lf 6107619411)) (node (lf 3162391) (lf 101165808025632) (lf 3162391) (lf 3162391))) (node (node (lf 1450129) (lf 8855392004271011168284) (lf 1450129) (lf 1450129)) (node (lf 134152768102564) (lf 1117018059967332438) (lf 134152768102564) (lf 134152768102564)) (node (lf 51683154083914) (lf 138003608223814) (lf 51683154083914) (lf 51683154083914)) (lf 3187075)) (node (node (lf 10537353356) (lf 7379562419573154644020) (lf 10537353356) (lf 10537353356)) (node (lf 4765294659) (lf 1130511267736879112) (lf 4765294659) (lf 4765294659)) (node (lf 1108016365720846502) (lf 7969876220142187741192) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 1116991672695062580)) (node (node (lf 1324114368157466630) (lf 116560715481146) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 99739700883462732043010058) (lf 1130514567211335702) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2056419) (lf 101165807435796) (lf 2056419) (lf 2056419)) (lf 1035947770391609434))))) (node (node (node (node (node (lf 286725) (lf 14630871130) (lf 286725) (lf 286725)) (node (lf 1433767) (lf 981886980462428218) (lf 1433767) (lf 1433767)) (node (lf 120410282221763) (lf 1130534358420930582) (lf 120410282221763) (lf 120410282221763)) (node (lf 1728691) (lf 1071944679626637332) (lf 1728691) (lf 1728691))) (node (node (lf 1155211) (lf 131948912230424) (lf 1155211) (lf 1155211)) (node (lf 4228243499) (lf 9150539935839179931724) (lf 4228243499) (lf 4228243499)) (node (lf 14698569875) (lf 1103512761730449446) (lf 14698569875) (lf 14698569875)) (node (lf 3326231) (lf 87967910117408) (lf 3326231) (lf 3326231))) (node (node (lf 10403111059) (lf 85769021210652) (lf 10403111059) (lf 10403111059)) (node (lf 12819259559) (lf 868438) (lf 12819259559) (lf 12819259559)) (node (lf 120410684874907) (lf 1130522267282505802) (lf 120410684874907) (lf 120410684874907)) (lf 98965375057944)) (node (node (lf 6375612447) (lf 9150485879449511854132) (lf 6375612447) (lf 6375612447)) (node (lf 14161633475) (lf 1130522262853320712) (lf 14161633475) (lf 14161633475)) (node (lf 62129454243913) (lf 999873890375745544) (lf 62129454243913) (lf 62129454243913)) (lf 981886982408585274))) (node (node (node (lf 1335431) (lf 16107266160) (lf 1335431) (lf 1335431)) (node (lf 101166211170440) (lf 112163071557696) (lf 101166211170440) (lf 101166211170440)) (node (lf 112713566560397) (lf 1130534358689366042) (lf 112713566560397) (lf 112713566560397)) (node (lf 8121139288) (lf 118753161953300) (lf 8121139288) (lf 8121139288))) (node (node (lf 112711552966797) (lf 131948912394264) (lf 112711552966797) (lf 112711552966797)) (node (lf 1450033) (lf 13691076684) (lf 1450033) (lf 1450033)) (node (lf 52232641470535) (lf 134702523875376) (lf 52232641470535) (lf 52232641470535)) (node (lf 3326247) (lf 101166210400294) (lf 3326247) (lf 3326247))) (node (node (lf 84023517438318590189256710) (lf 9150620974244193681436) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 16711688377) (lf 126458870415456) (lf 16711688377) (lf 16711688377)) (node (lf 14967062734) (lf 6272523563778688778248) (lf 14967062734) (lf 14967062734)) (lf 9329000472)) (node (node (lf 87045020344130017658339344) (lf 116560312827956) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 117111747322053) (lf 134702523580428) (lf 117111747322053) (lf 117111747322053)) (node (lf 15906676941) (lf 909804095509004300) (lf 15906676941) (lf 15906676941)) (lf 109960223178824))) (node (node (node (lf 4630618117) (lf 1116987273641295896) (lf 4630618117) (lf 4630618117)) (node (lf 102815948431523) (lf 8486421118188385828936) (lf 102815948431523) (lf 102815948431523)) (node (lf 16040714443) (lf 134700912672800) (lf 16040714443) (lf 16040714443)) (node (lf 3227907) (lf 101165136936982) (lf 3227907) (lf 3227907))) (node (node (lf 81605370723245044590002182) (lf 7527082315773431414812) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 106114751766673) (lf 8486511196778003169364) (lf 106114751766673) (lf 106114751766673)) (node (lf 53332287332425) (lf 134703731900490) (lf 53332287332425) (lf 53332287332425)) (node (lf 3178821) (lf 972881985465417790) (lf 3178821) (lf 3178821))) (node (node (lf 50031738724379) (lf 8412580083304722071596) (lf 50031738724379) (lf 50031738724379)) (node (lf 9224227823600260169882) (lf 15435907174) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 15369789603) (lf 675614717875765256) (lf 15369789603) (lf 15369789603)) (lf 1035913685531148316)) (node (node (lf 2886000675) (lf 8486529193584326639668) (lf 2886000675) (lf 2886000675)) (node (lf 56630687899719) (lf 134701180551188) (lf 56630687899719) (lf 56630687899719)) (node (lf 1080995317645164718) (lf 720652910891106316) (lf 1080995317645164718) (lf 1080995317645164718)) (lf 13691314252))) (node (node (node (lf 1237127) (lf 1035937872303685656) (lf 1237127) (lf 1237127)) (node (lf 97318390292621) (lf 123158724870216) (lf 97318390292621) (lf 97318390292621)) (node (lf 16174882961) (lf 1130534359360454692) (lf 16174882961) (lf 16174882961)) (node (lf 3244301) (lf 738678304516898848) (lf 3244301) (lf 3244301))) (node (node (lf 3288473609) (lf 105563585773596) (lf 3288473609) (lf 3288473609)) (node (lf 12550824099) (lf 1008926169741606998) (lf 12550824099) (lf 12550824099)) (node (lf 136903762026697) (lf 134703328313412) (lf 136903762026697) (lf 136903762026697)) (node (lf 3277145) (lf 118754235842630) (lf 3277145) (lf 3277145))) (node (node (lf 18143888236565) (lf 1026915280154820652) (lf 18143888236565) (lf 18143888236565)) (node (lf 4362469408) (lf 1103472077786349576) (lf 4362469408) (lf 4362469408)) (node (lf 1099008066820014244) (lf 765686708141637640) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 918833289358835764)) (node (node (lf 125906229436579) (lf 8043645209526441345082) (lf 125906229436579) (lf 125906229436579)) (node (lf 57730333745161) (lf 138004682096660) (lf 57730333745161) (lf 57730333745161)) (node (lf 679987) (lf 882782497476739084) (lf 679987) (lf 679987)) (lf 125353654517846)))) (node (node (node (node (lf 548875) (lf 1117015862219309152) (lf 548875) (lf 548875)) (node (lf 12416508069) (lf 9150593969139103825978) (lf 12416508069) (lf 12416508069)) (node (lf 981897982156300426) (lf 1130496975293464602) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 2007253) (lf 101166210138132) (lf 2007253) (lf 2007253))) (node (node (lf 1155085) (lf 14630469656) (lf 1155085) (lf 1155085)) (node (lf 7449600047) (lf 119860458373196) (lf 7449600047) (lf 7449600047)) (node (lf 48384216547396) (lf 134702523826218) (lf 48384216547396) (lf 48384216547396)) (node (lf 3277083) (lf 7969759141945038684196) (lf 3277083) (lf 3277083))) (node (node (lf 945853788618670227) (lf 9150566931048665137180) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 16577454231) (lf 123159932829786) (lf 16577454231) (lf 16577454231)) (node (lf 1126020317460381850) (lf 1130534361910591562) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 112159514787864)) (node (node (lf 4228112407) (lf 8412634130898297126964) (lf 4228112407) (lf 4228112407)) (node (lf 42336097181763) (lf 1103512759717183496) (lf 42336097181763) (lf 42336097181763)) (node (lf 66527500738633) (lf 999873891047030792) (lf 66527500738633) (lf 66527500738633)) (lf 102261695397899))) (node (node (node (lf 1597579) (lf 774704900767711256) (lf 1597579) (lf 1597579)) (node (lf 25841543503907) (lf 1116998268757917760) (lf 25841543503907) (lf 25841543503907)) (node (lf 1062962225558880396) (lf 1130496975696117792) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 136905708437688) (lf 122052770775060) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 7527046286980976582794) (lf 16107044888) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 62125695672337) (lf 1008922871206690900) (lf 62125695672337) (lf 62125695672337)) (node (lf 4353854988144777773078) (lf 138000521019440) (lf 4353854988144777773078) (lf 4353854988144777773078)) (node (lf 3309867) (lf 101166210678822) (lf 3309867) (lf 3309867))) (node (node (lf 18143619768341) (lf 9150666010240467468316) (lf 18143619768341) (lf 18143619768341)) (node (lf 16711688377) (lf 131956428636256) (lf 16711688377) (lf 16711688377)) (node (lf 53332622901280) (lf 720650709317615624) (lf 53332622901280) (lf 53332622901280)) (lf 136348770959384)) (node (node (lf 106113677893777) (lf 98963160743988) (lf 106113677893777) (lf 106113677893777)) (node (lf 125907571875973) (lf 137998105100300) (lf 125907571875973) (lf 125907571875973)) (node (lf 1957999) (lf 1071933684510261260) (lf 1957999) (lf 1957999)) (lf 1026930675263766600))) (node (node (node (lf 11074084997) (lf 1008905279020367896) (lf 11074084997) (lf 11074084997)) (node (lf 837765199746654346) (lf 8265096218100487585864) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 16174932173) (lf 1103475378200330276) (lf 16174932173) (lf 16174932173)) (node (lf 3293443) (lf 972859988790263830) (lf 3293443) (lf 3293443))) (node (node (lf 1695889) (lf 810733701947621404) (lf 1695889) (lf 1695889)) (node (lf 16174817457) (lf 8486529211176512684116) (lf 16174817457) (lf 16174817457)) (node (lf 48933972287513) (lf 138003608961118) (lf 48933972287513) (lf 48933972287513)) (node (lf 3211591) (lf 130854232637510) (lf 3211591) (lf 3211591))) (node (node (lf 85232590831888008332066826) (lf 918828889097732140) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 11732417495893935505438) (lf 1117024657037197418) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 1876069) (lf 7969714090555602108424) (lf 1876069) (lf 1876069)) (lf 1116978478823964700)) (node (node (lf 15235063971) (lf 125356405981236) (lf 15235063971) (lf 15235063971)) (node (lf 98531217821735768226848774) (lf 134701985955860) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 62129789796400) (lf 738667311682322444) (lf 62129789796400) (lf 62129789796400)) (lf 1026937272601968724))) (node (node (node (lf 79791760533807327459983364) (lf 13690830872) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 130303739076749) (lf 125357748158536) (lf 130303739076749) (lf 130303739076749)) (node (lf 1080977173958426768) (lf 138001058676774) (lf 1080977173958426768) (lf 1080977173958426768)) (node (lf 3244303) (lf 765699902281170976) (lf 3244303) (lf 3244303))) (node (node (lf 11879456909) (lf 7822338307344378200092) (lf 11879456909) (lf 11879456909)) (node (lf 3557179428) (lf 1026943867054456918) (lf 3557179428) (lf 3557179428)) (node (lf 136354476007636) (lf 1130525565414785092) (lf 136354476007636) (lf 136354476007636)) (lf 3309929)) (node (node (lf 17594132414484) (lf 126455380754476) (lf 17594132414484) (lf 17594132414484)) (node (lf 106115288670369) (lf 1103475376321282056) (lf 106115288670369) (lf 106115288670369)) (node (lf 57731273252903) (lf 882806691161735176) (lf 57731273252903) (lf 57731273252903)) (lf 1026919680147488820)) (node (node (lf 15369281669) (lf 8265042167208377647162) (lf 15369281669) (lf 15369281669)) (node (lf 119310502109321) (lf 1130496975025029142) (lf 119310502109321) (lf 119310502109321)) (node (lf 2007267) (lf 972859988789870612) (lf 2007267) (lf 2007267)) (lf 136348502523990)))) (node (node (node (node (lf 77978150488493595035746308) (lf 15301959780) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12416508041) (lf 1035930175990972474) (lf 12416508041) (lf 12416508041)) (node (lf 42336231399437) (lf 1130511268944838682) (lf 42336231399437) (lf 42336231399437)) (node (lf 8121147479) (lf 104465953177620) (lf 8121147479) (lf 8121147479))) (node (node (lf 81000833945388945089052676) (lf 15033171992) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 16040468655) (lf 8855464088253328293964) (lf 16040468655) (lf 16040468655)) (node (lf 119311307530437) (lf 134701583482922) (lf 119311307530437) (lf 119311307530437)) (node (lf 3244321) (lf 972878685588357156) (lf 3244321) (lf 3244321))) (node (node (lf 46731190542357) (lf 9150593952646429409308) (lf 46731190542357) (lf 46731190542357)) (node (lf 1107989974287270038) (lf 8855473103149164445786) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 12913153249393756454942) (lf 1130534362850115672) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 9328836632)) (node (node (lf 53330676293663) (lf 954862082821095476) (lf 53330676293663) (lf 53330676293663)) (node (lf 55531042086981) (lf 1130491476795719692) (lf 55531042086981) (lf 55531042086981)) (node (lf 61030076801099) (lf 738667307118788620) (lf 61030076801099) (lf 61030076801099)) (lf 12483387450))) (node (node (node (lf 7158066364012550996100) (lf 1026906483658555416) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 32438747488291) (lf 9150611986836148224064) (lf 32438747488291) (lf 32438747488291)) (node (lf 7449731147) (lf 1130507970812559392) (lf 7449731147) (lf 7449731147)) (node (lf 2056411) (lf 6272631657866327261206) (lf 2056411) (lf 2056411))) (node (node (lf 253969) (lf 7527046286976412385308) (lf 253969) (lf 253969)) (node (lf 91882494649641645491191824) (lf 1117009263874195540) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 66526426882133) (lf 1130525564072607792) (lf 66526426882133) (lf 66526426882133)) (node (lf 3260721) (lf 792726999885283370) (lf 3260721) (lf 3260721))) (node (node (lf 48930482233367) (lf 8412526040109193527340) (lf 48930482233367) (lf 48930482233367)) (node (lf 34088820293658) (lf 9150621013826612281444) (lf 34088820293658) (lf 34088820293658)) (node (lf 15101321377) (lf 972852292208459784) (lf 15101321377) (lf 15101321377)) (lf 900805696709787676)) (node (node (lf 105563922071696) (lf 8412697181293080428596) (lf 105563922071696) (lf 105563922071696)) (node (lf 125908377182341) (lf 134699570495500) (lf 125908377182341) (lf 125908377182341)) (node (lf 110620845065368920025317422) (lf 828744804203675660) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 109960223342664))) (node (node (node (lf 13221798021) (lf 1116991671687872536) (lf 13221798021) (lf 13221798021)) (node (lf 26941055131685) (lf 1035937872303800392) (lf 26941055131685) (lf 26941055131685)) (node (lf 15101173961) (lf 134702523777060) (lf 15101173961) (lf 15101173961)) (node (lf 3178761) (lf 720660607472500762) (lf 3178761) (lf 3178761))) (node (node (lf 1695879) (lf 7527109337371195686940) (lf 1695879) (lf 1695879)) (node (lf 1466419) (lf 8855473099850629562452) (lf 1466419) (lf 1466419)) (node (lf 66526963769369) (lf 1130511271360757822) (lf 66526963769369) (lf 66526963769369)) (node (lf 3342663) (lf 122058139566174) (lf 3342663) (lf 3342663))) (node (node (lf 120407060603027) (lf 116559775957036) (lf 120407060603027) (lf 120407060603027)) (node (lf 106115691405487) (lf 1103458883646619656) (lf 106115691405487) (lf 106115691405487)) (node (lf 55531914428452) (lf 738665110377365512) (lf 55531914428452) (lf 55531914428452)) (lf 981879286095626284)) (node (node (lf 8338730055520019054755) (lf 1116991671688314932) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 57729259987013) (lf 134702925594644) (lf 57729259987013) (lf 57729259987013)) (node (lf 16175194289) (lf 7969759128750899150860) (lf 16175194289) (lf 16175194289)) (lf 1117009265149542484))) (node (node (node (lf 9731907717) (lf 1026937269984591896) (lf 9731907717) (lf 9731907717)) (node (lf 1062944631225090188) (lf 126457259802696) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1728595) (lf 134701315047462) (lf 1728595) (lf 1728595)) (node (lf 3178773) (lf 909828290536620064) (lf 3178773) (lf 3178773))) (node (node (lf 1187977) (lf 112160655638556) (lf 1187977) (lf 1187977)) (node (lf 1098979476296319140) (lf 15033172054) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1794139) (lf 138002265882694) (lf 1794139) (lf 1794139)) (lf 3309935)) (node (node (lf 87971467575436) (lf 136350985551916) (lf 87971467575436) (lf 87971467575436)) (node (lf 869299194036617376) (lf 138001058430984) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 130857387704486) (lf 101164197412872) (lf 130857387704486) (lf 130857387704486)) (lf 98965375500340)) (node (node (lf 1368103) (lf 8043735281518988918842) (lf 1368103) (lf 1368103)) (node (lf 50032947060803) (lf 1130507970141470742) (lf 50032947060803) (lf 50032947060803)) (node (lf 2023651) (lf 972862187813158932) (lf 2023651) (lf 2023651)) (lf 1138774)))) (node (node (node (node (lf 1335429) (lf 136348770959466) (lf 1335429) (lf 1335429)) (node (lf 12416589961) (lf 9150666026733141884986) (lf 12416589961) (lf 12416589961)) (node (lf 5167939596) (lf 1130522264061280282) (lf 5167939596) (lf 5167939596)) (node (lf 2023655) (lf 122058139484180) (lf 2023655) (lf 2023655))) (node (node (lf 95118293082253) (lf 15301640216) (lf 95118293082253) (lf 95118293082253)) (node (lf 12819226791) (lf 8855473095452583051340) (lf 12819226791) (lf 12819226791)) (node (lf 134154915848388) (lf 1130525563669954602) (lf 134154915848388) (lf 134154915848388)) (node (lf 3211559) (lf 828759099599880230) (lf 3211559) (lf 3211559))) (node (node (lf 83417800140907063963435012) (lf 9150611967044938924060) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12953526453) (lf 131956025983066) (lf 12953526453) (lf 12953526453)) (node (lf 123160269373646) (lf 134706147213416) (lf 123160269373646) (lf 123160269373646)) (lf 125353386082328)) (node (node (lf 53330676293661) (lf 8486457135990288580660) (lf 53330676293661) (lf 53330676293661)) (node (lf 125907571876035) (lf 1103475376589717516) (lf 125907571876035) (lf 125907571876035)) (node (lf 58830449360938) (lf 101164465160204) (lf 58830449360938) (lf 58830449360938)) (lf 12886007872))) (node (node (node (lf 2483101701) (lf 10469212184) (lf 2483101701) (lf 2483101701)) (node (lf 90068884478223274941366282) (lf 12885770304) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1695947) (lf 137999447277600) (lf 1695947) (lf 1695947)) (node (lf 16779215084) (lf 7969741119849947774998) (lf 16779215084) (lf 16779215084))) (node (node (lf 385031) (lf 8486276978811053899804) (lf 385031) (lf 385031)) (node (lf 132504104607919) (lf 981901274113589332) (lf 132504104607919) (lf 132504104607919)) (node (lf 53332287348761) (lf 138001461477438) (lf 53332287348761) (lf 53332287348761)) (node (lf 3244351) (lf 909828291610361904) (lf 3244351) (lf 3244351))) (node (node (lf 48929945329673) (lf 8043618180232095678508) (lf 48929945329673) (lf 48929945329673)) (node (lf 1126004372998078634) (lf 9150666049822886068324) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 7181475939) (lf 7231799291609604079624) (lf 7181475939) (lf 7181475939)) (lf 981870490002604060)) (node (node (lf 123158188531856) (lf 8412724202890844700724) (lf 123158188531856) (lf 123158188531856)) (node (lf 8412670170696942895236) (lf 137998775795732) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 131957436235982) (lf 693631313126834188) (lf 131957436235982) (lf 131957436235982)) (lf 954875280248963148))) (node (node (node (lf 188423) (lf 12885426200) (lf 188423) (lf 188423)) (node (lf 26391299309604) (lf 8265123239698251857992) (lf 26391299309604) (lf 26391299309604)) (node (lf 15101173905) (lf 134701180829732) (lf 15101173905) (lf 15101173905)) (node (lf 3293449) (lf 828759098794573850) (lf 3293449) (lf 3293449))) (node (node (lf 1140957193) (lf 102265050841116) (lf 1140957193) (lf 1140957193)) (node (lf 12550840499) (lf 14227947604) (lf 12550840499) (lf 12550840499)) (node (lf 103972048106303450790821912) (lf 1130525565012131902) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 3293515) (lf 107759119417412) (lf 3293515) (lf 3293515))) (node (node (lf 981870491076804746) (lf 8412697176895033917484) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 1581121) (lf 1103464381204840456) (lf 1581121) (lf 1581121)) (node (lf 1099008066820260036) (lf 747672309632122888) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 11543085063)) (node (node (lf 10773132750418740527108) (lf 136351522422836) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 57729259986953) (lf 138002265882644) (lf 57729259986953) (lf 57729259986953)) (node (lf 974931) (lf 792710507210866700) (lf 974931) (lf 974931)) (lf 119855827861590))) (node (node (node (lf 106507) (lf 14227767320) (lf 106507) (lf 106507)) (node (lf 3288719399) (lf 131954818023496) (lf 3288719399) (lf 3288719399)) (node (lf 14698586323) (lf 1130522264866586662) (lf 14698586323) (lf 14698586323)) (node (lf 3211543) (lf 855771894828744736) (lf 3211543) (lf 3211543))) (node (node (lf 1204243) (lf 9150539909450900865052) (lf 1204243) (lf 1204243)) (node (lf 12819308711) (lf 15301640278) (lf 12819308711) (lf 12819308711)) (node (lf 51683154083866) (lf 16442523718) (lf 51683154083866) (lf 51683154083866)) (lf 3219847)) (node (node (lf 10738704524) (lf 9150449850652492824628) (lf 10738704524) (lf 10738704524)) (node (lf 5033730115) (lf 134699301781512) (lf 5033730115) (lf 5033730115)) (node (lf 62129454243941) (lf 8191237149027105013768) (lf 62129454243941) (lf 62129454243941)) (lf 12080734260)) (node (node (lf 1324114368627269638) (lf 1008908577555529786) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 99740291179273090748661770) (lf 1103500666028621846) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 2056403) (lf 87965628104724) (lf 2056403) (lf 2056403)) (lf 119856096428122))))) (node (node (node (node (node (lf 548869) (lf 1026943869671735392) (lf 548869) (lf 548869)) (node (lf 1892519) (lf 119859250413626) (lf 1892519) (lf 1892519)) (node (lf 120410416439491) (lf 1130491477735243802) (lf 120410416439491) (lf 120410416439491)) (node (lf 9224480056518695862450) (lf 765702099425329172) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1269899) (lf 136347495612440) (lf 1269899) (lf 1269899)) (node (lf 7449468971) (lf 116561923440716) (lf 7449468971) (lf 7449468971)) (node (lf 981901281160872082) (lf 1130534359494672422) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 3162395) (lf 7969903254934091546656) (lf 3162395) (lf 3162395))) (node (node (lf 12013723795) (lf 1116978477548617756) (lf 12013723795) (lf 12013723795)) (node (lf 12819259543) (lf 1117024657037197398) (lf 12819259543) (lf 12819259543)) (node (lf 1126021967331868874) (lf 1130525565817438282) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 109960223064088)) (node (node (lf 2080595991) (lf 109963242962996) (lf 2080595991) (lf 2080595991)) (node (lf 15235375299) (lf 1130525561388253192) (lf 15235375299) (lf 15235375299)) (node (lf 66527500755017) (lf 74773770584072) (lf 66527500755017) (lf 66527500755017)) (lf 981886982677020730))) (node (node (node (lf 1597575) (lf 16644104312) (lf 1597575) (lf 1597575)) (node (lf 101166882275464) (lf 8043735284817523802176) (lf 101166882275464) (lf 101166882275464)) (node (lf 15906480325) (lf 1130493677161185312) (lf 15906480325) (lf 15906480325)) (node (lf 8121024600) (lf 122052099489812) (lf 8121024600) (lf 8121024600))) (node (node (lf 6346382602072256233604) (lf 136347495776280) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 35737416622125) (lf 9150666036628746534988) (lf 35737416622125) (lf 35737416622125)) (node (lf 52232641470487) (lf 138001058758704) (lf 52232641470487) (lf 52232641470487)) (node (lf 3162411) (lf 909828290939273254) (lf 3162411) (lf 3162411))) (node (node (lf 10256777027746147745798) (lf 126454307012636) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 2039993) (lf 1117015860944126048) (lf 2039993) (lf 2039993)) (node (lf 1843297) (lf 6493884492663606050824) (lf 1843297) (lf 1843297)) (lf 131950455947288)) (node (node (lf 87046200935750735069642768) (lf 981883680853770292) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 125907840344261) (lf 138001058463756) (lf 125907840344261) (lf 125907840344261)) (node (lf 15906676909) (lf 972854491231715340) (lf 15906676909) (lf 15906676909)) (lf 109960491614280))) (node (node (node (lf 4630683653) (lf 11543085080) (lf 4630683653) (lf 4630683653)) (node (lf 102816082649251) (lf 112163608428616) (lf 102816082649251) (lf 102816082649251)) (node (lf 16040845519) (lf 137999447556128) (lf 16040845519) (lf 16040845519)) (node (lf 3252619) (lf 882787995034877974) (lf 3252619) (lf 3252619))) (node (node (lf 1187979) (lf 8264952078723155656732) (lf 1187979) (lf 1187979)) (node (lf 132504104607917) (lf 8855446078252865290324) (lf 132504104607917) (lf 132504104607917)) (node (lf 66526963769429) (lf 138002266783818) (lf 66526963769429) (lf 66526963769429)) (node (lf 3227973) (lf 972885284000301124) (lf 3227973) (lf 3227973))) (node (node (lf 50031738740763) (lf 9150449846254446313516) (lf 50031738740763) (lf 50031738740763)) (node (lf 1564735) (lf 9150666050922397696102) (lf 1564735) (lf 1564735)) (node (lf 15504007363) (lf 828750301493461000) (lf 15504007363) (lf 15504007363)) (lf 85771235967004)) (node (node (lf 11208532131) (lf 1026919678201331764) (lf 11208532131) (lf 11208532131)) (node (lf 98530627489893313900199942) (lf 134701314785300) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 131407076245678) (lf 7453205258689818394636) (lf 131407076245678) (lf 131407076245678)) (lf 116557561380948))) (node (node (node (lf 1368199) (lf 1117002666804314136) (lf 1368199) (lf 1368199)) (node (lf 95119232770189) (lf 8486529204579442917448) (lf 95119232770189) (lf 95119232770189)) (node (lf 16175079569) (lf 1130496976098770982) (lf 16175079569) (lf 16175079569)) (node (lf 3260685) (lf 828753601639006240) (lf 3260685) (lf 3260685))) (node (node (lf 3288604689) (lf 8043681221830785957916) (lf 3288604689) (lf 3288604689)) (node (lf 12550824083) (lf 1080983764853276758) (lf 12550824083) (lf 12550824083)) (node (lf 136904298930377) (lf 138001863196740) (lf 136904298930377) (lf 136904298930377)) (lf 3211615)) (node (node (lf 18143888236557) (lf 9150611975841031946284) (lf 18143888236557) (lf 18143888236557)) (node (lf 106115691389105) (lf 1130493675550572552) (lf 106115691389105) (lf 106115691389105)) (node (lf 1892455) (lf 765686710423339016) (lf 1892455) (lf 1892455)) (lf 954862086377865268)) (node (node (lf 11611185285) (lf 864793390150582330) (lf 11611185285) (lf 11611185285)) (node (lf 396356904081195016) (lf 1130488178931875862) (lf 396356904081195016) (lf 396356904081195016)) (node (lf 64877763379250) (lf 76972793839628) (lf 64877763379250) (lf 64877763379250)) (lf 126452897726550)))) (node (node (node (node (lf 286739) (lf 1080989263955099748) (lf 286739) (lf 286739)) (node (lf 11208532105) (lf 123157785346106) (lf 11208532105) (lf 11208532105)) (node (lf 981896882577490058) (lf 1130500273828397082) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 2007221) (lf 792726996127137812) (lf 2007221) (lf 2007221))) (node (node (lf 42333143932933) (lf 1026943867054456856) (lf 42333143932933) (lf 42333143932933)) (node (lf 11879702699) (lf 123158993305676) (lf 11879702699) (lf 11879702699)) (node (lf 48384216547348) (lf 138001058709546) (lf 48384216547348) (lf 48384216547348)) (node (lf 3293467) (lf 765702103586127908) (lf 3293467) (lf 3293467))) (node (node (lf 29138736029715) (lf 119857237147676) (lf 29138736029715) (lf 29138736029715)) (node (lf 16577257623) (lf 9150612001129799385178) (lf 16577257623) (lf 16577257623)) (node (lf 1826911) (lf 1103503968992739416) (lf 1826911) (lf 1826911)) (lf 116557292929048)) (node (node (lf 6375596055) (lf 918833287144243252) (lf 6375596055) (lf 6375596055)) (node (lf 46734412161093) (lf 1130534357481406472) (lf 46734412161093) (lf 46734412161093)) (node (lf 66528037642313) (lf 675616911396077580) (lf 66528037642313) (lf 66528037642313)) (lf 102263910383674))) (node (node (node (lf 1335443) (lf 810733698323546136) (lf 1335443) (lf 1335443)) (node (lf 32438747504683) (lf 12885606464) (lf 32438747504683) (lf 32438747504683)) (node (lf 1695823) (lf 1130500274231050272) (lf 1695823) (lf 1695823)) (node (lf 1121531563521802424) (lf 828750302432985110) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 7527046286980775231620) (lf 16643981336) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 62126769446929) (lf 1026937269984608340) (lf 62126769446929) (lf 62126769446929)) (node (lf 1777753) (lf 1130514568956166192) (lf 1777753) (lf 1777753)) (node (lf 3178801) (lf 1071957877524906022) (lf 3178801) (lf 3178801))) (node (node (lf 13745439023113) (lf 136349911810076) (lf 13745439023113) (lf 13745439023113)) (node (lf 1531963) (lf 136354475212896) (lf 1531963) (lf 1531963)) (node (lf 6510280736) (lf 101164196724744) (lf 6510280736) (lf 6510280736)) (lf 1105944)) (node (node (lf 123705863938193) (lf 1080962874132316212) (lf 123705863938193) (lf 123705863938193)) (node (lf 125908377247941) (lf 1130514566540247052) (lf 125908377247941) (lf 125908377247941)) (node (lf 62129856929895) (lf 6051207673089068548108) (lf 62129856929895) (lf 62129856929895)) (lf 1026930675532202056))) (node (node (node (lf 13221568645) (lf 1026919677798285336) (lf 13221568645) (lf 13221568645)) (node (lf 837764100167843978) (lf 9150539933640156676168) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 15101190345) (lf 1130496975964553252) (lf 15101190345) (lf 15101190345)) (node (lf 3318163) (lf 999881586957139990) (lf 3318163) (lf 3318163))) (node (node (lf 1433739) (lf 8855247889082935050268) (lf 1433739) (lf 1433739)) (node (lf 16174686353) (lf 8855464092651374805076) (lf 16174686353) (lf 16174686353)) (node (lf 66526426865689) (lf 16443179112) (lf 66526426865689) (lf 66526426865689)) (node (lf 3227975) (lf 999917876880851032) (lf 3227975) (lf 3227975))) (node (node (lf 85232590957989897477251082) (lf 112161729380396) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1432179870104141854) (lf 16107044970) (lf 1432179870104141854) (lf 1432179870104141854)) (node (lf 57731139018789) (lf 720650714149552136) (lf 57731139018789) (lf 57731139018789)) (lf 810742500255236140)) (node (node (lf 11476983971) (lf 8855473082258443518004) (lf 11476983971) (lf 11476983971)) (node (lf 98531217821735768159698950) (lf 138000520839188) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7584202800) (lf 828753600296828940) (lf 7584202800) (lf 7584202800)) (lf 116557561544788))) (node (node (node (lf 9740205138888510980100) (lf 116554004594712) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 792728653582860428) (lf 1035937872572366920) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1080987069697327248) (lf 1130507971215212582) (lf 1080987069697327248) (lf 1080987069697327248)) (node (lf 3260687) (lf 792721500045443104) (lf 3260687) (lf 3260687))) (node (node (lf 1187981) (lf 8412634117704157593628) (lf 1187981) (lf 1187981)) (node (lf 3557179412) (lf 123152416637014) (lf 3557179412) (lf 3557179412)) (node (lf 136354006204616) (lf 134703328591940) (lf 136354006204616) (lf 136354006204616)) (lf 3342697)) (node (node (lf 15944663597068) (lf 11543593004) (lf 15944663597068) (lf 15944663597068)) (node (lf 106115624272048) (lf 1130496974085505032) (lf 106115624272048) (lf 106115624272048)) (node (lf 61029808136231) (lf 101164197134344) (lf 61029808136231) (lf 61029808136231)) (lf 1026919680415924276)) (node (node (lf 125905692565637) (lf 9150485882748046737466) (lf 125905692565637) (lf 125905692565637)) (node (lf 14564270217) (lf 1130500273559961622) (lf 14564270217) (lf 14564270217)) (node (lf 2007251) (lf 765696601867108372) (lf 2007251) (lf 2007251)) (lf 136348770959446)))) (node (node (node (node (lf 1106053) (lf 126450951569419) (lf 1106053) (lf 1106053)) (node (lf 12416589989) (lf 8855473085556978401338) (lf 12416589989) (lf 12416589989)) (node (lf 5167988804) (lf 134700509741082) (lf 5167988804) (lf 5167988804)) (node (lf 7986798679) (lf 12348604436) (lf 7986798679) (lf 7986798679))) (node (node (lf 81000834017446539126980612) (lf 1035953265466703896) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11745452199) (lf 9150611993433217990732) (lf 11745452199) (lf 11745452199)) (node (lf 1098997070630109380) (lf 138000118366250) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 3277089) (lf 101166076461092) (lf 3277089) (lf 3277089))) (node (node (lf 29138736029701) (lf 123155772080156) (lf 29138736029701) (lf 29138736029701)) (node (lf 1107986675349635222) (lf 126458467762266) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 12913153249393488019486) (lf 134705073422430) (lf 12913153249393488019486) (lf 12913153249393488019486)) (lf 119856096296984)) (node (node (lf 35736342732825) (lf 8043735278220454035508) (lf 35736342732825) (lf 35736342732825)) (node (lf 97926090784102505085681668) (lf 1103472078054785036) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 61030076604459) (lf 747674506507747340) (lf 61030076604459) (lf 61030076604459)) (lf 981890277923356679))) (node (node (node (lf 1089541) (lf 1035913683047514136) (lf 1089541) (lf 1089541)) (node (lf 58827831894059) (lf 1035933474525855808) (lf 58827831894059) (lf 58827831894059)) (node (lf 6375989319) (lf 1103489671583268896) (lf 6375989319) (lf 6375989319)) (node (lf 2056379) (lf 6493992586751244533782) (lf 2056379) (lf 2056379))) (node (node (lf 385041) (lf 7822194192156302082076) (lf 385041) (lf 385041)) (node (lf 11216124835161333678096) (lf 14227783764) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 48934106603545) (lf 134701986414640) (lf 48934106603545) (lf 48934106603545)) (node (lf 3309873) (lf 972878685991010346) (lf 3309873) (lf 3309873))) (node (node (lf 48929945346057) (lf 810742498040643628) (lf 48929945346057) (lf 48929945346057)) (node (lf 32438948806682) (lf 126459138850916) (lf 32438948806682) (lf 32438948806682)) (node (lf 15101272225) (lf 999873890375335944) (lf 15101272225) (lf 15101272225)) (lf 918820095219302428)) (node (node (lf 123156108116112) (lf 981883681927544884) (lf 123156108116112) (lf 123156108116112)) (node (lf 8412670172896167502018) (lf 137998105378828) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 13503521126143398363182) (lf 675616914617319436) (lf 13503521126143398363182) (lf 13503521126143398363182)) (lf 1080973870792310856))) (node (node (node (lf 882795696314450053) (lf 12080021528) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 26941055131661) (lf 109958277021768) (lf 26941055131661) (lf 26941055131661)) (node (lf 16174915785) (lf 138001058660388) (lf 16174915785) (lf 16174915785)) (node (lf 3211529) (lf 7453205266386399789082) (lf 3211529) (lf 3211529))) (node (node (lf 1695919) (lf 8043618171436002656284) (lf 1695919) (lf 1695919)) (node (lf 3959857203) (lf 9150621005030519259220) (lf 3959857203) (lf 3959857203)) (node (lf 66526426767385) (lf 138001460543550) (lf 66526426767385) (lf 66526426767385)) (node (lf 3162443) (lf 1071978769453793374) (lf 3162443) (lf 3162443))) (node (node (lf 120409073885339) (lf 1035922479141011500) (lf 120409073885339) (lf 120409073885339)) (node (lf 12953575599) (lf 1130480481410842632) (lf 12953575599) (lf 12953575599)) (node (lf 57181383196708) (lf 738665112659066888) (lf 57181383196708) (lf 57181383196708)) (lf 1008900883859898412)) (node (node (lf 1351717) (lf 12080463924) (lf 1351717) (lf 1351717)) (node (lf 40136939708425) (lf 138001460477972) (lf 40136939708425) (lf 40136939708425)) (node (lf 16175177905) (lf 765688909446594572) (lf 16175177905) (lf 16175177905)) (lf 14227767303))) (node (node (node (lf 13490004101) (lf 1035944469373550616) (lf 13490004101) (lf 13490004101)) (node (lf 1062946280693858444) (lf 1117002666804592712) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 5839167571) (lf 137999849930790) (lf 5839167571) (lf 5839167571)) (node (lf 3195157) (lf 972878685319921696) (lf 3195157) (lf 3195157))) (node (node (lf 11879587985) (lf 8412670146501176623132) (lf 11879587985) (lf 11879587985)) (node (lf 134152768102578) (lf 1035953265466703958) (lf 134152768102578) (lf 134152768102578)) (node (lf 52232909840411) (lf 134704670638150) (lf 52232909840411) (lf 52232909840411)) (lf 3342703)) (node (node (lf 10738704538) (lf 8412553066105004310580) (lf 10738704538) (lf 10738704538)) (node (lf 106115221553312) (lf 1130507969201946632) (lf 106115221553312) (lf 106115221553312)) (node (lf 135255434215590) (lf 1071957875511640072) (lf 135255434215590) (lf 135255434215590)) (lf 1080962875676033076)) (node (node (lf 1324083581831888902) (lf 8265096210403906191418) (lf 1324083581831888902) (lf 1324083581831888902)) (node (lf 58829979623499) (lf 134700241305622) (lf 58829979623499) (lf 58829979623499)) (node (lf 2023635) (lf 1071941381091704852) (lf 2023635) (lf 2023635)) (lf 1008926172627337306)))) (node (node (node (node (lf 1597573) (lf 1106026) (lf 1597573) (lf 1597573)) (node (lf 828759099600830600) (lf 131953878499386) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 13758980293) (lf 1130525562596212762) (lf 13758980293) (lf 13758980293)) (node (lf 2039929) (lf 12348882964) (lf 2039929) (lf 2039929))) (node (node (lf 112710479126669) (lf 1080990361923141656) (lf 112710479126669) (lf 112710479126669)) (node (lf 16040452263) (lf 9150621000632472748108) (lf 16040452263) (lf 16040452263)) (node (lf 52232775721031) (lf 134701583761450) (lf 52232775721031) (lf 52232775721031)) (node (lf 3227943) (lf 8781442903887011250214) (lf 3227943) (lf 3227943))) (node (node (lf 83418980732527781374738436) (lf 125354795368476) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1515701) (lf 136354072559706) (lf 1515701) (lf 1515701)) (node (lf 15034212570) (lf 138004682096744) (lf 15034212570) (lf 15034212570)) (lf 125353654517784)) (node (node (lf 35736342700049) (lf 954862084163272756) (lf 35736342700049) (lf 35736342700049)) (node (lf 117111747289283) (lf 1130496974353940492) (lf 117111747289283) (lf 117111747289283)) (node (lf 16175177957) (lf 855760899175251980) (lf 16175177957) (lf 16175177957)) (lf 918844284206678088))) (node (node (node (lf 4630585349) (lf 810742494416699416) (lf 4630585349) (lf 4630585349)) (node (lf 90068884532267570048622602) (lf 9150666030031676768320) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 1827023) (lf 1130514567882424352) (lf 1827023) (lf 1827023)) (node (lf 3187075) (lf 8191102048734865047574) (lf 3187075) (lf 3187075))) (node (node (lf 385055) (lf 774704904928591900) (lf 385055) (lf 385055)) (node (lf 12953460909) (lf 8855419056655101018196) (lf 12953460909) (lf 12953460909)) (node (lf 66526426882121) (lf 134703329247300) (lf 66526426882121) (lf 66526426882121)) (node (lf 3277119) (lf 972878686393663536) (lf 3277119) (lf 3277119))) (node (node (lf 48930482233353) (lf 8486340038001930223660) (lf 48930482233353) (lf 48930482233353)) (node (lf 1126004372998078618) (lf 131956697071716) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 7181492323) (lf 675614715594063880) (lf 7181492323) (lf 7181492323)) (lf 1008892087766876188)) (node (node (lf 1335331) (lf 1008905279691817012) (lf 1335331) (lf 1335331)) (node (lf 8412670172895966150788) (lf 137999044263956) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 131957436235950) (lf 7453178237092054122508) (lf 131957436235950) (lf 131957436235950)) (lf 1008918476045942860))) (node (node (node (lf 319495) (lf 954873077803057176) (lf 319495) (lf 319495)) (node (lf 26391299309580) (lf 8855419050058031251528) (lf 26391299309580) (lf 26391299309580)) (node (lf 16174915729) (lf 1130525563267301412) (lf 16174915729) (lf 16174915729)) (node (lf 3326217) (lf 972878684917268506) (lf 3326217) (lf 3326217))) (node (node (lf 2214731789) (lf 7379562406379015110684) (lf 2214731789) (lf 2214731789)) (node (lf 1532083) (lf 9150666041026793046100) (lf 1532083) (lf 1532083)) (node (lf 103972048137830297449857048) (lf 134702925938750) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 3342667) (lf 972885278631592004) (lf 3342667) (lf 3342667))) (node (node (lf 981886983818403978) (lf 119858310889516) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 35738356162593) (lf 1130485978969063432) (lf 35738356162593) (lf 35738356162593)) (node (lf 1099008066820260004) (lf 7969741112153366380552) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 11543863340)) (node (node (lf 11611185315) (lf 7379562422871689527354) (lf 11611185315) (lf 11611185315)) (node (lf 57730333745221) (lf 134704670638100) (lf 57730333745221) (lf 57730333745221)) (node (lf 974899) (lf 972878683977744396) (lf 974899) (lf 974899)) (lf 123154362794070))) (node (node (node (lf 221195) (lf 123151745466392) (lf 221195) (lf 221195)) (node (lf 4228259887) (lf 136352864600136) (lf 4228259887) (lf 4228259887)) (node (lf 14295916739) (lf 1130525563401519142) (lf 14295916739) (lf 14295916739)) (node (lf 3227927) (lf 882793492593016864) (lf 3227927) (lf 3227927))) (node (node (lf 1543675923) (lf 116558702215196) (lf 1543675923) (lf 1543675923)) (node (lf 12819308695) (lf 1117019159478976598) (lf 12819308695) (lf 12819308695)) (node (lf 50033282596890) (lf 16845176902) (lf 50033282596890) (lf 50033282596890)) (lf 85770966892568)) (node (node (lf 2214846491) (lf 105565196386356) (lf 2214846491) (lf 2214846491)) (node (lf 5033746499) (lf 137997836664840) (lf 5033746499) (lf 5033746499)) (node (lf 66527500755045) (lf 882780300735184904) (lf 66527500755045) (lf 66527500755045)) (lf 864793387331960839)) (node (node (lf 10847144907794593103878) (lf 1116994970223034426) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 99740291233317385855918090) (lf 1130525562327777302) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 2056371) (lf 909815090625380372) (lf 2056371) (lf 2056371)) (lf 1080983766665396314))))))
set_option maxRecDepth 524288 in
private def p29911 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x17f42fd85eb01560bdc08681f3039a0e842ae4389853a02147a38067058a18e431b85ff0bfa09c4100835b06ba0bf41848f4f06ee03647c1810d1f5e323c5f98ca718220a1c0c3807f085e02142fe85fb00ba3d740728b75009610f405581cd08520e227d9cc0f030e2fba7d8cc0d030e2fb27d7cca718ae0954647467b8df619ea7d6c06b1eb303147ac86549f5712ac0944fa985fa323a7b4c5cb19411a36379868c9e9f18dc0758f529e8f18dc0e78250858b3d1c11bcf4f18ca321c0e0805f046e094c31c8637058a02d405f8f6918923e3465d827105320d6c7d0c35d1f413e9e062866d1f4b191c34f8f66858b08dc1628cbb052618dc7bdc2bf06b50b167a78c65190e07047bd8085046e18e431b82a504e20a64128802f1e9a309403f82c51f46039c62483c319a50b1631b82991ef602141288025058a10bc06c4fa384fa017c7b9cf7301893e76323869f03ed3d5e7ab869a9ec7061c0914f4f9ef608dc1348cbb1f462e3c072805b04ce328c13d86371e9e0d6c14e8c8717ca3d9c01d869b0c7e19540358cd3025e0bfc6024f4f9ec63d3a7c1c1731f0d3d8e7b18fa3171d3d8e7ce829d190e3dec11b82691976099c65181c504f63e0c7b14fa38436334a7d0c2b11e3e07da7cfc6fb0d353e760c98f7b046e09a431b835b1f370c8c1bb4f998dfa1a227bdc2371f2e0a4c31b835b046e3dec7cbc6390c6e09cc13b808905323e5a162c2370c7218dc06380cb06b60b14077827304ee3e5e0e482509f2b18dc31a85250a3e035c0d8835a9f27110c2924f918df61b2a7c7c6890dfa19aa7c6c63705260dac1ad4237846e334a7c5c691034d3dce7b986709f1318dc1ad80d906ba10bc0d280c51eb21a427c3c6370c6a3e16043815e9efb17fc2f9806500ce0c5a11bcf7919463df41e18c49046e32ec17f82fd180a321c02e81c50506085c10e81f718ca2e3c34d803d01c604cc7c0c63f0caa01aa1e1c63706d20d6a11bcf79194608dc12a8c6504ae2ee4042827b1efa18dc31a8c491ed2086c5c783c302c6057c17f82fd184a30146438103038a3e021e1c27b010218dc1ad82ff05fa0d746028c87026607140738f6900be069434886950c7e191c334869b0cb203140fc80730786340a7bec0cb019e3de46518237052632ec12a8c6504ae2ee402880a7053a321c0e2827905fe301410d8b8f1f0631240b98f7c9f07017c0fb869b0c7e19540728f691f0204cc001806a9f03017c099812303ee3dfe34086f30d413df66128103030e017c5f2821b171e04bc01d80e51eef048c0358f618cf63d5e37d86549e8b1a4c3aec6fd0ced08de7b08f791946020431b875d0ebe250c4b782371e8a0d747bb80d7052632ec7ab8f4f98920da46694f459e8a18dc7bc8ca306b60a747b085ff0be6301418b8f4f064e25d477888469eef3ddc7bdc36719a53dde1ae8f79194618dc4a1896f046e1d740408f61197618d419183771dfa346c7aa8f5d1a063ddc60284ab12b53de631b8f6b81123daa7bbc0db00ca32ec07080e517722e3c042804b00f6036422480aa9eeb108c2064f4f9eea03f40818f4e9eeb017431b835b04f20a740948c870d0607147b9c1f71ee3193c3514f6f8a7a16627b6c6a3018a193c3384f5f8c6e18d47af4f6b853209327b0cf61184a061c7b14f619ed2312405d80b50c6e18d4043815f02c605cc5f28bb90082024c33186430d623da462480bf016a18dc7b0835b06ba0dac1588cba9ed318dc31a817f0302309460280871ebd3d9e0e281f69ec318d406780d71ec23d962928d1a9ec73d146024f618c6e18d40c7818b180a30947afc10502c13d761588f5b818a1abc7acc6fb0cd13d5e31b863501ce0ac435786b50c7e192c3348697018a3d5468d85210a4e06a40b18f5702be30927abc16517c93d5621b8d029ea70ddc1ad4f51840e15ca7a7cf4d18490ca60f583289e9b18dc31a8f4b810e05827a4c4bf12b53d1e17e8cd29e8b0bfc6694f438bf617cc2b94f418c6e3cfe150835a9e7b18e41ab82cd0bb211042e34f3b8c1a0e9424b4f398c26161c3104f37828a05b2799c60f1e653cd630d862d8c120c943164f3385b60bda196c61b06593cc6304862c9e5f06842964f2d83420d8a317c47b09f90cb6304832d0c5d3cae304862a85a318dc19f834105ca092a15ec2d1057a0362794c02f0062152a793c09f035e05e2792c5fb0bda18f2791c299049111ce14b824a88d311a40668472954f006c01883b8953f0cfc1a1808903920a6412543298c1e0ca417a4a95952a2a9c2be8589153d2a9e553857f15392a5654b8a950b062a42790c2b31e3f1a6c37d86ae868718dc1a146b98df61ae278ec0cd036d3c6e03180f100f53c663688f178de61a0278ac2dd05e9073606880d50069072e0e581cd0c0d3c4e03180f91e230fbc03d4f0f81e206d2786c44701b118c630c86309e1703c40db4f0981e2018c1f6807a9e0f13d477e8efe8c6718243194f058a6a3c0e21f84709e0318dc50d4eff970213dc5c34ef981160e0477c4efd8a6a10fc2904efb80c603d41f5807a9df3107c21e84089def07c40f280349deb0fdc27d4ef3839e0922231c3f709fd113e227846301b13bc630a8af189861892563cef1158e12d45784ef18976131c5594eef88fe120401a4eed8c4a177c1764eeb85561742774c51108f613ea773c2ab04b9) (ReplayFast.packedGroup 6 0x9347ef8f96942f02cc0328637142e022414c824d04a23e5c00e80e900f5285e05983890be617ec2bd8f53058a02c431c8c0d01ea192c7b485d90d952466042804b014d22f645e88cb03b62462491c63714311b2e31b8635162a285c0a289228c97019403d862b809605ea059c389079a17cc2fd857b058a02c414083d101663e5c7bc864b173e319c64b80e10872193c5b786390bfa17cc2f583eb07de1764650862b1936125c2e58ad5113e133c5a3464f807233ac03781f90caa004c31f86cb0791192e0598f9707a20e242f985fb0af60b1405882810c9631f43278f9584ae25b2327c3cd17362eb45ab83ff087233aa325c63501ce03940708b9516ae3bf432540b387a20e242f985fb0af63d4c05882c501663f7c7da8fe90c9e1a0621e86808c9f0a0431a86530c9e039c0728b6316c22e0478385971625194e21a843919e9193e1e686370c6a193c63b8c1919ea0ffc2cb869f142a2c4c32381471fc1193e32983ff0d4633ac3278b810da63e52329c6370c6a302c63c859706fe285458983c9028e1b5406286530ce533ae34d86a30c7e193c32a86d319d53fa61c48fdf010a0f3416280b10502319c64b8b6f087203940778fe701ae1a0464c837f07921b2c369863f0c9e1954351806f000a07e27f3cf53181a3ed403280d9087e07f464e8fe58d3e062c7f1c6471fc319b40624fdf810a18dc14c824d04ce0bfc10f4fbb818a19a4336863f0c8e19543678ceb9f7601ba059c389058a02c40598c7d19d53f6e06283c90cda3f6637c86ce99d7021431b82ff0442323c14c8267049931f61e883cd0be617ec2bd82810c7217f42f583eb07de176424b862b1fb2172c44f8ceb15aa2d1c35784cf0c7e31f434d83fe9fb30f3467f8cf1190610e41bd83ff07923d3e35186eb0da533ae31b8b43142e08cc15943cd80be018463b40b381d202141c485f30bf615ec16280b101ce02cc1e686390c6a10fc77e85d90d02311c61f85cb0b2e2d0a1e6c0650c6a10fc77e80d9053230b2059c0b30502192c67583cd1e9d3dd60df82509e9f012c03286390bfe17ec2f583eb0aba04ac17f802f03fa088417b8c6704ce07ca675c0850c6e327414c824d05fe099c110464b8c961d7e17f8ccc8c9702cc14083cd07fe0bfc63643ff838a07e21e6c0b901661a8c32786d3079a0bfc66143cd87a20f241e6837b093e0fac1f78cea81630e241628c690ebe3d3c05880db0c963f6c64583ff1ee93e561bf83c887ff012c0e28f53181e0a2c7ca869d0c860ffc65a8fa9887e2e9a7cac28b00be3ea27bac2ff044d0ffe0428fbf0d521b647ca8681195e165c27b823d07fe094c20980aa8d03021431a8f748c973d3c05a875f058a0e24634828b00be2fbc7ed8c8b038a3f645b880e3185e3e0c60781f702061a843258681024604bc5e74fd987120b143af8fdb1e9e036c653804b18d2322c04286390bf617cc2f5821b0ae632e4629855f04e215ac7ec80aa9fbb08cc50b4fd98852108c6558caf0a9e165c5984fb38bfe17cc18b4f5f86fe12ac1e74f4f8ebe02141c48c69058a3f647ed8c8b1e9e035c7ee8f5f1f653f760e2828b00be3ea47a98c0f1f7e0a2c02f869f0c8e19b4062818b174e32d27a7c38918d20b143af8fdb191607140428fd91f7e0a2c02f86370c6a17fc2fd85f306b60c8c7be8f4f062e07dc06c8f530d3e303c323866d018a062c65a84430af632b4657856f0b2e28540a38b129fb7021431b8299049a099c1ad832304413f6631b807f0102303c6458f4d05323f5e01782509f673efc145805f018a19b4323869f00be18dc0fb8f67037e322c14c82509ebf02147af8fb31fab3e0c6174f5f82fe06046078f5f17dd3ea60fc89578ad632e23afc389058a17ec2f9857318d23e5c7bc8c8b038a0a2c02f81f70d3e191c336869d0c861b645d1807d1f7e18d42ff85f30ebe031406d80df01ba30bc5b88efd1f5232d418b8bef0646086c0de8c53197214dc12c856b196612844ab4fbf887232b27d4cf53181e01947cb8f7919162e8c03e86351dfa03e465a843b018a03745b88f951f520d5c7dbc0d9005204aa7d4cf5302f63c3a7cac43b087a32bc656859706fe13dc200475f8c6a1d7c7a98c0f031605fc65a8efd185d3d4e0438f5e974f18d4292475f97de3ecc0c0818f1f0e30bc7ca8cb487130b1431b829d07123e5c7d48f5306b60c8c1848ca706ee0d7405a82870102019c31a8ba704ae1d7c15886af0d6218fc32186a70cc63bf407c8fbf01b23e1c21e816301260014020823d0b2e2f727a9c2c51f520e247cb829d00ce18dc7a983c306b60c246538ba706ba095c7db842f0ebe3f4e07c80d89ea70a7431b82fd1ea53ede040825701c23eda7d4c3891f2e3de47d44fd181fa040c7a68c0c9f9f01ac0018122856b0ad40624fcd8b2e331a7e5c0930562198c7e4c6fd0d613f1e0458faf887a03621c4c389041a3eba7e2c6f90cfd3f0e31c85d89f7319fc37c866c9f5f0a747a78389010a3d1c03382c50c6e0d6c06c835d06ee0c247c18faf04a63ee215ac671056a3f0632786b69f7318d47dc8efd1f7f3ef460f818f17cd3ef60c3818b17fd3ee67dc8ca69f77001c1e44fb99f6a10bc7db80e50c7218d4107820716c22dfc2ec8b8b087a3c1c2e5856916293ede1408f5d00ba01845fc4fb580fe02046064faf838e014404286390bfe)) (q (ReplayFast.packedGroup 6 0x149463f4557810210e402e82810c7206042ec8c830b9615a42ab8f5a8c7f02cc1c485ff0be60c5c02f86430d9602cc16280b105020e2431c85fb0be618fc10d85d90ae6248c5fd8b811a16172c2b5889f026630fc1e182991932155c63e49239e42248c4b686811f2d248e7908a371692172c4918233194118fe32186cb016602c41c482c50c7217ec2f985d90ae618fc6318a370b9615ac1388c4f0aae25b231fc5fb0bd618e42af82230c7e28dc13889730b9616bc650825512d925ce045897304aa096c64b8b9f194215bc074804b166602ac2a78425192528de31b8299102f0c8c1ad463f8382017c14086391fbe342c40b81f912da172c34d82710c7e0a643578fe70566039c61f481784a609547bc8c988de303e429b81bc8c8702cc16280b10712190c6018bea8c870e2405885f3058a17ec2bd86430c7217645204643871217cc2fd82c501621b2c7b480b30de201742bd8081050207147b3869d0c861aa411e86390bb228f47f882ab19fe15bc5a146f18c6e3fd43788fef19311bc602e82c5050218d42fd85f3011615ec7fd80d7053210446338c97006210e42b78f4d146e205c0fe8fb10d3e191c33686f1018a0abc2da4ffb8c6e0d6a7fac63717da3fbe14c835a9ed302cc1c483231f652a7631a808b081a108c5d64a419906172c63b8569168528ee07380e516c51b2e0588389058a29047f786cb0b2e2a740738a3b06d23da251dca9d14821b2c0e282c50b2e017c04180b1050218e47b3869d0c861aa411e82a9055a176451d4a9d858a1b2c2cb8ff51fde290421a808301620a041c48a9d0302061c7fd82571ed20da431c85fb0be617642b98a3d05562d0c2b58bb71f06308a7fdc1c500be3fe611e86a90c861a747b34f698c7217ec2f985d90ae63fc46234a9d838a3e8a365cff51fde290402f82c5086a020c05882810d963de47b48a9d185a0604062866d0c8e1a7c7fc8b6f04363284627856b038207e27fcc05f0302031433686470d3e19a431f8655026601ac0028ca10ad607e254ec2c5016202cc041843514823fbc7fa86cb1ed22a747bc8fd100be0a041c486390bf617cc1e183690196035c0da81631ff23e0c5cf8bcb04b6313c10d85d90ae632845b785cb0ad604bc44f4ff9810618d47d88c0d018a19ac3218689029a13dc2928c9c9ed33de406d80e701ca03846168b6f173e0da4031804b00f60214055845503792a767bc8f6903023ec454e8c2c9ed3017c1408f691eb52a767bc8bcb1f0e058c02f82811f062e7c02080930cc2198c31f86430d361ac40fe82b30b5e25ba365cff51fde290402f82c5086a020c05980b1050218e41298f970d9609c410d8ca116de172c0728f5b03023ec47c18c2c8d973e5c0428ff514820b1421a8083016602c41c486390c6e18d42fd85f3053209447f3802f037e3d347fb8fa301ce301c2ec8573188e172c2b58b150d962d0c1fb80a515393fde0c08187180d3fd652082c5086a020c05980b1071218dc7fa8bed01120a641288fe7005e06fc5f48f4d01ce2f9c0bf8fa29feb165c6014ff38d523f241594c038c7217ec2f985d90ae6300c7f8c5cb0ad62d0a7f7c38901663eca5ccc255173129061c48a4118d93fb601d806a94830b141c480b1068e3fb461583690c72176464185cb06c629027f6c2c5071202c40598fed18ce165c5f5805d086a020c140863901ce06042ec8c830b963d6c12a8c4b04362dac09988a49fdb2fac02e843501060a0431b8089053209341288253005e3d3460581871fce30ac0738f5b0b96320a7f3c5ff0be60f0c18b4fdf98f23e562b78cf4816702cc7ca8fde9fcb1bf43314f5b9eb60aca7efc389058a31dc7eec56919053f0e070868117353e5605982c51e4315bc2b58cfe9663302c2b58c22962703bc02880a69537031433686470d3e07f2537c08100be07141ff823d0d3a285e37e86a8921306c41bb464f80be0ffa059c3890bf617cc2bd864f0166248c1198b448aaf18dc7ee8b4281672424327808107120f347a982c501620a040598c0b038a0ffc34e86430d5208f42cb8681183502ce31c864f0456285c13881d703d224240598389079a17cc2fd857b1ea60b14058828101de1a047e1855714de1b2c3258c7c94df172c68545578c6e18d42cb8a6f142a2c4c5a18b31028a172c2ab89210722029454d4c7d98f22e041ff80e51e41285e1c485f30bf615ec4b649098c9e0e241e685f30bf615ec7a982c501620a047cb8909142e3e540408b9b17262e541ff80e702fe3db250bc4391f2a2eb2484c0b301620b1431a8a17121210ec21c8efd19f5285e03280db01ca03845ab807b003604aa484cf970c9e0e242f985fb0af602c416283cd1ea60a0431a8efd1f2a02045cd8b9317663f941ff464f87120f342f985fb0af63d4c16280b1050218d450b8c7d18ce303464b8b6f087203947ef8b9f0072193c1ed83d71936324c77c8c99121203e477e8fed1fce327427b87fa92132e7c6068fb50c6a05e461681671fd624841fb89089fdb14dc1ab81bc9fd705fc0b380c5012a3fa633486fb0cc13f7e7ef8a17071231f45b78c97010a3fa41eb8c9301de10a402980aa9fbf02c450b838918fa2dbc07282c5192e10e463380b3079a3d4c14086391f2e09c40428fe900a20f6c1eb8c9b192603bc2148fe70152035c235853702ed31f631b80890532) (ReplayFast.packedGroup 6 0x41c631a863720df0ccc50346738ce60312836c33320a718dc829506b97fe13dc5fd4a9d82ce340c21a8a9ca0d3404c648828719c5419e2558aeaa0cb031433486fb0caa01ba831c413081941860978124a0bf043c7ef8c24a0bb165c200490f8c6a13dc4875013850a404a82dc6690df6195402d9059807e0f5c03750578822326282ac2fd1999414e2cb8a1aa0a30f747dd4a9d953a33d27ddc05b1f75413e19989e8a09b031433786f30d7e0d42825c13317793e5e0998f968ca7194c68184311a19412633480c4a08f1a0466c5045840e171a821c35f12770ccc49d5041a03209fc648503f818a3d6c33486fb0d5e4044648825518b140f67da8c0d038a3db281dc437183140e621b8cd6a06f0b0c1265035a06a0a2c1468c6ea06b321c1448ce2a0671a045dc503186be28c2817c05b00fe3dca816c635193213dc58b4fcf8ade3f3a7b6cf6d03f140ae2cb8b18a047016c811502985123dda813c33306954096298851e80e7016c0395023807a01aa810c13301c609f47bb4fff99463ffc632501f8d02326280eca3d1915406e02d8faca0330a1413d8ca89f03016c7c0501780762f2280ac05b007e0f8c0365013851a328a808c35f056d3f3e1eb83c89eef016c7e786eb0d4607dc00780051eed3f3e02d865d0d063f3a7aac43b1ea93e067c08668a01f3f1434546ad8ce208ec37586ac9fff07247ff500d80ca04aa803c18900fe401a363c6f90d8d402e1478c668dab1b0c36a5009810a18dc132824ca00f0d2c0a586c10dd61a3a7f4cfe90189401633580c49f1f0ccc0628f8f0295400e6458333195140060448bbe9fff18dc0448263049d3fe636581a49fdb0bf41b94fd3825e2f4a7d5c6590cc93e5e08181229eeb11ec28884fc9e8f18dc149835a9e03020411d4bf58b7217ec2f98570977f18dc5df4bbd80b6038c0c081a502463f1434a415f810e18d431b815f02fa02347a98fed177a04e45f44bf39f1a303a5dfc1cf052e09425a7c6f30cdd28f62ea85c293e711e4267848e90b319c4062482398263d4c5fa48219f1a3e5a16ccbf3047f3d4c60841f585ae0bba087c2d9169e3eac0878f53047e17fc2f9863906360c541028f47041a09c44b7410f821e2d3c6078fab182609fc16c85ff0be608146058313063e07d41158f0113ae1e6616b83368f1b3bc458241f580be30347da81c51ff1043e5a782d903ea043c60541f5847e3d1c4b7863904e20834608410f969e3eac0fa810f0c9b0c8c1b7423f8c72022404282730eb1043e605805f169e303c7d58c1304fe0b6431a86390c6e28f46038799140a25043c7878d1eea3044351869f063e1bac37c897910b21934355823f181a094401981bf039209dc07581b5014a2efc20789f3022e043c60d83f500291e6651e8c071f563fec0328c0b169e303c60982d90f32036c07280e1036a06f45b08b930c960214227479980be09fc3cc834910463dd435186eb0ce23f4c41080c49fa710bc7e94f7580be18dc7ba479980be18dc3cc82b10d661be434f8f759ece07dc7ba8c0c9ff717fc2f9831a947b2d3c6078fab18260d7c51e4fab969e3fec7d58c0e969f0b645a74f7b86ce30425a7cb4f1fea18dc7bd896e969f17ac2ff85fb0be618e47ff896f05862d3c80083130416081c611855f168a15f459d50018bd617ec31c8217064e308c2af8b510b122cea16cc2d91e013ffe2ff85f31ea60c547a985ff0be6084418d4ffb9fea3cf440b8ca68dbb336421a8ce2866b021c31b824f005e3d3216cc335068e3ffc19b82d90dba3d4c7fd46dd84a618d431b8c0d0112093c126801d006607240e780cb01ae09e4147829b082230246058c0f184a306c12d805f03ee020c21a8b930d4602ac37584130dba0ff41be842918293ffe7ff85eb0bf618e48018c09200a0c7c80050058bd617fc2fd863905ea4002801cc111046094c10b8323181e28f412b82ab06be2e4c5a78c0701d60144055845b037940064eb81db0abe2cea7ffcf53068e3fea7fecf530bfe17cc18a4ffb8bd617fc2fd85f30c720c5418d8327041a081c5a8855f168a184c59d857f0c450cd62f585ff066a0b5c4eb831f05ed3fde01d8bd69feb0a847f8c29301613fbe40b83769e7b3d4c2ff85f30c6e0a9405882a1102e0d6c79e83169fdb04cc0978bc31f062e4233bc6770dfa195a7efcc0d0b2e306a77fceff16c13eae7d582a501623f4615084411f8717ec2f98c7c9f67110406c4fb184f609f463343cd879a319c64b81fd0ada32827d5c2a501620a847a08f3d840e3cf42df4fa380ba327464b8fd1031e3eaa7b4c43718ed3c8607489189907320c7908b9102ca2e4a790c16b02ce2efa641cbc3180e05a45ca4c7d8aee171a40bc637102d318e15280b0989f30fc0c08bfa98070b5c1764b999fee2f9c0bf8be8968730b40bf8181181a3d4c5f646a78df61a9a491c92317322e7a520c089053218dc12881bf1f4528de31a840d153a104c01c809483ff07142b781fe92e71be434f496d81ca03845ab492384b6095c62746cb8d2a196637c86588c8f017c7f646438266069231fc43918ed155e02e80c51f7204a2059c6350c8502c61c482c50c6a17ec2f980b1050202cc365863f18f22fac7e1808b00ba15ec63b84391f6628dc63380810aae30ac1e180d7082200c47a68c0b030e040c062866d0c8e19fc09486438956))) (q (q (ReplayFast.packedGroup 6 0x1adc06b827908220e0404c90010522325c6498c8b007e0f5c072906481330d4404586350d6e035c208803304f218dc3c9828f049e0264507c6812121026612981470be618d41a885fb0af6022c2088381081a3d540c5807f00b618dc06286690df6195467986810132286c50c85af143e116c50785111401026603f805b018a19a437d8661011618d42068413028a026451b8b9b203f15bc54d4cf380b6340c82c8cf28f27051c651879301ba407a35bc351028e3d540c5807f00b618d482686b72002325c80980c51df2416c649504d811618dc06d80dd203e09440128fae8d6f051c1a390350c6a0d440458f55031601fc02d8637018a19a437d86610d6e1e4c7cec25100663e5621e841097eb00e404b4793828e3d5403f818b068e40d402d80c50cd21bec33085f30c6a0d442fd857b011618dc64b8c670ade28640a2901f087a00e483180948d6f022c03f86350c6e328c126825104a600cc0e4840f18ca104c211803d012e2ee21a8c4f70d6e424c27b879319321adc13c81471eaa062c03f805b06660d441488caf01ca41321a8c4f70f26326419986b704f2062c63c81c500b60d447ce86bc8f27051c7aa807f03161adc13c805b09ee0a3c65780e5019e2efc63c8d0d1f2a2a6a35bc14709ee34347aa818b00fe016c35b8c99050e2fd43c98cd90f2a031433686f90cfe1a7c835908e8f2b038c0729083187d1e4e64c863706661e543c980d901f6415a5fac14709ee343435b8c99050e3d540c5807f00b6425c06280e301ca30fc6578f8d19b20ccc84a8cf50c6e2fd468585691431425e0a384f71a1a1adc64c82870316016c33686f90cfe1a7c84b8cd91f7a41ac63c50978ce21bac37a8d0d050e3d541998cf51a1a42542e485b70ad2342a84ac637143617ec2f98a1f0b5e15c450c46b7828e13dc6868f55031601fc35b80e501ba32bc8048baea1273fd466c506b87120c247c6906b1f2e30fa847c2871f7a31e235bc05b0c6e022435b4fbd80b63d9a35bcbbf04a231e40df828b1ee5051e03f805b0c6a051c35b8fbd0116111480e841119f632741c08ced007e0f5c3408bb301ba421c13c8295053e32d463f8257038a08ec037908b8cb21aaa843c08b088a18d420880270c8b19142e14fbd8d6e01fc02d8d071f7a09e414a829f05420a6c65a8c7f19ba327407281c5031233ec2188f6d0ada34627dec4410d6e341c03f80690b86175465a82351a32327484381891f7a337417f8309044d421e13d85c70ace33ec67fc0e508624142678c2b71e3e3d9a3afc75f1f7931ce1b38ccc8d6f01fc0c586b704f20a5414f82a118e6335c6548c6f211a3382639c6b705360a7c14a827901ae033c27b818b028e01fc31a908f081a1a0420f841106f242248488c7308ae421c6788ce707c633fa678c3dd07ae33c2639c05b0b7a159c6398c77211632b2639c05b086e3f8c639509181ca03745d14c7380b61b3c34f83c907ae0ffc6395089831601fc02d901f192e324c06e8039086e4222847c29f052a09e46578c791a1633d4846c0e5086e15b4828508b838a18dc2de856703f21a7c37c8a1f0d561af411d82ab069942261eb9064a0eb0f5c7dd46b789ee062c03f805b0c6e41d422085c30b92175411a907f19b23264657835b01ca09ec1ae82b70d6e1bac33880c5086e33d283fc63520fd421e31b89f0a1073e34657507589ee051c31a84410b86171c2ea8567046a41d43a9907f8116104401386448ea711042e185d5046a415c3a980d900ce3f0a3a9ccaf0c7218dc3a95075831601fc64b901f20ea328421b80dd04fe414211ac6370112094401282348ea702145d7827304ae1d4a82bccaf19320d1c31c863701f203bc61f8373175e09cc7f5c2572085191631a808b2106103211ac6390c6e0224126825101b2072483f414981fa04aa0a3c145029208d40a38feb01a60a843228cdc9fd72ffc31b8feb19ba0d6c1ae904b18860f0c6664feb8c6e0ccc3228c9d004a00841284147828a051c03f805b1fd6415c13c829505420a6c8238c91207232a406e803904ae3fa40495057888218d42e1905701161034842c41108be420601380d8a0af11042e385670b8617547f584f7046a05240a2814700fe18dc8358cd9195e342c1ad80e506ba412c61f8fe72002326467a827b086e41427f5c4f70c6a18dc1998feb004a008401380d301aa094482b423580ca08d4322875f19b9191631c863706663274044829b049a09440e48441210108d60328feb046a421c66b423580ca3fac27b8149028a051c03f805b0c6a10dc8428441210e411c66c80dd0072022c206841108260de404a86650cc61be437e86450cd6005411a80c4a10f11042fd85f30542171c1848576a10b019431a844120fa3264648808b081a0a842e1908388be03627f5c4f706663fac64b901d19e942062e180d90baa41fe0778276a03b18dc044829b04a200cc31a844508213fae19984f7028a051c03f805b0c6a10dc7f580f9088241f464c901f0116103406e803901b2104c04a82791fd13fae21b84f700fe016c31a844120fa3264616901f01161034071803908263fac13c827f203941f622085fb0be602245df829b18f941ee2e185d5195941e668d84ab180941de3408bb2a08f33745d484f7208d407e64e8b9f09ee407a83ac5d5191540ae8158cd8953b2a7461e507399ae) (ReplayFast.packedGroup 6 0x1e4c1bf856f018a19b437c86cf07920f7467048e7813218d4805842f0a4a416a206c635085e148404c81410ca6022c20686811df23bf4298845502f2339c54e8cf907c2239a82dc42f20b23d5468d8439059141662178a3ca017026431a863720b6416407d8a071006201406c8333201541660c4807f00b6416c51e903520b20312835c0fb2099243e0b3890ea0b3026431a85fb0be615ec164906320b128f614a8a3ca0b7110481a9009013218d42fd85f30af6416c7eecc871fba2c5a82dc0990c6a416c831c56f162d416e0c4807f00b6031482cc0990c6a18dc837875ea0af1b3482ac6fd0db14136044828f01b1411e045840c859318d42fd85f30c6e340c2bd8b17140e2c6440185af06662c7464b828f059140de02d80c50cd21bec32a806f000a3db2164c6370112093416480d8a06703dc0db500981ae034404c86350bf617cc31b8d030af6281c58c8b17066616bc64b903716393ffe633835117353fc65d4835119213fbe3c982a10c6e0d6c31a8efd1fdd3ee60628fb902493f8e06286690cda1bec37c86550d9e01b400383c69f9f18d47dd4c7d8bf617cc13c8c7c943f0314334866d0df61be432a86cf143e0f1a7ddcefd18693ebe0a0817f17320c2461a4fa3852628027cec6351df933ce31a8ced81161042671cf7d01b1324e140828b18d131ce033829101b12fd631a8efd185a0d445ca4bb999460d445dc4a198bf617cc50c4a3786be279a50fc00700dd286614a8c7c91bf022c31a844308220e04290840d068e050464b8c9308720f5c6518681210e3bf422a8b9f02f20a54616837302ce322c1af88de81333ea404c4a15837e3db24f8c05b13e1283e21f85248ebf19b437c869f194602245df8c87068e40d402d8fff038207da35fc43120fa3262151c27f051231a211ac29b0469051e31a8143888e149204cc1470132050c67d82a30d7e19c466e875f07eb346c1fa8287087201fc02d81c513e315bc7b646718d7e01fc0c486708d7f037483b46719a360a1c31a8cfb0872022c02d80c50cd21bec3308671196a1a0421e86b7176519c668d8cfb08720a1c02d80c50cda1be434f86bf1a360a1c67d805b03fe31fa151c1470132346c0a18cfb0872022c03f8c9d177e31fc145856f13e20a8c66e81890ce127c604c8c9d02860394826828f196919c63388fbb19f519c631a8cfb07ae3be46764143828e026468d85fb0be618dc683814301c6039406e8c43196a2ecc7c68cdd06a232742cb833319f615c468c8569142916562b78a1486a30a3c80441438132341c0a1835119b90fd682a8c7e86a3051c04c80b10c6e0a4c639835a854701fc02d863701122efc14c8f7918fe09441ad8253051606fc1ae81f70d461a6c37586fb0ce21abc06282b102fe32d47c68c428287051c04c8d1b028640048368c9c8287051c04c8d1b086a01fc0c4805b051a031433586fd0d5231fc0a18c9d0b2e0ccc0e282408287026463f81471a3610d403f818900b60a340628143196a0a8c2e58d18869b16542f342a381120a34062866d0df21a7c31b8f5b04a6093c0df81f68287022433586fd0c8219a437d8661013201fc02d8637051e402412682511766094c0df803917ea024c1fa8143002902660a3835101320a8c1a689f101ba411c14e8a01071127c604c814706a20a8c1a68793050e022c7aa818b00fe016c31a80c50cd21bec33089f1071232a450c90468d6f095c35b49f186a20a8c35fc29114010d360c5807f066627c41488a0f011618d44f880d708220e041bc8291050a08ac7aa805b0c7218dc0628a370cda19bc33886f90de61bac36786bf0dea0d3434082731286287c2db8ce3055632b250fc6370c72286c2d785d9143d338e02d85b707920aac1eb8caa93e327c4045806701b63eba4f8c28500ce08ac31a808b1eaa016c31c8637018a19bc37986bf14020d343408ef9087a338c139840d01b2287c4a18459055632ac4f883d7195928de7aa828500b6031433486fb0cc232ec04586352066286612b843d0d6f418c5fa42a381320d440a38a3705461adc06e90470526283a35bc14706a2026451b82a3011618d406b841107020de413c8f55031601fc02d80c50cda1be43678ff1028e1e4c02d8cd718de3f3c66a42a384560d1c19982a30be617ec2bd86370d6e286450d85af0576287a35bc5f30bf615ec64386b71a0528de1a88a371402283a51bc099028e28dc6798f9d1eaa01fc0c58793050e016c062866d0df21a7c0ff80b118dd3e760588cd699e728041a84a37828e0d4404c818b00fe0ccc51b8637143617cc2fd857b143216bc50f8ce3887a41fa51bca3701ba40ca51bcc87038a0a1431a808b1eaa016c06286690cd61bec37e86550d5208ec5008cbb19e6095c1c08bb9084a103a500c635011610f407d908108211ade31b8a190ada347a04cc1470c6e026435b9001192e324414e835b07120c241ae8f8d17da30b408184ab2096051450046b7828e02643c9835101163d540c5807f0c6a1adc51b80d704f20a64147841119ae31bc65483810ade039483a8cd4946f1adc1a88635011618dc7ce4793858a338a35bc09906a2051c7aa818b00fe016c6518c6719220a2c3c9904d1fc61ada3c9c1471946319c1458351011618d406b84110702422235bc67f1f462fb417f8c8e81330d4404581471eaa062c03f805b0c6a)) (q (ReplayFast.packedGroup 6 0xcc407282c9029e42440428c8b177e3d0a164c099066203740a780e30bf617cc5dc8bf51fe20b248008291193a28041fa8ca10ae215a481642c9866203747ff814f177202642068cf90591103604c814f0c6a17ec2f9857b20c640220a7c441147a0cc4072867119520ccc31b80990c6a036c84880850f0a036414f8c6901c630bc05a80b700fe016c2ff85f306263d9c191814f0d450cc6198840d01621034252842f066218dc2d682a106b6171c2e1835d0b92216c8438207068e030c7f788df11ce3da463f48e780b633c246fccaf086632d242dc2a10b5a0d1c3a99087193210cc7f78c9c900b0d7c4f2440d894a10bc31a840d20721ff62928cdc881b1ff4206414f8dd606d43478163029d1afe12b893c881b1294217833101321afc7aa87fb100a10e42068cfa900b18d43c98d1b0a423bf42988373189234541af813f10b51fee7df8cba8d7f129419887531922325c21b86bf11be32723a9c42f046919c611a8c8a894b0cc425280b1094a0a8422085c7040e19c236cc2a106b60d7402d8f670d361bec35782b70b921ade22085c28ce33f44252c0990ff641cc3fd8753100a01fc02d84a5066219c48009041018a19ac37e86d90cd21bec33080990c6a239c3c98a1919b2022c340843d0d6e2ea2473c7fb0ffb18dc31a809920dd1fee3a984a5066219c480080990c6a18e465185d919421d7e2e58b1c8ea7201403f805b094a0cc433890012082031433586fd0d521a2414f875f0ea611042e3856719ae41446704753853e019c04c807f0c6a18dc199878702a2003c11d82570882421c2e380d90ea6159c0778bb719fe2eb23afc29f200211042e38567192e414465046718ebe0cc404c86390ce21fec64346718ce2201403f805b0ebe40d419880990c6a18e454d8d03163216bc2ec8b1c8ce3201403f805b0ebe40d4062866d0df21a7c33887fd066631bc0ff87928ffb026431a8637140d19c62f9875f0bf615ec04c86350ce231bc83187928ce302643af85f30bf615ec31a8fdd0ebe201481a86710be617ec2bd80990c6a418c03f84a5174e346c8468d1e8ce31d7c2f985fb0af6201403f805b206a031433586fd0db218dc06880d7087e10f433887fd04a119c665186710ade40b23afc80506621d7c473901919ae01fc02d80c50cd61bf43548689094a026431a863706661e1c0a8814f001e058c11d825304ae0954589805b1f4d239e402875f08820cc411a8c96900b06240bf8fcf11cd1d7e3af83312032129404c807f00b618d431b80c50cd61bf434486a9100a31bc199878702a2053c00781630476094c12b825516272e6c5898c4a900b19b437c869f1f791d7e220907d18fa32440c4875f07ba32823fec1bf205d129619884a50162129419882a10882171c2fd85f30aee0bf465344a58662129465647fb8bb218d458c85fb0be62c742d78ce6894b0cc465481890ffa02643fd900109491ff61988441013218d431b82352006281a252c4a519151fee2f985fb0af618d463490631975129603f805b06624064062866b0dfa1a2411580990c6a18dc801878502a203f408184a48ebf01fc02d80c50cda1be434f86690df61954633806f000a07da28cc635163908de81a8c93046d12a67d8828318d112960958bee8663026431a87fb00ce0a44198842f09490cc63fd833103123ebc7c68f9d11cd0cc63fd82912002019c1528099028218d431b833109523e341ad835d0612146483d82c50ebe03ec50080d9010a1ff40bc85970e7a30fc0b38bae8ebf30b45f680fb0266040c06c8bbd010a059c5cf451980fe016c64b834d050e031433686f90cfe30f2254c3310ff6400404c83f4894b03ec40280d887eb41cc64b434d8882340a198c7fb2002026431a8331095228f416284a5069a14941fa44a986621fec800809908820b14252834d087e0fd2252c3310ff60a441849001013201fc02d8bed14020a1c5fd80c514324154335434d8c6a419a198c7fb0522400404c807f00b60d3451e9069018a19ac37e86d9094a330c03f805b0ff64004148834d147a41a40628067013218d431b833106661e1c80f434d8ff6400403f805b069a110483480c5095210fc66e44a98cd61bf436c84410ff6400421f8670869b1fec1489001013201fc02d844120d2031433586fd0db20d34252cc910f26280450c8cd8869b01fc02d80c5013218d431b906f066319bc37986e90ff60a4480080990c6a18dc3af85191402281c58c84a9094a3264198834c998719ac37e86d90ff6400431a85250ce3026403f8d1b193a19c450c8d06987b2fe47cb8c3c94330dfc82e43f587ea3272473c189031633723fdc8e70ff641641498a010ca51fee473863705260d6c1b38f7d013218d480587fb01f6280451e80d918f20b1404487fd0b2e319a3fdc8e70c6e0a4c1ad83671986402c473863705260d6c1b38f7d013218d42fd85f314320b142bd856f0ff6407e07d80d8a017239c7c6901f087e402a80fc8e70c6e0a4c1ad8367203e330a619c2930c6e0d6c1b38f8d1865407e22088e7058a18dc149835b06ce31b403f805b0516407a805c18b02fe310a54ec2831ecd239e04c88e7153a10bc8054a9d91ce18d454e8a0f19b92a76473809903162a74805ca3d19ae1e4c6378cf98c6a17ec2f9856f19cf15ec58b4a9d91ce31bc03f805b087a110466c8cd7206a) (ReplayFast.packedGroup 6 0x18d434d80871f0e058407e815f06ee06b406c842f05b20314040808307e90b6605982fd00b619b437c867f05b23f4c09142d981660bf404c82d882bf18d431b808702c203f47c3816301660a74184835b06ba4004033805b1f1a19c40af8a01019a10bc0408f89018a2f0c01d8f808d3702cc11f865385fa0264608423f816617fc2f9823f09523d4c1a68f4706ce0c5a254c0e501c602cc04c8bf3180d08fe05986350bfe17cc31b823f04f20d6c1ae8653010e3d4c7c381611fce0c5c0b1802f01fa0d9c12884a91401194e31b80b304f20d6c04c8c0b04fa3dec607423f825602cc0588653085e18d431b823f010e05840118f8701660a846194653816608fc7fa83318c6a18dc043816101fa00bc7c381631ea602cc02d835b1fce09441ae815f1402020406286690cda1bec37c86910cfe06940918be8847f04ac05983470132303c60d8c0b047e10cc21a8fef183d08fe04c8c1b010602cc02d80c5148219b47d28c0c825702cc04c85ff0be618dc149835b06ce08fc18b40b3813218d431b80b31826021c0b0803113e202640598823182618d45eb812f06620d347fb8083025631bc8008bad0ca6406c0c781811f763372329c43119ad04ae04c80b3104604ac0c781811f9e3372095c331016632a404c8823182618d45eb812f069a191c32a86fb0cd209f4041805b018a10bc21987fc81670cc404c86350166194c0339001175a191434d86350116026431b812b0f0a3062095c635011618dc09586cf0f0b05840188f948d9f026402d8635181e2f9c7da8c2501ca10e4062866d0df21b3c21e8cf306f20e0460a83d7078e12ac2928c1e825710f46798031025519160338445053e1912329c63501660264329869b9f26053a329c331054602643298cad183231dc0728f531771194e19880b30bfe17cc5d382a3046a026402d8c25181e302c598843901ca10f46798381182a0f5c81b8ceb001607e211ac09900b6111480e8cf300620e047a68c15181e30646058c0d007e0f5c072806f0caa1bec34d885b07fd02ce04c810f016608d480088df1ea62c4c05982352002237c31a8331069a3d4c809805b0ca62fec5ee8c99007604bc0408f81018a10bc7aa85251a0d194e05982352002237c31a8331069a3d4c809805b0106194c062842f086610d47b246538132043c8008a3d00b619a437d86550ca6165c3c28bca8ca719a437d865500b61e145f24235976e02cc1988099021e08d480088df1ea60d3458990131f52194a503c35f0349194e46f86350c6e021c0b080fd1ea6194c04c810f00b62ef404180c50cda1be433f8a3d140e165c83c906117c9281e02d8bcb140e327251eca3d18092ef602d8c9917f62f746838081025e12ac7dc423581660cc481a8b9b0ca6026431a8c251836302c5de856f0106026460780e520a2308a059c099088202cc11a8067053e30640438c331f0d08d62208bbf088218d42928331088208d40438f531f0e0d3431a863702c2008c619829b0546016c5ed8c67202e2fac5e48c7f010204bc7b48fac97b70cc422080b3046a3d4c1a682a317732fe45f68bda846b0a8c04c86351836302c2928099046a30340418c0f01ca016c0a78c1f20763e9a059c4410c6a18dc5dc80871f0e058401180b3053e30ce06c80f917eb03bc0be40b388822ee47a98bbf06620d341518fc3053602cc63c8bfb17ba2fb60978f76977f026431a8525029d0d3607180e51faa4242059c43101060a8c31a8637010e058407e8f5300b60314334866d0df61be432a867f0d3e0d347de8beb179202cc830434d9ea62f2c5f6834d18cd2ee62208331013218d46078c1b04fe020c5dc829f0b8e159c6118cff177b060c0a78efd180d2ee61988099181e18d429280991816020c13f814f183e42346114bada0324104645434d825e191a198c099021e18d431b840d069a304c3c9808702c200c4198859713e33e5466c4331869a0cc41478c90869b10341a68bad20020a4433889f0975b2eb45dbc5ff0be62e9c04c8c18975b0d3431a85250be610342fd857b206a0d3404c805b0c6a053c5d6808b082200c41bc83811e9a30546128b3107ae10e41e4881b0d9e1be433680c501ba1a045c94bad8be610341a685ff174e17cc2fd857b0132309460588df01f615bc044828f10320362338c6350c6e19c246fc09920bd0d361a680d7081a400446f89f0975302042ab4a0197da412c61649f18132043c6128a011fbd0d3604c843f01ae034408786350c6e27c41a68c1902c200bc1288c970b2e280467a49f181ae280404c814f081a40d42ff85f313e22e9e7a9831a93e310bc06b80d10132043c31b8c251816306c7ef808306a209445c981bf01ba27c25cdcf531ff52c4e0c68c0517f628f62cb8bec91bf3d4c46f4a078956418246fc5ff0be6084418a485b8ada308a338c0871f0e0584011867101b11e1601d812f00d519c607680f702f912967c88654881b110451e4331813218d431b8c131922021c19843f5813218d431b8c1b19320cc67eb8160829f06340c88bff1ea6307a04cc33101b6038c0728099029e4244617808501620b2615084410786338a0a7c0990662038c61940998592026419880dd029e18d41fa8ba90f261a0481543f58c6e18d404c906f0593026419880e5029e18d416490911976322c0428bbf18d20fd44ab8b1687eb)))) (q (q (q (ReplayFast.packedGroup 6 0x67c63c8caf187e017c1af80e7069a06a46838525085e0fe20d4c0991702018c61f818900fe18d431b8f55018a28c44f48669028a1bec47286910c5605e40d480e90a523c44682419f817e02cc31a83f5141e067a1fcc05f011218dc06b824d04a63d720cfc0bf06e602cc31a83f90b2a0d7c2bd8c870c7e31fc27b8797033d165631a86391892310c27b85d90ebe311a2bdc59500be10d41b9819f06be17ec2f9857b19f615bc51c459581ce017c151818900fe346c7aa80c5066219b437c869f043607dc0e08c6487f3026431a8b631dfe40c21fac3730c6a31a461787fb00be067c5078cb483f3017c0fc419f8546062403f863509ee28c444681a1033e14540628b4f0dd10f3604c8637171e2dbc5b18597066628da059c0bf0c7218dc0598089053609341288025039209dc1e680eb1f650f3605f80b30c72022414d8637049a09440e48277004a094c3a982a3031201fc1fa83cd01322dac5b18a3b00be0d7c7ae43f581322dc41e6c0e91f6504ae31c827301322dbc2ca8b70816702fc31a812b19320ccc1a683f51dfa02645c0804b06660a8c0c480b30dfa1aec1fc8351888203c4031807b079a06f2059c099170203c403f86890d5202cc129891902c60d445ee43f5993232bc31c863704e62ebc12b8942869b32641998caf06e630fc1af834c879b17ec2f9846107e90d3631b89e8825702fc31a85fb0be618e422083cd1dfa03e43228671069a021409580630096194c198412b8c6a3bf404c812b170d0fe60c4835d204d0d3619980bf0546062403f86350c7218dc139867f069a095c070893d0ea2250427b83f918fe03140e286ac8cff026431a86371dfe1afc5ab4671866603e431a8efd013218e431b85fd16e232d403184f706621e1c10d827118a624f412c8ba3009602ac03d8efb1e263cec5e78cab1966122c4fa464581f218d477e84410546062404c85fb0be618e45b78c8b18ce3274031805f086613dc1988645010a012c329c07b043609c42bb80ab08ae16f2322c09916de18d477e8c9d01f201fc5cf80e1018a19a4335866f0df61bf437986610d121ba432281b70a4e14dc2898c9b093e325a322c0e100fe058c0a6821b0006248c04943cd888202fc151818900fe18d431b8373079a319c6348c2b06660d7c073877f13ce27941fc84f7018a31fc33485210df6149c34881a902ca2f221e6c4410c6a14941e64595813218dc5b18feb16ad12a633780c4879b017c05f83730546062403f8637082212a41e683330c8a165427b8c4306be039c4f383f9018a19ac37e86890d5202cc12a8c5f043633322cac04b06e617ac31a85fb0c7218dc19889e506be3bec10d85631872309c2ca8c468c8b012c2f586350bf618e431b8cb509ee0cc477d821b1956158c6298cb90b2b153c50143cd8546062403f8c8b185a32740738433018a19b437c869f079912a631c863704e605e425483330b2a191427b8c431fd62eca322c6350c6e279449e835f04ae2e522cac6350c6e30bc5d18cb502ce13dc46b44a98c6a322c5cf8c2d193a059c1af84f711c1104604c86350c6e2dbc5b88b631dfe0ccc40243f58aee16f21a8c10102950d3631c82730c6a18dc5d18bb309ee24f4491821b066317fc2f9831285b3026477f8b8716c641c45b7835102f2243c5ab423f80be2a6a0a1c47b1de902fe31b80bf01120a3c1288025028608ee07d8237887e03620a1c40d028617cc2fd857b013218d45b58b8f16fe3bfc83142359fd2025a05fc40d017e417a0b0c2b901b1057e15d80d8817f103405f8143013217ec2f9863716d62ddc5c08b8f0666165c2bd859516fd050e2ff85f3043a0c4a095c4f7013218d431b906f16ed02fe04c8b6f043a323a059c23b001e07140a88c7909ee31fa04cc6370166057c05f829d06b60d74184809902563e345cc8237088619c2095c099017e0cc40594099816604ac79e80bf016602641c4812b010e0a740338f870c6e0d6c17e8377035a0364223830902be2fbc0c78cb4813304ac05980bf0c6e0a74184835b06ba40047c68671013208dc22382c4825702cc32980bf816618d431b80bf011604ac7a981610062104406b844306b63f9c1ae8236825708d405fc0bf025602cc0a180b08133057c04c810f1686165c627414381663d4c31a863705420d6c7f3835d028608de31a8637010e058407e8f8702c63d4c0af82372096063c621423797d206145ff40bf8256057c05a80bf0166026402d86371816303c11b80891ef20a64128825306b606fc7d042378132057c05a80bf016618dc46f86d91819057e059823f05b208dc0af83318c8a0e220afc0b3047e0b6411b8637053a0c241ad835d2002022c31a8f8d06623e1c0b0815f0ce2058c07e844514020a1c1624331847e02cc16c8653046d0b6605984a91f460d3211bc23f011618d431b812b05b20584018841101ae10bc222823706610b6611f8235825602cc04c8c0b181e09f411a80b0847f02cc04c810f0c6a18dc11f9001053a0d6c1ae830905b21e5425480871f0e05841a6816301fa3e342068a010b2e0b1216cc0b3047e18dc14e830905fa0d6c80082d907ea021c7c3867f07120ddc0d682c88cff18d431b83f5010e058407e8f8702c602cc1ad835d1f1a2804143840d05890fd604c88df181a09ec2068c0e85b302cc11f8637053a0bf41ad806700b6) (ReplayFast.packedGroup 6 0x1bcc37246518de61a5a320c6fd0c81005632880148c93192400a46418c8200522bdc0e300b615ea356c33303120a141a546a980be2a72351c10300ba3d8a28cc17f0a311a7e7fa881688e70224239469b81123c8a318c6090c611a2607c8f048813022c20440af810a02ba055c0850155157e305855e85f3183c17c440b8116102a207c08b081d0946044825084930224124424b8112092a126c08904991a1e0448ef2849f0224127433f8c6e0cfa24cc60d0931142631a85088a1718d4285450d8c6a1432283c6350a0d01ee031807a8153021405440a7810a029a056c08501591576305855c8acb182c2b245618c1615822b1c60b0ac51276306849c892f183424b449b8c1a126a17bc60f05ed0bee30782fa85eb183c17a43458c6e0d121a0c63706810cf631b833c82bb021c0ae415b810e056a33fc6191e5519c63078f148cdf013c784466d81322e1a335c099170919a604c8b808cc702645bf465381322dc2325c09916c5191e04c8b5e8c8b02645ad463f81322d82315c099171516561508fb28af73fe4035451980fe04040b2814a88230394323440d885618f21ffc3ff02ce05946d243ff9b8e05a46ff43f584fe039c1af82b0879b3f2435443518ada392a1a6c53303710cd6299852285b33c7429142af8dd61b02151c28900be06248138f670d3e1be435e41a98d861b7a062c6fb0d0d02ce05980c51ff9052603e80e104b6010c04940c5816605240628099170208545cd40c59ea617fc2f980c5042a0c6a062c09916ee2dc4062827f035103160418f8702c63e0c7a980990c6a2dc45af896d16ae2d6c13f805d031a010415180930cc61bf433580c508663bf45c342a38132094c12b833516dd06a67a9809916e228ec5af8b63031a0d7c5ad812d01323d4c5af805d010618d47c38163034a1a5c379866f018a10bc2198525170d067e07f812d0245052604c81490422084c5ba414f810e08ea0a4cb9b0165051e04c8b7482573f3466940bf80ba017c5f540b3813202cc05f8b61042a304205fc0b3013204ac05f80b3200218d431c81470292053c10a820f04e2331c77e83330c6a18dc6538ccd09ee24f412a8c56829f05241998147017e02cc8008099029e067c1068b74833f02645b886350c7218dc5b382710351053e04c8f06829302cc800809916de085464741478166084c04c821116e902fe05f80b3013204ae5bb8215197902fe0a383730166400431b80bf195e30fc64c835f209d02fe059814706e604ac0a4819f0666053c07a90010c6a18e41518085042a083c05f827101560abc22a851e855f02cc0a3900106e604ac0a4819f054603d431c820f04e2246410a85f30bfe192c18a42a38666400410790530c7209cc31b8cbb1892248c821419f83120dcc8008bad1f6a18e46458ca3185a10d4073835f041e176465085cb0f3640fa0a4c1490165053e31a86390c6e012c315804f190610b446b88d907ee23520a4c29f08824112095d001013218d431b8b6f16e22d8c208812b06660f341af829f088e279c4f285c316fe0fdc4f08b8b08ae10a44ef83d516f5051e0598099029e02cc04c8149081a051c059821320020a4403380990c6e2e3c5b7859706661e3c11d4147816602640a3814f84262dda0a3c0b30132051c0a4c2131701051e059821305b102fe66684f720e2323a059c635028e3bf40a380b31836020c05f814918223094607809916c217ac2fd863904360cc460485d91846157c60a85cb0a9e2cfa0a4cc13069a30446058c0f0882307c81d814f01322d8415185eb0bf618e410d83311812308c2af8c150a9e05240cf80e11726012c1a8419f8382017c7b68f5b0ace09540cf85c68293303c22086390b9205242e182af055a0a6c1388944869b302c6078c1f2076304c0a7809916c2017c15185eb0bf617cc31c835d06de086c1988c09182a158c1fc8b9300963c4c60e8c230a9e30642bb856d093e2bda0cfc29b1819051e0598c0b00be306c04180bf18260a8c607810f0c6e301c0c1835f01ce067c0a3905f184a022421a80c50cd21bec3578f5d2022094c2d78a15049d067e05f80b31826302c1518c0f180e039c60d80830306017c60f903b018a19a437d86af202217240a48c250b96308a0a4c05f0882170c2de829b0ace40f2059c0bf0c6a02cc66c81491dfa067c0a38cdd09ee32f404c8b770bd617ec31c821b066233542b1907d18b232a431a8639192209c412a895d0a9e3382198c04f1df5052605980bf19b230d40a486dd0f2632a4073817f18de09f402f807f19c215ac54d419f99ba13dc3c98ca90c72176467085cb0a31052665e8c6f028e30d40bf807f19ba10cc83e809916ee110465480e700be09f4062866d0df21a7c6488149043640fa0a4c27d00be17242de856707fd02ce31a819f1dfa02cc05f81491a1a32bc63c85fb0be618e431f41498af6067c05980bf02920d341988c7f0bf617cc31c85d90ae6165468c43318bf617cc31c83f482930a8c0c4807f013217fc2f98b8f190e346c031805f09ee0cc410d831b18ca3c3c0e0816303ee1a8c375868f0292053231fc5d90ae6342c2cac5cb0ad62d222bdc0bf0c990fd62ec857307e90fe612d80e11eb90fd631a84f70a322c642d78b16869b32d427b8cbb18d218d42fd85f312ae339a0d4c2551279067e05f837301660a8c0c4807f0c6a)) (q (ReplayFast.packedGroup 6 0x4cc09c8dea99e337ec0978e2e99d707e47bf812899cf18f4671c0d5019211c42d0846a99c30c9c5f24cdd8e42336666b871c85b7019c03282db062d335e03385410aed0d2e0c1834a8ddb1bb40fc4cd586f60f4c1e34cc78382330e14581f8997b012c074807a997703340de4cb989ee054236fc187020604a2361c3870c0d0ab60418597038a1bdc0fc86df0d4a0ab436185b4996b0c8c1b848f7a01a0c6a41accb5197220d408c88f69973044c08d8874996b213c4648115133532ce0328fb6995f18dc31e4cad8c261882655c393195314f42a84ca78bb6188a162c2c5054216fa651c5410ab92f262af855d00aa2f222ccc5af0a7e16621d6c5a9014a09ca1cec39d075a00d2650cd591d4632761eb8ea499373a6c75385971d5d326675c8de104ae3b0a64bc11518dd324e12d8dd09923022c043850a8e371c5c288871a9917133c3924c878b3e18f2641c4e1092d31fe0f4826e98fb021404482c718a531de042808718ed10d621a85b70d7e216263cc53d0aa5313e0448c4f18f2059c0b48df898f3313c04280891b3205946e14c77836205e262bc4c717291d9e045808718ad1c1663b87670e0a046c3884767822a044c3b34c778e021ccc08c873898df11dc25b848e98d30fdc2ce4c6788f21324632c119091d317e0428c59810e05e262bc47d0a19314e2d18272989f021404480871b76394c0b58dee989700e45a4c431169131260b48dc8988f386c72f81691bbd310e7b08122987f014c05541d183a2074c3034c3d88620dfc1e79057080130e621a837f0ade0f3a61ac08308661b5a619c0ed04ca02aa617c33902b530b607b80d898570a3c1318c2783920922612c04d00f529c62c6858914e129a62c185870afe29a2611c53d0aa91f0660c80d9010e0d0a3cfcc230f3e0e4c3e04c23872a0e3c3d64c1f85560d8254eca9d078d30766d381371b1d306e7d58092902f011c40b4c1981120a6406c4c1581ca01aa33bc3e1091601b433b811e982710ac05585a308dd30463208656981f01747dc4c0d830e052c80781249817095c0e28f009813070c12c8f00980f151c602c61d0c0d0f3613d82b1079a3c025ffc27b0386095411e4bfb887215a41e4426b84d62fe607680aa97e70d4c5f7c2df06792fb6052817c97d724641bb4be988ee12c42474be7857e0dda5f2c61b1e612f7630d8f2a97b7125c5ebc6010ab90f06077846e876f0edc00f83c0979f17ec31e4bcb81de02aa5e4c38107712f0e23e8498977f11f424d4bbd814a2ee60ab817a976f0b342ec4bb3898e18925d7c3a909390e0e300855f0aba01541c183b8975b16243114ba7896a123a5d1c1b106e12e7e26a86249737151401a4b99859a0dda5cac48f172717743124b8f834214ba5c5c5450a8600d25c3c47d0a0d2e1630a8624970306bc06c4b7f895e18920b7c11b02dd2dee25a862496ef07ac17a4b75868e0d8a5b8c29b0392092a5b7c6110c492dae15f836e96cf064c1b94b638a7a16725b0c47909fd2d7e02f86d31fb23dc47f0800b03f12d6e04184350dad2d5e02980a892af03e44ab4b4f9fca1b325a4c37f07ba2d0e1e48b3f894a01ba374c0f9046d198602e84ab0dd23c64094419f8082017406f8b31033e19ec3304b3182d6024a1a5c27f06be0d2a589c03f01ca0f8c0374af784fe0d7c42c82af06952a7e01f83d707922a76252806c9537012c0544a6f8baa290622085c0947b04140ad4a378b5210b2186c093061a069a0e5c607039600d42a181f294330634091479b84aa070c3cd4a1581ae11b2507c4f50a39280e2988a01887e148a4fac60d0c7927c604082851f1d27a600d900c8ff709ac3fd49e78a6a06f24f2cfab0129278633d8f8a93bf24f41ad496d8baa0b4a4aec5d70c79255e29a81ba928b0d7435649438b4218f24a0c3330312052a49ec2df0685248e2d1827492330a4c11d490f86f60f1a473c0650b290c367f28692860f0c34183860691c30a8478648df8cf2199246cc6cb034d235e0928f170c91156e2ad863c91ab182431e485b895604a2411c6d71f15205e245811e900b072c0f947fd9eae1aa23fdc42b01551e6e13d8ff304791e5e017900c8f2b00bc08382f703e51e4e3328fc502451e1632c806a8af705fc0b2803b0af51dfe077842901551aae845806a8d333d84035426d84da18f20eec1dd0d321aaa3afc27d0df30384021825b0df11d4e07c846a8ea30e3c24646a382661a8a18cc3d109e10c4618885f906311bf60fe86fb9e9e0f2237cc07d1f950fe603e83f8846b01f411a46f780be3db237ac08319fd1bce13e908c8ddf09f447346ed80c233aa375c083143107fe03081fe8dd310cc7af46e58c6e2a7a0cfc181033d1b8e0c090208dbf0a0c53746dd81323bfa037c05b00dd01ae02d806a80e3016c038406d80b601b20a5c07f029507de02f81f6812f01f404b409b80fa026a11ec0810479053603f814c82a301fc0a843cb80c20f2a1e4c0610791024e03e809287fb020c1fe43c780c20f1a1e7c061079d07ee02f81fa83fb017c0fe412980ba04a2092c05d0249049e02e81268247017409143fb81060fea04ac07d0129090604082408803020c20046d98df21b8a34cc6f90d3119e637c86788daf1bec82446cf8df61b5a361c6c30ded1b2636186ee8d831b0c36446bf8dd61bd235ec6eb0dd91aee37986e88d2f) (ReplayFast.packedGroup 6 0x286473e872102c61d046e28d1f185e056c736832f18151d0602283e7055a1c840b180651c6203fc68d80671cd2104432a867b143219747e0827d01ca032400b80a704a60d8c158472180ca38c407f8d1b00ce39a420886570eba3f94072803b07a2047c24487211cfe0f8c7424721804e005c1dc8413085202546e246ff891213aa2bcc18101c62362156c579030201945fb83e7008a04e4031866307a21c8431e82ad1a6205f437f472180ca04e4071803b07a20354064846b082639441f18e4700d610a432b8db71fca1c2a2bcc3e7008a04e4071803b07a20354064857908d6338c20987210e823b6a3c2c03b0f091d061e880650c161ef45fb8ce5175605f407f816b11be0e4c3a0472181aa03241e88ce308d610a476d860d0c1233941f084e919ed15e61f380450272038c01d85790c531e1434a45798a4e0f9c022813901c6069c156c04507ce0ab40b583d10af20eec6f283e31bcd15e65d58eda855b05940b180630cc60f440648023002e02a4214857902ba18a467282ac8c53032400b80a90846018c33183e10bae17bc67b85310a0d175e1e882ac8af3018c33183d1182e0ab21f3c0630cc601141e8806516fa34fc07f83e70c52352c0968181024a3f1434a85790e42037c2eb47218a4e018c0328d3f030204b45be8663034e05ac2eb470b82d6037c04a462980c62df433183d119ce018c31485371b0518a603180651a7e04c438944a1808205a408f43e78af2018c0328d3f008a12846a5812d0f4a018c2578d871ade0f9c395862909c61c2c22d87270b0a162c66e470b8e1e0f440318027002e1c2c1dc838f1af10f9e0318d870e420e2c1f347a580c6360c25f84b30e561c3c79585f70931128603180651a7e14d429b8d850942360a3cfc60109351b761d7862b97ae126a2bcc06307a21e9468c8d82808b0f442bc8e21008a338c6a28edb07a21b746a28ce6808b388472587cb00c6011431585371a9518ae031862b0a6e3522315c06307aa14dc6a740459c42392c03180451ada35ba022cd5b1c42392c2bc80631a8a18ac6bc8d8700c6198c1e880450baf34a4156cd310c7901160318663030a0f4406f80450c7a034c03180250f3e175c2d185d31a1635a41258d891b0209f46b2843b0ad60ab23cfc0d501a603240318059004a11b420985a90842092c6c08d6508660a0c11a825704b235a410b8d548c571f2c7258e210af2356c03387dd0f3e138c3158d3d0ada12ac3f387ed0aea163c2e987e88c570f447108d450af21b743ee862b1a630354064842b1c4a11b2315ce2100c618aa3cfce4b1c421f740318d3107aa1e7c215862b8c5634823cfc3d101aa0324236859f0f3d1f762bc86dd1c42351431e479f87a21e7a36ec50f01aa01940318027004618d43238cf31e9a12ac36e87dc9a8b018c5ac462b9c9638840318d7f01be01f42bc8e4b1c42356c0c28d3d095610dc031862b042e35ac13e8edd1b8d18ae02280df086e06141e880d501a60324033806300b200945c4862b0446355c4ae863d08da104c2d4824b1ace0a0c12c82349a7b01940318d3d07aa35126adce211c96019c0318d5d1ab60f546b048d9826623640354e219c420f8c7118e28812f096c04b4ee58a6e338a710ce4b1c463882390c5870b1e163439087270e3a3b7e2cf8ca29c470f741eb8e231c970f447254edd801e155a725c0630c8a38b63de864e9c4f067429747cb87a21f2c04c8e2707ae0f741ed8e4b1c59389e3e580651c4e39341f28e509c4f1f2c04c83d11dba04dc7134edd8f9615e476e84a10e253b7604c83d11c4d362e1dd8dd08007039413e86d7181e1954001806a8f97018c3e58d831af72e0c33583d11b160f543278d7a8f970f4403187cb0f7a0eec76e83d90c5618f276ec3d10f961ef476dc0630cc618f21e1c0d501a6009c67983c3016538ae1ee83db1c5537466e88edb07ca3b726e8c3e11ba139ae72a8cf707c2339272ac3d707ba0f6c76f4e53838a1bda725c7bd19d138b631e83bb1dbd389e67b8ee507c63b6c327c3bb0c79109e141864e877703540648427077611b2712c017179637fe2d1863c9bfb360c6bd83d51b151f2e03187cb1af20f7c6c347cb80c61f2a6fccb8316fa0f4c5bc47cb87a60f646bf47bd804e005c306860b07791e7e3cf87bd07221f2a6f7c8d9204535b66ba83d51ad937461f18ee49a67177c17745798af2018c6998e2701aa38a41f28e251a6f14c429145799a6e0f741ed8e2b1c5a14c42bc4d3780c634dc1e88dd119c21e942788d349ba3018c0328d2b0a6a34b46e885311a69374609a8cd989461c4a308c72b0c4a3ce431386110e42163466c4dc98a82157a6e3c27d00b23dca6e1d0550d3936f60c08f768af3035429145758af217d42ba4d5f92ba089a46fc16b11bd347e68f8e5502d2371268fc16b02ca36f268dc0651c6204bc6fe4d1999c213c21ddc027002e16842cf83ba9a1703540138d0a9a2b0dfc1fd4d0d819206f467a48df812a237c08f4d0b8b42102a5a1c013000a2d0a683c59f0ab93416163837699eb01940318cf49a07169c31e4cff8c360c8416d4a9f86f62a7a3d5c06700ca018c6af8e3d026639aa3d2ccff0f561f7c26987a48f5712f426087aa99ff1c6438384b90e2533ee6b881351a7533d66788cf51a5e01940318cf9825a34ea67ac06519e2018c6a34cf199e2))) (q (q (ReplayFast.packedGroup 6 0x2ef608d811910792e9e58f8b4b14fe2c2c1e285111dc5158e58c84790ac50b0623b8ba6837706ec052817b177a100c2028155014a2ff4160827697fb022c5fe42c19aaa0b048264d55804a034c1284bfd8392079c5fe4d4f89762e12310c6210c2a26ca694cb63139906ee0dd8a3c98af0afc13b45639256046c2b14c4182362fa25fec25101a600d25d3c11b174d2f7e08d8c56976307242af4a3d8a1217bc4de43e787ce204c505c4b51709204e5b18b408ac72c145d38b5087cf2d8c57e433b83de158a0ddc1bb06760f9c1f9822b0282204c4dec6350c79207e496811b15bd204e305881316c61e6450948138f32286a1f3c6350c7a100c115808b07e61174617860b1026207a19dc1410c6a08ac1f9833b13c634a219dc4030c6a08ac04583f30c7a0cec22e8c2e8677182c1f341bb837618d419d89e31379282620f8564937b0fcc1158141137a28243cc8a0a94132d8c3cc8a0893f7046c179499f83d21592409cb6310251e860f482768ee7005c3d043e78eda2d8c3b941bb867606ec1f348dd95ba14165b18ad287cf050411589fb134906ee19d84030846104c2828d4f08e2022c4cf8a3d0c6a23740dd88d51aaa352c31a863d09d22f7c5d88bfd188204641f34d5591aa35544bf482f834220ba6aacd1f0a5e06744694d318536176246ec2c71a61141604584031a9e267c28284050c6a115c6ab81bb11ba17a431e48dd91ba278e305863c91bb34f46ad814104560fcc69485751aaa022c0a0822b1aba278c46e811b033a2f026aec1d104a2152c0698607021600d26adc1cf052e09424f1c8dd0f32046c5f489e29aaf353c15f8d309aab006c0ad4d4f81960944017815a9a97131426384b114b126fe25d886e8677108c20184050c6a022c0ac833b0672091431e89bf185e00d407d81e704ed352621d8234937f17a40328067063526f64de8b63137d30be12180d893f71e644fd499f853230bc01180d89337266c5b1899e9a8b123c69fc5e505dd23763cc88dc9a7b0a6c2e14d31836e0dca694c9d7066f16742f1853d066e25da68fc4c5098e261268dc4c709922152186c0df061927c60c489f08ddf15fc04c4661831e1982250c0e50ddd025e08084a08087010c04b4d0b9caa374265cc18b1971304e0778c1294e315fc5384ce7852630b2606c10318192cc60208b308af704e42bd46eb88621baa164c0f9059107fe14381fe8e1701043854ce3820a40323fdc0ef0ff5336616e833c8d0f0a5c3434c15982a33640554cdd80a207ca66cc01d003e092c06b840a998715bc3764c6f8bc213fa624c1570a15305e0ab85090c0a0d0a60ac0cb019a092c019840a9817111c14d80d897ef10f42054bf182ae11ca5aec2df06252cd608c8c6e953b18643164a9b89ca125c2fb8f2a80033f8c000800d153929ce07286ec94d7181418b4a6985ba0cfa1e5c37b0795299e07780ac943309541fa4a0f888a237e14d85c08ddb2d0c37648d9888e1472396c3951845193e3278c491cb11c463968711096a1c5245dc6170c2a2d2a3f4c58b0b0a163c59a47dd8c3a15042b847a58afa162c2c48a728e4329ac5348a668cc70fbc65e461183820a240fb45bf81d22a6a2dec8b511760e5445b447388fa1422208c1cf08e50f0e22185030a410eee01d8c14871b16f406b85be863312dc25e84c3159102663098622808b15bc6614017808a005c04c83dd07ae0f440328e4900ca018c3238e2c8133019403180450c8e005c5ae863d07a20eec69e40458632026430883d1008a104429b8720808b18441e88d19008a0c64097801707ba0f5c01d87a50c2203fc1e885310cc63a0218cc7a50c2201141c680170fba04b418c87e907a213bc30683c28f7b05cc05443c387860f4403185370f790c6618c87e987860f44031860908221ef63de83d51a911f7630883d11a321e94308801700c61c4c29884ab1afa0f546c647cb88f212323d2c38d0f4a0f4471683c380c60f0c32547bd80c610446a747a5808a04b439747938a62283a3c2c50302b91d060c080e7181d1c8630686998c1213a2331c0e3013238b434c82ad1dc1193e0b581651b8118463278611008a04bc670872a8c9f005c30883db07ba189a308c0450c22005c0988cd88c23005c0318d7a871b0114031838d0c22193c09781311ae1193e308801700ca018c69d83db1c8518461c68cf500c6051c1e880650c222fc4208461180c60e34022812f16e633d40a383d108210e36031838d002e35b41c6806307a2051c5b9864e87cf010407f81810f261c2a1c6c01707b6338430842ad831e12ac0924017802e0f4415687bd07ce018c331838d0c791aae20f8ef917860ee200bc3d1055a1ef400b80630cc61042156c01707ce018c33183d1055a10446e845d785560d92208cee50c790e361e88d8a855b0f443de8cfd00b30f8c672401787ce01141568e73082239bc00b8c3b00c6198c2eb401780ca38c407f80671cd2346c01d83d100b2009c00b8dc500fa037435587210cca025420982171cca408c0e086570c821d741c6811f1cfe12241dc47219b8a037468d87848d57371406e80651c62019c7348d1b0076058c68f86ab1cfa063481446ab8046056c1978c2f1cda1aac12c82171cc91aae0338e69038a0a0c06e86ab1e0110460228065055a38c407f80671cd20f9c68d8023082209f432a86a70cf6) (ReplayFast.packedGroup 6 0x22ce31b88d516811db6670891c8bcb05b40ee8403066e17943b6845b02de244c2638a56909b115c459476d8bca05b40ee833708b6100c1f9876d109a230e6988c16909b295c25a84c712011db648f816f82ae305c2848605067e0a64125802502de30622f2c16d0c6e17943b688cc8bcb05b40ee840307e617923b6c15715f117962f2853d0b3a08ac69f8c1708ae230a2f2c2df11921db40ab8c17067e0a643e0816f813e05ea0b6c1dd109a05b40b785e49023076c4fd45e588b6046c6708b2717d22c0a0b7c11b17be2e5425a845b15dd05b619b81dd109a179408d83f302da2d8c1158bf302de3054670894682df0b7c08d816f057b338422b89490726124c262845b12c105b608d84030c6e022c6c38d8d138e0d4c46a8141102205b415e8b669b1b338451a4d8785be0fcc6c3816f82360bcc17785e30b3a08ac12c825502de0d840a083470689361e67089668bcb0774426811b1b0e124617982ef0bca177c248854f0c45361e0ee884d1a53116c694484d909a275a6c2c2bd0bb1057e167815e909b21344e6899b07e635a65b1822b17e6115c4bd8d3f8b1a32aa426c3f3139a3dbc2d685d908b60a941b2819d032e21324cdcce113b925de25a89a89243131c71348b589ce3caa0eec977182e077445a88fe920b02441f98418916b077419b88b4815f014405748b587e62a1c5dc895483bb25dc60b833703ba266c45a88f1117e23d4604891a91eb076c1ca88f5125217862aa85e10a76123449084af0cfd23d62aa85e1120a123245acc09066e25dc60b81dd116a0fcc47a8959123d22d61f988b50b7a105a481cd3f12b2240c52b4d3f91de076c60a8a571547122c611499b916230241f988cd118a23244acc39516c6106c12c872c83bb302419b81dd1a7e0fcc4cd811b07e625345dc86371546182416f861b0d8710f420583850d8525364a68965072a124423b89589337187c08d81631ad23614048841b072a266a6c2cc15152535a608d894d12ca0e5424984b512b134fe1f98c09126d077660481dc931b075c6e441dd83ba0cdc4c6811b153202440b781411b0d26361f9898c9a532f7c5914a99953230560ed82f2931b25a44c6894e83bb0774604c56317ed26361ca8416811f023c5b141dd866e0fcc60a832f131a264c047c3951ede0a1c20d872d0122023c0e181dd181126361f9898c982b2d8c4c6c98d126a2ee6048841896bb30545dc4af98a1217bc31e49c785be0d4c19f498f8c3a2d724bbc337087a102c0198977049524de49b89c7131e0e54048841a866f06ec51e833715f131061038576985f046c46e4bb3828205ba57cc2c304e209cc0f380ef0151295e31285dd0c4e3bb4246854f123d0cde0dd8337048a10f4205802700620e1c5e4808b073a15742b2838703de00d2509c1d705d924ae6fb8e0502ce36b2488c48502b21422481c4b51205237669f8490866f08ac1f988dd0c6e235419b4505895e2f7219bc505045606ec51e83f3066e2d8c488892b12522a8c581811b072a11dc248492b9b0a12d4265846114ad24465b1892b02362e54551839509250cde282822b147a022c1f98911142612bc29c80f9087a118419b8c2e9427284c08d891d170a240a509cb9515f626b623b848e9223266c11589111b0a284c590499b96722be4160891a922308ac488899b1642310457d4911976624424cdc11b1729141631b88d507e606ec115899b0a0a34a44e389ad131e35a46c5c4771b130e542464d878a120e145fb4d85898e12d45778b6315d928f60ab8a3c9b0707a413841bb8376108c16182729b0303ec1b94d7f883e10f424b847f08fa33b26bec8a7098229da6b3c45709e131be3068cae976310f467647b58702126a1d8c3b109351eb6191831087cf005c3dc4337866e2d8c00b87ac866f005c3da41bb83760cdc05283e713e727cc502cf4b02f527ce017803104a2035c676490b82821e62282c9d516c6272a1f3c3370376141431b89e307ce029411583f3121626d40a0817a87cf2b7431b89e307cd2296267862487cf0f9c5d88b19114a2cec2c48627099e22a2452c9f31149116622c80d88a0b08ac6b68a050a0a31ba6b2c4bb155d34c61158b6293e704644f9450587e614141f98b631a62116c5914d31898e189430a8afc98df18dc46a83f31025284e2588afa940b06ec1218add140a116c5094b4582822d82509cbb11652131c312861314262d125d8c637157b23545a84a1b858609da509c2070ae92816045844521090f9e31b89e307cd25e60de817887cf08ac1f98d64866f06ec1f3822b07e60cdc502897916c6359c4da81451425281611583f312f2242e5b18b10866f0f9c19b890b125608ac50d81450f31242e0dd83e7066e28144858abd136f046c0fa49b598de167219bc1bb07ce0cdc4bcc1d304a2035c6768563870e158a4bbc28f1a61074e0e98bb0866f08ac1f9899b12f22d8c19b8977136a0514464497992f226dc466814516c132b62c18cac87cf35b41f34d7b874e328a6bcc38b0ab935be07c84709adb18dc4f14d6b8a2214b22b1c3810ab90f9e5fe81bb04560fcc2b183e70a09158e4eb856315b9241625a89049ad312d44d64d6796c6247a6b2cd2913ad2ece5b1859d123a176c5d94d618b12189a6aecd330c45355e1d3899e9aab06740b847a1857e1e825fec609195d098e11382630449)) (q (ReplayFast.packedGroup 6 0x266e08f8f45034d26363058c8688331064454c47d17e2055c401c50d0f1b110c291441b8702102a20ccaef08320e2c1d783a908362a345308aeb083a12e4046852f032605f220dc41b10060ea41d7838b0f1a144423d84b91dea291a401c3a914f212e4582441b875e0e2c4e6841b0f1b105c1d78a88883722a4401441988322be420d8b1f15d6223425e852f03420c94518441b96761e344e6841b11522a241fb8b0b1612166454e8b009153266c7ba441b9006106c29748038a223ba429683f7144a0684436478d8c6e2c9c5558b5107ee3ba4585441b945e068444444198f1a10641c583af07520ed42ed841b0752176c4548b1d10062982454c3a90bb60ebc1c584171552291c401c58f0c4d176e25d84d114b5106e454841b10062b4c2ed441b87ee106c046817b0bbb050431285dd09fd22a62cf88a9131a3bb220cc78d15f22d9c20c89310c4910665b38b8515120fdc2978419032602340be4b678976240e26a88889153240c312478d8f1a22a25aec4d3171d2d163058637190d2cee257849c95df2ca45868aef07160ebc547841787ee105a577cb29161a18dc5778b2f15ea11ec5938b2d15f22a3c1fb84ff0b32050459285410ac2075c37282d505d92c9e2cf88d495df2ca45868aef165a2a6454783f70b322c942a08b29093611d4302846302821b942b04aef8b3e3b7c592861315dd284e5098560905f1574417856495f316943154aef8c4a12bc5ed4ad385be167c30586371b92150430e86e50c0e021c77782090aed2b162d28d7a9587186c16f88f7867a0cfc208815311ed2af62d283af194509861558260954b064c0bb4aa196760e545524a998c161694657491b8556246a2e7c2ab0b9d2a4e2a0856082df305c0b78b5c94af096c17949cd8a56144458249ab8702103a4cdc141138d26560f08eee931f1274257862692f71854311494d8b4a1572047c08f129925a62d18cae92430e045fb47b58576087a047c08f08fa1ed44908bf692cb18742a4860692b3076c4ba494d92420cda4a3c5450ab924de1a1833f0532092a49ac5a1195d24c630a8aea9243023c2d08c6e923706741b249138a8a07842af49119a661892482c61316fd240e3098aa09203167c60448f18a8a078c2af484f909e3bc44d546bf88fa015424d45638b3e158a15ec6bf158904462cf8563081d023e04782bd0222023c47848f59dd22ad2478c3f315822b2c419cee9156d1afe25d8ab082db167c0b64111811e04442d0833683771afc369411197fa20cc088808f037605b459d88cd93ae25bc5a888f1165104465fe81111067023c15e481380aa0ef2088c08f02da0442347c14104560d0a2edcb170b6f184c31244fb871e077626287ca8297081c4c741118376077404783f3119a23d408888331025044623c85c9065e176c7b78b6309220a1c08884fb16c210ec0c5814b0d1e1afc37785b68bb72c8c26386250bb62d842ce8141045624f247acb0d163e2c444af88f1898e23be0ed8eec919b27344dd8b63106708ac16f8832918f12d457a48bf82322e52178c51115f90776047816d03b90af621e845b208d07760ee81bb13ae046c59d8c1512dd06ee04781bb066d0776047816d118e22fc0dd81dd011e0af422d88cc857b046c31b83f31ede11346768033003e0e140f988ef08ae0af40ed8c23178a0bc4705839305aa15a46038a74857b046c15e48ef98f232ac0ed8457129523a60ed8c78919b0fcc5888b231dd22bf2463c08f03ba046c45f849102da34a245fc08f066d213608a885683bb07744cd476d8bd217b42b841dd811e0fcc0ee835d066e35a43b64833968a0d0a3b6cd6d1399077604781dd066e34fc3b6845712f51db6490845708b6260a19bc43d208d077604789cd02db158c5d8408f82da168c2d08337011e23fc047816d0b420fcc0ee8bb9150d07762d18954811f05b42d0859f0b460fcc19b808f03ba246c46688bf11ea23c20eec5a10b3e168c0ee89370236305408d894c83bb2a4c5dc8964811f0fcc0ee883312b205b42cf85a30b420cdc426808f03ba1db41f98902909b20cc48281dc8d7b1af4369483383ba023c0b685a30b420cdc426859f0b4223bc0ed82f3023220ca426c08f03ba05b42d0859f02362a620eec16d03ba231c426432585be2fcc1a9861b064a104418948c7872a0fcc20b484d8b42168c4a741dd8b3e168c4b4408f83ba05b42d185a1066e05b42d183f3065e167c2d088b1126a023c498433796ba305a0eec3f302da16842cf899312b227320b6c84d02da022c19b81dd1222115c3b9860b080a18dc464841f0aba180430185f503da072a130c365118e0982464c5650abe0ecc5cd48c782d60bca426c33703ba05b442648c39aca2b0a45cc2cd06dd22ce25d8994909b269456e895515a6076c63c884d17fa2b8a426c58d08ae29420b7c40302dd20be30186e48e970b7c2f2c61d062d05b66b6816c8bc312d42658a5289271874620416d83ba116c2f2816d03ba0cdc249882f0e9628f42f0474b905e0fcc461882f08062ff404583f30e96238c7b785ad1b0920be51e8bfd1239124e2f2863709262af22f0c8cd117e24a40ed85e10726115c47444938bca05b40ee833707e622cc46183f3105e124c0ed8c230726115c17981191061124e45c884d072613142498119105920be4638f6f0b5a1764152882f06c9) (ReplayFast.packedGroup 6 0x2e144ad41a383460b9c37281dd08311b9637281dd09ea1d423e2c32311711b960ca88a905ce353c575454783b60c8221ac50f0a590c8617685e30f8a126a173c2e719c20c844e3814108690c8667082e70642050467084359eea2c2a1b0c38b09390c86529833e85cf269c67088a9163d0a9e30e82070a8e15da0cac19503472fcc208899706462fda0cac9a719c206540d184c703ba233469f82a712fe0b744c3899308ae35844ed42a792be292c4dd41a392aa068c4d281db18de3bb20d1cac10642050456d4195934e055c3728195098e068c4b782e711de275a0d1c9a7032a131c0ab834304562d8c1f98c490a1e23d20cac157068608ac19f83470dca28ac3ed89550fae2b7417389a503b63b9c4748b6306c60d842bf81a3032a0a9c21a84fa94a333840b78b40934f338459789a714a207946708a6902ae271a4d3cce114a207944d38a6993ba2c7c63388ae94bb055c1904a53868e22bc7968a4294a333845714a4b83b630545518eec92ff131c77687cb0a9e189a396c97f0e59173663c85cd04aa13ea523cd8b151528962d5863c9427162c655468f961a2bd4547847b07ee1a3a4cbc02f14a51a3e27f868f16c5260e54e8b1692ff075c17c4871834221b625e852e90af046417945cf9dce165c2e747c5871615523a8c99512fe3cbc42b45df8b4223521d8c3b1073e2e6a27dc53d0b351316169822288b3112422c448783b60bb2194c3930f950b761ca87ca83a718dc49b8343005e00cc24381d082df05bc0e9815705ba0c8637282f885ef134c52742e7863e19c20e9c1d30c3e177c0f2c2dd03bb0c7c17b41d383a633845a841d383a62c7c50981dd1375074e0e98b2f142607744e141d383a607942ef82dd0651079619281d39532074c0f283210bbe20ac521882712ea2b8c6b2814114d20b9c1a38c1f16a50c8650981e5064207744d24321942611e40ee8993132a3bd20eec2dd06562dda0e9c1d30bbe0b741948a9903ca077456581dd03a634a459741f18eba1b320eec1e503ba29445158b5d10f907760ee8a3114c22d7444641dd83ca074c2ef82dd03e2260c190859f0282301c0ee84c509f61f145d88d790f950c8616e898302821d4458f8a3114c2257c1908b1c8ea3077427d8a2515562aa44a783218b1e3baa0eeca4b148d074e50986370ea232b45938bdb132e0e840e989c30ea232b431b8b2717b6265c1d081d3142607944d28751195a18dc5938bdb132e0e840e9838b142626ec0ee8a13130d074e2d281d305ba0d0c0a9886d064219c2436ccff1ded1d463a88a8f03ca1d445438751151a3cd43a88a47098a2894544886d0a223cba3a8c1e50ea22b2c55c8a5d071e21c45524ab988f229941c7848d10e312cc266887e8ea3104c0f28a130ea20b744c1814110e22ae456dcf75156d2ae60f2841314261d4416e8983028221c4525cd4b149521c60f28f35157221c45134ab9957229820f8c1f105f12ae61c784c5154b123423b8aea8ea3270c4dd89a508f21d444c34a4b89f629e2509c2e902dd26e66b4805302f521c65258b5d10e1269e0ab8b66932f32b42d28bdf1a3d05be670816e91eb2a9429642a985520a9c254483382320bba0b7c5df140205ba417c443081505be0ab816f0a15177e2ef882f137207944cb8a0b134d20be16f81e51532177c5b089a485cf167c57c882f05ca0b9c1ce45df9532177c58f88331aca050416f8d7a906707945648adb150a0fdc47a45df90662ae46c284c71726131c246838b0c4a177c3098b170a82284a6c2c1e515812b9626788be9573079455c8a0b15c920ce54c88331b0a36dc16f84791af605047ba8463160936de16f8d7b02823dd45444d8585be2ca423c8a8f1b0a118a6c6c59f1b91361e2cf8564906736346c381e515ba0fdc4194d8d83ca2a1a6c3c1e515951d46262875096c32d846c2c1411af724dc00e8d6896c32d844c983f713ad35b608c88669307260c3728937003a00cc1dc85609ad305dc0bd80eb015535965b08aab07ee2d426a5c47908c534ce00e8033077126d61fb89b4980b182c2a08c049a5329945868d2909961f2a698c1ed0ac934a6547838f14c9347e2ae8bb18a8a150c5d84c87990e305a2f0c4c70bc132b62d2801f01460ecc5774c87899213345314c6f89aa21f24c1c6030a8a24da4c0c981130a270426289a29303260c68f84d11301260e4c184cb1331305e4498867098a21ea5edc0c701a211c2010c08700422f6a5fecb9b067929365268d4b0bb621ec18c8ab4949b29342f08bfc83a7074c3bbc777176129365568ac9097e2932603c087005624da5feca6309662bca5efc0c917bd2fde1a9900d06212f7e06a847083cb07941d783a90c6e263423449d593aa26441fb89b895f324dc0e98342953714fc2d7859a83cb079454d81e50c6e2c9c57c8468932b26ec28889b28eef034c125441989aa12ec42541e5893a126c240847f0c022e5457c8bdf083215843bb81e503e23bdc0e680c908dd1dde4ee85f7095e1ddc66b81e1132926be4d78ef110a51dde3bb8cad13a526560f68eee8eef07b43bb899497bf167c3154bdb867e0d040448b9a9773021c044834097632e6c01a8a5382a624da431c8630986135c529486390c612fc43f4b9b85ca0b9c01a4b95810e02140bd4b6782ee05ec07581bc95df2ec42164ad3851e092a4e6c1ed0ac1))))) (q (q (q (q (ReplayFast.packedGroup 6 0x182c1c1816d128e34c476f85650aba17ec30185f50a86167450485d908a6171c06780d303961dfc12781d303ba0d8443784d7149128262cf816d1dbe252c2cec59f02da15742fa86030aca2d1416682bb0416085c2ce49ed9f32195a1b0c4cf099621820b6c9ed06c2167c22985d9139e1f04305816d016618f2259c62d096527de0d8817c93db0b342cf860b0c7a17ec5e48504849f093c4f5c1e50c490d862cf89cf12962d141678c3f06c1273e2a0849286c30b3c1668aa70b3e0e0c23589cf06c1275e30d81ad17e9273e2ee8507087a11aa4d9c61d0aed22ee2dd825086c332ec1b041e5917607924d3c23304b9265e74b8de104b23ae24c9ccf11a8e33e46974987866e02ca4c1c3a308fe126a4bfc08701120d0a4b7ceb119263a2a480ceb71d7e095c6ef416d82da158c417859f07062404283495f92be3acc6ed82591d21257e4af825504b637524afcdcb04ae3a324adc59f14110c860aa832092b30a3c12649558a46142a4a8c563081513161478248849f1314127494b8c3603342ec493b819a186a49bce951bbe096c75f424f95c61f2c58f41c98392093a47bc2330f311c1e466870689a313444f684cb13ed134626384d0919b23347008d35026637b247ac0ff024923a61638276898b131455548cd916a350409c8e32916b04b40978d4c91530a64128423d8b2e08f2431ccf301650e161c284089087403418b41a3850a068a3edc45b1795068e19981a28f830a842e3462d8c5a25d23bfc48502aa07343bbc82f0a1907362838509081605540e644cd8a3e133230dc61b0bb1176e2ed886289a313444f54751862e1cb608486068c5b2d441198a208c330b8430c432b80ce034c195462180a61dfa23cce5f08f23adc49d8ec4819b032c06685c68c371104235461985c600d22eec43f08d5173e31e85d91e8202ca001c05f000517362888ab685ef321c60b82f7159116761ad83128a0b3d1c05944ff9dde1262266cba7165d131653f838f15c512ce510879913b91236302831288f33b1475f835f1ced1176446851111110006030800088430b8c18943619e9605d2195c06506b60c42190c4850a1107963098b0083bb12d425f84c308c2217a012c16f08b600940b7845503ba0cac01284af03ba05bc22a8bdd1afa2c0a0eec02502de11540ee81e506c20c8458484bf14f90c86190858911d107760b7802508aa077453f8b0b098222ba1d8c3b1096a133c4444403898621e21d8c87d09862ada0eec5050049074e0ee81d3099a12dc52c439f95be22ac25b8b0686c33d244a5432b94f212fc5824321930e12fc4d942f98996135c4374247884218f20eecab510f6130452741d390ce12cc443402583a6091c0ee8024848f091c01281e50c4216340b78461130d091e0128627004a1624194409f8afe16244e74025848e2d44012824703ca027c4ee895906c1091e5ee809f83ca00940b784e305be27744ac809f064223da04fc02502de027c16f835909c613841f3832a813f00943068637144a00940b784e309c2027c1f382f8813f05bc5ca83b1004a138419e8411080623dc2fb849b073e1ddc0e4824708ba05f465e809f098911760d78f1b0989100e05186f102f90ec616f8c07004a05bc271860d0c6e18f42d58359104e10621aac201062d0cae22984670f810be63028b9507610bd61138c2504410b762c08b4683a705bc0d883531969009616f832b03a6009456e83550c1e24d452e8b1915421f2a012c32b05ea0094201895f05ba0be44a7440383a60cac17a840308ba0b743e583931496264c22b898688bb074c19582f5004a100c47789ba8807183c49a872d0c4a185454442f58656074c201895503a623bc4d24025804a0bd2201ca5d1582183c49a853d150e0fdc2ce822b0bba0d0a1aac9d711de25ba195c1d31ac20ca631283258c2a2c220e9c2df03a6338457182f50b9a0b7455542f582ae35ea0e9c16f03a6116c5a8816f15c62d4c509845514fd00962d0816f02ae0bd4012893685f3116c0b742f582ae28f419f83431e4e146c60c41d3864a0d540e9816f15ba1f2c1c9845514f1074e30d863702de177c1aa81d305ea22d41948a7c83a7186c17a84f50c1205bc0e98141116a284c4a58a1308aa11e451184ff0b9e075c0ed82f9130d0bd631b85df15c20bd430c895508ba2b6217ac4f50c12074c0a0895514562adc23d84ff0b9e075c0ed89a506560bd21aac63702de177c24683550c5a186422a8b1908061f6c58a875114bd1f6e4af845d1305100e20189508faf03342924403957e117454e8aba86ab055c19f83550805123631b816f0bbe1f5c561834706b2100c518895f183e2b9c23b848d0726115452f47d78c6e177c561834706b2100c55f8951183e289a201cc0702de055c49b8f27004a0364201851b18911d461c98581195117365238ae888bb15f42d785cc8833117422580d8832b14fc2cd416f883206540b7868f95fa3bc444e4419832a29421d8c3b10935068e0809006832b0b7c0ca8b290832068c45481950d1e2bd430a8623175a1634596845714c910666708195165d0c862fb83208347068c20c89a68347068c4d346e58986225220cc195118e2b2a173c39f0935068e0ca8b8515e906560ca82e7083212ec582419585ce106426a84bb0346065442184af03b60d861b08c228833068c17381dd91de) (ReplayFast.packedGroup 6 0x2556068808b010e25522cdc25904ae382229fc53f0b5e08cc2cd4b05810a02246294b038b4a2f6c57fc3a705912bde10d8af695f3167c57bc3310ac924f60448087127927264e48af71a4609546934af784ae09646a94ae9842a15da573c085011231fa37bc019018e01ec042808702ea118437b4ae19b2a153c6d04add99c220aa0b3c167034d27266928d5104b6358a464c5a5119122ee10382c30b46088c65e826f0bb203d445d801d00f523562d188d4938b12bc24e83a50bb50cee2d383b5067522061328f20909703c461241fb8c121834277409f813e27142c189c8824f03fc09341c1838207ea2f1c5e305d9132e7c886e081330264265848b1096046456e860b11021546653855095bb18244434adb80e2129625289d69363108c077843d08d9212e304860f1362183c267884a8133183443784cb0bda183409e80991562333c5c48215136502663068609156a132c04c4539836214e256ac4a500e12b3e293846e884b10941df4ac981de10a45ab4ab9831a23d2461c6090c1a2932448c60b0c12183455d42bd8c160af4267889108c22ae444b88998b062262448c4cf098e22442bf888e857b182c3068aa708c20af42bf88c2958721540ed889a9123131c2678890957f23f408c88d095732a9c2c4857f15712aee5688adf0afa2b5a55cc4cf113d2a9e305860d154e160c2c48acc954f182c3068acf0afe2b52492c9250afa24b2265c6090c1a183c26589b1154e2ad243fc2bb040a089a265cab90996133c4308ab9099e182c43f88810b12221243fcab9099e131c230887e9573182c3068aaf0b1216345598a4908c231bc5564aa993622a9e08c88869143133c4404895914204644e8445d88ba2252552cce306351d463068317862e1d448064aa3848a0d0a550c1e90b4e157a54ec3af092d133622384cc951f0a1c141827b1d3d2a361af827f0df1266e07f8181133503a602580e88b73169c2dc4a8b8b4a1592544c31f05f52a1e0448a7d8536158a53cc16b02ca36e2539caff114212dc56b448d8bee123237ec56d05121bf2534c4391985297e06e806e94bb0c8c103822094af369c6fa81671c01294e15085c294a333ec09f81331c85292e01c80928207040c0924921883e24820e8c1d1049118a612b827b056106ae31481aa948f15b43764a3d86fe10c41e44917807201b2271c4e3065923962518860879b070c12a83cc90bb09ec15b46f781e206f2009c56b198e1a943648592801b003400986f6907b20f4519885d0332239241ec83d122e065c44a483d8342067441e45b5870220ba0ddc1bb0b6928de2cf8bb6946332f410f4a2b8a3610f428346e780aa07ca1c3c6010a1214341c3882e8813110c20445138a2605347cc86e6819b0b346c685d90aca11042e380cd053e088c02783eb00f50c7618e8f32944f0c7417d43c188460f02512c56f0ad63b2a50dc27d14e5284e1be80490c91282602d906493db00ec080816501c605344f6806c93d710dc66a49df81ea018c11b49d788620dfc1e34785820a1e1233bc03b0ced216e0c7885a8bcf0fbc07a85310bb90bae17585e6939b27343f88d4f0e31178621c81c10bc11f8e37787e28d97038c0d286cb00d9273667088268fbf0ea468347198e321f7a16dc61d063e0b6a4cfcea509563aaa4c0c5830c4525e630185f5062d256e2578b8490170fa424d471999c2202c38c84c30c2a3384312880a92a33044037494b8b460b1c2ec4947815209da49ac0670ae923c62cf87db8752328a2e7c12d0b9d1e9e0528a368ee7169c4cf404381c2010a3afc0df16611c1e2d388f08df7060c57b461b81c637ba2f0c56f0df601122e7c18111e916ee52b83648b7307a46e4459d89c214e22aec55d12260e722b1c0f91f651516121834089a30b5c08982ee899b0a5461644b385c60b8430e8cd70a820a9c1ce89cd0c310bde70d8d71025e390a0e6cebf1d2a377c3af8ea882db182c2cf81cd03d605b20e6c59f0216073405281e914350736085845b0216167c36e81cc85930214045842c839b042c16484f3039a018c03280c9037a1dcc1f380170bc21c1a0e6c10b06e6167c48981cd0aba18042a182f7076600d450083208767021c045850c85ef073476f82f68747342c6fe41cd82160b241b9859f12260e841d181cd0c0215042ac82f702aa256c28642f7949a13cc4f584cc839b073408582c916cd07362cf855f03ae07341d9898105ee300c26843b3839a0504259849313d50e8e01a8087010a031c4bc43738b3e0ecc69842c98b3e182c5db8f250c7a1574214841f02fa02cc5ca82c8839b042c30589348043021c04480cf13be0082085c59f0c16042c0f4816d979e157a074c0e9015504460d88b98821705b41b9810b0a0a1f6c0888541093217dc62041118a6e05f2085c59f06e605b42a085050222244c08581cd09fe019c4d941cd818e186a085c16d06e63b7c1d185050b3e244c24a810b14020732085cb4506e615142dc89510b763b7c0b684950b3e04444eb85051ad20d6c0598f4b021630122a2c59f022217621b9c1110b3e15141b9859f08a6182c2e7863d0ac633ca2a2c59f0222252a282c59f07070ed46984373976e275c0d884530f820dca1b0c54503c2080417081d4849f075c6014111859a167c305863d0c6a044428241dd8c0617d418a41cb8986135c3d3416d8b3e)) (q (ReplayFast.packedGroup 6 0x3dc4213476f8ada368a3b2c5d508e11d8e21b8da28dfb039c0728d93002634822c9c2810b251b4e39c8d9e8a2f127c4f585170d761b42364c4391b450f2e09983cb1a41177e1088d9c8b27172c15b45919b420dec2c9401380260f2e10a8d9c8027368c1e58da70bbe36a43378da10026365c6d5810b00c615b41ea837b086e0f243698f71084e29f46cc43cb8026365c6d5810b01e2018c1988da107be11046d1837b0796366460c829b1b3e1ba46d484370df90f2e6cb8dab1b4615b400983311b420f7c08580f100c6158c1508d9f0b22109c6c786a50daa0f2c24f8ce31b5236444f3835d0545164635486a50daa128c1e54013866236ac6cb8dad1b421d8c2c88da707be1ca400945919b5a1d8c6d58d970ad61d946ca8ae10026331c1e886a50d9214dc2c8876b8c3e13c23b2c04d1e251d8e6d585cb0e75004e6ca8ae10025002e0c6805d00163f842ab8973001e07e2005c009001633aa3b0c2790522365c0e286df83f23dfc36f472d820e1cb23accf5700dd1d561ee8daa8e9f1ca46ca4747865e058c0ad474584fa0a0c6cd906b1b311d0e2208d368bbf2e4407885330bce0fbc78185df09e11cfe2b68daa8e6310dc3988da88e7b0db46ce473b9b3608746ce42b384aa0aca35ec3011b39164e2b48da115c20f545fd86bd0b251ce617e8d9c8e6f020472947359e3e07f2399c10b1b551cc62188da50116277a394c21b1b391c9617f8d9c8e4714d4291471f841a3672022c0451b451c6e2b7837b08720f3a167c2cf01ea08a238bce771a8e04dc7174715826e04f409f8de88c87038c32147118e22096412a8db28e2336bc12b8e368e1b16dc43e47098e121c3445b811911611c36089811512651c26420882d023620fa23cc95f08f11c161bd8bfa877f347467e856f1901015602a83be884b014c305860d07021092380c7010ad615b46804701990a15a463a46f780220f1a327c83711f2046446545b7977a213446945218a42255406c449181e6013c03d43ff840e089a1b2c365096a131c3f043658f8e12ec3e442ef83d62a22085c2d502161df216ac31f1e65072e119808b010a022404380911ba636ec1fb81450f1d05d63278a5682170b540858add05de1d9c0ba83ff039612442d086f708ae1c7c2c68708839705d40898add05aa0bbc08583ff12221d9c56e8365092213540e587f710120fdc3df41cb88c2072a248c7170e1a0fdc39243ff8116021404383ff0e22395c0b58dbe86cb116c4e2417582162b740ba8c5f0e02130c39d417585aa042c56e8085010e0d940ba8eed0b6e075c6c6874486cb0b540858085010e05d456e808501121d0c4778eed0e62075c49142ef85d21c540858085010e05d43828add06ca1ccc17782d7092224f43c1471586ca2b7408582d505d2021404381750e0a1c6c38a8701099e1ce238dcc8b0f9d1c563888c4f01a2033c04280870b2e24ac17981d71b1a171a1b2cadd02160d92388c08b010a021c1ff8df285ab042c56e871105aa0d961748085010e05d4382891085ab2b7416a858f0b061c4439483650ece1cf4488873502261c943848723158a1d6438a870d0e36050a39ac7350e8e1d1456287590e6e1cfc1fb8ee90e751cf639e87170e93044c48847298e222b7416a858902161c7c4888085010e044c0ba87428e232b7430f872916321c42399c71f099e1f32394cadd05aa163c2c487290e3e130c3f24729895e2ebc0e587088def0ebc16443658216317a16acadd0e521d5408582d5010a021c0ba874885ab244456e410b82160b5456e87291de21faa16ac2d5162a064c56e85890b1e160c1b2871f0f5e1f9426184550a5e201a1b2c3650e121ecc3d48541129a0e2c1d787cb0f450d962d28afe85ab042c5948b1503262b7404580850dee0b543bc876b0eca16242c785830ede1d8c3b885410eea2a841fb874f06ca06c4399875901221c146d243658ec20aac1b242d5818e0b54593475589861faa16ac6f703620b543aa8b2902162b7438287590e92163c38481130e691d2639481130e911d662708bae8eab2c540458089010e0c8c6f88e111c321d541b583411c2a0ccc3c3878107ee1e3a3aac0851b3a022c70c80891c22384c57382570eb21d541fb894e85ab1bdc0d8810b162a022c04382d50e521ffc3a48113064637c470c84f71dfa387216ac6f703622c540c98add0b121c7c3a187f902260bbc79b82d512fe1e2a37bc10b104a031c0de86f7010a1e262d387a08def031c58681b682172ca4063810b037a06dc3c486f70ef91e2663e816e8def1bdc15280c7021606f463e8add010a022419187f50f121d5c60181d704aa25ba3facd4f0fe91bde063810b037a31f458a80d1011602140448087059a0c8c2908eb11d7a39747608dd909ee1d543c3825918050d961b2876082172ca459886f708b6031c0da810b102a2c14586c019010e35a2582c0850112248a40ac01900562c3237bc10b1652006401586f7160a07ca37bc0c7166206d408586f708c220541114b4589c21262598c2cd00322ca4085802b18fa07cc063846100f60c8c114410b82160b342cf80d1019e17644e785c68217031c0da845b16522b7430f846102151f2e26787ca96530c740638b27972a06d240ac207102a2b742c6857f0f65209656e88250b12205258cc4c3099e1f1a58acc910a6a2552586c2c303e5) (ReplayFast.packedGroup 6 0x365c6d180451b1e03f405a86fd1b360a5414781291b5a3664341856f0ee107fe0cd80451b1e1b4c07e82a10536367c6cc818d175106a60cd81c51b52041c6c880451b1e1b4c07e85031b4a020c0d481ff1b5a0a846cf818d0aad07fe0d481071b2207146d485031b4a13d40cd80011b2e368c0228d8f0da615bc0058c3d1b3e165c14c8d988353066c0e28da9008a363c07e80b50dfa366c14a828f025236b46cc867d20aa07fa0cdc0011b2e07146d48da3008a363c2518da703361bf40fb8d9b01ae14c414a828f0a3a36b46cc856f084e370c0ff419b9b4601146c784a31b4e07146d480230052066c0c08d930dd2035c19a419b9b4600046cb819b035236b40a8873f0da6000411f8d96835300046cb8da30da615bc11f81c51b52041c6c880310106369422181a8833707146d481071b2200c406b819b010608de6d281a98a0633b20cdc0011b2e01146c7805d0da63f844b981a91b5a0a6c0cd41a99b461b4c2b781fc800307146d48001052e366414f8dad01021b4c1488d9b0dfa01146c7805d053a367c0c68673035207fc06b852483ff041c6c88da309ea140c3758da4800307146d481f7020e36446d180451b1e0174369802300521ba421f8d9301b2060407a8d21026600042518da70a6214742818da501061b5c32a87451b5500060e28da9020e36446d180451b1e1b4c07e8c0f0002020c1eb8da51b42140c77c41f7804600a406d8236838b07146cb8da3004600a40fb80db0dfa366c09f82911b5a1e041e541f79b4603f40228d8f031e12ac36987f30aad07160ff8d9b1b4609446d6856f038a368c0228d8f01fa0a3c6cc81f710b507161e581c484a307fc6cd80451b1e063c6d184ab0da603f414a86bb0aae05460838d91006200bc04080831b3205446d242418ade00320ffc6fd038b01146c7818f1b4612ac369873f00190546222825102b233b2006cb5f001a0f3a083c10702a236b40118029052a407c0a884411b59041e6cd8107069a365c6d180451b1e008c01481ff085e1cc40e280d883ff366c37e81511b5a01146c7818700fe368c36980fd0aae12ac2518da90e86369a0e2c0f91a421b8c6c941078dfa05446d6834d1b2e01146c781871b461b4c07e803101ae0a8414d8d9f1b320ccc0838783048105460a88d9b0dfa14520a8c3cd01ae368c1a68d970ade01146c7818701fa0a3c1498d991b3e07143b083330dbe128c0ff8da91b4e1a747cc879302a114566d18439008a363c0c386d300fe0d343468d96879b368c21c834d1b2e15bc0228d8f030e01fc369823f0797368c0228d8f01fa008c01480db01b210fc21e8da90cc236921a6cda3008a363c07e802300520d3406d86fd1b360a44639813f047610f46d68da91b4a36ac2b48660869b05041a680451b1e061c03f8da30da60f2c6d68d9d042a36ac690856920a10f2e03f80451b1e061c369805d02820d342548f171b4603f442d8da9088e0f2a1a6cda3008a008c014842f087210dc6d68da9053e0364171810d090a1f5a120cda3008a363c03f818701fa1b4c2ab84a31b4e12ac6d4805d10b20abc8028f9912820ccc35681630df60d741a68d9283ef3dfc21341b58bbe365a083c68b12e607140fb40459b46041c0228dad053e365c14d8d99038a1b4c0da873f03f106d608380451b5a0a7c6cb805f020a36441508d9f0536366419982951b361bf428a80d700fe1b4c07e80310d3a25cc7cc87831fc10116120869d020e06d46cd82911b2e0a3c6cc81c5008909060828d91020e06d46cd82931b3e0a3c6cc83330522365c0e2851501ae1b4c07e8031142e3e6412081510b2e1d8a0dacda30d42365c1e68d2100b604146c88107053a367c14b8d990dfa1454065807f0da603f421c885913e23f040b1859306ba0d7c0da8d928b271bf42c98daa879b04146c881070d42365c14e8d9f052e36641998d9f0026364c1af86fd079a083c6ca46a18d921bf428a81051b2201fc3698da30d1b15bc11f4515820e032c0828d910da6008c01480b5031605fc0c48da91b26367c4708013053a36b46908d971b461d54534419b8d523662083c1070e4a367a083c1051b22041c07e802f068e066c350868d0a2a111c22286b51b511456350868d03361aec0828d91068e1af46cb8107005e1b6c2b38da30a2a062436980fd00620ccc39b878382a210c43b1c4f519da369236dc5c703351ad66d28cb906661452350c107033604146c8818900fe1b4c35e8d9700be1aec2548029004610bc06c87631b521ad43508347005e03e411d8d931b360d7c15b85c90b82159c21385148d77008c01480db1f65066e0828d9103120d1c08380fd004600a40178dad0f0e036c06c843f087a368c6d48da509ee066c36d86eb0a2b1e0c6cc419b887e36a421e8da509ee02e434686bb029a14540b1852703363c746c947879b5a1af46cb87870ad636aa3c3c1051b2206241a386bd1b2e041c369802f0f06366436487368f070cfc12847818ad236aa1e5c85b024604a46d484a30a46369c29983cb1b251d1607c80f51b26348409983dd00e51b4e3a285df1b3609fc369477d82523c644eb477985c60414184833e8e8b008c6cb828b1b5a11043a24775831e062c6c78ce31b211b7e14584ab0ade1b7a09fc2951f6501c6071813f00d9001e3528f9f0daa19541e4800700e108f6143823c8ee3))) (q (q (ReplayFast.packedGroup 6 0x198601c8a5e878310f41e04445888a34f2327c49f13d50086016802083cb187c0f246438b4623a22fac5f30bf615dc1c645df80361dfa2d8c0e5169116be00d879485f304c445a4021803200820e9c2f903a5165e17089648b2703ac3de416781be059a081c1870205164612b8a4a869f0a341a7455d87aa1c122abc5f714d5154e2728bdc8a4b13240b741ad859606b41bb43498692252a28acbeb174505160a284fc89b7081c3d644c98b5232ba202c60b1a050f362d382bf1b050f2e5a58b530b5e2d421cec5a5080a0e84216434d88821d921a5c4ed08c213ba1a4c44111722e6407c802685f30d2425f82f886930d2426184cf14910d2642f84b510c10cce29b8752847f08fc3888db0863303dc0de42dd9d360ccc75042b38bc6154a145c2dd05160acc19182f785960dda16ec4470a460a8422382c708c2170a163c0170f750ace1508179088e0d6c0ab85248523111c3e0428b98b22382128c13913d909061d38a8a847f02343888e3504b6390211dc02f006634cc46483bc8183193c060811502362142060c8770226267205cc4db0dc21b647c88695078e030405c81a6846f10dc294849f078e132c26d41ff820219da0e2c3d7038907de028817a838b2cfc4eb400380061fa40e2858d0b0e2cca0e2c7e9167a15343f482dc83832e2c2b041b58aba244c5c5839d1a6106a60d481150232233a0d4c8fb022626820a8c31902a2133c26a8aac833710f42119046800f001c6ee8dcd04aa375a0c6c92d022627620a8c31915e60c642648ab4829f1444584413f827e224c43d84b1110d04de17b81371bd604f469d4137826e04c4697413f827e231c439413f898e26fa094c2c706dd041e2d185a908d903f614187368187294438b40bb874a1272039c80b0931011630185f50625009e15080d88027039c07e400b82d62a32003c0071d6a0964749400784b6095c7474005852a25b2001c72114e21e9453d4001800200140da40019b36000413f8d9f04fa1ce46cb400180060002002c0451b1e001c0098d2101f203ec6c986e31b35000e6d180451b1e001c0098439086e03e46d6800b1b5100060018d970e720002001c0451b1e001c0098d21020e01146c780070176000c0c080268007030c6cd80451b1e001c06d80131a42016c36b8fe11f5a000c32a8973000a01cc0fc83c51b4502ee0228d8f000e036c0098d2101763dda061c0451b1e001c06d80131a4203dc6de8d92800300046cf40098a660f0a000c007000203ec6cd4001825201fc6c88009008a363c0c680070026348400080f91b2604cc1af812320961a0c0b182af018504a60228d8f031a001c06d80131a42016c36b8fe10d223f140228d8f031a001c06d80131a42016c00080f901f6364c6cd86a306be1bec6c887470c85041e099802781f2364a003cda30002001c060900d004d001e0098d21000e1bf40838d9704fa1cfc09f8daa804f001c0838d9704fa004c69086fd1b1e009c2b381291b5a36ac220813f086e36a4391800a8253004c6908007020e365c6c7827d0dfa29a421c824107b612ac6d38a031b51009e00381071b2e09f437e80271b5a15bc21c881b047d009e6c78007020e365c13e80131a421bf46d584410ada0f7440d8a1b0dea1bcc6d28da9001614d40138d99084e3e7c32a8073162630746d083e9083e11aa013ca87141e009c3d88457105d00a6040805b007a09540e1806f0caa19743538fc117fe3c0401482b1069216c436b4107820e0a5c6cc829f1b5a001c37e80131a4236ac2e5871f1b2a1e6c01485970d66369432c892116263682083c0671f8e36946d18067020e36a421f873301b1041e0338dab000e004c690810b01b211046d6856905021dd437a402984f60aca003cd9b1b5606d43b78007002634846d183dd00ce365c0328029020e365410b8d9c820f070401e8758800f06d40838dad0216004c690828b025203640038da3087204fa094c28b0026348421781291b4604fe1ee86ec8253004c69080450051041e085800c81fb0a047f0401380261cea061c0c302b5004e07a8dab0216004c6c980631b4603f40838dad0882036414f829b0542365c6cc8d9f084e25cc3598a190e9d041e6d18dab0b961ca4198859081fb03d46d5810b00c615b42b48d971b5a0a7c7d940c3865e0d2a014c0291b1e042c03480071b460f740718d9301b6030c4f381bd1b5212ac389844f10c1030e37e8d9b01c61cf46c9402981c6364c37e8d9b183a1cf437840079a42038c6c986fd1b3602e406d800101ae0a54148828f1b5a365c6cc856b084e1a9436a8da307ba00a4003837f06f636946d0900d083e307429b83e908d50116000900c80530f745fd4023830a30d2006c0fb027d002e6c98d21026602e406080c30016019c7bb8d9680171ccc00582950475002e6cd8d931a4210bc00585231b2634840998531089e369c6d18e2b11c9002e14f86e31b2d00060188da3020e3644000842f086e10c411b8da88003041c6c880451b1e1b4c07e8023005207146d4819b001600046d68151088e036407c814f01ea364c6cd8d2102661d02000cda30002365c2b781c51b52002c0fb819b008a363c3698023005200340c086e91b25002e0cd80011b2e368c0228d8f0da606a409481ff1b5a15bc0058d9f0532366421386a50daa30e438d8da51df23682094c19b0002) (ReplayFast.packedGroup 6 0x54439e845f1849043618e859f12260dcc0608ce3075e159424882fb0ef20c240a88d5b0e7a32f4109826f08f1023e18e859f12260dcc06082e30c3e05b4347876b075e1cfc0dc85db011e07ac0f48151132632f46128219041e032c188855706b6043419c8e1b12021c220a8c1510b0e20dc43b88510582220a0a8c83110922184160885e8183042c39d408f863a1a3c2cf873f0aca157c24881dd040a023c338835a811f0c742cf855f03ba159424882050c06180434787390c3e05b43b583af0e7e06e42ed810d06b6056428f8e1b011e03042c381508e7f0dcc1918a370882117c03d887f0b8d1cf66b88e1b027239da1d7c3af17ae2a7239dc0350c320e846834739821615941d0848e8e5b252c2ca8128889b117c22680d88e2328e42c38a228d1f273c18ec7390e221a3c18e84610e591ce62c6857f0e220c7434781e508c2295457888648e3f1c7c4508aae8e6f1cdc55884c310ed1cde26784b511051c4639b87110e72184c39b8b9f11391ce639b831d166d1cde18e857f11462c9426a873383ca1892398c3530f891cbe00d80aa8e5b29b42c38b368e5700cc124472986ae1b96228872a86b30d6406c4151907a39e47398e2f1cea05446fd44d788ce124e22980d886930cc4111431d863a187c1a484af03a6124c24c44bb89ae296a1a4c31d170a1b9218ec68f063a118425d431d82160c8c166834914ba0ffc0268323040e187418e872903e51cae23280d8897712ec5178d4f14651b9657e858d14b512ee39584bb12062bd225dc4bb0dc91cae5c28889171e2bd235fc47d0d7d1ca601782e110851c9e1cd80348d1f1a3c393858916111c9e3478589170a130c45647258756126a391cef115651c860d98d8086e30d4c1b8471f898612d443a471d8986227238cc35704e9082610489b28e2f0fb424d46bf8c1a18d435f880482970d4c191814a8e232bb4778888e85ef06cc17b470f825a266a386cd6d130914e615f8a3118ad14560d88c770a2a14e20b8c5bb02e11c161c58b3a8df7032c50a46ef89e21272079c22501e60882248c22509220882079c0f300f51ba66718b668927180424946db8cde058665e817c82a3063c07f86fa81db0b2c0b040ad81da02b200bc01702a11ab600b86da8d4f005c3824485802e12122cac0170b29145600b85148693005c1a4415f802e057a0e0c017038108ee00b823a8cff005c7e3400d802e0032013c017004d186600b8b8a8a43005c2904161802e05822e1c01717f9158e00b8562899b005c26641b5802e06d227fc01709fd106600b84188aeb005c30c4459802e1162273c0171735123e00b88c888ef005c826444f802e30621f3c01719cd0c9e00b8b80862b005c37442db802e2382163c0171231036600b80d884eb005c2274035802e00d20dec0171ddd0686671831481a7046c4d640c9828208ac3cc40c383b60aca033c5a9014a09d2032c6ad0d4d018e396900c802f018c00b806700ca030c3978cf506d60c42031c06700c6089c061c323002f030c00b80d3019212bc0d040c38192241400bc01701921c5c06183270e5606f43e98119063e1dea0dec01701921c443e980c90fda11dc257848e802f034c00b87b10192338400b89050f7103562d389f481a7034c1f389cd01a6032425784e709c21fb43e9847705b61f4c3958c650ef5034e3f8895b019306f406480670aea035406985c2837b0b1c40c41a1970a1f9a064c2c7002e018c33f87bb10321cbc1f88461126a175449080c9037a1c6416380170f3a068437784d5097a1fb2377c0630f5635347418e871ce210c450d467f802e19fc37787b0858f0b1c193c32701850b1e16388268ddf11844e643e799c20f9a163c6130dde0b1c4c0871e858f1bbc30980630c4a0b1c1f8870d08c21c6426a871d07521c3a38fc01700c61c9c3db880f07e20ea445287d08e3702942d482768e2702d403640c381861cba195c185034d030e5f2806500c63ccc061813713263434299832b0ef61fb408c8deb1c2e12ac70e432b80ca018c09b84af117e3bc43b440c3858e2f943ce806500c6030c3e9871714a21c4a061c2c700ca018c3ec832b01861c5e27089cc8657032403282c7037a138403385570656125c3a583a903ca189426187e30fcd1c4e033806516ea0c42388c4e713991c3626384610e311b762d286dc8e0b021c06c46fd932a270a280c60d149a34421c2c50108860e1237dc4ab0ef91bd6270849c82a33bbc24d413f82a204fa379c06108723f6a376c48b046d1bae24580470731121631a8607090a120c01a46e396562c1c2588ade8dc301bc330803b00011b7e3438f6b0625100e25a84028db7022460546d9948a2a0c1c98a908da73b645128eac8d9306a441c811b10a5166e2cd80008d7b2d2c5a986bb8afa2d0235ac03b01c604e403546ad8bb6298c25e88668d4f176c4438a5909a62bca2fcc5f90c0615ca352c20104491a8e0f482c31b0e2b2413b4135826a34aa350c08504dd16de2db870d11fe044c4d2462980063b4208ac629157e045408989a28c5321ec41d811b10a90a2616b8832850b0a241428e9a85a32ee4168416782fe059a2cac0f90b290d3e0c8834e84a305fc12845df81c218a2066c59f0199153601785de804b1534012469d886234521a6c0fb06991a362d48d56800b03ec0024677954e2242339c0dd122d)) (q (ReplayFast.packedGroup 6 0x1acc32a80eb1cee1ad470d40eba06606dc0758ebf0bbe377a2ccc323084115ee28f899308ba35cc73c8e610af63872247c3a90c5507be383803503de123a19dc601067606f22a0c22b15350bde59c868f0b31077e2d382bf079a2dac17b81df0d7914e62d381e90c160f3429c90010c790b160d8837117463384162431785c602b448482b904e902be3058316815b3cd408a845512ea24bc555809100023c8405680af04510b1636083cb058a1412259c729117112b628884ac862f187425982070a821f742fa83168e8b273c2a1873e8e83187425987db040e150431c87508e7f0f2c0cacb510c5a06545a54075840e187416686db07fe0bd4170807503e50306060879e83430b7c0d0833e8db307cc66e86d88e77254c08d88c08b3700042cd825b1c1d1ce60318f2920191c5e38b849883332584422819911811cde07c81b68e6b07cc11047338c0225e4364cce30b211b0648481ad05721b2436046e98c02181418b45f98dd217e2397cce30e1117e6103874b0bca0c4479f85f88e5b081c30e801b0756210c302849a8e4727642be89d08e3b270468d89a28e232aac1ca8ae28e1311f42c846a597862efc27883ab07360fb4352803489b7022404282728923124424d4421840e187426d842120190ef639a82b0805b006401683bd05911a8604486a080af02840f380770756015a170c02f05c20804421470598560892364c47d0e111b0636086c91e95054616a84c30e2205442a8c08f0c4e1c142a8415185aa054404785510e3a1c8c6ae811b0c46185454047239312282c4c5471d918a23b46ae848b0c4d054604785510716263c0478551072a05443114711909e247c44e84cf0e9112ee04784bb0c4d1b6e1668a5c835320d46b081a883ab15240ea42e587da1b6a0eac2e503a91406304850080530394014470998ee28ac06c44c3939e079225fc2df154a0cfa25dc4bb098612fc43444bb8976222236cc01b14091b2639789f68d8306c40bb454385be0d4c5f984110a851af61a988a881630afc05846a391160fdc435468f952e2c3c1fb8b3883ef07dc6b4424580a20912338c0c700f519ae4c988ae8c8f2ad456b83c5149d18fe19882288c33186459c41cb903a1d343c8875b0f86072c4004625896e2b42309c3ab177d057e228815e8b0f166c70345438a860cfa1cfc3ed0931079604781e50c45097e048825e863f0c7c1cf423f847e04bc4e4438f88ce3092177c38f0c26161c1774619942208cc4b346138b0e1634566438f8c262b441c78393152d184e1c883931509180e2be88aa8b870f2c76b42c18582053a1b2c3650faa203425887ee8b1f147c2c745ab811e1af22c8c8030a11163e2b58ece88b311642d545839aea39ec0998e448583160c2c7857d0581163e58b85111601160e592857d164515ae5978b1f0a222c2a2b0c17f030218fc7a986468aaf271c1a9854399c60c42269c5431a09019603285db09a515362a6856b0ada3b322a6cea50ad23aba2a1cc7d0e59145e06581b68a2718f420cc4190b55134e28984d30972221a289c89309822bca282c5a513e9053e596814f163912561e5849485c70ea417144cf8e3a2bf2263c47d098e0e04286433997860ce45df410d821a1262263c47d0eee11ca134c61504d112d622b816c83531b240d48878892b0e34769423b81ba1642015c02b0475123e0ee848e88f300c42a641dd8a860772173c47f05cd117e0308a1e889b016c4a8402984f600a2201c18b0a250ebe1ee8a46838b00fc0e2423b803a08ea0ffc13d03fd0e8e21b851687431cdc53943998106284a1b9cbb90b850d6e4ac822086730e942784329827e13b47684325811e189a134c08f0c45080e0f482bf0451075610181d4848b09a45fc41d5848a075218fc4031566133c442431d8b4a0eba181c31d0606266218ec4c71165005600a86c107310c0e263897685fb0ea46c342fb806a0e6c00b41df803a077c4a342f18b461a8a177c38f0db10b061788b1083d718844fb410d8c16156408641dd874225320acc22905fa088a047c1eb063a023c1d489cf02b2042c0ee82c1092d023e047858f0b060c744e78a74811f023c17783250c4a130c58442ef811e22b2171c4e119060774160c47f090207820f5c31d05de0b042c181eb0d1e274a160c31d05de023c4ed81eb85c60b042c1868f0e6e07aa171c2e30582160c347887685c70b0434781e516f6160c44142c185c6023c39182c085c72b94160c08f10f2023c16084b511090b06047832885770c8c137c2bf121107ae45f8ad883c307b40f0803483bb15843008496836b032c06b846e811f023c230831d036a167c282810b122606f44e781e516fe12620dac31d0c3e273c0f281d30c4905d61668a370f8a16541bb408f82ea023c18e859f021606d400d8913037a0ea424b84af11e21cca0bac68f0c3e04fc3994159895e1cca0a8c615156d023e18e861f02da1a3c04781590bb61c440a8886914ea29943098b9e82b3167c166893b146d05462c389271c4e2c92086c4950c0d03061da8618811f1a3c30f831d02da167c305876b0bb60ebc48983730e7e06e406082e3011e0c7c0a8810d0cd62334671810906020c0c3038159044607a42ac83a308be029c0ba88ea82b3042c15d844c821b167c57b408f8d1e0c742cf861f02da1dac1d7873f0372176c047810d03d6) (ReplayFast.packedGroup 6 0x792075c323062e3cd4191813f09da05d424a4075803a00bc10381e507522efc17182071e6a0c8c07582cd00e903ae1008323045207b400b402f803a3cd4191802f09de074c70d80eb0646054a075cf3503a613bc1038323022a05b424a4057857e07a438d402f840e0794191801d005e14e4103805702220b1202bc323003a14e42a18687040e080479a80eb00ae0c14185822903da06f4086801681d70b3410586dd14ce0e341e58d771db23a647668de31d760f7412c894880af0c8c00e802f04020dd411481ed037a14dc24c402f9e6a0c8c27880651786015a00ec045003a1c640a78323026e155c0758045003a3cd41ae8ba316d600bc16685b70622338c2468bd11c3e067c26285970b5500be03b832316d60c44806802f0e69053e09b80eb008a007438c832306ba2e8c1888ce3029e06642db819f9c1a38546f882a31c21066619185570e09053e1918b6b043d052e3128afa81d70c8c02280eb003904de022801d040a09d2075cb450dea17dc24083ab05c20bea02bc1530b1d0116191801d1e6a03ac276813f1c36015c03b804506463cd409f84ed0296332430e82a7040e0b842ba873309090116191801d1e6a03ac276813f026e01141ab86e51e6a04fc19184ed029e054e0478ed0829f0c8c09f84ed0929052e28f8ecf08ba1bf408c8ac10b9a2b2a022ccc900be0c440228ce30b22018c5b7858e826f0c8c00e8f3501d613b409f82051da2023c372849481d7007402b832301d503f60f283ca81d7183403b80810402017c38b4081837a0e7c00b4057803a3cd41e8832300ae187410383ff05c20afc166822503e61cb407e4057803a3cd41e8832300ae0afc166808101d603f609f84ed1ae2155c1ae8e1b007603f41b58e770e7a07f436581630352045207ecea906223b146718e5f05463adc3cb84c481d7183402b82b9059a0afc00e84590c79020602b820b05720afc79a832306ba020409f84ed19923b4474a8e1b011e04540b180eb0e7a04dc1b58ce3061e40347628e5f0212068c4e381d11d6d03ae56188448103015c100801d064602044e38353034217dc075815309361c9439340eba0660dc2040c05704160b3479a8323010203f415280ea81fb1c240aa86a481d7147c03a808f1daa17440a7408180ae0afc8198f3506460204397833908fa264c0a888451136151c42a40818c1a0c8c1ae80fd0101015e1918057044d017e2fb86e880af193479a83230612015c09f84ed1d7e390c02f818f14023b3a02bc32300ae0dda040cf850af501d61c6851f0ad6170a02bc64d0c1a0c2c182820106a6007439b807500ae06f400b86070736152a03ac201064608a435f86d880bf390c6b881371c360eec07f8c42803b0924191801d01d6017c5f38075040e0d5c04085e50be2144a040c323003a017c5f38207201a006c2d780f280bf0074103824901d60c8c0d9836b05e90076124835301d63cd4191814b17ce017c65e8081059a0b2c10c800300f639ec6f0801d00361a6c8068e1f132e067c722408180be066419180f505e9017e0cc83530646089c16680ed000610bc75682251aea39ec02f8c2b01c63ae404086a9050625cc7f0818102fe39146718e6283330c8c5f3835306ae0d741848687035632f4109820f03320b3c24941998006378473d8eb903323b0c7228e9704f601740c083f883570d4c1918be70d0e0c2410083570a4e079c1ae82cd0416000c73d8d751c8a160c74b80e3007a06040d541e789ae000c114858319ba3264423414b849203ac19181b306d60bd4124836b01d606cc0d883531e6a0c8c0a58cbd109601ec027801b02b614dc24e81d30c5224dc7638c4708b6190c2de414b81d609241ab81b301b20c8c79a836b0402052c229862903a608a413181e709fd0926191842101d61c84191824900f6006c806831104260dba124c0eb04920c8c5b58f3505620b340018ccf0c7a0ae4166841885630c8c5b587210562087e188821f201a00bc00d81f285630c8c100820501b2114c131c62903a608a4373849c8493052c65a41cd9d4a10dc7554199885e171476584391db1052e29b80ea81fb0c3c39c40eb9e6a0c8c278806501d6058c0a58353033218a42b3861d040e0b840e68161064639dc0fe8ea91ae20ddc07182bf098a03b475b842f01f907f60c0817f1c86338c72f41cd86463aa41a9835706ba0dac75f827d03fa25cc3598249197a212c0e642499d523afc13e8d71043e03941588253184e3374480419986ae058c191835d059a2e640d68ebf01b206646b88cbd1096377c74a86430df2092413d8eb6833310bc75f85c919920d740cc8eb71bfe09261a98f6a8333039402d81630102128413d885d1d521ac435783091fca1b5c721823b030e377c0b98e5e82970c8c2cc88b90c5103ae79a806509e20c8c1ae80eb197a377c0a5835706a63c2c73b80df04c6159c30e820705c23aa40cc8253057e3afc13e83bc83330c8c1ae82491d6e109c4b986b30bbe3afc10c8e951da20964047819884c713c40328f0b173218a20a5c32300ca13c465e8ddf0b3218a42e482cd1d7e03840a540eb9e6a0194278832301d618a4166873706ed052e75f835d1d8a0dd413f85171e3a0b6415b8ecf0d5e1ae41a785c71da503ae191861d040e052c170859901d63adc131869a81d70c8c1038ea91ae20d7435489731f3e)))) (q (q (q (ReplayFast.packedGroup 6 0x38c0b386550cb63e4432881df02c605ac6e782a18152007c20541df81ea077c7518ead0aba3abc10182a10cfd0a9e00a85270a62069c0c28eaa83bf10f400a80f507020fa40ef846b1d56149c19541678d6a38320b2cea50326383400a8e5b020205940bf81671ab200ec07182a70d2a1a4c32c8f9900da05340828ca0854f064c75281671ab2038c706803b1cb605fc0b2843d002a03d40d3852708d60f4403686590025059e72d843d01ea0fbc2f3846b1d56059c6e7804b02ee02a20adce0d02ca040400a8ea902b6205c6ac82a585323a8a03fce0d0826108c3858dce802703d433f843d1c1a1a2c28c80131d3a11dc14982dc802705fc07a867f05423abc752817f00fe018421c80128543005414a82a11d3a02d475042998702013c1f586aa82b7383407181ff1d463be475284f507b60942082c4f51df102d60738a06812710f4293808b1c1a03d402082a51cce14dc35382a9016a06440c78ea11c720a641f381051d363a7412b82a70126058c1ac815a854f3aa43328fd90c9e0a9a154cea907460a9e4908ea2854b01f421b80611c1a005407a818501be05ac411822f84f219fa0b3ce0d008201f421b80610a4e0054080818b02d20a8c75485371cce037c0b3830d10461a4c12982791f32053428c84f5065e08bc207872b1d350a8e7068101086e005424f840309ea3be475181f18c9e07c440b428b81ea11042274283811e21ea13ec3df1d5909d601f807084df0cc46ac423b9d3608ec74e426d8a6a399a131c67301ba279212ec3030e39049636b827901b100467c8867b078e0044092423f847e226444d423f8afe180a112c08f1d5907f600a851f08ba3aaa0dbc4cb09b905ee0478b4a825f0f6c25180ed894a19ca066c3d91d5900560668d59047e07f4733853718d631b4378801507d203b43a989431add03b663680d1033d00560fe8e67019a356437880151b9e3a8c09783d10cc23ab41138ea50caa042c00680ed06f63e442a6842f079103360fe8e670662033409ec3ef025f14dc09786ef09e504be29b84eb1e6217dc24d40cd9d5203d470681311c7203344f4807a819b3aa41988ea31c1a122c06681fd1cce14d4755852707a23ab4752849f0c9e1b4434b808f09b1033670681fd1cce3aa40988e391e160054671817a802b00542158c6b18da18f200ac0cd1c1a03d46358c6d002a356401d8ea5025e11ac234843d088225747538eaf1d5a3a742b485b0825f00540978245044904be0fe8e67036e383400a8d59027a3aa475283e91d460dec75683d1025e38e40668263039a05cc72d826d007601fc08080851d3a03942268a09168609e42b1854c802b03340fe8e67036e05cc72d807f1c1a040407a8cbd00960cc407483d107de3a8c24e8ea91d5a3a94245806106f600545b38e9d09a611bc12e84410b963aba066c1fd1cce06dc706817318d631b429b840d0c7a3aa4066813d1ab2012c1358220836f07f473380f504de35640db8537047d09be0fe8e67197a16fc22a8f0a84db062c7558263a01a0424364851e84bb2b1c31986e2847f3aa409e8e0c83fb07f471c812d1c19005610c8c331d123a6c024854f038600520fec1fd1ab203d4706813b047e3aa2124c0f5047f403400d83ef00f503ce1f6804f01e6086417a422d99c6396a10fc16b13c2173a105c17f0302396c6718e38840b356475280fb87ba3ab207ac0f501f6089a101c1850e863aaa0fec1391c1907be5f18be10c790326064817a83bb1584325405797da02942d3860b00ae00c41ce863d0c6e281202bc057014a169c305844b0c7a208443140578406015c65d81fd03ba07ba0fec0f903f907be1018b0303de015c65d8ced00ae32ec2918320840712d40a788d483fb1e9c1d3847083ef0d8c0c98bec83db123c0b641e986462f9a0f3c04b03cb1fec31e41df8a0610220ecc6670866020c06f875f095206940ec822d055209720e8c7231395072611f859b0b0d06ce0d982130432153474b8ead0bc23b620d9cd770ad235d20d5c2db010a0a2a0d4c4f50a3d068e01a857506a9068639d8938833f0b5401741998c46185452d4175803219c209ac4370269054e030808308623f820a7c5fb154104de0ed8c228177138405d405180a2304c4de413581ca09f41d7411180762d22086c67b1f2212ac21b86f70559033613681f6815f233438a80af05f204ec69c40af8e2a04d469640ad815e00bc68c80ad0c6201942c78bc31c3617e408a40ad9a322f7403280ad0b1d02be30f84f10bb6054a056cec91786191c70d870d112a0f14554402f8646007401780ad08c202bc08681e501990436191826f0d1a077a066c323062d02b619180ad09660c8c79a8329011e13b409f80af092902b619183a90e821dcc086407583920d6a017c02f09860072017c323003a182c017805f015a3cd40668075092203ae07a8c24819b13bc0e98515022a386a056cf35064613c403281751e6a0c8c4e7849480eb0c8c00e802f044a182c02f855b093500be00e83230402081c0178213041e033403b824103ca044403a890903be02b203ac2071e6a0c8c09f84ed00ea134c24a407581d601d2088c3a9002d03361078207197a1e2420883230f12150c79a81e5019a0e341e5862d1d75043607581e500e903ae19184b280eb3cd41918744805f081c00e8323005e080c03a80eb040e) (ReplayFast.packedGroup 6 0x2244734013817a09e40048ea7001e3a8c1be8e0d008e00140c28083002a03fc2e788d70026356402e8dcf00d6008c74e406b837e086474481c31d360994125402384fe09ec1408ea11d360a2c75740139e2e196c0b3400f801e0cc4102400f801e004c72d808704de0024753800508660614706801501ea016c01d80e300da195432d8f910d9e008c3288279034e03642208eaf1d4a0dfc4eb8a3d0a2216cc2004013800a00247538e0d09ee0944137400f9c1a058c0b58ac91b9d00160048ea7000a10c4752400580263aa4055800f1d5e01ac750818300263aa475580091d4e020c70680f5000a356401d80e3014e01c2002c00f1d5e01ac7508eab01ea01f40498005014f1ab4142407d98d631b406f80e71b9e079c74e40059d56003c757844700d63a840c180131d520024753808301ea401442c86d71fca3f0434880051b9e0214025807d02c6029c12980d9052a0fd474e407d830600247538083200a3f9436b8691000a373c7f086c7002a208c05a85271d3a0d341f58ead00fa3a8a002c1831c1a00540b5875f016a06941298e9d06ba0012007c06b1d42060c0098ea900123a9c0418e0d002a16b4146800f1b9e010406f816b017201c4752806106fe1bcc5ad81b30d2202d474e407180b601c205cc0131d5202ae0668ea4801f003c7518eab01ea31ac63680b907a210fc0558620817301ac750828d0306004c75480091d4e020c70680b91ab2016c01d80e300e33d6403840b9801e3a8c75580f518d631b421f862107d602ae083863c801f003c049c0611d49003e0098ea904fa004c754806b1d42003c06f80e71b9e3a74756807d0d8a3e442ae8ea480fb0024753837d1c1a122c02386eb072e153c20982451d11003e0048ea70106060c146807d1ab20df4706848b008e00547f0900516b619e43638a170d220e5c20984151b9e012c2df80e902c6094c05a88171d3a003c619823d1d3501f602d83e101c63d6413a406b9d5603d421f844f1d36004c75480091d4e3a941bf8ead02160f6416d82c71d5e326c547854d1d3a2fec2e581ba8027004c752806b01723a8a035c0f500263a9407980fb1ab1004e755801300123a9c752837f086201f41e4853100d6038c0738e9d069a06ca035c43f00123a9c752843106fe004c298806b0cfa38340308083002a03d4105900504f232cc71c80ff024501f600980091d4e3a941bf84310d9a14c4035d05500123a9c07a843f08d6104c0d483fa80270fa40048ea71d4a10c40308083002a03d4751843f07de356475680e3153e4054085854d0caa080c09240098156373c0048e671c1a05ac0358ea3008e004c00a8093082601f46ac8ca104c502ae21180aa818b092471c40ab8012399c0498012801338340358ea3008e004c07a8c6b18da00246e7843d084614dc199846f1d4a0f441f78ead018a3abc055855c818b174c31e40ab9ab2005456a400980d6004c09e8ca1002601ac70680091cb605a409e8d591d46011c045801504c6104c055400980d63a8c0098e0d002a338c71c80ff00123aac75281cd055a12ac34286d5121e02e61ea8eac812f0ab425586850daa243a035c013087a0fa408e40138026373c035804b01ea025c21180a8812f02e47558ea91d4a01ac70680971cb6040400a816303e20a92035c0b91d56025c72d80131b9e3aa41f980f518d631b46ac806b01ca3a7421e84231d4a0f6c06281630546257456740c5893e383400a8ac902a23a8c24581b70c9d02e60098dcf084602e400f882e817316d475183850886383404b8e5b0202004c6e78ea9002a03d46358c6d0152058c40b8675018a411c1c384f5029a061c0c48e39060e3a8204bc0131b9e03d421e8423012e058c150409781ea004c6e78423087a0a840098dcf012e3aac211843d1d5205cc733840b0a52383400a837907023a8c752848b07a6127c05c40978a06066a009cea91c1a023402080971cce037c0b581811d56004c72d85031df23a8c24581051c721c3c29383c2820b05f43c24013812e399c706816b002619e40ad40138d2a004a04bcea90116383400a818b1ab2037475283db0ce6059472d816903fe025c0828ea282cb062c1f981651d5614d41e1418b9d52383400a82991d463ab42458633093a0a0a0c0c3f302ca3834754801501be06140b58529034e0a6434a8ea31fb206020b2cd5901ba01ae7538e0d1ab200ec00a80f5087a01ac0b2846b07a201b432a8f9112423aa475181818c9e3a920b2cc6b18da091a035c5271d5238346ac803b002a01ac32d869712423a8c1f0848b044a137a08fc1010459047620f80930666399a04bce0d02d2040432a8657018a3f9404b814c8157383472d81691ab2040400a8ca10ce6195432b80c51fca025c0a684f5066d025e706816901ea062c0c48eab1d42110c22783e7047501fe07a85dd133d01760c08e0d01fe01740b580df0082020c00a80f50b9e087c33e8fc51e2e149c7f2875d0d2a1c2c08f811d082610542448ea3009e0fac1dc85dd06f23aac0ec864880fb108c03f8dcf0cca199c7f2807d01be19e432880970156396a04bc0df1c1a05ac15383ef002a1bfc04b40ab8156140c81240ab9d4a018407a8eab039a0614117900481273a9421e80f518d631b40b281df1ab20fbc2f3846d08d63aac0498dcf009637fc05541df82ca3a9421e8e0d01ea)) (q (ReplayFast.packedGroup 6 0x17c19180bb165632ec25e808101722c6c1d2841b086a2e1a05dcb4d000601845a58677021602dc5a286f509c22a542fb85fd0c0211f41d589ab09fe018c58d820107ee0d4471d40b996562c1c5df80811635017e00180bd016a0b54007810b16962c1c30b805f168a1bd42fb85fd08fe12041d587390345017e58383d11656020458d8bc30c262efc19c805f098e0fb41298ce30b2634ec0358db4810312f42888ee90c5e13e42564077816a0b54007811900c219dc089813b025a04e404780bd1696000c05d80c500ee35047218215017101de0018b4b0216032403b83ed01022efc100851f0582393c2b68e3e8193000c1f48bbf0a3e0b046a140c58326338c0bb40bd924a247205dc10b168a1bd41d584e10bee17f430081bd011e08045a58063017338f42b68e4c816f000c05d8060816b08fc44f88970b122d2a055c5e30aa902a608c88dc814f1524104409f935e276204dc3d105dd025e6708a7f011e066204ac59f03d9024e4d4826919c22702041c3530252150a03fc1db04c101f603e808f12f627f203ecce1141901c65c4806d99fa0f5c677406b81ba306c3704067908a24e408c895280c3023c55d405f80be13944ba405f88f2184c3b384e509c205bc03081d703b6017c5df84e50752131c30c890a80bf017c508406188fa13945df83a91806151c508405f8752070202ec5bb1aa9014e089817080a3044c48a404b88260542023c0470b3e182c4de404799c211840b6805105aa116c02f805300ba011c08989d4808f116c233859f00960e0c054845b00a2000417880468097014416a804b022a19144c6405f8096167c22d8c090cd2278a02ec929121a0fdc47940538d46229a028c4610975012e230838f15f1011e497897501222aaa020c2d50b6d00ce31f8d868063033c06885c680471534369401f8c7a17c419e401b94862cbc0ce892e802b18042ac849a802702940648066802300cc00f81f2801f027c0e8400d89da04fc68840098ffa1982002c0051cce383400a800d00120cc475180111d521274245886e80133a946ac80fb1c1a00ec00680091d4e3a9400a8ada801b0014733800d001e403467181090a6e004a007cea51d52127c755800d18d631b40078ce300be004e2c881fc801f0014136400d9d4a38e4007800d09463aa40028e67002319bc09e400d801e00347068e3901fe00247538ea506fe10c403080051cce020c00889d7004619f482a8fe50d3a0ff427a80131d5613dc72d801b02c605cc6e78041012a038404d86411d3a094c0df823115a63a6a00dc0051cce0f440ae801b1e35004e75280091d4e0dfc2188e39001a00441e780230cfa415434e84f50d060abc7f28f990ace03d400986ad1d36012c02382911d42251472d815d1f0a006c018837280970014733816300a2396c02581b111b101460b180051cce38340438173099a373c74e804101c20252025c0f50d5a3a6c70680ff002a30344a0832f1e7e3a82009cea500123a9c1bf84311c72004400983ce808f00144ab8e66804700247538ea51c7200441bf8431079e383407f801501ea0ab40818ab91d56396c750808705b6004a008ce0d002a1b4478b8126801f38e475280091d4e383400a8d590076003c102801113ad003e71c8ea50956128c7558ea9000a399c2998a00801b383471c80ff00123a9c7528431000a399c00a80f518d6104c0068ea3082a373c042800f1942025c755843f0a6a0c54237851d00a21ed2008c6d10daa3c5c32f871311e9003e70680ff00123a9c21880051cce005402585bf0b263c4c0b18e5b1d52061c1e984a3102e004433a400d9c72104c75280051cce03d40068dcf001e35641f580471d56063c01140478a6a1772011c0051cce003c6ac866f1d52128c70680091d4e005447a86850daa03344eb400f80123a9c00a800f025e3aa2007c0091d4e0014733801507d214dc03f80fb01d9003671c841300123a9c7528431000a399c706801518d631b456481731cb6061c0068e9d0662356401d80e5001e3aa41f485371abe11a2007c3db094601b40088654801b014c0f24005801e3a8c0048ea71c1a00146e784150e163f940388ea4800b008c0078ea5000a198c6504005801a38340078ea3008e00140c280091d4e005403581531fb2196403689d700ba3562038c00d00123a9c0028433030a020c030900500d7008c06f80e31b9e198c6ac4023801e3a8c0028ea900d6008c13e8a5a80d70024753800f1d460014706848b06fa00541e882371d49008e24f8ea4801b008c6ac800d1d4a0176002849f095603147544023801e3a8c64e800f1d46001475280151c1a011c05b806d0caa09e40048ea708662a7c08685671c72008c74e8a6f00271534756400d816e003c751800d1ab2004c64e8a5a802738340078ea3008e00247538005086600541e8806d0caa3e444878ea4801b0024753800f1d460df40028e0d002a00341e883ef1d4a1bb4754400d802638e4706811f002638e40118e9d04323a2405e80b7001e3a8c002818500123a9c706801501ea003474d8285050e070c7508eaf0732239c1a68651010e02142938a79034d00360098e3900463a740078ea3000a00247538e0d002a02240068eaf1d4a01740f88ea90cc6373c20a8ead0e162d3c2ae405d9c1a058c0b588811b9d008e07a827f04f60a047508e9b1d5e) (ReplayFast.packedGroup 6 0x3294072860b0c1a18ec01580550702331408880808057000c65280e5197e107c02c8c4b198900360018226801300240018ca516e633446678b130caa3e442ae8cc08013000c1138441053e0024015800d0b8100ae1c589b107820fc429b8ccf01da03fa004c1c70716000c30586090c1a18ec3078009005607cc5b88037194a2dcc6678ba5191a0204008825700d6058c04781a08057000c31d844504e500362b38ccf000632945b98cc1198a00fc2d84009871618ec216860b0c12081c6678ba5198a105454a4003805601b400680090c1617b42f486090aee1754001402b805601a2036c02b01190036015800d00d3084c1088b72801b1db40068009012e182c304806900061c041618b4b0b1a258a034c08500d200ac0478b8880d31db4015860901be2d2a02cccbf08522e92015c009012e1824306802b19fa0f6c071402b8c1a002404b860907ca0f742778cf6802301a402c806c801b002404b860b0c1a183c129800d002208644098088801b094c006802a813700fc01e8c5a805700ac004809700c30184310808980e20166044805916f902261ea83dd16f101865da8bab07ba2d52015c213043a17a42f685770012182c3048089199d0036006825300c2039c00480970c1617b42f486090c1a00ac67283e307be2df467b821309d215dc001845b0135039e0308cfc81c713bc68840618012025c03083dd07ae00ac677406180c202365c48085843a333a030c009012e0f641ea808d0c1617b42f486090c1a183c0158b7918b633a410984e90a6e15dc6388bd902fa30dc2b6816b117900ae14780090c1a00ac125400d8012025c30585ed0bd21824006806107ba021410985770113000c0478b4b0baa1c02042cb6d04b22d92030cc6104b2327a006cc5d04b23252004c009001a042c6674009801a0224085808507a2084410e8c811712327c0048bb48067300c03e400d87a21824306860f01d603dc1088217043a003407a806100662f145e38bc116b200f4071813300de03cc32a82ff1f3e18445ea406181ee0874108806101d6003407a8b690bda17a430480fb16f9018607580f7043a003407a82110bda17a43048061185203ec61d406181d603dc0068133027205dc6718bba801b087430488af01fe039c6228b89001a04040b1806082030034293803d0af2186c600817f19c6308207dc56d0aee05ea07bc609199e03ac07b80ff01da084c002810101f62d2a080c08f199d03fe30480fe81ef03ac3048ccf01ee03b407fc08f115d03de2f685e9042615da076cc310c762dcc09c808081d703dc07580ed01fe11043b640ff81ee03ac66780ed01ae1b9430586090c76003c04040fb8ada3302076c0d918e603b2075c36d063208442f685e90aee01dc075860b0c1211842d540eb82be03aa006c6090c1a003207ac63b1712311409c81ee81e71824306860f180200cc5dd40ed8bd217c4149831281d718241c683cb1a39039e6308217199d037e5b48b7d0ade2e3206ec8f7180605040eb853f1696372454985a5137103462dc83cd0a822d2a016c455005901460288092819b0e2c61740c999c2031603b8b4a817b01dc6708a2881770cec0f181d48047008c22f40b98046406a05bc023141102d601186d6815f008c15a408380463d7203ac4470a45017e18e80471acd013603a8b1f00be29840268553158101d604789310c45018622a815080bf338458f8325111a1304575404d809a0b544dd404d911a2cd4575404b8096096412d8c888097313412b8c50803b0b5400e4033811e0452018c71f15f5008e03b8ce1105100663988019004600cc26980310db500ce1988ede8063013430e80608047006416683fe8033134c16680230452089c1008033003200c451b81f28067008c0a3802e80470b34019802304420fbc041402386ba0b3467084d300ea00cc22b80e9015e083c22880230f8222e2019c4d300ea3384166835d197a02bc0758cbd09a601d467082cd06ba00cc025808f00be25bc30c858113de08cc53b404b9d86378475c8c990bbe1ac47f28e970096052449c81131c3d02be5a5808f1d86378475c8c9904f6177c49f896b0d661ac411c89731fca07e4002820f00973a5c021814902c6012a03ac41100e902b601a84e71545020e10980af041e289c19680b50362085404184d306de1a1c05680850216001c768875b0eae135438140ad853a16543728389015902d605780b5042a0dba05acf0b016a11840ba40b581e20a742498f0a815f3fb41bb408197a22f4c31e4077811e189c26184cf0aa20ec2031c2d5013d01860f9832305c1017e4a4858112cd003e00180b505aa003c089811900c2023c05e805f00c61bd4270817719c60202031c0b505aa003c08c808f00ee018c583886d1655020619880ae80c72d2c2be8afb016a018c4368b2080c72d2c2be8061000602dc5a2847d05ed017e047805f0d762d2a02fc0b505aa003c0898119022e01dc047805f0262048403080bd160e018c5958081177e35ac58d408196562d2c5838617167a14ec16a800f071614b42aa84a705d5018e030800302162d1437a84e1036217dc30283ab09fe02e451f405f8006018405e86770216017c0408b21168a1bd427081b10bee17f43008605075613fc0318a35017308045ba831a81032bec43680b480bf000c0308b4b0cee02d42be8b070c2e))) (q (q (ReplayFast.packedGroup 6 0x3600683628073141c026403788e60132006c3470019009e0138639057e09c4800871b03d2088431a8369130d009e31c80370432136c10d836f035a02c42208026806f051c01b80b3057e18d419b86350c6e02944f983ac806f18d4129835d06d205f41b3820d05fe077404e80a504ce194c05f8fb118c628ec0d5866d006e172419b80af086619a201bc0bf06ba294c21780828063065c029402f8bfe1b7c647402d8c6e1012015c93d05be18dc05d8c048053338403b8a2c8027300c0eb8012800300043614023800225a200fc0010c79006e4ee82d71441005e0008524802301dc1d2801f0592154c16a84550046147c2b5801106463334017401185aa004422a8553004615ac28f88af074a006c0dc849d1c0612bc29680508023115c000801f137a11542a98029074a007c164851f0ad6004401580a30936005c2fb8601040200b4053838c805b15cc39f402b803e0e941738aee80230e944fa80a5002219b2014c001003e32ba011c3a5177d007e2d4855308aa01dc2d285a1074a2efc24d84750bee18043028b41003e16b47a883ca803f15ac02684fd16a2050427d822b068618b2008c42d07de35fa007c585012d0036103861d097d002e1c88461012d001e0668772800b0e4c04b40038992000600380010eda000c31d85d9000a1824306831f074200ac10a8cd1194a172c6674005800e00141f781fa800b34440008d1319ee1db42b480c88003001c002821b0002001c1f78011001e0264006800100ee001c001860b0c12183431d860f115e12dc4d18ad100f2318400581db003e019a007cd11001b01dc0028007001e0854006400f800a001c2f685e915d2004430586090052003a008c077000a001c00882150046003663d8d110bda17a43048cf70aee0032011c00707de0002008c60900ee22bc305860d00222f640118bc50a9e052a011c63b03dd004619880068003004403b8005000e000c304860d0c1e086c65e8161022a08541a48000802301dc002800700061824306863b0c1e03c410d807b02ea32f402782770002019c008829b0ac5000631d800304ee182c30481ef178a2f345ec80010a9e096c4b3400b9a2e344467e849f0131001600385ed0bd2182400583ef199e33246608023000a15dc2b682bd1695008e003800b199e0fac65f83ef1992182c304860d0c1e083c62a854f00621c7c4578ad1166a272a005c00700160cc465f400b999e025c1ea8cc0800f008c003800b08c2000c31d80750bb1002e0168037000e116c005402d918600b201bc02d095e025c6fc802d000e182c304860d076e116c526402d805a00dc5c1402d805a002e04b860b0c1a0edc0058e6a806f1834005c0230c12002a016c0230c121834016800b19ed00b6003845b0c1a025c1ee86991a21008e003860b0c1218340168023012e00dc73583b708b6293467b83dd0a0100de0fd8023800e1824306834b000e00a401c83d1006e00b402d80031a1e32c466d8cf701ca09fc0c88437016a1954688813500de008c63d803b09560c045dd40398c1a001c230845108ca000c304863b007a34441b28038807b001c2288465000618ec0858039804e176201bc0070052001c304860d06963322016c0070c121834016834b170500b600380298c12183409f846103a5007e3568270801301dc4574007800e002410380368023000c0258ba1172e09545ce4007800e182c2f685e90c1215c42d54009801200fa003c009000e000c0ac400b8a6213a2003c0070012000c1038222800f00240038b8918c200f466f801f0a6e311467e800b0021007e01680091a2e337c0c88b8918c200f40018cb704fe03946888cfd07b610dc05b4007805a00240038469036a0f445208042800f0024001863b000e09dc214801f00e2025a00fc02d071a00240244007882600b400485eb0c7600e4003801f11be00a4024c3d10087000c5c48cb718c2337c68b8d1d01ca00f413f8191087602da014c02d0012000c23880db01de2e2465b8c6119be345c5da8d1d00b600f413f819104b63522003c0390012001c065847107a200a414b803f8006088a014c38d001200a2003c02d071a00e40048003049a010c06d80f901de2e2465b8cdf1a3a345c622800700b609fc0c8843b007d00e6209802d0012000c2178449012e01845c48cb718c2337c68b803901c2096c02d827f032208d2021c38d001211c41e8802980062e2465b8c6119be327c0148d1c805b0024001860b0be21824306863b0bde10fc02180c7019e0ecc350897f0a4200b45ca81510395010e21f850f0012000c02a804919de2e2465b8c6119be039413f805901f21a2429a846f07a2104c03786550cae19643678fe500862ed41e08d0919fa054c0e2869d031218ba02ccb890012318466f805500923114008c183000632dc13f80e519fa004403780b70cba10e42188fc11a3a342450c8a0f193d012604d8b7900922d9202ac00900062e2465b8c6119be33f4072803d00161a2418a853507a206d403784130852195c5da8fe50085002e5c4803d000632dc13f863b188a060c02a84311a1210945da800b03dd01565c48003196e039407a80b8807f0d7c0414009801208342f485ed0aee182403b8b4b071a00ae38083be801b15b45a5400980122dcc0068ccf198200ac2b3856919a200de220829f0b8100ae65f8cc10006) (ReplayFast.packedGroup 6 0x2f6c191801d09e201946654005801203b407e8009016a044a000c2d500860004033800500e2005c08d8be900e900160008071002e016408d80a880030064000807b049e006400282bf0d420aec003802705d20112003c005000e03240294019800a00bc00c8003139e001c2e4802981fa02fa00cc00b0032002442b8c0300d9006603b81db0091001e00383230009005e0178004800f0014041801900110016002802900c600ac00b8005005202e40fa800700dd00ae00280170052028c031808d01ce02ba014c0710052005c038802b01ca019c4db807a8057005c033802b01020b540028007005a01dc021807f009100b616a801700e200cc12081d708aa00b2019c0790086074c069402d93f600b2015c071000a005c0194029802e01ac01580288067019c019807b136e0392019c085000e0124155809104be08ac16f8c1f068e33641a28bb30085005e019803f010a01c4040804b0092014c60f8347008201ec16f801680830214025804900a60aac19782d50086010406580768097003403d82d50116010a01fc2d5007e036c02982d5007e00cc02482330086012c04280cd1dcd012e0258052807f007c03d4033800a020a016c09300b60674080400580e20b5400280428057325c0044005805a0b54002809b017a00ac014400580e2039400280ab006600fc04085a307160e5403b8565049e01ea01fc05708ae031a019c2d5000a00fc055805500ba011c019405d80ee02b4019405585aa001401f838b03ae361c03b839503b6253c22d8088807f01242938003071600fc0eb81db1b0e01da01fc01b05d9001601f8055000a0e2c02482d500d2010c02e8066800b01540238077072a001401f82d50b6e01f4023807705e6116c070407d88ae029a034c2d501260294044881113f601dc0eb8d8680ab00fc16a808f00aa039c04c403f80e2003416a804300fa01a401f8be9016101a616a804303ea0b54034407d801a0b54021807d00d207d203ec07d008e01dc056c461000902ae31b898d0015017608d805c815304fc6a240a18716042204ec8710011022e1448008809b3bd4029402b966a0022011c0f9105e0132006c023000f0b7c003800100ee02140338053005608ac27d800d01f900ae00080850116019a006c009032e0032003c0e5000e1224011802a800f0004033800700e100ae038808300a60004033808505be00ac0628a9b0456022e19e8347019e0d8a034c0b300e1012e29f80c4807f01a408d806c805b02a4004400b8002002c0b74025811603e2005c2d5008601dc01281db003e02040168083001602aa016c077004a076c00f82b3015603fc1c586f5017500960008048804300f401b80f9092e03d420d401f8002009200bc33f067a0504079822b1369000e0b7800180a6005c15d8085000203cc03c847b0282118c0408003068e07da001cbef000203cc01680770456014c29e80030041000631b80010b52007a000c02d000201dc16f834300a608ac29e802198d20202000c6370006008407d804d0bee18140004021802e0aec010803f02f2012c0d7810e80970d0419f82430c0a0c9c07a804c807f005c15d80210142027401f80f50096005c15d8021014200fc07a809d06b100fe01f804d01e202b2087c0f506b1005e088810f002e020403a8079022a03e43c6804c822b00b403b8475007a01c42588d888223005c03a805301020fdc7748078821f03cc0048075020601e425e852a81f703cc07d402f864600bc5e98e1f0216067a063c00500ed0106021804903b60452017c0c7005e0102059c0430236019a017c9f7057606c40888177022e05042f9810f0d0202cc1ab869f005e1adc095411798ee067a08ac0530092269c03d411183620b347cd410d801203b61918018818f03b427180090646031c16a8110818f138c4fb81b1197a05dc67180c681db138c37a80ed05aa010c086800882270c8c0cf8019071a334a088c043021b044c0334109882e014a083c1d71846014a06cc0d900f5041601e849880a303140288076820701d42888078809f011c22d846100ee013c0534039807a00e2080c09304ba14ba04bc4b9012d03fe2c58096809b142402640fb8a16013207cc50d009903de203804c81eb146c02640f382ae0132078c483009903be31a804c81933cd4064402f8c6e00ba02fcce100bd03b615d81ea80330b5400c409599c20252075cabd0189039e018800881cb0b5402140e38722025a070c0a703b6253a06fcca900a503760aa804c81b7004c02140d989a20022068cbf10099033e0cb8008819b076c4e7807680bb067402e407780ee2d0200dc0770035032e03b80dc819301dc06840c780ee19aa05fc077032902ee03b8710817301dc40f40b780ee063205ac077105502c603b89fe815f01dc51f40a780ee2642052c0771229028e03b892c813701dc4be409980ee268a047c07712a5023603b8970811301dc4b0408580ee290a041c07716a5020603b8aaa80f701dc510407980ee2c2a03ac077165d01c603b8ae280df01dc50e406d80ee27e2035c07711c501a603b88da80cf01dc497406180ee24e202dc07711a1016603b890680ab01dc47e405380ee2d42012c077004a2a645a040518b02025a027c091012e0e4420e404b8a8a0362024c07712e9010e03b89dc807f0c84026403d88fa013201dcbbf0099)) (q (ReplayFast.packedGroup 4 0x34407980210a6605da008c001000e260c000800b007a003400880dd004500460008007001600f40f0800f810e0092006c00b01de001c282800080170034024800b0086003c0008007012a039c02c400b801a0124041800b00f2020460f83470bae064c23d800100a6050c231850f020605042ce86fb05a1003e23d8007008e040c0268080801b003c0068048801f001c02f8000801b002c006801f002e028a006ceeb00020044003800f01d5002e003800100f6002c02380790206025423d814500cd002e00389cf0051001e00980010016001c00680750102028437a40138002002c006807509c20412006c013013a01e2005c00b0036014403b80ff000a003400e80e3004e020a00ec0070101006e003802a8017012402980e5000e01dc04080e3026d001e00080790022001c03a8097001600140338e270109001e00382d500860014005800d0039004e0028084800f0b5402480070012002c000801100ee076c22d80c305e603fc05b4007800a0024005805b0136018402780068017039400582e900ee01ec00d8013090e0122015c0770102038c06f4027820e22ea00ec0d900cd006603380178012001e0cb85d70062027a002c02f000a04340008007007a01cc23440078646040c0d48ccd033e042c76a4005800a273c08680010022) (ReplayFast.packedGroup 3 0x338400080070006053c06a400385aa001404280070012011c0018019009100260018009001601e403a8067012e389a005c001000e1f7c00a82fc8013000c024807500ce246c0414003801600040038003020a00ec1d484f080070004005803d001e001c00980dd0182000c008855e8007000400581050002004c0058ce3001200340028003000e02540088017035e14cc0b980390076260c20582e501ae093416981c90091005e009817d0002002c01e80dd0022001c007800d01d200ec4c183b5006a09ac11181cf06c1004e005800d000200f401b80f9004603dc2da8497066a05da001c0010006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29911 : (runProg 6 (evenMask 217) (s29911,get4 s29911 0) p29911).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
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
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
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
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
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
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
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
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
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
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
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
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h58 h61 h63 h64 h74 h76 h79 h84 h91 h94 h99 h104 h107 h110 h116 h117 h127 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u27 := (R u91 Z1341 91)
  have u40 := (R u104 Z2030 104)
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
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u164 := (R Z3653 u208 208)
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
  have good : Claims4 f s29911 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4644,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u91 (R u84 Z945 84) 91),(R (R (R Z5558 u63 63) u107 107) u127 127),(R u91 (R u84 Z945 84) 91),(R u91 (R u84 Z945 84) 91)⟩,⟨Z1897,(R Z6226 u116 116),Z1897,Z1897⟩,⟨(R u121 Z2961 121),(R Z7078 u74 74),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4870 u76 76) u107 107),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1139 7),(R Z5708 u107 107),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 Z2119 121),(R Z6442 u116 116),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3427,(R Z7466 u116 116),Z3427,Z3427⟩⟩,⟨⟨(R u1 Z392 1),(R Z5022 u107 107),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u91 Z1375 91),(R (R (R Z5810 u63 63) u107 107) u127 127),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2332,(R Z6650 u99 99),Z2332,Z2332⟩,(R Z3976 u76 76)⟩,⟨⟨(R u7 Z710 7),Z5353,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1692 65),Z6008,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2669,(R Z6863 u99 99),Z2669,Z2669⟩,Z4380⟩⟩,⟨⟨⟨(R u65 Z24 65),(R (R (R Z4719 u63 63) u117 117) u127 127),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R u84 Z1018 84) u116 116),(R (R Z5586 u63 63) u127 127),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R u104 Z1953 104),(R Z6286 u116 116),(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨(R (R (R Z3092 u58 58) u64 64) u188 188),(R (R Z7145 u74 74) u99 99),(R (R (R Z3092 u58 58) u64 64) u188 188),(R (R (R Z3092 u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z290,(R Z4896 u76 76),Z290,Z290⟩,⟨(R u71 Z1175 71),(R (R Z5746 u63 63) u127 127),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2196,(R Z6488 u116 116),Z2196,Z2196⟩,⟨Z3503,(R Z7588 u28 28),Z3503,Z3503⟩⟩,⟨⟨Z493,(R Z5047 u117 117),Z493,Z493⟩,⟨(R u91 Z1424 91),Z5841,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R (R Z2451 u79 79) u127 127),(R Z6713 u74 74),(R (R Z2451 u79 79) u127 127),(R (R Z2451 u79 79) u127 127)⟩,(R Z4030 u76 76)⟩,⟨⟨Z777,Z5379,Z777,Z777⟩,⟨Z1744,Z6058,Z1744,Z1744⟩,⟨(R u126 Z2812 126),(R Z6893 u74 74),(R u126 Z2812 126),(R u126 Z2812 126)⟩,Z4474⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4774 u76 76),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1049,(R (R Z5651 u63 63) u127 127),Z1049,Z1049⟩,⟨(R u104 (R u71 Z2013 71) 104),Z6334,(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨Z3319,Z7227,Z3319,Z3319⟩⟩,⟨⟨(R u7 Z315 7),Z4935,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u84 Z1220 84),(R (R Z5767 u63 63) u127 127),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2251,(R (R Z6542 u28 28) u99 99),Z2251,Z2251⟩,⟨Z3611,(R Z7694 u28 28),Z3611,Z3611⟩⟩,⟨⟨Z599,(R Z5231 u117 117),Z599,Z599⟩,⟨(R Z1497 u94 94),(R (R Z5862 u63 63) u127 127),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u121 Z2535 121),Z6760,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z4098⟩,⟨⟨(R u1 Z814 1),Z5401,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1764,(R Z6110 u74 74),Z1764,Z1764⟩,⟨(R Z2874 u117 117),Z6928,(R Z2874 u117 117),(R Z2874 u117 117)⟩,Z4530⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4840 u76 76) u107 107),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R Z5686 u63 63) u127 127),(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨(R u104 Z2073 104),(R Z6394 u116 116),(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨Z3372,(R Z7359 u28 28),Z3372,Z3372⟩⟩,⟨⟨(R u7 Z337 7),Z4983,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R (R Z5787 u63 63) u127 127),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2279,(R Z6596 u116 116),Z2279,Z2279⟩,⟨Z3725,(R Z7815 u116 116),Z3725,Z3725⟩⟩,⟨⟨(R Z651 u79 79),Z5296,(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z5968,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R Z2610 u116 116),(R Z6816 u116 116),(R Z2610 u116 116),(R Z2610 u116 116)⟩,Z4264⟩,⟨⟨(R u84 Z894 84),Z5510,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1833,(R (R Z6162 u74 74) u116 116),Z1833,Z1833⟩,⟨(R u57 Z2945 57),(R (R Z6999 u28 28) u116 116),(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z4596 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4660 u117 117),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u91 Z958 91),Z5566,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1919,Z6240,Z1919,Z1919⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7084 u74 74),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R (R (R Z4875 u63 63) u76 76) u107 107) u127 127),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1146 7),(R (R (R Z5724 u63 63) u107 107) u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2136,Z6450,Z2136,Z2136⟩,⟨Z3443,(R Z7491 u28 28),Z3443,Z3443⟩⟩,⟨⟨(R u65 Z428 65),Z5031,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u91 Z1384 91),(R (R (R Z5815 u63 63) u107 107) u127 127),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R Z2344 u110 110),(R Z6666 u116 116),(R Z2344 u110 110),(R Z2344 u110 110)⟩,(R Z4004 u76 76)⟩,⟨⟨(R u7 Z719 7),Z5363,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1706 u99 99),(R Z6022 u116 116),(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨Z2677,(R Z6868 u99 99),Z2677,Z2677⟩,Z4396⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4731 u63 63) u127 127),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R u84 Z1022 84) u116 116),Z5615,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R u104 Z1963 104),Z6298,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨Z3107,(R (R (R Z7156 u74 74) u99 99) u116 116),Z3107,Z3107⟩⟩,⟨⟨Z295,(R (R (R (R Z4900 u63 63) u76 76) u117 117) u127 127),Z295,Z295⟩,⟨Z1196,(R (R Z5751 u63 63) u127 127),Z1196,Z1196⟩,⟨Z2206,Z6500,Z2206,Z2206⟩,⟨Z3519,(R Z7593 u28 28),Z3519,Z3519⟩⟩,⟨⟨(R Z519 u27 27),(R Z5052 u117 117),(R Z519 u27 27),(R Z519 u27 27)⟩,⟨(R u84 Z1431 84),(R (R (R Z5849 u63 63) u117 117) u127 127),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2461,(R Z6724 u99 99),Z2461,Z2461⟩,(R Z4040 u76 76)⟩,⟨⟨Z782,(R Z5383 u107 107),Z782,Z782⟩,⟨Z1752,Z6068,Z1752,Z1752⟩,⟨(R u126 Z2818 126),(R Z6898 u74 74),(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z4484⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4787 u76 76),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1070,(R Z5663 u107 107),Z1070,Z1070⟩,⟨(R u104 Z2057 104),Z6348,(R u104 Z2057 104),(R u104 Z2057 104)⟩,⟨Z3323,(R Z7270 u116 116),Z3323,Z3323⟩⟩,⟨⟨(R u71 Z319 71),Z4946,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1224,Z5772,Z1224,Z1224⟩,⟨Z2255,(R Z6554 u28 28),Z2255,Z2255⟩,⟨Z3641,(R (R Z7750 u28 28) u99 99),Z3641,Z3641⟩⟩,⟨⟨Z618,Z5256,Z618,Z618⟩,⟨Z1556,(R (R Z5867 u63 63) u127 127),Z1556,Z1556⟩,⟨(R u121 Z2548 121),Z6785,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z4112⟩,⟨⟨(R u65 Z843 65),Z5405,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1788,(R Z6120 u74 74),Z1788,Z1788⟩,⟨Z2878,Z6942,Z2878,Z2878⟩,Z4564⟩⟩,⟨⟨⟨Z141,(R (R (R Z4848 u63 63) u76 76) u127 127),Z141,Z141⟩,⟨Z1114,Z5695,Z1114,Z1114⟩,⟨(R u104 Z2077 104),Z6408,(R u104 Z2077 104),(R u104 Z2077 104)⟩,⟨Z3382,(R Z7416 u99 99),Z3382,Z3382⟩⟩,⟨⟨(R u71 Z361 71),(R Z4998 u117 117),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1288,(R Z5794 u107 107),Z1288,Z1288⟩,⟨(R Z2289 u107 107),Z6614,(R Z2289 u107 107),(R Z2289 u107 107)⟩,Z3754⟩,⟨⟨Z657,(R (R Z5302 u63 63) u127 127),Z657,Z657⟩,⟨Z1638,Z5978,Z1638,Z1638⟩,⟨Z2619,(R Z6832 u99 99),Z2619,Z2619⟩,(R Z4278 u107 107)⟩,⟨⟨(R u84 Z903 84),(R (R Z5520 u63 63) u127 127),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u104 Z1855 104),Z6176,(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨(R u121 Z2949 121),(R Z7038 u74 74),(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R Z4610 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4686,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u84 Z1001 84),Z5575,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R Z1923 u117 117),(R Z6256 u28 28),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨Z3018,(R (R Z7108 u28 28) u74 74),Z3018,Z3018⟩⟩,⟨⟨Z267,(R Z4884 u76 76),Z267,Z267⟩,⟨(R u71 Z1161 71),Z5738,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),Z6460,(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,⟨Z3469,Z7518,Z3469,Z3469⟩⟩,⟨⟨Z450,Z5036,Z450,Z450⟩,⟨(R u91 Z1388 91),(R (R Z5827 u63 63) u127 127),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2402,(R Z6694 u116 116),Z2402,Z2402⟩,(R Z4012 u76 76)⟩,⟨⟨(R u7 Z725 7),Z5371,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1724,(R Z6032 u74 74),Z1724,Z1724⟩,⟨(R Z2688 u20 20),(R Z6885 u74 74),(R Z2688 u20 20),(R Z2688 u20 20)⟩,Z4416⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4739 u76 76),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1030,(R (R Z5631 u63 63) u127 127),Z1030,Z1030⟩,⟨(R u7 Z1990 7),(R Z6310 u28 28),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R Z3121 u116 116),(R Z7195 u99 99),(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨(R u7 Z302 7),Z4921,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R Z1203 u20 20),(R Z5756 u107 107),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2243,Z6518,Z2243,Z2243⟩,⟨Z3546,(R Z7633 u28 28),Z3546,Z3546⟩⟩,⟨⟨Z550,Z5197,Z550,Z550⟩,⟨Z1459,(R Z5853 u117 117),Z1459,Z1459⟩,⟨(R u104 Z2485 104),(R Z6740 u74 74),(R u104 Z2485 104),(R u104 Z2485 104)⟩,Z4056⟩,⟨⟨Z800,(R Z5388 u107 107),Z800,Z800⟩,⟨Z1756,Z6086,Z1756,Z1756⟩,⟨Z2828,Z6905,Z2828,Z2828⟩,Z4494⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4794 u76 76),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1075 u117 117),(R (R Z5671 u63 63) u127 127),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R u104 Z2062 104),Z6358,(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨Z3327,(R (R Z7276 u99 99) u116 116),Z3327,Z3327⟩⟩,⟨⟨(R u71 Z326 71),Z4950,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1228,Z5777,Z1228,Z1228⟩,⟨Z2259,(R Z6566 u28 28),Z2259,Z2259⟩,⟨Z3647,(R (R Z7764 u28 28) u116 116),Z3647,Z3647⟩⟩,⟨⟨Z625,Z5269,Z625,Z625⟩,⟨(R (R Z1579 u27 27) u63 63),(R (R (R Z5871 u63 63) u117 117) u127 127),(R (R Z1579 u27 27) u63 63),(R (R Z1579 u27 27) u63 63)⟩,⟨(R (R (R Z2581 u54 54) u58 58) u178 178),Z6794,(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R (R Z2581 u54 54) u58 58) u178 178)⟩,Z4197⟩,⟨⟨(R u65 Z854 65),Z5410,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1818,(R (R Z6130 u28 28) u74 74),Z1818,Z1818⟩,⟨(R (R (R (R Z2904 u40 40) u54 54) u64 64) u184 184),(R Z6972 u28 28),(R (R (R (R Z2904 u40 40) u54 54) u64 64) u184 184),(R (R (R (R Z2904 u40 40) u54 54) u64 64) u184 184)⟩,Z4578⟩⟩,⟨⟨⟨(R Z165 u20 20),(R Z4860 u76 76),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R Z1124 u94 94),Z5699,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u104 Z2081 104),Z6418,(R u104 Z2081 104),(R u104 Z2081 104)⟩,⟨Z3388,Z7440,Z3388,Z3388⟩⟩,⟨⟨(R u71 Z365 71),(R Z5008 u117 117),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),(R Z5799 u107 107),(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨(R (R Z2293 u76 76) u107 107),(R Z6624 u116 116),(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,Z3821⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),Z5310,(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨(R (R Z1655 u94 94) u128 128),Z5988,(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨(R (R Z2660 u99 99) u116 116),(R Z6844 u28 28),(R (R Z2660 u99 99) u116 116),(R (R Z2660 u99 99) u116 116)⟩,Z4296⟩,⟨⟨Z910,(R (R Z5531 u63 63) u127 127),Z910,Z910⟩,⟨(R (R Z1868 u99 99) u116 116),(R Z6194 u28 28),(R (R Z1868 u99 99) u116 116),(R (R Z1868 u99 99) u116 116)⟩,⟨(R u121 Z2953 121),(R (R Z7058 u28 28) u74 74),(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R (R (R Z4618 u63 63) u107 107) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4706 u63 63) u127 127),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 Z1008 84),(R (R Z5580 u63 63) u127 127),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166),(R Z6268 u99 99),(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166)⟩,⟨(R u121 Z3046 121),(R (R Z7131 u28 28) u74 74),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z271,(R Z4891 u76 76),Z271,Z271⟩,⟨(R u71 Z1169 71),(R (R Z5742 u63 63) u127 127),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R Z2185 u74 74) u110 110),Z6472,(R (R Z2185 u74 74) u110 110),(R (R Z2185 u74 74) u110 110)⟩,⟨Z3491,(R Z7530 u28 28),Z3491,Z3491⟩⟩,⟨⟨Z456,Z5042,Z456,Z456⟩,⟨(R u91 Z1392 91),(R (R (R Z5834 u63 63) u117 117) u127 127),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R Z2427 u63 63),(R Z6704 u116 116),(R Z2427 u63 63),(R Z2427 u63 63)⟩,(R Z4022 u76 76)⟩,⟨⟨Z771,Z5375,Z771,Z771⟩,⟨Z1736,Z6048,Z1736,Z1736⟩,⟨(R (R (R Z2740 u54 54) u61 61) u181 181),(R Z6889 u74 74),(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z2740 u54 54) u61 61) u181 181)⟩,(R Z4456 u117 117)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4748 u76 76),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1041,(R (R Z5646 u63 63) u127 127),Z1041,Z1041⟩,⟨(R u7 Z1996 7),Z6320,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 Z3197 126),(R Z7217 u28 28),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u7 Z306 7),Z4930,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u84 Z1213 84),Z5761,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2247,(R Z6528 u116 116),Z2247,Z2247⟩,⟨Z3606,(R (R Z7650 u28 28) u116 116),Z3606,Z3606⟩⟩,⟨⟨Z557,Z5206,Z557,Z557⟩,⟨Z1487,(R Z5858 u117 117),Z1487,Z1487⟩,⟨(R (R Z2503 u110 110) u128 128),Z6749,(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,Z4084⟩,⟨⟨(R (R Z807 u76 76) u79 79),Z5395,(R (R Z807 u76 76) u79 79),(R (R Z807 u76 76) u79 79)⟩,⟨Z1760,Z6100,Z1760,Z1760⟩,⟨Z2857,Z6919,Z2857,Z2857⟩,Z4506⟩⟩,⟨⟨⟨Z88,(R (R Z4822 u76 76) u117 117),Z88,Z88⟩,⟨Z1082,(R Z5678 u107 107),Z1082,Z1082⟩,⟨(R u104 Z2069 104),Z6368,(R u104 Z2069 104),(R u104 Z2069 104)⟩,⟨Z3353,Z7303,Z3353,Z3353⟩⟩,⟨⟨(R (R u71 Z333 71) u79 79),(R Z4975 u117 117),(R (R u71 Z333 71) u79 79),(R (R u71 Z333 71) u79 79)⟩,⟨(R u57 Z1253 57),(R (R Z5782 u63 63) u127 127),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2263,Z6580,Z2263,Z2263⟩,⟨Z3663,(R (R Z7768 u28 28) u116 116),Z3663,Z3663⟩⟩,⟨⟨Z644,(R (R Z5281 u107 107) u117 117),Z644,Z644⟩,⟨(R u91 Z1590 91),(R Z5958 u74 74),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2596,(R Z6808 u28 28),Z2596,Z2596⟩,(R Z4240 u117 117)⟩,⟨⟨Z869,Z5415,Z869,Z869⟩,⟨Z1826,(R Z6138 u74 74),Z1826,Z1826⟩,⟨(R (R Z2926 u116 116) u128 128),(R Z6982 u28 28),(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩,(R (R Z4586 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u84 Z186 84),(R Z4865 u76 76),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1129,(R (R (R Z5704 u63 63) u117 117) u127 127),Z1129,Z1129⟩,⟨(R u57 Z2089 57),Z6428,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3415,(R Z7450 u28 28),Z3415,Z3415⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),Z5016,(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨(R (R Z1339 u74 74) u94 94),(R (R Z5803 u107 107) u117 117),(R (R Z1339 u74 74) u94 94),(R (R Z1339 u74 74) u94 94)⟩,⟨Z2313,(R Z6640 u99 99),Z2313,Z2313⟩,Z3854⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R Z5336 u117 117),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨Z1659,Z5998,Z1659,Z1659⟩,⟨(R (R Z2664 u99 99) u116 116),(R Z6856 u99 99),(R (R Z2664 u99 99) u116 116),(R (R Z2664 u99 99) u116 116)⟩,Z4304⟩,⟨⟨(R Z940 u20 20),Z5549,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1885,(R Z6208 u99 99),Z1885,Z1885⟩,⟨(R u121 Z2957 121),(R Z7070 u74 74),(R u121 Z2957 121),(R u121 Z2957 121)⟩,Z4628⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4646 u63 63) u127 127),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u84 Z947 84),Z5560,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1899,(R Z6228 u116 116),Z1899,Z1899⟩,⟨(R u121 Z2962 121),(R Z7079 u74 74),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4871 u76 76) u107 107),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1141 7),Z5712,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2126 121),(R Z6444 u116 116),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3428,(R Z7470 u99 99),Z3428,Z3428⟩⟩,⟨⟨(R u1 Z398 1),(R Z5023 u107 107),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u91 Z1377 91),(R (R Z5812 u107 107) u117 117),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨Z2336,(R Z6652 u99 99),Z2336,Z2336⟩,(R Z3984 u76 76)⟩,⟨⟨(R u7 Z713 7),Z5356,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1694 65),Z6014,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2671,(R Z6865 u99 99),Z2671,Z2671⟩,Z4384⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R (R Z4720 u63 63) u117 117) u127 127),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R u84 Z1019 84) u116 116),(R (R Z5597 u63 63) u127 127),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R u104 Z1954 104),(R Z6288 u116 116),(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R (R Z7150 u74 74) u116 116),(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z291,(R (R (R Z4897 u63 63) u76 76) u127 127),Z291,Z291⟩,⟨Z1177,(R Z5748 u117 117),Z1177,Z1177⟩,⟨Z2198,Z6492,Z2198,Z2198⟩,⟨Z3505,(R Z7589 u28 28),Z3505,Z3505⟩⟩,⟨⟨(R Z514 u27 27),Z5048,(R Z514 u27 27),(R Z514 u27 27)⟩,⟨(R u91 (R u84 Z1425 84) 91),(R (R Z5842 u63 63) u127 127),(R u91 (R u84 Z1425 84) 91),(R u91 (R u84 Z1425 84) 91)⟩,⟨(R (R (R Z2452 u79 79) u107 107) u127 127),Z6717,(R (R (R Z2452 u79 79) u107 107) u127 127),(R (R (R Z2452 u79 79) u107 107) u127 127)⟩,(R Z4032 u76 76)⟩,⟨⟨Z778,Z5380,Z778,Z778⟩,⟨Z1746,Z6060,Z1746,Z1746⟩,⟨(R u126 Z2813 126),(R (R Z6894 u74 74) u99 99),(R u126 Z2813 126),(R u126 Z2813 126)⟩,Z4476⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4775 u76 76) u107 107),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1051,(R (R Z5652 u63 63) u127 127),Z1051,Z1051⟩,⟨(R u71 Z2018 71),Z6340,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3320,(R Z7253 u28 28),Z3320,Z3320⟩⟩,⟨⟨(R u7 Z316 7),Z4940,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u84 Z1221 84),Z5768,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2252,(R (R Z6544 u28 28) u99 99),Z2252,Z2252⟩,⟨Z3613,(R (R Z7695 u28 28) u116 116),Z3613,Z3613⟩⟩,⟨⟨Z606,(R (R Z5234 u63 63) u127 127),Z606,Z606⟩,⟨(R Z1498 u94 94),(R Z5863 u117 117),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R u121 Z2541 121),Z6761,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z4100⟩,⟨⟨(R u1 Z817 1),(R (R Z5402 u63 63) u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1771,(R Z6112 u74 74),Z1771,Z1771⟩,⟨(R (R Z2875 u117 117) u127 127),Z6934,(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩,Z4548⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4842 u76 76),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1103,Z5691,Z1103,Z1103⟩,⟨(R u104 Z2074 104),(R Z6396 u116 116),(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨Z3373,(R (R Z7360 u28 28) u116 116),Z3373,Z3373⟩⟩,⟨⟨(R u7 Z339 7),Z4989,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R (R Z5788 u63 63) u127 127),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2280,Z6600,Z2280,Z2280⟩,⟨Z3727,(R Z7827 u99 99),Z3727,Z3727⟩⟩,⟨⟨Z652,Z5298,Z652,Z652⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z5972,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2611,Z6818,Z2611,Z2611⟩,Z4268⟩,⟨⟨Z897,(R Z5512 u107 107),Z897,Z897⟩,⟨Z1834,(R (R Z6164 u74 74) u116 116),Z1834,Z1834⟩,⟨(R u57 Z2946 57),(R Z7000 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R Z4598 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4666,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u84 Z997 84),(R Z5568 u117 117),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R Z1920 u117 117),Z6244,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R (R Z7088 u74 74) u99 99),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4881 u76 76),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1148 7),Z5730,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2151,Z6452,Z2151,Z2151⟩,⟨Z3445,(R Z7502 u28 28),Z3445,Z3445⟩⟩,⟨⟨(R u65 Z430 65),(R Z5032 u117 117),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u91 Z1385 91),(R (R (R Z5816 u63 63) u107 107) u127 127),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R Z2345 u110 110),(R Z6668 u116 116),(R Z2345 u110 110),(R Z2345 u110 110)⟩,(R Z4006 u76 76)⟩,⟨⟨(R u7 Z720 7),(R Z5364 u107 107),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1712,(R Z6024 u116 116),Z1712,Z1712⟩,⟨Z2678,(R Z6879 u116 116),Z2678,Z2678⟩,Z4400⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4732 u63 63) u127 127),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1023,(R (R Z5616 u63 63) u127 127),Z1023,Z1023⟩,⟨(R u104 Z1966 104),Z6300,(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R (R Z3118 u116 116) u128 128),(R (R Z7168 u74 74) u116 116),(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨Z296,(R Z4901 u76 76),Z296,Z296⟩,⟨Z1197,(R (R Z5752 u63 63) u127 127),Z1197,Z1197⟩,⟨Z2207,Z6504,Z2207,Z2207⟩,⟨Z3521,(R Z7594 u28 28),Z3521,Z3521⟩⟩,⟨⟨(R (R (R Z541 u76 76) u79 79) u107 107),(R (R (R Z5053 u63 63) u117 117) u127 127),(R (R (R Z541 u76 76) u79 79) u107 107),(R (R (R Z541 u76 76) u79 79) u107 107)⟩,⟨(R u84 Z1435 84),Z5850,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R (R (R (R Z2475 u40 40) u46 46) u64 64) u176 176),(R Z6731 u74 74),(R (R (R (R Z2475 u40 40) u46 46) u64 64) u176 176),(R (R (R (R Z2475 u40 40) u46 46) u64 64) u176 176)⟩,(R Z4042 u76 76)⟩,⟨⟨Z783,(R Z5384 u107 107),Z783,Z783⟩,⟨Z1753,(R Z6074 u99 99),Z1753,Z1753⟩,⟨(R Z2821 u117 117),(R (R Z6899 u74 74) u116 116),(R Z2821 u117 117),(R Z2821 u117 117)⟩,Z4486⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4790 u76 76) u107 107),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1072 u117 117),Z5664,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u104 Z2058 104),Z6352,(R u104 Z2058 104),(R u104 Z2058 104)⟩,⟨Z3324,(R Z7272 u99 99),Z3324,Z3324⟩⟩,⟨⟨(R u71 Z321 71),Z4947,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u84 Z1225 84),(R (R Z5773 u63 63) u127 127),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2256,(R Z6556 u28 28),Z2256,Z2256⟩,⟨Z3642,(R (R (R Z7752 u28 28) u99 99) u116 116),Z3642,Z3642⟩⟩,⟨⟨Z620,(R (R Z5257 u63 63) u127 127),Z620,Z620⟩,⟨(R Z1574 u27 27),(R (R Z5868 u63 63) u127 127),(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨(R Z2556 u117 117),(R Z6786 u99 99),(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z4114⟩,⟨⟨(R u65 Z845 65),Z5406,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1789,(R Z6124 u74 74),Z1789,Z1789⟩,⟨Z2885,Z6955,Z2885,Z2885⟩,Z4566⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4857 u76 76),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1118,Z5696,Z1118,Z1118⟩,⟨(R u104 Z2078 104),(R Z6410 u28 28),(R u104 Z2078 104),(R u104 Z2078 104)⟩,⟨Z3384,Z7419,Z3384,Z3384⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z5001 u63 63) u127 127),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1296,(R (R (R Z5795 u63 63) u107 107) u127 127),Z1296,Z1296⟩,⟨(R (R Z2290 u76 76) u107 107),Z6616,(R (R Z2290 u76 76) u107 107),(R (R Z2290 u76 76) u107 107)⟩,Z3756⟩,⟨⟨Z663,(R Z5303 u117 117),Z663,Z663⟩,⟨Z1640,Z5980,Z1640,Z1640⟩,⟨Z2620,(R Z6837 u116 116),Z2620,Z2620⟩,Z4284⟩,⟨⟨(R u84 Z905 84),Z5522,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u104 Z1857 104),Z6184,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u121 Z2950 121),(R (R Z7043 u28 28) u74 74),(R u121 Z2950 121),(R u121 Z2950 121)⟩,(R Z4612 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4690 u63 63) u127 127),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u84 Z1002 84),(R (R Z5576 u63 63) u127 127),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1924,Z6260,Z1924,Z1924⟩,⟨(R u57 Z3020 57),(R (R Z7118 u28 28) u74 74),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z268,(R Z4887 u76 76),Z268,Z268⟩,⟨(R u71 Z1163 71),(R Z5739 u117 117),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),Z6464,(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,⟨Z3470,(R Z7520 u116 116),Z3470,Z3470⟩⟩,⟨⟨Z452,(R Z5038 u117 117),Z452,Z452⟩,⟨(R u91 Z1389 91),(R Z5828 u117 117),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2423,Z6698,Z2423,Z2423⟩,(R (R Z4014 u76 76) u107 107)⟩,⟨⟨Z758,(R (R Z5372 u63 63) u127 127),Z758,Z758⟩,⟨Z1726,Z6040,Z1726,Z1726⟩,⟨(R Z2689 u20 20),(R Z6886 u74 74),(R Z2689 u20 20),(R Z2689 u20 20)⟩,(R (R Z4418 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4740 u76 76),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1032,(R (R Z5637 u63 63) u127 127),Z1032,Z1032⟩,⟨(R u7 Z1992 7),(R Z6312 u28 28),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R Z3123 u116 116) u128 128),Z7198,(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩⟩,⟨⟨(R u7 Z303 7),Z4925,(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R Z1205 u20 20),(R Z5758 u107 107),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2244,Z6520,Z2244,Z2244⟩,⟨Z3547,Z7639,Z3547,Z3547⟩⟩,⟨⟨Z551,Z5198,Z551,Z551⟩,⟨Z1461,Z5854,Z1461,Z1461⟩,⟨Z2487,(R (R Z6741 u74 74) u99 99),Z2487,Z2487⟩,Z4060⟩,⟨⟨Z804,(R (R (R Z5389 u63 63) u107 107) u127 127),Z804,Z804⟩,⟨Z1757,Z6092,Z1757,Z1757⟩,⟨Z2838,Z6906,Z2838,Z2838⟩,Z4496⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4796 u76 76),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1076,(R Z5673 u107 107),Z1076,Z1076⟩,⟨(R u104 Z2064 104),Z6360,(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨Z3328,Z7295,Z3328,Z3328⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4951 u63 63) u127 127),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1232,(R (R Z5778 u63 63) u127 127),Z1232,Z1232⟩,⟨Z2260,(R Z6568 u28 28),Z2260,Z2260⟩,⟨Z3649,(R Z7765 u28 28),Z3649,Z3649⟩⟩,⟨⟨Z631,Z5275,Z631,Z631⟩,⟨(R u91 Z1580 91),(R (R Z5872 u63 63) u127 127),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R (R (R Z2582 u54 54) u58 58) u178 178),Z6795,(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R (R Z2582 u54 54) u58 58) u178 178)⟩,Z4200⟩,⟨⟨(R u65 Z856 65),(R (R Z5411 u63 63) u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1820,(R (R Z6132 u28 28) u74 74),Z1820,Z1820⟩,⟨(R u104 Z2907 104),Z6976,(R u104 Z2907 104),(R u104 Z2907 104)⟩,Z4582⟩⟩,⟨⟨⟨(R Z166 u20 20),(R Z4861 u76 76),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R Z1126 u94 94),Z5700,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u104 Z2082 104),Z6420,(R u104 Z2082 104),(R u104 Z2082 104)⟩,⟨Z3390,(R (R Z7446 u28 28) u99 99),Z3390,Z3390⟩⟩,⟨⟨(R u71 Z366 71),Z5010,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R Z5800 u107 107),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R Z2294 u76 76),Z6628,(R Z2294 u76 76),(R Z2294 u76 76)⟩,Z3823⟩,⟨⟨Z680,(R (R Z5311 u63 63) u127 127),Z680,Z680⟩,⟨(R (R Z1656 u94 94) u128 128),(R Z5990 u28 28),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨(R Z2661 u116 116),(R Z6845 u28 28),(R Z2661 u116 116),(R Z2661 u116 116)⟩,(R Z4298 u117 117)⟩,⟨⟨Z915,(R Z5538 u117 117),Z915,Z915⟩,⟨Z1871,(R Z6196 u28 28),Z1871,Z1871⟩,⟨(R u121 Z2954 121),(R Z7062 u74 74),(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R (R (R Z4619 u63 63) u107 107) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4707 u63 63) u127 127),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z1010 84),(R (R (R Z5583 u63 63) u117 117) u127 127),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),Z6272,(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,⟨(R u121 (R u91 Z3048 91) 121),(R (R Z7133 u28 28) u74 74),(R u121 (R u91 Z3048 91) 121),(R u121 (R u91 Z3048 91) 121)⟩⟩,⟨⟨Z272,(R Z4892 u76 76),Z272,Z272⟩,⟨(R u71 Z1171 71),(R Z5743 u117 117),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R Z2187 u74 74) u110 110),Z6480,(R (R Z2187 u74 74) u110 110),(R (R Z2187 u74 74) u110 110)⟩,⟨Z3498,(R Z7568 u28 28),Z3498,Z3498⟩⟩,⟨⟨Z459,(R Z5043 u117 117),Z459,Z459⟩,⟨(R u91 Z1393 91),Z5835,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2429,Z6708,Z2429,Z2429⟩,(R Z4024 u76 76)⟩,⟨⟨Z773,Z5376,Z773,Z773⟩,⟨Z1740,Z6052,Z1740,Z1740⟩,⟨(R (R (R Z2741 u54 54) u61 61) u181 181),(R Z6890 u74 74),(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R (R Z2741 u54 54) u61 61) u181 181)⟩,Z4457⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4749 u76 76),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1044,(R Z5647 u117 117),Z1044,Z1044⟩,⟨(R u7 Z1997 7),(R Z6322 u99 99),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 Z3204 126),Z7221,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u7 Z308 7),Z4931,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u84 Z1215 84),Z5763,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2248,Z6532,Z2248,Z2248⟩,⟨Z3608,(R Z7651 u28 28),Z3608,Z3608⟩⟩,⟨⟨Z559,Z5222,Z559,Z559⟩,⟨Z1490,(R (R (R Z5859 u63 63) u117 117) u127 127),Z1490,Z1490⟩,⟨(R u57 Z2509 57),(R Z6754 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,(R Z4088 u107 107)⟩,⟨⟨(R Z808 u79 79),(R (R Z5396 u63 63) u127 127),(R Z808 u79 79),(R Z808 u79 79)⟩,⟨Z1761,(R Z6102 u74 74),Z1761,Z1761⟩,⟨Z2858,Z6920,Z2858,Z2858⟩,(R (R Z4510 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4830 u76 76),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1088,(R (R (R Z5679 u63 63) u107 107) u127 127),Z1088,Z1088⟩,⟨(R u104 Z2070 104),Z6370,(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨Z3355,(R Z7322 u28 28),Z3355,Z3355⟩⟩,⟨⟨Z334,Z4977,Z334,Z334⟩,⟨(R u121 (R u91 Z1265 91) 121),(R Z5784 u117 117),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨Z2264,Z6586,Z2264,Z2264⟩,⟨Z3666,(R Z7799 u99 99),Z3666,Z3666⟩⟩,⟨⟨(R Z646 u79 79),(R (R (R Z5284 u63 63) u107 107) u127 127),(R Z646 u79 79),(R Z646 u79 79)⟩,⟨(R (R Z1603 u79 79) u127 127),(R Z5960 u74 74),(R (R Z1603 u79 79) u127 127),(R (R Z1603 u79 79) u127 127)⟩,⟨Z2605,Z6810,Z2605,Z2605⟩,Z4248⟩,⟨⟨Z882,(R (R Z5416 u63 63) u127 127),Z882,Z882⟩,⟨Z1827,(R (R Z6144 u74 74) u99 99),Z1827,Z1827⟩,⟨(R u57 Z2939 57),Z6988,(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R (R Z4587 u63 63) u127 127)⟩⟩,⟨⟨⟨(R Z189 u76 76),(R Z4866 u76 76),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u7 Z1132 7),Z5705,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u57 Z2095 57),Z6434,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3422,(R (R Z7451 u28 28) u116 116),Z3422,Z3422⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),Z5018,(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨(R (R Z1340 u74 74) u94 94),(R Z5805 u107 107),(R (R Z1340 u74 74) u94 94),(R (R Z1340 u74 74) u94 94)⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),(R Z6644 u99 99),(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,Z3866⟩,⟨⟨(R (R (R Z703 u74 74) u94 94) u110 110),Z5340,(R (R (R Z703 u74 74) u94 94) u110 110),(R (R (R Z703 u74 74) u94 94) u110 110)⟩,⟨(R u1 Z1663 1),Z6000,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2665 u99 99),Z6859,(R Z2665 u99 99),(R Z2665 u99 99)⟩,Z4306⟩,⟨⟨(R (R Z941 u20 20) u27 27),(R (R Z5550 u63 63) u127 127),(R (R Z941 u20 20) u27 27),(R (R Z941 u20 20) u27 27)⟩,⟨Z1893,Z6212,Z1893,Z1893⟩,⟨(R u121 Z2958 121),(R (R Z7072 u28 28) u74 74),(R u121 Z2958 121),(R u121 Z2958 121)⟩,Z4632⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4648 u63 63) u127 127),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u91 (R u84 Z948 84) 91),(R Z5562 u117 117),(R u91 (R u84 Z948 84) 91),(R u91 (R u84 Z948 84) 91)⟩,⟨Z1902,Z6232,Z1902,Z1902⟩,⟨(R u121 Z2963 121),(R Z7081 u74 74),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4873 u76 76) u107 107),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1143 7),Z5715,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 Z2128 121),Z6446,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3430,(R (R Z7472 u99 99) u116 116),Z3430,Z3430⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z5025 u107 107) u117 117),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u91 Z1378 91),(R (R (R (R Z5813 u63 63) u107 107) u117 117) u127 127),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2339,Z6660,Z2339,Z2339⟩,(R Z3988 u76 76)⟩,⟨⟨(R u7 Z714 7),Z5361,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1703 65),Z6016,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2672,(R Z6866 u99 99),Z2672,Z2672⟩,Z4390⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4728 u63 63) u127 127),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R u84 Z1020 84) u116 116),(R (R Z5607 u63 63) u127 127),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z1957,Z6292,Z1957,Z1957⟩,⟨(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R (R Z7154 u74 74) u99 99),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z293,(R (R Z4898 u76 76) u117 117),Z293,Z293⟩,⟨Z1182,(R (R (R Z5749 u63 63) u117 117) u127 127),Z1182,Z1182⟩,⟨Z2200,(R Z6494 u28 28),Z2200,Z2200⟩,⟨Z3506,(R (R Z7590 u28 28) u99 99),Z3506,Z3506⟩⟩,⟨⟨Z515,Z5049,Z515,Z515⟩,⟨(R u91 Z1427 91),(R (R Z5846 u63 63) u127 127),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R (R (R Z2453 u79 79) u107 107) u127 127),Z6719,(R (R (R Z2453 u79 79) u107 107) u127 127),(R (R (R Z2453 u79 79) u107 107) u127 127)⟩,(R (R Z4036 u76 76) u117 117)⟩,⟨⟨Z779,(R (R Z5381 u63 63) u127 127),Z779,Z779⟩,⟨Z1749,(R Z6062 u28 28),Z1749,Z1749⟩,⟨(R u126 Z2815 126),(R Z6895 u74 74),(R u126 Z2815 126),(R u126 Z2815 126)⟩,(R Z4478 u107 107)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4782 u76 76),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1054,Z5658,Z1054,Z1054⟩,⟨(R u71 Z2019 71),(R Z6342 u116 116),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3321,(R (R Z7255 u28 28) u116 116),Z3321,Z3321⟩⟩,⟨⟨(R u7 Z317 7),Z4941,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1222,Z5769,Z1222,Z1222⟩,⟨Z2253,(R Z6546 u28 28),Z2253,Z2253⟩,⟨Z3632,(R Z7737 u28 28),Z3632,Z3632⟩⟩,⟨⟨Z609,Z5241,Z609,Z609⟩,⟨Z1499,(R (R (R Z5865 u63 63) u117 117) u127 127),Z1499,Z1499⟩,⟨(R u121 Z2542 121),(R Z6762 u116 116),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z4104⟩,⟨⟨(R u1 Z823 1),Z5403,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1773,(R Z6114 u74 74),Z1773,Z1773⟩,⟨(R Z2876 u127 127),(R Z6939 u99 99),(R Z2876 u127 127),(R Z2876 u127 127)⟩,(R (R Z4550 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4844 u76 76),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1105,(R (R Z5692 u63 63) u127 127),Z1105,Z1105⟩,⟨(R u104 Z2075 104),Z6400,(R u104 Z2075 104),(R u104 Z2075 104)⟩,⟨Z3375,(R Z7404 u99 99),Z3375,Z3375⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4990 u63 63) u127 127),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u121 Z1279 121),(R Z5789 u107 107),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2282,(R Z6602 u99 99),Z2282,Z2282⟩,⟨Z3729,(R (R Z7828 u99 99) u116 116),Z3729,Z3729⟩⟩,⟨⟨Z653,(R Z5299 u117 117),Z653,Z653⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z5974,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R Z2612 u116 116),(R Z6822 u99 99),(R Z2612 u116 116),(R Z2612 u116 116)⟩,Z4272⟩,⟨⟨Z899,Z5513,Z899,Z899⟩,⟨Z1838,(R Z6168 u74 74),Z1838,Z1838⟩,⟨(R u57 Z2947 57),(R Z7009 u99 99),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4600 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4668,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u84 Z998 84),Z5570,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R Z1921 u117 117),Z6248,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R (R Z7097 u28 28) u74 74),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z247,(R (R (R Z4882 u63 63) u76 76) u127 127),Z247,Z247⟩,⟨(R u7 Z1149 7),(R (R Z5731 u63 63) u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),(R Z6454 u28 28),(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,⟨Z3446,Z7508,Z3446,Z3446⟩⟩,⟨⟨(R Z436 u74 74),Z5034,(R Z436 u74 74),(R Z436 u74 74)⟩,⟨(R u91 Z1386 91),(R (R Z5822 u63 63) u127 127),(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨(R Z2346 u110 110),Z6672,(R Z2346 u110 110),(R Z2346 u110 110)⟩,(R Z4008 u76 76)⟩,⟨⟨(R u7 Z722 7),Z5367,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1713,Z6026,Z1713,Z1713⟩,⟨Z2680,(R Z6881 u116 116),Z2680,Z2680⟩,(R Z4407 u117 117)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4734 u76 76),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1024,(R Z5623 u107 107),Z1024,Z1024⟩,⟨(R Z1975 u110 110),Z6304,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R (R Z3119 u116 116) u128 128),(R (R Z7170 u74 74) u116 116),(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨Z297,(R (R (R Z4902 u63 63) u76 76) u127 127),Z297,Z297⟩,⟨Z1198,(R Z5754 u107 107),Z1198,Z1198⟩,⟨(R Z2212 u171 171),(R Z6508 u99 99),(R Z2212 u171 171),(R Z2212 u171 171)⟩,⟨Z3524,(R (R Z7595 u28 28) u116 116),Z3524,Z3524⟩⟩,⟨⟨Z547,Z5054,Z547,Z547⟩,⟨(R u84 Z1438 84),(R (R Z5851 u63 63) u127 127),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R (R (R Z2477 u46 46) u64 64) u176 176),(R Z6733 u74 74),(R (R (R Z2477 u46 46) u64 64) u176 176),(R (R (R Z2477 u46 46) u64 64) u176 176)⟩,(R Z4044 u76 76)⟩,⟨⟨Z798,(R (R Z5386 u107 107) u117 117),Z798,Z798⟩,⟨Z1754,(R Z6076 u99 99),Z1754,Z1754⟩,⟨Z2825,(R Z6900 u74 74),Z2825,Z2825⟩,Z4490⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4792 u76 76),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1073 u117 117),Z5665,(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R u104 Z2059 104),Z6354,(R u104 Z2059 104),(R u104 Z2059 104)⟩,⟨Z3325,(R Z7274 u99 99),Z3325,Z3325⟩⟩,⟨⟨(R u71 Z322 71),(R Z4948 u117 117),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u84 Z1226 84),Z5774,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2257,(R Z6560 u28 28),Z2257,Z2257⟩,⟨Z3644,(R (R Z7753 u28 28) u99 99),Z3644,Z3644⟩⟩,⟨⟨Z621,(R Z5264 u117 117),Z621,Z621⟩,⟨(R Z1577 u63 63),(R Z5869 u117 117),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨Z2560,Z6789,Z2560,Z2560⟩,Z4116⟩,⟨⟨(R u65 Z847 65),(R (R Z5407 u63 63) u127 127),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1790,(R Z6126 u74 74),Z1790,Z1790⟩,⟨(R (R (R Z2900 u54 54) u64 64) u184 184),(R Z6957 u116 116),(R (R (R Z2900 u54 54) u64 64) u184 184),(R (R (R Z2900 u54 54) u64 64) u184 184)⟩,Z4568⟩⟩,⟨⟨⟨Z163,(R (R (R Z4858 u63 63) u76 76) u127 127),Z163,Z163⟩,⟨Z1121,(R (R Z5697 u63 63) u127 127),Z1121,Z1121⟩,⟨(R u104 Z2079 104),(R Z6412 u28 28),(R u104 Z2079 104),(R u104 Z2079 104)⟩,⟨Z3385,(R Z7427 u99 99),Z3385,Z3385⟩⟩,⟨⟨(R u71 Z363 71),Z5002,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R Z5796 u107 107),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R (R Z2291 u76 76) u107 107),Z6620,(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,Z3799⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),(R (R Z5306 u63 63) u127 127),(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨Z1649,Z5982,Z1649,Z1649⟩,⟨Z2623,(R Z6840 u28 28),Z2623,Z2623⟩,Z4290⟩,⟨⟨(R u84 Z906 84),Z5525,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1859,Z6188,Z1859,Z1859⟩,⟨(R u121 Z2951 121),(R Z7049 u74 74),(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R Z4614 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4692 u63 63) u127 127),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z1004 84),(R Z5577 u117 117),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1931,Z6264,Z1931,Z1931⟩,⟨(R u57 Z3021 57),(R (R Z7128 u28 28) u74 74),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z269,(R (R (R Z4888 u63 63) u76 76) u127 127),Z269,Z269⟩,⟨(R u71 Z1165 71),Z5740,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2164,(R Z6466 u99 99),Z2164,Z2164⟩,⟨Z3471,(R Z7527 u28 28),Z3471,Z3471⟩⟩,⟨⟨Z453,Z5040,Z453,Z453⟩,⟨(R u91 Z1390 91),Z5829,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R Z2425 u63 63),Z6700,(R Z2425 u63 63),(R Z2425 u63 63)⟩,(R (R Z4016 u76 76) u107 107)⟩,⟨⟨Z768,(R Z5373 u107 107),Z768,Z768⟩,⟨Z1729,Z6044,Z1729,Z1729⟩,⟨Z2731,(R Z6887 u74 74),Z2731,Z2731⟩,(R (R Z4420 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4745 u76 76),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1034,Z5641,Z1034,Z1034⟩,⟨(R u7 Z1993 7),Z6316,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z7203,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u7 Z304 7),Z4926,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1206,(R Z5759 u107 107),Z1206,Z1206⟩,⟨Z2245,Z6524,Z2245,Z2245⟩,⟨Z3548,(R Z7641 u116 116),Z3548,Z3548⟩⟩,⟨⟨Z553,Z5202,Z553,Z553⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),Z5855,(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨(R u104 Z2489 104),(R Z6744 u74 74),(R u104 Z2489 104),(R u104 Z2489 104)⟩,Z4076⟩,⟨⟨(R (R Z805 u76 76) u79 79),Z5391,(R (R Z805 u76 76) u79 79),(R (R Z805 u76 76) u79 79)⟩,⟨Z1758,(R Z6094 u116 116),Z1758,Z1758⟩,⟨Z2848,(R Z6907 u28 28),Z2848,Z2848⟩,(R Z4498 u117 117)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4797 u76 76),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1077,(R Z5675 u107 107),Z1077,Z1077⟩,⟨(R u104 Z2067 104),(R Z6362 u28 28),(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨Z3351,(R Z7300 u99 99),Z3351,Z3351⟩⟩,⟨⟨(R u71 Z329 71),Z4968,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1235,Z5780,Z1235,Z1235⟩,⟨Z2261,Z6572,Z2261,Z2261⟩,⟨Z3651,(R (R Z7766 u28 28) u116 116),Z3651,Z3651⟩⟩,⟨⟨Z632,(R (R Z5276 u63 63) u127 127),Z632,Z632⟩,⟨Z1581,Z5954,Z1581,Z1581⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),(R Z6799 u99 99),(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩,Z4224⟩,⟨⟨Z859,(R Z5413 u117 117),Z859,Z859⟩,⟨Z1821,(R Z6134 u74 74),Z1821,Z1821⟩,⟨(R u104 Z2914 104),Z6978,(R u104 Z2914 104),(R u104 Z2914 104)⟩,Z4584⟩⟩,⟨⟨⟨(R u84 Z179 84),(R Z4862 u76 76),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R Z1127 u94 94),(R (R Z5701 u63 63) u127 127),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2083,(R Z6422 u99 99),Z2083,Z2083⟩,⟨Z3412,(R Z7447 u28 28),Z3412,Z3412⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),(R (R Z5011 u63 63) u127 127),(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨(R Z1336 u94 94),(R (R (R Z5801 u63 63) u107 107) u127 127),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2295,(R Z6632 u99 99),Z2295,Z2295⟩,Z3824⟩,⟨⟨(R (R Z700 u74 74) u110 110),(R (R Z5312 u63 63) u127 127),(R (R Z700 u74 74) u110 110),(R (R Z700 u74 74) u110 110)⟩,⟨(R Z1657 u128 128),(R Z5992 u28 28),(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R (R Z2662 u99 99) u116 116),(R (R Z6846 u28 28) u116 116),(R (R Z2662 u99 99) u116 116),(R (R Z2662 u99 99) u116 116)⟩,(R Z4300 u117 117)⟩,⟨⟨Z917,Z5543,Z917,Z917⟩,⟨Z1876,Z6200,Z1876,Z1876⟩,⟨(R u121 Z2955 121),(R Z7064 u74 74),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R (R (R Z4620 u63 63) u107 107) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4716 u117 117),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z1013 84),Z5584,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166),Z6280,(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166)⟩,⟨(R u121 (R u91 Z3059 91) 121),(R (R Z7134 u28 28) u74 74),(R u121 (R u91 Z3059 91) 121),(R u121 (R u91 Z3059 91) 121)⟩⟩,⟨⟨Z287,(R (R (R Z4893 u63 63) u76 76) u127 127),Z287,Z287⟩,⟨(R u71 Z1172 71),Z5744,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R Z2188 u74 74) u110 110),Z6484,(R (R Z2188 u74 74) u110 110),(R (R Z2188 u74 74) u110 110)⟩,⟨Z3500,(R Z7578 u28 28),Z3500,Z3500⟩⟩,⟨⟨Z461,Z5045,Z461,Z461⟩,⟨(R u91 Z1421 91),(R (R Z5836 u63 63) u127 127),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R (R Z2449 u79 79) u107 107),(R Z6710 u116 116),(R (R Z2449 u79 79) u107 107),(R (R Z2449 u79 79) u107 107)⟩,(R Z4026 u76 76)⟩,⟨⟨Z774,Z5377,Z774,Z774⟩,⟨Z1741,Z6054,Z1741,Z1741⟩,⟨(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R Z6891 u28 28) u74 74),(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z2744 u54 54) u61 61) u181 181)⟩,(R (R Z4466 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z4750 u63 63) u76 76) u127 127),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1046,(R (R (R Z5649 u63 63) u117 117) u127 127),Z1046,Z1046⟩,⟨(R u104 (R u71 Z2007 71) 104),(R Z6324 u99 99),(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128),Z7223,(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128)⟩⟩,⟨⟨(R u7 Z312 7),Z4932,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1217,(R Z5764 u117 117),Z1217,Z1217⟩,⟨Z2249,(R Z6536 u28 28),Z2249,Z2249⟩,⟨Z3609,(R Z7691 u28 28),Z3609,Z3609⟩⟩,⟨⟨Z561,Z5227,Z561,Z561⟩,⟨(R Z1495 u94 94),Z5860,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u57 Z2512 57),Z6756,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z4092⟩,⟨⟨(R (R Z809 u76 76) u79 79),Z5397,(R (R Z809 u76 76) u79 79),(R (R Z809 u76 76) u79 79)⟩,⟨Z1762,(R Z6104 u74 74),Z1762,Z1762⟩,⟨(R (R Z2872 u117 117) u127 127),(R Z6925 u99 99),(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩,Z4514⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R Z4837 u63 63) u76 76) u127 127),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),Z5680,(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨(R u104 Z2071 104),(R Z6374 u99 99),(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨Z3357,(R Z7343 u28 28),Z3357,Z3357⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4978 u63 63) u127 127),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u121 Z1268 121),(R (R (R Z5785 u63 63) u117 117) u127 127),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2266,Z6592,Z2266,Z2266⟩,⟨Z3668,(R (R Z7801 u99 99) u116 116),Z3668,Z3668⟩⟩,⟨⟨(R Z647 u79 79),Z5286,(R Z647 u79 79),(R Z647 u79 79)⟩,⟨Z1606,Z5962,Z1606,Z1606⟩,⟨(R Z2607 u116 116),(R Z6811 u99 99),(R Z2607 u116 116),(R Z2607 u116 116)⟩,(R (R Z4249 u63 63) u127 127)⟩,⟨⟨(R Z885 u20 20),(R (R Z5417 u63 63) u127 127),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1828,(R Z6148 u74 74),Z1828,Z1828⟩,⟨(R u57 Z2940 57),(R Z6990 u116 116),(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R Z4590 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R Z4867 u63 63) u76 76) u127 127),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1135 7),(R (R Z5706 u63 63) u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2115 121),Z6436,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3424,(R Z7454 u99 99),Z3424,Z3424⟩⟩,⟨⟨Z387,Z5019,Z387,Z387⟩,⟨(R u91 Z1372 91),(R (R (R Z5806 u63 63) u107 107) u127 127),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R Z6646 u99 99) u116 116),(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,Z3868⟩,⟨⟨(R (R (R Z704 u74 74) u94 94) u110 110),Z5350,(R (R (R Z704 u74 74) u94 94) u110 110),(R (R (R Z704 u74 74) u94 94) u110 110)⟩,⟨(R u1 Z1666 1),(R Z6002 u99 99),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2667,Z6860,Z2667,Z2667⟩,(R (R Z4312 u63 63) u127 127)⟩,⟨⟨(R (R Z942 u20 20) u27 27),(R Z5552 u107 107),(R (R Z942 u20 20) u27 27),(R (R Z942 u20 20) u27 27)⟩,⟨Z1894,Z6218,Z1894,Z1894⟩,⟨(R u121 Z2959 121),(R (R Z7075 u74 74) u99 99),(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R Z4636 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4652,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u91 (R u84 Z952 84) 91),(R (R Z5565 u63 63) u127 127),(R u91 (R u84 Z952 84) 91),(R u91 (R u84 Z952 84) 91)⟩,⟨Z1908,Z6236,Z1908,Z1908⟩,⟨(R u121 Z2964 121),(R Z7083 u74 74),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4874 u76 76) u107 107),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1145 7),(R (R Z5716 u63 63) u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2131 u107 107),Z6448,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3441,Z7475,Z3441,Z3441⟩⟩,⟨⟨(R u65 Z427 65),(R Z5027 u107 107),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u91 Z1379 91),(R Z5814 u107 107),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R Z2342 u110 110),Z6664,(R Z2342 u110 110),(R Z2342 u110 110)⟩,(R Z4002 u76 76)⟩,⟨⟨(R u7 Z716 7),(R (R Z5362 u63 63) u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1704 65),Z6020,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2674,(R (R Z6867 u99 99) u116 116),Z2674,Z2674⟩,Z4392⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4730 u63 63) u127 127),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R u84 Z1021 84) u116 116),Z5609,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R u104 Z1962 104),Z6296,(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),(R (R Z7155 u74 74) u99 99),(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z294,(R (R Z4899 u76 76) u117 117),Z294,Z294⟩,⟨Z1184,Z5750,Z1184,Z1184⟩,⟨Z2202,(R Z6496 u28 28),Z2202,Z2202⟩,⟨Z3517,(R Z7591 u28 28),Z3517,Z3517⟩⟩,⟨⟨(R Z517 u27 27),(R (R Z5050 u63 63) u127 127),(R Z517 u27 27),(R Z517 u27 27)⟩,⟨(R u91 (R u84 Z1429 84) 91),(R Z5848 u117 117),(R u91 (R u84 Z1429 84) 91),(R u91 (R u84 Z1429 84) 91)⟩,⟨Z2454,Z6720,Z2454,Z2454⟩,(R Z4038 u76 76)⟩,⟨⟨Z780,(R Z5382 u107 107),Z780,Z780⟩,⟨Z1750,(R Z6064 u28 28),Z1750,Z1750⟩,⟨(R u126 Z2816 126),(R Z6897 u74 74),(R u126 Z2816 126),(R u126 Z2816 126)⟩,(R Z4480 u107 107)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z4783 u63 63) u76 76) u127 127),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1060,(R (R Z5662 u63 63) u127 127),Z1060,Z1060⟩,⟨(R u71 Z2023 71),(R Z6344 u116 116),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3322,(R Z7265 u99 99),Z3322,Z3322⟩⟩,⟨⟨(R u71 Z318 71),Z4945,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1223,Z5771,Z1223,Z1223⟩,⟨Z2254,(R Z6548 u28 28),Z2254,Z2254⟩,⟨Z3635,(R Z7744 u28 28),Z3635,Z3635⟩⟩,⟨⟨Z615,Z5245,Z615,Z615⟩,⟨Z1553,Z5866,Z1553,Z1553⟩,⟨(R u121 Z2547 121),(R Z6783 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,(R Z4108 u117 117)⟩,⟨⟨(R u65 Z840 65),(R Z5404 u117 117),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1787,(R Z6118 u74 74),Z1787,Z1787⟩,⟨(R (R Z2877 u117 117) u127 127),Z6940,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,(R Z4556 u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4847 u76 76),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1108,Z5693,Z1108,Z1108⟩,⟨(R u104 Z2076 104),Z6404,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨Z3376,(R Z7413 u28 28),Z3376,Z3376⟩⟩,⟨⟨(R u7 Z342 7),Z4994,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u121 Z1280 121),(R Z5793 u107 107),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2285,(R Z6604 u99 99),Z2285,Z2285⟩,Z3752⟩,⟨⟨Z654,Z5301,Z654,Z654⟩,⟨Z1637,Z5976,Z1637,Z1637⟩,⟨Z2613,(R Z6827 u116 116),Z2613,Z2613⟩,Z4276⟩,⟨⟨(R u84 Z902 84),(R Z5517 u117 117),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R (R Z1840 u40 40) u164 164),Z6172,(R (R Z1840 u40 40) u164 164),(R (R Z1840 u40 40) u164 164)⟩,⟨(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R Z7020 u99 99) u116 116),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩,(R Z4602 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4682,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u84 Z999 84),(R (R Z5571 u63 63) u127 127),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R Z1922 u117 117),Z6252,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z7107 u74 74),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z265,(R Z4883 u76 76),Z265,Z265⟩,⟨(R u71 Z1158 71),(R (R Z5737 u63 63) u127 127),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),(R Z6456 u28 28),(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,⟨Z3447,(R Z7510 u116 116),Z3447,Z3447⟩⟩,⟨⟨Z443,(R (R Z5035 u63 63) u127 127),Z443,Z443⟩,⟨(R u91 Z1387 91),Z5826,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2401,Z6690,Z2401,Z2401⟩,(R Z4010 u76 76)⟩,⟨⟨(R u7 Z723 7),(R Z5369 u117 117),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1723,Z6028,Z1723,Z1723⟩,⟨Z2683,(R Z6884 u74 74),Z2683,Z2683⟩,(R Z4408 u117 117)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4735 u76 76),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1025,(R (R (R Z5624 u63 63) u107 107) u127 127),Z1025,Z1025⟩,⟨Z1977,Z6308,Z1977,Z1977⟩,⟨(R Z3120 u128 128),(R Z7192 u28 28),(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨Z298,(R (R (R Z4903 u63 63) u76 76) u127 127),Z298,Z298⟩,⟨Z1202,(R Z5755 u107 107),Z1202,Z1202⟩,⟨Z2242,Z6512,Z2242,Z2242⟩,⟨Z3545,(R Z7596 u28 28),Z3545,Z3545⟩⟩,⟨⟨Z548,(R (R Z5056 u63 63) u127 127),Z548,Z548⟩,⟨Z1447,(R (R Z5852 u63 63) u127 127),Z1447,Z1447⟩,⟨(R (R (R (R Z2480 u40 40) u46 46) u64 64) u176 176),(R (R Z6738 u28 28) u74 74),(R (R (R (R Z2480 u40 40) u46 46) u64 64) u176 176),(R (R (R (R Z2480 u40 40) u46 46) u64 64) u176 176)⟩,(R (R (R Z4046 u63 63) u76 76) u127 127)⟩,⟨⟨Z799,(R Z5387 u107 107),Z799,Z799⟩,⟨Z1755,Z6080,Z1755,Z1755⟩,⟨Z2826,Z6903,Z2826,Z2826⟩,Z4492⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4793 u76 76),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1074 u117 117),Z5670,(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R u104 Z2061 104),Z6356,(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨Z3326,(R Z7275 u99 99),Z3326,Z3326⟩⟩,⟨⟨(R u71 Z325 71),Z4949,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u84 Z1227 84),Z5776,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2258,(R (R Z6562 u28 28) u116 116),Z2258,Z2258⟩,⟨Z3645,(R Z7763 u28 28),Z3645,Z3645⟩⟩,⟨⟨Z623,(R (R Z5267 u63 63) u127 127),Z623,Z623⟩,⟨(R (R Z1578 u27 27) u63 63),(R (R (R Z5870 u63 63) u117 117) u127 127),(R (R Z1578 u27 27) u63 63),(R (R Z1578 u27 27) u63 63)⟩,⟨Z2576,(R Z6791 u116 116),Z2576,Z2576⟩,Z4192⟩,⟨⟨(R u65 Z849 65),Z5409,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1791,(R Z6128 u74 74),Z1791,Z1791⟩,⟨(R (R (R (R Z2902 u40 40) u54 54) u64 64) u184 184),(R Z6961 u28 28),(R (R (R (R Z2902 u40 40) u54 54) u64 64) u184 184),(R (R (R (R Z2902 u40 40) u54 54) u64 64) u184 184)⟩,(R Z4576 u117 117)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z4859 u76 76) u107 107),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R Z1123 u94 94),(R Z5698 u117 117),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u104 Z2080 104),Z6416,(R u104 Z2080 104),(R u104 Z2080 104)⟩,⟨Z3386,(R Z7437 u99 99),Z3386,Z3386⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),Z5006,(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R Z5798 u107 107) u117 117),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R (R Z2292 u76 76) u107 107),(R Z6622 u116 116),(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,Z3800⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z5309 u63 63) u117 117) u127 127),(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨(R (R Z1654 u94 94) u128 128),Z5984,(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨Z2632,(R (R Z6841 u28 28) u99 99),Z2632,Z2632⟩,Z4292⟩,⟨⟨Z909,Z5530,Z909,Z909⟩,⟨(R u104 Z1862 104),Z6192,(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨(R u121 Z2952 121),(R Z7056 u74 74),(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R Z4616 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4695 u117 117),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z1007 84),Z5578,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166),(R Z6266 u99 99),(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166)⟩,⟨(R u57 Z3032 57),(R (R (R Z7130 u28 28) u74 74) u99 99),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z270,(R Z4889 u76 76),Z270,Z270⟩,⟨(R u71 Z1167 71),Z5741,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2183 u110 110),(R Z6468 u99 99),(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨Z3472,(R (R Z7529 u28 28) u116 116),Z3472,Z3472⟩⟩,⟨⟨Z454,(R (R Z5041 u63 63) u127 127),Z454,Z454⟩,⟨(R u91 Z1391 91),(R (R Z5831 u63 63) u127 127),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R Z2426 u63 63),(R Z6702 u116 116),(R Z2426 u63 63),(R Z2426 u63 63)⟩,(R Z4020 u76 76)⟩,⟨⟨Z770,Z5374,Z770,Z770⟩,⟨Z1734,Z6046,Z1734,Z1734⟩,⟨Z2735,(R Z6888 u74 74),Z2735,Z2735⟩,Z4437⟩⟩,⟨⟨⟨Z35,(R Z4746 u76 76),Z35,Z35⟩,⟨Z1038,(R Z5643 u117 117),Z1038,Z1038⟩,⟨(R u7 Z1995 7),Z6318,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z7204,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u7 Z305 7),Z4927,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R Z1207 u20 20),(R (R (R Z5760 u63 63) u107 107) u127 127),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2246,(R Z6526 u116 116),Z2246,Z2246⟩,⟨Z3550,(R Z7648 u28 28),Z3550,Z3550⟩⟩,⟨⟨Z555,(R Z5204 u117 117),Z555,Z555⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R Z5856 u63 63) u127 127),(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨(R u104 Z2498 104),(R Z6745 u74 74),(R u104 Z2498 104),(R u104 Z2498 104)⟩,Z4080⟩,⟨⟨(R (R Z806 u76 76) u79 79),(R Z5393 u117 117),(R (R Z806 u76 76) u79 79),(R (R Z806 u76 76) u79 79)⟩,⟨Z1759,(R Z6096 u116 116),Z1759,Z1759⟩,⟨(R Z2850 u63 63),(R Z6910 u99 99),(R Z2850 u63 63),(R Z2850 u63 63)⟩,Z4502⟩⟩,⟨⟨⟨(R Z87 u74 74),(R (R (R Z4798 u63 63) u76 76) u127 127),(R Z87 u74 74),(R Z87 u74 74)⟩,⟨Z1079,(R (R Z5676 u107 107) u117 117),Z1079,Z1079⟩,⟨(R u104 Z2068 104),(R Z6364 u28 28),(R u104 Z2068 104),(R u104 Z2068 104)⟩,⟨Z3352,Z7301,Z3352,Z3352⟩⟩,⟨⟨(R u71 Z332 71),Z4971,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u57 Z1242 57),Z5781,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2262,(R Z6576 u99 99),Z2262,Z2262⟩,⟨Z3661,(R Z7767 u28 28),Z3661,Z3661⟩⟩,⟨⟨Z635,(R Z5280 u107 107),Z635,Z635⟩,⟨(R u91 Z1584 91),Z5956,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R (R (R Z2586 u54 54) u58 58) u178 178),(R Z6804 u116 116),(R (R (R Z2586 u54 54) u58 58) u178 178),(R (R (R Z2586 u54 54) u58 58) u178 178)⟩,Z4228⟩,⟨⟨Z864,(R (R (R Z5414 u63 63) u117 117) u127 127),Z864,Z864⟩,⟨Z1822,(R Z6136 u74 74),Z1822,Z1822⟩,⟨(R u104 Z2920 104),(R Z6980 u116 116),(R u104 Z2920 104),(R u104 Z2920 104)⟩,(R (R Z4585 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u84 Z183 84),(R Z4863 u76 76),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R Z1128 u94 94),(R Z5703 u117 117),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u57 Z2086 57),(R Z6424 u99 99),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3413,(R Z7449 u28 28),Z3413,Z3413⟩⟩,⟨⟨(R u71 Z368 71),Z5015,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R Z1337 u74 74) u94 94),(R Z5802 u107 107),(R (R Z1337 u74 74) u94 94),(R (R Z1337 u74 74) u94 94)⟩,⟨Z2310,(R Z6638 u99 99),Z2310,Z2310⟩,Z3825⟩,⟨⟨(R (R (R Z701 u74 74) u94 94) u110 110),Z5334,(R (R (R Z701 u74 74) u94 94) u110 110),(R (R (R Z701 u74 74) u94 94) u110 110)⟩,⟨(R (R Z1658 u94 94) u128 128),Z5996,(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨(R (R Z2663 u99 99) u116 116),(R Z6847 u28 28),(R (R Z2663 u99 99) u116 116),(R (R Z2663 u99 99) u116 116)⟩,Z4302⟩,⟨⟨(R (R Z938 u20 20) u27 27),Z5544,(R (R Z938 u20 20) u27 27),(R (R Z938 u20 20) u27 27)⟩,⟨Z1879,(R Z6206 u99 99),Z1879,Z1879⟩,⟨(R u121 Z2956 121),(R Z7067 u74 74),(R u121 Z2956 121),(R u121 Z2956 121)⟩,Z4624⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z4718 u63 63) u117 117) u127 127),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z1017 84),(R (R Z5585 u63 63) u127 127),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u104 Z1951 104),Z6284,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨Z3071,(R (R (R Z7135 u28 28) u74 74) u116 116),Z3071,Z3071⟩⟩,⟨⟨Z288,(R Z4895 u76 76),Z288,Z288⟩,⟨(R u71 Z1174 71),Z5745,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2194,(R Z6486 u116 116),Z2194,Z2194⟩,⟨Z3501,Z7587,Z3501,Z3501⟩⟩,⟨⟨Z462,(R (R Z5046 u63 63) u127 127),Z462,Z462⟩,⟨(R u91 (R u84 Z1422 84) 91),(R (R Z5837 u63 63) u127 127),(R u91 (R u84 Z1422 84) 91),(R u91 (R u84 Z1422 84) 91)⟩,⟨(R (R (R Z2450 u79 79) u107 107) u127 127),(R Z6712 u116 116),(R (R (R Z2450 u79 79) u107 107) u127 127),(R (R (R Z2450 u79 79) u107 107) u127 127)⟩,(R Z4028 u76 76)⟩,⟨⟨Z775,(R Z5378 u117 117),Z775,Z775⟩,⟨Z1743,Z6056,Z1743,Z1743⟩,⟨(R u126 Z2809 126),(R Z6892 u74 74),(R u126 Z2809 126),(R u126 Z2809 126)⟩,Z4470⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4768 u76 76),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1047,Z5650,Z1047,Z1047⟩,⟨(R u104 (R u71 Z2012 71) 104),Z6328,(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨Z3318,Z7224,Z3318,Z3318⟩⟩,⟨⟨(R u7 Z314 7),(R Z4933 u117 117),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u84 Z1219 84),Z5765,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2250,(R Z6538 u28 28),Z2250,Z2250⟩,⟨Z3610,(R Z7693 u28 28),Z3610,Z3610⟩⟩,⟨⟨Z564,Z5230,Z564,Z564⟩,⟨(R Z1496 u94 94),(R (R Z5861 u63 63) u127 127),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u57 Z2518 57),(R Z6757 u99 99),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z4096⟩,⟨⟨Z811,(R Z5399 u117 117),Z811,Z811⟩,⟨Z1763,(R Z6108 u74 74),Z1763,Z1763⟩,⟨(R (R Z2873 u117 117) u127 127),Z6926,(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩,Z4528⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4839 u76 76),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),Z5684,(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨(R u104 Z2072 104),Z6392,(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨Z3359,(R Z7358 u28 28),Z3359,Z3359⟩⟩,⟨⟨(R u7 Z336 7),Z4979,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z5786,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2268,(R Z6594 u116 116),Z2268,Z2268⟩,⟨Z3670,(R Z7813 u116 116),Z3670,Z3670⟩⟩,⟨⟨(R Z649 u79 79),(R (R Z5291 u63 63) u127 127),(R Z649 u79 79),(R Z649 u79 79)⟩,⟨Z1614,Z5964,Z1614,Z1614⟩,⟨(R Z2608 u116 116),Z6814,(R Z2608 u116 116),(R Z2608 u116 116)⟩,(R (R Z4252 u63 63) u127 127)⟩,⟨⟨(R u84 Z891 84),Z5509,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1832,(R Z6154 u74 74),Z1832,Z1832⟩,⟨(R u57 Z2941 57),(R Z6997 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R Z4594 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4869 u76 76) u107 107),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1137 7),(R (R Z5707 u63 63) u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 Z2117 121),Z6440,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3425,(R Z7461 u99 99),Z3425,Z3425⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z5020 u63 63) u127 127),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u91 Z1373 91),(R Z5809 u107 107),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R Z6648 u99 99) u116 116),(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,(R Z3974 u76 76)⟩,⟨⟨(R u7 Z707 7),(R (R Z5351 u63 63) u127 127),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u1 Z1672 1),(R Z6004 u99 99),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2668,(R Z6861 u116 116),Z2668,Z2668⟩,Z4369⟩,⟨⟨(R Z943 u27 27),(R Z5557 u107 107),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨Z1895,Z6224,Z1895,Z1895⟩,⟨(R u121 Z2960 121),(R Z7076 u74 74),(R u121 Z2960 121),(R u121 Z2960 121)⟩,Z4640⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29911 ok29911)
