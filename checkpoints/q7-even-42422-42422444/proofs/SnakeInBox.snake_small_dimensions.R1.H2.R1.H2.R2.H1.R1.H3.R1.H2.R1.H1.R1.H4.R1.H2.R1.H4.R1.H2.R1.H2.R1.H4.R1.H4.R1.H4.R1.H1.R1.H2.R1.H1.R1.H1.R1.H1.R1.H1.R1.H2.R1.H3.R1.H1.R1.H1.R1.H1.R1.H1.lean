import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s13283 : Store4 := (node (node (node (node (node (lf 155653) (lf 117111747289221) (lf 3391851) (lf 1130525563401519142)) (node (lf 117110136348821) (lf 14430150867) (lf 123157382692916) (lf 8191246156226359771144)) (node (lf 99517413531813) (lf 1585320401457315920) (lf 6641602578033813061672) (lf 882798990822244394)) (node (lf 3959873587) (lf 2056379) (lf 7896161326730020814902) (lf 3959873587))) (node (node (lf 2483134469) (lf 4765294601) (lf 3449251) (lf 138004682801220)) (node (lf 1270046982769180699) (lf 9003002018649834291348) (lf 117661435084876) (lf 675616915288408076)) (node (lf 2751782949) (lf 16108036264) (lf 8855446054063609479208) (lf 1044953873959813188)) (node (lf 134152566751380) (lf 3244301) (lf 136353804124246) (lf 134152566751380))) (node (node (lf 11275411588) (lf 1679437) (lf 92369446043676) (lf 6124949611188743929864)) (node (lf 4228112411) (lf 6510288983) (lf 2031736) (lf 7969741119849947774998)) (node (lf 837765199746654370) (lf 24696987728) (lf 116559775957036) (lf 837765199746654370)) (node (lf 8120623145) (lf 3522861) (lf 138004279656456) (lf 8120623145))) (node (node (lf 1543675923) (lf 5302214727) (lf 98967589650476) (lf 7305658325498614562824)) (node (lf 2886000675) (lf 15101305037) (lf 9150359765465805717532) (lf 130857454223386)) (node (lf 3154468903) (lf 1859795) (lf 112162266251316) (lf 3154468903)) (node (lf 4228341807) (lf 3211615) (lf 1130525562327777302) (lf 4228341807)))) (node (node (node (lf 548883) (lf 116561454579844) (lf 3375473) (lf 1130512369530224682)) (node (lf 954862087519248530) (lf 1744981) (lf 112162400469046) (lf 999873890375827464)) (node (lf 774711505958748292) (lf 15101305049) (lf 8264916056523206393896) (lf 130857454354474)) (node (lf 12148170899) (lf 1941725) (lf 7822338323837052616762) (lf 12148170899))) (node (node (lf 13221568645) (lf 5973352517) (lf 3375485) (lf 138004682817606)) (node (lf 837756402579759250) (lf 119311441748167) (lf 136353133035596) (lf 882782498147827724)) (node (lf 11342766245) (lf 2965578) (lf 7896017206044386557996) (lf 127556637032518)) (node (lf 4228309031) (lf 3195157) (lf 1130480481410842632) (lf 4228309031))) (node (node (lf 112160656171140) (lf 44535388872717) (lf 117658213859356) (lf 630578719991365640)) (node (lf 6375858207) (lf 66526963769429) (lf 6346436651858344083484) (lf 999881586957074454)) (node (lf 102266259726498) (lf 16175194345) (lf 123156845821996) (lf 102266259726498)) (node (lf 171531867422760) (lf 3359035) (lf 137998105034764) (lf 171531867422760))) (node (node (lf 10134659219) (lf 14966972619) (lf 116559775957036) (lf 1044928581165465608)) (node (lf 15235063971) (lf 14832738461) (lf 8855247889082935050268) (lf 891802891542118436)) (node (lf 1433767) (lf 2040053) (lf 116560312827956) (lf 1433767)) (node (lf 13624713411) (lf 3514795) (lf 1130511268944838682) (lf 13624713411)))) (node (node (node (lf 1335443) (lf 118211393151171) (lf 3482023) (lf 138004682588202)) (node (lf 1252047977422446610) (lf 121510599237829) (lf 123157516910646) (lf 7231790286609372577804)) (node (lf 3691323431) (lf 2916388) (lf 7896017203845363302440) (lf 891820483728162884)) (node (lf 1482805) (lf 3318163) (lf 117660227125306) (lf 1482805))) (node (node (lf 11074183301) (lf 1477229061658427460) (lf 3473789) (lf 138003608223824)) (node (lf 1286173) (lf 9076798002144061571270) (lf 131955623329876) (lf 7231862348601457147924)) (node (lf 15637749925) (lf 15906480301) (lf 9150395803058917769260) (lf 15637749925)) (node (lf 100617260679318) (lf 3277079) (lf 1130494775062216712) (lf 100617260679318))) (node (node (lf 1433759) (lf 1062962225558880396) (lf 100066832859176) (lf 693629114774667272)) (node (lf 10671579287) (lf 136903762043093) (lf 7527028272577902870556) (lf 1044942875756363798)) (node (lf 1351112876580225060) (lf 2023669) (lf 7527091336166825705524) (lf 1351112876580225060)) (node (lf 137451504287898) (lf 3408201) (lf 138004682342412) (lf 137451504287898))) (node (node (lf 10403111059) (lf 16040845519) (lf 131952938975276) (lf 7305793433487435923464)) (node (lf 12013887651) (lf 12913153249393488019486) (lf 7896026204447548293148) (lf 972868784883220518)) (node (lf 1433769) (lf 16712130743) (lf 8855401024664405458996) (lf 1433769)) (node (lf 14161600707) (lf 3457381) (lf 138004279803930) (lf 14161600707)))) (node (node (node (lf 1089541) (lf 14362984647) (lf 3252619) (lf 138003608223806)) (node (lf 117659959222418) (lf 9003002018649834406084) (lf 1523770) (lf 1044916486805815308)) (node (lf 100066833784994) (lf 2932774) (lf 7527091329569755938856) (lf 972885277557784644)) (node (lf 3557072917) (lf 3178761) (lf 9150593979034708475980) (lf 3557072917))) (node (node (lf 11275411588) (lf 113813212455107) (lf 3408255) (lf 138004683014238)) (node (lf 14832345237) (lf 9076798002144061472918) (lf 131955757547606) (lf 7969876226739257507860)) (node (lf 1400875) (lf 131957436039342) (lf 8264979109117012951084) (lf 1400875)) (node (lf 135252212498582) (lf 3227943) (lf 1130512367248523272) (lf 135252212498582))) (node (node (lf 1140957193) (lf 1695823) (lf 1376296) (lf 738665111048454152)) (node (lf 1843357) (lf 136354006221012) (lf 6715389547731715719196) (lf 999883785980330010)) (node (lf 11611185293) (lf 2023635) (lf 7822257255745224917044) (lf 11611185293)) (node (lf 4094074925) (lf 3490125) (lf 1130496975025029142) (lf 4094074925))) (node (node (lf 99516339626131) (lf 62128917192781) (lf 112162266251316) (lf 8191237149027105013768)) (node (lf 3557105701) (lf 123160269340830) (lf 8855274910680699322396) (lf 891803991053746214)) (node (lf 1974445) (lf 136905775456473) (lf 102266795671606) (lf 1974445)) (node (lf 5704884293) (lf 3408231) (lf 1130496976098770982) (lf 5704884293))))) (node (node (node (node (lf 286725) (lf 116561924366530) (lf 3441003) (lf 138004682555430)) (node (lf 117110136283269) (lf 14295916739) (lf 131953475846196) (lf 1044943974328483848)) (node (lf 99517145063557) (lf 193520556818520) (lf 6715389554328785485864) (lf 891806190077001770)) (node (lf 12282405043) (lf 3113020) (lf 117659958689846) (lf 12282405043))) (node (node (lf 9463472261) (lf 5973352519) (lf 3473785) (lf 1130514570432561222)) (node (lf 1270046982769172498) (lf 1761367) (lf 1671244) (lf 1044925282898968588)) (node (lf 22542605918217) (lf 16644907176) (lf 6715425585324827770924) (lf 130857454567492)) (node (lf 1098977826827436180) (lf 3162383) (lf 131956428636256) (lf 1098977826827436180))) (node (node (lf 42334217805837) (lf 44535388921925) (lf 94568469331996) (lf 630578718783406088)) (node (lf 6375596059) (lf 66526963769431) (lf 131956428636256) (lf 1071947980845924374)) (node (lf 95669055742114) (lf 3014769) (lf 8265096202707324796972) (lf 95669055742114)) (node (lf 8120606761) (lf 3522869) (lf 138004682309640) (lf 8120606761))) (node (node (lf 1812127763) (lf 6375989323) (lf 100067101294636) (lf 747672310303211528)) (node (lf 11208532131) (lf 15101304989) (lf 6862999529118679597084) (lf 1044926384021225508)) (node (lf 4228243499) (lf 1859763) (lf 8265060178308352278580) (lf 4228243499)) (node (lf 11732412989545260630046) (lf 3318163) (lf 138004682424342) (lf 11732412989545260630046)))) (node (node (node (lf 1204357) (lf 116561924366468) (lf 3408241) (lf 1130514568553513002)) (node (lf 954862087519248516) (lf 1531272257522516036) (lf 116560447045686) (lf 127552476282888)) (node (lf 810740302977712260) (lf 123709958095064) (lf 6715425583125804515368) (lf 127556502716478)) (node (lf 12550856883) (lf 137455329968348) (lf 112162668904506) (lf 12550856883))) (node (node (lf 10000375941) (lf 5436383241) (lf 3391869) (lf 138002265931850)) (node (lf 102265185861787) (lf 135804250415303) (lf 117661971955796) (lf 1044942875085275148)) (node (lf 11342766217) (lf 2965546) (lf 98967589650476) (lf 1044953874094030918)) (node (lf 4228309015) (lf 3162391) (lf 1130485978969063432) (lf 4228309015))) (node (node (lf 112161729912964) (lf 1495239061920055308) (lf 123155772080156) (lf 6051198663690790535176)) (node (lf 1302683) (lf 8120901717) (lf 6641584557038233780252) (lf 130851950542870)) (node (lf 1417261) (lf 16175177961) (lf 131952938975276) (lf 1417261)) (node (lf 34638576050203) (lf 3244351) (lf 1130512367516958732) (lf 34638576050203))) (node (node (lf 10403094675) (lf 16040714443) (lf 117659287601196) (lf 1071950178929688584)) (node (lf 11476983971) (lf 1008927826794610844) (lf 9150395794262824747036) (lf 7969885242734605287460)) (node (lf 1958063) (lf 2007253) (lf 8265096207105371308084) (lf 1958063)) (node (lf 14161584323) (lf 3375461) (lf 1130512368456482842) (lf 14161584323)))) (node (node (node (lf 1597587) (lf 117661570228418) (lf 3506545) (lf 138001997414462)) (node (lf 10256777044239291965458) (lf 121510599237781) (lf 131953610063926) (lf 7305577262904345001996)) (node (lf 10846928735012546469922) (lf 23891312676) (lf 98967321215016) (lf 7969885260326791331908)) (node (lf 3557187605) (lf 3416479) (lf 131953878499386) (lf 3557187605))) (node (node (lf 13221666949) (lf 1477229060987322376) (lf 3506557) (lf 16846225488)) (node (lf 10537361557) (lf 8191327264458147414166) (lf 136353669906516) (lf 7969732111551181389844)) (node (lf 128104447385737) (lf 131957301805228) (lf 7896026213243641315372) (lf 128104447385737)) (node (lf 135252212596902) (lf 3293463) (lf 1130496974085505032) (lf 135252212596902))) (node (node (lf 1695903) (lf 1062970472097464460) (lf 112161460944936) (lf 1044919785072312328)) (node (lf 14966579351) (lf 136904298930391) (lf 8264898035527627112476) (lf 909809593470238742)) (node (lf 11611234469) (lf 2056437) (lf 7822239241346715402292) (lf 11611234469)) (node (lf 4094124085) (lf 3457353) (lf 137998641905684) (lf 4094124085))) (node (node (lf 1220629) (lf 1071978770998051014) (lf 136350985551916) (lf 7453367386077380771848)) (node (lf 15235113123) (lf 123710025162959) (lf 8264961085922410414108) (lf 7305793449980110340134)) (node (lf 1974447) (lf 16577650871) (lf 131953475846196) (lf 1974447)) (node (lf 15235342531) (lf 3506533) (lf 138004682457114) (lf 15235342531)))) (node (node (node (lf 872488965) (lf 117661570228418) (lf 3375481) (lf 16846225470)) (node (lf 117659959279767) (lf 9003002018649834406036) (lf 123157785346106) (lf 1071938084570038284)) (node (lf 100067236446375) (lf 24025546790) (lf 7822338313941447966760) (lf 999906875724660804)) (node (lf 11363464594523139899412) (lf 3260681) (lf 9150666036628746534988) (lf 11363464594523139899412))) (node (node (lf 1122436) (lf 13826097355) (lf 3441023) (lf 16846274792)) (node (lf 990878240020267148) (lf 9076798001593970114710) (lf 136353804124246) (lf 909808493958610964)) (node (lf 3154485291) (lf 131957436039342) (lf 8855274919476792344620) (lf 3154485291)) (node (lf 1107986125593821334) (lf 3260711) (lf 1130514566271811592) (lf 1107986125593821334))) (node (node (lf 5435957261) (lf 5436465227) (lf 123156577386536) (lf 7969732104954111623176)) (node (lf 15033680028) (lf 136354476007638) (lf 6862963500321660567580) (lf 1044942876024799258)) (node (lf 15906218149) (lf 2023603) (lf 102266661453876) (lf 15906218149)) (node (lf 4094074909) (lf 3473749) (lf 137998776123414) (lf 4094074909))) (node (node (lf 117110136283283) (lf 7584096337) (lf 116560312827956) (lf 1044942874816839688)) (node (lf 3557138469) (lf 123160269275294) (lf 8855355975473992138780) (lf 127554489548838)) (node (lf 1974441) (lf 136905708437736) (lf 7822338321638029361206) (lf 1974441)) (node (lf 630853) (lf 3424615) (lf 137999849865254) (lf 630853))))) (node (node (node (node (lf 548869) (lf 954875284410613892) (lf 3457387) (lf 138000118300714)) (node (lf 810733704834072708) (lf 14295916691) (lf 136351522422836) (lf 909801896888844296)) (node (lf 99517413499013) (lf 193520556818512) (lf 6862963506918730334248) (lf 127554757984298)) (node (lf 12550840499) (lf 2056429) (lf 123157516910646) (lf 12550840499))) (node (node (lf 10000343173) (lf 5436399625) (lf 3187075) (lf 138001997496390)) (node (lf 102815008792731) (lf 52232641372183) (lf 123158993305676) (lf 7231889365801174908940)) (node (lf 2751782921) (lf 136355549880488) (lf 6862999537914772619308) (lf 972886377069412422)) (node (lf 134152566636692) (lf 3211535) (lf 136354475212896) (lf 134152566636692))) (node (node (lf 9887797121270329483268) (lf 44535388921869) (lf 98966515908636) (lf 7231754255613330292744)) (node (lf 4228112407) (lf 8120901719) (lf 136354475212896) (lf 882787994900611094)) (node (lf 102266259734699) (lf 24696987728) (lf 8855392013067104190508) (lf 102266259734699)) (node (lf 171527438237736) (lf 3227961) (lf 1130485979237498892) (lf 171527438237736))) (node (node (lf 3422773267) (lf 6375989319) (lf 102266124582956) (lf 1044926382142177288)) (node (lf 11476967587) (lf 14832804045) (lf 98966515908636) (lf 7305793448880598712356)) (node (lf 4228243495) (lf 1728691) (lf 8855355988668131672116) (lf 4228243495)) (node (lf 5033746499) (lf 3408225) (lf 1130494776270176282) (lf 5033746499)))) (node (node (node (lf 1335429) (lf 1630279) (lf 3441009) (lf 138000118448170)) (node (lf 1237015) (lf 1531272257522401300) (lf 117659958689846) (lf 1044953869933281288)) (node (lf 810742502202318980) (lf 15235301538) (lf 6862999535715749363752) (lf 127557845057598)) (node (lf 12282388643) (lf 3129438) (lf 8265060181606887161914) (lf 12282388643))) (node (node (lf 11074117765) (lf 5973254153) (lf 3416479) (lf 1130525565817438282)) (node (lf 102265051635858) (lf 119311441649815) (lf 1736788) (lf 891789697402585100)) (node (lf 15637749927) (lf 16175177933) (lf 8264952087519248678956) (lf 127557845057616)) (node (lf 3691307031) (lf 3211543) (lf 1130488177992351752) (lf 3691307031))) (node (node (lf 112161730035853) (lf 1062970472097464516) (lf 94569274638376) (lf 675614715057192968)) (node (lf 1302679) (lf 8120967257) (lf 6715371533333206204444) (lf 7453367393773962166294)) (node (lf 33538124898341) (lf 132507124990184) (lf 136350985551916) (lf 33538124898341)) (node (lf 11584834534455804051498) (lf 3309887) (lf 137998105182220) (lf 11584834534455804051498))) (node (node (lf 12013707411) (lf 14966972615) (lf 1409068) (lf 74772159905800)) (node (lf 12013854883) (lf 1826911) (lf 7527091322972686172188) (lf 972867685371740196)) (node (lf 11745452199) (lf 2007221) (lf 8855392017465150701620) (lf 11745452199)) (node (lf 15235326147) (lf 3391845) (lf 137999044706330) (lf 15235326147)))) (node (node (node (lf 1597603) (lf 13826056386) (lf 3359091) (lf 138002265882686)) (node (lf 100066162565266) (lf 119311307415701) (lf 136351656640566) (lf 7453151215494289850380)) (node (lf 819750800968704162) (lf 23891312676) (lf 8264952085320225423400) (lf 8191246189211708604484)) (node (lf 4094074917) (lf 3482023) (lf 8855446063959214129210) (lf 4094074917))) (node (node (lf 13221798021) (lf 1663051) (lf 3359103) (lf 16846274640)) (node (lf 10537361549) (lf 9076798002144061571222) (lf 1753174) (lf 7453367392674450538516)) (node (lf 15637749897) (lf 16108085454) (lf 100067101294636) (lf 15637749897)) (node (lf 135252212596886) (lf 3195163) (lf 137997836599304) (lf 135252212596886))) (node (node (lf 1695919) (lf 8707854107422429315212) (lf 116559507521576) (lf 7231862342004387381256)) (node (lf 1302685) (lf 136904298930389) (lf 8855193845887406506012) (lf 127553415806998)) (node (lf 11611234445) (lf 2056439) (lf 7896026217641687826484) (lf 11611234445)) (node (lf 4094124077) (lf 3490121) (lf 1130512368053829652) (lf 4094124077))) (node (node (lf 46732801187861) (lf 6510223437) (lf 100067638165556) (lf 882780299124572168)) (node (lf 1351717) (lf 123710025162911) (lf 8855256896282189807644) (lf 882796791798988838)) (node (lf 1417385) (lf 2039929) (lf 136351522422836) (lf 1417385)) (node (lf 8338874188302428700867) (lf 3539301) (lf 137999715647524) (lf 8338874188302428700867)))) (node (node (node (lf 1409359877) (lf 5436399685) (lf 3408249) (lf 16846274622)) (node (lf 1269787) (lf 9002984002601856041108) (lf 136351925076026) (lf 7231799293808627335180)) (node (lf 100067236438178) (lf 136905372803241) (lf 8265060171711282511912) (lf 127556502814788)) (node (lf 99517816152213) (lf 3293449) (lf 8855401042256591503444) (lf 99517816152213))) (node (node (lf 11275411588) (lf 13691871426) (lf 3473791) (lf 5460866824533992112136)) (node (lf 1302559) (lf 1777753) (lf 1835104) (lf 693636810148102166)) (node (lf 3959791659) (lf 16040706222) (lf 7822338316140471222316) (lf 3959791659)) (node (lf 3691421737) (lf 3309863) (lf 137997836746760) (lf 3691421737))) (node (node (lf 5435957257) (lf 5436465223) (lf 131952670539816) (lf 1044925282630533128)) (node (lf 1335331) (lf 136354476007636) (lf 8264916049926136627228) (lf 127553684242458)) (node (lf 15906218125) (lf 2056403) (lf 8264979113515059462196) (lf 15906218125)) (node (lf 4094009373) (lf 3490133) (lf 1130512368188047382) (lf 4094009373))) (node (node (lf 99516339626117) (lf 6510223377) (lf 117659824472116) (lf 891787498379329544)) (node (lf 99517145063587) (lf 122609909481630) (lf 117658213859356) (lf 1044953871946547238)) (node (lf 131953073684648) (lf 136905708437720) (lf 7896125297933001785398) (lf 131953073684648)) (node (lf 696389) (lf 3457383) (lf 1130512369261789222) (lf 696389))))) (node (node (node (node (lf 286739) (lf 112163408068740) (lf 3285391) (lf 1130511270018580522)) (node (lf 954848892909928580) (lf 14430134419) (lf 102266795671606) (lf 972852292208951304)) (node (lf 810742502202319010) (lf 15101321433) (lf 94569274638376) (lf 1044953872214982698)) (node (lf 12148170915) (lf 2056413) (lf 131953610063926) (lf 12148170915))) (node (node (lf 11074084997) (lf 5973270537) (lf 3219847) (lf 1130525565549002822)) (node (lf 102814874558611) (lf 12617996333166656897094) (lf 131955086458956) (lf 765688907835981836)) (node (lf 2751766537) (lf 136355549880488) (lf 7822230229749414133804) (lf 999907975236288582)) (node (lf 1499191) (lf 3244303) (lf 9150666047623862812768) (lf 1499191))) (node (node (lf 94568470126724) (lf 42336231399437) (lf 100066027552796) (lf 7453115184498247565320)) (node (lf 6375596055) (lf 6510288981) (lf 136355548954736) (lf 972859988790198294)) (node (lf 102266125508770) (lf 16175194349) (lf 117659287601196) (lf 102266125508770)) (node (lf 1405189058061565992) (lf 3277113) (lf 1130496974353940492) (lf 1405189058061565992))) (node (node (lf 5570256915) (lf 13893198023) (lf 112161729380396) (lf 765686708812726280)) (node (lf 12013838499) (lf 14832803997) (lf 8264952078723155656732) (lf 882795692287361060)) (node (lf 1433771) (lf 9224480056518695862450) (lf 7896161325630509187124) (lf 1433771)) (node (lf 13356277955) (lf 3490145) (lf 137999044558874) (lf 13356277955)))) (node (node (node (lf 1597573) (lf 712775) (lf 3457393) (lf 1130525563669954602)) (node (lf 1252030385236402194) (lf 119311307530389) (lf 1490998) (lf 130857454075912)) (node (lf 1368103) (lf 2916420) (lf 7527082322370501181480) (lf 15973810238)) (node (lf 12282388627) (lf 3129406) (lf 8265096210403906191418) (lf 12282388627))) (node (node (lf 13221601413) (lf 5973352457) (lf 3441021) (lf 138004682850378)) (node (lf 102265185853586) (lf 122609976533143) (lf 123159530176596) (lf 127552744718348)) (node (lf 11342749833) (lf 16175177901) (lf 8855247897879028072492) (lf 15973810256)) (node (lf 34638307581975) (lf 3227927) (lf 1130493675550572552) (lf 34638307581975))) (node (node (lf 1216014783430770704) (lf 990904631520952460) (lf 98967321215016) (lf 1044917586049024008)) (node (lf 1826975) (lf 123709622509781) (lf 6862945485923151052828) (lf 882787995705966614)) (node (lf 24741897609229) (lf 24830951474) (lf 8855446056262632734764) (lf 24741897609229)) (node (lf 137451504287914) (lf 3547567) (lf 1130525561656688652) (lf 137451504287914))) (node (node (lf 14161191059) (lf 16040714439) (lf 123156845821996) (lf 127552476135432)) (node (lf 15235080355) (lf 6510338135) (lf 7822239228152575868956) (lf 1044953871812329508)) (node (lf 1433773) (lf 16712130775) (lf 117659824472116) (lf 1433773)) (node (lf 13624729795) (lf 3424613) (lf 1130525562596212762) (lf 13624729795)))) (node (node (node (lf 106663500726404) (lf 14362927298) (lf 3473779) (lf 16844980286)) (node (lf 117658348609682) (lf 121510330671253) (lf 112162668904506) (lf 666609716033650700)) (node (lf 95668787273890) (lf 2932806) (lf 8855247895680004816936) (lf 1044943978355015748)) (node (lf 4094074901) (lf 3383707) (lf 117661435084876) (lf 4094074901))) (node (node (lf 1188972292932182020) (lf 1486230763086635074) (lf 3383707) (lf 138004682965080)) (node (lf 10537312397) (lf 9076770979996205891734) (lf 123159664394326) (lf 882786896194338836)) (node (lf 1044928033423917192) (lf 16108085422) (lf 7822257251347178405932) (lf 1044928033423917192)) (node (lf 1107986125593821334) (lf 3293467) (lf 1130511267736879112) (lf 1107986125593821334))) (node (node (lf 13825851550) (lf 1062970472097415308) (lf 117659019165736) (lf 7305649318299359805448)) (node (lf 1843359) (lf 123159866687700) (lf 6641602571436743295004) (lf 1044953870872805398)) (node (lf 15906218155) (lf 2023651) (lf 8855256909476329340980) (lf 15906218155)) (node (lf 4094124061) (lf 3195211) (lf 1130488178931875862) (lf 4094124061))) (node (node (lf 10182981059645083369476) (lf 7583965261) (lf 102266661453876) (lf 7969876220142187741192)) (node (lf 3020234789) (lf 123160269340878) (lf 8264979100320919928860) (lf 1044942876830105638)) (node (lf 16174653609) (lf 25233924184) (lf 8855446060660679245876) (lf 16174653609)) (node (lf 1613893) (lf 3359079) (lf 138004682539044) (lf 1613893)))) (node (node (node (lf 4630585349) (lf 5973270597) (lf 3424633) (lf 1130512371275055172)) (node (lf 10404224882845128286226) (lf 9003002017000365523092) (lf 116561923440716) (lf 7453160222693544607756)) (node (lf 1384489) (lf 16644964585) (lf 8855355982071061905448) (lf 8191327254005001420868)) (node (lf 134152566751396) (lf 3178765) (lf 131955757547606) (lf 134152566751396))) (node (node (lf 1376393) (lf 13826089154) (lf 3506559) (lf 6051162634893771505672)) (node (lf 2080595991) (lf 5973401685) (lf 1966192) (lf 8191048005539336503318)) (node (lf 10994520702001000833058) (lf 1974385) (lf 7896161321232462676012) (lf 10994520702001000833058)) (node (lf 8120623157) (lf 3195179) (lf 1130522262853320712) (lf 8120623157))) (node (node (lf 1204243) (lf 6376005711) (lf 136350717116456) (lf 7231871349203642138632)) (node (lf 2617548835) (lf 15101305045) (lf 8855211860285916020764) (lf 1044953871141240858)) (node (lf 1062944631225090188) (lf 2056371) (lf 8855274923874838855732) (lf 1062944631225090188)) (node (lf 4228341815) (lf 3490135) (lf 137998776270870) (lf 4228341815))) (node (node (lf 117108525670533) (lf 5839167571) (lf 1474612) (lf 7969885227341442498568)) (node (lf 99517413499043) (lf 1843297) (lf 131951865233436) (lf 130857454321702)) (node (lf 3691421747) (lf 136905574121688) (lf 112162400469046) (lf 3691421747)) (node (lf 117111747289283) (lf 3359083) (lf 1130514568285077542) (lf 117111747289283))))))
set_option maxRecDepth 524288 in
private def p13283 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x41c085eb021a02bc2ee801100be01ac2ea801d006e023c08f81a70f2902860028001070217ac3048781015d019606280c90bc204342f74005800a017402c83810c2e189c0e58498801306cc0d48578800b0004002800904b217da004c00900ca030430b406784e218c2032c009000a05b430b80650c190026004800502d2000402b4009844a0024060809b04da184a004c0670c3a00140b68067073a013c112800880cf00140b6827104de026c11286130c1201960e58163009e0e9421383b5077e001e05080a3000e019c0328391027d026e06080c30c3100be0b0876e800b001401784150c6900be002863500aa001401740938546026a017c62b066d0016017800504b2097412d833b0ed5001601780050002024c17e833b0546037411282ae812709b4046402f805e096412e825b082a1daa002c225000a024c017833b0c39024e12f825b012500be0028225082a037431480c1009e08bc2e780c1074a109c1da81cb0146017c00083e30c6e0ab404b4005844a0014309826f0c39001612c82250182001406e804f00130e9421383b50182173c00483a5084e0f5c1da80c104b21dac2e78237039609041218245014218842e880b1005e0122002c0c104b201541c0826b04de188c2fe8165009e0e8c1d28425084e0e7c1da83bf07ae038411b8005001218240aa81450b96052c02240e182ca090412182450c3e172c0aa802f0c120384025462d8b920554302434986be0d5404dc1b301350abe30982af0bb6018c05f804f0ef2024219dc16b06760d2430d462b869218ca313c5cd02aa1832312c61102aa17422fbc16900ad17c613682710c51173e1d38419077218440b6860301ba00041c085f702ce048c06f8149022600440d381af012a178a130c2610c46096c312426184c20974315458584e210560b5833c82ab059c0aa43bd835217fa1d9c26f0679098e31c82a50bc50006001800100ba18d2000c05300a2000419e83bc800300040b680bd00a6014406680cf0766098c02783a5084e0ed419e861107c7178c30e80630396028a1d9c76d02da181419e83b2873b0ecc30e426380a6014419e826307390ef606585f28767058c308439183ba1052004c1cb0012028a0bbc62904c218ba06ec60302ca1872049c6270c590236112861280030334000805300a20cf42f1400186be0d54046879102ee06ec09285f10002016406781af02ca02f402880930b9e05543cc83910c1d024e03181af02ca014c0288381090e072c049811301ba0cf40a48610812702f41de83e30766024c17780d70b0900060d7812502ca02f400045f181960ec62f9805300a20cec06583490be105de3c881250196179c3c8808d06be0d540dd81ad0f1e02f41d8805300a20e1c1c2838102c2181430e8149028a055419d80150b9205dc11f861704a61854122851881c303840e5814b027d121e1c084868f23014402983810c060cec3c885f902f205123c8c0cb0bca02342fd81cb06be0d540dd83810356121a0f1c1cb03c51e3e028838101ba03843c745f78c220edc2fb476d82c61e421cec05300a20cf431c400380a6014419e400180020f8c1de8113000e000c3b64001873a0ecc00043cd86920cda1dbc0e50f35027e060809e82ab0e040aa8144813f078c04f83cd07c60eda3c4c789009d1e6e1c08153028d1e66031808e82bf0e141c0815f0f2f059c0a4416d870205b23c5c1590f1505b6075816d029117a611085e88f2b05a408a476982d21da220fc421083d1e4e2f3810d0bb51e4619e861c8f1f052430243c9804600ea0a7c14f025e17d2086c0d102190e5e1cb83c88f0f013c3bc80928e771e1c3a24415869e0e0c39d84148f1b1cd41f540e981d20c42217c42f07051e2e0168046855f09b41574789874610941cf478780761e161c38023004a02ea3c1c3a7009d0ec6089806307620eea3c0c01102910abe15782fc8eff009401d462784ce189a000c0370002023a3bec02700791dee01280388ef30ebc20c83a687630ec40474777816e09923bac17500791dce05f808e816b02d4055c38101551dc603480948edb023c01b83ab875610941cc43a9884e0ea21c8c3b301c2044c1c883bc885b10e4200c42d080104361c0876c820f041c006810c8edf0384089476d80e202ba132c02b008d098e13282630ed718a4133862e8ed3038c08a440f86860e561ca840e8837106c1bb446b858a11aa3b3c381015d0df6136830a81df0dac168837c81db03b407783668ecb0dac1c5476386ee0e4c20e476186da1d821cbc397085310a41c1476183060682215c3710eb90e4e1c9842b07051d7e07380168ebb0da41be475b82e6015a186c01100260c323acc16d028510d61c68341086a10dc2044757857e09fc14547558016004c102426784ce07bc11f419f86da067a3a9c0850022042a3a8c05301b51d3e11186828763101c1d8474d830a067a3a5c31501d30e0c1f78421085d039e07380e906cd084e13382128e9309a411f474785c2094a1b0c35706c20ad23a2c0cd01b51d0e03480868e830b8412b473f86620e2a1bfc36906fd0ae6097803c85670ae41ac82b285f3079c10a42f785f2014c17b473d85d20e2a39dc43708511ce620e83ed885a0fb239bc2e10715106e20d8735886e10d2399c283050a005a398c2c104ea1cc22ccc27704f61662398c20f0461) (ReplayFast.packedGroup 6 0x2fe06080bf0185030606086bd018e1b62060c0c50182032435f40c38186030436442558662095214dc06b019602cc0544299820e04240c380b082bb1ddc05b802b02ba0564024826105ca1d9213ec2e7071507c60f981f106cd09ce14080dc84e3060c0cf40d381a60252135c15b0715098e172838a84c3021c045806d033d097e0dc8208839b0e5c0e641ed83ce086a017c1ed005d09760a783ba84b70b94095425383ce081211bc015040d084e073810883df0da41c541ed8776053c0e241eb83ce08220dcc1ed03d60d9a031c0370756018a0d8c1b106b606e20f2c0310ea5078e117874e83c310841fd41d188420fba0e7c4190789072e1e783c283770f3c1e041af87d20f9a0d2c3e907bd068e1f483dc83430fa41ec417787d20f520b6c411080905ae20883fc82c710441e9416188220fc20afc43707fd055621b83f6829f101c1e3414b88660e0a0a4c4310705051620b834e80c7018c3b940ef86de03ba09fc36d034504be1c081d082570dac14d410d86d60a82070c36b053903761b58298816b0dac14f40b186da0682055c36d0349028e1b4837a81430e040e7409f86da1d3204ec1ef0425000600085be813700042de4093800216e2047c0010b6d019e00085ae80cb03343b8403d835200e60b280c103c61dbc1dc84190795009e17785468007009c001812b0045000e0138003021a0d7c1aa8381019602bc00880a08047009c00080230b85009e001810d013a00041a9835f06aa0e040dd80cb016a02ac05780b3002200f401c80270f2616d42fd85c90ba61814097814f034217d40af81ad00c9009e08680cb070202bc013800b007501960cc8522807b0e043cb40398702000c06580af001604341af83550376000401e80390b6900f61c080cb015e002c086803d004f00042d885ab035e123a003c0270571000e0018065000e0022032c0030046001e0958169000d013e0668056808304ac3be4023800217040b483cc8043038c08440078042045a002c0010b81000e00283b1000e000c30e4021801a00f2003c0030c5e0d7c1aa80070376000c010813902aa008a010c6110396019c243400380060012003c0cd000b0e0400281670292000400385b50082186a003c007000a055409c835f06aa00840dd862f00470e141c38253009e180c0d780228083003402040238c6a1894122857e80430e04002816700460522003c005004209bc1388385070e0554129838102ce052409c835506ba001c30a86170c5a18643098023048a176c15d82a50b2d00860b38056800f001c0028167070205140a58155076e0984010838102ce052400687750289013e1c2838704a60e042ef85c5048a162c0ef857e8043000401085ba804700441af8355009d008600085b10b7a16bc2d481650042091402d87890089001600280070be6030430e4007800e179c2c28064800f161404d4005800a18740038005012617ca003c611000b0d7c1aa8005037605ac01185e7011e17942eb81af06aa0d742c285eb0576001c2f7402382d6001401183b306be0d540dd835d0b0a0aec04985fb0c2618642ed82a5035a160a049c1cb07021262011c16b06be0d540dd86050bf217640d78023011f09bc02b40238bb20d541ae85850c120aec3078007854a160a002c0070be60024002835f06aa06cc04a800b00ae05c401c4005800e008c1c380090692001413682ad06161cea002c009069200141af835504e60bcc3a280b10f0a00e40d98135012a017c30d81cb013e019e0d48602809f06cc04a40098002170a003c41502d600041af8355000e16b40d980950016023a003c271004600141af83550702013c00386190c02072c004404f80020d7c1aa85bb0c2a17fc02781b3077a0f2c04a841900160ee401c811f0edd013e1de81e2800f09640118005000e109c1d283e1009e024c1a482a300ce0bc2049c25900020d7c1aa85bd04fa024c178400784de09641eb80a3000e185c30981e5046e09141e485c8800f0efc1da800681470efc1da80010b6a001e0e580068047008c308406785fe1cea014c029008304d4020402382d6015c305860d04b605ac00085b3000a09bc033804f00b6171c011808f807a05ec19b40678c1618240f2825b000216cc1d2842707ae08dc1208243048a181c2e380290eea012a002c00502c605842fd4005827e1812000c0670c3a000404785f7000a019c04780010702028c0578013042a18a2002c08f0002001417e82fb041a019c1aa835d01460434046c307056d001604780050002023411f801303d21d9c2f4408d80ce083406e817701460e0400080af00be043400280650bc6098c30181af0f0e0164046408f80ce18d402a806700020e0404780a3021a02bc008816c811f001411285f100ca019c06e805d00020e04051810d015e017c12c804f074e10641d785e3011e180a051c0050be502860da8794811f06bc047408d816a1742033c00102d602340b5833d01c20014000835507020d7412c827104de019405082250bda019c08680af0bbe0aec02f82a50b22078412e40a1800a09c4032826f04b203840b58001070202842f58163021a02bc02785dd00be0e8c1d3842508320e641d7808f014606bc2fe425d83be1e1a0b6c35f06aa06d408e413f82ca17e2046c61700ae09bc04640e1800a000402c805d0b9a02d42f640a3800a)) (q (ReplayFast.packedGroup 6 0x93a06fc1a901bd172e0198755010d170e0c480b08b7b075c1c9445588f6070c22a43e987d21a322dcc57f0569169606580ae8a8f151c2d241518dde1a3409186fc81a304f40a8409781a2025a2dbc0e5028d16d60688071012914e60ec81d30a7116ae03080908b430d94058457f84da08522b9c1e70ac115a616685b88ac3061c0c48016831f06340c780168a8f0bbc2d0428786e60a1c0c783668a830b1423e42c78ba612f211cc2c70b9901be1b8823880db01b403783668473063c0d940c18e8e030411c874888d30b2c2344475858a0b2c25540c989660afc25d40c7818e0322158c495037a117a069c2b701a60ac21f8c35b0eb90ece0f382168707104c0cf423b87060dda0a4c333071502ce13f828a814b0b9c0954027816605240528027031616da052c0a50167009c0c2847e814f08ec23a40a5804e05240c585470b85009e05283f10766009c2db80b2814b0ecc05980270b6e028407580a701490ece01383b2816702cc01384808a0f00d41038409802a042219bc1d90ec5009e01383f10a82172c0a440278292102423f85070b5203ec01383368a8f03ec2d5454188fe10262de8149081212b2283c2c30969104e07e8103002d10261648408829305242604409882616a20a6c3a50686102c1f6840106220534195420b84160caa1d9c149098906be1d98408829305242ea846f035e146c24041af83b212020a4c1af02920f26217857f01f611b20a4c3c90baa06bc2da814902c20f142b443c9835e141c1e4442d81f210b2283c14902c20e4c21c81a50a8e103e07d8310879306bc2ea856f072610e41c641af835e0dbc153840f0ac20f242988506879307642ea836906660f2417385408a0f07642834561881e07640d785d507020ba42d680ef0a8315cc2128540881f175423f432982ee0fca182c38d081e10f20d7c3810baa175c2ec85730bb606bc0ec846c835f14ac2b0838d065210e421f83ed080206bc195814d0626090c18245db85d216b22ecc5d7071a10f41ca84208ae715cc0ec854a8baf009c0ec856e8bab0614059c3e3016602c21f2c0fb07c916d617385b503ee0e8a2cfc2ef0b3d174e17784b48ba303dc22745cf876e0d12212c27b078210921ccc3990291104e07a809e837306e410342fb856a0adc13682fa8603104c180423b84d208ea2e6c2c10955104e0d784128a0f14d40de850683f307e43ab45cb837e123a2e4c2670561171e16682cb0ad5171626282c70965170e0df8462814b0f4c05285c1812e06c22dfc1850b7b0204058456f85de15ba2ddc481058611f2053c0a7025d16e616284b688eb099c11d8475057516de0df84908b6b0a0416880dc8b6709bc10d43f181420dcc1f845b1859a1d8a2d7c71b0e4e088434445ad865a07ba284c0fb01f21422270c1d909c116ae16685a986221ce41bb442d81f6141a194c329085a0e32145c1fd0515165e07d874a8b230e0439e439f83b2146a145c39f07b60a2a2c5c2e106150a3614683f2854f062c050837101d606ca0d2c2ef0719068e0d781a5034609fc17782a68b0b0fc4050458385961d8a1f8c0eb07e1106620c842e8aff074418844f789ee10ba2bcc35b014514c618e80a28a3703ec074428d83460a3227bc1d10785121e009823e80ff0b94100807e88eb014c04a4437801e042a219c15f081110c60908318884f068c1f9442588160d02210c27b0681106e051837f06de0b5a153c28b054e0874180441983a20f1220bc20f062d10560fe87568823074c0ed84f6880f0afc25b440589d2075c2af4403838211d21ffc1bf038611421f4c3e707d10f1e1b583c687fb1c0c38082210ccd0fc60c581b287cb07ec18a411b82d2046a1f1c185025d04a6094876887bf076c0ee853083c708941f8416582261a2c0f1868c82270f8c1ef40df81be0594089433788360e32075c0eb0eb10cd619a8055066d0bf617e83e487f70b9405a43f7843a1a221f8c71704561ca21f7c2e705490fae172828101690fa638b822d0e550f9e11082270e410f8e11382250e590f8634282470c910f7e394822f0e550f761b6873c87b30dbc05143d786e2028a1eac087015504d609a803e87a7062c09743cf85ce037208ac0ed02290f36036800d030e02121e5c36d0e7d05b60a4816d06510f261c0838a878f0a041b98366878b07f418743c383f60c3a1e0c1fd05f90efe0c4807b027d0ef61f683bb88160d0a1dcc32101450ede0e8840c83031b2c0d486c281e7060407943b5876a1a84121869c876b091412386ce85a70b4c17f43b38e6a0e3a079c1df01e50ec616f82cf05490ebe00d8036874f05241ca8340874b103c0a443a382920e7e0b0830e873b03dc188439982da0caa079c1d501e50e5e094802081c705a40718129022d07360fd851a81e704f40e640f181e203cc1b340cf819e015a10cc26f0431059e0b3815301ca05021c8c24504861a421c1c343072a108a1bdc0b9071502860c580a086a709e421a434f83561b021a4c31106320cf60aa83ea86770b7c1c5408b85be0372044c08b00160222105c30f03a2100a101c203001e082a17fc36f0eb90bf61f6830e85e3061405842b986e606d2157c28101c10a96140812a85430db41c5429f820209c203fc07f01690a76040813e8193061405040c781ca050a062c0810155030e0b58144818308ec11f81e90e81) (q (ReplayFast.packedGroup 6 0x7411582250de5007629b86f88037007400d81528017002c051835b033e02c40818007010e004c1048011842e078a005c3010bc21dfc08f8191039e0c2c2f080110c061734018812d02e201a4007821700160e0c1af802b003205d42d281470bda047c0c8833501ae0c24183829b00ae0a8405f82590666090402280378392053c1cd8037075e017435682210d5101161d0805b008a18fc32080df0c85016e1fe86510cc600f4336404580b601143c1813b0cd5180e0988260839f073c0e445ed8bba082400980870bc304c405545dd806600d4055430b85ae106c180c13107e109b61d786af04561aaa0f6c27b0601026e185816504da07b2049c333008e093a047c09b011e087404944c5800e00ec04180aa89770a54250c1ff09410a1626282c10975080617282850c0a04ac0ff807b04020e0a2cdc77b0efa02aa1e6c13106410f160948795033e0f3405540b3816612ea146c1fd051a0f122c7c2750b350c0618083448b17150c105858e8b13067c05880310e85157e1b883968133026405545598642028c1ad835106cd0306060858a8a770a04302452f8bba093a250c20101610b1616284a08a4b0b14224451385ba034a282c35b05ba17ca27cc0c5010208cc1da420186ca080217cc17905f1138e0ea85e0853b0b9c14e42f982620be206fc12101bd0266019826080d301a42e1809887df02041f7449f83fa07ec24f41b986da17b40dc44cf83fa07ec2c4423f84ce08fc15d4201830e11d4100856089931c1c01786fc850b0d9414282830705119626484cf03ba14120e9c1d308c905ae0b5852703aa15620b5c1d902d5137e01385130abe0754297415982b213e40ea84de82b3075c0ee853a8097056402544d78a4a135c0ea84e28beb03543ad45f386ca062406945e7833e02ac03e856086cf067c05885fd06cd04fe0c3813e8bbb003c023452583ba075c29243b1876217e411345cf8b9e124a17ac2f50795113e22881bf089d13a62b084750161094612885dd03ba13a2063c051018d17860ee81d909c513260eb81d5099101b603680868bbb06440ec82508a2707640e98251004e14ea186c29107150a1e18682868a030054007810880e301c40d840ed8bea03b20d9c50103b2074c2824021830609c401081b28a0314340ea8500885b10b428945d7858a115a23ac0830bad089e11384748bab17540954475840e11d22ebc07b002d16960c2819f020604bc178806b010d0f2e16f83ca8b430b3c23a43cb859e0c2a09ec13d06550b8617083ca87c30a4c05840f181e2051a124c0350e6509160b88056848709141f082430492191a05dc5a5017504fe008813e8abb0cc40f740d1862203441fa4245848a191229bc2210de90a76040829d06ca04aa284c32d0541082e09e820a884f07f421340b5810202d2086c08102190ed604085a101690cbe107830f067a0c5a18dc32f0541094626f81db0a5d078e0f1868b04a21ca2119c0350531078e0f185e70d050436173810c837714242f040d1837603420b5c1d30a6d058e1da86030d3e0924369412382c2058c0b583130466048c18d44db83a6136a085c0e702150ebe02c83ae88eb0a040454405880a074c0ed84f888231044273841103ae1572131c36b04c5068e15f81a2880f0b7c2f9435185c20d42113c2810bad032623a80c8843f101c2ee82270446087c33a4407880e181c11682290cf9181e388822f0ce1101e203871286530ca43984591804e0cc42c845f385aa04aa213c415084e0c3a203c5f30e4906be0d78340847308e420384ae8c0b0b9406e43f187e2067a1a3c347071508fe134823e848b19d412286728c070ed43664011801a004404341cd83fa0732300c72d0e4208ac3464049805601222ffc0fb04b9049e0938125024219721a8c35106aa1cfa2fec011001604222fdc279068116b617285ac87f70cb439b439d8a260e74295420184020fea2e6c5cd04e10e5e0c182710ec206cc0188396847f07a411f45f98026003c042459f8b3e168a2fbc1c3090517d61ac8365036917ce2ee822b0cfd17c60bd83228bdf07542ae45ed820a020c09f45478a8e0e3217cc0210251054e2f6863d02a61a5c17c826f0d350be62f682f90c7903b607681168bd30b5418f41538bd21a4a0a1c00f04290396072815302850be617c822b0d2117b609a86988bd7003c2d945e9844a1a5a046c08d057517762ee8677044a1c622eec21d04421a1a2e2c5c5059617721b3c031010d0aa615582a906cd0e461c886b6848f17a435d82470d2d17a612482430d29049e37181270cc9179e112821d0cf51796198873c856f0a0416782b68bc70cbc0f745e18a2a03dc296447b859611ea2efc1c308b5177616684ae895711f422480750955032e06580da84fb0dac13e40d183aa03422ecc659044e1ba211bc00d046d175e1d882df059e175601980dc816b0b9c05a45d3863a0dfa291c0f901ee148a0a0c0f10281173e0df8482812f15bc240407180e2025a010c107004217360c18031016101a603480988af315e40cf45c981021d821dec36506b60ad21dbc5cf062109761de8310838f0d041db830e81bf06a406f825d038d0eb61a481a90759030e0618316821f043c0d9443d82d610f21d6c38f0f1a0c421d4c7490b9102a606580a880ef0eb41d4807684c70cb4131425184421c72127c2510712) (ReplayFast.packedGroup 6 0x30404e80db81021282064c0a90bba002c14e809d813a08240f38164818302a400580c1040608dc040829d049204aa054c00b021a0324300809d863e01a604e800b00d2026c05480c10102004406284bb01620c74283835f0bc5026e00580d905b501a604e800b00d21d741aa835b0bb602c4040820280d30274005809b01b6020414e80690255036e04e80c90406000428440c185ce0ba4101409d813a002c1da80a981b20b5a04ec179015202740bd8501042d027604e800b06fe0ed406483e88153026c005809d06fe0ed4064800105420cb4138819f030e1c840bd81cd0f2a049a04ec09b00160ed406c823900020d2c150409b80160b9c17182d702f602740bc809b07121404073409d82f60274058835b0eba0c8a04ec0b90015026e005838707120db41bd80aa80d30d74141803504c6081a022c6d504561b42006c1fb0a31002e00584c5001900de01b84c304ee1292008c0a306fe0d6c14a80b0801b002c054800d05be00440cf80ab06be061c04182a109d201140ff833302f6004404f82710156002c054819f008a0a541f88187028e01a40c883c50646049c0e480b2808b0034008800b033e026c02282df06be0a8409b834b06ca17a4045409b808a002c0068011033e0b7c1af82a104e201a41b6809b068e0d2c093845103021c3a04dc0a9001a0044005819f06be02ac16f815d013a0034008800b033e0d9404582d5064d0116005800d0022067c16f835f054202ac041827101520f140bd812d029d0046022817b01520114005800d0022046401a850705321ddc0604011801a002c04d808b06b20a0c3ae801081830cb4060409b8016003416a80a90a0200461918010808b02a4005800d008a00d406d82df013603f410084e9066607a400182a08137036c16f83210135036e16f829501620d7c25d80da808b002c00680a90f16011404583590eba0b7c1ae82a1013a0c9c1008332808b0114005800d01521e2c16f809d83c602741278333000a0a82022c00b001a0b540988326801b002c006819f01560d7c0c3808309d2011406e829503ce0a5c150834b02c90376006819f001601141b2811307e20374017838902660fa410c834c82670034022811307e217c2089c00b0156067c1af82db052615e41a581ee808b002c006819f030e02ac04180a909d20d7c022829703fe036e19982a0808b003402283f1005e1804006804507e20c7a022c00b001a067c0c380ab015209c404f814706be01a41b6819105b60a4c1ba8579071601143bb812d0666093c04e82f7003e0b1c020404581b60036089817b0226002c00682db005e000413180a90a0e011400682db02a1039e110834c808b0c8c006c11302f6044c054800b001a1d741aa835b0a0216b405882170106081c10f400d8152002c09980a90a02085c08980a9001604641bc836d011e011400680e7051e0a62022c5010232023c2d6823d06ea03d40c881090abe020c01680690ed20bc42db801f0486017200fc01d008a007a089c13b02ae00bc18f813f0d1a0ecc089415782760f341bf413b8152002c1b682db0276040c09880a306aa0d6c058829307160a540a7c1cf012504ee00582db01520c84099c11901460d6c0588083021200540084119806a0a5414c40a980160db40c8817502660efc138819f013e02ac0bc806906be061c08c813b06760c842bc81270392055c059829502ae0cd405487230e1e1a3c11586fb0dba00f4382413b81b60fc4192814e81b7036c16d413382f2002c09d817506da0c8409941cf813a078a0e4c5d708bd04ee08280ff001605d40bc83210276027427481e903c505461bf813e8277002c0ba832102b6008c09d814f86fe081409fc02f0c0104ee16d80a303de0d6c1f04133800a056c19d403784ea09ec253402f8ad20a1200fc1c9029e0e6c0178037075e007a020c67907ee1a0200fc01f035a1a72005c0410016011e3bf80aa8017002c0bd800b008209c409f81790f2a010409985790016032416c815102ca0ecc0b2809d0e420734196824f069a17ac02341338082073c1f880c9043604ec1f88271078a04ca0e7c21b00160d2c0e74033806601b2109c65b0dda08943754041800e002c0bd804104360874120838906ce061c084800f04260592120c04104360874005834d06ce061c084800f044316cc0b2421d80160b64051835b02f60d9a10dc1790015084e10d837d0ea10106005817b02f20d2c17c813b0362073c02080c9026704cc24a844708c607743b1404180821d720e7c2d905ae0c241b3835f03dd07160188212805f049401781c5029e0e6c1d786a504561a9a0c0c1ab030104ce09981ad03521b1a099c34f0de1016e0d681a90d8a193409281cc803b007402d40db833e0d6c1dc404186b60d9a012c4090411002e1b6800b06ea0b6406480db039e04ec020819f01560d7c1ad8363004a01b2020c11f0322010409980fd020216940a380b2839f166c06dc00b06ea0b640e780db040b0ecc0b240db86ea032416c860080a3014406d41cf80160dd418f40b38dae1bf40d684c88017002c059413b80d2060c2c440b3819202cc259400b8016166c09d80a306b6067c05880310836021c00982170ab208140f141538d1e049437f413b80160c8206fc6570cb2087432a405b80b6198a02ec49701a2119a02dc65f043a1982022c125003b)))) (q (q (ReplayFast.packedGroup 6 0x341698011020200660bc801a80230034007835f0162002c1aa800304ce0044007826706be067c058803100160034169801302f6009404740138046006a008c2f50ee20ada007c00b001e0dcc0c1800d00220e5c2d082e1037100461b9812a801f0034007800b02f605e406b83c50eb60bcc1e5801102320db41fd82d30a0e0d9c1b2835b011a09bc1918153039a1c8a008c00d0016003c06b875b05e60f2c08c836d07f605ec16980990646004406481cd08a206ac385400f80160034169800f00260404193810505c20db40ad833b05420c2406e401380260064058835b06ca003c006800b01ae046409f808c8033002c00680b102e2003c0c4841306b60d9406b80570232084404640138026003c0ce800d00160b4c193850106ce0b3c113813f00b9004e007813102e2003408f80310f1604a4005806501ae015c17983cb010e004c02f806b04120f8c05f8167054602a40648091075609b2007c00d033e0d6c1b2800b01560194046809f05360114170804906da003c073836305a60c9c008805500da00cc0e680190d561b6c368867b0e161bdc0d4805900c5015616785a103ce089a022c0ab033e0db4007835b06ca01541b1800d00160194046814f0b42050c036400f82e2003400582d300890036005800d06be003c03080ef0b120ae2030c00f001a01840bc802182f60d540104061801a006c006835f033e008e0988004801f00341af80b1033e00c40058023001e03bc3a88487010d006e1938004801f00341af80b106aa0d740058003022a099c16e8295011d0036007800d003605e4005836f0a6203bc041800b06de03bc298836706ca1d4403d806104ce14ba041c5dd004a026200dc00f001603bc1b780a3064205d42f6800b001e0dbc0518321001a002c1b780a30ea2014409880cf009e02ac0cf826506ca093c13382ba801f003c00583730306006c060406980160dcc1cb400f80d20034133800f015602c43c5814f049d003e006801b00d2099c007878b006207ac127400f8016067c1b2835b001d01a600d800b00d2020a03dc173028e1d6a034c01b00d205ec0bc807b033a0d9a041c505016101ee0058505033d01a600d8069063e067c0588031010e0b742e280130e561a3410483e680d31414005401b801a002c00d80690162053c1f5406984ce0b94284808300d21d4410a406985ca07fc12683310125006e00682e50a12006c192805d82ca12ec0f1401b801a0b94284820109760c7c0f1400d80160034138818306e6006c077858901c606da00dc00b001a0dcc0c185cd0ec209c41b6801b03e201742bf82dd00da16241b0405d83060dcc1b681f1050201ec3af401b80ba0c7c00680ff0ec1005e1b783b8801b0034005836f0146017419080ef02ea0ccc17581ee801b01740068171002e0114081813105ba0372007c2dd04c2003c2bf821500d20ad200bc017001a05d40b8800b021a03f408184e90422015c063800d02e2005c005810d01fa040c274821100ae02f40f981e700ba04c4144826702ea0134151836d0322026c04e82a9055a0674069801b09510436006817100ba011618f804481a70ddc20e8423072a034c0ac876281a70d1413d8277089616f42c6401781a6005c02e831e81a7017418f80d3016203fe0f1810d02c9034e006805d063e002c0ba836d06b617cc0f18291029102a633486650ca600f43374045833e04dc0c3811c802f080c0f1400d801a055a008c19f024e061c3ca400d80ba002c1e28325001a02ac0588011027e05bc082856104220ce40a984588023003405580b103120d6c005828106da02a409d80d302b60c32006c05d064a0f14005801706b6061c0ce8475024e05440f38011013a1bec345871d055a01140d6800c802f0174041807b064a002c1b6819f02ba04fc07f801703e2079c155809c827f015409f415d86da02a409d829704d5055e02e807785ba171403b415180f60a040698295015104ee28380a88257060c060c5890369017602e800b06de14c4077817906ce0d940c4875100c2003c28083d480c305cc3ad8215028d0176005817b02f20174138876103060d9c1b9836d0502071202ec75102f605e40b98057019a017400582dd019e0ef41b3405d8ea2002c140817300ae02f4066813b01620d6c0a38267029e017200dc0c102c6090c00d806080bb05e417880ab0322002c151828902f60abc15e804d01ea0a6400c815102560184060805c82a311943b1845e829f17742b94147819a033c15d413b82f605e40b98057019a0f14005836d019e04ec0a3810d05260a841a3834b02a6114406481ab0e1d051e1de819f027f140410a413b85660434054413382221222095c16309120704254411980ca170c04a400187de171400040b5816a0b7404e4077864e01da05ac2810169045613380d300260ea2053c0a7002608f2089c1fd0961043614a85ca81cf05a408a405580aa05f206ec16504a60272064c0450c9d01de101860080c3018403b85aa8183091c1c886b481530c8c0f1409d8c02026e04d822d04521a2a04dc67b045e1c72034c0530ee10046008827504f6147a008c52104ee1472005c0110016001c05540118efe002e00580d90016026c03482d7076a0044062813105ce0204058835f054203140ad84f88137026c034c09d07e20dfc03483cc813b02a406480350016) (ReplayFast.packedGroup 6 0x6c2012c0fb0019006e0fd83290785006628d8544802f1e3418740118dca1b9c11280de801f0cd418f872f0b32163c2d340058002004400b847b001e0364002801f0791005e007800501b200dc01983c908fd005607d85d0801f0004007401188fe001419b846c801f00440128011001e001400f851b00310046007800500a9003e0078011000a0062008c00f073e0092007c005001e14ac3b1802703a5003e0028027066e1d8c0ea855a800b000400780d902ea001422a8179005a0b2c11d4005808605e40ba802d001e0014198801b01ea0972002c36b067600fc002400f82f205d4016800f005e08ea007c17502f200b4008837505ce0d0c205840d07da107c187837703ee003a008c01102f2006c0ba802d0686102c20683ed083e0c3c1bb81f7057a005c29d802e802300d40ba80f5002a16a415e8017005e0dcc14082e70baa004201ac17501ea07942d482bd002e0dcc017836b054a0abc1408387006a042a008c18f0021010e1ba8179063d005600a8436807b000424781bf08fd008617784fc8037006c021802104e200f402281c308f1011628781db09a100f6029802104e2010c00d803d009a016402280a10272015c016404580860084138804d007a014c02c840504f201141a04059838609c42088577014204e4195840107750136029802104e2010c00d803d009a01640ed819509aa09e41db405984e20134265851703ae1434050813900af0cac21985fa80a700841388043007a05e401980cb07a5013628a81db09a50116023840c8087006c01e8043004209c40bc85b10089011e0e881e108620c42022c04503861202022c3a50a41010e00d802104e210bc0e8839d0386103c226402180ae006e0ba8045000200f400d8045059a00f4252842f03a200f401083e508dd00860bd803d008a000400d82cd000200f40a581a10ac6112c29685770086158c0fd8020808b1d8c02381db02f6011411d84fa808f0004023804504761592022c377008a1072023c1790ec6000400f403d80b6013401e81c3088211740ed83a4807b014c138805b09060eec2008393007a011a026c17500a609c402e801f009a016402d876306ea1494162846b008603ec18f86a280bb014c138801f00a609c402e805980a609c400f805304e2016402f849f0ec6165c234405f88f61d8a02dc05302f209c40bd805b00be004c019405f80b61d8c27b82c480b7016402d405d8a821d8a02dc01f0b06115202cc2cf0761014e02980578002012a029c0530002015a029c053074a00042e7405782ea007a02ac01f0ec5014e000817b00970ffc201844e804714e4011404989be0942023c44503ae11da022c3ed078500f605081390655005e2dd81c3002d00de1c0818b0b0a004c1ab83c68027062c05080eb002500ce26b84e303b6136a018c18d022d00be22a82c90bbe171a016c5f708b900961668480804717bc296402184ee092a00fc01f03b60764221401f88c20774222401b859a006c26e81d909cd006e0ee81db0a590066166846e802f116c1618456801b083c006401380e204ba008c10f0691003e15e8273005d003618b833d0621002e2ed83550a61001e24f874a80070b5c16e836f0a61000600180070001000e0238001801a0364005800306e600342e481830b9a09c4007800105fe0f5c098801102f20be401281b7055a023a008c00304e2002c00685c9001e00041e683d6801f003400187610022003c05c831a8023000c0058373001a17240c185cd06da003c14f825f00620c841eb400f80d2000e00680d900160034007835f01620e1c1aa838506ba035408c80b7000608fc12b80a680030b74000400f801e05e40058011001e0f640ba83208023003c0ba800d06da179403b80c502b609f2007c00d0016004400c800f02f6005c058807d004a004c1ec80b48027003c006801701620db40094017801a003c008817b0a0217d4029835b06ca17f400c800b012a005c1ec82dd0b72144a00bc011001e05ec2fe800d033a14042b0802d0bea014c04a800b030a08cc1b2836d02e60d6c0a08019025203d40c8834b07ba029c17d82bd05ba0dd400b820d003e006c18a83f302ee08c413a84a28037073400d8020803f126c0688548802f007402d801f08a2090c099400f80220064006800b001e02c403e8023004a005c018c3270169008e0058191023e05c409883d90252171416e80e50dfa02cc38385b50dbe00f4386400f802200cc00c800f033a08cc0c38109005a093c011820d01ea002c03b82ff057a127c01883d107da0c52019c011033a0064007823304ce008a018c0370461008e19081e2801f06241ad800b0262028c0074019801a0b9c04083b50b7e02c42ee80db0312012c05d4011801a002c1b680c50156067c2f3807906ca0d6c0088019042217d2010c1fb03fa14f200dc4cf01ee034200cc5130146004e1a5837a802300340cf835b015601e4062800b001e028c190800d0016179c0b880110422035402b4011801a067c1ad800b018a027c2f380ab00f2003c0b882ff057a0d8c1b2807301aa019402b82bb04d20bb40fa81f7002207b4146858a8023004417e830280231654105854e801f0d6c1b285c505ba144c0a7831f0c010036005800d05a6003c0088013053e0062009c011001e0d7c0cf800d00160b4c01080128023003c1af819f0016)) (q (ReplayFast.packedGroup 6 0x1c16882c6801300041ae807f066a00ec0044001800a00f4260800700020b5425680150831000625e800700020b44256800d08b2000c21284be800312d4000847f097a0bbc00382bd03da12fc0bc839f08d90056000801503b611fa00ac01f09ca05e427f819504b9004e1b4802a8023003422c400f84f606ba006c037037a00142474007800211fc0038017002606443ae835906fe0bfc006808b01c20f3c09a859f05ee17e410b8014801b004c00382ff003a004c00380170322003400780d901120042007c013000e005c17f800e8023044c35c400f8b3e0bdc089871e800f005c0c8875d06b20dfc17f842b063a006400780110472038409a83cf03ca17e410b811b000d0046007801901f20dfc18e8017032200343ae835901b2022c0bc80110112041c358822d0c95003e00c80f906fe0c7400b8191001a1d741ac82ff0856003c06c808b02f2022408386b2801f06f401384910036003c24486050915006600c837e802f004c00b842b092605e421582ff06fe005c18e80290766064408380310041005e1bf81bd002e006618e8458802f06f40bf81f70026003422e801706260fd40e5819b02ea07640098470802f07dc0ca83a28027005c009833f06fe10ac012832102ea14d200bc013067e0dfc17f842b064205d42ff853280270eb40ca8023085100461bf831d007d00361bf800d063a0042006c2ff001a00643ae835b00e602c41bf8359002e101c07081f70026065c0cc874a802f159c2ce832102ea17fc29f4013812e005a006c073001a1d741ad8012801b0664006401188b201cc3ae801106b602c40de847e80330064017827f005a036414480110eba0d6c03980b105fe05fc01a80c2805f00b406c82ff003201d4224402d80221d741ad807301620bfc213802d090200bc28881110ade00ca017c2ff0ba610942b8402d884e0bfc01685d3096e109425c402d8082004200cc75d06b601cc009c0b108fd004617f842b002200b4021801900ea13c427a802f002613ca017c42b008600b400c807505fe13c43ae802f09da0d4401284d880330064215848a8087036400882ff08561234022849080331d741ac80730856096c20380a5005a004417f84910b0e0064009857c803309e41d38019086900b6008875d06b601cc058835905fe10ac2ab802d080e096c2408551012e0d4a016c42b0eba0d6c03980b10aa610ac3ae835b01620bfc213855480231d741ad807301620dfc17f842b063a010c2aa850b041e00b40088552805b1d741ad80b106b2101c12d802c808701cc3ae835905fe10ac021840704b61244246801b0911010e3ae83550856011c02485db00850126215804705fe16042bd801b095e0364021c04309dd011e1bf831d0eba0d5417f842b008e12341bf831d08560afc107827f005e07f428c812303260512023c0750bb61334278820f00230afc0fe8010808b10ac009849280871d741ad8073016211fc21580750915004e1608012808306f422c403983f60cba01bc00108fd00b62408479005a121400d80ef08f900d610784aa80670e3421e83188063148c28580fb0a0500ae000802b02ea00b4242839f08e500be0fc83db02c20f0a016c005007900ae002804b05621212013c005091a000422b81bd08f9008e39a8155071e06a418c40218426176411782230cad005e00b838c803b12c415f84b88033076c01040158b5e0104112822b0e29004e17781ec801f068c21f81a4800f0074090812501bd0016000800f000e0014242400f802605e40078007000a117c07c847303b203a2009c007000a005400984c6802b001c007800508bd001e1b880070eba0b4c01180150031008e1b880070eba0b542564019857a0a2a00ac27f0969004e023840d0685001e00381790025004620a812307b5001e00080130032003c083842b007e00540778007004e019c2ed801102e6008a008c027001e041c1568010804f03dc09080f90a4e0c641e083f8800f0054077800f007e0a9c08381b3085a019c2ed8006802b10ac1eb800f007e041c16b8015004e019c1a5827c804f06ec07b80f90a52011c21d81a4802b00fc083801500ce176c22d84570036114a011c37106d203b40d84019801e0dc40288751009e06d401881b08023080c24f8010802b005422680f908c1004e1eb8321001f05ec0078001000a004c01181750031008e007801300020b4c01680d902ea00ca00cc3df01b21384275401382ea003c0098371000216140248023084a009c0b54013800200142ba800503b21532007c17b02ea003c00280190b0a0dcc009400f82ea003c21582d505a6000420c842f03c200ac28d84170a7d003e0bd8175001d0066214815f093a04f4239400f801e0062015c56d029a149a00cc00108320e4c20580190ad610842b640198726102c07480fb003210842a1400f801e009e077802b07ae1d4412280cd004d00ae06a83d7025a00ba007c00f014204e41cc400f82f6001401b80390002003c172831f06e60dac0d383350c760a1c05686e1074605b40fb823507d602140158255072610e421781e1063e0a041b58034807300141c984390a8d00de002836b034e10bc1c981e108720cd42a3837305020c7c31d8287006e03540574037863e0cd43708175006b0cd431d811f01e20e3c3848039063100be03785c0805b05d40094027825a) (q (ReplayFast.packedGroup 2 0x12005c4b500720012004c27504ee168a002c00500030364000400580160024002848f093212fc25e81df001d0026015800906de14c4008400b8026002c00040098056002416b80068013004c00080090017164425140098056000417384a30022002c004855d000a00342c3859301e6152a006c3050056) (ReplayFast.packedGroup 1 0x12000401580050022000c00340098056001c168800a800b002400281fb038e12fa004c0010012)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok13283 : (runProg 5 (evenMask 217) (s13283,get4 s13283 0) p13283).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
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
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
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
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4017 := (m.poolC true [11, 44] [2] 0 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h12 h28 h32 h36 h45 h46 h52 h54 h63 h64 h76 h94 h95 h100 h104 h109 h114 h115 h117 h127 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R (R (R (R Z4017 u12 12) u45 45) u76 76) u109 109)
  have u67 := (R (R (R (R Z4018 u12 12) u45 45) u76 76) u109 109)
  have u5 := (R (R (R (R Z4019 u12 12) u45 45) u76 76) u109 109)
  have u69 := (R (R (R (R Z4020 u12 12) u45 45) u76 76) u109 109)
  have u96 := (R (R (R (R (R Z4830 u12 12) u32 32) u45 45) u76 76) u109 109)
  have u50 := (R (R (R (R (R Z4877 u12 12) u45 45) u76 76) u109 109) u114 114)
  have u51 := (R (R (R (R (R Z4878 u12 12) u45 45) u76 76) u109 109) u115 115)
  have u53 := (R (R (R (R (R Z4879 u12 12) u45 45) u76 76) u109 109) u117 117)
  have u88 := (R (R u96 (R (R (R Z1654 u92 92) u94 94) u95 95) 96) u128 128)
  have u80 := (R (R u96 (R (R (R Z1655 u92 92) u94 94) u95 95) 96) u128 128)
  have u49 := (R u57 (R u51 (R u50 Z2509 50) 51) 57)
  have u55 := (R u63 (R u53 (R u51 Z2836 51) 53) 63)
  have u58 := (R u62 (R u57 (R u50 Z2970 50) 57) 62)
  have u59 := (R u63 (R u57 (R u51 Z3029 51) 57) 63)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u72 := (R u88 (R u80 (R u71 Z368 71) 80) 88)
  have u16 := (R u80 Z758 80)
  have u24 := (R u88 Z1182 88)
  have good : Claims4 f s13283 := ⟨⟨⟨⟨⟨(R u1 Z5 1),Z1756,Z3803,Z6440⟩,⟨Z485,(R u121 Z2112 121),(R (R Z4792 u12 12) u76 76),Z6866⟩,⟨Z901,(R (R Z2475 u46 46) u64 64),Z5057,(R Z7662 u104 104)⟩,⟨(R u57 Z1248 57),(R u126 (R u121 Z3157 121) 126),Z5464,(R u57 Z1248 57)⟩⟩,⟨⟨(R u1 Z41 1),(R u36 Z1822 36),Z3861,(R Z6628 u55 55)⟩,⟨(R (R Z623 u5 5) u45 45),Z2188,(R (R Z4850 u12 12) u76 76),(R Z6912 u104 104)⟩,⟨(R u28 Z972 28),(R (R (R Z2715 u100 100) u114 114) u115 115),Z5175,(R Z7813 u52 52)⟩,⟨(R (R Z1337 u92 92) u94 94),Z3375,(R (R Z5794 u45 45) u109 109),(R (R Z1337 u92 92) u94 94)⟩⟩,⟨⟨(R (R (R Z193 u72 72) u76 76) u100 100),Z1924,(R (R Z4733 u12 12) u76 76),Z6718⟩,⟨(R u7 Z719 7),(R u36 Z2247 36),(R (R (R (R Z4881 u12 12) u45 45) u76 76) u109 109),Z7223⟩,⟨(R Z1070 u69 69),(R (R (R (R Z2899 u52 52) u54 54) u55 55) u64 64),(R (R Z5269 u45 45) u109 109),(R Z1070 u69 69)⟩,⟨(R u28 Z1403 28),Z3534,(R Z6024 u52 52),(R u28 Z1403 28)⟩⟩,⟨⟨(R u1 Z389 1),(R u7 Z1990 7),(R (R Z4768 u12 12) u76 76),Z6811⟩,⟨(R u1 Z823 1),(R u126 Z2388 126),Z4935,(R (R Z7397 u52 52) u55 55)⟩,⟨(R u7 Z1141 7),(R u121 Z2961 121),(R (R Z5365 u45 45) u109 109),(R u7 Z1141 7)⟩,⟨(R u63 Z1568 63),Z3752,Z6224,(R u63 Z1568 63)⟩⟩⟩,⟨⟨⟨(R u1 Z16 1),(R (R Z1762 u100 100) u114 114),Z3826,Z6468⟩,⟨(R Z489 u76 76),Z2136,(R (R Z4802 u12 12) u76 76),(R Z6875 u104 104)⟩,⟨(R Z913 u114 114),(R u80 Z2493 80),Z5066,(R (R Z7687 u52 52) u55 55)⟩,⟨(R u121 Z1271 121),(R u126 Z3207 126),Z5532,(R u121 Z1271 121)⟩⟩,⟨⟨(R u65 Z65 65),(R u36 Z1829 36),Z3873,(R Z6652 u55 55)⟩,⟨(R Z646 u69 69),Z2217,(R (R Z4857 u12 12) u76 76),(R Z7011 u104 104)⟩,⟨(R u88 Z997 88),(R (R (R (R u53 (R Z2740 u49 49) 53) u54 54) u55 55) u61 61),Z5199,(R (R Z7825 u52 52) u104 104)⟩,⟨(R u28 Z1346 28),Z3413,Z5956,(R u28 Z1346 28)⟩⟩,⟨⟨(R (R Z295 u69 69) u72 72),Z1937,(R (R Z4742 u12 12) u76 76),(R Z6726 u104 104)⟩,⟨(R u7 Z725 7),Z2254,Z4904,(R Z7262 u95 95)⟩,⟨(R (R Z1075 u69 69) u117 117),(R u88 Z2911 88),(R (R Z5285 u45 45) u109 109),(R (R Z1075 u69 69) u117 117)⟩,⟨(R (R u28 (R Z1420 u12 12) 28) u32 32),Z3589,(R Z6068 u95 95),(R (R u28 (R Z1420 u12 12) 28) u32 32)⟩⟩,⟨⟨(R u65 Z415 65),(R u71 Z2018 71),(R (R Z4774 u12 12) u76 76),(R Z6827 u52 52)⟩,⟨(R u65 Z847 65),(R u126 Z2394 126),Z4949,(R Z7547 u104 104)⟩,⟨(R u88 (R u71 Z1161 71) 88),(R u126 (R u121 Z2992 121) 126),(R (R Z5374 u45 45) u109 109),(R u88 (R u71 Z1161 71) 88)⟩,⟨(R u65 Z1692 65),Z3763,Z6264,(R u65 Z1692 65)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1802,Z3830,(R Z6492 u55 55)⟩,⟨(R (R Z515 u3 3) u12 12),Z2173,(R (R Z4806 u12 12) u76 76),Z6893⟩,⟨(R u51 Z926 51),(R (R (R (R u50 (R Z2582 u49 49) 50) u52 52) u54 54) u58 58),Z5079,(R Z7798 u104 104)⟩,⟨Z1288,Z3326,(R (R Z5551 u45 45) u109 109),Z1288⟩⟩,⟨⟨(R u65 Z69 65),(R (R u36 Z1839 36) u52 52),Z3877,(R Z6680 u104 104)⟩,⟨Z652,Z2236,(R (R Z4865 u12 12) u76 76),Z7087⟩,⟨(R u88 Z1009 88),(R u126 Z2818 126),Z5206,(R u88 Z1009 88)⟩,⟨(R (R Z1388 u92 92) u95 95),Z3427,Z5980,(R (R Z1388 u92 92) u95 95)⟩⟩,⟨⟨(R u71 Z330 71),(R Z1973 u104 104),(R (R Z4753 u12 12) u76 76),(R Z6774 u104 104)⟩,⟨(R u71 Z742 71),Z2271,Z4910,(R Z7270 u52 52)⟩,⟨(R (R Z1098 u24 24) u54 54),(R u121 Z2949 121),Z5316,(R (R Z1098 u24 24) u54 54)⟩,⟨(R (R Z1496 u94 94) u95 95),Z3653,(R Z6100 u55 55),(R (R Z1496 u94 94) u95 95)⟩⟩,⟨⟨(R u65 Z424 65),(R u71 Z2023 71),(R (R Z4781 u12 12) u76 76),Z6856⟩,⟨(R u65 Z854 65),(R Z2423 u45 45),Z4957,(R Z7601 u95 95)⟩,⟨(R u96 (R u88 Z1213 88) 96),(R u121 Z3048 121),Z5387,(R u96 (R u88 Z1213 88) 96)⟩,⟨(R u65 Z1700 65),Z3780,(R Z6288 u52 52),(R u65 Z1700 65)⟩⟩⟩,⟨⟨⟨Z35,(R (R (R Z1816 u67 67) u100 100) u115 115),Z3854,(R Z6592 u95 95)⟩,⟨(R (R Z543 u67 67) u76 76),Z2183,(R (R (R (R Z4818 u12 12) u45 45) u76 76) u109 109),(R Z6899 u52 52)⟩,⟨(R (R Z967 u67 67) u115 115),(R (R (R (R u51 (R Z2635 u49 49) 51) u52 52) u55 55) u59 59),Z5091,(R Z7808 u104 104)⟩,⟨(R u28 Z1302 28),Z3351,Z5736,(R u28 Z1302 28)⟩⟩,⟨⟨(R (R (R Z188 u67 67) u72 72) u76 76),Z1898,Z3882,(R Z6708 u55 55)⟩,⟨(R u80 Z691 80),Z2240,(R (R Z4873 u12 12) u76 76),Z7148⟩,⟨Z1023,(R (R Z2874 u115 115) u117 117),Z5228,Z1023⟩,⟨(R (R Z1392 u92 92) u95 95),Z3501,Z6004,(R (R Z1392 u92 92) u95 95)⟩⟩,⟨⟨(R u7 Z335 7),Z1977,(R (R (R (R Z4760 u12 12) u45 45) u76 76) u109 109),(R Z6801 u104 104)⟩,⟨(R u96 (R u80 Z800 80) 96),(R (R Z2292 u76 76) u100 100),Z4922,(R Z7367 u95 95)⟩,⟨(R u88 Z1114 88),(R u121 Z2956 121),Z5330,(R u88 Z1114 88)⟩,⟨(R u62 Z1518 62),Z3677,Z6188,(R u62 Z1518 62)⟩⟩,⟨⟨Z472,Z2044,(R (R Z4788 u12 12) u76 76),Z6860⟩,⟨(R u50 Z879 50),(R (R Z2450 u109 109) u127 127),Z4976,(R Z7613 u104 104)⟩,⟨(R u96 (R u88 Z1223 88) 96),Z3105,(R (R Z5423 u45 45) u109 109),(R u96 (R u88 Z1223 88) 96)⟩,⟨(R u36 Z1723 36),Z3786,Z6404,(R u36 Z1723 36)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),(R (R Z1759 u100 100) u114 114),Z3805,(R Z6448 u55 55)⟩,⟨Z486,(R u121 Z2117 121),(R (R Z4796 u12 12) u76 76),(R Z6867 u52 52)⟩,⟨Z904,(R (R (R Z2477 u16 16) u46 46) u64 64),Z5058,(R Z7668 u104 104)⟩,⟨(R u121 Z1265 121),(R (R u62 (R (R (R (R Z3194 u46 46) u54 54) u58 58) u61 61) 62) u64 64),(R (R Z5473 u45 45) u109 109),(R u121 Z1265 121)⟩⟩,⟨⟨(R u65 Z62 65),(R u36 Z1823 36),Z3862,Z6632⟩,⟨(R (R Z625 u5 5) u45 45),Z2189,(R (R (R (R Z4851 u12 12) u45 45) u76 76) u109 109),(R Z6957 u52 52)⟩,⟨Z973,(R (R (R Z2716 u100 100) u114 114) u115 115),Z5193,(R (R Z7817 u52 52) u55 55)⟩,⟨(R Z1339 u94 94),Z3382,(R (R Z5820 u45 45) u109 109),(R Z1339 u94 94)⟩⟩,⟨⟨Z267,Z1925,(R (R Z4734 u12 12) u76 76),(R Z6722 u95 95)⟩,⟨(R u7 Z720 7),Z2248,(R (R Z4886 u12 12) u76 76),(R Z7226 u55 55)⟩,⟨(R (R Z1072 u69 69) u117 117),(R (R (R (R (R Z2900 u24 24) u52 52) u54 54) u55 55) u64 64),Z5270,(R (R Z1072 u69 69) u117 117)⟩,⟨(R u28 Z1409 28),Z3570,(R Z6028 u55 55),(R u28 Z1409 28)⟩⟩,⟨⟨(R u1 Z398 1),(R u7 Z1992 7),(R (R Z4769 u12 12) u76 76),(R Z6813 u104 104)⟩,⟨(R u65 Z840 65),(R u126 Z2390 126),Z4938,(R Z7499 u52 52)⟩,⟨(R u7 Z1143 7),(R u121 Z2962 121),Z5366,(R u7 Z1143 7)⟩,⟨(R Z1574 u32 32),Z3756,(R Z6232 u55 55),(R Z1574 u32 32)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R (R Z1764 u100 100) u114 114),Z3827,Z6472⟩,⟨(R Z492 u76 76),(R (R Z2157 u46 46) u58 58),(R (R Z4803 u12 12) u76 76),(R (R Z6876 u52 52) u104 104)⟩,⟨(R Z914 u114 114),(R (R Z2501 u104 104) u128 128),Z5073,(R (R Z7774 u52 52) u95 95)⟩,⟨(R u121 Z1274 121),(R (R u126 (R Z3210 u94 94) 126) u128 128),(R (R Z5534 u45 45) u109 109),(R u121 Z1274 121)⟩⟩,⟨⟨(R u65 Z66 65),(R u36 Z1831 36),Z3874,(R Z6656 u104 104)⟩,⟨(R (R Z649 u69 69) u109 109),Z2223,(R (R Z4859 u12 12) u76 76),(R Z7014 u52 52)⟩,⟨(R u88 Z1002 88),(R (R (R (R u53 (R Z2741 u49 49) 53) u54 54) u55 55) u61 61),(R (R Z5200 u45 45) u109 109),(R Z7828 u52 52)⟩,⟨(R u28 Z1347 28),Z3422,Z5964,(R u28 Z1347 28)⟩⟩,⟨⟨(R (R Z296 u69 69) u72 72),(R (R Z1950 u46 46) u54 54),(R (R Z4744 u12 12) u76 76),Z6734⟩,⟨(R u80 (R u71 Z733 71) 80),(R u36 Z2256 36),Z4905,(R (R Z7264 u55 55) u95 95)⟩,⟨Z1076,(R u88 Z2917 88),(R (R Z5289 u45 45) u109 109),Z1076⟩,⟨Z1461,Z3609,Z6076,Z1461⟩⟩,⟨⟨(R u65 Z418 65),(R u71 Z2019 71),(R (R Z4775 u12 12) u76 76),(R Z6828 u55 55)⟩,⟨(R u65 Z849 65),(R Z2396 u109 109),Z4950,Z7548⟩,⟨(R u88 (R u71 Z1165 71) 88),(R u126 (R u121 Z2997 121) 126),Z5375,(R u88 (R u71 Z1165 71) 88)⟩,⟨(R u65 Z1694 65),Z3775,Z6268,(R u65 Z1694 65)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z1813 u67 67) u100 100),Z3831,(R Z6576 u95 95)⟩,⟨(R Z519 u3 3),Z2175,(R (R Z4810 u12 12) u76 76),Z6894⟩,⟨(R Z938 u3 3),(R (R (R u50 (R Z2585 u49 49) 50) u54 54) u58 58),(R (R Z5080 u45 45) u109 109),Z7799⟩,⟨(R u28 Z1291 28),Z3331,(R (R Z5563 u45 45) u109 109),(R u28 Z1291 28)⟩⟩,⟨⟨(R u65 Z70 65),(R (R u36 Z1842 36) u52 52),Z3878,(R (R Z6684 u52 52) u104 104)⟩,⟨(R u80 Z679 80),Z2237,(R (R Z4866 u12 12) u76 76),Z7091⟩,⟨Z1012,(R (R Z2821 u114 114) u117 117),Z5213,Z1012⟩,⟨(R (R Z1389 u92 92) u95 95),Z3428,Z5984,(R (R Z1389 u92 92) u95 95)⟩⟩,⟨⟨(R u71 Z331 71),(R Z1974 u104 104),(R (R Z4757 u12 12) u76 76),(R Z6777 u52 52)⟩,⟨(R u71 Z749 71),Z2274,Z4914,(R Z7278 u104 104)⟩,⟨(R u88 Z1103 88),(R u121 Z2950 121),Z5317,(R u88 Z1103 88)⟩,⟨(R u62 Z1507 62),Z3656,(R Z6136 u95 95),(R u62 Z1507 62)⟩⟩,⟨⟨Z440,(R Z2024 u104 104),(R (R Z4782 u12 12) u76 76),Z6857⟩,⟨(R u65 Z856 65),Z2432,Z4959,Z7605⟩,⟨(R u96 (R u88 Z1217 88) 96),(R u121 Z3060 121),(R (R Z5394 u45 45) u109 109),(R u96 (R u88 Z1217 88) 96)⟩,⟨(R u65 Z1701 65),Z3782,(R Z6292 u55 55),(R u65 Z1701 65)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z1817 u67 67) u115 115),Z3858,(R (R Z6596 u52 52) u95 95)⟩,⟨(R (R Z544 u67 67) u76 76),Z2185,(R (R Z4819 u12 12) u76 76),(R Z6900 u55 55)⟩,⟨(R (R Z968 u67 67) u115 115),(R (R (R u51 (R Z2637 u49 49) 51) u52 52) u59 59),Z5138,(R Z7809 u104 104)⟩,⟨(R Z1313 u58 58),Z3355,Z5750,(R Z1313 u58 58)⟩⟩,⟨⟨(R (R (R (R Z189 u67 67) u72 72) u76 76) u100 100),(R (R (R Z1921 u69 69) u109 109) u117 117),Z3883,(R (R Z6712 u52 52) u55 55)⟩,⟨(R Z703 u94 94),Z2241,(R (R Z4874 u12 12) u76 76),(R Z7158 u104 104)⟩,⟨(R u53 Z1027 53),(R (R Z2875 u117 117) u127 127),Z5232,(R u53 Z1027 53)⟩,⟨(R Z1393 u95 95),Z3503,Z6008,(R Z1393 u95 95)⟩⟩,⟨⟨(R u7 Z338 7),(R u7 Z1981 7),(R (R Z4761 u12 12) u76 76),Z6802⟩,⟨(R u80 (R (R Z806 u72 72) u76 76) 80),(R (R Z2293 u76 76) u100 100),Z4923,(R Z7375 u52 52)⟩,⟨(R u88 Z1115 88),(R u121 Z2957 121),(R (R Z5332 u45 45) u109 109),(R u88 Z1115 88)⟩,⟨(R u62 Z1519 62),Z3712,(R Z6200 u95 95),(R u62 Z1519 62)⟩⟩,⟨⟨Z476,(R u36 Z2047 36),(R (R Z4789 u12 12) u76 76),(R Z6861 u52 52)⟩,⟨(R u50 Z882 50),(R (R Z2451 u109 109) u127 127),Z5009,(R (R Z7625 u52 52) u104 104)⟩,⟨(R u96 (R u88 Z1226 88) 96),(R (R Z3119 u92 92) u128 128),Z5454,(R u96 (R u88 Z1226 88) 96)⟩,⟨(R u50 (R u36 Z1724 36) 50),Z3787,(R Z6416 u95 95),(R u50 (R u36 Z1724 36) 50)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z1760 u100 100),Z3806,(R Z6460 u95 95)⟩,⟨(R Z487 u76 76),(R u121 Z2119 121),(R (R Z4797 u12 12) u76 76),(R Z6869 u104 104)⟩,⟨Z907,(R (R (R Z2478 u16 16) u46 46) u64 64),Z5059,(R (R Z7680 u52 52) u104 104)⟩,⟨(R u121 Z1268 121),(R u126 Z3197 126),(R (R Z5481 u45 45) u109 109),(R u121 Z1268 121)⟩⟩,⟨⟨(R u65 Z63 65),(R u36 Z1825 36),Z3866,(R Z6636 u104 104)⟩,⟨Z628,Z2207,(R (R Z4852 u12 12) u76 76),Z6974⟩,⟨(R u28 Z978 28),(R (R Z2717 u100 100) u115 115),Z5194,(R Z7823 u104 104)⟩,⟨(R (R Z1340 u92 92) u94 94),Z3384,(R (R Z5821 u45 45) u109 109),(R (R Z1340 u92 92) u94 94)⟩⟩,⟨⟨(R Z270 u5 5),Z1928,(R (R Z4735 u12 12) u76 76),Z6723⟩,⟨(R u7 Z722 7),(R u36 Z2250 36),(R (R Z4887 u12 12) u76 76),(R Z7257 u95 95)⟩,⟨(R (R Z1073 u69 69) u117 117),(R (R (R (R Z2904 u24 24) u52 52) u54 54) u64 64),Z5274,(R (R Z1073 u69 69) u117 117)⟩,⟨(R (R u28 (R Z1415 u12 12) 28) u32 32),Z3583,Z6036,(R (R u28 (R Z1415 u12 12) 28) u32 32)⟩⟩,⟨⟨(R u1 Z404 1),(R u7 Z1995 7),(R (R Z4770 u12 12) u76 76),(R Z6816 u52 52)⟩,⟨(R u65 Z843 65),(R u126 Z2391 126),(R (R Z4944 u45 45) u109 109),Z7539⟩,⟨(R u7 Z1146 7),(R u121 Z2963 121),Z5370,(R u7 Z1146 7)⟩,⟨(R u1 Z1672 1),Z3759,Z6244,(R u1 Z1672 1)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z1765,Z3828,(R Z6476 u104 104)⟩,⟨Z493,(R (R Z2162 u46 46) u58 58),(R (R Z4804 u12 12) u76 76),(R Z6879 u52 52)⟩,⟨(R Z916 u114 114),(R (R (R Z2556 u114 114) u115 115) u117 117),Z5074,(R (R Z7792 u52 52) u95 95)⟩,⟨(R u121 Z1276 121),(R (R u63 (R (R (R Z3232 u55 55) u59 59) u61 61) 63) u64 64),Z5535,(R u121 Z1276 121)⟩⟩,⟨⟨(R u65 Z67 65),(R u36 Z1833 36),Z3875,Z6664⟩,⟨(R (R Z650 u69 69) u109 109),Z2224,(R (R (R (R Z4860 u12 12) u45 45) u76 76) u109 109),(R Z7017 u104 104)⟩,⟨(R u88 Z1003 88),(R u126 Z2812 126),Z5201,(R (R Z7844 u52 52) u104 104)⟩,⟨(R u28 Z1349 28),Z3424,Z5968,(R u28 Z1349 28)⟩⟩,⟨⟨(R (R Z297 u69 69) u72 72),(R Z1971 u104 104),(R (R Z4751 u12 12) u76 76),(R Z6755 u95 95)⟩,⟨(R u80 (R u71 Z736 71) 80),(R u36 Z2259 36),Z4906,Z7266⟩,⟨Z1081,(R (R Z2925 u104 104) u128 128),(R (R Z5290 u45 45) u109 109),Z1081⟩,⟨(R Z1469 u61 61),Z3611,(R Z6084 u104 104),(R Z1469 u61 61)⟩⟩,⟨⟨(R u65 Z421 65),(R u71 Z2021 71),(R (R (R (R Z4776 u12 12) u45 45) u76 76) u109 109),(R (R Z6851 u95 95) u104 104)⟩,⟨(R u65 Z851 65),Z2401,Z4955,(R Z7557 u104 104)⟩,⟨(R u71 Z1167 71),(R u126 (R u121 Z2998 121) 126),Z5379,(R u71 Z1167 71)⟩,⟨(R u65 Z1695 65),Z3776,(R Z6276 u104 104),(R u65 Z1695 65)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R Z1814 u67 67) u100 100) u115 115),Z3833,(R Z6580 u95 95)⟩,⟨(R (R Z540 u67 67) u76 76),Z2177,(R (R Z4811 u12 12) u76 76),Z6895⟩,⟨(R Z964 u67 67),(R (R (R (R u50 Z2586 50) u52 52) u54 54) u58 58),Z5081,Z7800⟩,⟨(R u28 Z1299 28),Z3335,Z5569,(R u28 Z1299 28)⟩⟩,⟨⟨(R u65 Z71 65),Z1871,Z3880,(R (R Z6688 u55 55) u104 104)⟩,⟨(R u80 Z680 80),Z2238,(R (R (R (R Z4868 u12 12) u45 45) u76 76) u109 109),Z7146⟩,⟨(R u88 Z1015 88),(R (R (R Z2872 u115 115) u117 117) u127 127),(R (R Z5214 u45 45) u109 109),(R u88 Z1015 88)⟩,⟨(R (R Z1390 u92 92) u95 95),Z3443,(R Z5996 u95 95),(R (R Z1390 u92 92) u95 95)⟩⟩,⟨⟨(R u71 Z332 71),Z1975,(R (R Z4758 u12 12) u76 76),Z6798⟩,⟨(R u96 (R u80 Z787 80) 96),Z2280,Z4918,(R (R Z7285 u52 52) u104 104)⟩,⟨(R u88 Z1105 88),(R u121 Z2954 121),Z5318,(R u88 Z1105 88)⟩,⟨(R u62 Z1509 62),Z3658,Z6144,(R u62 Z1509 62)⟩⟩,⟨⟨Z459,(R u36 Z2041 36),(R (R Z4784 u12 12) u76 76),(R Z6858 u104 104)⟩,⟨Z864,Z2434,Z4963,(R Z7607 u104 104)⟩,⟨(R u96 (R u88 Z1219 88) 96),Z3071,(R (R Z5395 u45 45) u109 109),(R u96 (R u88 Z1219 88) 96)⟩,⟨Z1706,Z3783,(R Z6368 u95 95),Z1706⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u36 Z1819 36),Z3859,(R (R Z6600 u55 55) u95 95)⟩,⟨Z599,Z2186,(R (R Z4824 u12 12) u76 76),Z6909⟩,⟨(R (R Z969 u67 67) u115 115),Z2710,Z5141,(R (R Z7810 u52 52) u104 104)⟩,⟨Z1322,Z3357,Z5758,Z1322⟩⟩,⟨⟨(R (R (R Z190 u67 67) u72 72) u100 100),(R (R (R Z1922 u69 69) u109 109) u117 117),Z3884,Z6713⟩,⟨Z705,Z2242,(R (R (R (R Z4876 u12 12) u45 45) u76 76) u109 109),(R Z7179 u95 95)⟩,⟨(R u53 Z1032 53),(R (R (R Z2877 u115 115) u117 117) u127 127),Z5258,(R u53 Z1032 53)⟩,⟨(R u28 Z1396 28),Z3505,(R Z6012 u104 104),(R u28 Z1396 28)⟩⟩,⟨⟨(R u7 Z341 7),(R u7 Z1984 7),(R (R Z4765 u12 12) u76 76),(R Z6804 u52 52)⟩,⟨Z811,(R (R Z2294 u76 76) u100 100),Z4930,(R (R Z7390 u52 52) u104 104)⟩,⟨(R u88 Z1118 88),(R u121 Z2959 121),Z5333,(R u88 Z1118 88)⟩,⟨(R u62 Z1520 62),Z3713,Z6208,(R u62 Z1520 62)⟩⟩,⟨⟨Z483,(R u36 Z2048 36),(R (R Z4790 u12 12) u76 76),(R Z6864 u104 104)⟩,⟨Z892,(R (R Z2453 u109 109) u127 127),(R (R Z5021 u45 45) u109 109),(R Z7628 u52 52)⟩,⟨(R u88 (R Z1231 u72 72) 88),(R (R Z3120 u92 92) u128 128),Z5455,(R u88 (R Z1231 u72 72) 88)⟩,⟨(R u50 (R u36 Z1726 36) 50),Z3789,Z6424,(R u50 (R u36 Z1726 36) 50)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z1761 u100 100) u114 114),Z3823,Z6464⟩,⟨(R Z488 u76 76),(R u121 Z2125 121),(R (R Z4799 u12 12) u76 76),(R Z6874 u104 104)⟩,⟨(R Z912 u114 114),(R u80 Z2487 80),(R (R Z5065 u45 45) u109 109),(R Z7683 u52 52)⟩,⟨(R u121 Z1270 121),(R u126 Z3198 126),(R (R Z5485 u45 45) u109 109),(R u121 Z1270 121)⟩⟩,⟨⟨(R u65 Z64 65),(R u36 Z1827 36),Z3868,Z6644⟩,⟨Z631,(R Z2210 u59 59),(R (R Z4856 u12 12) u76 76),(R Z6977 u104 104)⟩,⟨(R u28 Z984 28),(R (R Z2718 u100 100) u114 114),Z5198,(R Z7824 u104 104)⟩,⟨Z1341,Z3385,Z5850,Z1341⟩⟩,⟨⟨(R (R Z294 u69 69) u72 72),Z1931,(R (R Z4736 u12 12) u76 76),Z6725⟩,⟨(R u7 Z723 7),(R u36 Z2253 36),(R (R Z4901 u12 12) u76 76),(R Z7261 u95 95)⟩,⟨(R (R Z1074 u69 69) u117 117),(R u88 Z2908 88),(R (R Z5277 u45 45) u109 109),(R (R Z1074 u69 69) u117 117)⟩,⟨(R (R u28 Z1416 28) u32 32),Z3585,Z6056,(R (R u28 Z1416 28) u32 32)⟩⟩,⟨⟨(R u1 Z405 1),(R u71 Z2016 71),(R (R Z4773 u12 12) u76 76),(R Z6824 u104 104)⟩,⟨(R u65 Z845 65),(R u126 Z2393 126),Z4945,(R Z7541 u104 104)⟩,⟨(R u88 (R u71 Z1158 71) 88),(R u121 Z2964 121),Z5373,(R u88 (R u71 Z1158 71) 88)⟩,⟨(R u65 Z1689 65),Z3762,(R Z6260 u95 95),(R u65 Z1689 65)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u51 (R u36 Z1773 36) 51),Z3829,Z6484⟩,⟨(R (R Z514 u3 3) u12 12),Z2166,(R (R (R (R Z4805 u12 12) u45 45) u76 76) u109 109),(R (R Z6883 u52 52) u55 55)⟩,⟨Z917,(R (R (R (R u50 (R Z2581 u49 49) 50) u52 52) u54 54) u58 58),Z5077,(R (R (R Z7796 u52 52) u55 55) u95 95)⟩,⟨(R u121 Z1277 121),(R (R u63 (R (R (R Z3233 u55 55) u59 59) u61 61) 63) u64 64),Z5544,(R u121 Z1277 121)⟩⟩,⟨⟨(R u65 Z68 65),(R u36 Z1836 36),Z3876,(R Z6672 u55 55)⟩,⟨(R (R Z651 u69 69) u109 109),Z2233,(R (R Z4861 u12 12) u76 76),(R (R Z7029 u52 52) u104 104)⟩,⟨(R u88 Z1008 88),(R u126 Z2813 126),Z5205,(R (R (R Z7848 u52 52) u55 55) u104 104)⟩,⟨Z1358,Z3425,Z5976,Z1358⟩⟩,⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),(R Z1972 u104 104),(R (R Z4752 u12 12) u76 76),(R Z6762 u52 52)⟩,⟨(R u80 (R u71 Z740 71) 80),Z2269,Z4907,(R Z7267 u104 104)⟩,⟨Z1082,(R (R (R (R u57 (R Z2948 u49 49) 57) u58 58) u59 59) u61 61),Z5295,Z1082⟩,⟨(R (R Z1495 u94 94) u95 95),Z3620,Z6092,(R (R Z1495 u94 94) u95 95)⟩⟩,⟨⟨(R u65 Z422 65),(R u71 Z2022 71),(R (R Z4777 u12 12) u76 76),(R (R Z6854 u52 52) u95 95)⟩,⟨(R u65 Z853 65),(R u63 Z2407 63),Z4956,(R Z7562 u52 52)⟩,⟨(R u96 (R u88 Z1210 88) 96),(R u121 Z3047 121),(R (R Z5382 u45 45) u109 109),(R u96 (R u88 Z1210 88) 96)⟩,⟨(R u65 Z1698 65),Z3778,Z6284,(R u65 Z1698 65)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R Z1815 u67 67) u100 100) u115 115),Z3839,(R (R Z6584 u95 95) u104 104)⟩,⟨(R (R Z541 u67 67) u76 76),Z2180,(R (R Z4815 u12 12) u76 76),(R Z6896 u104 104)⟩,⟨(R (R Z966 u67 67) u115 115),(R (R (R (R u51 (R Z2634 u49 49) 51) u52 52) u55 55) u59 59),Z5085,(R Z7801 u52 52)⟩,⟨(R u28 Z1300 28),Z3341,(R (R Z5717 u45 45) u109 109),(R u28 Z1300 28)⟩⟩,⟨⟨(R (R Z162 u3 3) u12 12),(R (R Z1893 u5 5) u45 45),Z3881,(R Z6700 u55 55)⟩,⟨(R u80 Z689 80),Z2239,(R (R Z4869 u12 12) u76 76),(R Z7147 u104 104)⟩,⟨(R Z1020 u92 92),(R (R (R Z2873 u115 115) u117 117) u127 127),Z5225,(R Z1020 u92 92)⟩,⟨(R Z1391 u92 92),Z3447,Z6000,(R Z1391 u92 92)⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u72 72),(R Z1976 u104 104),(R (R Z4759 u12 12) u76 76),Z6799⟩,⟨(R u96 (R u80 Z794 80) 96),(R (R Z2290 u76 76) u100 100),Z4921,(R Z7288 u52 52)⟩,⟨(R u88 Z1106 88),(R u121 Z2955 121),Z5324,(R u88 Z1106 88)⟩,⟨(R u62 Z1510 62),Z3663,Z6172,(R u62 Z1510 62)⟩⟩,⟨⟨(R Z464 u12 12),(R u36 Z2042 36),(R (R Z4785 u12 12) u76 76),Z6859⟩,⟨(R u50 Z877 50),(R (R Z2448 u109 109) u127 127),Z4972,(R Z7610 u52 52)⟩,⟨(R u88 Z1221 88),(R (R (R (R Z3092 u52 52) u58 58) u59 59) u64 64),Z5400,(R u88 Z1221 88)⟩,⟨Z1712,Z3784,(R Z6400 u55 55),Z1712⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u36 Z1820 36),Z3860,Z6604⟩,⟨(R Z620 u5 5),Z2187,(R (R Z4849 u12 12) u76 76),Z6911⟩,⟨Z970,(R (R (R Z2713 u100 100) u114 114) u115 115),Z5145,Z7812⟩,⟨(R (R Z1336 u92 92) u94 94),Z3372,(R (R Z5793 u45 45) u109 109),(R (R Z1336 u92 92) u94 94)⟩⟩,⟨⟨(R (R (R (R Z192 u67 67) u72 72) u76 76) u100 100),(R (R (R Z1923 u69 69) u109 109) u117 117),Z3885,Z6717⟩,⟨(R u7 Z716 7),(R u36 Z2244 36),(R (R (R (R Z4880 u12 12) u45 45) u76 76) u109 109),Z7185⟩,⟨(R Z1044 u5 5),Z2878,Z5268,(R Z1044 u5 5)⟩,⟨(R u28 Z1398 28),Z3519,Z6016,(R u28 Z1398 28)⟩⟩,⟨⟨Z387,(R u7 Z1986 7),(R (R Z4766 u12 12) u76 76),Z6810⟩,⟨(R u1 Z814 1),(R u126 Z2386 126),Z4934,(R Z7393 u52 52)⟩,⟨(R Z1127 u94 94),(R u121 Z2960 121),Z5337,(R Z1127 u94 94)⟩,⟨(R u63 Z1566 63),Z3722,(R Z6216 u104 104),(R u63 Z1566 63)⟩⟩,⟨⟨Z484,(R u57 Z2086 57),(R (R (R (R Z4791 u12 12) u45 45) u76 76) u109 109),Z6865⟩,⟨Z895,Z2454,(R (R Z5033 u45 45) u109 109),(R (R Z7632 u52 52) u55 55)⟩,⟨(R u57 Z1239 57),(R (R Z3123 u92 92) u128 128),(R (R Z5456 u45 45) u109 109),(R u57 Z1239 57)⟩,⟨Z1743,Z3801,Z6428,Z1743⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p13283 ok13283)
