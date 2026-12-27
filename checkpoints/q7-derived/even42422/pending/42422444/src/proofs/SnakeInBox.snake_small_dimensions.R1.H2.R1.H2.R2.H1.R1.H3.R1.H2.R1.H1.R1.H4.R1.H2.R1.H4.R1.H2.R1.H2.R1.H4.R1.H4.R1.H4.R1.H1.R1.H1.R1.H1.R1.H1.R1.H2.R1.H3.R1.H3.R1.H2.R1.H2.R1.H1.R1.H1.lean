import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1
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
private def s26353 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 12886007872) (lf 57349) (lf 57349)) (node (lf 12013838499) (lf 9150485882748046737466) (lf 12013838499) (lf 12013838499)) (node (lf 128106595131529) (lf 693635712381304852) (lf 128106595131529) (lf 128106595131529)) (lf 974965)) (node (node (lf 106507) (lf 1117012563415990362) (lf 106507) (lf 106507)) (node (lf 1062952877964951692) (lf 1117015860944044118) (lf 1062952877964951692) (lf 1062952877964951692)) (node (lf 123159329751240) (lf 909828289865531414) (lf 123159329751240) (lf 123159329751240)) (lf 3350935)) (node (node (lf 10134659219) (lf 12885426216) (lf 10134659219) (lf 10134659219)) (node (lf 135802102669463) (lf 1044917586049024008) (lf 135802102669463) (lf 135802102669463)) (node (lf 12913153249393756454942) (lf 1044926384021225508) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3375425)) (node (node (lf 15944730714125) (lf 125356808634426) (lf 15944730714125) (lf 15944730714125)) (node (lf 106115557171377) (lf 7674755336560062316552) (lf 106115557171377) (lf 106115557171377)) (node (lf 128108608643239) (lf 127556906319946) (lf 128108608643239) (lf 128108608643239)) (lf 3309935))) (node (node (node (lf 1597575) (lf 15033491552) (lf 1597575) (lf 1597575)) (node (lf 1368103) (lf 1026926274868248640) (lf 1368103) (lf 1368103)) (node (lf 981897982089117834) (lf 747678907909849108) (lf 981897982089117834) (lf 981897982089117834)) (lf 1728691)) (node (node (lf 253969) (lf 981870486713860124) (lf 253969) (lf 253969)) (node (lf 11745452199) (lf 891797396467007514) (lf 11745452199) (lf 11745452199)) (node (lf 14094467220) (lf 1071939182068957206) (lf 14094467220) (lf 14094467220)) (lf 3260687)) (node (node (lf 3691175955) (lf 864793387331960872) (lf 3691175955) (lf 3691175955)) (node (lf 136352328261814) (lf 7674566185375712411656) (lf 136352328261814) (lf 136352328261814)) (node (lf 12986944728738600517664) (lf 828755801064947750) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3457353)) (node (node (lf 2214846491) (lf 123158724870216) (lf 2214846491) (lf 2214846491)) (node (lf 15235342531) (lf 7010429357724455305228) (lf 15235342531) (lf 15235342531)) (node (lf 9076870068535266164902) (lf 1044949475913236548) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3506553))) (node (node (node (lf 2483200005) (lf 900819990092513334) (lf 2483200005) (lf 2483200005)) (node (lf 26940786647049) (lf 1008916274136924232) (lf 26940786647049) (lf 26940786647049)) (node (lf 12249052440094493409292) (lf 127553281654804) (lf 12249052440094493409292) (lf 12249052440094493409292)) (lf 16577781943)) (node (node (lf 1302663) (lf 7379535384781250838556) (lf 1302663) (lf 1302663)) (node (lf 12953460911) (lf 630578720528236552) (lf 12953460911) (lf 12953460911)) (node (lf 66526426882121) (lf 1044925284241145888) (lf 66526426882121) (lf 66526426882121)) (lf 3473693)) (node (node (lf 5972877321) (lf 5771984936) (lf 5972877321) (lf 5972877321)) (node (lf 12953559227) (lf 7674593206973476683784) (lf 12953559227) (lf 12953559227)) (node (lf 15772459235) (lf 7305793449980110340134) (lf 15772459235) (lf 15772459235)) (lf 3391835)) (node (node (lf 14966579355) (lf 15704342614) (lf 14966579355) (lf 14966579355)) (node (lf 47833655337027) (lf 7674539165976971395084) (lf 47833655337027) (lf 47833655337027)) (lf 13355992209000575549482) (lf 819740903148535836))) (node (node (node (lf 581639) (lf 109960223178824) (lf 581639) (lf 581639)) (node (lf 11879669901) (lf 125351037157452) (lf 11879669901) (lf 11879669901)) (node (lf 13893198023) (lf 6494001593950499291158) (lf 13893198023) (lf 13893198023)) (lf 1933500)) (node (node (lf 5436088337) (lf 1026906483658948636) (lf 5436088337) (lf 5436088337)) (node (lf 34638307680279) (lf 1044916486537379848) (lf 34638307680279) (lf 34638307680279)) (node (lf 122610245066907) (lf 1044939577892519968) (lf 122610245066907) (lf 122610245066907)) (lf 3457321)) (node (node (lf 87421711769747) (lf 105565330604086) (lf 87421711769747) (lf 87421711769747)) (node (lf 105015911309487) (lf 101164197281800) (lf 105015911309487) (lf 105015911309487)) (node (lf 130307766132933) (lf 7674737344151785357360) (lf 130307766132933) (lf 130307766132933)) (lf 3391845)) (node (node (lf 106113677893777) (lf 136355146301546) (lf 106113677893777) (lf 106113677893777)) (node (lf 48933703852103) (lf 127552744783884) (lf 48933703852103) (lf 48933703852103)) (lf 7449960527) (lf 119856096297000)))) (node (node (node (node (lf 155659) (lf 13422911560) (lf 155659) (lf 155659)) (node (lf 15235080355) (lf 1026922976333447226) (lf 15235080355) (lf 15235080355)) (node (lf 1044945627757707400) (lf 7231844334202947633172) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 974947)) (node (node (lf 1155211) (lf 1035951068658057312) (lf 1155211) (lf 1155211)) (node (lf 4228259887) (lf 8412724223781565628506) (lf 4228259887) (lf 4228259887)) (node (lf 123159329702032) (lf 127555698081814) (lf 123159329702032) (lf 123159329702032)) (lf 3178761)) (node (node (lf 10403111059) (lf 14630469672) (lf 10403111059) (lf 10403111059)) (node (lf 135802505322647) (lf 828747002958528520) (lf 135802505322647) (lf 135802505322647)) (node (lf 123710025195679) (lf 792723700276658212) (lf 123710025195679) (lf 123710025195679)) (lf 3506497)) (node (node (lf 88521223397525) (lf 109964048269376) (lf 88521223397525) (lf 88521223397525)) (node (lf 869299194305118368) (lf 1044949471886704648) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 135805324288199) (lf 122058139484248) (lf 135805324288199) (lf 135805324288199)) (lf 3482023))) (node (node (node (lf 1335443) (lf 15301640203) (lf 1335443) (lf 1335443)) (node (lf 88859811120685952419553286) (lf 8265123235300205346880) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 8634058124478159274122) (lf 7674638249566820237332) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 2023543)) (node (node (lf 385031) (lf 100066027552796) (lf 385031) (lf 385031)) (node (lf 16040452263) (lf 87969185333280) (lf 16040452263) (lf 16040452263)) (node (lf 52232775720983) (lf 7674566195271317061658) (lf 52232775720983) (lf 52232775720983)) (lf 3227927)) (node (node (lf 5838921751) (lf 105558217064488) (lf 5838921751) (lf 5838921751)) (node (lf 32439015923739) (lf 6125057697579801018376) (lf 32439015923739) (lf 32439015923739)) (node (lf 123710025113761) (lf 7674638259462424887334) (lf 123710025113761) (lf 123710025113761)) (lf 3342667)) (node (node (lf 2080595991) (lf 136352864600136) (lf 2080595991) (lf 2080595991)) (node (lf 1613893) (lf 7674512144379207122956) (lf 1613893) (lf 1613893)) (node (lf 136904835915977) (lf 1044949476047454278) (lf 136904835915977) (lf 136904835915977)) (lf 3375485))) (node (node (node (lf 11074084997) (lf 1026920779927552054) (lf 11074084997) (lf 11074084997)) (node (lf 1333091880732491784) (lf 1117002666804428872) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 6376005711) (lf 6125039690877872898070) (lf 6376005711) (lf 6376005711)) (lf 1693419988264583256)) (node (node (lf 1695903) (lf 864776895462899740) (lf 1695903) (lf 1695903)) (node (lf 3959873587) (lf 5903624711100845686792) (lf 3959873587) (lf 3959873587)) (node (lf 6510288969) (lf 747685504979615776) (lf 6510288969) (lf 6510288969)) (lf 3277089)) (node (node (lf 5972959241) (lf 128649974612008) (lf 5972959241) (lf 5972959241)) (node (lf 12953559197) (lf 6494019600652427411464) (lf 12953559197) (lf 12953559197)) (node (lf 15504007363) (lf 891803991590617126) (lf 15504007363) (lf 15504007363)) (lf 3539291)) (node (node (lf 1318945) (lf 126458467762266) (lf 1318945) (lf 1318945)) (node (lf 98530627489893313900199942) (lf 7305631306099873546252) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 131407411962059) (lf 1105960))) (node (node (node (lf 1630343) (lf 123151745384455) (lf 1630343) (lf 1630343)) (node (lf 15906201741) (lf 1035947767908483148) (lf 15906201741) (lf 15906201741)) (node (lf 16040714439) (lf 747680007421476886) (lf 16040714439) (lf 16040714439)) (lf 16040845503)) (node (node (lf 11879456909) (lf 1026906483659030556) (lf 11879456909) (lf 11879456909)) (node (lf 11437512784544503578662) (lf 6051207670890045292552) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 122060489179290) (lf 891800693055733792) (lf 122060489179290) (lf 122060489179290)) (lf 3260715)) (node (node (lf 120407060603027) (lf 119858981978166) (lf 120407060603027) (lf 120407060603027)) (node (lf 12819325087) (lf 855758701897170952) (lf 12819325087) (lf 12819325087)) (node (lf 1062977070778040516) (lf 8191291214212866113584) (lf 1062977070778040516) (lf 1062977070778040516)) (lf 3539301)) (node (node (lf 864779649745649808) (lf 8633977046484216512566) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 44535120437257) (lf 6124994653782087483412) (lf 44535120437257) (lf 44535120437257)) (lf 13503516619794991923246) (lf 126453166161960)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1138764) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1351717) (lf 9150566947541339553850) (lf 1351717) (lf 1351717)) (node (lf 58829174317131) (lf 6125057704176870785044) (lf 58829174317131) (lf 58829174317131)) (lf 811059)) (node (node (lf 1155085) (lf 1053968765970890854) (lf 1155085) (lf 1155085)) (node (lf 7449468971) (lf 8486529217773582450784) (lf 7449468971) (lf 7449468971)) (node (lf 1794259) (lf 7674737329858134196246) (lf 1794259) (lf 1794259)) (lf 3195149)) (node (node (lf 14161240211) (lf 15704342568) (lf 14161240211) (lf 14161240211)) (node (lf 9076626847213796245654) (lf 693629115311538184) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14967070879) (lf 855774095059959844) (lf 14967070879) (lf 14967070879)) (lf 3195205)) (node (node (lf 88521223348365) (lf 123158187999296) (lf 88521223348365) (lf 88521223348365)) (node (lf 5033730115) (lf 5534689831825006821388) (lf 5033730115) (lf 5033730115)) (node (lf 127008828350631) (lf 7674737351848366751806) (lf 127008828350631) (lf 127008828350631)) (lf 3391859))) (node (node (node (lf 1089541) (lf 15704342535) (lf 1089541) (lf 1089541)) (node (lf 819750800901554310) (lf 8634103152771341254720) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 51132458688581) (lf 855765298966937620) (lf 51132458688581) (lf 51132458688581)) (lf 7986798679)) (node (node (lf 1187979) (lf 10469605404) (lf 1187979) (lf 1187979)) (node (lf 35737416622121) (lf 936857582399258694) (lf 35737416622121) (lf 35737416622121)) (node (lf 65427317907527) (lf 127555698114586) (lf 65427317907527) (lf 65427317907527)) (lf 3490073)) (node (node (lf 100065692762246) (lf 1053947873035026472) (lf 100065692762246) (lf 100065692762246)) (node (lf 105015911276715) (lf 7674584199774221926408) (lf 105015911276715) (lf 105015911276715)) (node (lf 123709957996704) (lf 882806693175001126) (lf 123709957996704) (lf 123709957996704)) (lf 3178833)) (node (node (lf 6375596055) (lf 15301640268) (lf 6375596055) (lf 6375596055)) (node (lf 11953832472922519257092) (lf 8781316788803793485836) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 128108541542600) (lf 936859779073704010) (lf 128108541542600) (lf 128108541542600)) (lf 3473789))) (node (node (node (lf 13221601413) (lf 1116992772475125814) (lf 13221601413) (lf 13221601413)) (node (lf 90068884532267569981440010) (lf 9150566955237920948296) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 7449731147) (lf 720658409657204758) (lf 7449731147) (lf 7449731147)) (lf 136905708339384)) (node (node (lf 1140957193) (lf 900805693153017884) (lf 1140957193) (lf 1140957193)) (node (lf 3959840787) (lf 6493920521460625080328) (lf 3959840787) (lf 3959840787)) (node (lf 1794139) (lf 7305703374689027883040) (lf 1794139) (lf 1794139)) (lf 3162407)) (node (node (lf 1269787) (lf 128649974693928) (lf 1269787) (lf 1269787)) (node (lf 35738356211743) (lf 7453277314084833198088) (lf 35738356211743) (lf 35738356211743)) (node (lf 8634112179769926238370) (lf 127554489614374) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3342687)) (node (node (lf 53328528777233) (lf 126458870415456) (lf 53328528777233) (lf 53328528777233)) (node (lf 8486430125394151096454) (lf 747674509863337996) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 1071986469458690218) (lf 105562176487464))) (node (node (node (lf 4899282953) (lf 136347495530507) (lf 4899282953) (lf 4899282953)) (node (lf 15906250893) (lf 1035951066443415628) (lf 15906250893) (lf 15906250893)) (node (lf 53331750395977) (lf 765694405930991638) (lf 53331750395977) (lf 53331750395977)) (lf 15973728446)) (node (node (lf 14026940553) (lf 9150566931048665137180) (lf 14026940553) (lf 14026940553)) (node (lf 105015777091763) (lf 828744803935240200) (lf 105015777091763) (lf 105015777091763)) (node (lf 6241869901) (lf 999887084515426336) (lf 6241869901) (lf 6241869901)) (lf 3408183)) (node (node (lf 6862900449933387776138) (lf 128655075131446) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1581121) (lf 882780299661443080) (lf 1581121) (lf 1581121)) (node (lf 56631493189671) (lf 891817192172601406) (lf 56631493189671) (lf 56631493189671)) (lf 3457383)) (node (node (lf 1008911880453079184) (lf 1026920777310191670) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 12101460473106039078920) (lf 7453160227091591118868) (lf 12101460473106039078920) (lf 12101460473106039078920)) (lf 16040911055) (lf 136348770959400)))) (node (node (node (node (lf 1335429) (lf 1138774) (lf 1335429) (lf 1335429)) (node (lf 10773348921001831055364) (lf 900825484362317888) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 99740291233317385788735498) (lf 6494001592850987663380) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 2023635)) (node (node (lf 9887797112474236461066) (lf 10469310492) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 11879702699) (lf 666609718516678668) (lf 11879702699) (lf 11879702699)) (node (lf 14698569875) (lf 8191291199919214952470) (lf 14698569875) (lf 14698569875)) (lf 3326221)) (node (node (lf 10537312403) (lf 1008906378532012072) (lf 10537312403) (lf 10537312403)) (node (lf 12886417590) (lf 828750301493461000) (lf 12886417590) (lf 12886417590)) (node (lf 53332690018337) (lf 1044949473765752868) (lf 53332690018337) (lf 53332690018337)) (lf 3227975)) (node (node (lf 846764701413228684) (lf 136352327729216) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 14161584323) (lf 6124985642184786214924) (lf 14161584323) (lf 14161584323)) (node (lf 9076870068535266394310) (lf 7674737355146901635140) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3408249))) (node (node (node (lf 4630585349) (lf 16644104312) (lf 4630585349) (lf 4630585349)) (node (lf 8486322024707295297670) (lf 1008916274136842312) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12249052440094493458500) (lf 909808494495481876) (lf 12249052440094493458500) (lf 12249052440094493458500)) (lf 16712130791)) (node (node (lf 1695889) (lf 125354795368476) (lf 1695889) (lf 1695889)) (node (lf 4362477609) (lf 5460866824533992112136) (lf 4362477609) (lf 4362477609)) (node (lf 103367511432038939215151126) (lf 6125057710773940551712) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3277083)) (node (node (lf 1543675913) (lf 1008916274136809512) (lf 1543675913) (lf 1543675913)) (node (lf 855787295844221082) (lf 828753600028393480) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 7181475939) (lf 101166210547750) (lf 7181475939) (lf 7181475939)) (lf 3359063)) (node (node (lf 12819112095) (lf 14630469718) (lf 12819112095) (lf 12819112095)) (node (lf 15369576645) (lf 1044917586317459468) (lf 15369576645) (lf 15369576645)) (node (lf 1925227) (lf 127558247759960) (lf 1925227) (lf 1925227)) (lf 9060401163))) (node (node (node (lf 1105927) (lf 105562176667712) (lf 1105927) (lf 1105927)) (node (lf 15771984035) (lf 9150611991234194735176) (lf 15771984035) (lf 15771984035)) (node (lf 14027448523) (lf 6125057705276382412822) (lf 14027448523) (lf 14027448523)) (lf 1007675)) (node (node (lf 2214731785) (lf 9150485866255372320796) (lf 2214731785) (lf 2214731785)) (node (lf 12550824099) (lf 7453151213295266594824) (lf 12550824099) (lf 12550824099)) (node (lf 104576584825608357357961242) (lf 891813892027105312) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3309863)) (node (node (lf 50031738724379) (lf 1053962166686400552) (lf 50031738724379) (lf 50031738724379)) (node (lf 12953575611) (lf 1044931879700398088) (lf 12953575611) (lf 12953575611)) (node (lf 1603345245796859940) (lf 909820589123387434) (lf 1603345245796859940) (lf 1603345245796859940)) (lf 3490145)) (node (node (lf 87046201075363972919820304) (lf 128658162139236) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 1646665) (lf 127555697999884) (lf 1646665) (lf 1646665)) (lf 1941739) (lf 9328754728))) (node (node (node (lf 900799099506311300) (lf 136348502523990) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1062952877965000868) (lf 1035947767908483158) (lf 1062952877965000868) (lf 1062952877965000868)) (node (lf 5436416017) (lf 792716003695263766) (lf 5436416017) (lf 5436416017)) (lf 3195139)) (node (node (lf 7674638256168252833928) (lf 9150593952646429409308) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 105015777091735) (lf 7453160220494521352200) (lf 105015777091735) (lf 105015777091735)) (node (lf 6241755165) (lf 7305658340891777351716) (lf 6241755165) (lf 6241755165)) (lf 3522875)) (node (node (lf 8043618172539877081226) (lf 12482871354) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 175926222913568) (lf 7674737322161552801800) (lf 175926222913568) (lf 175926222913568)) (node (lf 13208400242012121219110) (lf 108863999901766) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3457387)) (node (node (lf 2885984291) (lf 900822185827434554) (lf 2885984291) (lf 2885984291)) (node (lf 128107132035271) (lf 6125012668180596998164) (lf 128107132035271) (lf 128107132035271)) (lf 24696963152) (lf 12214951990))))) (node (node (node (node (node (lf 155653) (lf 12885426187) (lf 155653) (lf 155653)) (node (lf 15235063971) (lf 1008908577555447866) (lf 15235063971) (lf 15235063971)) (node (lf 128107132035209) (lf 8191048004439824875540) (lf 128107132035209) (lf 128107132035209)) (lf 958563)) (node (node (lf 221195) (lf 1117012562409111563) (lf 221195) (lf 221195)) (node (lf 1433647) (lf 1053967664244621398) (lf 1433647) (lf 1433647)) (node (lf 114912791167120) (lf 936849887629803542) (lf 114912791167120) (lf 114912791167120)) (lf 3482023)) (node (node (lf 10403094675) (lf 13422362664) (lf 10403094675) (lf 10403094675)) (node (lf 105015642841255) (lf 8781325793804024987656) (lf 105015642841255) (lf 105015642841255)) (node (lf 12913148743045081579550) (lf 7305703376888051138596) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3408193)) (node (node (lf 18143888187405) (lf 126456320278586) (lf 18143888187405) (lf 18143888187405)) (node (lf 106115557171361) (lf 909801897425715208) (lf 106115557171361) (lf 106115557171361)) (node (lf 135805726957799) (lf 114361558040656) (lf 135805726957799) (lf 135805726957799)) (lf 3408241))) (node (node (node (lf 1204363) (lf 15033171979) (lf 1204363) (lf 1204363)) (node (lf 56628540153895) (lf 981890277923536960) (lf 56628540153895) (lf 56628540153895)) (node (lf 1053955576127045770) (lf 1044926382947483668) (lf 1053955576127045770) (lf 1053955576127045770)) (lf 135255098540210)) (node (node (lf 385041) (lf 1008892084880736284) (lf 385041) (lf 385041)) (node (lf 12819226795) (lf 101165808181280) (lf 12819226795) (lf 12819226795)) (node (lf 14094467220) (lf 6125039693076896153626) (lf 14094467220) (lf 14094467220)) (lf 3293455)) (node (node (lf 5838659603) (lf 900822184887795752) (lf 5838659603) (lf 5838659603)) (node (lf 16644571321) (lf 720650713075810312) (lf 16644571321) (lf 16644571321)) (node (lf 12986944728738600452128) (lf 828759099599880230) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3490121)) (node (node (lf 2214846487) (lf 125357748158536) (lf 2214846487) (lf 2214846487)) (node (lf 14161633475) (lf 7231790286609372577804) (lf 14161633475) (lf 14161633475)) (node (lf 9076870067985174806694) (lf 127556502880324) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3539321))) (node (node (node (lf 4630814725) (lf 100064618446902) (lf 4630814725) (lf 4630814725)) (node (lf 1333091880732508196) (lf 1026930672914841672) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 1695823) (lf 6125012669280108625942) (lf 1695823) (lf 1695823)) (lf 2039929)) (node (node (lf 1433735) (lf 837755297698627612) (lf 1433735) (lf 1433735)) (node (lf 12953460881) (lf 1044912088490803208) (lf 12953460881) (lf 12953460881)) (node (lf 5973401673) (lf 6494001599448057430048) (lf 5973401673) (lf 5973401673)) (lf 3522845)) (node (node (lf 2214764553) (lf 119852807847976) (lf 2214764553) (lf 2214764553)) (node (lf 1548475) (lf 747672310840082440) (lf 1548475) (lf 1548475)) (node (lf 15369789635) (lf 7674728331454972461094) (lf 15369789635) (lf 15369789635)) (lf 3440987)) (node (node (lf 12819095703) (lf 16643981398) (lf 12819095703) (lf 12819095703)) (node (lf 56629748359235) (lf 6125039685380314759180) (lf 56629748359235) (lf 56629748359235)) (lf 13355992209000575352874) (lf 1026906486276390940))) (node (node (node (lf 1122439) (lf 1008916276754251848) (lf 1122439) (lf 1122439)) (node (lf 15906250923) (lf 126450683002956) (lf 15906250923) (lf 15906250923)) (node (lf 14966972619) (lf 828753600967917590) (lf 14966972619) (lf 14966972619)) (lf 16577847519)) (node (node (lf 5436219409) (lf 1053928081825824796) (lf 5436219409) (lf 5436219409)) (node (lf 34638307581975) (lf 8781316786604770230280) (lf 34638307581975) (lf 34638307581975)) (node (lf 122610245001371) (lf 7674728328156437577760) (lf 122610245001371) (lf 122610245001371)) (lf 3162411)) (node (node (lf 102815008792731) (lf 109963377180726) (lf 102815008792731) (lf 102815008792731)) (node (lf 105015911309471) (lf 127555697967112) (lf 105015911309471) (lf 105015911309471)) (node (lf 130307766132901) (lf 891809489148756016) (lf 130307766132901) (lf 130307766132901)) (lf 3424613)) (node (node (lf 123705863938193) (lf 7379562420672666271798) (lf 123705863938193) (lf 123705863938193)) (node (lf 44535120453641) (lf 1071933684510818316) (lf 44535120453641) (lf 44535120453641)) (lf 7449960495) (lf 123154362794024)))) (node (node (node (node (lf 286731) (lf 622599) (lf 286731) (lf 286731)) (node (lf 12013887651) (lf 1035930175722405946) (lf 12013887651) (lf 12013887651)) (node (lf 1044949476249747592) (lf 7305631310497920057364) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 974931)) (node (node (lf 1269899) (lf 1117015861950873696) (lf 1269899) (lf 1269899)) (node (lf 7449485359) (lf 8486511200076538052698) (lf 7449485359) (lf 7449485359)) (node (lf 1728595) (lf 855766398478565398) (lf 1728595) (lf 1728595)) (lf 3211529)) (node (node (lf 12013723795) (lf 15033172008) (lf 12013723795) (lf 12013723795)) (node (lf 7010591510958326464662) (lf 7305604282303086018568) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15101321423) (lf 8191147092427720228900) (lf 15101321423) (lf 15101321423)) (lf 3522881)) (node (node (lf 88521223397517) (lf 12885524544) (lf 88521223397517) (lf 88521223397517)) (node (lf 869299194305052832) (lf 999873890375893000) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 128108608413863) (lf 15570763864) (lf 128108608413863) (lf 128108608413863)) (lf 3506545))) (node (node (node (lf 1597587) (lf 15436144742) (lf 1597587) (lf 1597587)) (node (lf 88859811120685952352403462) (lf 8412697187890150195264) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 44535388921925) (lf 792714904183635988) (lf 44535388921925) (lf 44535388921925)) (lf 8121147495)) (node (node (lf 385055) (lf 102265050841116) (lf 385055) (lf 385055)) (node (lf 16040583343) (lf 909823889604427824) (lf 16040583343) (lf 16040583343)) (node (lf 48934106488855) (lf 828753601236353050) (lf 48934106488855) (lf 48934106488855)) (lf 3277079)) (node (node (lf 84023517546408279781031942) (lf 981890277923356712) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 11585104751532957909018) (lf 6493992579054663139336) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 15101313232) (lf 792724799788285990) (lf 15101313232) (lf 15101313232)) (lf 3391821)) (node (node (lf 4228112411) (lf 704588) (lf 4228112411) (lf 4228112411)) (node (lf 55530505150531) (lf 666609716570521612) (lf 55530505150531) (lf 55530505150531)) (node (lf 136904835899593) (lf 999907975236354118) (lf 136904835899593) (lf 136904835899593)) (lf 3391869))) (node (node (node (lf 13221568645) (lf 1035927979182309430) (lf 13221568645) (lf 13221568645)) (node (lf 1400875) (lf 8265123239698251857992) (lf 1400875) (lf 1400875)) (node (lf 7449747535) (lf 6493974572352735019030) (lf 7449747535) (lf 7449747535)) (lf 206716307144792)) (node (node (lf 1695919) (lf 8265006121918684200988) (lf 1695919) (lf 1695919)) (node (lf 3691405347) (lf 6051198663690790535176) (lf 3691405347) (lf 3691405347)) (node (lf 8120967257) (lf 1044926383752790048) (lf 8120967257) (lf 8120967257)) (lf 3178789)) (node (node (lf 1261056275651919880) (lf 119852807929896) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 1548445) (lf 828755799051681800) (lf 1548445) (lf 1548445)) (node (lf 15504007331) (lf 909818390100131878) (lf 15504007331) (lf 15504007331)) (lf 3162463)) (node (node (lf 4362346527) (lf 128657491050586) (lf 4362346527) (lf 4362346527)) (node (lf 98531217785703672605851654) (lf 7674566187574735667212) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 131407411962027) (lf 327691))) (node (node (node (lf 1122313) (lf 123154362794060) (lf 1122313) (lf 1122313)) (node (lf 12685025445) (lf 1053962166686400588) (lf 12685025445) (lf 12685025445)) (node (lf 16040845519) (lf 8191102048734865047574) (lf 16040845519) (lf 16040845519)) (lf 16510730462)) (node (node (lf 14026940557) (lf 1035913683047989276) (lf 14026940557) (lf 14026940557)) (node (lf 11437512784544503578646) (lf 6124994647185017716744) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 120410617757850) (lf 7674755349754201849888) (lf 120410617757850) (lf 120410617757850)) (lf 3309867)) (node (node (lf 120409073885339) (lf 123157516910646) (lf 120409073885339) (lf 120409073885339)) (node (lf 12819292335) (lf 7305793433487435923464) (lf 12819292335) (lf 12819292335)) (node (lf 1062977070778040484) (lf 999895880608448560) (lf 1062977070778040484) (lf 1062977070778040484)) (lf 3359079)) (node (node (lf 1008894837821505680) (lf 9150485880549023481910) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 48933166948361) (lf 6493929535256949604372) (lf 48933166948361) (lf 48933166948361)) (lf 16040943847) (lf 128651921014824)))) (node (node (node (node (lf 1106053) (lf 704519) (lf 1106053) (lf 1106053)) (node (lf 55528088969251) (lf 8412724206189379584058) (lf 55528088969251) (lf 55528088969251)) (node (lf 58829979623499) (lf 6493992585651732906004) (lf 58829979623499) (lf 58829979623499)) (lf 679987)) (node (node (lf 9887580933094851559428) (lf 1117019160485757030) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 4228243495) (lf 8634103170363527299168) (lf 4228243495) (lf 4228243495)) (node (lf 1728707) (lf 891795195497594902) (lf 1728707) (lf 1728707)) (lf 3244301)) (node (node (lf 7748434236364146507923) (lf 16643981352) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9076653869361651826838) (lf 6051252706886319079432) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1008928926708908190) (lf 7674737337554715590692) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3227973)) (node (node (lf 103914654638229) (lf 125357211287616) (lf 103914654638229) (lf 103914654638229)) (node (lf 5033746499) (lf 5682263784414951669772) (lf 5033746499) (lf 5033746499)) (node (lf 135805726941383) (lf 891817185730150462) (lf 135805726941383) (lf 135805726941383)) (lf 3424627))) (node (node (node (lf 872488965) (lf 15704580202) (lf 872488965) (lf 872488965)) (node (lf 1035923583015338118) (lf 9150611986836148224064) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 42336231399437) (lf 7674728321559367811092) (lf 42336231399437) (lf 42336231399437)) (lf 7986798647)) (node (node (lf 1187975) (lf 10469687324) (lf 1187975) (lf 1187975)) (node (lf 3288719401) (lf 936859781019861066) (lf 3288719401) (lf 3288719401)) (node (lf 52232641372183) (lf 891797394520850458) (lf 52232641372183) (lf 52232641372183)) (lf 3162395)) (node (node (lf 100066162565254) (lf 109956263641128) (lf 100066162565254) (lf 100066162565254)) (node (lf 105015911276699) (lf 738665111585325064) (lf 105015911276699) (lf 105015911276699)) (node (lf 15101198496) (lf 891813892429758502) (lf 15101198496) (lf 15101198496)) (lf 3211601)) (node (node (lf 6375858207) (lf 15435874380) (lf 6375858207) (lf 6375858207)) (node (lf 97926681079912863791333380) (lf 6493929530858903093260) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1117020816129425608) (lf 127556905533514) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3506557))) (node (node (node (lf 11074183301) (lf 1053944574500093963) (lf 11074183301) (lf 11074183301)) (node (lf 12550791339) (lf 8412724213885960978504) (lf 12550791339) (lf 12550791339)) (node (lf 6375989319) (lf 8191075027137100775446) (lf 6375989319) (lf 6375989319)) (lf 16712122552)) (node (node (lf 2214731789) (lf 8043681221830785957916) (lf 2214731789) (lf 2214731789)) (node (lf 12550856883) (lf 828743704423596040) (lf 12550856883) (lf 12550856883)) (node (lf 51133398212635) (lf 7674638256163890004000) (lf 51133398212635) (lf 51133398212635)) (lf 3211559)) (node (node (lf 32437673631771) (lf 1008926169741606952) (lf 32437673631771) (lf 32437673631771)) (node (lf 96111964126363120197550110) (lf 7674638242969750470664) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1876069) (lf 1071947978161979430) (lf 1876069) (lf 1876069)) (lf 3408225)) (node (node (lf 53330676293661) (lf 128657893703776) (lf 53330676293661) (lf 53330676293661)) (node (lf 1035937878814244998) (lf 1044926382410612748) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 1071986469458493610) (lf 109960223064104))) (node (node (node (lf 79791760605864921497911300) (lf 123154362794070) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 12684927117) (lf 1053965465221333068) (lf 12684927117) (lf 12684927117)) (node (lf 5436448841) (lf 7231916392896497319958) (lf 5436448841) (lf 5436448841)) (lf 135255903944894)) (node (node (lf 11879587985) (lf 8412724189696705167388) (lf 11879587985) (lf 11879587985)) (node (lf 101717107957927) (lf 7010438362724686807048) (lf 101717107957927) (lf 101717107957927)) (node (lf 6241869853) (lf 127554086961184) (lf 6241869853) (lf 6241869853)) (lf 3522871)) (node (node (lf 8043492070650799079562) (lf 136351656640566) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 175926223028272) (lf 8191237149027105013768) (lf 175926223028272) (lf 175926223028272)) (node (lf 61029808136231) (lf 936853188446388286) (lf 61029808136231) (lf 61029808136231)) (lf 3359083)) (node (node (lf 1008911880453062800) (lf 1035927976699150390) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 114912455614661) (lf 7674521155976508391444) (lf 114912455614661) (lf 114912455614661)) (lf 16040911023) (lf 12214255623)))) (node (node (node (node (lf 1597573) (lf 14630469643) (lf 1597573) (lf 1597573)) (node (lf 15369281699) (lf 8043681241621995257920) (lf 15369281699) (lf 15369281699)) (node (lf 120410416439491) (lf 828753600833699860) (lf 120410416439491) (lf 120410416439491)) (lf 2023603)) (node (node (lf 10537279629) (lf 837755296490520604) (lf 10537279629) (lf 10537279629)) (node (lf 11879702695) (lf 666609718919331852) (lf 11879702695) (lf 11879702695)) (node (lf 14161584277) (lf 1044949472826228758) (lf 14161584277) (lf 14161584277)) (lf 3162383)) (node (node (lf 10537312389) (lf 1026920777309929512) (lf 10537312389) (lf 10537312389)) (node (lf 136352328261814) (lf 7231844327605877866504) (lf 136352328261814) (lf 136352328261814)) (node (lf 53332689952801) (lf 999889283538681892) (lf 53332689952801) (lf 53332689952801)) (lf 3260743)) (node (node (lf 846763051944411276) (lf 13422395464) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 15235326147) (lf 6272559594774731063308) (lf 15235326147) (lf 15235326147)) (node (lf 9076870068535266394278) (lf 891820484265033796) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3424633))) (node (node (node (lf 1409392645) (lf 16643981323) (lf 1409392645) (lf 1409392645)) (node (lf 26940786663461) (lf 1026930672914759752) (lf 26940786663461) (lf 26940786663461)) (node (lf 12248998395249496195084) (lf 936830092259754004) (lf 12248998395249496195084) (lf 12248998395249496195084)) (lf 16712130743)) (node (node (lf 1302667) (lf 126454307012636) (lf 1302667) (lf 1302667)) (node (lf 3288670225) (lf 5534653800828964536328) (lf 3288670225) (lf 3288670225)) (node (lf 53332287348809) (lf 6493992592248802672672) (lf 53332287348809) (lf 53332287348809)) (lf 3293467)) (node (node (lf 5972877333) (lf 1026930672914726952) (lf 5972877333) (lf 5972877333)) (node (lf 855787295844155546) (lf 7231871349203642138632) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 7181492323) (lf 999900283486847014) (lf 7181492323) (lf 7181492323)) (lf 3424599)) (node (node (lf 14966595743) (lf 15033172054) (lf 14966595743) (lf 14966595743)) (node (lf 13490495621) (lf 6125012663782550487052) (lf 13490495621) (lf 13490495621)) (lf 61030076604459) (lf 10470088732))) (node (node (node (lf 73735) (lf 1008911878707740736) (lf 73735) (lf 73735)) (node (lf 15772115115) (lf 9150620998433449492552) (lf 15772115115) (lf 15772115115)) (node (lf 14027448519) (lf 6493992586751244533782) (lf 14027448519) (lf 14027448519)) (lf 1007709)) (node (node (lf 3288473609) (lf 85767678951452) (lf 3288473609) (lf 3288473609)) (node (lf 12550824083) (lf 7674512142180183867400) (lf 12550824083) (lf 12550824083)) (node (lf 104576584825608357357895706) (lf 936849888300892192) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3326247)) (node (node (lf 85231410240267290920763402) (lf 1035951066443415592) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12953575607) (lf 8781442887394336833544) (lf 12953575607) (lf 12953575607)) (node (lf 128108474425541) (lf 127554758049834) (lf 128108474425541) (lf 128108474425541)) (lf 3514795)) (node (node (lf 106113677910173) (lf 136354743648356) (lf 106113677910173) (lf 106113677910173)) (node (lf 44535120453701) (lf 7674737324360576057356) (lf 44535120453701) (lf 44535120453701)) (lf 1941733) (lf 9060401192))) (node (node (node (lf 109960357789828) (lf 136347495612427) (lf 109960357789828) (lf 109960357789828)) (node (lf 1062946280492531852) (lf 1053962166686400598) (lf 1062946280492531852) (lf 1062946280492531852)) (node (lf 101553310987325458780586000) (lf 8191147084731138834454) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 3227907)) (node (node (lf 1204243) (lf 9150611967044938924060) (lf 1204243) (lf 1204243)) (node (lf 135802505339063) (lf 7674521149379438624776) (lf 135802505339063) (lf 135802505339063)) (node (lf 1826911) (lf 7453232293481722200100) (lf 1826911) (lf 1826911)) (lf 3277119)) (node (node (lf 1286173) (lf 12482953274) (lf 1286173) (lf 1286173)) (node (lf 106115691389105) (lf 891787498916200456) (lf 106115691389105) (lf 106115691389105)) (node (lf 13208400242012120989734) (lf 999907981276201030) (lf 13208400242012120989734) (lf 13208400242012120989734)) (lf 3506539)) (node (node (lf 2886000675) (lf 8043681238323460374586) (lf 2886000675) (lf 2886000675)) (node (lf 128106595147913) (lf 7231817312605183361044) (lf 128106595147913) (lf 128106595147913)) (lf 24696963120) (lf 12483354682))))) (node (node (node (node (node (lf 286725) (lf 13422878792) (lf 286725) (lf 286725)) (node (lf 11476983971) (lf 1026922976333365306) (lf 11476983971) (lf 11476983971)) (node (lf 936859236700815496) (lf 6125039689778361270292) (lf 936859236700815496) (lf 936859236700815496)) (lf 958547)) (node (node (lf 352267) (lf 1026943867054456839) (lf 352267) (lf 352267)) (node (lf 3288719403) (lf 1117018059967332438) (lf 3288719403) (lf 3288719403)) (node (lf 123159329751184) (lf 101165136805910) (lf 123159329751184) (lf 123159329751184)) (lf 3514795)) (node (node (lf 12013707411) (lf 622632) (lf 12013707411) (lf 12013707411)) (node (lf 105015642841239) (lf 6125012661583527231496) (lf 105015642841239) (lf 105015642841239)) (node (lf 123710025195727) (lf 7453277329477995986980) (lf 123710025195727) (lf 123710025195727)) (lf 3440961)) (node (node (lf 10478164982626875818004) (lf 128655343566906) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 106115288670369) (lf 936823495189987336) (lf 106115288670369) (lf 106115288670369)) (node (lf 131407277777095) (lf 127557308973136) (lf 131407277777095) (lf 131407277777095)) (lf 3441009))) (node (node (node (lf 1335435) (lf 15033524320) (lf 1335435) (lf 1335435)) (node (lf 88858040197222780681601030) (lf 1026926274868330560) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1053962173398212746) (lf 828755799856988180) (lf 1053962173398212746) (lf 1053962173398212746)) (lf 991349)) (node (node (lf 647185) (lf 1026906483658653724) (lf 647185) (lf 647185)) (node (lf 16040452267) (lf 936836691678330912) (lf 16040452267) (lf 16040452267)) (node (lf 1605780) (lf 7231844337501482516506) (lf 1605780) (lf 1605780)) (lf 3326223)) (node (node (lf 3691241495) (lf 102260353220648) (lf 3691241495) (lf 3691241495)) (node (lf 1531963) (lf 1044923083607244808) (lf 1531963) (lf 1531963)) (node (lf 12986944728738332016672) (lf 7305703377987562766374) (lf 12986944728738332016672) (lf 12986944728738332016672)) (lf 3195211)) (node (node (lf 4228128799) (lf 126457259802696) (lf 4228128799) (lf 4228128799)) (node (lf 15235375299) (lf 7305577262904345001996) (lf 15235375299) (lf 15235375299)) (node (lf 136904835916005) (lf 936857580050448454) (lf 136904835916005) (lf 136904835916005)) (lf 3187075))) (node (node (node (lf 9463472261) (lf 100064618528822) (lf 9463472261) (lf 9463472261)) (node (lf 1333088032240467976) (lf 1035937872303800392) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 5436465227) (lf 693636811892932630) (lf 5436465227) (lf 5436465227)) (lf 1693419988264583256)) (node (node (lf 1695879) (lf 8264979100320919928860) (lf 1695879) (lf 1695879)) (node (lf 105564995960976) (lf 5534689829625983565832) (lf 105564995960976) (lf 105564995960976)) (node (lf 8120901719) (lf 828753601639006240) (lf 8120901719) (lf 8120901719)) (lf 3178785)) (node (node (lf 5972959253) (lf 123151745384488) (lf 5972959253) (lf 5972959253)) (node (lf 12685107357) (lf 8191102041038283653128) (lf 12685107357) (lf 12685107357)) (node (lf 15369789603) (lf 882796792335859750) (lf 15369789603) (lf 15369789603)) (lf 3473755)) (node (node (lf 14966579351) (lf 123159932829786) (lf 14966579351) (lf 14966579351)) (node (lf 56630687899719) (lf 6493974566855176880140) (lf 56630687899719) (lf 56630687899719)) (lf 13355992207350703931434) (lf 1116978478555529244))) (node (node (node (lf 1237127) (lf 1035937874518523976) (lf 1237127) (lf 1237127)) (node (lf 12684976293) (lf 1008926169741606988) (lf 12684976293) (lf 12684976293)) (node (lf 16040714443) (lf 7305658333195195957270) (lf 16040714443) (lf 16040714443)) (lf 16577847487)) (node (node (lf 9731940489) (lf 1116978477548535836) (lf 9731940489) (lf 9731940489)) (node (lf 65425170161687) (lf 5682272789415183171592) (lf 65425170161687) (lf 65425170161687)) (node (lf 122060489244874) (lf 882793493800976416) (lf 122060489244874) (lf 122060489244874)) (lf 3195179)) (node (node (lf 120407194837147) (lf 12214435894) (lf 120407194837147) (lf 120407194837147)) (node (lf 12819325111) (lf 7305766411889671651336) (lf 12819325111) (lf 12819325111)) (node (lf 128108474179749) (lf 909823887658270768) (lf 128108474179749) (lf 128108474179749)) (lf 3457381)) (node (node (lf 123708011454621) (lf 900819986133090358) (lf 123708011454621) (lf 123708011454621)) (node (lf 48933166964745) (lf 5903633724897170210836) (lf 48933166964745) (lf 48933166964745)) (lf 7449927759) (lf 125353654517800)))) (node (node (node (node (lf 286739) (lf 1105996) (lf 286739) (lf 286739)) (node (lf 15235113123) (lf 8412697184591615311930) (lf 15235113123) (lf 15235113123)) (node (lf 1044949476249731208) (lf 7674566191972782178324) (lf 1044949476249731208) (lf 1044949476249731208)) (lf 974899)) (node (node (lf 1400971) (lf 1117015860944044043) (lf 1400971) (lf 1400971)) (node (lf 3154468903) (lf 8634085152666482901082) (lf 3154468903) (lf 3154468903)) (node (lf 6107619411) (lf 7674728322658879438870) (lf 6107619411) (lf 6107619411)) (lf 3227913)) (node (node (lf 14161207443) (lf 15301640232) (lf 14161207443) (lf 14161207443)) (node (lf 9076653869361651925158) (lf 7453178234893030866952) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15101321375) (lf 1044931881579446308) (lf 15101321375) (lf 15101321375)) (lf 3547567)) (node (node (lf 86322065875085) (lf 12885606464) (lf 86322065875085) (lf 86322065875085)) (node (lf 869298094524989600) (lf 127552476348424) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 131407143526599) (lf 127558248497246) (lf 131407143526599) (lf 131407143526599)) (lf 3539313))) (node (node (node (lf 1597603) (lf 15435874315) (lf 1597603) (lf 1597603)) (node (lf 100617059360931) (lf 8486484164185122619456) (lf 100617059360931) (lf 100617059360931)) (node (lf 51132727140427) (lf 936849887495585812) (lf 51132727140427) (lf 51132727140427)) (lf 8121147479)) (node (node (lf 647215) (lf 105563585773596) (lf 647215) (lf 647215)) (node (lf 8781505959783715651750) (lf 15570763899) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 52232641470535) (lf 828755800259641370) (lf 52232641470535) (lf 52232641470535)) (lf 3326231)) (node (node (lf 819742003734659206) (lf 1008911876090232872) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 11585104751532957843482) (lf 7305649318299359805448) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 123709957996704) (lf 1044931881713664038) (lf 123709957996704) (lf 123709957996704)) (lf 3457357)) (node (node (lf 6375596059) (lf 14630469708) (lf 6375596059) (lf 6375596059)) (node (lf 55530505183301) (lf 8191020978444014092300) (lf 55530505183301) (lf 55530505183301)) (node (lf 1117020816129425608) (lf 127556637098054) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3416479))) (node (node (node (lf 10000375941) (lf 1053942377691824182) (lf 10000375941) (lf 10000375941)) (node (lf 10994520702000933650442) (lf 8412697192288196706376) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 5302214727) (lf 828750302432985110) (lf 5302214727) (lf 5302214727)) (lf 136905775456441)) (node (node (lf 7600842271574581133446) (lf 8633941003393546321948) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 3691405331) (lf 6124985639985762959368) (lf 3691405331) (lf 3691405331)) (node (lf 8120901705) (lf 828755800662294560) (lf 8120901705) (lf 8120901705)) (lf 3195173)) (node (node (lf 1261056276323024904) (lf 123151745466408) (lf 1261056276323024904) (lf 1261056276323024904)) (node (lf 1564735) (lf 765686709349597192) (lf 1564735) (lf 1564735)) (node (lf 15772442819) (lf 936839987864404006) (lf 15772442819) (lf 15772442819)) (lf 3277151)) (node (node (lf 4362346525) (lf 136354072559706) (lf 4362346525) (lf 4362346525)) (node (lf 98531217821735768226848774) (lf 1044925282898968588) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 131407411765419) (lf 1138728))) (node (node (node (lf 4899020805) (lf 128649974611979) (lf 4899020805) (lf 4899020805)) (node (lf 11879620749) (lf 1117012562409111628) (lf 11879620749) (lf 11879620749)) (node (lf 1712209) (lf 1044926383081701398) (lf 1712209) (lf 1712209)) (lf 16510730430)) (node (node (lf 10805715081) (lf 8412697168098940895260) (lf 10805715081) (lf 10805715081)) (node (lf 11437512780695877238806) (lf 6272568599774962565128) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 999919527894007962) (lf 909815091565248544) (lf 999919527894007962) (lf 999919527894007962)) (lf 3211569)) (node (node (lf 120409073901723) (lf 125356540198966) (lf 120409073901723) (lf 120409073901723)) (node (lf 12819292319) (lf 7453367386077380771848) (lf 12819292319) (lf 12819292319)) (node (lf 1062975421309026468) (lf 127555160703024) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3408231)) (node (node (lf 1008911880453079196) (lf 1026920777310109750) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 48933703852041) (lf 828744804740546580) (lf 48933703852041) (lf 48933703852041)) (lf 16040943823) (lf 128652189450280)))) (node (node (node (node (lf 1138821) (lf 1106006) (lf 1138821) (lf 1138821)) (node (lf 55528088969221) (lf 8634103149472806371386) (lf 55528088969221) (lf 55528088969221)) (node (lf 99739700883462732043010058) (lf 7674584206371291693076) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 111830139851395718072385586)) (node (node (lf 81000833945388945089052676) (lf 1117019160754192486) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 7449468967) (lf 9150612004428334268512) (lf 7449468967) (lf 7449468967)) (node (lf 1728659) (lf 909809594007109654) (lf 1728659) (lf 1728659)) (lf 3260685)) (node (node (lf 1220629) (lf 100060658843688) (lf 1220629) (lf 1220629)) (node (lf 9076653868811560468630) (lf 6125039683181291503624) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1843297) (lf 891802892078989348) (lf 1843297) (lf 1843297)) (lf 3162439)) (node (node (lf 103914654638221) (lf 126456722931776) (lf 103914654638221) (lf 103914654638221)) (node (lf 13356277955) (lf 5903624713299868942348) (lf 13356277955) (lf 13356277955)) (node (lf 135805726941351) (lf 936853182003937342) (lf 135805726941351) (lf 135805726941351)) (lf 3252619))) (node (node (node (lf 1409359877) (lf 15704342539) (lf 1409359877) (lf 1409359877)) (node (lf 1035927981061849222) (lf 109956934762568) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 51132727140421) (lf 7674737328758622568468) (lf 51132727140421) (lf 51132727140421)) (lf 7986667575)) (node (node (lf 1302673) (lf 119857237147676) (lf 1302673) (lf 1302673)) (node (lf 4362477615) (lf 114357061746768) (lf 4362477615) (lf 4362477615)) (node (lf 65426780905495) (lf 936833390794637338) (lf 65426780905495) (lf 65426780905495)) (lf 3195163)) (node (node (lf 819742003734659206) (lf 109956934729768) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 105015911211163) (lf 1044925282630533128) (lf 105015911211163) (lf 105015911211163)) (node (lf 1859683) (lf 909828290939273254) (lf 1859683) (lf 1859683)) (lf 3244369)) (node (node (lf 10805829787) (lf 15704342604) (lf 10805829787) (lf 10805829787)) (node (lf 13490495683) (lf 7674521151578461880332) (lf 13490495683) (lf 13490495683)) (node (lf 136355080093896) (lf 999913472794493008) (lf 136355080093896) (lf 136355080093896)) (lf 3539325))) (node (node (node (lf 13221666949) (lf 900825487650652224) (lf 13221666949) (lf 13221666949)) (node (lf 15772016811) (lf 8634085142770878251080) (lf 15772016811) (lf 15772016811)) (node (lf 7449731143) (lf 1044923084546768918) (lf 7449731143) (lf 7449731143)) (lf 1007723)) (node (node (lf 3288473613) (lf 8265042150715703230492) (lf 3288473613) (lf 3288473613)) (node (lf 12282388643) (lf 7010429355525432049672) (lf 12282388643) (lf 12282388643)) (node (lf 52232909840411) (lf 792721501253402656) (lf 52232909840411) (lf 52232909840411)) (lf 3227943)) (node (node (lf 32437539397651) (lf 1026940568519524392) (lf 32437539397651) (lf 32437539397651)) (node (lf 11732412989545260630046) (lf 792708307113869320) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 1603345245797105732) (lf 127555698245674) (lf 1603345245797105732) (lf 1603345245797105732)) (lf 3440993)) (node (node (lf 4362346513) (lf 136354475212896) (lf 4362346513) (lf 4362346513)) (node (lf 1035941177416278150) (lf 828755799320117260) (lf 1035941177416278150) (lf 1035941177416278150)) (lf 1062978719843958954) (lf 109960491499560))) (node (node (node (lf 79174032212100) (lf 125353386082390) (lf 79174032212100) (lf 79174032212100)) (node (lf 15906152589) (lf 1117015860944044108) (lf 15906152589) (lf 15906152589)) (node (lf 6510223437) (lf 7305703369191469744150) (lf 6510223437) (lf 6510223437)) (lf 3162371)) (node (node (lf 14027071633) (lf 8486511165991677591580) (lf 14027071633) (lf 14027071633)) (node (lf 101717107957911) (lf 7231799291609604079624) (lf 101717107957911) (lf 101717107957911)) (node (lf 6510321741) (lf 1071944679627096096) (lf 6510321741) (lf 6510321741)) (lf 3359035)) (node (node (lf 8043618172539944263818) (lf 105565599039546) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 175926223028256) (lf 1044942874816839688) (lf 175926223028256) (lf 175926223028256)) (node (lf 65427854647335) (lf 127556101013566) (lf 65427854647335) (lf 65427854647335)) (lf 3391851)) (node (node (lf 1335331) (lf 8412724203990356328502) (lf 1335331) (lf 1335331)) (node (lf 128106595147973) (lf 675621313871790100) (lf 128106595147973) (lf 128106595147973)) (lf 1076488969238724782) (lf 12214919222)))) (node (node (node (node (lf 1204359) (lf 14630871130) (lf 1204359) (lf 1204359)) (node (lf 15369281669) (lf 8265042170506912530496) (lf 15369281669) (lf 15369281669)) (node (lf 129207314800843) (lf 7231871355800711905300) (lf 129207314800843) (lf 129207314800843)) (lf 1859795)) (node (node (lf 10537246853) (lf 864776894657396764) (lf 10537246853) (lf 10537246853)) (node (lf 12819243183) (lf 936831193717538838) (lf 12819243183) (lf 12819243183)) (node (lf 1720516) (lf 999881586957287446) (lf 1720516) (lf 1720516)) (lf 3211535)) (node (node (lf 85771907383428) (lf 1035927976698888232) (lf 85771907383428) (lf 85771907383428)) (node (lf 136352328261814) (lf 7305631303900850290696) (lf 136352328261814) (lf 136352328261814)) (node (lf 53332287299617) (lf 127554355396644) (lf 53332287299617) (lf 53332287299617)) (lf 3293511)) (node (node (lf 846764701413179532) (lf 13422477384) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 13624729795) (lf 6493920523659648335884) (lf 13624729795) (lf 13624729795)) (node (lf 8781695141208057757862) (lf 1044943978355015748) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3449251))) (node (node (node (lf 2483134469) (lf 16644137080) (lf 2483134469) (lf 2483134469)) (node (lf 22542605918217) (lf 1117002666804346952) (lf 22542605918217) (lf 22542605918217)) (node (lf 12249052440094493458444) (lf 8191291198819703324692) (lf 12249052440094493458444) (lf 12249052440094493458444)) (lf 2023655)) (node (node (lf 1433739) (lf 128653330300956) (lf 1433739) (lf 1433739)) (node (lf 4362477585) (lf 6124949611188743929864) (lf 4362477585) (lf 4362477585)) (node (lf 66526963769431) (lf 7674584212968361459744) (lf 66526963769431) (lf 66526963769431)) (lf 3326235)) (node (node (lf 2214780937) (lf 1053952271081603112) (lf 2214780937) (lf 2214780937)) (node (lf 846779546229620890) (lf 7305658325498614562824) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 6913024067) (lf 127555698212902) (lf 6913024067) (lf 6913024067)) (lf 3178841)) (node (node (lf 10671579287) (lf 15301640278) (lf 10671579287) (lf 10671579287)) (node (lf 15369543813) (lf 7231817308207136849932) (lf 15369543813) (lf 15369543813)) (lf 58830516477995) (lf 10469212171))) (node (node (node (lf 188423) (lf 1116998269764829248) (lf 188423) (lf 188423)) (node (lf 8633913991695749628042) (lf 9150639012831959007304) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 14966989007) (lf 7674584207470803320854) (lf 14966989007) (lf 14966989007)) (lf 208915397509212)) (node (node (lf 5435957257) (lf 981870486714155036) (lf 5435957257) (lf 5435957257)) (node (lf 837769598262853778) (lf 666607517547266056) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 104576584816600607743361050) (lf 101165807894560) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3408169)) (node (node (lf 85232590831888008332066826) (lf 1053965465221333032) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12953575599) (lf 891813890416492552) (lf 12953575599) (lf 12953575599)) (node (lf 128108474425509) (lf 101166881636400) (lf 128108474425509) (lf 128108474425509)) (lf 3539297)) (node (node (lf 123705863954589) (lf 128658296356966) (lf 123705863954589) (lf 123705863954589)) (node (lf 48933166964805) (lf 891789697939456012) (lf 48933166964805) (lf 48933166964805)) (lf 1957999) (lf 5771689995))) (node (node (node (lf 109960827576454) (lf 1026940571136852058) (lf 109960827576454) (lf 109960827576454)) (node (lf 1062952877965000844) (lf 1026943867054456918) (lf 1062952877965000844) (lf 1062952877965000844)) (node (lf 123709085573321) (lf 855785094336987158) (lf 123709085573321) (lf 123709085573321)) (lf 3293443)) (node (node (lf 1543675923) (lf 12214255656) (lf 1543675923) (lf 1543675923)) (node (lf 101717107859607) (lf 675614716802023432) (lf 101717107859607) (lf 101717107859607)) (node (lf 53332690034775) (lf 7674593222366639472676) (lf 53332690034775) (lf 53332690034775)) (lf 3309887)) (node (node (lf 18143888236565) (lf 119859250413626) (lf 18143888236565) (lf 18143888236565)) (node (lf 106115691389089) (lf 8191246156226359771144) (lf 106115691389089) (lf 106115691389089)) (node (lf 131407277777123) (lf 127556637884486) (lf 131407277777123) (lf 131407277777123)) (lf 3260783)) (node (node (lf 11208532131) (lf 8265042167208377647162) (lf 11208532131) (lf 11208532131)) (node (lf 128107132035269) (lf 7305604288900155785236) (lf 128107132035269) (lf 128107132035269)) (lf 202317522141232) (lf 12482723851))))) (node (node (node (node (node (lf 548869) (lf 13422362635) (lf 548869) (lf 548869)) (node (lf 12013854883) (lf 981886979388653626) (lf 12013854883) (lf 12013854883)) (node (lf 8560226109437932765320) (lf 828750302298767380) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 1007735)) (node (node (lf 614411) (lf 1026943869403299936) (lf 614411) (lf 614411)) (node (lf 3288719399) (lf 1053968763756265558) (lf 3288719399) (lf 3288719399)) (node (lf 1008921229322158224) (lf 999900282413105174) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 3547567)) (node (node (lf 14161191059) (lf 704552) (lf 14161191059) (lf 14161191059)) (node (lf 105015642742935) (lf 6493947543058389352456) (lf 105015642742935) (lf 105015642742935)) (node (lf 15101321435) (lf 7674638258362913259556) (lf 15101321435) (lf 15101321435)) (lf 3473729)) (node (node (lf 10478164982626875817996) (lf 136351925076026) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 869299194305118384) (lf 8191291192222633558024) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 131407277777063) (lf 1071971072872398928) (lf 131407277777063) (lf 131407277777063)) (lf 3457393))) (node (node (node (lf 1597579) (lf 15301927012) (lf 1597579) (lf 1597579)) (node (lf 88859811084653856798556166) (lf 1035933474257289280) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1053962173196812426) (lf 765693306419363860) (lf 1053962173196812426) (lf 1053962173196812426)) (lf 958565)) (node (node (lf 385035) (lf 1035913683047612444) (lf 385035) (lf 385035)) (node (lf 12819226791) (lf 87968782680096) (lf 12819226791) (lf 12819226791)) (node (lf 52232775721031) (lf 7305631313796454940698) (lf 52232775721031) (lf 52232775721031)) (lf 3211543)) (node (node (lf 5838725143) (lf 1053944574500093992) (lf 5838725143) (lf 5838725143)) (node (lf 34638576050203) (lf 8781370829800298774536) (lf 34638576050203) (lf 34638576050203)) (node (lf 12986944727638820388896) (lf 7453277330577507614758) (lf 12986944727638820388896) (lf 12986944727638820388896)) (lf 3260747)) (node (node (lf 6375612447) (lf 128656283091016) (lf 6375612447) (lf 6375612447)) (node (lf 8338874188302428700867) (lf 7453151215494289850380) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 128108608659657) (lf 8191291226307494019142) (lf 128108608659657) (lf 128108608659657)) (lf 3219847))) (node (node (node (lf 10000343173) (lf 1008906381149601846) (lf 10000343173) (lf 10000343173)) (node (lf 1333091880732508168) (lf 1053952271081717832) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 5436465223) (lf 6051252714582900473878) (lf 5436465223) (lf 5436465223)) (lf 206716307161204)) (node (node (lf 1433759) (lf 7379562406379015110684) (lf 1433759) (lf 1433759)) (node (lf 1466419) (lf 5682263782215928414216) (lf 1466419) (lf 1466419)) (node (lf 66526963769417) (lf 7674593220167616217120) (lf 66526963769417) (lf 66526963769417)) (lf 3211553)) (node (node (lf 5972860937) (lf 126450682921000) (lf 5972860937) (lf 5972860937)) (node (lf 1581245) (lf 1044926382142177288) (lf 1581245) (lf 1581245)) (node (lf 15772475619) (lf 7674737338654227218470) (lf 15772475619) (lf 15772475619)) (lf 3490139)) (node (node (lf 14966841503) (lf 125358956118106) (lf 14966841503) (lf 14966841503)) (node (lf 56630687883331) (lf 7231844329804901122060) (lf 56630687883331) (lf 56630687883331)) (lf 131407546245291) (lf 1116978477548142603))) (node (node (node (lf 1368199) (lf 1117002668079775816) (lf 1368199) (lf 1368199)) (node (lf 15906201765) (lf 1026940568519524428) (lf 15906201765) (lf 15906201765)) (node (lf 14966972615) (lf 7674593214670058078230) (lf 14966972615) (lf 14966972615)) (lf 16577716415)) (node (node (lf 10805715085) (lf 981870486714236956) (lf 10805715085) (lf 10805715085)) (node (lf 11437260579116744491030) (lf 5903633718300100444168) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 122060489244826) (lf 7674737335355692335136) (lf 122060489244826) (lf 122060489244826)) (lf 3244331)) (node (node (lf 102814874558611) (lf 12214517814) (lf 102814874558611) (lf 102814874558611)) (node (lf 12819325103) (lf 7674701293364533772296) (lf 12819325103) (lf 12819325103)) (node (lf 130307497435301) (lf 936845485422542896) (lf 130307497435301) (lf 130307497435301)) (lf 3506533)) (node (node (lf 123708011454609) (lf 900819986804178998) (lf 123708011454609) (lf 123708011454609)) (node (lf 48933703852101) (lf 6051207677487115059220) (lf 48933703852101) (lf 48933703852101)) (lf 7449927727) (lf 126452897726504)))) (node (node (node (node (lf 548899) (lf 622603) (lf 548899) (lf 548899)) (node (lf 8338730055520019054755) (lf 8634058113476532584506) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1663051) (lf 720657310145576980) (lf 1663051) (lf 1663051)) (lf 1007715)) (node (node (lf 1663115) (lf 1035953267949748324) (lf 1663115) (lf 1663115)) (node (lf 4228243499) (lf 8634103167064992415834) (lf 4228243499) (lf 4228243499)) (node (lf 5839151171) (lf 882787996242837526) (lf 5839151171) (lf 5839151171)) (lf 3178765)) (node (node (lf 12013756563) (lf 15435874344) (lf 12013756563) (lf 12013756563)) (node (lf 9076653869361651925142) (lf 7674539163777948139528) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14967070927) (lf 127555698196516) (lf 14967070927) (lf 14967070927)) (lf 3178821)) (node (node (lf 103914386186389) (lf 119859653066816) (lf 103914386186389) (lf 103914386186389)) (node (lf 4765294659) (lf 1071931485487562760) (lf 4765294659) (lf 4765294659)) (node (lf 131407143526567) (lf 130857454469230) (lf 131407143526567) (lf 131407143526567)) (lf 3359091))) (node (node (node (lf 7158066364012550996100) (lf 15436177510) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 127005875298467) (lf 8412724209487914467392) (lf 127005875298467) (lf 127005875298467)) (node (lf 44535388921869) (lf 101165002588180) (lf 44535388921869) (lf 44535388921869)) (lf 8121147447)) (node (node (lf 81605370723245044590002182) (lf 109961632350236) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1450033) (lf 936857581996605510) (lf 1450033) (lf 1450033)) (node (lf 47834326425623) (lf 909828290133966874) (lf 47834326425623) (lf 47834326425623)) (lf 3424537)) (node (node (lf 86871553228934) (lf 1026926274868150312) (lf 86871553228934) (lf 86871553228934)) (node (lf 11585104749883086422042) (lf 7453223270889304653832) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 15101313184) (lf 855785095410728998) (lf 15101313184) (lf 15101313184)) (lf 3490125)) (node (node (lf 4228112407) (lf 15033172044) (lf 4228112407) (lf 4228112407)) (node (lf 55530505150469) (lf 1044916486805815308) (lf 55530505150469) (lf 55530505150469)) (node (lf 136355080093924) (lf 1071965570348023878) (lf 136355080093924) (lf 136355080093924)) (lf 3441021))) (node (node (node (lf 11074117765) (lf 1116992772206690358) (lf 11074117765) (lf 11074117765)) (node (lf 10994736874783047434250) (lf 8634058121173113978952) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 6375989323) (lf 7674566193072293806102) (lf 6375989323) (lf 6375989323)) (lf 16712122600)) (node (node (lf 1187857) (lf 900805692481929244) (lf 1187857) (lf 1187857)) (node (lf 3959840803) (lf 6272559592575707807752) (lf 3959840803) (lf 3959840803)) (node (lf 12691900407449987498056) (lf 7231916398394055458848) (lf 12691900407449987498056) (lf 12691900407449987498056)) (lf 3227941)) (node (node (lf 1261056276323008520) (lf 126450683002920) (lf 1261056276323008520) (lf 1261056276323008520)) (node (lf 35738356244535) (lf 7305703361494888349704) (lf 35738356244535) (lf 35738356244535)) (node (lf 15772442787) (lf 999890383050309670) (lf 15772442787) (lf 15772442787)) (lf 3318163)) (node (node (lf 6509830173) (lf 125359358771296) (lf 6509830173) (lf 6509830173)) (node (lf 927851487757353094) (lf 828753600296828940) (lf 927851487757353094) (lf 927851487757353094)) (lf 1071986469458690250) (lf 100064618266664))) (node (node (node (lf 2751602697) (lf 136348502523980) (lf 2751602697) (lf 2751602697)) (node (lf 15906250917) (lf 1026943867054456908) (lf 15906250917) (lf 15906250917)) (node (lf 5436465225) (lf 828755799991205910) (lf 5436465225) (lf 5436465225)) (lf 16510599358)) (node (node (lf 11879456905) (lf 8634058096983858167836) (lf 11879456905) (lf 11879456905)) (node (lf 11437512784544503480342) (lf 6493929528659879837704) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 6510321755) (lf 936836689329520672) (lf 6510321755) (lf 6510321755)) (lf 3359031)) (node (node (lf 120409073868947) (lf 126456051843126) (lf 120409073868947) (lf 120409073868947)) (node (lf 7084410014100092207262) (lf 7674728314962298044424) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 1892455) (lf 1071953475720118320) (lf 1892455) (lf 1892455)) (lf 3424615)) (node (node (lf 8265006124671624773776) (lf 1008906378532274230) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 12101460473106039095364) (lf 7010438369321756573716) (lf 12101460473106039095364) (lf 12101460473106039095364)) (lf 16040943791) (lf 136348502523944)))) (node (node (node (node (lf 1204357) (lf 704523) (lf 1204357) (lf 1204357)) (node (lf 1315073083908046852) (lf 900825483691229248) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 99740291179273090748661770) (lf 738671708655091732) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 2023651)) (node (node (lf 9887797105876965343236) (lf 1117021359777448042) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 7449600047) (lf 936823497538797576) (lf 7449600047) (lf 7449600047)) (node (lf 14698569923) (lf 936831191771381782) (lf 14698569923) (lf 14698569923)) (lf 3293453)) (node (node (lf 1946329093) (lf 981884780365135912) (lf 1946329093) (lf 1946329093)) (node (lf 136902151184567) (lf 6493974564656153624584) (lf 136902151184567) (lf 136902151184567)) (node (lf 53332690018385) (lf 936838888352776228) (lf 53332690018385) (lf 53332690018385)) (lf 3211591)) (node (node (lf 846764701413228692) (lf 128655746220096) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 13624713411) (lf 6051198665889813790732) (lf 13624713411) (lf 13624713411)) (node (lf 131407143297191) (lf 127556100227134) (lf 131407143297191) (lf 131407143297191)) (lf 3375481))) (node (node (node (lf 2483101701) (lf 15704612970) (lf 2483101701) (lf 2483101701)) (node (lf 1035927981531652230) (lf 981894675969966152) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 44535388872717) (lf 891794095985967124) (lf 44535388872717) (lf 44535388872717)) (lf 2040055)) (node (node (lf 1433745) (lf 123155772080156) (lf 1433745) (lf 1433745)) (node (lf 35737416572945) (lf 114357464399952) (lf 35737416572945) (lf 35737416572945)) (node (lf 103367511432038939215151174) (lf 127553684307994) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3244315)) (node (node (lf 2214780949) (lf 981894675969933352) (lf 2214780949) (lf 2214780949)) (node (lf 855787295844221098) (lf 6494001586253917896712) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 6913040483) (lf 936849888703545382) (lf 6913040483) (lf 6913040483)) (lf 3342673)) (node (node (lf 10805829783) (lf 16643981388) (lf 10805829783) (lf 10805829783)) (node (lf 15369543875) (lf 675616915825278988) (lf 15369543875) (lf 15369543875)) (node (lf 136355080077512) (lf 127557308186704) (lf 136355080077512) (lf 136355080077512)) (lf 3383707))) (node (node (node (lf 13221798021) (lf 900825487919087680) (lf 13221798021) (lf 13221798021)) (node (lf 12550758563) (lf 9150593976835685220424) (lf 12550758563) (lf 12550758563)) (node (lf 7449862223) (lf 8781370837496880168982) (lf 7449862223) (lf 7449862223)) (lf 1007707)) (node (node (lf 5435957261) (lf 8412616103305648078876) (lf 5435957261) (lf 5435957261)) (node (lf 12282388627) (lf 7305577260705321746440) (lf 12282388627) (lf 12282388627)) (node (lf 104576584825608357357961290) (lf 1044931881311010848) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3260711)) (node (node (lf 50029725442067) (lf 1035947767908483112) (lf 50029725442067) (lf 50029725442067)) (node (lf 106115691405495) (lf 8191147077034557440008) (lf 106115691405495) (lf 106115691405495)) (node (lf 1603345245797105700) (lf 891806190613872682) (lf 1603345245797105700) (lf 1603345245797105700)) (lf 3473761)) (node (node (lf 6510092321) (lf 126459138850916) (lf 6510092321) (lf 6510092321)) (node (lf 1035941177349128326) (lf 792710506137124876) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 15906726117) (lf 9060319272))) (node (node (node (lf 900799099506311300) (lf 126452897726550) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 846773498378748044) (lf 1035953265466703948) (lf 846773498378748044) (lf 846773498378748044)) (node (lf 6510223433) (lf 7674638250666331865110) (lf 6510223433) (lf 6510223433)) (lf 3187075)) (node (node (lf 14027202705) (lf 8634085118581622439964) (lf 14027202705) (lf 14027202705)) (node (lf 105015777091751) (lf 7305586267904576503816) (lf 105015777091751) (lf 105015777091751)) (node (lf 6510321693) (lf 828753601907441700) (lf 6510321693) (lf 6510321693)) (lf 3391803)) (node (node (lf 8043618171440365453450) (lf 109963645616186) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1441187619047604256) (lf 7453376393276635529224) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 13208400242012121219142) (lf 936857586492899398) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3441003)) (node (node (lf 2617548835) (lf 8486529194683838267446) (lf 2617548835) (lf 2617548835)) (node (lf 110514274869385) (lf 8191029990041315360788) (lf 110514274869385) (lf 110514274869385)) (lf 7449747505) (lf 12214255627)))) (node (node (node (node (lf 1335431) (lf 15033171975) (lf 1335431) (lf 1335431)) (node (lf 125355399856260) (lf 1008911876090331200) (lf 125355399856260) (lf 125355399856260)) (node (lf 129207314768067) (lf 7674593213570546450452) (lf 129207314768067) (lf 129207314768067)) (lf 1859763)) (node (node (lf 702640716170477700) (lf 85767007567900) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 16040468655) (lf 82471627194390) (lf 16040468655) (lf 16040468655)) (node (lf 1720468) (lf 127553415872534) (lf 1720468) (lf 1720468)) (lf 3244303)) (node (node (lf 1237015) (lf 1053942375476805672) (lf 1237015) (lf 1237015)) (node (lf 16644513974) (lf 7453205256490795139080) (lf 16644513974) (lf 16644513974)) (node (lf 12986944728738600517712) (lf 1071946878650351652) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3342663)) (node (node (lf 1302559) (lf 119860189937736) (lf 1302559) (lf 1302559)) (node (lf 14161600707) (lf 828743704692031500) (lf 14161600707) (lf 14161600707)) (node (lf 9076843046387410583718) (lf 936856480538820676) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3473785))) (node (node (node (lf 4630618117) (lf 864791193073483830) (lf 4630618117) (lf 4630618117)) (node (lf 26940786663433) (lf 981894675970048072) (lf 26940786663433) (lf 26940786663433)) (node (lf 12249052438445024641036) (lf 1044949472692011028) (lf 12249052438445024641036) (lf 12249052438445024641036)) (lf 2023607)) (node (node (lf 1695883) (lf 136349911810076) (lf 1695883) (lf 1695883)) (node (lf 11215908654132681310224) (lf 7453115184498247565320) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 6510288983) (lf 738678305724858400) (lf 6510288983) (lf 6510288983)) (lf 3375389)) (node (node (lf 5972959255) (lf 1117002666804314152) (lf 5972959255) (lf 5972959255)) (node (lf 855786745484361882) (lf 7453232278088559411208) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 15504023779) (lf 1071957877524906022) (lf 15504023779) (lf 15504023779)) (lf 3359067)) (node (node (lf 12819095707) (lf 15435874390) (lf 12819095707) (lf 12819095707)) (node (lf 1026930679425286276) (lf 7305604284502109274124) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 13355992209000575549514) (lf 10470121500))) (node (node (node (lf 319495) (lf 1116998268757737483) (lf 319495) (lf 319495)) (node (lf 11879669925) (lf 119852807929932) (lf 11879669925) (lf 11879669925)) (node (lf 16040730831) (lf 738672808166719510) (lf 16040730831) (lf 16040730831)) (lf 1941693)) (node (node (lf 3288604689) (lf 1008892084881031196) (lf 3288604689) (lf 3288604689)) (node (lf 1499191) (lf 8191020976244990836744) (lf 1499191) (lf 1499191)) (node (lf 122610245066955) (lf 127555698163744) (lf 122610245066955) (lf 122610245066955)) (lf 3424553)) (node (node (lf 85232590957989897410068490) (lf 102266795671606) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12953575583) (lf 936849886690279432) (lf 12953575583) (lf 12953575583)) (node (lf 125909316706469) (lf 127555698294832) (lf 125909316706469) (lf 125909316706469)) (lf 3375461)) (node (node (lf 123708011454623) (lf 136354877866086) (lf 123708011454623) (lf 123708011454623)) (node (lf 40136939708425) (lf 936825694213242892) (lf 40136939708425) (lf 40136939708425)) (lf 7449960551) (lf 119855827861544))) (node (node (node (lf 1138699) (lf 1053962166686400523) (lf 1138699) (lf 1138699)) (node (lf 1062952877562298508) (lf 1035951066443415638) (lf 1062952877562298508) (lf 1062952877562298508)) (node (lf 123709085524113) (lf 891813891356016662) (lf 123709085524113) (lf 123709085524113)) (lf 3318163)) (node (node (lf 1812127763) (lf 12482723880) (lf 1812127763) (lf 1812127763)) (node (lf 135802102669479) (lf 8191029983444245594120) (lf 135802102669479) (lf 135802102669479)) (node (lf 105784551419033653416149022) (lf 747687704002871332) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3350935)) (node (node (lf 18143888236557) (lf 123157785346106) (lf 18143888236557) (lf 18143888236557)) (node (lf 106115691323553) (lf 1044943974328483848) (lf 106115691323553) (lf 106115691323553)) (node (lf 128108608643271) (lf 111063023157322) (lf 128108608643271) (lf 128108608643271)) (lf 3285391)) (node (node (lf 11476967587) (lf 8412616119798322495546) (lf 11476967587) (lf 11476967587)) (node (lf 114912455598217) (lf 7674539170375017906196) (lf 114912455598217) (lf 114912455598217)) (lf 24696717360) (lf 12483387450))))))
set_option maxRecDepth 524288 in
private def p26353 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x8e60338238846b019c11a423380ce08ca11bc067046d0976046825c87a301a41e8413580ca04d203ec06300f904be032812e80f3018c03c4dc5811637120b9c08b02e505c6045817082ef022c0bb43d380d20f4a1eac06907a937ee1ce8dfa9bcb01246f24e7781e239da6e0c0671b812b661558e84957f2b640c08abe9dcb15340174ee381ce027e044809e9ce706dc099c065026504b603281b702591b9673986e49be714a46f94ea1808a03946f646b981061ae21ebc06907ad1ae60af82511d421ae2770c0f509051ca637f87289c3b012470e46b38f4a1aca76fc08101aa00f40494edd84fe3b6e07482c49db306dc0664e7f9cfe0942350c063009201e2057c6a1015d3b5e0248dee9dab0fec03c4ed3891a374a726c0f708ba0332096c12d002e3932768c0eb033912c625884ad1b9d3b3e73086889d9b016c043867f1d693b2e3c6870d0e160de2764c3931d6508a611480ae9ca70a347294ec789f2373a762c0f71d851c963d387249d87023414c80cc884b023c212469b80b602bc34d87a50d1201cc00287149d8303cc0f54429811e10a275fc0670536033275ec3e908f53aee01980969d7302e41624eb5888a016c1c98eb49d6f016c75ac3e307951a0634080928d4b1a940574eb38b76106272ac69b015d1c5672a82268e1f1c543d2870f07611e463d687910c293ac6029811c9cdb0dc416242299cda08a237dc77f0df51aa635486b69cbb00440578e5d0cf11bae3a786ea9cc702347314eaf82023ab2098c06502613ab603281c5025d0d4e0d5808306a51c7e03281010e3d1c4e3ca87129d570404741471f836e04ba37ec6ff0e3d0d4e1a9815b0dfa1d3c35d46818d0202ba34ec69d015d397e19380af1cbe056a754ce9706f13a9e0fe8e6a849b0c9c1264ea589de123427e84d89d3f031c74f4ea3810a093237bc7ad0ded3a863bf86e89d3f02d41624e9d81e60b1274dc7370dfe1a621e7c06908b60e541e746978dd61d3c34b4e9985360b1274bc79b0e0919f637580110e9e19f274ac29b04613a4e3238e918cba1e643d687aa8dc31e243704e8f816a030403a4e8d80ca040409847418f5a1d02745c5a50ad53a2615c83728f371e743cd46a38d4602ba743c1e507153a1622f80cc9d0701940e182f902593a061278e7f815e397437246e38f4a1b8a73ec1fb0ae608aa36ac7950da91a363ca868c9ce301740578e7102551bd63db86f480ef011c03b46918f4e1a426e7c6150cba373c3c74e598c2a39643af4e79810a017c0fd8e79049e1b4c737c7a70dc939b673786d48db307941c646d180be39e2340c69b0f4a1a3a33fc71f015e1a0435246778da21b6433b867f0d121c74736469f8d3e02ba736ce6d00e51c663ca87189cf71b643a7871c9cf307ec1134e77809237aa73ac093057e1a44739c7a70dd901d602380748d531e543544e718d5239be3ca869e9cdb001c1e54e6b854e019c17b82309cd31dfc35c4e678802127272dce5b0da139963d286d08d6b1e9c35a4e6383fe0972730c7a50e29397e35a8e5d8f4e1a720bac08b02e91aae355877f0dad396e3d286889cb31edc3c74df9811e37e272bc67f0db11dd63d687749cab1b64057867f0d4505e604581789ca707ec1124179821205e2728c067054e07f4118407b80c601ea3c3c5fb0d071a0c3c34e4f80d20e541e943ff80960ffa3d4c7a90cb9393607680749c97022c0bc46f388ce14aa343c6870de5392610382090c45391e0948afc9c8b16a43274e4389ee073c2904e418c56191271fc2af06e538f631883c5096d38ee248849e9c6719742918e330f5538e631d83170ca51a163ac86850e120dd271bcdfd005d38d60eb83748e031c04377c7b70ddd38ce3d687529c6304a4175473f8e7e1edc35f4e2f8c6e19b2358c6850d6138b603884c315f938ae3db873e9c531cfc3db87969c4f0794299479389b218543a1879d0f251ce63db8738897300a40158550857b18d425f81290971075615e81d506f119d61d880110e1e1e9433a4e258c8a388e28f84898f361e743aa4481890202e42444e21840207fc19e4e1f86b20ce270ec06301de01d270dc105023937761ce8ddc9c33023c230839d0851385e080811c9c2b0474014821e9c270d0c19e4e11816a02e42894e0f838a144a706c3470cc1382e05c80c903d538261f08b7e9c0f01a41e7407780c603b403b471b8e3638163bf86aa9c070f442c4c57f0b12188a700c0bf018a00ba6ffc65d0ec61e743d74dfd8402080c3114dfb80d211841e74df988c610a26fbc0690c9e18e41eb4df588d603326f9c45d1be306ec2894def81da37b603180748e971e943a541f3816603040f741ed83e602d40f64deb80c6100c03c4de98c6e194a6f3c52908ba121a6f2c06301de01e26f1c063080201e26f0c0f3070a0b126efc6370c7a16b26eec08f08c210826edc08f072e376a1ffc06301e20ffc03b4ddb88b210826ecc65d06e61eac3d687029baf0d2c3304dd5869219826e9c4f10cae104c6e8c4d70cba1cfc6e7c7b70f51170e32b84130b85373631286470aae372e3cc87618f5a1d826e4c65709e2104c26e4dc788fa11fc06646498c4a18b426286489b8b04440b94dc3892612540174dc1840a0a8411c4dbf89de195c27e848d09ad0fbe25d847107dd36f627a84389b77088c12146458c4a19121f7c3c507dd) (q (ReplayFast.packedGroup 6 0x1ffc3e6881d02b2310c09488189887022c6218ae5044601c44178e45101138c631a8e309fe7023c0458c389fe3022404581989fdf0d24044808d011609dc1c281989fdb176c7064feb8176008c09a457d8afa188a7f4c78f0d0617e23c3c7870f1d3f9e3c787650aa93f9613e80bd01620b127f1c015004a087a7b7cf6f0b811a1e32c875a85d718bc17586450d0e1e8a5e0c18302fa2f022fec2af0bf93f86150820504653f7e14d8fdc841b082c10686229fbb07f41194fdb816a12127ecc0f709090f362b983cc9faf146428e8b869fab06fc19a81709fa703cc7e8c1b901993f3e07981bb01993f3623483d486ff06e414e837f06dd3f2e6e586469f933d842e04fc78bf63f16341879e9f872eac0a08b909f830c6432942ef81ea039c5d442e785ce18341774fbf885e02527dec4d508291a5e04986971d453eee0d480ff02b53ee63ac87ae9f6f023415180cc9f6b0a9c1184fb380ae159410f4fb180ae00ba7d7c1f91d453eb62a48fab8c82188a372c285057e1b947514fa9850a07e41274fa7819602e4119801900f13e960de810902693e8e0df833505460dba7d0c35705a60cda7cfc5370aad3e763a8875e9f37040c0b84f99892212727cbc5db0cc13e563b187769f271e3c34185fe9f2312442514f8f8e561d4a7c6c3b909493e2e12d8e129f1315042e74f8783ca0e227c2c7530a3d3e0e1d4849c9f0305ac27347118e221cca7bfc1d70a4d3df62a28543005d3d6627b8f589ef712442724f7982d63dde24884e69eeb18642724f739d2e0dd27b8c1e303ba03327b7c7730f1d3db61a683749ed7096c2e84f69868619827b3c3410cc13d9612d83369ec7021c04285c49ec31e6c3bb4f5f9d2219127aec47508793d6e33383389eb3020c04081d3030d3d5e75287430f3619122e2c5390b893d5604480e701990c2618480929ea7014404f4f5180a6087a786c0f51e193d3e34887169d9f0f2c76780729e9b151c2e74f4b808a027a7a4c4e11b893d1e0778de38096378a7a2c103036a06240b84f4381ae00fc21b80969dff175c77f4f4182e205d408884e49e7f12a40954f3d838604ba772c54f1dc9164e26885128b1b16342c98622987312442754bf197e204e40a38c9497e32fc40a08c389e7718fc33543a187420e7c3114e5f810a0a3c72f4e7f810a0a3c1938e7e9e730a741bd8f309e6f15bc1e94f359bde06dc00b812e9e6706dc0974f3181ee0b12785c0f31e153cbe224870c9e5b14a40f84f2b80520472794c3810cc13c9e16f81328e031c041b94f258bda19aa791c0ef1cf53c8674180171bd93c7e2a085689e3b070c14e837b05f20dba78dc4ef0cf53b660328ed89e33031c0f44f1781ee120a78ac37f1e270a7474e4f1181e6120a787c4d102bd3c3629481ee9e170dfc1624f09838e0dba6fac1c71be93c1e2a385d49e0b147423d4ad9871e0f22363c1c300ca2b62184c6910d8d0c1618483050c453c0e23383d69beb0aac6fa4f0188ce0f5277fc5410ba93bf61ca8efb88ce381a77cc437012937ae0788dea9def116c7034ef58b0a0f5a779c0e703d109ce13a82730cc13bc61ca8e069ddf00b41df4ee39dc60dba776c39507ad3bae27c839a9dd3396c7294ee7809237b2771c2ab0cd53b561128ecd85be0c6213dc45b07ad09de13d865f04ed3b2617c8ebd838604ca17dc7a51c3604742ae81070c460bec326831e9d77176413e4eb7807a07e40498697049d0e6e32e870b06e90e661cd83990c453ace0d6870c9cfb03b473dc0471bd939e63d787590a3d39d6143823b1c2939560808e8f025d385606a803d0f6d382639787ae9c0704040974313809a0644771430b8616186c1894dbd9cf60f2a3dbc0811ce91c5602f87148453017c11447b580d2380a3d9c44d1d9919de0308676849b021412647b181ba3af23d6c0871d651eae0438ec88f4f018473e47a580a638523cec0691da91e562238eb68f13020475d4781851a39e23bfc3ed1c1101ce02d80728b8b19542e245c18caa17022dfc6550b7d136e32b84da89af195c26b415b8106056a112c05f0449025e0408096849f0214127415d810605720afc08302bd0f2e03083ca812702040494417810e105a1e4c06107910f3603083cc8457017c115422780be089a095c05d025510560438414812b020404a4099810202623bcc4751b79094604282508833021c20c46478c4a191a26ec65709b9136632b84d8865f1964197432d8cb20cb2195c6590655192e312864a8ab3189c2ac45558c4e15522abc6270aad01d603280748edf1e743b7473b8f3a1cea36fc79d0dbd1abe3ce86ae8ec71e743b1475b8f5a1eaa395c7ad0e5500463ca80108d9f1e54367470d8f4a3952385c70d0e151be638686f88d871c3436147598eb61d623a3c75b0e8d1cbe3ad872e8e471d6c39147738f121de23b8c7890ee11cb63c4872c8e431e2439047658f121d9230ac7b70c291dae3db87728ea31edc3b546ff8dfe1d4239bc6ff0e6d1d3e3a787808e9b1dfc3a646c98efe1b2233cc7a70cf11c463d387108d9b1e9c366465d8f6a19723d7c7b30cb91eae3d5865c8f1f1ec432e467b8f5e197230ac78f0c29004633d80108cf319e40084e5380be394a74ac0671d293a9632b8ea49c8b18e47224e1b80a6386a6f3c0f51bcd108604784208463019c1184423811e108a213c08f084d) (ReplayFast.packedGroup 6 0x30405981f100c62c8c06187d108ee216c162906385722d52830c06900ca0f8c649905f827a33a282ec7e308ea1f5a7eccfd915d604fc58a4fd980ce01940a081491891349615c8378908f16944328477108d31662558c5899f333e41208d249ad301a4033806307c20fb459e4d298922144a685c06700c62d0467e82411a5121962d285ab10c9341e11d823d16a92bfe1c783b0908b030442280b303e201940318d071a1635a47ec813f15f62bfc5804fd99ad218dc0318b2115fe193a6b4c065028205246278aff18a9342e6858d6919de2bfc6794d6980ca04f464b8aff193d342e0318b8515fe2e32683c845018202cc0f880c300c6004c00f821f1a16341c68d8d69170a2c8c3e8823b1e622d526b4c23d0f91346e0328063197f317c599813d197d341e06080b303e2342c009801f043e35a468d8d069b4f2b2c09d8ae89ad708fc0a38c129a0f031406180b300c60b142428d07047e2cc26b4c7e3097e1f6a68dc23d0476346a6a7caef02762b4268dc0c5018602cc03182c5090a2d4a685cb7d18f7019c0328063168631ae634813d1991211631b8de900ce01940318013003e0c5c327884516fa2d0c6a68c6915fe087c67f813d19920e146958241208d2bfe06280b315fd314e033806500c6314c575814717d1314e0338063028204ec5664b2980ce01940318b2896fb205425f882096532ca45abc14118b1211631b864f1bd20c5c42288630b522d5c82c486390c621cc264886090c712fc2618862908f211c1118888908b37a418b80c5016601940318013003e211457e8b85208e18dc7ec864f16aa08ec599821f15ff16ac24348459bd221140328c97062e411c11f8d67070a04f46774845908a031406085130c6e193c248849d07fa4102422cde900ce0194009801f108a216457f8c9d1a9e2df418b9047047a36e468d821f0b56369a5becaff00ca32744228859018202cc0f8813d19e12bfe4228aff16fa216403280c1016607c40a48c5296fb019c0328aff18d6211442c8de9062e2d5c31c864f0b52369a5abc4bf108e222411187e295ff21140a0885980d201940318b8b15fe12ac5be484580ca019c03188451a9e2d140a08c6a908b1f6c6f486370cde211442c80c3016608fc11e82c50c6e193c009801f1ad2342c82085ab043d2166032837b0fb608fc6b5814118f5211631b864f0cde37a40318b8720823ce42d48b570fb621dc15c822310b20c5c4224da780ca01a406280b3090e36d464c8da707ca416e2558860a0b321dc42282230fb5415e5b0813f15e1415609b8af0980f301c09e814317d9301e603813918991aae11586ab02551f463f181d70fa12d6611d8b58a0a7218c0eb885499c30b8c670505182522182824c26b2091413e06180b3058941361ac83410715412e033806506ca0b4c18a504984de1982823c7db02521f3a822c7d310cb21041118864a087004c00f821ea08303140598486a07f019c032835b06153f660628fd8a07b0a1c38a46778cee089a81dc61d0c42083a81cc25d05a640de1a18338a06b06f40975033871e0f741e45019852a089a022c045203140c66e184a087a311a41e8502f99ae08fc665502d819202e40f8502b872e108235dc63f0cd91a5e2708e4a82b739241184003864e1aec0ad8003001a1a5a35dc6bb1cd21bac34a824d000a024a814c3450cc1409e26a815e8d2f0a1434b5025835203fc095502380ba06c4351502186fa0e0c19b501f874a188a80ec28d0455406e268817b064a05640ba8b0ea033039403c50179ee6192a80ac34b033206740818e4aa02711942e483a5084540467b88530a0171e3c3b985be9f431dcc3a24f0782a20caa743c3411f4138263cc87610aa91e4e2798657059205643c94dbb8e7e061a44bc63d0cd509ee204827b08192256023807a912318ec2d8864e911f14e42aa48518c7e0d6c337484d875a1552425c4910a52139c7a28e3a9093197c743482f84ca3bfa3f8c53f20151de627a8e090ef11fa62ef853b0b7d09f6047808d1e0d02fe3df8de9017a0d1c3df80bf011e022404687e90b5e3bfc2ed85f504fa09fc1578211017a0094118882f112a21443f888970446177c69f482f9096191c3cf86e10ff220bc6dd87cc8fd30d1c3df808f0112023480988490fd23bfc2ec85d50fca09f413f85d30a6a0abc10885dd0bf6403c2ab47e98fd202fc05e87ed0bea177c6c7484990960d1c3df80bf017a023c04688491aaa360432387990ec221342fa88910b76363a426c08f0112023477f85d90baa223c13f85350422155a424c0bd004a08c41a387bf017e404442688490be9213605e8025046240444268d8e909321340478089011a3bfc2ec884904fa09fc15782110bf63e7c807c7630f092136047808d0bba177c807884ca02702f401282310f7e225442887f12023088c69e500f8bb2174a806c4fb0a45402e2d385689b9f14dc3138dcea013023c04584e8a00f0a3438650059f721482749c6250cb23a4a801c5130ce140062ee866c9fff0224046827d04ee176c7f14ffd8112022c0cd4fef869202240458fee909718bc315884a9ff718bc7fcc6251d251efe3df831e9fef023c045850709d13fbe0f281988f7f1efc1a48661002a00947f785db043d3fd620985be9fd714e42ab4c438826135a3dfc0bd004a08c47f587bf0ff200540588ded1fe6))) (q (q (ReplayFast.packedGroup 6 0x49644383d900da34a4031813716462df44458021002635841c181249ac30f64443806300da04dc5918b7d111603040598021002607a41a581249a5301b40318d29027204ec5b04d29910e01940318af107ca3212443c06d110e04e403483d900ca324c1f68b7d19212f266ce83e91b5106560ca8660971708f46814b738306034c04a4ae382762bda443c06d00c601a40328af702762dea439c619093d21ae30e84a290cb2df457d48638a7e15a23edcacd0ae62b8a3dcc70b06e50fc60fb8224824318b4322406d87e213ec033806500c6007c4438b8b10d62dcc036812108a6222c3ed8b55170a2bf45a180e3050e0f6c2598b710f7241448118b331cae07dc11d822505c62da429580c10166219469447db89f60f642958862824301a403184fb00ca2de45bd8af70a2e12a4295887280db01a4032806d1ad204841f68c911ac212a43ed412180d230f46b484fb00ca007c6d28d6319260fa46cd90511d9e14ac833905e80db019c032801f08a622241ef83e507c6367c6a68c971ace41440d884b301b608fc68b87b900da07dc81e83c302411f6e11f87da96e701a45b98bc907ca388e1f18c3a96e701a40318b7315ad221e1ec888716fa21ae034886b1c460f94788c3e31b05388e6bc8dab87da35da445c0631112222c1f08b88910f221c1f84ca79b3a0fac6d64adf87be0f946d1488789f60f64443852f15bd22261f2888895bf0f648208adf194e218c694c06500c62c8c5c28afd0a3612cc4394ca780ca0f8c1f28e2319dd2b7e1ec904100d22b7c43190611b492b7e27d806900ca018c58e8b7b1fae2bdc25488729117018c5c6488987c636da443c0c5018202cc1c281f11e2214aa2d0c1fb0e290fc656f888907e216845c583e507be0f8c1ec8021002636dc0928d9e87e32b7c1f8888900d201945c5888707da0504648488780d230f41ec8021002636941f488871b351b4614686d091130fc456f83d900d2018c5c5888b16f62de45bf83e711122daa445c06307b20084009888b170a2e341ed888716e1222e03183d907c20f745c48b6f1113008400988878a66221c092c1250cc1221e00e801303260472435c06900c62d745b083e116bd1f8e36686ec8e432dfc1ee8b748b430074009834b023914960b582d30671121e31f904a87e31f8c29287d1111601a403383f107c60f942438d291112329c439862d0c8a1e643cf87610d06221c31e85a3096b17742fc43f18fc614943e8888b00ca018c8328afd0b4221cc25a864507521e7c39083f108e621aa694c3c510e5121e1ef83e307b2031405984871b3d1f8e3f180c5018201a48328dab1a5212723f1c52515be01a4031801f0fc611b46b4906520a5419e06080b300d207ac0f8817b03220dc473a8bdc8fc7149456f80c501660f6424387e2a0cb14943e8906511151f8e034806700c6007c6a387e316f141962608872a0a72dec3f1cc3d20a21f8c7674d6980d2019c6a48d691a8d3b3e68a83ed1a2530f66d483ed1b592b7e56f806900c62b5c5c58bc9986a0fb461b4b8b87b22df256fcadf07ca310456f852507b22e2c82083df07c630cc61e8bc9182930f60338c1f0fc708f43f14b8b87b22b7c1f283e3171630ec032852917ea04f46074b8b987a2df606280b309052b7e0318adf07b22df44318adc96fb018c0328ac516fa2b2409f8adc96fb14a45b9cadd07c22b6a443c3a90a6a156c2aa88868a4b145429247ef84461fba292c7d116fa11dc29283d9018a02cc031848717092d665ac8b468f8b1f140e9885c8b4303140608063093a12442898b8b07ba2dca090c28700b21a8c72b81210449149623b83d91d9e0f942d0864b0f421d648298524a0bb14dc2aa5053818a02cc03284871c4704f464b45a19d9e0f941ef8e230b4211dc1ec87d1018a02cc033801f090e35346cf90511a2e08f43f750518aca3d42767c7d116fa11dc1ec8ece994f0f6406280b307ca329a767c0c5016601a48284e239c463b3a828c4871b493b3e3e88b7d00d236b2711c3e508ee0f6406280b3194f121c6db45a188ee0f6406280b3194e121c61f459d8b42185c2ce4ca788ee0f6406280b300d2329c2438c34994f11dc1ec83df07ca41046198ca70fa216da653c067183e1f442b28c15047a1fbc3eb864b09ea388a5e4c56520852efe5df8ca703022f225dfc18302fa2efa5bec4c7097621e2432c37d03e1216e1c98414824b15841df4005801e00147674121824a048472e48479f2e087a3e8c7d1108b18dc32747d1a0a6219471c885b16fa2114033806520ba21043e8884720a231a282ec5ab0fa3414c43287d116fa019c009801f1bd2087c68d8c7b19fe0e141208d2a9a3708f411f8d1b070a3422829d05d108921964329047863237a2432c7d110b62df4422863b20ba193c06080b303e2030c009801f18f608f411f8d1b043e16ac82982c519a91f4642d8b7d01860304059806700c6004c00f8b431bd218dc327886503e22c8c82985ab058a2d5410f8b3304761f42432c06500c62bf471c90471c72019c0318b4300ca2bf4009801f10ca087c599823b16aa0dec5b482e30fe9216e0318b7d108a01a403380650042004c1ec8de90c6e193c42d8e3920ca2bf45bd8b4307b62dc48238847077d419671c806900ce01941f19061192635241be8d9300e21f3e17187ce90b7030405981f120c2) (ReplayFast.packedGroup 6 0x14fc7d54fc99f92191a8a8d12f066d3e162778f84a29f04bc185514d88ea11dc4cd4f859d4a13f47c2514b884a439e23190e6a1c311d487051498cae19544e551478c5e18b44b35145899212fc4ce5143899613144dd5021a04206728a0c34522520ce40dc8196a27f1894843513d89ea13bc4d6513b86720cec046912ea273022c046833aa26f04a464a513588d637c2899c0b1017607c47f85131898a1334520512f85b20b6c017512d8a8a083a41dc4f51075432e8659120a2570d641c45129832e066c07381f0a24f0a9433651258c5a18bc4f751238196144a890c3590cdd447e3d48e2b1b9139e623a84f51cf144761cb8422a23713f47c28dbea1c31324870511983c20e2a876c35705a643b288bc48b093944562348e06a2270544888c2d306ca0ce2887c24b221b0b4c1b28336a2171d6c884c70306f1441e2ee85faa0a700bc16c9052a20b13dc27a88e2a2070e5c21350e788ca437a846c341211a439a880c4bd098e291a87fc4f509de299a87ec31f071143ee320854b0c4543e64d784f113893d7e3128f5ea1ef187c19b50f38922127471d839714eb01541df48f589ea23d21b0c2d306c20cda47cca7511ca13d447c4a7589f213dc53a4a1fa1e613d427b88e0919743dc50f84f9119543de27a84f7119143d627c88a2a1e729bc27c88f2a1e343c44d784f9116d43c627a84f7116143be169863b0c4543b60978314a1d70b4c19f4fcb9f96223a874cdff111d439e1ac880e9d2b006474a50e582da0da427386190cdd3d867b085be8ea31d443cb4f6d83923db2871c5370c56373271fc34d1c7d43860eb8d60a1bf18dc33550dd8cd617742df50db8c56191a80fc3a3203d43662258e5ca1af0d04169835706714356027809ea1a7074c1cd50d188b214aa867c0eb013d433624c816f09cd432e30d8e1ea193116421150c786ca431631f866e901f203c33750c3836a06e419d50c19c260cdc0df8172a17f195429c85579bfe155a805c6550a72402a85ec6390b4542ee25e8a7aa173023c6e1849d093e0e5c08c802ea16f073c6b044898a42122432250b58c4a189c4ed50b39e8a14ba841c62d21053e163a08f84a15f05440cc4021804242ba754cea90c8942c63178646a15f031421450ad88da17e2854c465054a42a2855c63d0b4542a612e802d0851429e0de810902e542361ac908ca14b14dc7f348638b4a218a74bce970c8d428e00d821ea143007c061825ca13f0b0c140509d8912192a84dc3c50aed4266061802ea12f08742b65095836a0332402c06d1009424e15c8f92a1230a64162508f840a0a8412e508d8ce219bc31e8676a11702dc05a825d005205c2844c6370cdd421e748864aa10b196432a8984a10712f47af508183a63582001c2890005397e0d58e5e9cff06ac73f47b781aa1eda33fc4530cfd41fe076807c8f6703743d9506d8c3e40da5e4c46d179140f62ec903c994f00f404b4adf95be329a813c1ad204d3cfe0d88f3e879b11541e64ef981ae3be27e9c29d1fa50936147824c8f5b11443d647ab889a1eaa3d3c2910f4d081e103906ca097111482550418536410283ec1c102492dce01d8b72a0f70a7c6f05035821240d2786c1bb1e193c860778f208f3b03bc3ce478981a21e2270fc3411c3d3e262eb8f888223070408847118b021c427a4c1c11e913416212842309220e5c25140058ae600125a8c46b054a0332597cb51165e08fc6824b51847608f45a8483b88ea147a407c61b066d17f6338838b0bba17f2403c79b0c8d14c60f285308e8b169432745c383fa08c221ec43d0bb6176441488351ec614e43bb876309223e0c2aa443d900e021c04080851036203c278907b0e8a1cb421e85f710761dcc2e1483b9036203c27886570c4e20ec3d7507b9036203c2788083010e137424688169077206c40784f1010e02043978747087e20ec21e45c39052170c2eb88349077020c04383a9086a20ec24e5079893a41d630c864e900f201c2ec8834900f41d4403882ca0eb41d43ba87830bbe17ea41dc48b0922137440d4807a0ea1ddc3b190791076176c414880f0a7215541d68e45100d41e62ec883520ea1ddc3cd90778c8e18b440b50759ec6176c414507386b61aea838c29b046d09161228f9f0ec21b72837c029002e087a836c2f3046941ae0fe8234a0d315042eb856aa0cf17fc7e2864aa0cb036c00250618c420c4233bc465054a17342fa4005800a19da80ec1fb20392f261f18bc8987b190429f8598911303bc162477f91122e243bf8b8c9113222461e4697a01e17ea088c1110d2d3d2e0728f4aa0bf07047cd50538c460e64828c54b005d412e1c8842b082933e62c283d0971733e411f8b8aa083161c11b4f3b9e760dba81ec25b04f11c4630b861d1c920a6c119470f8d9a1b4a1d8c3e7086e00fc223838f07621c3c81943b187ce10dc01f80d7097e0ec4388847aa033020c07f81a91cb919fe0418061094e06b433f90329faf38340f44e0980fa01ec05c801b1c0d2df631585371c12191a443c485080921962b9901880db01b444383d910ca0f9403283e316fa325a432c06500c60f6457e83e110c93ee634880928d9f1a4c36782189d9f139c2144d698a0e14c26b0cfb90a4d0496271817280db01b409c806d02760492384c3790a4e1d64384412580da0494694c1150949222e30c86210629)) (q (ReplayFast.packedGroup 6 0x1e843ac857a83e707cc41084bf018202cc3fa8851100207c40eb806900ca31442598ce883e707cc41080c10166019425f82e710b2327409e8cf103e20df433747cf8772176c3f847c58a8e3daa174c2df063d0b9e0348065190e36242558d7a83e718dc0f982e910dd07ce17387cf10ba07cc3e887ef0c7e1f1243ac61b0c3205ac7c083451eb51f164278821018202cc03287c48fdf1f3c0f987d110f107ce3e781f30c6e21e23e2c1f1063a46620f9c6370f9e18fc173863d1126186418d884f104213f444084fb01860304034806700ca1fbc63f8d3305c621d41b78f810f8a07cc66c47ef80ce019425987ef18c5217631b885c8f9f0b9c400863f0c52208432287a30e16190c17380c10166019c032806303ae38d40f88379063a2c646628c4d047e1f3a443c2c91e0d21d6034806518fa12cc6b8484389ea1d6a415c5cd084515ee41d88428af319dc33844af82b23a92176c0c5018617642fa42e98c7a208425e887700da218406280b300d2018c443806d10c20ea41dc8b7d10e90b9e40a8821095e35cc27d84bd0c5219143cf87970ee21bbc17492290c7e1fd431e882b0c520bb41738611069a19c42ee857885d318a431e882b0c7e1fd427d84b31b0e12f432287970dde1e7c3b8857b069a0d643fd82c905d115ee33885dd0af512be31f87f5102a01a40338065245212bc0948c64895f20846b992290c7e1fd440a84bd0c5219143cb86ef2456184c25782eca45720543148d73104212f431f87f50c8a1e5c39c82bca45318fc3fa863d244f20ac6c3c2230f9135de1ef8da09ae718dc437c86f0c7e0c7a437c63f109e18f44498821018a02cc034806700ca21bc24284751aee34dc64182e30ae635cc3328d869f8b3f14323522581ba03840a6522385920d3c1744f6586863d92910c42b234d487e15c85faa43b46bc2fa486b8bb621ac2b650f79ed6096c87b4f6b8bb23daa90dc3b90fe148662cb91d2a1531734854503d868640f2653c0d5194d401631390049ad708f46b552178c721d1290ac5731b7a2192909c2c305820332908c4f10cf515262a48e06a41f0d34744520d8c6e19ac1559088a41717e47e28648a4130d1c1c552078c7a17cc3365169a2d2191a902c50b0a5d480e2158ceea40313cc3ad51ff8cda0a94893833b021e05ca8fecf8316f947ee7b98646a3f30e1c8fbc29f1f9d47d61af835d019921261ae866d053e2122895c341225547ce0e984f70a4130be6178b610272321284fc09b213d47c6025807aa3df022c04784eaa27b2b7c5c650f9a27a43e28f6c543076e15a2001c0d50005426605e90988b2b165431151eb869207940ce459f8c82167a0b3d12f02cd47a627a9082a3cf124424a8e4a82cf059c01751e5836a392a8f1c2d71c95347668e8b8d047a3542180c3010c45415648484131209301e6038b1920aa2b4a498c4131261446e277911aa3bf022c046833ca36f023c8ef41c7838e0ce20b4c169236d3be601f8ef8a3c306fc7254d659a962e0c11f8d64a3bf0e5c0174c0fa3be303c56e813d17e9477e5918afd02863142591c13702722c8a8eec2a304b90e8e1d184209e7b0c4479e830ca38b0a9c119416199e62e3409e8c9e822705840cb81b70225380624c81691c0245068aa84ea9c031394273842302d238020b2c16509cd059e08c8167228130c68e28c30a3b719048ea8622a263132c89851d98622475e0868622a3ab0b5416b802ea3a70aa411951d19ab6365c1938cb6a37f46fc89451cf88e2149a8e6cb631abe472e11f8d3ca393370c0178119093d471e310830ca38b322c09c8b68a3870b741cc51c1820a041c3114651863219428dfc1bb032d46f60e081989cff07ec73f51bb813606628dccf71019a026c80a485580da215415c87d2a36f1264273514f8646453a8dac9990572244a8d9c5d91bad46c61a5910ca35f17647064497892e108a4f1ca190252278a8d6c539109946ae0b584ea8b3316dc2cc51a98a5614cc2858f70a34f14e42df4b6d88260eb45b651a5825232128d1c5071f01426e2ef909aa2cb45943d44369868a0da40b18338a24f0d9c8938336a343131453e4fa19f423722841c6252105447e32a84f1223d41462a49050a33f05ac19c51178752445a8cec4fb0ce13a8e27d8ea2a3370ea4252519983ae04a46264f57897a3d5a8c9d1930c95465e27d85dd0ce546563139086a327372c7f55191a23203328c7c16323191a5e15c86971fd545ae3b487610e161e0c1b9916b0bf5254e4a284f112a54636844917d0a25462e09484c3078a324a391c7230ecd462623a8d60a30f04e463c45c18a721702874c65521d13b2e76585fea2ef45dc1b95185a01e17fa883c75b069a1e0c8838e2e951f195c32a8a8ea30703b40ce51818a7618cc2ef917f844615e28bece2f08d642227c7cfa10b7d30e60b58c3888733e3c21c517b87420f5a85fc627217d45e62d58844a2ef1a0c3834f578c5a3d5a8bac5dd09f6437a8b9c0cb054a400a833c2b920cd45c62358512a2df0434098516d8c7a19b28b5c5dd069a38ba8b4cfc50bfd459e2318424a2cb38ac26c51638cae1954535516189f60d34844515f80a2066a8aec48d09fa0af28adc2f7066d456620987e8a2af169c2cd515588c6108a86ec4fb21b93a8e2ee866a8dcf07e400886e71d45454e0eb8378951b195c32a8a8c9f57) (ReplayFast.packedGroup 6 0x228e45181d7039e2272451c92d039a228a087c10f02e149c6313875a96eb0f8c1ed8b74a4df012c03c456981de01f21f9c3f30ad1462627a9188a4db11d429347ed811e0234045833f0c4213aa3f2c7ed24ae1f927c7c4fb10a1135e2098f8f09ad49ae2e1827684fb176413e500b8c4e402a657c159195d434e27b90d2a4d300cc3db4e5d891a13620aac4f70cb2074c885415382a6055472e526785a6477a5e1c34b1fe12efe0c08bc296032efc580508189ee4202932c0b1002a37b2875c08d01160d948754eaf8dfa3aba931c08d01160cee1a0833aa4c30b1413b525f805a00ac16e525d8caa13e43ad525b84fe0a048508ec2a4b313ac85b84e484c30d0c130829d067a06fc066519186964642462c4f509f2231216dc5410056096c16d8f6b1dfe384c232816f0841495e046808f1dfd425e2ed83bd212d495612d8343207a09fc929c0e9013d146631b84fb0cde0d3428c8376a4a303b43504dcb9b963e7a8c8d213232148c60759230a49f0794297524d84b63a1a72cce590aa9089e1438226a49705644cf44098812492c7a951fb8c5e47ea925c0eb01ca102a924c641062945fe2ec85470ba118ce319917ea48f34f464482e31ae93f2629d85df1f9149160dd81b5219547e61ac917d211238bc1a091f9225531962ef8c650fd148fe2a385eb0ba14766186831103864764097522f86b20e1a915c4eb20be1392696c6230b46392469651f78bba41ca689cb3107ca344a777c0191ddd34b61538303046134362f590728ad7176c2b54d0188d647da0e3c1c1038d2d6631e85eb0b352cd66808b5916693406680823f047a3432680cd01048234b257bc05b00ba018457b47e381b60a140fc803704820afc3f18216a447146c0ec52158cbe06628e3c1fd1ea1389631684fd1c4941f602a849c9887123462150578bb2096c19d83370c3e043c83e85d49fab040c08384e69777060c0be8bba9e0f18648e3400588aa0012068c0d100e53abe0d280e10d4932962fa846b0cdd302e152825c981318cc1119222980b116c1ea4c019a1e357c11d8d3c97fb47d43374bc78a5603d42974bbd977a06040be8bc6977b2ef40c18ca496032c045d246e38dc62e625fdc01b00f12fe65fd817f18112c06605817f17f91b8e5fc817f18090c261ee838f03f6115490a415b83920dc428a80d31e0e3004184849b0a663abc64286e302320d243308fd505ce415c1bd92431dbe39d4923869504821b240ec81a316022bac1fe85610b620bdc153815b0c7248ba82bc0d31e0e0c247578c010dc604640e483490cc214bc7ea82e7007a14cc22e83710a2a0e2c78b83fd20ae024c34a86c903b206940d18af2a0af04f49224fd58392024460183491faa09bc1c54fd5839248fc2974faf847e31a2371cf0706123abc60083710a2a38342ed86e30f4a0b9a371c0d3007a024c34786950dc61b240ec819f015606940d081a32456040c7cd83251f5e3f540a48c71066a322a7eacaf31faa2bb2642d057029204f464252458292327a921d243029204f463c5243a48a2bba173d24302920b9a923c0d31dbe385434a80ab0d920762922c13f16a9490e599813f15d10bfe11b823305fe3922013c027077d490605b8482a47f070428383591c9548f68e0811ca47337f47a84eaf83920c24757852e98070d240cc43099e0e072418481450a5e48e46074bf788c640aa184cf07247a48fc18481a1034e2fdc81a8c028613034c7838c01247a00cc1b88515061148fe09e923902922fd291ec1c90a5e48e456e923b827e2b1291cc1c5246f127c24a812ea46b08142c3823286130c240ec4bf7834e068c5fb52338c8616da918c459090548be18f85b30b030bcc17f85810c4548b61df802b023930060e48c010a5e05ec783922d0382040c2838172a45b015491643cf87e60f3a916c17f02f60474080922ba456052409f8ae4a4572c4409e8c449803300424f52298c5e18b44f35227816a03242414c0183923c1c0c1817f02f614bc7a48ac70292300288ec459223948860e48532a38705c4807c017201d4666164832aa1a33b0c743831ea16f07040b85065838a04ca5edc44b08aa2f6a372c1f90dc9403e01583be9eb700b401591c29e0f0724782c3ff0a653a96024821f0bb615a274cc5d90cc13a2e29f8e8a8543081415082309c6b170c02480b71bd936264278237021a031c09a4d8781de3a626bdc461073a0f5a6b9c3e11e0935c61cb91548fa3175c3e84cf188ae17a266cc50709cd32761548236990f141486884e4874b187427384eb074a455263fc463084131f623983ad0bf2403c2aa4c65885617e2449cdc30939220602b91b690f3196485b486f8ae635f242ec28720c921660c581b502e200747aa484f9c9208d241fc08d011209da410c20707ae45ec01682ff0469203622990328ff7111c25590328fe303b429947ef889a0e4c1e447d18a8217422bdc4751c6507ce0f98814890f0d6c18f42e7827a317a0f9c1f305be20840338065100a12fc0948c69190a0c7c42285a9244d07ce41080c1016607cc27d87d105ce07c425f857b090e20e43fd865923d220322bdc31d107e075c66e42e783e613ec3e888210af6213c25f82e68af71f4441090730bba12fc41c86490f321e7c3d087610eea1a0c3ac8e430f760d2433085db0bb2209c419880d0bf2488444742e78c92)))) (q (q (ReplayFast.packedGroup 6 0xa45d687ab174e135481383271736378c2dc8b9788320e4c39347ab97263b3c02f85b90b9a1df673f8b9a8da31b445d684530e4f49cc5d246d1a4e62e943d5844d174d163605286e902122e4c0d580ad1732017c041810d0216029c05786d1088e11145d28ba70b1a35ea368c02b021604340528109172606ac04180a7015a2e6402f86e9015e008c00e867f088603343be8bad0dae0d340148ba91c9a03c45ce8ab9047e1c9c5d2844d174e1eac2b786d1173617346f147ab8bea172433186228efb11242298ba50e4f163491a83d08dd30074011867f019e3c84066845f175102960848b9303560d340568b990216029c07d801d004600a433f8bb10dd2033c79080cd1752116c22e8459174a2eb45d3857309aa02943be872719e21eac0e8c5b91bc62e6a052cf21175211745d68459174e13540528e690e9a0574280817b0a2a07447058b948dd32ec437481091726020c05381ab015a2e6402f8df90d4a1ca4351874f1cae00ac5cb8bad1d8a15cc5d28baf1af60f4c77b8ba707ea2ea426a904b17453b161a680ad1732042c08480a7005219fc67885b91bc62e6c793901c972f37e40158f03174a41940568b990ae6017c0848b930106029c0d586a31cae0b7c80e822b04522e6c0fb8dbd24f22e5a6fcc45508a249f2374c63d176204245c981ab069a02b45cc805f0106043408580a701f600ac01486230a8e378c5cd81fb064e1ba412885bb174e38640578e6902be13446fc86729c3300ac22184228dd3020c05380fb0dd239bc734869d02be115422884d1174a38645d34de3a06e0972056d02501591c6e20c832520311af633f8132815b00a411840a7814e0a0c0148231014e02b45d882971db11656095871b0fdd02b605382830052378a055c58f0b2902a62be8bae814f2e641498ba1050e2e7433f80230506029c7d88ab9003a3f4c5ca81491755029e5cc8295176211945d38469174a0e4c2358bad003a3b145d4828d17360a1c5ce8293174202b405580a9014e0a0c07d80290bda097412f8325066a2e5c5c981f709aa409c35b86bd00221bfc01b85011572146c93f4ec5852a2ec433f845f1d894a1e33285cb0c453bde1fc8ef6a50b0a7c06682c508d62142941c67f025d4a060a48b9486030b5c0868300a09316146bd4e85880603dc03e4781853e3a12184c00d15722e64184823d20922e5a184c5dd173215bc5cf8de1053245fc5cd8781061216ec5d1911d174d3876078807c8cff38745ca867f1742070c738ce71172119fe70e8b951ce22e440e2867f175938760068e1c9e4303740708f20a4ff00345ca4ad987b62b6293dc3d900f949e612f8b9ca0f7083412e50338a8e17342cd4f0f84ba10a41928f0e9fbf037c06d8f21972a003455c4ed99e422e8270ece1d15713afe0068b951ce304fc5d54de3a4f608ca33fcbab016a031c70e8ab9001a2e546f6813f00322e445cf867f17320bf4118467f9756387455c800d172a04fc5c881bd172602d41498baf02922ae46f18ba300fa0fec2018ba51752038433f4e1d97563f0c0a481b71729379e1cf84a28ff737b455c471d81e63b62355c4450722105a071c2a908d217d2006cbaf0d562e9470e8bb101c60032171c3470b0e41047ef8e390bb616ba071cbab01c6114c2238bad1752100c6f340e381da378c5d18ebf173238745d887fb24f240cc071871d1722395c09682df1dae0b8c5cb46ab87f641fa171c1f7044a08ec006cb9f20f62e72005c3d9090500260d7805d05c6002434f8e710daa003411540098012002c35551d78216475a183c3071f49396e72d8072a4fb2e9c6bd8ba4a4f7161c5d7523597520fe45d750198b7209727d8c06301de03327d1c3e517553b16143828d173a3b145cd4f4787323ec2789c109025d338620091f08ff70a0c142828705162e6c5cc923517611c5e2fb8b9c871f0dec5cf40e39d7e2e6414380ed00c2378c5d58ba3071e2e7c76b8def00fa2e5c018840303ee08ec5d4844701c61fec80c87170e3a2e4c3668e57044a0b7c1718ba119c20df47d18b9a9d7f38745d882a90b0e08cc00c8dee9c3b177475f8b911c3a49ec5ce4e1d9e8e2e8c22a9279175640cc38e8e571c3a2e5c789829b24fd3c4e5cc82950ae607dc1158b9f05c60e147898ba0a4f703b403e840324f53afe0768ebf1752100c03e4ebf976203b40db927d173a37bc00a8ebf019649fe74e8385173d3afe0318ebf1d862e643d38b9aa4fb17dc5d8527b8bee2ea293cd2791e6a2e4293cc4ab175549de06e8072a4df0f845d5502585fa2e7a74ace9500f13c8617b8b9e9d5f0e4c1c88ba517460fdc93745a1810a16826dec23b047e2ebc5cb8ab90bee39dc5d44bdb81c60a5411f83e30009067e0cf81328f4f2ebc2b483d91e8e2e8c1fd8403174a2f6c2b9838f1b7a3d1c5d180ef010a0a5402f85730f4e11541c782df025a2e545cf8f21174201f41ec840307963abc5d44ce183f2085a354d0250d523eea2bec5830af933761fa8cf8989b31345b883e31b3d31361ed83df1709283e32a8a0e9633337458c814118992f960a0814702922f92576c34319c12b3e567813b15d949d600c809f04ed283e32b8659141d486623492190b2e00b41eb527388d20f5a7efcfe11fbe09fa384c4f70e1140be6878d3d047a2d8a670ce13037e0cda62ad02f164924b662a8ce11995) (q (ReplayFast.packedGroup 6 0x2940118bb105522e6402f810917260aac5d082a517360c9c0fd829f173a3f7c00280cb0106029c07d802b0da61b5473786b50d3e09440af844d0b720282037c0231762043408580a88047001405281091726020c086810b014e008c5ce829905362e6c5cc80ad00de1e9c55c8baf01be16245d240df9732017c22a869d1e4203645d48b9506122eaa037c0ad0da602940118b9d05362e6402f810917260a645cd81fb000a020c0538df90d3a037c5d288650f4e01bc55c40df814a032c01583d6815b04245c980a500462e7414e8ba105322e6c193829b173207ec00280cb014e03ec0158e6f0d6a09440af85b90b7602862688429174d008e0118b99173e0bf435e40239b7a00ac011844b08aa2ea45d28ef7175d008e7ef801700462ae42fb8baf1bd62ea2011c00502122e4c04180a7014a032c015867f00462e942b98f270451008e1eb8e070ade0f6434d4005814a032c05b81091726043408580a70056007401180a1035a06840d58bad172a2e846fa800d1fa60a9c5d88ab9173a2e6411f838f174a3e8c00240a58046007433f80df019a02945ca82ef03a22ec438e8716814b02945d283cb174e07445d880ad0056067c2258df91c322ea42a38ef716b1067e0848b9303420ca41e58ba703a22ec40cf8023003a19fc06f80cd019e02b45cc805f0106029c07d802b005202bc3518e690e9e16842f48b9b0b723c3a194c0a5174a0f2c5d3856f1af502960e88bb1033e008c00e867f01be033406780a5174202b45cc81091726029c2b9845506510f2e0e88bb1033e008c00e867f01be033406780a5174202b45cc81091726029c22883cb174a15cc194c417172a06841944417819e0034177926f000a2ae21e5c0df021a042c015838f87ae18f4311857f175d0ca6041822905be3af20e8c19f0046007433f80df019a033c0528ba1015a2e6402f81091726020c086810b014e03ec01580290cca19a43118bad035a07445d3844f09aa02bc3528e690e52409c192832904ba2e6c2d0856f0be90ca62dc8547172d067e011801d01be02945d080ad17320434085802b175e067c5d287b507f62ae45d5823f173a3f4c940419f8046007433f80df019a033c0528ba1015a2e6402f81091726020c05380fb0056067c5d885731b7a11545ce8fb11fa603dc55c8b95175206845cf80af0d461ecc78e8e690e9e2e9c192815f09a217a42dc8428833f037c5d780a51742067c5cd810b021a15f494385f4833f00ac084810b021a037c011801d0cfe03340568b99175e15f436880cf014a2e8402f8b930106029c07d86650c4619a45d681ad015e1a94734874d0e52067c5d381d18b923b3a0cfc1ad15322a6c1c984d5204e106420a815d065216f427c84b10a05037e0528ba1015a2e6402f81091726020c08580a701f6005c0118a99153602e422180df033e2e6c0e8838f174a105c5d886c708d611945d48bad174e06b426a926f072602bc34f86a51cd21c64394902702ba0f2c3f78415065215c42ba84ac882f36f45ce8b9f1c263c721c7c1d1015a2e6406f819f173607ec22180b9014a2e8402f81091726020c05380fb08ce11842348bad174e2ec40d684d50b761a9435c8729064a1eb47578ab9047e2e7c78e8b9c83a302b45cc80df033e2e6c0848b93021a07445d2846708c211a45d684ed174e2ec40d684d50b76105c4ac41d183a22ea40568b9901be067c5cd81fb0886017c0848b930106029c07d8a9915360e3c5d8846b08ca2eb45d381ad09aa49bc1c980af0d3e1a9438a8e690e321ca42b88575204e05743f78415065212b62568ec6871f07ec22181091726029c00b88650ae61b6c2d086fd035a0f2c5d6839308c62e9a0e8c0df033e2e6c22180b9014a2e840568b9902122e4c053802308b61b1c22e8ba517622eb42b981ad0b41037e0528ba1015a2e640848b93021a3c843748ba91762116c22e8459174a2eb42768ba70ae613540e880df1572036c06c8b9d172a2eac253830914f1037e5c98f21175211645d3845d175a135422d8bb1001a2e5406f8b9d071e3a142ce438f97323c845d4845b174a15cc4ab41d19b7a2e7479c8b9e833f02945d081d1173e0be40cf41d1888602e40528ba1015a2e6402f81091726020c0538017015e1a8c34f86a51cd2395c38c872903a22ec438d846108b22e945d485730796003c4328dbd173a0e3c16243cb888602e41e587950b191c6e0848b930106029c22180ad1732017c0578e690d4a1ca40e88bb10d3e1c6405c80fb002e00a45d3841704ba0c948138bad08ce11745d28ba90ae60e4c75a83cb0b1b2ae41ec8078882f2e9c5d884430106029c02f86a50e521a7c38c85b91f12163426a8bad08ce11745d28ba90ae60e4c1e58473082d1636221802b002e10641c98391174a2e8c1df83f5175d074622180fb005211a42358465174a2eb45d384d5204e0e4c38d40a5815a2e6402f81091726020c08580a701f600a41a681ab014a1ba42c68e690efa110c234846b08ca1a945d28bad174e1ca426a902707260c9c0e884188efb0294086810b015200ac05287ab0dd204245c98083014e06ac0568b9900be042c08686d10d461bac1a680290efa378c5cd81fb04991df602f85b90cc6188c2e5877c8f57029437481091726020c05381ab015a2e6402f802b0216043436886a50e521634734834d01f6) (ReplayFast.packedGroup 6 0x389428f89cb09f63de21f7c72307dd102e4da840b0246274c124899708ea11bc4d3848108e2452484281d7154a07b421c90290bb62762238c12308de12044d389d3136a11d427a840b0492265c55a90e088df048c4e989b508ea13d4205846f108a09244cb85ab1222276415c86271f2511be8a48ab71f320ff4422443988e213d431383ad1ac210e4842840f187111061a78baa857b0ae48854249881609244f089c10246274c4da8475057a13ec27e908910a2272c4b88ebd02521ed464b42bd8246274c23a84f50816147c3ab86830eaa1cec3a9824913c218dc4e086b90bba41cc336897106b20af44c286050d0d102e4e08123097e274a175c75b08ee1d4c7f48ea30a3d09265d0849104910a6631086192242138470f424985d60a644e0862d0246274c25e86450f321e7c3d086f70d061d6428f84fb096a0922175c12313a60b1e23a89b48533048c4e984f51369092683989710ce20d341ac84e7110e2612115d0851ebd053e2068eed0815049e117820e8247270408bcba313c2045c4d382c70c9e16ac4888299117a0bac28381232292272c4b884f31c72265c15c81cd0f024422091cba313c20b1c08b89a70ca6193c16f83191c8a277431885ab13b214dc3138299117a0bac27d85070a1a272c2468793130a0d041ac91ff194a38ba08bc44112e220cc4cb829912220ae445e81cd00e20de438286df0492091c0fb87070d061cec35782eb09f620c441a8ecb0bf611bc23c82951382130c0a6814f024e048c08b869f00221b542478e3d045520ce5d18e3913c1110622089c08f0349c44ec4441975224441ec8ba313c204a45d68e2d0f0247c425242c7974618dc4f042998532197c6eb42998cc22444163899705720bac4e085071396123414c84fb0bb62e7c4ec89b5172e269c23983ad0bfe1e0c39587410882136404890ae858f0bac5d189e10c6e142c2868299106620dc1a4866110920334163835905de03dc29942c785d6142c2868833106e2e8c4f0863706921984424850723710a665d189e10c6e07944cb81e305d614a44188911057227045d482c7134e01f403884c31c5a2d545c281271d3a0a6414d846f08f20a0c5a68baf16850b1e5d489c103ca265c48882b91746278417586530632193c41988371c8a16ac4ee89d90a6e18c431385070a1645244e58f71091a0dac71785dd055217ec18a8783058e1e425d7c1fb06212eb64d389dd05d627045d48f0123152eae1648e3097530bac0e28ba7825e0404086849e974b13cc0ac916497470bac2838ba19396270431691490c4a191c3cc875b173f13c44da4b9d9f8e191a3dacf99223a3dea319c5370c650bae4198837178e14bc295846d0f6a265c42881df12e227040948b9d069a0d741ac83091b8e261486f89a70592278426682ea973b422433889e10bba482a3dac52b08da1ed4295852f178e20cc41b8309173a437c4f04b9d906e20cc5e3852f0a560c2433586291d2e2e72184c45f06112e767b6852e973713148d247b5a11219bc33889e10c5217743da4b998c4e14dc6ff884c972f197c41988370a6614bc236847f08fa141c2869149172e47d42c64b979222176c4ec86272126265a5cac36b0d7511862308da497272f1c241852a9723080c2ae8f50963308ec0fb803d0da61b3410b4b138bb23d32569c63f1e792ae62a3854b04b9064e0c9838303d90c460428e8083e303cc0f8430f861e0c4415381d095373314631813d16712a66153823894f30ae46af495988263e842df47ab8f5619ba4abc3590f564482432c4f508ea3e4a3fdc1d31d951ee67c9875b0a3a4422054c5d701511e161a0922e8ce717742fb900d0ce51dbe3c2876f0c651ed67e285f8824312f409047b38b0e32723d6c63d0a1617c433547ab87120e1c680866c87430e8470347a7854e3c223cac0b71e311e0672288948efb18f4337474f9dc619ba372c3270dc9116622c8420889f113c7de474d81923f6a0f7c0b1017607ba307c67b0c1e1552394c34304b60b6c8d990c08e4f040c0b9471b809a433a38bcceb08662f2a38ac04d013d1ba63058f5e8db711cc765443989ea11c421c91ce82cb14240b246d18da21b6c58b823d19851b6e120823b16291b4665d8b13047e32e2363c04900f51af62ec825b068609fa35cc4750bf11a8e4ac853912a91a6e1ac917c8cff0d3c0e691fa8bd3183c6e645cd8c5a26e22e4c1cd1dd516f60e690168b770d2c0cb45a1a2ee17ea2c6d213071515d61a183368ae711cc7f445718056006c08e450385a6478a276cc2f09da2fb40a38af089db050409d8ad289631864310830e895b0d247c34461989a0fa45bd44558c76114681a830e8453019c114444b990a2c6220cc5df0bf1105e2ed856c87970ae43dc438f8bb2096c2ea430d8c3e185c1864329889206cc386430985563f42177c349071509460708f2e845307f47a3400d80720fa493b4005801a00120e8ce490465067e0258dec814b0fec67c801b00f500360068b95014a39c20afc5871fc1037e1fd858b1f4e0f52056c4031c3902a62a0856c800b2ae4002867f025e3f0a053c39519b902960029282814303dc3c0406f8b9a302a011c0b91c0d00160028b911d7e3f0c55c40058056008c5d8806f0e4e02940118bb105522e6400282a51736005c05b829f173a028472982df0d79028611f87fa800b))) (q (q (ReplayFast.packedGroup 6 0x82185cc1915a208f460942e9965e33ec6938241167d07ee17481fa856f01940318eb315f90ac608e8f8c83f70084009806500c613b400e844b03ca0472010ce850041030e8c38c2a804300843e4806301862ccc740904f16a9030e06187c9047e413c75740c380421f24061806718f633fc74e8e811a5500863e480c30de63a1474e80211d5e08fc1208b288043030c37987c91d0a3a74033806500c60084577805995d608ec574402181861bcc3e480c11d0a2f9c74e80b303d206440c4817b03e62004034806700c601640108b37167a2c1455e8b29056e0ac404181a91dbe1a3c386844708a614a4685402181861bcc3e480c11d0a2f9c74e80b303d206240bd885518aa0c2c0348063165608ec5a78b070956008416f8223064216a443b402181fe06a40318069169e1f24036812b0d52165435386ad064a2cbc73786b50dfa05741e684d116b6008485485b903f62d22595c0c30de61f247428e9d1002018c15c8b2a97cf1f24061806500c6314c5f38e9d1d2e08ec6d34be7828e050411e8be697d7051c0a08bea9d2f01940318d4e9d0b007c42a8013043e315474b830a8de7215462a830b00ca018c00f8ebb1d6a1bcc7424ebba09e1f24033806500c61b463689243029204fc173823b15d53ad67a88e978b560c8a42ad04f0f9201b4400806900ca018c42a8e9705722bbc82d8b4e9d2f1f24031885520c6200242ac7c9003a007c74b8eb3027221547578c2b1d621fd47a84eb380ce01947d78c789d2f1f2440082b9028205240a38065003e3abc5f58c4b1d2e3d4258bcb171896050466a4eaf8f92019c75781411a1208f46954eaf80ce019462d8ea5847a318274dc8730c9d3a560338063164b3304592823d1995315603380630f92030c05982c51002019415c8e951d2e490c62a4e97818202cc3fa81e89d2b1f240338063018602cc1629043166914961a28524968b1344210445380d2019c0318b4508a62cf23e9c5a90fa53a16032806317ca2b9c09d8ac89d03019c031824104762d0a73fc62b0bbe2e72642c65724211fd61a58f96861739fc400806506162e6c40a430b80ca018c642806700ca1fd440a830b0c920d347b94e7f9bd220e2738c5471caf17ac8554e5384822d0a721c1e1237538f602a915e9c6f189c8524e35892237124abc34106b244e44ab4e2d8a1e3dda6bbd1f50f552dd65ba8b891aee36a25e4c62b0c5e24725bfc2a311992dd65e48b7516fd38662ef8ceb99d617e2709d1c10936179a700c42f0f1137fe4478f95234d2f2e5e5818102fe30325e5c00502fa2f2a6fcc08b2129008e1ca83f7004537d66d18dad07b636da2c7c58f0d8d37ae31184df89be118c1d14de3888a10bc23d8e9b012d30f66d785f71ac516463168ff88b1f01246f680b71fba378c0fe85910b0e163c7524591987a037c2c84c3d9c6a01246f680b71fba07f461e821e8b2301246f680b71fba378c0fe85911d49379e01d81811f7d378e02481fd0772087a6dec533037614aa6cdc4f10a76177c26b43098cde14bc184852a9b3319543b087750eb6223c21887e89af718ac7e44d61871e11947b5428d89ea43d20fdc1fb051a093a680c5d90a9e09642e84cf5828233d2664c141199133e61a1825b1d7530f62d38c3c9057119441545978b2e3d3c7a14b51811a2d42199c0831d65043e0df8333021d33c622f848299d710ac2df4cdd86b2330e1a0833699773ab418a4cb980ba017c6364c4d947613e446b45b38b66362a621c5d90ba130be3368d010cdd1a7e04282850d3d302689884bf14ad2fbe1ac82ee97db096c3e84a81a26229242648a809763044482f849e975f14dc4264bad8c7e141c3374ba986d6481a5d1c3a10b452e861a588be862307e41884b9f8cae19644be4b978c4e1a1a380c34f0e0230225b7c62721d11ba63748ba496d711d42ff4a4b89e6292a5acc5eb1e99009e00a8026964715043114ad988ca108256acad502822fba379cbe5028a48ea258c45b0de50fce1fc83f288f312c41538478954b0fe467c46e581b61b92001c1810005280e1ec807293c32f1c0f4852e93bb280c27b88c293b30d3c8cc49d38c3e0c3a4e5c9cf1172074c4c949c1868e0c8a4dac25d04ed269e80784a2932f422c13b49858696425c91e48c7918e075c46a4911a0261392466c61b0c4241ea45ec41322350c2607a8308910f0d0c82b485b86924462424c4f1188520de0dd8f2c8f0300a43c0474b8692427a0d5c0c70e95000e0d58002906b113442d46ab88561aaa419c0ef00e9165e2238ad881c7165c071483181de3a52406c54716b1034601980d0894f129c40641bd8bae3c7a0bcc1bd02f11ed61b391fe85f7014c17d4781802e38023a5c35d22e51c8e09d8b228e1313d47ae47078a22439236fc2d521f51b561ca8de68d5f039c7a945e780a638da280c11d00aa3e62247c5010e961b1223cc61920c111862308c4d07ca0f841ee8b6e88c3118423c83eb07ce2de223ccd9907da2daa230c4611b3511c608d811920a111be15382368873073c0eb88cc8817132c84e8e42858f0ad42f385fa8493074c384412382462702115c4f524d9048e20589e10246274c25e862d0c8a1e843ac8249117a26d427a84390455092609189d30816278425e8249132e13dc0e982c70a4d10e620589e10c5a048c4e984bd0c8a1e843ac84f508ea) (ReplayFast.packedGroup 6 0x210600991c89073004c8ea4833802646e2418c01320a5209e00990b8902b004c761480580263f3a400c0131f6d1fae0098fd28fcf004c7aa47df80263dc23ebc0131c99033600980cc8fa7004c6e3402f802600ba3e4c0131b851db63ba876c8a47212452845198a32148a3e2ce3322ea3fa23e0c1d31a491eee15c8b6a8e6f0ae4388c1cd06f113a600991a8892f141c66c849709d11bf66fd85a28de70ae448146ad9e8213a234cc0130192489c8084685857224e2176c50705da2e4c30c8c868ccf004c31e87ad17f9196e7c78ba48b8f097460582a30cd9163e15c893e8b1b17748054489882637fa21cc0130c7a225c3d6866f0bba0aac856901086530d3419543078c320e8c26f8f2485b303ac24141b380a21af2062c0c5036638ea14bc33d0c4506ce00980c5092206cc24e8055052e0d140b58f79187242e41cb82d9060d0a5e0628491093a01540d984890a4e18dc14b83290872004c248849d1fe60e5c8978b2321e50ca60f68655148e295419484bf1551149e31b82ec8913031424882970366122428391a30e0e2782244c013091203147f984910366127402a8397225e149c1a2816b1ef20c1c85c4527802603147f98491093a01540d98489072e44bc15982970caa07b455488c7065243cc2a086230c7e3a3454f81cd13c512260628491036646ac21cc4eb02de140219ec0131dc90ca621c8a54860f004c89d833d0cce0832176c0130a0e3fdc18482e285cf17ac3e242e38a0e19aa158c5d91ed1031606286570caa176452740c5818a198214bc2970562141c17142b185620b8e32b8655149e0a5c0d983592366221a158d1af05610ace6048a808563004c14b85110a1e13ec0d9835924c60d0432d86550c0e29541588a5d220212240e4858c8563004c32a8a4703660d6493191f9097e0c5c32a8a4713d204cc0948a9e852f06cc1ac86710682203c32a86571ece171c52781fba11a3dea0f9c5eb112d06ce32c897682bf141c29740c58cb2195c1a189fa81831a1429340b3a3ca0672036c4f322c901a62d8884480cf195c6e8406585ee0a82031c33502e9008601f8f43086e1a4c389802107b62bfa010cdad0042324c7a186990e6e1a54364868f01ae10dc04080631a9201940338d6300d220cc0778c371e6a33a40d381831cda488a034c44908da0ea4230847b0a3601a4674406780c6352402f802119263d0c34780d7089202041438333065232cc6c981091d0635e2032c05f05060ca46c9829d055630f2031c0670536019c224802119263d0c059851b19d203cc34c87370d1e035c21b83a90122020403680650e1a0b1403182e31b260a5c6d740b38e223d0c34c873701ae10dc23683a908f60f642308d871062163c71c84170b6d019623684fb00ca33a4296851b10d1019602d8b7b00ca04b2036c1ad036632cc1838d9280cf00846498d6300ce17dc6d740678f66019617e8d7880433d0c34c87370d1e035c21b8449010201740d880210e1a01946a48dad00ce358c14582851b5e057c6ab4067886e035c7a186930d1a1a6439b80210d1e06c4040844900ba1c34141806701de01a4674851b24f611ea034cde11af1019e141844908da0ea42308b7b08f6003428d82b319d235e46f08d6280cb0a0c14982871b26358c1d48063889211b47858ce90a3611ec1ec856908c100862598596803f03cc848401da3ae04ba009c02103e6019c0328063003a004c158811d03ca07ec7ec80b303f607cc0108013003a030437982b1023a1bf40f28533249e13ec03683170f7620041fe849d1f32122c034801f0fce1f5c3ef8d9b235e1faa034c06900c604fc0a084ab1639007e0f98013003a008406086f30562047405981e5069219840328063003e08ec11e82ed15de0dec717401f803e019403182e7188d02ce0f980210026007406082b1023a1bf40f28533018a02cc2d4848283f700840f98013003a030437982b1023a079437e806d062e007c032806318f61eec0fd85a90fa6210468d8e4683f71f2437e81f301820084009801d0de60ac408e81e506921984326801f03f60d3440242b18de601b401080c1062e0ac443087bb1c8a314c40a42b18dfa1bcc036802101820c5c3e086ad102a16a43e982b11081205601086f300ca018c607837d01820e0c37e864d10291f060f984a501821bcc37e864d0042314c3e0880107fa14cc1c1837d102b1984402c2ed0cd92006036802101820c5c82247c1818216a440247bb8182218472290588dfb211406046f39bd2030236cc53b21351ab6010806500c613b41c28c0e8d530ff425240c181821f222cac3490db103060608804889720ec75186b8818303040f943cda28e2e7215bcb41166208ec5a942b182520ada0fdc02100ce019415881fb18d50ac6010806316d22ccc1bd8e8116a907ee11e823f1a220dec68440c18042383401081fb079a007c1a382b10182019c032806308960e1413182711d0e1eec0cc91e7093a14cc1fe8e9502b6347409f8bb8889700840fd801f089607941ad82ee8897176c0338063166a16bc32085d900420304059801d0026027c13b90ed2141007e01083470026007c42343cd879a07ee0fd82b10f8200840f2806500c60c7c22542b18562004c00e817b023a00841a384a51072209c40a8661075218b42ec84539f96048a158c013003a05ec15843cda07e)) (q (ReplayFast.packedGroup 6 0x176452e85390a461df452d8e1921d1148e27d85070a4527ee27888ce93cb31347af49e383a613dc313900522c20e6a49ec627018a23642d990868e9f03143d7875b0e9e1d643c1834d1c5e42242ee84fb0bf647cc342458f8b1e055249cc0c514b2235c52984f7227d230646084f713f924de46084f313f516ce2d9893389f21e9e27b8a388e9f03143ad870306ea376415c88a28b67235427a88ce80f302e406481e8804301e41a4866100421e9c3a7869b0b651d3e03c874f00411e9e42e833a8e9f0d24330885d0e9e0cee1ac81e503c2076c3d381892196387c19d861b10e72cac33647a7893e18645a845b397de0d6493185b31806058c430416b83c2076c6f88b2b02d60cea3a7d12b17de098c886831e8b670d64138826917de062c19d459583c2076c1be917d240e0332153ce3b093e12540594021804218dc03c859502321e9c71c874f09220a9c2d98c02854f01e40108637054e12042ca8e390e9e126c746889500d20d243d38ff10cc209c449b84fb09be09d4439899b126624e40a0813f163e2c6c2158b20927324e409e8b71170a10ac5c1493999ca480c6764933926624e457a8afb08562be249cc149189609046234933992e323c2158c9490e724cc49c8935097e21ca49bc63721be17c404d889290e7031449d89390c4e39e23d3c0210c6e01e40f281db1c7237a43a7837d092246322d9c11123c242222cac07906920582244c50d0bea19c2176d1e11c960a0e286866e816702cc0cd41619c76127c252849509260efc14180510165008617684810b2a046c01086190c7e377c74682b3093a36dc64f8eef104e36cc0b08be1085e28d409489e482c30c4c0228cf3027a2e32010c0210922165417682b321e613ac2db8895031240d40b040218b2a0464176848100f2122430e849309360acc3d388090042300c8f081110cdd00860f080210b3319bc89a866c80430df442a802108ce19a42cc85b2804319ac88a85f10b5a368c6db8be1004236e23d3c079069219841898271090f0bbc243838c89130bb403c84890e9e2144839846b1be2144c0e08c0289130224244849c8b2b21cc71d84a500f20d247fe84890336067480791e489130ea403c83490cc21764022809d04ea09c41df8f5b07320d6c83987ab0bba16dc1798b35127624cc49e8489126d0bb603c82a79fde07941a48b3f05da493c1c581978a1614341ae8832822f0c7c2ca407980f2045c3d38481054e287450b84751436287450c9029032e278c25f8e8d192d286e1a282d306ca0da48cf918c832f287425f8b93032e286c0a88f84854f1e9c15389a2832f0d140cd9129032e09a486147a7822e01e45d187a697733ff406687df1da213a25d1c4fb0a4e0d144d1899d1746267c278899a9747267c31380c50f5e1d1c24684d902a244448234b9382d630e471682b11a092a664d489e7898a2672437ca59098a290a08bc117131121768798c3890af13bc89f443994a2131451f411780f2268c08b89a91342132c0eb864b0f421d64115899a822f0d1433085d9135220244ce899b022e18b432485391f961e643cf87410eea1a0c70c89a5087213ec2838849133d01e64c489a300f20a9e31380c51342266c8a282a680f301e43d3850d0a1637a4293904711222ea41a58833178637847ff47d5a48633523d3d0df0a562f1c67843098c6e0c2486f42839c7a0efa03cc9a900f20acc03c82828e9f127c08d849d0d333d6c1df45bb89de3892153c1d723110a0e062913f041f268427a899a83bb464c09141af80a20efa06ecedd04f101e61078809054e0774286811900f21aec06e82a9229d03760ee88090a0e1434285883280f3083c40482a703ba141c28681191c9604bc08d850b063a16dc6ba8c89196201740d780ff010605ec6eb85d91066459c05b82831b0201e42418b631b0a0374222870d1cbe1a3c6aa8e0104d22f62153c1dd0a1a142c28382a706d620ca153c1dd041e046c286831d0f4e0dbc05b829d00f216dc8e68902841f07742dd850d0a0e142c1a582a71ffa127c30c866d05520a9410745bb83ba1434283850b0b760dac15345bb83ba14343d3836f017a0a8c10744578c3a18845d1420f8696127c30e86210926479c0cd8273013a083c42042a786963ff441941dd854e1df433786710b5a3f3431f831d1aea36346be8457191204cc7468fa503ba16ea22bc9e3096627e41a789e6854f0d2c34c85b706462a6444a82a70c7e0dac5ad80b110ae1f541628a78854f2d8c6c6874f06de18f433280cb054e0a741ea8d8f1a7a47346af8d7d08ae21bc42e4a999ffa2a645b5c63f16b70c243354a999ffa2a6234cc0bb018e1a6254ccebd063a2d6c44b866b0b5a18646c68d8f1912128c7778e4f153235f469e84b310de29125adc66505561a643a74b5186b244848b8866c9693186c66e4b3fa49e2cdc299850b24812cde92784e90a1a1f5a0fdc50703f5004e0098e12965f004c8184b2b80262d42594c0131bf12c8e0098d7692af004c4ab430980260c222f3c0130bcd2c760098c2e88e3004c23847ab80261eaa583c01320212c1600990509103004c44040a180260282568c0132509098600982609503004c8c84a558026476a523c0131ef924fe00990d09127004c5fe48778026224a434c01322a12186009921290ab004c8fa41678026059a423c013236d) (ReplayFast.packedGroup 6 0x17a22ddc4bd0b7528560708a1490d30384434410f8c36043a031c1bf00c528d632a8122906f03d441b478180561e02198c33116fd054e0418152943b19645d248798caa3dba22ac31708a9183e313860e8f6b13dc43c426181120982149c0c70f6909460d3825080130a4c00444d789e2135a50bc5d924a928562238d7290d3069c911470fa27221a236cc6310db10866387821893ff075c45b48af89e626b222bc61908ad118e457842301923e6c231410f8c42043c66c48c1819223024fec5f1164527ee24d862291db13bc27b88ec93eb13cc7fd48ef9ff627d2471c9fb11de13c447149fb89e613e453549f9a27e3fe4265912491ef441447b84f914e527de1ac858e93e7278c5cd49f188ea26c24f5ce731735279626591a08be71eb444b85f3160d278e0988e8d092a127a49acf990922321c49b83b50845238647084f9126922861ac877c913f278c450889e91bf13bc46f48a189e222824f1c4f909e6250a4d3c1030a01199e23e847f10aa199c28692070fa5268e27d861916b525de316862f13e1071602984a4838707140e1866e92c718bc31589f68dc71b8c5dd8bbf1945249e32c8655124d24f6315893c851b0a344a284f7113d23de88288f691eb13e447a493d8c5a18bc4f9493b89e213d454549118c2e244249cc31f12ad24de4578e3a821f141c08744ad863e12b2087c10f0cdd238647684f111c124d62798a669267031c89149118c3a141c48882e2924718b431589be924349cc781866a84f33f8413c48d98c56298a46bc63f1976214246ac86103ce4822027c04f00a6067244ec89d1242056449548d1838a0c522cec63f0b1e19b41548314861f0edc2ce430d8c2e187c30e830f020204bc06381c3061909e6119829b04f1167629f83bd0b39053e05c814e861b1514119830c919f0ef452348c785360bfa141c63f06da0a0a420c3b510811bce32c86f288c73ddc23188ae91833e448e18f76915f1244915486f8c3a139240ac4910c451f5e0ac911e8b3b1f2452a459b86d60332238c61d08e2127a228c2d308a240da2a4c59d0b36119c2a447c5a0fa127a22dd03520d90e8622d83a08f73040c0bb47a790a211ac839476585a60d9486383150a1a40d4097833f005240e23afc50d0fa5106e28284e50a62106c20e90c8868b0b4c1a2911106ca1d3e81a83148a4b0d94292470788d62a0237ec5f30be20332379c65514291a1641c86228cb70d0c87b4649863e362a2e0c41f0b9d16f60f282ee8a4f1bf47a6432b85a6070481b42bda14e0c52159cdc502e61c9c4d340699b761372010c021056601a42d942b3857a16f4034832b0566268c4bb8627018a17041a6908909f6149a2e0c0c50f521bbc5d5899c85670acc15e80690656268c31b912109f60314293c9a1039e4514802432b804222ba034c2b3057a16f416f8de90042149c03487ad08721efc184850d115e25dc195834d240e03340f385330fae4822195c2c906561bc4718899c86570b2437b924b065510e61ac92630612143431b834106b21ed406681e7087214ca2dec2b3057a38e44b142bd857a008445784f90f4e0af40108579915e13cc50b899e89b316f4457443986820e2c07b87d7102a2d243da42bd88720acc2bc89a9018a189c3c787650f5238ac7fc86090c1618a4317862d0aaa0ea47cc899f0b8227e41a0912109f60af488984d88b83031432d89628b1f329433645798872189c01080c511b21d6c3cc864911a1148e3af876b0b8110e6010858e85670acc4c442bd818a48a47fc42b3857a00842d9802105660af421c8627018a148c32e870b0e9e07344d08379097e0ae449a452391aa231c2d98627018a1f1423a88ce8873235c52981cd12760ae4765847514750af615988451bd20af431b83190b620b4c1b290c70d7614341bac587174e0c52159c02106ea10e449c8933056615e221cc1ed118e28d450e437580420af42918685087200842c78a9906e91a1601089fa8a471c1c28389e0887313cc15e84390a45163e0628a5910de290c31689e4857b262415e858f108a18dc01080c5118222444d18627115e1ee437984911c763e6428083a9020a47042be85351c5e15541a6916b21a61a12379c93d0de52306823858e8f7303144ff892313fa230431382b90f72278a15ec021143222bc4d18627057a16f4379cb970e0607343798378857b031449b8923039a0af249ec4f71495219e3e4849e8b1f008443389eb0c4e24f45008a570b1e236249ec9eb0042219c49e89330c4e03148438ff90cf61d6c304860b0c5218b43b187530aaa27e452083a902aa074c8698f99069a28fc3398ba50a2e3fa249ec8d511a212f449e49eb8042219c49cca5914a6132c49c48679432008451b8a390b7a189c062867b0f521e6c37a8a451402219c5248a5102b212345d289d909f62dac4f54a458c4e03143d486f521b63fe4305860d0c5a17344fc8a4502b22e9419584fb069a1df251cca1913f7031446c88d111a618b44fd8ff8946f286401080c511ae29645218a4d0c5a13cc7fc4a3591b2132c46a4a1d8b6e33ca50cc4911c76336428390b2942f38ec28387af9faa14022dec4f309f228da2bcc627018a421c4d4452389f213cc1a18a3d146e16f42838f7b069a1df42bc880e86eb189c06290870f5e1d6c3d48a490e8e1c0c3c1876b039a0dd41a68f69147a))))) (q (q (q (ReplayFast.packedGroup 6 0x38342d34a6388e645344d048e79372056445946e78ae2118a260c6e709821362469c8d30982239a527c79b0f321894642925d149e130453d48f5a2c6298c3ad4419883223d25b0c50d019906ce0d98a168b4f00445b090691492169a5aec54116ba395a403c607100d2d860088a33a0d202a43218a3281bb3f8411680dc96bb16146ee8f88857b0af481b4b4f857239fa4eecfe122b5231646289dc96932dd4203c40700412cfe0468089016202f493048ed91da225259ec63f018e0db42c74b3ba4ae2c7a23cc47904650ab61b582ac915f22bc01047118e061c42578c63f15e20c52597c04b1bde3c12591cb8b167a08ec5a7436786ce0cda293c5470a4d16262a385eb101a162485545a78a82175c31e85eb0b4e149a291c5231fd52bb65768172963f17bc2f680cc94db0a846344953a0e20bba4a1c94312a523c610685c691cb0d74903417d892224440be4291852223c427888e4852313e42798a6c82af055c14847878c4a1e1a2d3c7d11f12169c150903292b314ec0ac89589637056424689588edb1fa43b691808ea342c43a891808ff70ae43fd4b0985820e1454ac7d30a6529c683480a914670ee42da452183920df48ce8520928713bc27a894291f72a5447d81d3146523b673e8a711bd9122627e806686df031c064835f09110b3647682cc84ab0ae475441f38bd645fc0f9916d04aa0dba583c63d0bb2151c0f98deb16b12c1690685f48b5b16b40104af5a456108c8aa80c91f36139a460c8c1201e4962578cead0cdd2b7e5de8bf900091c6e189871b0a650dbe286836e95970eec7c84a99a0ca19ba545c175037e07043374a5f942e013435e493b8e2a1c6c05c8a5e8b832f8c5eb8ac117be2f745ed8bd0867b24ec046833d0b8200ba539c0c91e75155e304855694bb11d48404a078cae19642628a068183075c0604a3d94ba28f42098a5082cb05940664239819608e24b0c961158129c623f853294d70ff42994a699b7a07a429944b189620f52460d1031ae2230468243a78c420e9a533cdf514ce36841f08d9c94cf0f9c1ee8da894cb36545b483e31b25298e27984f714c9155e313855694bf0f5c2024a118cae19645084a0d8cae196450649f384ee0a042ec907a8b5b16b43fc43e993e60fa24b0c96117bd296e299852f01ee11742414a59997e08f463547218e4244f2001cd6d196e356c6cb8c4100062f8252bcacb04762b3252ac945171230fc09c8c9a928b11dc239894494a72d546b383e31ac50c3629f830c949b11a4335496187da0f8c5ee486b90d62582525cdfb1f9a3e22524c2a10f661f42522c057077d289e69c814118c527d659e83dd167527ce4f98b4107d6350a4f9c3ed07ce2cea4cacd491a8a0f6c6a649619af23c445b0493b8ba2174c047833c922f245c6838b33047e342248bcd2b1ca633fa480cb331a2e0f8c68a40c3920208fc0614901984204e463443e9968635141f48d4c91e723cc5a083e1167923ce1f283ed1a8d236e46d8b4291bb2d0c6a483e31a99236e6a283df1a9107ae05b80c703d522be7038460806b00d401980048e432b7c390486b90d62d7c1f08b5c90d70f946d547f996c636141f18d7c874f187c1d347919e023f3486f422f845e47623b7c29f0be91bbe3b786b88dcf297c27988da8d5b24ec53484ef14e1125e6de8ef285970b2c27c88ae80570a0c31f86e70a0e0b8c35684650846125c01581708dcf0d945d646b78c7e0b8a33fc49102960e5c275467b9f5a2c1452a46138c5618b4513460f8cb219ea1bbc37710d517ce32a913e8b8b191c3cc879b0ec2183a220c08d01123f921bbc21d165d09fe046808904fd0a467b191a70b8a0a4437343218c36302c198866c859b2a2427988f2859722c427888b482fb18f40878622829b195429c8e58829712448a08f768023048c0a58011098a259a008c14b099a1314008862f0c86191c3cf8771029a2a643e78907230226fa0a6c62f0caa26f47e583a91f3222cc4fa89b880230d2c7cb814b098a190c18e817b0c5e00444de82c90299004631786470f321d044f189bd1356204c40b8539029a3f2c6e68613059a0b2c1d48043075612747cc8011092626e435b8427082637247dd8c80829b191c3cc86550c4a14e47e591170f21052e091814d02fa052c32587a30e1622a439b88fc82fb1fd40a6814b0c860c840be83770c961e643b087f912da223c15c9067075239fc2368965093a25bc21584930be645546bf43778c961e843ac896b03ae08ac4b2435183ae34920bec64b0f321d8432a891b111e0ea48ca891509e23e6448b414d92c2052e46e89f30296176c31786450f461c2c3cb86ef029a0ae43888f69088105362ed88990cfe3da447f414b93e6237431786450f421ac43cf87710c860c844809181132a14fc3e7909700f622b44c48071131a04a40a5814d15e205f47d28b0883970d440e5837693e71fd446ec8dd0c860c844f989bc91bb18bc322864306421e643b0888f075227cc46e4a4380fa011444a91829483046c08c8a46947f43c47fd49ff8bbe1ae2216d0f10eb510663f4842d0831237e3ca87e691bb12747cc8493084e35fc4d584131371044e0e689fe821704c4099810b022522ae46f88dc888322cc4568441115528ee530915d14cd0e7e1e98363873e1272195c363065528e61a38e42946f035c6f345e98c0e) (q (ReplayFast.packedGroup 6 0x3ffc09a85f105c6215209ac22f02a60d243218fff057602fc334866506b20d7c2d78c9d034604d44498b1f08be283c2988b7f02c9068e334835d235e17d42328f7a817f054c1a482bb06b202fc0d1837f01a502261ac835f069221540458089242a496a069cdd704e2034c0cc41a382a60aec1ac80bf026a0d247ff8855051a068c3d690f9141e27e20d1c0bf05760d641178153051a283c32185af08de045c18f81659802085209ac34903c21d2c04d921501a7067408191e0817f0aec1ac835f045e054c1a48643235e1e0409a816505860dfc05f88970a1e3fc442a40bf86fe0dec0bd85af08de02fc65c8cdf1a1e34f46c78c8910c2375414a81a30886098c1388d5517b2021401e80d30d0105960a982bb06b20d741a48fff02ca18f444b850f10aa28e404d811113e5059611781530c860aec1af835d06b205948d785af08de24f419586470f3e1a0c4ff890a86570c7c60042e38692078418f838c82cb46bc0f28fef05c635a428386190fa613940b2841b084648c4161802d13690aee0a983490c86184c16082bb065612b429085a70efa17c418f8df10711169e32181530c260b0415d832b0bba0abc652862917391486290877d0be214447f98a808a4317d4652846508d63dd2195c2bb0c86054c30982c10cda18a419585210b4e283c5c985a7045e054c321861305821484336863d20e216bc16183491bae09c45d1831f1bda40ba2d3c1530c86184c336861b1986098c6ea45218cda186433885110a1e47bc540432b9fde169a15dc153051b17646ea421592862f247fc4213a1fe3fe20a9c625068e054c83985dd0576084c1468253042a1e3c7fc86830c1218ac29085eb1fd20cac4a4452192b61ae44a3425390a241cc31f835b068e493474382d321ae094c7a48ca5065302ac22d42bb82a60aec1098329068e43c474c8123210a14e4195d0730bba1e9c428835b068e18943c38879055e092c1c58277037607ac3f3421382a6214427d90730f4e0d6c1418bad042618945cf82cb1ff2182c31685cd12f6287445942bb82a641cc2ee822f0576287c194832b0c0e279489f43cd95221ae453b432b8c8e3fe43cf86590d06284c35c8a0486531e9c42890730c7e0d6c1a3924d21d63a1c16990d7065621841298b2b1e920e2c65280ed0afa02ac59a42bb90a213ec3d3907306b60a0c5d688e1042628343128ff90c1618b42e68a09143a23a2109d0eb1d0e23545954153879a054c10942159d32249a109c28d068e242c47e8905118211d4317835922d2191c40782af0f3e1e841c586830eb207244ff86730d71054e32d83cd0a42189487891af210a048c356896b12be259445487f308ea3fa47c9855716de3fe432e85dd0bc6178415d821504260eac314860d0df2054c194866c8d5b0f348d7865b210a28fa32dc34706b2203c1e6852121e2048c32d896b12ca451c23a86471f9645a43cc879f0f420abc3ba86830eb20e2c63286b9039225bc339c63d0ce5196e321862f0ea23f2c32d89b30c7a24e232dd0b10f421d643cf86830f321dd43a8853906b233ac2ee866d0ce218f427d8a7b0f8226fa290c22f068e287c31289cf12da26c423a862f216245a43cc879f0f420abc34386830eb2260435c83590f0a17741c589bd097a14821e6c3cd228e1ab48d7908502463f2c1d48ff917360b2a1e6c64311560abc32d85dd07991ab6117888712ee46bc3798ff90d5a23822d3c3470ce2142c28688610b4d221e32188ab055e196c2ee89771739203e12d8887101d196e1ac92630cb645b4338836f0a162182460c28d11fa23fc3178e9291570c7c3c247d78bd645b23e0c4bd107505967f7841b02c91d3e12d8a170366297c00b801b1f221b9c30f8aed1f151b9e1c78d6108411ab624889350dce23045cd45e98f421d6411545578bd2155c7fc46138692169e18f838685570aac1c54419a4be407a20bc019046908be7f68419167e14fc20b85a70c86425c1db88390c8214fc191822f061d13061db83bd1fe620e43c08a47102911e67088b2a88331fd420c445b85a61d3c19c4279a44e36f206ec0dd04f1035e06b8de28833106422d913107723e64519841908b613047f68479119623dc3568b4f0519130632b865521762a3223cc6250cba3fe4385862d0c56184c4758a7f0f82253a22dc41914663fb42d38643050600ac22d8a0709820ee47c6849d020e047470183230c422b4c00c847889831f5c2608ff90c5a23623ebc6251156191c305862d0c5617344758a0b0fae2a1a455c6250f36293c64288d2883328cc32589371156118c20c48ab926e192c5198fed0b4e190c47a8419883222aa47ac2d30c7e23d440a44198f3e1a0c3cc87750832048a49bca330b4e0a0c015845b141e0b2c89f445b8c7e0b4c1b2859d08b60072455d1630c4a192c89f88ab0f31106632a8419227d23d61d29035126d19fe0b7867e915723d44554937864624da4e9c4df0b9d0c1e18385ce92af2e2c5918b2c927f187452084a2926f18744e94463926e38ec7cc839708c5058e3d3863f21ae058c49f89569747005c08d80b297371b9c7c8412785aa049a4aec35b0c7e1eaa4a4c95d08ea25225c9c9431ff12dfe321831e96eb0ff42954b718bb637525b5d1471ff12da63d685eb0c7a2d64171902a8be717cc0914a7b8ea227424ffc905024627fc48745a78bb6) (ReplayFast.packedGroup 6 0x221e24986210c320e8470384670a5640b20cdc879108a16a402b861902c20d2c13b819b066a40d432983191116161c71748798c321d12012c6190e8a005600a8025043e2cfa437c7ad05062ea4066486985e20c7242dcbf71bb614aa283c507092238ec50c90cd1f021402421c21d043600ba420c3190c760c8a41bc0e721a90fc6143823b07e1089e0fb8b190476089a409c1170021201e7c5861f071d1d0e29c8dc90e861d8c2aa47f39dde3eca3f8c5851f991a7e06a869e8f63111421587b08fa702148034133826204cc00b80b51bd91a6e34d87d30fe208ec59184ab15d51fc659684ab15d11f4e5c58241047e31623e0c1b9037642223d7c1471ad61e1e0a08be88e47303c5f287870e460514573478797ca48ec564476b8ed631d463b8bb3076231ca3b5c13f0ed51a6e34d84ab18b63a945774785880a14ac233917a8ed7334c5e28ccf07623342368c6d1122d1d468b7849e8e9f2d941f08b668e97309c5a6813918e11c1e0a383ed02822fca293c5eb0a4d1c160658eb88df330c456a814702762bca36ac07d015a1fc20f8c1f1018e3a7235ec2a120e209da210d01f08411ae648c812912991ab607887f0853b0a74717469b9646340a340c83716b519ce09d8aba8ccb11bc64e8e2e8cb70f541e980b917f5183624d84048c1340d438f92148bd315142e2c59f0939049e12b81268b4f2c1486f43db95be2c041ed8bcb19522f2c5e08bfe8adb47148e98e2e866f3f848e283368a0b14141c445458bb6151410d856c8b3f187484b87c88b3718ec32945918cae13f473c454b8c5a26f2298c8cf127d14861a191108a37189c42145059d820e1a25ec34712b912b631082d505ae1f1424f835d0239123e2b886d488ab007425c812e86af0b4c1ab845521ad119680f842688a31e9c28988508887046c56543ef875a0fbc5d7443985a607cc1a1912706ca163a218c63f06ca114220ec26f021d106e55c908f0b3d101e04e8ba286ff177463e4369a17e048a1aec84110ed0c86321834921f907761a4835906d2449c89087070cd9057e28785f1112d045e0ab80890422045c6ea85d92286077208bc08902ae190c6ea826f022d04d60af82c10269065e01690a282bf07947f7924f0b7a057c5f7819684970ff424e42159b9639020bec34d0fad055e0ab90f1021e08442ab4157821e08440be81570aad05f6087821121c608542ab415782fa0b2a087c22f02ae26c4015c157011208bc015810f137907ce16983651ec9043e4e780bf9396092c25e85e88057055c11780bf03e6043c01588e0821f07cc05f810f0b220c82087c157045e043c547432182ae08bc3128a830caa1ea47fc876b0c120d720f9c0bf02ae08bc0f9810f11c107ce1178157064202fc1bf89bd0c5a3fe408781f31419043e31f8344817f043c27c822f0112055c008896d045e055c7fd86570cb2271c05f8980821f08bc0ab88b8817f043c05f43078c3a0c1a190c22f0112055c4c9424b937a04844e741f385a6092a0dfc2830c7e2c7c33586bb0a16166a0abc32102ae06fc87889af0e9e048c32a81f286ff18943818705100e1d6a190c157037e25e487889af0cb207ce84189aa837f07cc19081bf05a618fc141834506ca1aec1a182bd206e0a4c6528dc501550c863a781bf82ae07cc4bc86590c7e0d144d582cb0b2102fe35e8a171f163d9481e80bf002e06fc0b98d610a0a1074437424b9eca38fc81e4157849607cc1b281570e9e43c4278863f068a173435d88e306fe191c2ee853908623d820abc32107560ebc1d4855704960c943128407024619547fc87a90c1618b43b58f99116626e4409841302ae447a203c74f04950dfe47185cd1f950d76305863f0c4a00ac2e6841321ba374a125c24b03e6048c842835d21e200ac165435d8c4a2dbc7fc83a90c1618b47cc897b1372239c88f424b86fe1764312832107520d7432c8ff90cba183431686f91f32248c91f824b11ce0cba1aec35d1ff218b44bd437fa1e22864165435d9f322e7a1a2c911021e2052195c4d11bb907ce0f990f1059605f424891fd042907ce19083a901120044117864306360d147fd8aad0b5e0cac17381f2868b0224008874f12be19645b5432b8112190c32b832b03da0c740898aa286573e644c743218c4a171430486071fcd0b8e169881485773e644e242958f321e7c3ba868319d509867a58f53080908564d984f91175082e24f87c5245a12720d1c20b0641049e2a5812682d711ac0b541658d3610e2036c65700d9058e05888d482c30d2c0b0406989e601a20a9c63f068904d67f78b3681a7196471b40bf81d20982050c7af1c7502260a98349011221440508dd704e202fc0ed91bc817f054c044907301420a7c32182c302c6214405f80d30f4e144a069c7a71fde0a0c41940bf8a223fcc56840a181120d6c0a987a710a241cc177885b03b62cac05088e50fce09da050c22f02a602241ad885b10a241cc17781db16561e9c2de86430b5e20fc06682a904ee02740c581911d422cd46f8907306b6216c3d382ef03b603341548b1f0b7a1214428878111ae3ab4310883914aa13ac1ce8397080d0226117815306920aec1ac813506fe190c05f80d306f60b0c334866506be0d240bd837109a246bc8048089014227f422185af1b1a337c6c281a70a36123c4344135857602fc0a983490c86))) (q (q (ReplayFast.packedGroup 6 0x20ca0c6c323086105fe2ec812282f30c5c25e41258c663e7482e410b87723e34029800c8213212409141079ce63af41c540fb979a2f4c11e8ac281df0b4c15e40e983ce077c47287ad0199039675e8a98814b3a348b7810a8133278c5db409585b2066203ac541071e086c10e82db083e00ba039c04d0206063408e400184460002037c053247901861e3853d0aed01761b2845a8097332458a403987ea393a011d27324be45ea007cee901a1001e23580cc8003001c6628023000e33140008e7d1835003608e8107093900060008d3707fe34a2000c0011d4200040038cc5001a0c4c60d400d801e2ce2000c00d1a62001c6628001033e008e0118b38801b003459c8007198a008e0078c1b0e3e289a007c1471a7100365e78d3d000201f41fd8d39076234ca003c001001a2ce40038c63026e39ec60d4007800e306c0a28d38800f003459c8075000334e40038cc50002187c30d80b5027e007463140078002187c30d80b501da2ce400e8a268003000459c8d39144e051c60d80b51c05000646c8d37000234cc0778d230bee34fc0528d3c800303945e7808101da33140778d231a72000446c8d37019e008c6988007085e34d41cb8bf709c61344655817f0342003c0ae80fb01fe3ab4631400f888e018428e8e690d6602bc36282b503b1001e46c8d37088e03b466280e5179e34e400088e9016a285439a87330e321c943488b731836003c00383c909562372007c0e5179e03b46628b731836033c05a8095001e05ec0bf84d10e4e32aa011c0ed198a03945e788e911b234dc21b803f142a1cd43898afe801f033c05a8b73012a20d4092400191b234dc69d80010a2e34e2000cd3b000234cc0118bcf00723314076800f07ee34d2007c0ed167201cc46c8d37089223a4067800f08f61ccc3488788801f03cc691808100c2236469b844911d2033c05c80b5086e0a2c6988d21072e40ac14284230b72003c73786eb0d3a408c0d68c631e2632aa007c28500c2093c7d481f5001e33dc440849900961a7c0d681b119560424631404b8e320f24259849f0e3e318a01cc0730102018446c8d37089223a406780b9034e00e4128869d0e6203a4737847b167210bc21b80ef1a6a34c4691804b1a7a1004471403980e6236469b844911d203a459c80ef1a460a241428d2f1a42017439a87330e321c9434880391a6a0e4c21787ef089e10542598cab09a2318c19a81788073236469b80cf0516329c67b81ff00de0cd401c8098851710dc41583971a61017647488d91a6e033c23d842f1a7a017469a40e980d6072446740739a7e01cc69180ef01e6235a053c4d1205501ce46c85f71a6d017641586770b06407a011c0e7198a039459c800d829234e2000cd3b0002003469a839d00462ce40778d2305160a1469f882b1a41008e0068d3500ba348c0798cc50046050c60d403982fe32aa011c06b016a008a006c8d91a6e112405a80730e6a1ccc34687130e4a1a440068d2301d203cc0778bcf198a10bc5b988d28047380c54d400d91d2236469b828905160a146978d3f1a4200345e783331a62029c01c802316710cce8258ef909a213540bd8063195500e68e580d0801b039459c8d3d1a7e23a446c8d37014e34c401c842b001a0e4435583b30482148a039c8e911b234dc067847b085e10ac5e78d3101d2348c14586888003236469b8d3b00022f3c07280e901ce2ce469180730bee017469f8d3d1a6a029c3d88d3080e72ce402d88d91a6e112406787310666235454d405d91b234dc2fb8d3f209234f2000c8d91a6e34ec22488e9019e02040008c6300ba06c438686a50e621bfc23d842f1a6a377426884ff095234e2000c8d91a6e34ec22480cf017202dc0588001198a03b438e8b391a46016c039833311ab40d465546899a7e029c69e4073806623a446c8d37019e1a24398807308f617dc8e584371a7e029c69843f7967200cc46c8d3711d2035a000c08111b234dc69d844911d20fdc128800111aa035c69a48d580b62ce46fd83fb1a790fde47488d91a6e033c398847b086e10bc6988d351bf634e41fb88d491d3236469b80b907b234e41f383e11a623bc469941259836049469a48e3872e20ac21183bf1a4216e42b28fa919ed04960bd817f1956040c09248dd9c06318a467c0b5119d236607a80f111af02d459c8cc5119f2a6c0a188ce91ab052459c48d39536233e7018c1a90e718fc65d908890032004439474f967617d21f6ca6507da1d3a465cd4d1ace08fc5c248c18b0e0aa47ee469b8d36245a271c4e318fd22ae00c8f2a87db0fb41f28d9090f323cc46e46a782361f220d9d1b3036602a233cc011221e35ea339c2d313ba116a1f1c6230783095c2cf419b86ca19b2012c9011a260fb41f08b2c803f21e442285a9110e007c0f6879500f23a7483f8ee1094a1864329849514d214ac0108ead1e920c6416f80250e0e066c09c8c9307c6325a0cdce23186d00960cd8025170a04ae57d813b15b5009657b80cf004a020c2ba8a5315fa2b745bd80ff0352060401d84470ce604ac1e086790d3a17dc1448b8f0cd2299233cc03b0302020c34886791dbe28dc0fa890111022e0a339cfb90d4d15d61f08ae315ad066e00286731581009658883e11615007e25288450b5221e4012862103361c1400f87eb0aea05820cdc8450b5221e4249819b077d) (ReplayFast.packedGroup 6 0x431c0e084790cd90ec62628a82875f450c28383af09e213144d543af898a26e2193c3a3075e0c9c11f81470f0d0c9e5678327161612ac57243af8e96030c1938b1087470e8c6a78b5487472fac061430b8b9617d2069c8a51136034c45342e9922e255c34d84cf0e7a39843f782e880b30c2c3d783a302760162185c30b14ae090411f8c10875703b453443a38f5e353a1cec5851df6437a14ec29f05390e4623a84f505721eec0eb878d0f161c2c3ac85191efd04de3b58cd518f204dc615404b809631221c7c4750ff50bae5938cf518ad0afe6608ccb0476335a15ec2bd031601e210cc4bb05d503568738422812f189423a88650c0e45a2006c00d094900f67f68020804b18643278493092218840128899120600f41b88e39070a077c1c189e31b8a198419c87bf043214ac77d846107da126c3578561071e0efc529896100620a2406a82bf0dda1a4404b847302732e1464b81391875086630c852916b507a658985a3211e08c42e19274807b0c6413c849100f20e8c44387950c32193c3108ba713c219b418a8f0d0b0e11842b68fe11dde3bfc2fa40259206009424e84a50c320c44329803d06fa06e444389e11e1a118201ec025094a003424e86190ca6193c30e85330a5e117433481e906320bdc01e41e98a5e0094299866908ba127430c864f094a003400c861d1c723ed401ec457212e16c2012c6370ca63b243278379093e187471d865323e2226448187230d5e0df478a81b90632007c44389e103d20b7c17b8f0d016219a4086838f14a6170401283bd0b61009643c84930f920efc0fa85530aca00941f8803d04310e3e26187070aea252c80d892486f301542b8811d14ea156c8e041a18a0e227c1bc87d9071e18e43278653026a0c645ad850d0a162ea48d988330342161c0fd438f8a0e0de444f87d9071e37a21bcc507113e13c43f08de906f20e3e09a831904b61fd4448425b8c6e2d6c2868ba70a1612b412d837f816e0dac0df859c86f321143f08e450b4a04d448191b312aa411c351837f03410536313814c80eb495c03a42bd836a0af2030c63100c1017e02f87d286ef41ac35e433d877217a219ac34b080d0bb628382ec863b01ac52c4311808e23b20fdc63f0ec905ae0f2816a82cb07ec0b242c796ba203215dc54506ed058e05a8162852b0b7c4f5425b8fbe2a52121d06f02e5088629d8ff483ab0df42378b151686051409f8acd1d562baa0bcc179024646bc0484179812220940ea81790442273c0ea8295012105e60bc89d483ab07544e782219fda02420eac96b0122045c4ea89bb135e18dc072812903aa268453184810986325a0eace4513a2242c2ef876d07220492048c02b13a218f40ea822106f2273c48581d5005627440488123135e264415c916b066908860488123132208841c989ce8443075401589d1104a176c745886304360c3a0eac02b13a218f40488123135e26444ea8393139e14fc117839d121608443cf82b90dc21a0c12185ff0bf6088453185dd22ad02468d990f1012225fc0ea89d50c4a1a1c3cc839c83ab02444bf91b321e2264401589d1242e0eac4e78b970e05024601582e713a100ae4d78091139e00ac4c8890b0572268423985ff0f1a1c2c3fa838e812302444bf86590056268429b89af18fa2e642ef90f12366048a048c02b1342072c4e789af0a6e11cc1d68baf18fa1d9c3b085dd0bbe1cbc3c181230bfe176412d82af0ba633e420780910875072e1a18f96805707544ea802b0396273c315899112160ae473f8b9d024617745f641cb80560d0c0ea89d50c56264440f8b7d21b6438c3cc879f0f421e8c10887750d061ac438582c7135e043c63289bb0246450c0f9825b207a25ac18e80a5055e04a42fd9169039631bc2f29225062100ae0ea89d50c5625fc32c82bb16fa436c8718ff90f321e7c1088683135e0ea4312802b086a366487c85f902463e4422185dd0bb2340408c833c8577273c1dc81d513aa436c3cd89af0c4a321415d41d5875e189c4c88de912160c6415c83b122d641741d48f99135e43e40ea875b0e2222da1d9c63708710ec632c8a3503e625fa1d7d179139d0e761ce8646852b26ec31689af052a46bc0914295a3ee0a520eac3b10726048c31389c521f2321432e87630e160f1c4ea81d520ba27441d5c5eb1c5e483c48541d5a1f2189c1e389d507621d6c3c1865d0e160ecc4bf8825103e208c1d483ad07560ebc4d08e45093a129448589bb13a2122c35382b91a4a3a243188dcf058e07540fa85fb1f26069416890d8878f0ec41ce8ff887670e4c0f981228763195c32c89c50a4a25fa1c9c9af072626bc2ee85df13a20ec419a8e2f0ed20d341e5890a876319542dc8627135e27544dd862d0c8e114c3cc91430eb610d4833890a873b18b44dd42958a7216e4323829508a50e4e29c890b057217ec3c187610eea15542df83918752104c15d438f8226349448543798b4a194219ac5530a72213472280208367150484b407580ea06ca199c7051e2d0c36191830c862f375413885bc85b7269c71d42bd8316237a15ac0e90cce14ca084c9cd138604244db428b891a1222142c40f02a2201a128c18d0021093e2338a4c83630df471741ad9bd20df4844410da1de0d94169888b021a21ca0d3c65d1f261c2c236922106f1068614190df1c5e1adc285836b06ca)) (q (ReplayFast.packedGroup 6 0x2c2028c9bf1c720254061802912ce088c025906f026241ac3d28acd0f0e3082025c21100d6259c1118245137900a64df8de91c72025403188ab046a00a402880c301ce259c4d589bd04460d1c07680fd020e04cc5758abd027e012c1c282810bb2048c2ef876d08660492099c0950052018c4558819008e1f247338844820f35445a18ce108060fec1b440fd80d6090407e8917070a0c7207ec141029231241c28c6081db09145ab8cfe80c738e46f4805101ce018c1be89bf12ce088c6f48e3906ee01641c3823880c726fc6f480951166014471c89670446030c073872300d60ddc3718347137a38ec0768247055e09dc031838a81db14dc36e876123361552073cec920ca4222061d1790051014601480951c723a840618051046a08dc00c80b7013d030e2d5864f0812185c2ed856b07e6053c86a40519d42025471c80510f4a41bc09888370e45016602c872280a3025471c8051068e039a028cea1012a030c357805124a61b42061cde91d4200a404a80c301da01661c2805881db030c39140e78262041c00b9252818715c449d40b1828e030a020ce1d094202d40768e3507b500a64ce89bf012a38e403880e712ce088c01491f100fa196c0998e1d016e03b411b8995028a04ec6244029822a26746f48e3903aa0b646e08207046a41ac11b80b1198600a40fa80b7018e032c0b881310df22bdc1768b7b15fa1d2c5998b11078603f404280410cfa0932176c115133a04ec2ba848315f50b665a1814502762c547398aea81cf267403889bf012a37a471c82d905da0f242b883d3115608d4073822312cd039e4ce80e7168e19341bc43c980e22b7457084c90c9a27bc1118acd046e36240f5872285db26742b491f1008a01f444a86c70cb604cc70e80b701da08dc09b82ed044608ec4f784c9182d0bb660f8c2107ce307216cc99d05b226fc71c89670446267403882ed0cca2b32176c99d012a15c41e98571068e3e5c53a85b10e410b668f8865b1c3a1b5453341bda3e2225425241038a8e16146ee85ce812b06f404a8e45137d02564228de90c9a0d241e481e51c4e481452d809505b20bbc081835905d90f26240899d0692290c0388179099211dc5c243ab88de254a16cce2705b247aa1c3cce109490da66a28d4d17a2165c6a44307a2721efa15dcd531ade08ec11f8d1f1dae2e3a11ccd5118da04ec0a0813f18462d1c73e892c837b211471c856f0cca38e44b382230ade06f42d589bd135608e42ef828d024508e629b8e3912ce1bbc114c13502f106f61a485b1133a37542b08a4301ce30141f440e791b627d41f583e51a8102c61e983d5005a08e203cc46f20e20e1a03bc0b100ee0d1c32f8dd703da01e40db80e7108a18dc844852906f21182058c3470cbe375c0f68e3b094a216c1a3865f1bae01e40db80e7093e1e543e087e7003e3f5c07a8e9b004a18742e785d504ca02c42d841b7891e381a073c0250cbe06dc5ac83471bae01e477080e724a220bc19185ac81cf06dc0de85dd0cbe375c1a381ed0a0e0d0c0878291142226dc114865f004a2d6453840b1804a0d1c32f8dd703da14ac53486630162039c079827704b2172c4c2859f093d08a685a8573004106f61a3865f1bae07b428380251f120c1c10541b7868e197c6eb81ed036e023c01281bd0b6a08a45b480a88453197c6eb8265043615943e8859f0576386c2be41bd8cbe375c1a3807903da00940de8507205506de1a3865f1bae07b41a185b720fe0c8c0108b631afa1fe41ef83e51096376c6d1410b8fd62c72012c0250422197c6eb834703da06dc08584a5093e015c24586190c42124c24a83c90a5629a41d584fb016208a442183bf07962b4c1918e4507da0b2c1b443ed8246275c4e38d9b13610f2e24f84950a563ab41a3831909d90f261a381ed0a52278405d86808217009432f8dd7068e07b41e4852913c2489c32f8dd702150f2632f8dd7004a014c006834700f206dc1d583c90217042c3d243c98cbe375c2b8842906861ee41a38e0714ea157c4c288410c7e00441f641b78cbe375c1a18462804b197c6eb83470f2a01e40f68343079200947f98f770a1220143f382771c7609740148500804b06dc01283cb0cbe375c1a3879503da0d0c534800d01e600644da41b7804a0f2c32f8dd7068e1e540f683430a5200344f0801904ba107a012c3cb0cbe375c1a3879503da009429489e1036e06e41ff83430cbe375c1a38415211e107e74f8276882b3cc413b825d003200a408e849f083e18644458fc0804b0f2c1a1865f1bae0d1c03c8795079207b428a8425075600941dd852b14d203cc13b908f04ba00a4756811d082a107e19184ec882b0ee41ec810f0752391477682e9113e034c1d88407a0aa048a1fbc62712190ec65f88abf161900961a3865f1bae0eac1e5834300f21e541e481ed084a043c77883ed13820ec453488450c6e03cc1bc8277093e423c012805980b2245a1f6c3431bd22e8443583ec87570eac0f643ed947a28046578a508797197c6eb80e70e2a3d4c25243c9965221640798996876306dc38f923683c7078c1d7c4cd13cd078e0f183b1079219541d7854b1ff10ec60f184cd0762279c1e4c22f0fea042a0f1c1231026154c1d7865522860a0c7fc85570c5a08444918819099a2ea44378021152a078c08743c78c7e0d0c8888365221a) (ReplayFast.packedGroup 6 0x774020405b893a1864327805100b616c4240806f80420e74230405b893a186472289210046127430c83491baa18847cc805b071648540ee91e080b710147cc8df3035901666f48fe3032e41bc011834900ae087c0ff8201040621143268815002609cc81080b28047008c02c86c7009245e43d2800d093e338483a4059804637a402c80a100a200c40148e3900b6015c037864d0aca1e948378197043e0efc098834703fe07f472283f507fa19848d7826f013605dc39183a306fa07ac37c8ca5064e25fc25f81390bee0aea04dc20103fe2bb4710406f8046016c83a849f0f4a159c706405ba0f2008c6f4864d013615740378e3900b212848b7805a8137008c3d284a4812b0fec704402380b200c40148de91c72211431b908921be4484072837b0f66008c34d8ce11bd20164844837b005238e431b80e50062211486f87b32242008c34d8063894a011c0064023849e161401140599bd238e483280510062025430c84930922193c031838106f63ca48c6917d1c5e1d348208f97235e09bc3b78e45037a22bc24d805880c7014404a84911266186432784931c72018c2e18231013622ac252406380a2025424889331bd218643278e110926125471c906500c63ac477384a5068e3e5c8d787f31c8a163c1be872280c700a40258e3920ca00c404d80630d35012e0258efa816319944728230813700a471c90650062338404d869b0cca485c72288e51dde08c204dc3f51df502563e2849f023a127431b864f06f247047229179235e12e2028c13501360b6c02880951e92027e393849e80a304d46f4809b05b60144297838303be3e5c159409b826a37a40288e39013614ac7bb8bc70a5e0df41c283831f2e082c30c861d0c42124c32783a1067211642d884830196117c0f4409b9bd2026c1c18f971c7201446f4809b026a082c30c864f06fa0e0c18380e90b61026e09a80511c7214cc9028a5b090602dc07581631fda19a410586190c9e16c422b82a124d5025613c8051812a14cc902917900a23f8c23f83471c1a09bc42a838a80a3030c04d8095005238e46f480511c8a00c40588a6b01a21a6c1c0837b060e027a068ce3901b21292058c0c30162026c04a853308fe00a471c8de900a23914018864f04f6186424f80d90d3603441bd83170e2903661d588ab04690346592815b01f5030e04a8533062202b474d40b1876a129409a8570813f02542978de90a1a2c2204dc0950a66027c1e78362812b45e404d8094813f391404f409b83ca37a41c28e39005201447228031062215c445587a5046a1a6c59a804b1dee14aa04acde91c72014472280950132026c04fc04b07ae11f4295409b806237a400d81971bde016204cc2370196208204ac1e703ca37a41c28e39005201447228031012a3a8486a809f082e1a6a04ad1af1c7237a41c1837d03be07941c2802900a239140188377093e129474d8e3b012a122c3108e35165e2dd47d983390df213ec0ff8327024625e44c18d9b12f9025671c8de900a2391401884a5165e199402c405b835a1c8a028ce7320ca14ba025c4671e0616a46fb40419d4239f474791e7033100c6014804b097e05e42838029009612fc0bc8e390986240c722890f22f2243429b88fd0062226402083f712121234028879302ca23fa028c7cd00b5012e01880291c72012c7468571012a46bc21388fd080e44da025ce390ea2014401880291c72012c094809917ea026c0c08bb70d5e129204dc129188a06d471a849e81332fd4628872303063a8404c4095806215c428084911f3246bc33f8af480b713ec1844051913200c60148031097e08a2018c7f5006101063188635123900c64828e3913c602c40bd8de91c720dc4018837b18f2014462f80411d422bf46ea82690fc631c2028c3711c7237a4058837b18f2016c0bd8e511dce31a457e8dd5050e09d4028405b98f205ec05b809b176e010462f85c318d20a1c3db803f0066323c57e8ce1193d01065db8c79042239d453682768063010417780b118a205ec16180310186317c02d809515fa375406c827104c62edc638809303f21b3a02dc04105de0b0c04a80b100820bbc0618c5f058600c46288c8b034a2a7c1fb817b06e22bf402d80d91baa09c41318bb718e20204049828f1d6e1a4c34786950d1a1c3436480d1082207641d68778818709bc6ea4031806237b457e80370066317c1368bb6816300a4094804a812b067c031ce7b0949012e71c88fc808337a41fb80291c720dc40e4837d070a39cc0f2804102521ae448a91af123e19548c4404182f6322c63c82890082317c76b8afd009601469348bb6809709d40ca4041851205ec70a8bb71d4206440c5819504d22bf462286e50e9500a648380290c72193c2d4899d0b4a02544de8071008215c444a804b1f3226e48d781231356109c5b6404b812a00a431c864f0b4a01042d4857114e9010602080290c72193c2d4899d1bd201c42d289bd1c72259c3a884a5075247c43918ac506fa0e0c37c849f05ca0b84330848b029a05fa020c095116600a431c864f0b52267408a804b23e2011403e8e090081012e71c8de9005218e432785a90b4a04543a8804b00b21fcc252404b822a00a431c864f1c72161c3a881151bd206c43914029937e38e46f48095018600a44b38223009641bc098906b0f4a014439182d9070a)))) (q (q (q (ReplayFast.packedGroup 6 0x29242da863d0a4d057e321864882b7196421641558c7e0db4468866e829f195c78d41278a7e1904169862321d6167c10d812681631f3c7f680b0829b45340bc40b1845e19040a68179226245340aa90f100da1e843ac879f0d061e6c31280b106ca183c0a741558696086c899830f0b890536320814d03c61fd42838072829f25e447f87bb12e905363eb87ad0a0e17ac7c482c706061082036c64b03c6191c315862d137e0b9c323862d0c96078c31589bf0bd62064305862512f6450c0df82830a0e225c2e6809711ce13ec03688b282870874117406980d219d2057c069015d04e684c82328267490c58b41318a162002092c5450152477203ec2830631006607889c7242e272448480011bd20f643c88023208e26e400080710c6e0f6426183c516f6011403e86c723e201ec2b480b7015200642c781251cd607ea092c6370b8e09da078c023024a207431b8b5b0a1a2e9c00089b90986142c4c783d9135a0eb423981310392073429988b5090646cc07880f702461f545b782b9034104c64c78ecb05722422092c9b902f20004313863721f226b410c83ef22922e7c17389c88227008c82340fda48a413204bc0b7017220ca043c61b19ba06ac31e83590bea19c40e39002800303f44cf89cd121200044c782b9135a021c0bc85cd173a45a42ee846d139a0c8c4dc84c5103a14ac6ae85330a161fac14a86bb12d1021e4c782b9012d00064e68909135a044c0bc84cb0c961e7c3d083470d061d64225863f0c7a021c4b4831f00022722089c9cd0112084440e89b9056a13144e48215067a271a07ec99f22f2391401189c7131e20744e489090c4e0ae407e8b9f12fa1c044b481132366096c4d6812310ca0e4a089ce4513922424011898f057245e44e380fd12fa2e7c31388b502aa00ac16581a681fb39146f4802307660c62076c47703ae3b2a072c3d91cb5021e31f863d08de01e2042c63f0c6e0c7a03cc6370c7e0c7c31e863f00f20e2431b8e731fda16bc9238973022e25b2041c8e502be0332040c2eb027e05245814073859617ca034c07300d202043cc81130c8e18ac41685eb0c5a1c0c8b6834d1d121f72040c08120ee01a2040c0ed0ffa020c04286f702260cb41a689d90fee18fc3cf86830f96400490f407f80ea1ca2039c0e50f3201cc03f886d00d2044c1b880110106021c04080850ec21bdc39580fd07522df42aa843f105a14d430884f10c820cbc43f82e310a503f63a0849d00fe21b404180870916124443f84f109b901fe03980691ec61ddc3cd80d880e701cc4168069010a35ec0914073905201a40898371002201fc07e807305a63eac1e082d323620cfc7a4877c80e701a408983710022190c0928fab064601a4089837100223c1c8478072824b01a408983710022190c16b8125211e2334063914e824b01a408983710c860c8c039c11306e2020c0408085195a2f5415e8073199a30947508143169503f629f806902260dc4008863f0c86020c040808506ca0dac07e8fab20f60c144348bd5195a0af40398ea1180d03f6034811306e200441b5836d06ca01a408983710c86020c042822f23ce398c1918cac81f719543ad40e580d203660f1864a80d303ec3de80d9024a039404180870102206c4018179102e074c246806881b3049407d80d9103613cc3de40d981b218dc092807f0106021c5ad84fb01fa1d2426d881a81fb03ec072808301021b0c40180fd0f79049609287fd01db0d0c076412581f61ef409281298a0e05e2092c113010602147ac86bf0dea0cb41a680d91eb21b0c3ae908909f6205c25f91f282270394401410789f21ea206cc0fb0f8e036408984f7020d044e06c80870102044c360872d0a0e21c4384888c8227039442f80fb0f8e020c04080fc820f141c44640d981f61f1c072885f0106020444184f301b203f60e6818681b303ec3e384f30106021c35f8e2b01b103ee1a580ed887a1982073c5072295039621e8e0c81b31374246887a81a3161c8e940c382ae46cc409402f8c3a12542488493011a1b9c19a802e81673d5c1428dbe816317e48cb851e814b061439f8e5c8143023410f409b872a29d2046c02d0bb2153c04d4051811a014204dc25900a101be8ef809b005d016e0cd88f080b344cc0f740518ba22b642ea4041805e44cc08e403182f2044c0e788ac80530e9c41c40078376001a011c05100b63e646f4802906fa008c0ed918c8053028402d849d0c32193c24980510052391424081bd00dd00a602c802300b61274252811b06923fc443b8e39075640ec12b80590046016c24e84a502360d247f888771c720eac81d8dd50926186401480a50062010413189210d3502865b8802280b7008c422805b0ac2375202dce3900b602847228664814338e402d8eef0161016e6f4802300b6485c72280270b2a38e46f4802900a2016c7228023242e028442e88450c9a009c238900f069202cc31087c510620e548148ce100b200c4052869b04e248541bd918e816727ec1cc81af03390286011805b242e391401384711bd221143268e39201e3bbc16e89fb02c1016e6f4884519c2193402c80231c7200a41a480a5006200e434d837b235e0b042c7405980460d2402c805b093a159c330405b80b2008c30c864f0ac6375202cc023069241bc0cb8fe300b2127425286190c423754139826f00b6) (ReplayFast.packedGroup 6 0x13bc0bc40b3824238a40594039a4ae3f8a00cc643075e006404185d70a8202fc01c821d0436031491e815f0b6a160c62182650cc1031692b8866817f00640b78082807308bc00cc0c312da000c02e91b30021000605f81170002008c0b68021003203c451484c9018a0064495816d004201c45168a23078a06f45bd8b8d07a600e41b140f1803224ac0b6802100e2031451681bd1446130c1e284b116f5031600c800101e2031451540ed8c76193a00cc0f10002271c0b1801902f203b44844165876e0ef441c40f181e2000208bd0470001006600c800182e227340b2822f022e0d2c2ed844102d6004400083d90286157c49f4171939a045c0b5801100da1e643b080010246271c8d689ac82df175c6eb416b8bb205aa0b6c3d9000105ae6eb816482cf11cc010406f868601ba0b2c00102ca273426688b5017e263c0e685cd017e263c12a890882cb00640b280bf131d05960b2817881db0ae40764165916a00040e9890905721b6c4d64163a2f2008208bc003139902fe0018023139901760158157132500ae0b181570c5e189408b86470f3226c44de805d138e141c05f802a82c718bc16f81570c8e1e8c385801102c6275c0be837282c7055c15c890c80ff0b4c03f83a502de291c1de830d1f2105861a182d30c7e0f8c88640d988d23bd2062c63b0e8900f60628d24804303640109217007a2692062d2710e0500f601e898901b2240c15c8163018a05848838dd882c3036401089030c6e0584302880913360e440bc85070cc200045ad84fb1b36048c0d98541011a2614433416380421fd406c86370b660d1426c41618bb600820a5c22f043a086c2ed81430a86059a06cc9a90c4a03140a5816101b21d6c7fd879900da25c20b0c02102c21fd42bc4161841e052c4d48625018a03640b089e91d2201b20b0c0c51ff5036631280fb0f3203620a5c0211352052c2eb854124ae050e0a1863f045e02c410d85b50f9247b4342414b935208bc0a585d70cc20dc42eb826b12060c6c0b08a788297262400189a8822f055c45c40e98de61d6a04fc1f30506141c04b81be810f3e245fb902b14e619c2041c0030021001e1ac92630682020c28381e503ce021c890866d0526001a043c08303ca491430c861b1c3e141c04f4083810e020c1ac912102d619b2043d24506b20d0428281eb1c1646bc0118087053201e4336858f063e038e1698328810f0d641a080870b3102264a28902810721d419d40039fda000a02ec6572401000e001834900ba076c1af838901062dfa02ec08900ba038c0a5859900ba022407181652006177404180e90296078c0e481170c5218f432287990f3e1e5c3d087750d061ce43ac83cd02c62a24537822115250596041808901c603a40a581e30392045c02e80fd0c7a192c3cc87970f421dd439c875902c62a245378a9322b22a420b1c22b147627b20a5c0e301060c8400140fd8cde11ac33640e9851a000a071c3590106022408b805d12ee28341098178811304d4001408380061e9c1ad80831fde16f414188608107000c428835b0c7e0d2402e84510b3202240e082730331000e8d7808301fa038c02e864306de05d4074863f0f4e0d6c839858f0ede078c2d782a5016e043c86a87a5000503a6071805d01d103f6071805d01fa0d6c074c11711c225dc07440fd8efa03f4286808383c6017404183d90002195c42b817881fb18f43368347029603f437e414b9ffe3f8c20e827e81fb18f433685f10efa01740b1851281c70d6402e80e30c7a05b45a8866d078e03f42ee811712ee0abc5ce40e386820d64407805d0295020e071805d01060d1c1ac880f0297052c30d8e1f19ba043c12f80fd0485052e14989f681c701740719073022e2384041896301d328347fc40e3810648cc071810f01d249440cb83d1148a2d22074c45f1dc1038e1a380e9010605942fa846901c648cc010810f029637943bf416582ca17b4087814b1fc621820a5c0e3068e008402e838b06b619a408b88e1141a14b40a5416581c60d1c07480832466017405a80c90bea3f34087808d0d4205c410f40e3868e038c074c29f0555038e22f921d0107038c3d688e50c7a48cc02e834702da05dc08b816511c2225c33684fb0a9205fc0748083071a3a9c087417f822e2834312827d0ffe21f43e181e30dd105de1a3835b0506058c0668fff083a38320b2c05d022e23840b2416d8f5a23941ac88a124c6058c5b0416580ba17ac08b8a8f16d5020e43082c30105038e02e80e3022e0b340b28359022e0174506814b00410596010863d01c6045c02e82cd0cda17ac547814a81c718f4919802100ba0dc41ad885120e6343427d816504a62a2c0bb80e32492068c266816c82ef0174919825302ca2144686835b11ca0dc401084cd09f618f4545841b02db0b7c6cb8c9f196e47446ad80ff12fe0a3c205835282cb21443d3805d1c1d052e89f84c711dd020e286889280bb020c0b2805d1fda043c8378197216e46bc0a5408386923fcc14681650a22143c7f685070c8621840b681e110aa033404180790c262e5415485af0f0202242428cbb1dae065c939883902e3015c5a4416d8692121a0b2d1af10a2045c7f6805d0de6141c0bc89b109ea420c4de40ab8a2205b4865405d86b21fb414c83410c8601e40b2866d063e0b4c33980ab00b9059603c87aa82c3)) (q (ReplayFast.packedGroup 6 0x18fc31185350a9a153c2aa83a90946046c08c804080a7010c0918811013d010e036879f0ee21e643b0879700ae189432a85391fd6223c021805f12f2204440589ab0a0e18b40008053091a21bc30a89b3059e0b4436c85df00b5017e03687990c4a03ec1d48f9921f1015e321805704a1016e030806880af07cc0614053816a025a027c4e5000100ee7bb8000800f001c826886100f203f2019c5b9216a00cc5428a7d14c201b427a80e90f3100ce4d8803302f100d601484750a4205447c280010a4a094c85a91e911f64622019c65523d2276a014c3650a420d0c31f83b31c5e42241e384e101c500960b0855f21d618fc0b08365127e03ba00fd0eb00fe058200ec5db06860b4c10d8257225a3a1c06e400f872a0fd41ce400b801609cc0058de9108a007c00e90df1c5e003c7f186371d4e3ce42858197004a00a43af802305460ab418c4029838a087c6fe84570b6100961fe8a44803f002c3fa88450aca0874006401d801e002c422801f003a485c8bc85651f2e09940128eff09be1272012c45f248217d200ec01f0cd2003c28684fb003a211400588c10bba11b401185070002195c0cb906f025e00942d885eb0fe600d40b9849d09161884445903700b6084428380010066048c01489b10d2e262a014c4f3005100ce28380010066048c27880288067232401988c2806b0d2c80a8661009e099c387402989ae104c3018066804b007c286800b1bd221140078197154a3f8c01185070c6e39143af83fd08b217bc0128053005100ce15c85a1069e22a2012c00f0d52211200fc52f003b003c22f800b0f8214a407a920d06123f8c90b874e801f003c0058845003a065c02580d921bd007690b91790f21003e00e800b108a008c31b806500ae15947f18197043e37f41018533001e0f640098273003e16c2007c01d00ca002c02b88450aca37a40cb85330c6e087c0fe81ff0402080c8378fe30752008c03e85070002008472280a108ca14ac0098ba704e6142c085803302e601bc007802502562fc420383a3047e051c60f40259b622f7c65a8c3b1196134c0c080d2801f002c6f48845003a01942b28fe300ae087c10081ff032e00841018637002609cc01985330a56142c08580230a0e02842328e4503fa00940074033869613a41b382a6801f1454019803506321e5416f85f50b82035c6ac8d65001e352a019cac115ba00ec5c14025803a01940058057108a15946f481970a66087c0fe81ff0402080c8378fe3004601f42838637014211942958013174e09cc285802502f605cc0bd8515076201dc5348445000a033c21780d708f600cc3988ac7159e2b3456281a900bd009600e8ba7001609cc01085071bd2028431b821f0402119472281fd1fc6008c28a8319004a0dfc5dc80770bea001445d8087006a035c5f840878fb62b5a03bc14702762aec57c803b8076035a032c461080a008200ec00b108a3b5c73b85328017002c00e80f701e614ca00ec00b053a008c162400b8c6e20fc0058277003a2d6c2868130803b1ab400e405b913e0fdc7f4401d80ee11fc005883f061221146f48023017202d405b82770a0e0c6402d83b3106601dc23f8845001609dc41f80b7016a02e46f4830900460c6402d85b1076603d431b80871c5e329418580a9003a0192043c5b11d920494032c3790e45016e31b8087160e0234334806508ae016a046c63706ea38ba043c50705aa0bc428187d7207101de6f48023017202dc41f800b04ee13a418c8077010e176c2ec808d1c8a00840db8460811b211431b83b30b62068c3c24087907e02dc274800b00ee37a4011831904ee18dc043808d095a1e12046c02109621182043ce4500421eb442285070c6e11842c281030afe162c71784570662188a005c83f004637a4184850d0a16021c05b808d1d42002a046c86f0631002e41f83090a161434043800b0c6e02348d980e7013a1fd44228de9004616c405283f9005311540148318814b002c3fa883f0c6e023442285b11bd2008c3c284ad06310236005834b107e18dc184850d0a16021c05b88011bd2008c046836106310236005809d23661fd441f8637061214342858087016e211404685b108aa044c256837e811b18dc722886f0d31021e3f380cd01d614ca005c83f0612142c011808701d6002c046402980520dfa046c3090a1a008c04380eb0c6e1a044228ea11bd200842d583191c8a06fc38d84550e45021e24b853280ef044c141802313c213ec2998795039218dc283884500ee008472283b30a2a216c0438ba704ee3f8401083f50b56338401186430392008441f83a90002195c1dd84ad004a0ba418a808d07ee227c1a6886701a60e6c08a898d113a0292043c021108a16ac283885b0c6e044c72283b31516008c13b8fe107ea338414183a90002195c321851513e63a6424d858f08aa0ba40d0834d07ee034c1cd83b1126224a203bc1130506141c31b807706ca14841a183b31c5e3714071407782260f6431b82830a56142c13b8801016e3bc44228de900ee2ae400e80870bd6161c33481a30629021e71782f7217901de422811319c218dc141852b0a1609dc40080f902260f64295850b0c6e0a0c40080b700ee097477780251f2d01de42283d90a56008c2838e990b62021c3348076822f0e6453a40f18a0e0002062c179117e261c25789c2817f) (ReplayFast.packedGroup 6 0xc3c8809119d100e67228002806b000c8bc89b1071e2432010c02112ad008e0118002806706240f6402b8c4e0fdc34d89bc804b0f5c032401d8016000a00cc08b011d001e6fd801e80070104001801d0a2a001c25f801900de00943da8fed2169006601c80190f061bc401980030692007425f80030a2a001c037822b1076072427d885100560b24718834d0bf900ce3a98019803a001c00186590a36015a001c01d006a000c00e8039008213f425f883a8007007401c80110086103c02784fb00061d4c41d84bf0081000e0088019003a00e400386590a3600cc00140438032007401c8043000d00d63ae870b006a014c8a940438022196403b8011216a00ce1dc849c8033007401c84750a2a001c32c8481008600d4020808d00660044028840f1bf6016c3a9822b1076074c27d80250076006424e83a90ef22abc2598397216a2a741de8fa50a6202aa02dc47509ea2ad43ad4051803a001c28a8039008200cc008808d090211d432c804f09f62ad473c4033811a11d42c888bd09fa123488d8601216a048c41d840f0bae1d545ac873b00b6024425b401d8066019c091800702f2007400190b5007203c427884130cb21ea48058e2b0bba177c02d889709f62124020401d80721fd407881230826014402d87ad010e007402987cf155602941998ab280a303c42098051000e19642ef87e90ee61e3c012860512b1019e0bc85d901e201a431e85eb0fae151c44b8b5900ce0cac6964069a36603c4003832500b600740218025216a056419e8041014a292c0488aa1155e489c041403380d205e2003c007006502c607e8592805302c40058028816306341ab80068003000403e40af970213545c340ab8c7e1a12037c06f02f100068aa8000811f023c03e4069826a01a401240a582ce00e2034c0f1004601a2050d08922fa163c063859281030ed424040758022127a036c08105d6328409e8b8e80bf11742c9401f8022013a00ec051004a001c0198039003a00d4343870300be007c32c81070dea03c40ac89d9005643141a685c880bf00e401280070066196400e8035020e38ac02884fb00ea05e407881591cba010200fc01f02f1007600380330cb2014402f878f0ee600448d7812301422144027801d00d902860088bb1093a35c403e401d8c7a19ac02785f10039017e012805f00d3001c01981590072010c8d78fed0246000c29c8041163612342ef874300b60ad4034405f800e00cc32c80510f5238ac02f401f83a6007a010c3e10041027e1f28020813b0fac010407180e2008204bc3dd004102461e28020811b12ec010408789a21092041c4d102e901fe2688e4a8003139c000407d89d6000203cc5a9073901760058a1a803f349400f40078562048c01c8073039642d402e8179000e0004209828b0081001e003805d02f2072c85a8039056228d424880779f061de2003c0390562048c2098001081e01740bc81cb216a01cc51a804318723dec012800709f600d403ac1d30af501760e5800300720ac409180430a0e0004209807500b6177c1108dff0ef60ea43a3805d1346127203ac0390562048c28380010826072c00180730b1a0ac409181cb0072141c00090b5112e010427d8ed280e713c427a8129000101be23a803880db103c3f4805a800f0d040558359000d015e7f6800280a30144283805680d30eb401040678c3a274a030c061170211345bc4061888e11145bb40038006276a02fc00301890176001810880b7000c4ef405780060a42029c0032369014600188f88087000c41e40418006270a01cc003136d00d600189988067000c4c3402b800625ca012c003117d007e0018912803b1064211401982d20002008c4910001000e00191b30031000e00e80190bb2190c00192570a820cf40a14003803a01040018993117201b43d1870b0e6e004200ec041003a25b4001805c803b043c00c80390085006600e80190022007c2838001010601b43cd80410c4a32144d8401f83c6000c020808300da1e8c385879f0d060b7c3218a93145e221415c8d2520ce3a242fd81a501c217842f180af0df60d541928032803b1fd400f85070039007e00c8003012100760f180728033020c001864303c60064058822f003a007c041806d0f3618fc312814f000213047cc401f810601b43cc85150c4a056c46285f2803b086c16990eb0686007c19b80248033078c28a8083000600440208643003228c40198a310caa289428a803514410066041806d0f461c2c1a8401180a200ac008801900ea0004059890680330144015834300221454321805300320b4c9338127003a0cdc001863f06ca052c00f80ee80a700ac02880110a2a190c029894912a2000c04185bb003e0002029c02b00a2176c1a180110c4a486c0f1864b0f32014c27a80fa80a700ac4a380030cf100ae48288ff0cb200448f4890680230044036879b0c4a05e4015890480a30104486402b990a03c2008c0030056010400885b90fca010e19e801880570044020891b008224bc8d9802a8083189402080c300da1e6c021849100ad00be24884930c3a1764028802e8087030c03687990ec2014c0214057990a0002029c0532366043a029c06d0f321d841088f830ab101060018157018601b43cc8761008218848d9804382463e0c447404180da1e643b0834b0086014c8998123005e))) (q (q (ReplayFast.packedGroup 6 0x1dc01a805d0222161c154858f04120814046801d00ea1294047865f014e175201ac04300360bdc034805701a2081446088ab00ea129400780b5013a3d4c13b40338086015c17c81c3001d009e1a58086804b01e404c402380860bdc90c8068801f007400740138026010a010c00b11610056041845f0145003e0588076801300d40108916800b0014020800f112a021400a8067018600cc2ee87f1004600241fb8fe900e62412004c00f0082001444a8015018602140338025093600b400986df0b0200cc3f8857d020a0bd402a8847004e0bc42b78035013a2b440678071170a2de45a08afb16ce01842558008806b232c4ab809f056d00ce0208005001e00540098085004a030c08b809b0c3e0bcc8554025808202140128066802b003c0028033112a0052019c0050082003c042801d00ce00c62d8802f80ce126c00980550ac2156c1db86610c4648f40c782d510720bc4413807d24ae000a012c895004900b62b29238804b019424e803509260162011ca97156e027c5584015806a0192007c023000a003c73e8e7b1d1e3a8429980b9004a00b4008849b0926164c5a28015005e04fc6738ce309561c5c4a0402f9b3e36945ef8db51b6212cc2198940805b003c733801a804b0104002800f1cf63a8406780b91cfa14cc01192651caa011c7478f2300a2325c63b8c4f176a025c0bd811906ba02140168015192200943498719007a004424d8593191a129c64c40259dbe317491c849b012600fc6464015801e0fec00d400f801e001400a803115f500560078023000a00545c280c51682007408f8b85008200dc0c98033012205ec08d808b161e004c042835d01fe06a416f84ad015607d418a8b5303720a1c11286d30dae1ad4702815d1e7e164c5c34023801e0014024802f003a00c457d8023004a2c82018c0411d1a040417a8e03206a3ab404280c9161e00ec057901f1689009609f8b8480472d0402880410326008c0488013010a02ac2568b8916a6009411d917b1662183491c402f800a01440208e7d1cf63a3c0428533017200c43d29239005e00442c98039014500c60248041000a004c7508e7d008e3a3c79180310036054c73391e7242a375a018c533001a00c420082be8093010400280151cf602e405b8e8f1cfa14cc02782f700720bfc008859300ed0056002800f00a201048e3806f1712016c01280150082081c7f08005009202f405b80cb045a45ec032805506ba098413b40498082001411982ff005a0122037cb8500820a6c05082fd15f601bc062c13f1641028601c9070800702840014079853a000a025c04b0005016603c80028047008c02c40c3a42e000a018c0230061030606a80028167043400140ab804607c2052c0231db5028e2d38002813b008c74f405d80ba000a04cc0231111025e01188a28123008c816408f804646fa046d17d0005022e0119132810f008c8944083a1be000a03bd089000501be0118e9c80d7224400140699c5e000a033c64f0005016e326800280af18ec00140538046262a022c023115900de01181ec804b16a4001401380460c62007c00f009e03b4001400f8006003c00280410b52004c027805305fa00dc011806b0e0a0a6c4638233093600b401240379ace050463b4015813218344274013801e001401b8023047a010418c8003004616ac00a8003004601042d485ab0c9a01ac02b84ad04e6065c91c8b910f4a004c3068dd70f0a0f5c1378609205a04ca01bc0030b5216ac0078037121e24348c28f9e806f008c020803703ee011436586cd1cca1a2c50180a31da901160fb8037042d003e0078005008a008c02080571d9a016a02bcd1700ae050438f8c5c80b708fc06d803701ca0fc202bcd17029232f2022c003004645e4035800500823d447f1819720de080c42085e70026183420685a91241003e001800522f2003c8e38052801f001402282411a3233f402b802d076a003a02bc0030b5201043268d1700ae213c17e814118b9011600280450035015e035804992421832022c0030b520104326806b00a6011424e806509262482022c02300aa0ed424d81d1009202dc08c8a690089014e6a681490282331c38f8c668093392409c40458046228c70b81ed19de0504627401b908a000a007c00300d601041208d1919fa19342d48233040e0194065917a800b000c4228005094a100456d849f092a30ec0078c0d02823ccc5f9400f800a12942008adb029230ea002cc3f187600140078c35013e338456d400f800a393c0018c3f001e001661d8c33013a2b6c03d8053185230fc61d8c33013a2b6c0228005012e30d406f8c1f0036012460a8f37044d014e0118c33187e30ec04e8adb012e30d43ce801b0e0a381a028d1790005013e0118319008100ce0118032808737a400140418006360c2cd8041185a3a34641813f02822d7c73e8cda808305140a3813b19b62d7c0968c82807b08342f38276800f3bf400340359c9e0e7a005c0230006002c0bc804303da00d4722914509ee18dc8a68f7f01821d5c1a68683096a19b201ac003001605e40e68041006a00f425f89ab071e241a01ec62709ee2aa452e803d12090106001800b02f24514001800b02f207348a682490572241c020890e8087000c011898d001605e40f681cf097e2aa40118003131a002c0bc84bf03da2a9c8c4898a8083) (ReplayFast.packedGroup 4 0x15c061802e80031274006811902360454011801d0032000457884ad107202040a680048003010c00c80310036015c24e8ce10752003408c811b00ba001c08a801d05e20be431183990cf614d4035824b01820004002801f1e8a19a40bc803b055e005c8a987030ec215544f8401788ea014a006c0430ae222ac00e80070046006c02b800d023a3ac402a8047009a1f1430e8621002202cc0aa8af1007e171c04180d900ca3ce413b400d8ae222ac003801b00ae005c8e0800d0ab6154401c8378800f0454011801b00ae00ac008849d0f8a00640188007049612b400282970232007401040078b62001c73840318036004402b849d0032156c0b289fa8057010c0188e030036007402b800f006a124c24d803f0106177406c80411e7200ac8d982fa8057006c056846d004602a40158657003a02fc7f440418036020c06c80652366018a01fc59300be012c01ec0b91cf6019201dc1330bee01b201ac0430036015c018800f05e2008c2c4849d0c46156c035824b022a46cc00e8005004305e423a80208063010c011801b003a015c05d81c306da0554034888b095a17ac018849c8047010c00d801d00ae0bdc046806901a20aa42c388c11c92163c011803509360044054800f00d602d474784850c1900d6021805700360bdc03480d11c92)) (q (ReplayFast.packedGroup 3 0xae402240058086000c17c801d006e000439180950035000e001800500ee00040118ead1116127a002c0430046015c16b83010629000e000802300ae187c18a803300e90006011801b003a001c006811b00021884249849b0022055401f808301b2000c01c807b09020192001c0a3002a00f2000c00d1bae000402b801d000e002401c800306d6003402e8119167a01fc08a801b04960014019849d19c200b44788017001e05e423a8904802f007405580a52429003e011827706261b42004c0170002006c02b849d005a010c00d8ce1022a008c00e805709020014044811701360bc4004809d001d005e021849d003a) (ReplayFast.packedGroup 1 0x2600a40028001003a01d424f849500060db403f8026800b010c000801b003a00dc00182f90e46338475080ad004a001409b800b1132))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26353 : (runProg 6 (evenMask 217) (s26353,get4 s26353 0) p26353).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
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
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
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
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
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
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4253 := (m.poolC true [25, 26] [2] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4277 := (m.poolC true [25, 42] [2] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4525 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 39] [60] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6213 := (m.poolC false [10, 39] [57] 0 0 (by decide))
  have Z6219 := (m.poolC false [10, 43] [60] 0 0 (by decide))
  have Z6265 := (m.poolC false [12, 34] [57] 0 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6331 := (m.poolC false [15, 39] [60] 0 0 (by decide))
  have Z6333 := (m.poolC false [15, 43] [57] 0 0 (by decide))
  have Z6335 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6509 := (m.poolC false [23, 36] [57] 0 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6633 := (m.poolC false [34, 39] [57] 0 0 (by decide))
  have Z6635 := (m.poolC false [34, 39] [60] 0 0 (by decide))
  have Z6653 := (m.poolC false [36, 39] [57] 0 0 (by decide))
  have Z6673 := (m.poolC false [39, 43] [57] 0 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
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
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h12 h26 h28 h30 h52 h54 h56 h64 h76 h84 h86 h90 h102 h106 h107 h108 h110 h120 h127 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u22 := (R u86 Z1076 86)
  have u42 := (R u106 Z2136 106)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s26353 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4262 u26 26) u90 90),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u65 Z845 65),Z5530,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1860,(R Z7064 u108 108),Z1860,Z1860⟩,(R u57 Z2933 57)⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4642,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u86 Z1128 86),(R Z5800 u107 107),(R u86 Z1128 86),(R u86 Z1128 86)⟩,⟨(R (R Z2077 u102 102) u120 120),(R Z7251 u28 28),(R (R Z2077 u102 102) u120 120),(R (R Z2077 u102 102) u120 120)⟩,Z3328⟩,⟨⟨(R u65 Z415 65),(R (R (R Z5075 u26 26) u84 84) u90 90),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1377,(R Z6762 u52 52),Z1377,Z1377⟩,⟨(R Z2425 u63 63),(R Z7499 u52 52),(R Z2425 u63 63),(R Z2425 u63 63)⟩,Z3614⟩,⟨⟨Z657,(R (R Z5334 u26 26) u90 90),Z657,Z657⟩,⟨Z1643,Z6869,Z1643,Z1643⟩,⟨Z2643,(R (R Z7757 u28 28) u52 52),Z2643,Z2643⟩,Z3824⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4286 u26 26) u90 90),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z917,(R Z5602 u102 102),Z917,Z917⟩,⟨(R Z1919 u102 102),(R Z7103 u108 108),(R Z1919 u102 102),(R Z1919 u102 102)⟩,(R u121 Z2963 121)⟩,⟨⟨(R u7 Z304 7),(R Z4913 u84 84),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u71 Z1167 71),Z6265,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R (R u106 Z2186 106) u108 108) u122 122),(R Z7289 u108 108),(R (R (R u106 Z2186 106) u108 108) u122 122),(R (R (R u106 Z2186 106) u108 108) u122 122)⟩,Z3386⟩,⟨⟨(R u12 Z496 12),(R Z5102 u84 84),(R u12 Z496 12),(R u12 Z496 12)⟩,⟨(R (R Z1445 u76 76) u84 84),Z6788,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R Z2477 u64 64),(R Z7568 u28 28),(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3656⟩,⟨⟨(R u7 Z707 7),(R (R Z5356 u26 26) u90 90),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1701 65),Z6892,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2664,(R Z7810 u52 52),Z2664,Z2664⟩,Z3863⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4322,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z982,(R Z5673 u107 107),Z982,Z982⟩,⟨(R Z1950 u54 54),(R (R Z7168 u52 52) u108 108),(R Z1950 u54 54),(R Z1950 u54 54)⟩,(R u121 Z3059 121)⟩,⟨⟨(R u71 Z327 71),Z4967,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u86 Z1210 86),(R Z6727 u108 108),(R u86 Z1210 86),(R u86 Z1210 86)⟩,⟨Z2250,(R Z7409 u52 52),Z2250,Z2250⟩,Z3455⟩,⟨⟨(R u12 Z555 12),(R (R (R Z5139 u84 84) u102 102) u107 107),(R u12 Z555 12),(R u12 Z555 12)⟩,⟨(R u126 Z1530 126),Z6813,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u121 Z2538 121),Z7605,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3735⟩,⟨⟨(R u71 Z746 71),(R (R (R Z5386 u26 26) u90 90) u107 107),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1767,Z6927,Z1767,Z1767⟩,(R Z2741 u54 54),Z4062⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4478 u107 107),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u86 Z1105 86),(R (R Z5719 u102 102) u107 107),(R u86 Z1105 86),(R u86 Z1105 86)⟩,⟨(R u71 Z2016 71),Z7216,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R (R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126) u128 128)⟩,⟨⟨(R u7 Z343 7),(R Z5006 u102 102),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1353,(R Z6746 u52 52),Z1353,Z1353⟩,⟨Z2334,(R Z7459 u52 52),Z2334,Z2334⟩,Z3512⟩,⟨⟨Z626,(R (R Z5314 u26 26) u90 90),Z626,Z626⟩,⟨Z1590,(R (R Z6844 u28 28) u108 108),Z1590,Z1590⟩,⟨Z2598,Z7713,Z2598,Z2598⟩,Z3776⟩,⟨⟨Z798,(R (R Z5413 u26 26) u90 90),Z798,Z798⟩,⟨Z1823,(R (R Z7032 u52 52) u108 108),Z1823,Z1823⟩,(R u56 Z2828 56),(R Z4160 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4268 u26 26) u90 90),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u65 Z853 65),(R Z5553 u107 107),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1868 u108 108),Z7074,(R Z1868 u108 108),(R Z1868 u108 108)⟩,(R u57 Z2939 57)⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4654,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1137 7),Z5817,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R Z2082 u102 102) u120 120),(R (R Z7255 u28 28) u52 52),(R (R Z2082 u102 102) u120 120),(R (R Z2082 u102 102) u120 120)⟩,Z3351⟩,⟨⟨(R u65 Z424 65),(R (R (R Z5080 u26 26) u84 84) u90 90),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1386,(R Z6769 u28 28),Z1386,Z1386⟩,⟨Z2431,(R Z7518 u108 108),Z2431,Z2431⟩,Z3618⟩,⟨⟨Z679,(R (R Z5340 u26 26) u90 90),Z679,Z679⟩,⟨(R Z1655 u128 128),(R Z6876 u52 52),(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨Z2647,(R (R Z7763 u28 28) u108 108),Z2647,Z2647⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4291 u26 26) u90 90),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z942,Z5625,Z942,Z942⟩,⟨Z1923,Z7123,Z1923,Z1923⟩,Z3018⟩,⟨⟨(R u7 Z312 7),(R (R Z4937 u26 26) u90 90),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u71 Z1174 71),(R Z6335 u108 108),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2196,Z7302,Z2196,Z2196⟩,Z3425⟩,⟨⟨(R u12 Z503 12),(R (R Z5116 u84 84) u102 102),(R u12 Z503 12),(R u12 Z503 12)⟩,⟨Z1464,Z6793,Z1464,Z1464⟩,⟨Z2489,Z7583,Z2489,Z2489⟩,Z3670⟩,⟨⟨(R u7 Z716 7),(R (R Z5361 u26 26) u90 90),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1712,Z6896,Z1712,Z1712⟩,⟨Z2700,(R Z7825 u52 52),Z2700,Z2700⟩,Z3873⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4348,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z996 u28 28) u52 52),(R Z5678 u107 107),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R u7 Z1986 7),Z7189,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R (R Z3094 u28 28) u64 64)⟩,⟨⟨(R u71 Z331 71),(R Z4980 u102 102),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u57 Z1248 57),Z6733,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u12 Z2260 12),(R Z7419 u108 108),(R u12 Z2260 12),(R u12 Z2260 12)⟩,Z3472⟩,⟨⟨(R u12 Z564 12),(R (R Z5144 u84 84) u102 102),(R u12 Z564 12),(R u12 Z564 12)⟩,⟨(R u126 Z1542 126),Z6818,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u121 Z2547 121),(R Z7614 u108 108),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3741⟩,⟨⟨Z758,(R (R Z5392 u26 26) u90 90),Z758,Z758⟩,⟨Z1787,Z6939,Z1787,Z1787⟩,Z2757,(R (R (R Z4126 u26 26) u84 84) u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4525 u102 102),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u86 Z1112 86),(R Z5727 u102 102),(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨(R u71 Z2022 71),(R Z7223 u108 108),(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u127 Z3257 127)⟩,⟨⟨(R u71 Z363 71),(R Z5023 u107 107),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1363 u28 28),Z6750,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z7470 u108 108),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3522⟩,⟨⟨Z632,(R (R Z5319 u26 26) u90 90),Z632,Z632⟩,⟨(R u127 Z1595 127),(R Z6852 u108 108),(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨(R Z2607 u122 122),Z7724,(R Z2607 u122 122),(R Z2607 u122 122)⟩,Z3783⟩,⟨⟨(R Z805 u76 76),Z5450,(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1831,Z7040,Z1831,Z1831⟩,(R Z2851 u63 63),(R Z4172 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z4272 u26 26) u90 90) u102 102),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z864,Z5564,Z864,Z864⟩,⟨Z1874,Z7082,Z1874,Z1874⟩,(R u57 Z2946 57)⟩,⟨⟨Z247,Z4696,Z247,Z247⟩,⟨(R u7 Z1145 7),Z5838,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 (R u106 Z2115 106) 121),Z7273,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,Z3373⟩,⟨⟨(R u65 Z431 65),(R (R (R Z5084 u26 26) u84 84) u90 90),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1391,(R Z6775 u108 108),Z1391,Z1391⟩,⟨(R u127 Z2443 127),(R Z7535 u108 108),(R u127 Z2443 127),(R u127 Z2443 127)⟩,Z3633⟩,⟨⟨Z689,(R (R Z5345 u26 26) u90 90),Z689,Z689⟩,⟨(R u1 Z1666 1),Z6884,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2655,Z7777,Z2655,Z2655⟩,Z3835⟩⟩,⟨⟨⟨Z35,(R (R Z4297 u26 26) u90 90),Z35,Z35⟩,⟨(R Z964 u84 84),Z5639,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1929,(R Z7141 u108 108),Z1929,Z1929⟩,(R u57 Z3032 57)⟩,⟨⟨(R u71 Z318 71),(R (R (R Z4941 u26 26) u90 90) u102 102),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1187,Z6635,Z1187,Z1187⟩,⟨Z2206,(R (R Z7360 u28 28) u52 52),Z2206,Z2206⟩,Z3437⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R Z5123 u84 84),(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨Z1484,Z6801,Z1484,Z1484⟩,⟨(R (R Z2504 u110 110) u128 128),(R Z7589 u28 28),(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,Z3689⟩,⟨⟨(R u7 Z723 7),(R (R (R Z5367 u26 26) u90 90) u102 102),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1734 u42 42),Z6900,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R (R Z2715 u84 84) u120 120),(R Z7833 u108 108),(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,Z3877⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4364,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1049,Z5685,Z1049,Z1049⟩,⟨(R u7 Z1993 7),(R Z7198 u108 108),(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R (R Z3119 u122 122) u128 128)⟩,⟨⟨(R u7 Z335 7),(R Z4993 u107 107),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u57 Z1254 57),Z6737,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2295,Z7437,Z2295,Z2295⟩,Z3498⟩,⟨⟨Z599,(R (R Z5161 u84 84) u107 107),Z599,Z599⟩,⟨Z1559,Z6833,Z1559,Z1559⟩,⟨Z2556,(R (R Z7628 u52 52) u108 108),Z2556,Z2556⟩,Z3757⟩,⟨⟨Z773,(R (R Z5398 u26 26) u90 90),Z773,Z773⟩,⟨Z1814,(R Z6967 u108 108),Z1814,Z1814⟩,(R Z2767 u125 125),(R Z4138 u84 84)⟩⟩,⟨⟨⟨(R u12 Z161 12),(R Z4547 u102 102),(R u12 Z161 12),(R u12 Z161 12)⟩,⟨(R u86 Z1118 86),(R Z5733 u102 102),(R u86 Z1118 86),(R u86 Z1118 86)⟩,⟨Z2041,(R Z7234 u108 108),Z2041,Z2041⟩,(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩,⟨⟨(R u71 Z367 71),Z5034,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1368,(R Z6754 u28 28),Z1368,Z1368⟩,⟨(R u62 Z2356 62),(R Z7483 u108 108),(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3574⟩,⟨⟨Z646,(R (R Z5323 u26 26) u90 90),Z646,Z646⟩,⟨Z1606,(R Z6859 u108 108),Z1606,Z1606⟩,⟨Z2629,(R Z7734 u28 28),Z2629,Z2629⟩,Z3789⟩,⟨⟨(R Z809 u76 76),(R Z5475 u107 107),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R Z1844 u52 52),Z7047,(R Z1844 u52 52),(R Z1844 u52 52)⟩,(R u127 Z2868 127),(R Z4184 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z4280 u26 26) u90 90) u107 107),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z887 u22 22),(R Z5589 u107 107),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z1897,Z7096,Z1897,Z1897⟩,(R u121 Z2956 121)⟩,⟨⟨(R Z271 u22 22),(R (R (R Z4905 u26 26) u84 84) u90 90),(R Z271 u22 22),(R Z271 u22 22)⟩,⟨(R u71 Z1158 71),Z6029,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 Z2128 121),Z7284,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3380⟩,⟨⟨(R u106 Z473 106),(R Z5095 u84 84),(R u106 Z473 106),(R u106 Z473 106)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R Z6783 u28 28),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨Z2461,(R Z7559 u52 52),Z2461,Z2461⟩,Z3645⟩,⟨⟨(R Z702 u110 110),(R (R Z5350 u26 26) u90 90),(R Z702 u110 110),(R Z702 u110 110)⟩,⟨(R u65 Z1694 65),Z6888,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2660,Z7798,Z2660,Z2660⟩,Z3859⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4306 u26 26) u90 90),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z969,(R Z5656 u102 102),Z969,Z969⟩,⟨(R Z1945 u54 54),(R Z7159 u108 108),(R Z1945 u54 54),(R Z1945 u54 54)⟩,(R u121 Z3046 121)⟩,⟨⟨(R u71 Z322 71),(R (R Z4946 u26 26) u90 90),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u56 Z1200 56),Z6713,(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨Z2212,Z7398,Z2212,Z2212⟩,Z3446⟩,⟨⟨(R u12 Z548 12),(R Z5131 u84 84),(R u12 Z548 12),(R u12 Z548 12)⟩,⟨(R Z1496 u125 125),(R Z6808 u28 28),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R u57 Z2512 57),(R (R Z7593 u28 28) u108 108),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3716⟩,⟨⟨(R u71 Z739 71),(R (R (R Z5382 u26 26) u90 90) u107 107),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u106 Z1752 106),(R Z6915 u52 52),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2719,(R (R Z7849 u52 52) u108 108),Z2719,Z2719⟩,(R Z3939 u107 107)⟩⟩,⟨⟨⟨Z88,(R Z4434 u107 107),Z88,Z88⟩,⟨(R u86 Z1056 86),Z5696,(R u86 Z1056 86),(R u86 Z1056 86)⟩,⟨(R u71 Z2007 71),Z7202,(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u62 (R u57 Z3131 57) 62)⟩,⟨⟨(R u7 Z339 7),Z5000,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u121 Z1279 121),Z6742,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2318,(R Z7446 u28 28),Z2318,Z2318⟩,Z3505⟩,⟨⟨Z609,(R Z5168 u84 84),Z609,Z609⟩,⟨(R u127 Z1583 127),(R Z6837 u52 52),(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨(R (R Z2586 u52 52) u54 54),(R Z7674 u108 108),(R (R Z2586 u52 52) u54 54),(R (R Z2586 u52 52) u54 54)⟩,Z3762⟩,⟨⟨Z782,(R (R Z5404 u26 26) u90 90),Z782,Z782⟩,⟨Z1818,(R (R Z6999 u28 28) u52 52),Z1818,Z1818⟩,(R u126 (R u86 Z2807 86) 126),(R (R Z4148 u84 84) u102 102)⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z4614 u107 107),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u86 Z1124 86),(R Z5791 u107 107),(R u86 Z1124 86),(R u86 Z1124 86)⟩,⟨(R u56 Z2049 56),(R Z7244 u108 108),(R u56 Z2049 56),(R u56 Z2049 56)⟩,Z3319⟩,⟨⟨Z386,Z5040,Z386,Z386⟩,⟨Z1373,Z6758,Z1373,Z1373⟩,⟨(R u62 Z2368 62),Z7494,(R u62 Z2368 62),(R u62 Z2368 62)⟩,Z3596⟩,⟨⟨Z651,(R (R (R Z5329 u26 26) u90 90) u102 102),Z651,Z651⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z6864,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R Z2635 u52 52),(R (R Z7750 u28 28) u108 108),(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3806⟩,⟨⟨(R u1 Z817 1),(R Z5523 u107 107),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1850,Z7055,Z1850,Z1850⟩,(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64),(R (R Z4256 u26 26) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4263 u26 26) u90 90),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z847 65),(R Z5535 u102 102),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1863,Z7065,Z1863,Z1863⟩,(R u57 Z2935 57)⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4643,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1129,(R Z5803 u107 107),Z1129,Z1129⟩,⟨(R (R Z2079 u102 102) u120 120),(R Z7252 u28 28),(R (R Z2079 u102 102) u120 120),(R (R Z2079 u102 102) u120 120)⟩,Z3335⟩,⟨⟨(R u65 Z418 65),(R (R (R Z5076 u26 26) u84 84) u90 90),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1378,Z6763,Z1378,Z1378⟩,⟨(R Z2427 u63 63),Z7515,(R Z2427 u63 63),(R Z2427 u63 63)⟩,Z3615⟩,⟨⟨Z663,(R (R Z5335 u26 26) u90 90),Z663,Z663⟩,⟨Z1644,(R Z6870 u108 108),Z1644,Z1644⟩,⟨Z2644,(R (R Z7759 u28 28) u108 108),Z2644,Z2644⟩,Z3827⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4287 u26 26) u90 90),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z926,(R Z5617 u107 107),Z926,Z926⟩,⟨(R Z1920 u102 102),(R Z7105 u52 52),(R Z1920 u102 102),(R Z1920 u102 102)⟩,(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,⟨⟨(R u7 Z305 7),(R Z4914 u84 84),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u71 Z1169 71),(R Z6311 u28 28),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R (R u106 Z2187 106) u110 110) u122 122),Z7294,(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R u106 Z2187 106) u110 110) u122 122)⟩,Z3388⟩,⟨⟨(R u12 Z497 12),(R Z5103 u84 84),(R u12 Z497 12),(R u12 Z497 12)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z6789 u108 108),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R Z2478 u64 64),(R Z7578 u28 28),(R Z2478 u64 64),(R Z2478 u64 64)⟩,Z3658⟩,⟨⟨(R u7 Z710 7),(R (R Z5357 u26 26) u90 90),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1703 65),Z6893,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2665,(R (R Z7813 u52 52) u108 108),Z2665,Z2665⟩,Z3864⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4326 u102 102),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z992 u28 28) u52 52),(R Z5674 u107 107),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨Z1977,Z7175,Z1977,Z1977⟩,Z3071⟩,⟨⟨(R u71 Z328 71),(R Z4968 u102 102),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u86 Z1222 86),(R Z6729 u52 52),(R u86 Z1222 86),(R u86 Z1222 86)⟩,⟨(R u12 Z2251 12),Z7412,(R u12 Z2251 12),(R u12 Z2251 12)⟩,Z3458⟩,⟨⟨(R u12 Z557 12),(R (R Z5140 u84 84) u102 102),(R u12 Z557 12),(R u12 Z557 12)⟩,⟨(R u126 (R u86 Z1535 86) 126),(R Z6814 u108 108),(R u126 (R u86 Z1535 86) 126),(R u126 (R u86 Z1535 86) 126)⟩,⟨(R u121 Z2541 121),Z7607,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3737⟩,⟨⟨(R u71 Z748 71),(R (R (R Z5388 u26 26) u90 90) u107 107),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1768,Z6933,Z1768,Z1768⟩,(R Z2743 u54 54),Z4100⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4486,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u86 Z1106 86),(R (R Z5720 u102 102) u107 107),(R u86 Z1106 86),(R u86 Z1106 86)⟩,⟨(R u71 Z2018 71),(R Z7217 u28 28),(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u127 Z3254 127)⟩,⟨⟨(R u7 Z344 7),(R Z5008 u102 102),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1358,Z6747,Z1358,Z1358⟩,⟨Z2336,Z7463,Z2336,Z2336⟩,Z3517⟩,⟨⟨Z628,(R (R Z5315 u26 26) u90 90),Z628,Z628⟩,⟨Z1591,(R (R Z6846 u28 28) u52 52),Z1591,Z1591⟩,⟨Z2599,(R Z7714 u108 108),Z2599,Z2599⟩,Z3778⟩,⟨⟨Z799,Z5431,Z799,Z799⟩,⟨Z1825,(R Z7033 u108 108),Z1825,Z1825⟩,(R u56 Z2829 56),(R Z4162 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R (R Z4269 u26 26) u90 90) u102 102),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u65 Z854 65),(R Z5554 u107 107),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1869 u108 108),Z7075,(R Z1869 u108 108),(R Z1869 u108 108)⟩,(R u57 Z2940 57)⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4666,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1139 7),Z5818,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2083,(R Z7261 u108 108),Z2083,Z2083⟩,Z3352⟩,⟨⟨(R u65 Z427 65),(R (R (R Z5081 u26 26) u84 84) u90 90),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1388,Z6772,Z1388,Z1388⟩,⟨(R u127 Z2435 127),Z7519,(R u127 Z2435 127),(R u127 Z2435 127)⟩,Z3619⟩,⟨⟨Z680,(R (R (R Z5341 u26 26) u90 90) u102 102),Z680,Z680⟩,⟨(R Z1656 u128 128),(R Z6878 u108 108),(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨Z2649,(R (R (R Z7764 u28 28) u52 52) u108 108),Z2649,Z2649⟩,Z3831⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4294 u26 26) u90 90),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z943,Z5626,Z943,Z943⟩,⟨Z1925,(R Z7124 u108 108),Z1925,Z1925⟩,(R u57 Z3020 57)⟩,⟨⟨(R u7 Z314 7),(R (R Z4938 u26 26) u90 90),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u71 Z1175 71),Z6509,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2198,(R Z7322 u28 28),Z2198,Z2198⟩,Z3427⟩,⟨⟨Z519,(R Z5119 u84 84),Z519,Z519⟩,⟨(R Z1470 u30 30),Z6795,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R (R (R Z2501 u108 108) u110 110) u128 128),(R Z7584 u108 108),(R (R (R Z2501 u108 108) u110 110) u128 128),(R (R (R Z2501 u108 108) u110 110) u128 128)⟩,Z3672⟩,⟨⟨(R u7 Z719 7),(R (R (R (R Z5364 u26 26) u90 90) u102 102) u107 107),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1718,(R Z6897 u108 108),Z1718,Z1718⟩,⟨Z2706,(R Z7827 u108 108),Z2706,Z2706⟩,Z3874⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4352,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1023,Z5680,Z1023,Z1023⟩,⟨(R u7 Z1987 7),Z7191,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R (R (R Z3097 u28 28) u52 52) u64 64)⟩,⟨⟨(R u71 Z332 71),Z4984,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u57 Z1250 57),Z6734,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u12 Z2261 12),(R Z7421 u52 52),(R u12 Z2261 12),(R u12 Z2261 12)⟩,Z3488⟩,⟨⟨(R (R u12 Z570 12) u28 28),(R (R Z5157 u84 84) u107 107),(R (R u12 Z570 12) u28 28),(R (R u12 Z570 12) u28 28)⟩,⟨(R u126 (R u86 Z1546 86) 126),(R Z6819 u28 28),(R u126 (R u86 Z1546 86) 126),(R u126 (R u86 Z1546 86) 126)⟩,⟨(R u121 Z2548 121),(R Z7619 u108 108),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3750⟩,⟨⟨(R u12 Z764 12),(R (R Z5393 u26 26) u90 90),(R u12 Z764 12),(R u12 Z764 12)⟩,⟨Z1788,Z6941,Z1788,Z1788⟩,Z2758,(R (R (R Z4127 u26 26) u84 84) u90 90)⟩⟩,⟨⟨⟨Z141,(R Z4526 u102 102),Z141,Z141⟩,⟨(R u86 Z1113 86),(R Z5728 u102 102),(R u86 Z1113 86),(R u86 Z1113 86)⟩,⟨(R u71 Z2023 71),Z7224,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R (R u127 (R Z3258 u125 125) 127) u128 128)⟩,⟨⟨(R u71 Z364 71),(R Z5024 u107 107),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1364 u28 28),Z6751,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R Z2346 u110 110) u125 125),Z7474,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3524⟩,⟨⟨Z635,(R (R Z5320 u26 26) u90 90),Z635,Z635⟩,⟨(R u127 Z1597 127),Z6856,(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨(R Z2608 u122 122),(R Z7727 u108 108),(R Z2608 u122 122),(R Z2608 u122 122)⟩,Z3784⟩,⟨⟨(R Z806 u76 76),Z5452,(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1833,Z7042,Z1833,Z1833⟩,(R u127 Z2862 127),(R Z4174 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z4277 u26 26) u90 90) u107 107),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z868,Z5566,Z868,Z868⟩,⟨Z1879,Z7084,Z1879,Z1879⟩,(R u57 Z2947 57)⟩,⟨⟨(R Z268 u22 22),Z4702,(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R u7 Z1146 7),Z5839,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z7274 u108 108),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,Z3375⟩,⟨⟨Z436,(R (R (R Z5086 u26 26) u84 84) u90 90),Z436,Z436⟩,⟨Z1392,Z6779,Z1392,Z1392⟩,⟨(R Z2449 u107 107),Z7547,(R Z2449 u107 107),(R Z2449 u107 107)⟩,Z3635⟩,⟨⟨Z690,(R (R Z5346 u26 26) u90 90),Z690,Z690⟩,⟨(R u1 Z1672 1),Z6885,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2656,(R Z7778 u108 108),Z2656,Z2656⟩,Z3837⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4298 u26 26) u90 90),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z966 u84 84),Z5641,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1931,Z7147,Z1931,Z1931⟩,(R u57 Z3033 57)⟩,⟨⟨(R u71 Z319 71),(R (R (R Z4943 u26 26) u90 90) u107 107),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u56 Z1189 56),Z6653,(R u56 Z1189 56),(R u56 Z1189 56)⟩,⟨Z2207,(R Z7379 u108 108),Z2207,Z2207⟩,Z3441⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R (R Z5127 u84 84) u102 102),(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨Z1485,(R Z6802 u108 108),Z1485,Z1485⟩,⟨(R (R (R Z2506 u108 108) u110 110) u128 128),(R Z7590 u28 28),(R (R (R Z2506 u108 108) u110 110) u128 128),(R (R (R Z2506 u108 108) u110 110) u128 128)⟩,Z3690⟩,⟨⟨(R u7 Z725 7),(R (R (R Z5368 u26 26) u90 90) u102 102),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1735,Z6906,Z1735,Z1735⟩,⟨(R Z2716 u84 84),(R (R Z7838 u52 52) u108 108),(R Z2716 u84 84),(R Z2716 u84 84)⟩,Z3878⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4407,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u86 Z1051 86),Z5687,(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨(R u7 Z1995 7),Z7199,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R (R (R Z3120 u108 108) u122 122) u128 128)⟩,⟨⟨(R u7 Z336 7),Z4994,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u121 Z1274 121),(R Z6738 u28 28),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2304,Z7439,Z2304,Z2304⟩,Z3500⟩,⟨⟨Z602,(R Z5165 u84 84),Z602,Z602⟩,⟨Z1574,Z6834,Z1574,Z1574⟩,⟨Z2560,(R Z7629 u108 108),Z2560,Z2560⟩,Z3759⟩,⟨⟨Z774,(R (R Z5399 u26 26) u90 90),Z774,Z774⟩,⟨(R Z1815 u107 107),(R Z6969 u52 52),(R Z1815 u107 107),(R Z1815 u107 107)⟩,(R Z2769 u125 125),(R Z4142 u84 84)⟩⟩,⟨⟨⟨Z164,(R Z4594 u107 107),Z164,Z164⟩,⟨(R u86 Z1119 86),(R Z5734 u102 102),(R u86 Z1119 86),(R u86 Z1119 86)⟩,⟨(R u56 Z2042 56),Z7240,(R u56 Z2042 56),(R u56 Z2042 56)⟩,(R u127 (R Z3263 u125 125) 127)⟩,⟨⟨(R u71 Z368 71),Z5036,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1369,Z6755,Z1369,Z1369⟩,⟨(R u62 Z2358 62),(R (R Z7484 u52 52) u108 108),(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3579⟩,⟨⟨Z647,(R (R Z5325 u26 26) u90 90),Z647,Z647⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z6860,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2632,(R Z7736 u28 28),Z2632,Z2632⟩,Z3801⟩,⟨⟨(R Z810 u76 76),(R Z5476 u107 107),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1845,Z7048,Z1845,Z1845⟩,(R u127 Z2869 127),(R (R Z4253 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4283 u26 26) u90 90),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u86 Z897 86),Z5590,(R u86 Z897 86),(R u86 Z897 86)⟩,⟨Z1908,(R Z7097 u28 28),Z1908,Z1908⟩,(R u121 Z2957 121)⟩,⟨⟨(R u86 Z287 86),(R Z4907 u84 84),(R u86 Z287 86),(R u86 Z287 86)⟩,⟨(R u71 Z1161 71),Z6031,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u106 Z2171 106),(R Z7285 u52 52),(R u106 Z2171 106),(R u106 Z2171 106)⟩,Z3382⟩,⟨⟨(R u106 Z484 106),(R Z5096 u84 84),(R u106 Z484 106),(R u106 Z484 106)⟩,⟨(R (R Z1442 u84 84) u90 90),Z6785,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2463,(R Z7561 u108 108),Z2463,Z2463⟩,Z3647⟩,⟨⟨(R Z703 u110 110),(R (R (R Z5352 u26 26) u90 90) u102 102),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R u65 Z1695 65),Z6889,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2661,(R Z7799 u108 108),Z2661,Z2661⟩,Z3860⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4307 u26 26) u90 90),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z971,(R Z5657 u102 102),Z971,Z971⟩,⟨(R Z1947 u54 54),(R Z7163 u108 108),(R Z1947 u54 54),(R Z1947 u54 54)⟩,(R u121 Z3048 121)⟩,⟨⟨(R u71 Z324 71),(R (R Z4947 u26 26) u90 90),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u56 Z1201 56),Z6714,(R u56 Z1201 56),(R u56 Z1201 56)⟩,⟨Z2247,Z7400,Z2247,Z2247⟩,Z3447⟩,⟨⟨(R u12 Z550 12),(R Z5132 u84 84),(R u12 Z550 12),(R u12 Z550 12)⟩,⟨(R Z1497 u125 125),Z6810,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u57 Z2518 57),(R Z7594 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3719⟩,⟨⟨(R u71 Z740 71),(R (R (R Z5383 u26 26) u90 90) u107 107),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u106 Z1753 106),Z6919,(R u106 Z1753 106),(R u106 Z1753 106)⟩,Z2735,(R (R Z4058 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4442,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u86 Z1058 86),Z5700,(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R u71 Z2010 71),Z7204,(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u62 Z3182 62)⟩,⟨⟨(R u7 Z340 7),(R (R Z5003 u102 102) u107 107),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u121 Z1280 121),Z6743,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2319,(R Z7448 u28 28),Z2319,Z2319⟩,Z3506⟩,⟨⟨Z620,(R Z5173 u84 84),Z620,Z620⟩,⟨(R u127 Z1586 127),Z6838,(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨Z2589,(R (R Z7683 u52 52) u108 108),Z2589,Z2589⟩,Z3763⟩,⟨⟨Z787,(R (R Z5406 u26 26) u90 90),Z787,Z787⟩,⟨Z1819,Z7017,Z1819,Z1819⟩,(R u126 (R u86 Z2816 86) 126),(R (R Z4154 u84 84) u107 107)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R Z4615 u107 107),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R u86 Z1125 86),(R Z5792 u107 107),(R u86 Z1125 86),(R u86 Z1125 86)⟩,⟨Z2052,Z7245,Z2052,Z2052⟩,Z3321⟩,⟨⟨Z387,Z5045,Z387,Z387⟩,⟨Z1374,Z6759,Z1374,Z1374⟩,⟨Z2401,Z7495,Z2401,Z2401⟩,Z3610⟩,⟨⟨Z652,(R (R (R Z5331 u26 26) u90 90) u107 107),Z652,Z652⟩,⟨Z1637,(R Z6865 u108 108),Z1637,Z1637⟩,⟨(R Z2638 u52 52),(R Z7751 u28 28),(R Z2638 u52 52),(R Z2638 u52 52)⟩,Z3808⟩,⟨⟨(R u1 Z823 1),Z5524,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1854,Z7060,Z1854,Z1854⟩,(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64),(R (R Z4258 u26 26) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4266 u26 26) u90 90),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z849 65),(R Z5536 u102 102),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1866 u108 108),Z7069,(R Z1866 u108 108),(R Z1866 u108 108)⟩,(R u57 Z2936 57)⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4649,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1132 7),(R Z5805 u107 107),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R Z2080 u102 102) u120 120),(R (R Z7253 u28 28) u108 108),(R (R Z2080 u102 102) u120 120),(R (R Z2080 u102 102) u120 120)⟩,Z3337⟩,⟨⟨(R u65 Z421 65),(R (R (R (R Z5077 u26 26) u84 84) u90 90) u102 102),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1379,Z6766,Z1379,Z1379⟩,⟨Z2429,Z7516,Z2429,Z2429⟩,Z3616⟩,⟨⟨(R Z675 u30 30),(R (R Z5336 u26 26) u90 90),(R Z675 u30 30),(R Z675 u30 30)⟩,⟨Z1649,(R Z6874 u108 108),Z1649,Z1649⟩,⟨Z2645,(R (R Z7761 u28 28) u52 52),Z2645,Z2645⟩,Z3828⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4288 u26 26) u90 90),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z938,(R Z5619 u107 107),Z938,Z938⟩,⟨(R Z1921 u102 102),(R Z7108 u28 28),(R Z1921 u102 102),(R Z1921 u102 102)⟩,(R u62 (R u57 Z2966 57) 62)⟩,⟨⟨(R u7 Z306 7),(R Z4915 u84 84),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u71 Z1171 71),Z6331,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R (R (R u106 Z2188 106) u108 108) u110 110) u122 122),Z7299,(R (R (R (R u106 Z2188 106) u108 108) u110 110) u122 122),(R (R (R (R u106 Z2188 106) u108 108) u110 110) u122 122)⟩,Z3390⟩,⟨⟨(R u12 Z499 12),(R (R Z5106 u84 84) u107 107),(R u12 Z499 12),(R u12 Z499 12)⟩,⟨Z1447,(R Z6791 u52 52),Z1447,Z1447⟩,⟨(R Z2479 u64 64),Z7581,(R Z2479 u64 64),(R Z2479 u64 64)⟩,Z3663⟩,⟨⟨(R u7 Z713 7),(R (R Z5358 u26 26) u90 90),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1704 65),Z6894,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2694,(R Z7823 u108 108),Z2694,Z2694⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4334 u107 107),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z994 u28 28) u52 52),(R Z5675 u107 107),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨(R u7 Z1981 7),(R Z7184 u108 108),(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R (R Z3092 u52 52) u64 64)⟩,⟨⟨(R u71 Z329 71),Z4972,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R Z1233 u84 84) u120 120),Z6731,(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R u12 Z2252 12),(R Z7413 u28 28),(R u12 Z2252 12),(R u12 Z2252 12)⟩,Z3469⟩,⟨⟨(R u12 Z559 12),(R (R Z5141 u84 84) u102 102),(R u12 Z559 12),(R u12 Z559 12)⟩,⟨(R u126 Z1536 126),Z6815,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u121 Z2542 121),(R Z7608 u108 108),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3738⟩,⟨⟨(R u71 Z749 71),(R (R Z5390 u26 26) u90 90),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1773,Z6935,Z1773,Z1773⟩,(R Z2744 u54 54),Z4114⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4494,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u86 Z1107 86),(R Z5725 u102 102),(R u86 Z1107 86),(R u86 Z1107 86)⟩,⟨(R u71 Z2019 71),Z7220,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u127 Z3255 127)⟩,⟨⟨(R u71 Z361 71),(R Z5010 u102 102),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1360,Z6748,Z1360,Z1360⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z7464 u108 108),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3519⟩,⟨⟨Z629,(R (R (R Z5316 u26 26) u90 90) u102 102),Z629,Z629⟩,⟨(R u127 Z1592 127),Z6849,(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨Z2602,(R Z7719 u108 108),Z2602,Z2602⟩,Z3780⟩,⟨⟨Z800,(R Z5443 u102 102),Z800,Z800⟩,⟨Z1827,Z7038,Z1827,Z1827⟩,(R u56 Z2831 56),(R Z4168 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z4270 u26 26) u90 90) u102 102),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z856 65),Z5560,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1870 u108 108),Z7077,(R Z1870 u108 108),(R Z1870 u108 108)⟩,(R u57 Z2941 57)⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4667,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1141 7),Z5819,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u57 Z2095 57),Z7267,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3353⟩,⟨⟨(R u65 Z428 65),(R (R (R Z5082 u26 26) u84 84) u90 90),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1389,Z6773,Z1389,Z1389⟩,⟨(R u127 Z2437 127),(R Z7520 u52 52),(R u127 Z2437 127),(R u127 Z2437 127)⟩,Z3620⟩,⟨⟨Z683,(R (R (R Z5343 u26 26) u90 90) u107 107),Z683,Z683⟩,⟨(R Z1658 u128 128),(R (R Z6879 u52 52) u108 108),(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨Z2651,(R (R Z7766 u28 28) u52 52),Z2651,Z2651⟩,Z3832⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4295 u26 26) u90 90),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z954,Z5627,Z954,Z954⟩,⟨Z1926,(R Z7132 u28 28),Z1926,Z1926⟩,(R u57 Z3021 57)⟩,⟨⟨(R u7 Z316 7),(R (R Z4939 u26 26) u90 90),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1177,(R (R Z6563 u28 28) u52 52),Z1177,Z1177⟩,⟨Z2200,(R Z7333 u28 28),Z2200,Z2200⟩,Z3430⟩,⟨⟨(R Z540 u76 76),(R Z5120 u84 84),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R Z1471 u30 30),Z6799,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R (R Z2502 u108 108) u110 110),(R Z7586 u52 52),(R (R Z2502 u108 108) u110 110),(R (R Z2502 u108 108) u110 110)⟩,Z3675⟩,⟨⟨(R u7 Z720 7),(R (R (R Z5365 u26 26) u90 90) u102 102),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1724,Z6898,Z1724,Z1724⟩,⟨(R Z2713 u120 120),(R (R Z7828 u52 52) u108 108),(R Z2713 u120 120),(R Z2713 u120 120)⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4356,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1044 u22 22),Z5681,(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R u7 Z1990 7),(R Z7192 u28 28),(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3106⟩,⟨⟨(R u71 Z333 71),Z4987,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u57 Z1251 57),Z6735,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u12 Z2262 12),(R Z7424 u28 28),(R u12 Z2262 12),(R u12 Z2262 12)⟩,Z3489⟩,⟨⟨(R (R u12 Z571 12) u28 28),(R (R Z5158 u84 84) u107 107),(R (R u12 Z571 12) u28 28),(R (R u12 Z571 12) u28 28)⟩,⟨Z1553,(R Z6825 u108 108),Z1553,Z1553⟩,⟨(R u121 Z2550 121),(R Z7623 u108 108),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3754⟩,⟨⟨(R u12 Z770 12),(R (R Z5395 u26 26) u90 90),(R u12 Z770 12),(R u12 Z770 12)⟩,⟨Z1790,(R Z6957 u52 52),Z1790,Z1790⟩,Z2761,(R (R (R Z4128 u26 26) u84 84) u90 90)⟩⟩,⟨⟨⟨(R u12 Z156 12),(R Z4539 u102 102),(R u12 Z156 12),(R u12 Z156 12)⟩,⟨(R u86 Z1114 86),(R Z5730 u102 102),(R u86 Z1114 86),(R u86 Z1114 86)⟩,⟨Z2030,(R Z7225 u52 52),Z2030,Z2030⟩,(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩,⟨⟨(R u71 Z365 71),Z5030,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R Z1365 u28 28),Z6752,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R Z2347 u125 125),(R Z7475 u108 108),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3546⟩,⟨⟨Z641,(R (R Z5321 u26 26) u90 90),Z641,Z641⟩,⟨(R u127 Z1598 127),Z6857,(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨(R Z2611 u122 122),(R (R Z7728 u52 52) u108 108),(R Z2611 u122 122),(R Z2611 u122 122)⟩,Z3786⟩,⟨⟨(R Z807 u76 76),(R Z5458 u102 102),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1836,(R Z7043 u28 28),Z1836,Z1836⟩,(R u127 Z2865 127),(R Z4176 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z4278 u26 26) u90 90) u107 107),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z880,Z5573,Z880,Z880⟩,⟨Z1893,Z7090,Z1893,Z1893⟩,(R u57 Z2948 57)⟩,⟨⟨Z269,Z4704,Z269,Z269⟩,⟨(R u7 Z1148 7),Z5841,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z7279 u108 108),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,Z3376⟩,⟨⟨Z440,(R (R Z5091 u84 84) u102 102),Z440,Z440⟩,⟨Z1393,Z6780,Z1393,Z1393⟩,⟨Z2454,(R Z7548 u108 108),Z2454,Z2454⟩,Z3642⟩,⟨⟨Z692,(R (R Z5347 u26 26) u90 90),Z692,Z692⟩,⟨(R u65 Z1689 65),Z6886,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2657,(R Z7787 u108 108),Z2657,Z2657⟩,Z3854⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4299 u26 26) u90 90),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z967 u84 84),(R (R Z5654 u102 102) u107 107),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1935,Z7153,Z1935,Z1935⟩,(R u57 Z3034 57)⟩,⟨⟨(R u71 Z320 71),(R (R Z4944 u26 26) u90 90),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u56 Z1191 56),(R Z6673 u108 108),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨Z2209,(R Z7388 u108 108),Z2209,Z2209⟩,Z3443⟩,⟨⟨(R Z545 u107 107),(R (R Z5129 u84 84) u107 107),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1487,(R Z6804 u52 52),Z1487,Z1487⟩,⟨Z2507,(R Z7591 u28 28),Z2507,Z2507⟩,Z3691⟩,⟨⟨(R u71 Z733 71),(R (R (R Z5369 u26 26) u90 90) u102 102),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u106 Z1740 106),Z6912,(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨(R (R Z2717 u84 84) u120 120),(R Z7843 u108 108),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,Z3879⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4422,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u86 Z1053 86),Z5689,(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨(R u7 Z1996 7),(R Z7200 u52 52),(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u62 (R u57 Z3129 57) 62)⟩,⟨⟨(R u7 Z337 7),Z4995,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u121 Z1276 121),Z6739,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2310,(R Z7440 u108 108),Z2310,Z2310⟩,Z3501⟩,⟨⟨Z605,(R Z5166 u84 84),Z605,Z605⟩,⟨(R Z1579 u63 63),(R Z6835 u108 108),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R (R Z2581 u52 52) u54 54),(R (R Z7650 u28 28) u52 52),(R (R Z2581 u52 52) u54 54),(R (R Z2581 u52 52) u54 54)⟩,Z3760⟩,⟨⟨(R u12 Z775 12),(R (R Z5401 u26 26) u90 90),(R u12 Z775 12),(R u12 Z775 12)⟩,⟨(R Z1816 u107 107),(R Z6972 u28 28),(R Z1816 u107 107),(R Z1816 u107 107)⟩,(R Z2770 u125 125),(R Z4144 u84 84)⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R Z4598 u107 107),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u86 Z1121 86),(R Z5736 u102 102),(R u86 Z1121 86),(R u86 Z1121 86)⟩,⟨(R u56 Z2044 56),Z7241,(R u56 Z2044 56),(R u56 Z2044 56)⟩,Z3317⟩,⟨⟨(R u71 Z369 71),Z5037,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1370,Z6756,Z1370,Z1370⟩,⟨(R u62 Z2362 62),(R Z7485 u108 108),(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3589⟩,⟨⟨Z649,(R (R Z5327 u26 26) u90 90),Z649,Z649⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z6861 u52 52),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2633,(R (R Z7739 u28 28) u52 52),Z2633,Z2633⟩,Z3803⟩,⟨⟨Z811,Z5488,Z811,Z811⟩,⟨Z1847,(R Z7049 u108 108),Z1847,Z1847⟩,(R Z2874 u120 120),(R (R Z4254 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4284 u26 26) u90 90),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u86 Z909 86),Z5591,(R u86 Z909 86),(R u86 Z909 86)⟩,⟨Z1911,Z7099,Z1911,Z1911⟩,(R u121 Z2961 121)⟩,⟨⟨(R u86 Z290 86),(R Z4908 u84 84),(R u86 Z290 86),(R u86 Z290 86)⟩,⟨(R u71 Z1163 71),Z6213,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122),(R Z7287 u108 108),(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122),(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122)⟩,Z3384⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z5097 u84 84),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R (R Z1443 u76 76) u90 90),Z6786,(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨Z2472,(R (R Z7562 u52 52) u108 108),Z2472,Z2472⟩,Z3649⟩,⟨⟨(R Z704 u110 110),(R (R (R Z5354 u26 26) u90 90) u107 107),(R Z704 u110 110),(R Z704 u110 110)⟩,⟨(R u65 Z1698 65),Z6890,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2662,(R Z7801 u52 52),Z2662,Z2662⟩,Z3861⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4308 u26 26) u90 90),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z973,(R Z5661 u102 102),Z973,Z973⟩,⟨(R Z1948 u54 54),Z7164,(R Z1948 u54 54),(R Z1948 u54 54)⟩,(R u127 (R u121 Z3055 121) 127)⟩,⟨⟨(R u71 Z325 71),(R (R Z4948 u26 26) u90 90),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u56 Z1202 56),Z6718,(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨Z2248,Z7406,Z2248,Z2248⟩,Z3449⟩,⟨⟨(R u12 Z551 12),(R Z5134 u84 84),(R u12 Z551 12),(R u12 Z551 12)⟩,⟨(R Z1498 u125 125),Z6811,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u57 Z2521 57),(R (R Z7595 u28 28) u52 52),(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3725⟩,⟨⟨(R u71 Z742 71),(R (R (R Z5384 u26 26) u90 90) u107 107),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u106 Z1758 106),Z6924,(R u106 Z1758 106),(R u106 Z1758 106)⟩,Z2738,(R (R Z4059 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4462,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1075,Z5703,Z1075,Z1075⟩,⟨(R u71 Z2012 71),Z7210,(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R (R u62 (R (R Z3194 u30 30) u54 54) 62) u64 64)⟩,⟨⟨(R u7 Z341 7),(R Z5004 u102 102),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1282 u90 90),(R Z6744 u108 108),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2320,(R (R Z7449 u28 28) u108 108),Z2320,Z2320⟩,Z3509⟩,⟨⟨Z621,(R Z5174 u84 84),Z621,Z621⟩,⟨(R u127 Z1588 127),(R Z6841 u28 28),(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨Z2590,(R (R Z7693 u28 28) u108 108),Z2590,Z2590⟩,Z3764⟩,⟨⟨Z788,(R (R Z5408 u26 26) u90 90),Z788,Z788⟩,⟨Z1820,(R Z7018 u108 108),Z1820,Z1820⟩,Z2825,(R (R Z4155 u84 84) u107 107)⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),Z4628,(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨(R u86 Z1126 86),(R Z5796 u107 107),(R u86 Z1126 86),(R u86 Z1126 86)⟩,⟨Z2061,(R Z7248 u28 28),Z2061,Z2061⟩,Z3325⟩,⟨⟨(R u1 Z389 1),(R (R (R Z5073 u26 26) u84 84) u90 90),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1375,(R Z6760 u108 108),Z1375,Z1375⟩,⟨Z2402,Z7496,Z2402,Z2402⟩,Z3611⟩,⟨⟨Z653,(R (R Z5332 u26 26) u90 90),Z653,Z653⟩,⟨Z1638,Z6866,Z1638,Z1638⟩,⟨Z2640,(R (R Z7752 u28 28) u52 52),Z2640,Z2640⟩,Z3822⟩,⟨⟨(R u65 Z840 65),Z5525,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1856,Z7061,Z1856,Z1856⟩,(R (R u56 (R Z2902 u54 54) 56) u64 64),(R (R Z4259 u26 26) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4267 u26 26) u90 90),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z851 65),(R Z5551 u107 107),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1867,(R Z7072 u28 28),Z1867,Z1867⟩,(R u57 Z2938 57)⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4650,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1135 7),(R Z5807 u107 107),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2081 u120 120),(R Z7254 u28 28),(R Z2081 u120 120),(R Z2081 u120 120)⟩,Z3339⟩,⟨⟨(R u65 Z422 65),(R (R (R (R Z5079 u26 26) u84 84) u90 90) u107 107),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1384,Z6768,Z1384,Z1384⟩,⟨(R u127 Z2430 127),Z7517,(R u127 Z2430 127),(R u127 Z2430 127)⟩,Z3617⟩,⟨⟨(R Z676 u30 30),(R (R Z5338 u26 26) u90 90),(R Z676 u30 30),(R Z676 u30 30)⟩,⟨(R Z1654 u128 128),Z6875,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨Z2646,(R Z7762 u28 28),Z2646,Z2646⟩,Z3829⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4290 u26 26) u90 90),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z940,(R Z5620 u107 107),Z940,Z940⟩,⟨(R Z1922 u102 102),(R Z7114 u108 108),(R Z1922 u102 102),(R Z1922 u102 102)⟩,(R u62 (R u57 Z2970 57) 62)⟩,⟨⟨(R u7 Z309 7),(R Z4916 u84 84),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u71 Z1172 71),(R Z6333 u108 108),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2194,Z7300,Z2194,Z2194⟩,Z3424⟩,⟨⟨(R u12 Z500 12),(R Z5111 u84 84),(R u12 Z500 12),(R u12 Z500 12)⟩,⟨Z1461,Z6792,Z1461,Z1461⟩,⟨(R Z2480 u64 64),Z7582,(R Z2480 u64 64),(R Z2480 u64 64)⟩,Z3666⟩,⟨⟨(R u7 Z714 7),(R (R Z5359 u26 26) u90 90),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1706,Z6895,Z1706,Z1706⟩,⟨Z2695,Z7824,Z2695,Z2695⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4342,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z995 u28 28) u52 52),(R Z5676 u107 107),(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨(R u7 Z1984 7),Z7188,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R (R (R Z3093 u28 28) u52 52) u64 64)⟩,⟨⟨(R u71 Z330 71),Z4979,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1235,Z6732,Z1235,Z1235⟩,⟨Z2259,Z7418,Z2259,Z2259⟩,Z3470⟩,⟨⟨(R u12 Z561 12),(R (R Z5143 u84 84) u102 102),(R u12 Z561 12),(R u12 Z561 12)⟩,⟨(R u126 (R u86 Z1541 86) 126),(R Z6816 u52 52),(R u126 (R u86 Z1541 86) 126),(R u126 (R u86 Z1541 86) 126)⟩,⟨(R u121 Z2544 121),Z7613,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3739⟩,⟨⟨(R u71 Z751 71),(R (R Z5391 u26 26) u90 90),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1779,Z6938,Z1779,Z1779⟩,Z2749,Z4115⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4508,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u86 Z1109 86),(R Z5726 u102 102),(R u86 Z1109 86),(R u86 Z1109 86)⟩,⟨(R u71 Z2021 71),Z7222,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u127 Z3256 127)⟩,⟨⟨(R u71 Z362 71),(R Z5021 u107 107),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1362 u28 28),Z6749,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R (R Z2344 u110 110) u125 125),Z7469,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3521⟩,⟨⟨Z631,(R (R (R Z5318 u26 26) u90 90) u107 107),Z631,Z631⟩,⟨(R u127 Z1594 127),Z6851,(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨Z2605,(R Z7723 u108 108),Z2605,Z2605⟩,Z3782⟩,⟨⟨Z804,(R Z5445 u107 107),Z804,Z804⟩,⟨Z1829,Z7039,Z1829,Z1829⟩,(R u56 Z2832 56),(R Z4170 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R (R Z4271 u26 26) u90 90) u102 102),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z859,Z5562,Z859,Z859⟩,⟨Z1871,(R Z7078 u108 108),Z1871,Z1871⟩,(R u57 Z2942 57)⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4676,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1143 7),Z5824,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u57 Z2097 57),(R Z7268 u108 108),(R u57 Z2097 57),(R u57 Z2097 57)⟩,Z3372⟩,⟨⟨(R u65 Z430 65),(R (R (R Z5083 u26 26) u84 84) u90 90),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1390,Z6774,Z1390,Z1390⟩,⟨(R u127 Z2441 127),(R (R Z7529 u28 28) u52 52),(R u127 Z2441 127),(R u127 Z2441 127)⟩,Z3632⟩,⟨⟨Z684,(R (R Z5344 u26 26) u90 90),Z684,Z684⟩,⟨(R u1 Z1663 1),(R Z6880 u108 108),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2652,(R (R Z7768 u28 28) u52 52),Z2652,Z2652⟩,Z3833⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4296 u26 26) u90 90),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z958,Z5632,Z958,Z958⟩,⟨Z1928,(R (R Z7133 u28 28) u108 108),Z1928,Z1928⟩,(R u57 Z3022 57)⟩,⟨⟨(R u7 Z317 7),(R (R Z4940 u26 26) u90 90),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1182,Z6633,Z1182,Z1182⟩,⟨Z2204,(R Z7356 u28 28),Z2204,Z2204⟩,Z3434⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R Z5121 u84 84),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R Z1472 u30 30),Z6800,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R (R (R Z2503 u108 108) u110 110) u128 128),(R Z7588 u28 28),(R (R (R Z2503 u108 108) u110 110) u128 128),(R (R (R Z2503 u108 108) u110 110) u128 128)⟩,Z3677⟩,⟨⟨(R u7 Z722 7),(R (R (R Z5366 u26 26) u90 90) u102 102),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1731,(R Z6899 u52 52),Z1731,Z1731⟩,⟨(R (R Z2714 u84 84) u120 120),(R Z7829 u108 108),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,Z3876⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4362,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1046 u22 22),Z5683,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u7 Z1992 7),Z7197,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R (R (R Z3118 u108 108) u122 122) u128 128)⟩,⟨⟨Z334,(R Z4991 u102 102),Z334,Z334⟩,⟨(R u57 Z1253 57),Z6736,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R Z2263 u42 42),Z7436,(R Z2263 u42 42),(R Z2263 u42 42)⟩,Z3491⟩,⟨⟨(R (R u12 Z572 12) u28 28),(R (R Z5160 u84 84) u107 107),(R (R u12 Z572 12) u28 28),(R (R u12 Z572 12) u28 28)⟩,⟨Z1554,Z6832,Z1554,Z1554⟩,⟨(R u121 Z2551 121),(R Z7627 u108 108),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3756⟩,⟨⟨(R u12 Z771 12),(R (R Z5397 u26 26) u90 90),(R u12 Z771 12),(R u12 Z771 12)⟩,⟨(R Z1813 u107 107),(R Z6961 u28 28),(R Z1813 u107 107),(R Z1813 u107 107)⟩,(R Z2766 u125 125),(R Z4130 u84 84)⟩⟩,⟨⟨⟨(R u12 Z158 12),(R Z4546 u102 102),(R u12 Z158 12),(R u12 Z158 12)⟩,⟨(R u86 Z1115 86),(R Z5732 u102 102),(R u86 Z1115 86),(R u86 Z1115 86)⟩,⟨(R u56 Z2036 56),(R Z7228 u28 28),(R u56 Z2036 56),(R u56 Z2036 56)⟩,(R (R u127 (R Z3260 u125 125) 127) u128 128)⟩,⟨⟨(R u71 Z366 71),Z5032,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1366 u28 28),Z6753,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u62 Z2351 62),(R Z7479 u108 108),(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3572⟩,⟨⟨Z644,(R (R Z5322 u26 26) u90 90),Z644,Z644⟩,⟨Z1600,Z6858,Z1600,Z1600⟩,⟨Z2613,(R Z7729 u108 108),Z2613,Z2613⟩,Z3787⟩,⟨⟨Z808,(R Z5474 u107 107),Z808,Z808⟩,⟨(R Z1839 u52 52),Z7044,(R Z1839 u52 52),(R Z1839 u52 52)⟩,(R u127 Z2866 127),(R Z4182 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z4279 u26 26) u90 90) u107 107),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z885 u22 22) u26 26),(R Z5587 u102 102),(R (R Z885 u22 22) u26 26),(R (R Z885 u22 22) u26 26)⟩,⟨Z1894,(R Z7091 u108 108),Z1894,Z1894⟩,(R u121 Z2955 121)⟩,⟨⟨(R Z270 u22 22),Z4716,(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R u7 Z1149 7),Z6011,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 Z2126 121),(R Z7283 u108 108),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3378⟩,⟨⟨(R u12 Z451 12),(R Z5094 u84 84),(R u12 Z451 12),(R u12 Z451 12)⟩,⟨Z1427,Z6782,Z1427,Z1427⟩,⟨Z2459,(R Z7557 u108 108),Z2459,Z2459⟩,Z3644⟩,⟨⟨(R Z701 u110 110),(R (R Z5348 u26 26) u90 90),(R Z701 u110 110),(R Z701 u110 110)⟩,⟨(R u65 Z1692 65),Z6887,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2658,(R (R Z7792 u52 52) u108 108),Z2658,Z2658⟩,Z3858⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4300 u26 26) u90 90),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z968 u84 84),(R Z5655 u102 102),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1937,(R Z7154 u108 108),Z1937,Z1937⟩,(R u127 (R u121 Z3045 121) 127)⟩,⟨⟨(R u71 Z321 71),(R (R Z4945 u26 26) u90 90),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1199,(R Z6675 u108 108),Z1199,Z1199⟩,⟨Z2210,(R (R Z7393 u52 52) u108 108),Z2210,Z2210⟩,Z3445⟩,⟨⟨(R u12 Z547 12),(R Z5130 u84 84),(R u12 Z547 12),(R u12 Z547 12)⟩,⟨(R Z1495 u125 125),Z6807,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R u57 Z2509 57),(R Z7592 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3696⟩,⟨⟨(R u71 Z736 71),(R (R (R Z5371 u26 26) u90 90) u102 102),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u106 Z1746 106),(R Z6913 u108 108),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R (R Z2718 u84 84) u120 120),(R (R Z7844 u52 52) u108 108),(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4424,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u86 Z1054 86),Z5691,(R u86 Z1054 86),(R u86 Z1054 86)⟩,⟨(R u7 Z1997 7),Z7201,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u62 (R u57 Z3130 57) 62)⟩,⟨⟨(R u7 Z338 7),Z4996,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u121 Z1277 121),Z6741,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2316,(R Z7442 u52 52),Z2316,Z2316⟩,Z3503⟩,⟨⟨Z606,(R Z5167 u84 84),Z606,Z606⟩,⟨Z1580,Z6836,Z1580,Z1580⟩,⟨(R (R Z2582 u52 52) u54 54),(R Z7669 u108 108),(R (R Z2582 u52 52) u54 54),(R (R Z2582 u52 52) u54 54)⟩,Z3761⟩,⟨⟨(R u12 Z777 12),(R (R Z5403 u26 26) u90 90),(R u12 Z777 12),(R u12 Z777 12)⟩,⟨(R Z1817 u107 107),(R Z6988 u108 108),(R Z1817 u107 107),(R Z1817 u107 107)⟩,(R u126 Z2803 126),(R (R Z4146 u84 84) u102 102)⟩⟩,⟨⟨⟨(R Z189 u76 76),(R Z4602 u107 107),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u86 Z1123 86),(R Z5738 u102 102),(R u86 Z1123 86),(R u86 Z1123 86)⟩,⟨(R u56 Z2047 56),Z7243,(R u56 Z2047 56),(R u56 Z2047 56)⟩,Z3318⟩,⟨⟨(R u71 Z370 71),Z5038,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1372,Z6757,Z1372,Z1372⟩,⟨(R u62 Z2364 62),(R Z7491 u28 28),(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3591⟩,⟨⟨Z650,(R (R Z5328 u26 26) u90 90),Z650,Z650⟩,⟨(R (R Z1631 u28 28) u64 64),Z6863,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R Z2634 u52 52),(R Z7749 u28 28),(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3805⟩,⟨⟨(R u1 Z814 1),Z5494,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1848,Z7050,Z1848,Z1848⟩,(R u56 Z2888 56),(R (R Z4255 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4285 u26 26) u90 90),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z5601 u102 102),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1914,Z7102,Z1914,Z1914⟩,(R u121 Z2962 121)⟩,⟨⟨(R Z295 u102 102),(R (R Z4910 u84 84) u102 102),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u71 Z1165 71),(R Z6219 u108 108),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122),(R (R Z7288 u52 52) u108 108),(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122),(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122)⟩,Z3385⟩,⟨⟨Z493,(R Z5098 u84 84),Z493,Z493⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),Z6787,(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R Z2475 u64 64),(R Z7563 u108 108),(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3651⟩,⟨⟨Z705,(R (R Z5355 u26 26) u90 90),Z705,Z705⟩,⟨(R u65 Z1700 65),(R Z6891 u28 28),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2663,(R Z7808 u108 108),Z2663,Z2663⟩,Z3862⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4318,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z976,(R Z5672 u107 107),Z976,Z976⟩,⟨(R Z1949 u54 54),(R Z7165 u52 52),(R Z1949 u54 54),(R Z1949 u54 54)⟩,(R u127 (R u121 Z3057 121) 127)⟩,⟨⟨(R u71 Z326 71),(R (R Z4950 u26 26) u90 90),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1203 u22 22),Z6725,(R Z1203 u22 22),(R Z1203 u22 22)⟩,⟨(R u12 Z2249 12),(R Z7407 u108 108),(R u12 Z2249 12),(R u12 Z2249 12)⟩,Z3451⟩,⟨⟨(R u12 Z553 12),(R Z5136 u84 84),(R u12 Z553 12),(R u12 Z553 12)⟩,⟨(R Z1499 u125 125),Z6812,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u121 Z2535 121),(R Z7596 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3733⟩,⟨⟨(R u71 Z745 71),(R (R (R Z5385 u26 26) u90 90) u107 107),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1761 u102 102),Z6925,(R Z1761 u102 102),(R Z1761 u102 102)⟩,(R Z2740 u54 54),(R (R Z4060 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4463,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u86 Z1103 86),(R (R Z5717 u102 102) u107 107),(R u86 Z1103 86),(R u86 Z1103 86)⟩,⟨(R u71 Z2013 71),(R Z7211 u108 108),(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u126 Z3208 126)⟩,⟨⟨(R u7 Z342 7),(R Z5005 u102 102),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1341,Z6745,Z1341,Z1341⟩,⟨Z2332,(R (R Z7451 u28 28) u52 52),Z2332,Z2332⟩,Z3510⟩,⟨⟨Z625,(R (R Z5313 u26 26) u90 90),Z625,Z625⟩,⟨(R u127 Z1589 127),(R Z6843 u28 28),(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨Z2596,(R (R Z7695 u28 28) u52 52),Z2596,Z2596⟩,Z3775⟩,⟨⟨Z794,(R (R Z5410 u26 26) u90 90),Z794,Z794⟩,⟨Z1822,(R Z7027 u108 108),Z1822,Z1822⟩,(R u56 Z2826 56),(R Z4158 u84 84)⟩⟩,⟨⟨⟨Z194,Z4635,Z194,Z194⟩,⟨(R u86 Z1127 86),(R Z5797 u107 107),(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨Z2074,(R Z7250 u28 28),Z2074,Z2074⟩,Z3326⟩,⟨⟨(R u1 Z398 1),(R (R (R Z5074 u26 26) u84 84) u90 90),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1376,Z6761,Z1376,Z1376⟩,⟨Z2423,(R Z7497 u108 108),Z2423,Z2423⟩,Z3613⟩,⟨⟨Z654,(R (R Z5333 u26 26) u90 90),Z654,Z654⟩,⟨Z1640,(R Z6867 u52 52),Z1640,Z1640⟩,⟨Z2642,(R (R Z7755 u28 28) u108 108),Z2642,Z2642⟩,Z3823⟩,⟨⟨(R u65 Z843 65),Z5526,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1857,Z7063,Z1857,Z1857⟩,(R (R u56 (R (R Z2904 u52 52) u54 54) 56) u64 64),(R (R Z4260 u26 26) u90 90)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26353 ok26353)
