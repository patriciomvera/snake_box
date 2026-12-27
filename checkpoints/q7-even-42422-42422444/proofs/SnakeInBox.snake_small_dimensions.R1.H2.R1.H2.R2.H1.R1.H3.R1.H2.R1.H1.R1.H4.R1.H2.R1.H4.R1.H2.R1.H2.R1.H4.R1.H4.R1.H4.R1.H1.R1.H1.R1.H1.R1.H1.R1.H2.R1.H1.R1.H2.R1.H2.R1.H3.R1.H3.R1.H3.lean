import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1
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
private def s17238 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 125357211287616) (lf 90117) (lf 90117)) (node (lf 7046832167) (lf 8560027921910960783380) (lf 7046832167) (lf 7046832167)) (lf 66526963769431) (lf 3408225)) (node (node (lf 81000834017446539126980612) (lf 9150621013826612281444) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 16040583343) (lf 8560181050895361425440) (lf 16040583343) (lf 16040583343)) (lf 130307766132901) (lf 136351925075979)) (node (node (lf 10256632915856606773254) (lf 127557845188696) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 141300197630113) (lf 8560181070686570725444) (lf 141300197630113) (lf 141300197630113)) (lf 1859795) (lf 1116978477548601372)) (node (node (lf 10805829783) (lf 828759097586614280) (lf 10805829783) (lf 10805829783)) (lf 981897982089117834) (lf 3244301) (lf 126458467762228))) (node (node (node (lf 1335443) (lf 1117015860944044104) (lf 1335443) (lf 1335443)) (node (lf 837764100167843978) (lf 828752501456273430) (lf 837764100167843978) (lf 837764100167843978)) (lf 999920078253867162) (lf 3449251)) (node (node (lf 1187975) (lf 1103472078054785036) (lf 1187975) (lf 1187975)) (node (lf 12550824099) (lf 7969885242734605287460) (lf 12550824099) (lf 12550824099)) (lf 131407277777063) (lf 13690830859)) (node (node (lf 14563942537) (lf 6493920521460625080328) (lf 14563942537) (lf 14563942537)) (lf 15235375299) (lf 136905775325369) (lf 1116987273641361452)) (node (node (lf 106113677910173) (lf 7453367386077380771848) (lf 106113677910173) (lf 106113677910173)) (lf 8707854107422429315212) (lf 3440925) (lf 1008918473160097846))) (node (node (node (lf 13221568645) (lf 125351037157460) (lf 13221568645) (lf 13221568645)) (node (lf 95119232770189) (lf 6272613645666841002010) (lf 95119232770189) (lf 95119232770189)) (lf 15101321435) (lf 85770967253020)) (node (node (lf 3288473613) (lf 1103500666968145956) (lf 3288473613) (lf 3288473613)) (node (lf 855787295844221098) (lf 7305703380186586021930) (lf 855787295844221098) (lf 855787295844221098)) (lf 7047258185) (lf 1035951068658057312)) (node (node (lf 8043492070650799079562) (lf 6125012661583527231496) (lf 8043492070650799079562) (lf 8043492070650799079562)) (lf 47834058006599) (lf 1810621) (lf 14631141420)) (node (node (lf 11476983971) (lf 7305631306099873546252) (lf 11476983971) (lf 11476983971)) (lf 5302231113) (lf 3473717) (lf 136354072559670))) (node (node (node (lf 1122313) (lf 15033172054) (lf 1122313) (lf 1122313)) (node (lf 3288719399) (lf 7969885237237047148570) (lf 3288719399) (lf 3288719399)) (lf 1013431976714764448) (lf 1026915279751708683)) (node (node (lf 10403094675) (lf 127555160834096) (lf 10403094675) (lf 10403094675)) (node (lf 12819325103) (lf 1044942878038360132) (lf 12819325103) (lf 12819325103)) (lf 15906480301) (lf 1008892084880850972)) (node (node (lf 103914654638221) (lf 7305649318299359805448) (lf 103914654638221) (lf 103914654638221)) (lf 48933166964745) (lf 2105569) (lf 12885426228)) (node (node (lf 125355869642914) (lf 7305766414088694906892) (lf 125355869642914) (lf 125355869642914)) (lf 186922882998340) (lf 3227975) (lf 125358956822628)))) (node (node (node (node (lf 548883) (lf 14630420552) (lf 548883) (lf 548883)) (node (lf 7046733833) (lf 7969786154746709934100) (lf 7046733833) (lf 7046733833)) (lf 66526426865737) (lf 3391845)) (node (node (lf 112710479093893) (lf 82472499068936) (lf 112710479093893) (lf 112710479093893)) (node (lf 4362477613) (lf 7969741127546529169444) (lf 4362477613) (lf 4362477613)) (lf 9003056068993060733092) (lf 12885426187)) (node (node (lf 10134659209) (lf 5903588682303826657288) (lf 10134659209) (lf 10134659209)) (node (lf 9445602263833815416992) (lf 8560262136579375169606) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 2040053) (lf 14631010332)) (node (node (lf 12819095707) (lf 7969786148149640167432) (lf 12819095707) (lf 12819095707)) (lf 42336231399437) (lf 3211535) (lf 15301640244))) (node (node (node (lf 1089541) (lf 16643981384) (lf 1089541) (lf 1089541)) (node (lf 26941055131661) (lf 7305676347593705472022) (lf 26941055131661) (lf 26941055131661)) (lf 15101305051) (lf 3187075)) (node (node (lf 1433739) (lf 1103472078591655956) (lf 1433739) (lf 1433739)) (node (lf 20669964308) (lf 7305703377987562766374) (lf 20669964308) (lf 20669964308)) (lf 9076870068535266394310) (lf 123154362794068)) (node (node (lf 972865490509791368) (lf 7305577260705321746440) (lf 972865490509791368) (lf 972865490509791368)) (lf 55531042054213) (lf 9445854497302812360920) (lf 12483657772)) (node (node (lf 15100813469) (lf 8191246156226359771144) (lf 15100813469) (lf 15100813469)) (lf 647239) (lf 3244321) (lf 14630420534))) (node (node (node (lf 11074183301) (lf 125358956118100) (lf 11074183301) (lf 11074183301)) (node (lf 103915728511117) (lf 7305658335394219212826) (lf 103915728511117) (lf 103915728511117)) (lf 14967070879) (lf 85770967367708)) (node (node (lf 3288604689) (lf 96768163708966) (lf 3288604689) (lf 3288604689)) (node (lf 855786745484361882) (lf 1044936280431722544) (lf 855786745484361882) (lf 855786745484361882)) (lf 8121032777) (lf 1117015860944044043)) (node (node (lf 1286173) (lf 6125039683181291503624) (lf 1286173) (lf 1286173)) (lf 98531217785703672605851654) (lf 17249001663) (lf 125355869110316)) (node (node (lf 15235113123) (lf 7969732107153134878732) (lf 15235113123) (lf 15235113123)) (lf 630857) (lf 3350935) (lf 1035953265466703926))) (node (node (node (lf 1138699) (lf 16643981398) (lf 1138699) (lf 1138699)) (node (lf 4228243495) (lf 7305658338692754096160) (lf 4228243495) (lf 4228243495)) (lf 15504023779) (lf 4832264203)) (node (node (lf 12013723795) (lf 134705745166440) (lf 12013723795) (lf 12013723795)) (node (lf 35738356162593) (lf 1071965575314260038) (lf 35738356162593) (lf 35738356162593)) (lf 16040911023) (lf 1026922980091658268)) (node (node (lf 8117414157133615939732) (lf 6494001586253917896712) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 4899512329) (lf 17248821441) (lf 136347495497780)) (node (node (lf 3691307043) (lf 7453376395475658784780) (lf 3691307043) (lf 3691307043)) (lf 1531272257522401300) (lf 3244369) (lf 16644522104)))) (node (node (node (node (lf 1204357) (lf 14630436936) (lf 1204357) (lf 1204357)) (node (lf 1333122667527831560) (lf 7305766418486741418004) (lf 1333122667527831560) (lf 1333122667527831560)) (lf 16644833497) (lf 3285391)) (node (node (lf 7526974222789667537028) (lf 96766150443016) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 106114751783085) (lf 7305703376888051138596) (lf 106114751783085) (lf 106114751783085)) (lf 61029942616103) (lf 9060401224)) (node (node (lf 14563860617) (lf 828739306377019400) (lf 14563860617) (lf 14563860617)) (lf 13356277955) (lf 2023655) (lf 126454307012636)) (node (node (lf 1318945) (lf 891813890416492552) (lf 1318945) (lf 1318945)) (lf 112713566560397) (lf 3227925) (lf 1523766))) (node (node (node (lf 1409392645) (lf 1008918473160179788) (lf 1409392645) (lf 1409392645)) (node (lf 1351106279510458404) (lf 891813891356016662) (lf 1351106279510458404) (lf 1351106279510458404)) (lf 15101304989) (lf 9060139019)) (node (node (lf 1695879) (lf 12349259798) (lf 1695879) (lf 1695879)) (node (lf 170428463505446) (lf 891813892429758502) (lf 170428463505446) (lf 170428463505446)) (lf 1908841) (lf 123154362794070)) (node (node (lf 10404098780955983101962) (lf 8559955857719852957704) (lf 10404098780955983101962) (lf 10404098780955983101962)) (lf 125907840311491) (lf 2105581) (lf 105564659515436)) (node (node (lf 12953329809) (lf 8191327221019652587528) (lf 12953329809) (lf 12953329809)) (lf 6375989319) (lf 3195179) (lf 136347495596086))) (node (node (node (lf 73735) (lf 1035951066443415636) (lf 73735) (lf 73735)) (node (lf 6936768500368374268044) (lf 7453250302382673575962) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 6510338081) (lf 1116978478555529244)) (node (node (lf 10805715085) (lf 1103509463195516966) (lf 10805715085) (lf 10805715085)) (node (lf 12953559213) (lf 7969876242132420296752) (lf 12953559213) (lf 12953559213)) (lf 136355080093924) (lf 16643981323)) (node (node (lf 18143888187405) (lf 7305631303900850290696) (lf 18143888187405) (lf 18143888187405)) (lf 126457663250566) (lf 16577716415) (lf 14630174772)) (node (node (lf 6778298403) (lf 828755799320117260) (lf 6778298403) (lf 6778298403)) (lf 6510157841) (lf 3506497) (lf 16643981366))) (node (node (node (lf 614411) (lf 15436824678) (lf 614411) (lf 614411)) (node (lf 11879702695) (lf 891813892027105312) (lf 11879702695) (lf 11879702695)) (lf 15504007331) (lf 9060286518)) (node (node (lf 1220629) (lf 1103509465208782916) (lf 1220629) (lf 1220629)) (node (lf 106115691421873) (lf 1044957171689521246) (lf 106115691421873) (lf 106115691421873)) (lf 202317522337840) (lf 85767678918684)) (node (node (lf 2214846491) (lf 7305658325498614562824) (lf 2214846491) (lf 2214846491)) (lf 5973286921) (lf 3449251) (lf 5772050484)) (node (node (lf 1035923583015338118) (lf 8560262104693537964044) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 52232641372183) (lf 3424597) (lf 112163071557696)))) (node (node (node (node (lf 1204359) (lf 126458467762248) (lf 1204359) (lf 1204359)) (node (lf 102816082649251) (lf 7969885233938512265236) (lf 102816082649251) (lf 102816082649251)) (lf 122610245066907) (lf 3252619)) (node (node (lf 253963) (lf 1103509461182251016) (lf 253963) (lf 253963)) (node (lf 97318457409680) (lf 1044936279626416164) (lf 97318457409680) (lf 97318457409680)) (lf 128108608643271) (lf 126452897726536)) (node (node (lf 12416360585) (lf 8559919828922833928200) (lf 12416360585) (lf 12416360585)) (lf 13624729795) (lf 25233924184) (lf 918828887084269612)) (node (node (lf 10625756967207516225564) (lf 1044936277747367944) (lf 10625756967207516225564) (lf 10625756967207516225564)) (lf 1062970472097464516) (lf 3277079) (lf 5771952182))) (node (node (node (lf 4630683653) (lf 123158993305676) (lf 4630683653) (lf 4630683653)) (node (lf 97318390292645) (lf 7305793441184017317910) (lf 97318390292645) (lf 97318390292645)) (lf 53332690001999) (lf 774704900767711243)) (node (node (lf 7600842271574581133446) (lf 111061009776666) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 105015911276715) (lf 7305793449980110340134) (lf 105015911276715) (lf 105015911276715)) (lf 860263) (lf 123159933149280)) (node (node (lf 120407060603027) (lf 7969669054559328321544) (lf 120407060603027) (lf 120407060603027)) (lf 125357547602052) (lf 2007261) (lf 11543412780)) (node (node (lf 1335331) (lf 7969669056758351577100) (lf 1335331) (lf 1335331)) (lf 14966972615) (lf 3522861) (lf 136347495612470))) (node (node (node (lf 1122439) (lf 16643981396) (lf 1122439) (lf 1122439)) (node (lf 8707709974640019669132) (lf 7969786158045244817434) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 123710025212065) (lf 864785690750451723)) (node (node (lf 11879587985) (lf 107763951239216) (lf 11879587985) (lf 11879587985)) (node (lf 35738356211759) (lf 8560181059691454447664) (lf 35738356211759) (lf 35738356211759)) (lf 16644907238) (lf 9150359765465805717532)) (node (node (lf 88521223397517) (lf 6125057697579801018376) (lf 88521223397517) (lf 88521223397517)) (lf 40136939708425) (lf 140753998954686) (lf 12482936884)) (node (node (lf 55528894341157) (lf 7969786150348663422988) (lf 55528894341157) (lf 55528894341157)) (lf 14698569923) (lf 3227973) (lf 14631256148))) (node (node (node (lf 1663115) (lf 125359358771296) (lf 1663115) (lf 1663115)) (node (lf 12819226795) (lf 7305793446681575456800) (lf 12819226795) (lf 12819226795)) (lf 195720049893412) (lf 12482953227)) (node (node (lf 10537312389) (lf 1103512763877933126) (lf 10537312389) (lf 10537312389)) (node (lf 106115557171377) (lf 7969885257028256448574) (lf 106115557171377) (lf 106115557171377)) (lf 2007219) (lf 1116978477548503068)) (node (node (lf 2080595991) (lf 8560036922513145774088) (lf 2080595991) (lf 2080595991)) (lf 120410282221763) (lf 3211529) (lf 123151745466420)) (node (node (lf 3288653861) (lf 7305604288900155785236) (lf 3288653861) (lf 3288653861)) (lf 53332287348821) (lf 3359063) (lf 1035947773948379200))))) (node (node (node (node (node (lf 548869) (lf 136352327729216) (lf 548869) (lf 548869)) (node (lf 7046750217) (lf 7305658332095684329492) (lf 7046750217) (lf 7046750217)) (lf 66526426882121) (lf 3440993)) (node (node (lf 95118293082253) (lf 136354743648356) (lf 95118293082253) (lf 95118293082253)) (node (lf 1450033) (lf 6494001601647080685604) (lf 1450033) (lf 1450033)) (lf 128108474179749) (lf 105562176553024)) (node (node (lf 10256777031044682629126) (lf 1103512766159634536) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 9445602264933595545776) (lf 8191327254005001420868) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 1859763) (lf 119857237114908)) (node (node (lf 12819112095) (lf 7231916385199915925512) (lf 12819112095) (lf 12819112095)) (lf 1679437) (lf 3260685) (lf 1785908))) (node (node (node (lf 1597587) (lf 15301640264) (lf 1597587) (lf 1597587)) (node (lf 837765199679471754) (lf 8560027923010472411158) (lf 837765199679471754) (lf 837765199679471754)) (lf 999920078253801626) (lf 3473785)) (node (node (lf 1302673) (lf 1103478675124649996) (lf 1302673) (lf 1302673)) (node (lf 12550824083) (lf 8560262117887677497380) (lf 12550824083) (lf 12550824083)) (lf 135805324288199) (lf 13691347020)) (node (node (lf 14564139169) (lf 828743704423596040) (lf 14564139169) (lf 14564139169)) (lf 1613893) (lf 141303956185305) (lf 1008900880973873196)) (node (node (lf 15100813471) (lf 7969876220142187741192) (lf 15100813471) (lf 15100813471)) (lf 1062970472097415308) (lf 3490077) (lf 13690830902))) (node (node (node (lf 10000375941) (lf 126450683002964) (lf 10000375941) (lf 10000375941)) (node (lf 130303739125901) (lf 7305631313796454940698) (lf 130303739125901) (lf 130303739125901)) (lf 15101321423) (lf 85766739034123)) (node (node (lf 139277) (lf 1103509463061299236) (lf 139277) (lf 139277)) (node (lf 855787295844221082) (lf 1044936280029069354) (lf 855787295844221082) (lf 855787295844221082)) (lf 860261) (lf 15033171979)) (node (node (lf 8043618172539944263818) (lf 7453178234893030866952) (lf 8043618172539944263818) (lf 8043618172539944263818)) (lf 56630687899719) (lf 1153055660864929980) (lf 8412724198492798189612)) (node (node (lf 12013854883) (lf 7969714092754625363980) (lf 12013854883) (lf 12013854883)) (lf 647241) (lf 3506485) (lf 1026943867054456886))) (node (node (node (lf 9740205138888510980100) (lf 1117015860944044118) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 4228259887) (lf 7305649331493499338784) (lf 4228259887) (lf 4228259887)) (lf 1153045214564941984) (lf 11543085067)) (node (node (lf 12013707411) (lf 13289062470) (lf 12013707411) (lf 12013707411)) (node (lf 12819325087) (lf 972886383511928902) (lf 12819325087) (lf 12819325087)) (lf 130307430383788) (lf 1026906483658768412)) (node (node (lf 121506840682637) (lf 7969732104954111623176) (lf 121506840682637) (lf 121506840682637)) (lf 57729259986953) (lf 2105537) (lf 5771952180)) (node (node (lf 1026915284114751620) (lf 7969849200743446724620) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 186922882998292) (lf 3260743) (lf 1786042)))) (node (node (node (node (lf 77978150488493595035746308) (lf 123151745450056) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 7046832137) (lf 891813891221798932) (lf 7046832137) (lf 7046832137)) (lf 66526963769417) (lf 3457381)) (node (node (lf 112711552835717) (lf 90169080578056) (lf 112711552835717) (lf 112711552835717)) (node (lf 401453) (lf 8560036937906308562980) (lf 401453) (lf 401453)) (lf 9003074083391570215076) (lf 112159246352456)) (node (node (lf 10805764233) (lf 6051162634893771505672) (lf 10805764233) (lf 10805764233)) (node (lf 4765294659) (lf 8560262138778398425162) (lf 4765294659) (lf 4765294659)) (lf 2007269) (lf 8486511165991677591580)) (node (node (lf 14966579355) (lf 8560081958509419560968) (lf 14966579355) (lf 14966579355)) (lf 5167947789) (lf 3244303) (lf 1117018059967332404))) (node (node (node (lf 872488965) (lf 119860458324044) (lf 872488965) (lf 872488965)) (node (lf 24741897609229) (lf 7305703369191469744150) (lf 24741897609229) (lf 24741897609229)) (lf 14832853197) (lf 3219847)) (node (node (lf 1695883) (lf 1103478675661520916) (lf 1695883) (lf 1695883)) (node (lf 169328347742228) (lf 7969786164642314584102) (lf 169328347742228) (lf 169328347742228)) (lf 9076870068535266394278) (lf 126452897726548)) (node (node (lf 972878685320429716) (lf 7453151213295266594824) (lf 972878685320429716) (lf 972878685320429716)) (lf 55531042086981) (lf 9445854497302812360888) (lf 981890283426283564)) (node (node (lf 106113677893777) (lf 8560181037701221892104) (lf 106113677893777) (lf 106113677893777)) (lf 909391) (lf 3277089) (lf 123151745450038))) (node (node (node (lf 13221666949) (lf 126458467762260) (lf 13221666949) (lf 13221666949)) (node (lf 130304007577741) (lf 6494019610548032061466) (lf 130304007577741) (lf 130304007577741)) (lf 1008928926708908190) (lf 119857236639755)) (node (node (lf 270353) (lf 12349390886) (lf 270353) (lf 270353)) (node (lf 12953559227) (lf 7305766433879904206896) (lf 12953559227) (lf 12953559227)) (lf 991337) (lf 15301640203)) (node (node (lf 18143888236565) (lf 6493974564656153624584) (lf 18143888236565) (lf 18143888236565)) (lf 113263053914246) (lf 17248805055) (lf 9150611975841031946284)) (node (node (lf 8338730055520019054755) (lf 7305658327697637818380) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 5167980561) (lf 3375425) (lf 15301640246))) (node (node (node (lf 106507) (lf 1035951074228093024) (lf 106507) (lf 106507)) (node (lf 7449468967) (lf 7969741125347505913888) (lf 7449468967) (lf 7449468967)) (lf 15369789635) (lf 14630158347)) (node (node (lf 14161207443) (lf 15570763880) (lf 14161207443) (lf 14161207443)) (node (lf 175926223028272) (lf 1044946176573243466) (lf 175926223028272) (lf 175926223028272)) (lf 131407076245678) (lf 12483526684)) (node (node (lf 8117414157133615939724) (lf 828753600028393480) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 48933166948361) (lf 3162371) (lf 1008918473160097844)) (node (node (lf 3691372583) (lf 7969885229540465754124) (lf 3691372583) (lf 3691372583)) (lf 52232775721031) (lf 3342673) (lf 12885491776)))) (node (node (node (node (lf 1335429) (lf 123151745466440) (lf 1335429) (lf 1335429)) (node (lf 1400875) (lf 7969849205141493235732) (lf 1400875) (lf 1400875)) (lf 122610379350219) (lf 3408241)) (node (node (lf 7527046280383705464964) (lf 134702523547656) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 106114751766673) (lf 7969786163542802956324) (lf 106114751766673) (lf 106114751766673)) (lf 57731273252903) (lf 123154362794056)) (node (node (lf 14564139159) (lf 7231754255613330292744) (lf 14564139159) (lf 14564139159)) (lf 13624713411) (lf 2039929) (lf 136349911810076)) (node (node (lf 53330676293661) (lf 909828288926007304) (lf 53330676293661) (lf 53330676293661)) (lf 130305886871693) (lf 3162391) (lf 119859652853814))) (node (node (node (lf 2483134469) (lf 14631403596) (lf 2483134469) (lf 2483134469)) (node (lf 1351106279510458380) (lf 972878684648833046) (lf 1351106279510458380) (lf 1351106279510458380)) (lf 14832738461) (lf 9060286475)) (node (node (lf 1433759) (lf 1103490770423824406) (lf 1433759) (lf 1433759)) (node (lf 16711688377) (lf 999900283486847014) (lf 16711688377) (lf 16711688377)) (lf 7047274597) (lf 123151745466379)) (node (node (lf 102815008792731) (lf 8781316786604770230280) (lf 102815008792731) (lf 102815008792731)) (lf 125907840311429) (lf 2105565) (lf 11543314476)) (node (node (lf 15100813457) (lf 8560262102494514708488) (lf 15100813457) (lf 15100813457)) (lf 13893198023) (lf 3391789) (lf 123151745466422))) (node (node (node (lf 188423) (lf 15033172052) (lf 188423) (lf 188423)) (node (lf 8707709976289488486564) (lf 8191120065332397817882) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 6510288929) (lf 1116978477548142603)) (node (node (lf 11879456909) (lf 127554489745446) (lf 11879456909) (lf 11879456909)) (node (lf 12953559197) (lf 8560172052492199690288) (lf 12953559197) (lf 12953559197)) (lf 136355080093924) (lf 774704901304713244)) (node (node (lf 1279039888305635348) (lf 7969714090555602108424) (lf 1279039888305635348) (lf 1279039888305635348)) (lf 1035941177349128326) (lf 16040845503) (lf 125351036895284)) (node (node (lf 3557138469) (lf 7453250294686092181516) (lf 3557138469) (lf 3557138469)) (lf 598033) (lf 3522881) (lf 1523784))) (node (node (node (lf 1155211) (lf 1117019166055792742) (lf 1155211) (lf 1155211)) (node (lf 12819243183) (lf 1044936279357980704) (lf 12819243183) (lf 12819243183)) (lf 1876069) (lf 123154362794038)) (node (node (lf 46732801187861) (lf 1103512763743715396) (lf 46732801187861) (lf 46732801187861)) (node (lf 106115691389105) (lf 1071984267011932264) (lf 106115691389105) (lf 106115691389105)) (lf 2023669) (lf 119857237000220)) (node (node (lf 2214846487) (lf 7453232278088559411208) (lf 2214846487) (lf 2214846487)) (lf 7047028745) (lf 3482023) (lf 123151745450036)) (node (node (lf 126455045701766) (lf 6051207677487115059220) (lf 126455045701766) (lf 126455045701766)) (lf 1540282755513507910) (lf 3473749) (lf 119859653017664)))) (node (node (node (node (lf 1335431) (lf 1785928) (lf 1335431) (lf 1335431)) (node (lf 6862972516324592599178) (lf 8560181044298291658772) (lf 6862972516324592599178) (lf 6862972516324592599178)) (lf 122610245001371) (lf 3375481)) (node (node (lf 647179) (lf 127552476479496) (lf 647179) (lf 647179)) (node (lf 864788446912544912) (lf 7305766427282834440228) (lf 864788446912544912) (lf 864788446912544912)) (lf 128108608643239) (lf 1105992)) (node (node (lf 14563844233) (lf 5534689829625983565832) (lf 14563844233) (lf 14563844233)) (lf 14161600707) (lf 206716307046488) (lf 1008900880973856812)) (node (node (lf 10625756967207516225552) (lf 1071957875511640072) (lf 10625756967207516225552) (lf 10625756967207516225552)) (lf 990904631520952460) (lf 3162395) (lf 123151745351734))) (node (node (node (lf 9463472261) (lf 136353133035596) (lf 9463472261) (lf 9463472261)) (node (lf 103915728511147) (lf 7969876227838769135638) (lf 103915728511147) (lf 103915728511147)) (lf 1576312652513787934) (lf 85765396856843)) (node (node (lf 1187857) (lf 1103472079396962336) (lf 1187857) (lf 1187857)) (node (lf 105015911276699) (lf 7969885243834116915238) (lf 105015911276699) (lf 105015911276699)) (lf 8121032807) (lf 1785867)) (node (node (lf 120409073885339) (lf 8191029983444245594120) (lf 120409073885339) (lf 120409073885339)) (lf 1026932878448541828) (lf 2007229) (lf 1116987273641623596)) (node (node (lf 2617548835) (lf 6272586616372495335436) (lf 2617548835) (lf 2617548835)) (lf 16040714439) (lf 3375413) (lf 123159932829750))) (node (node (node (lf 1237127) (lf 1785942) (lf 1237127) (lf 1237127)) (node (lf 8707709976289488437388) (lf 891813891624452122) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 141302345490649) (lf 94567060275244)) (node (node (lf 792721505079361672) (lf 1103490772168654896) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 12953575611) (lf 972881985465417790) (lf 12953575611) (lf 12953575611)) (lf 16644907236) (lf 1026906483658752028)) (node (node (lf 103914654638235) (lf 6493992579054663139336) (lf 103914654638235) (lf 103914654638235)) (lf 5973286983) (lf 140753462083774) (lf 125356808634420)) (node (node (lf 125905692565667) (lf 891813890684928012) (lf 125905692565667) (lf 125905692565667)) (lf 14698569875) (lf 3342661) (lf 125356808634452))) (node (node (node (lf 1155085) (lf 126458870415456) (lf 1155085) (lf 1155085)) (node (lf 16040452267) (lf 7969876233336327274528) (lf 16040452267) (lf 16040452267)) (lf 1603338648727093284) (lf 14631256075)) (node (node (lf 85771907383428) (lf 1103509465611436106) (lf 85771907383428) (lf 85771907383428)) (node (lf 106115557105825) (lf 8560181067388035842110) (lf 106115557105825) (lf 106115557105825)) (lf 2023651) (lf 8265060165114212745244)) (node (node (lf 4228112407) (lf 8781397851398063046664) (lf 4228112407) (lf 4228112407)) (lf 8043708269824413548682) (lf 3227913) (lf 704564)) (node (node (lf 2617548809) (lf 7969714097152671875092) (lf 2617548809) (lf 2617548809)) (lf 48934106603593) (lf 3490135) (lf 14631305280))))) (node (node (node (node (node (lf 155659) (lf 13690830920) (lf 155659) (lf 155659)) (node (lf 3288637449) (lf 7969741118750436147220) (lf 3288637449) (lf 3288637449)) (lf 53332287332425) (lf 3490145)) (node (node (lf 112710479126669) (lf 136354877866086) (lf 112710479126669) (lf 112710479126669)) (node (lf 35737416622125) (lf 828753601907441700) (lf 35737416622125) (lf 35737416622125)) (lf 9003074085041039229124) (lf 105558753935371)) (node (node (lf 10256777044239291965446) (lf 5460866824533992112136) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 9445602264933595545760) (lf 8560262135479863541828) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 1728691) (lf 1116978477548617756)) (node (node (lf 14966595743) (lf 7305703361494888349704) (lf 14966595743) (lf 14966595743)) (lf 5167996997) (lf 3326221) (lf 1026943867054456884))) (node (node (node (lf 1597603) (lf 1117018059967332424) (lf 1597603) (lf 1597603)) (node (lf 1417261) (lf 7305658333195195957270) (lf 1417261) (lf 1417261)) (lf 990912328639266970) (lf 3506553)) (node (node (lf 1433745) (lf 1103490769752735756) (lf 1433745) (lf 1433745)) (node (lf 102266595197074) (lf 8781623046772594769956) (lf 102266595197074) (lf 102266595197074)) (lf 128108608413863) (lf 9060401236)) (node (node (lf 14564139145) (lf 7010429355525432049672) (lf 14564139145) (lf 14564139145)) (lf 46734143692867) (lf 141303956185273) (lf 11543167020)) (node (node (lf 10805813393) (lf 8560172030501967134728) (lf 10805813393) (lf 10805813393)) (lf 1695823) (lf 3178785) (lf 1117004865827602486))) (node (node (node (lf 11074117765) (lf 704596) (lf 11074117765) (lf 11074117765)) (node (lf 103915728511141) (lf 7453205266386399789082) (lf 103915728511141) (lf 103915728511141)) (lf 15101321375) (lf 918820090991050763)) (node (node (lf 2214731785) (lf 1103512761596231716) (lf 2214731785) (lf 2214731785)) (node (lf 855787295844155546) (lf 891813893100847152) (lf 855787295844155546) (lf 855787295844155546)) (lf 8121032805) (lf 15033524320)) (node (node (lf 8043618171440365453450) (lf 7969687068957837836296) (lf 8043618171440365453450) (lf 8043618171440365453450)) (lf 56630687883331) (lf 17249001711) (lf 8486511174787770613804)) (node (node (lf 15235080355) (lf 828752500785184780) (lf 15235080355) (lf 15235080355)) (lf 794703) (lf 3522869) (lf 15033172022))) (node (node (node (lf 9731907717) (lf 1035953265466703958) (lf 9731907717) (lf 9731907717)) (node (lf 7449485359) (lf 7969732118148251156512) (lf 7449485359) (lf 7449485359)) (lf 1153045214564909216) (lf 105557411659787)) (node (node (lf 14161191059) (lf 14497022040) (lf 14161191059) (lf 14161191059)) (node (lf 864796144299262110) (lf 999907981276201030) (lf 864796144299262110) (lf 864796144299262110)) (lf 1957999) (lf 10469425180)) (node (node (lf 6936696433977169445004) (lf 8560027915313891016712) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 5973286981) (lf 17249018081) (lf 14630322228)) (node (node (lf 125355399856260) (lf 7305793435686459179020) (lf 125355399856260) (lf 125355399856260)) (lf 1531272257522401300) (lf 3162443) (lf 15033909344)))) (node (node (node (node (lf 1106053) (lf 688200) (lf 1106053) (lf 1106053)) (node (lf 1333091880531165192) (lf 972878684514615316) (lf 1333091880531165192) (lf 1333091880531165192)) (lf 12691792317210438565960) (lf 3539301)) (node (node (lf 112711552966797) (lf 1103473177297993736) (lf 112711552966797) (lf 112711552966797)) (node (lf 4362477613) (lf 828755800930730020) (lf 4362477613) (lf 4362477613)) (lf 9003074085041038983332) (lf 9060384840)) (node (node (lf 14563942551) (lf 6124949611188743929864) (lf 14563942551) (lf 14563942551)) (lf 5033730115) (lf 2040055) (lf 123155772080156)) (node (node (lf 14966579351) (lf 855785093397463048) (lf 14966579351) (lf 14966579351)) (lf 121509793849541) (lf 3260687) (lf 16643981364))) (node (node (node (lf 1409359877) (lf 13690896460) (lf 1409359877) (lf 1409359877)) (node (lf 26941055082509) (lf 7969786155846221561878) (lf 26941055082509) (lf 26941055082509)) (lf 14832853149) (lf 3416479)) (node (node (lf 1302663) (lf 1103500665894404116) (lf 1302663) (lf 1302663)) (node (lf 169328347742228) (lf 8560081975002093977638) (lf 169328347742228) (lf 169328347742228)) (lf 9076843046387410583718) (lf 136348502523988)) (node (node (lf 972878684649324680) (lf 7969660047360073564168) (lf 972878684649324680) (lf 972878684649324680)) (lf 97926090784102505085681668) (lf 9445854497302812229816) (lf 8265006130714777223212)) (node (node (lf 123705863938193) (lf 7969903241739952013320) (lf 123705863938193) (lf 123705863938193)) (lf 5302214727) (lf 3326241) (lf 125351037141046))) (node (node (node (lf 13221798021) (lf 1785940) (lf 13221798021) (lf 13221798021)) (node (lf 103915460010125) (lf 7010528444612839030810) (lf 103915460010125) (lf 103915460010125)) (lf 1843297) (lf 1008892087498440732)) (node (node (lf 401425) (lf 1103490771497566246) (lf 401425) (lf 401425)) (node (lf 12685107373) (lf 7969849220534656024624) (lf 12685107373) (lf 12685107373)) (lf 860233) (lf 15435874315)) (node (node (lf 18143888236557) (lf 828750301493461000) (lf 18143888236557) (lf 18143888236557)) (lf 1035941177349128326) (lf 16577847519) (lf 136350985551916)) (node (node (lf 1351717) (lf 7453232280287582666764) (lf 1351717) (lf 1351717)) (lf 794701) (lf 3408193) (lf 1117018059967332406))) (node (node (node (lf 221195) (lf 15034171488) (lf 221195) (lf 221195)) (node (lf 7449600047) (lf 7305703374689027883040) (lf 7449600047) (lf 7449600047)) (lf 15369789603) (lf 425995)) (node (node (lf 12013756563) (lf 118760007204926) (lf 12013756563) (lf 12013756563)) (node (lf 175926223028256) (lf 999917876880851032) (lf 175926223028256) (lf 175926223028256)) (lf 909361) (lf 8265006121918684200988)) (node (node (lf 8117414155484147122316) (lf 7010510420318724866056) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 57729259970569) (lf 3195139) (lf 1026932871938015284)) (node (node (lf 6912663591) (lf 8560181039900245147660) (lf 6912663591) (lf 6912663591)) (lf 52232775720983) (lf 3375445) (lf 8265060184905422045248)))) (node (node (node (node (lf 1597573) (lf 704584) (lf 1597573) (lf 1597573)) (node (lf 10994466657705893576714) (lf 7305793440084505690132) (lf 10994466657705893576714) (lf 10994466657705893576714)) (lf 122610379350171) (lf 3457393)) (node (node (lf 139275) (lf 108860778528776) (lf 139275) (lf 139275)) (node (lf 864788446912544912) (lf 8560081973902582349860) (lf 864788446912544912) (lf 864788446912544912)) (lf 61029808136231) (lf 123151745351691)) (node (node (lf 12416458901) (lf 7969624018563054534664) (lf 12416458901) (lf 12416458901)) (lf 14161584323) (lf 206716307046488) (lf 102266124533804)) (node (node (lf 10625612834976808796176) (lf 972878683709308936) (lf 10625612834976808796176) (lf 10625612834976808796176)) (lf 121509793800333) (lf 3211543) (lf 1008911876090232886))) (node (node (node (lf 4630618117) (lf 8412724216084984234060) (lf 4630618117) (lf 4630618117)) (node (lf 1351104630041640972) (lf 1044936278686892054) (lf 1351104630041640972) (lf 1351104630041640972)) (lf 1008927827197264028) (lf 112159246352395)) (node (node (lf 1695903) (lf 118757322850326) (lf 1695903) (lf 1695903)) (node (lf 16644571321) (lf 1044936279760633894) (lf 16644571321) (lf 16644571321)) (lf 66527500755045) (lf 136348502523990)) (node (node (lf 120407194837147) (lf 828744803935240200) (lf 120407194837147) (lf 120407194837147)) (lf 125358017388738) (lf 2105533) (lf 8265060173910305767468)) (node (node (lf 15101075617) (lf 8781623031379431981064) (lf 15101075617) (lf 15101075617)) (lf 14966972619) (lf 3440941) (lf 125351037157430))) (node (node (node (lf 319495) (lf 1117015860944044116) (lf 319495) (lf 319495)) (node (lf 8707655931444491223180) (lf 8781415875692177211418) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 1585320401457315872) (lf 94561490010123)) (node (node (lf 10805715081) (lf 12349472816) (lf 10805715081) (lf 10805715081)) (node (lf 12684992669) (lf 7453376415266868084784) (lf 12684992669) (lf 12684992669)) (lf 15638249700) (lf 8412490002516081475612)) (node (node (lf 1279039888305635340) (lf 8191075019440519381000) (lf 1279039888305635340) (lf 1279039888305635340)) (lf 4899528773) (lf 140753999085790) (lf 136347495350324)) (node (node (lf 6778363941) (lf 828759097855049740) (lf 6778363941) (lf 6778363941)) (lf 794641) (lf 3547567) (lf 119860459159628))) (node (node (node (lf 1269899) (lf 16644784248) (lf 1269899) (lf 1269899)) (node (lf 16040468655) (lf 7305766425083811184672) (lf 16040468655) (lf 16040468655)) (lf 57731139018789) (lf 12482838539)) (node (node (lf 10182981046450943836164) (lf 118760544075846) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 106115691389089) (lf 7305793463174249873470) (lf 106115691389089) (lf 106115691389089)) (lf 2007267) (lf 1008892084880998428)) (node (node (lf 4228128799) (lf 7969741112153366380552) (lf 4228128799) (lf 4228128799)) (lf 12175202411205714526218) (lf 3514795) (lf 688180)) (node (node (lf 126455515504774) (lf 7305586274501646270484) (lf 126455515504774) (lf 126455515504774)) (lf 1540282755513507862) (lf 3490133) (lf 12885590080)))) (node (node (node (node (lf 1597575) (lf 136354072559688) (lf 1597575) (lf 1597575)) (node (lf 783720904639398026) (lf 7969714098252183502870) (lf 783720904639398026) (lf 783720904639398026)) (lf 120410684874907) (lf 3408249)) (node (node (lf 81605370723245044590002182) (lf 1103512759717183496) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 105564995960976) (lf 8560145024297365651492) (lf 105564995960976) (lf 105564995960976)) (lf 135805726957799) (lf 589835)) (node (node (lf 14564139157) (lf 5903624711100845686792) (lf 14564139157) (lf 14564139157)) (lf 15235342531) (lf 141303956300009) (lf 1026915279751774252)) (node (node (lf 10625756967207516209168) (lf 7969849198544423469064) (lf 10625756967207516209168) (lf 10625756967207516209168)) (lf 1062962225558880396) (lf 3277083) (lf 112155823800374))) (node (node (node (lf 10000343173) (lf 14630436948) (lf 10000343173) (lf 10000343173)) (node (lf 97318390292621) (lf 7969885235038023893014) (lf 97318390292621) (lf 97318390292621)) (lf 12913153249393488019486) (lf 102265050595339)) (node (node (lf 1140957193) (lf 1103478676735262756) (lf 1140957193) (lf 1140957193)) (node (lf 105015911211163) (lf 8560181054193896308774) (lf 105015911211163) (lf 105015911211163)) (lf 7047274569) (lf 136354072559627)) (node (node (lf 120409073901723) (lf 8559964864919107715080) (lf 120409073901723) (lf 120409073901723)) (lf 125358017388676) (lf 1941725) (lf 1116987273641639980)) (node (node (lf 11208532131) (lf 7305604284502109274124) (lf 11208532131) (lf 11208532131)) (lf 16040845519) (lf 3391797) (lf 126458467762230))) (node (node (node (lf 1368199) (lf 1026943867054456918) (lf 1368199) (lf 1368199)) (node (lf 1433647) (lf 1044936278955327514) (lf 1433647) (lf 1433647)) (lf 123710025179297) (lf 94563637493771)) (node (node (lf 1543675923) (lf 118759067680816) (lf 1543675923) (lf 1543675923)) (node (lf 12953575599) (lf 1044939579503476798) (lf 12953575599) (lf 12953575599)) (lf 15906676941) (lf 102265050808348)) (node (node (lf 103914386186381) (lf 828752500516749320) (lf 103914386186381) (lf 103914386186381)) (lf 7047028807) (lf 135255903944894) (lf 1523764)) (node (node (lf 125905692565637) (lf 972878683977744396) (lf 125905692565637) (lf 125905692565637)) (lf 119860928987282) (lf 3162439) (lf 1523796))) (node (node (node (lf 80999653353768227677749252) (lf 9150621011627589025888) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12819226791) (lf 8560172043696106668064) (lf 12819226791) (lf 12819226791)) (lf 128108474425541) (lf 125356808634379)) (node (node (lf 47832446984211) (lf 122060286967896) (lf 47832446984211) (lf 47832446984211)) (node (lf 106115288670369) (lf 7453376426261984362564) (lf 106115288670369) (lf 106115288670369)) (lf 2023635) (lf 112160655638556)) (node (node (lf 6375596055) (lf 828755799051681800) (lf 6375596055) (lf 6375596055)) (lf 927853687049044106) (lf 3178765) (lf 136347495612468)) (node (node (lf 7046750245) (lf 7305649324896429572116) (lf 7046750245) (lf 7046750245)) (lf 66526426882133) (lf 3178841) (lf 8412724209487914467392))))) (node (node (node (node (node (lf 548875) (lf 5772050504) (lf 548875) (lf 548875)) (node (lf 7046832165) (lf 7305703368091958116372) (lf 7046832165) (lf 7046832165)) (lf 66526963769429) (lf 3514795)) (node (node (lf 95118293049477) (lf 1103463281693196296) (lf 95118293049477) (lf 95118293049477)) (node (lf 4362477615) (lf 7305658340891777351716) (lf 4362477615) (lf 4362477615)) (lf 9003074085041039229092) (lf 1008911878707740736)) (node (node (lf 86871553228934) (lf 5682227753418909384712) (lf 86871553228934) (lf 86871553228934)) (node (lf 9445602264933595480224) (lf 8781623064364780814404) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 1108019663920054450) (lf 1035947771532460060)) (node (node (lf 10671579287) (lf 7453277314084833198088) (lf 10671579287) (lf 10671579287)) (lf 5167996941) (lf 3162383) (lf 15033172020))) (node (node (node (lf 7158066364012550996100) (lf 15435874376) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 26941055131685) (lf 8560036930209727168534) (lf 26941055131685) (lf 26941055131685)) (lf 999919527894007962) (lf 3539321)) (node (node (lf 1695889) (lf 1103512759985618956) (lf 1695889) (lf 1695889)) (node (lf 20669964324) (lf 828759099599880230) (lf 20669964324) (lf 20669964324)) (lf 131407143297191) (lf 14630420491)) (node (node (lf 828750302433935496) (lf 7231790284410349322248) (lf 828750302433935496) (lf 828750302433935496)) (lf 46734412161093) (lf 136904835801273) (lf 1116987273641377836)) (node (node (lf 12953329821) (lf 7969885227341442498568) (lf 12953329821) (lf 12953329821)) (lf 647243) (lf 3211553) (lf 5772050486))) (node (node (node (lf 13221601413) (lf 136347495612500) (lf 13221601413) (lf 13221601413)) (node (lf 97318390243469) (lf 6272640667264605274138) (lf 97318390243469) (lf 97318390243469)) (lf 14967070927) (lf 85770967351324)) (node (node (lf 139273) (lf 1103478676869480486) (lf 139273) (lf 139273)) (node (lf 846779546229620890) (lf 972878686393663536) (lf 846779546229620890) (lf 846779546229620890)) (lf 7047258185) (lf 1117015861950873696)) (node (node (lf 8043618172539877081226) (lf 6051252706886319079432) (lf 8043618172539877081226) (lf 8043618172539877081226)) (lf 98530627489893313900199942) (lf 17249001695) (lf 123156845821996)) (node (node (lf 12013887651) (lf 7305649320498383061004) (lf 12013887651) (lf 12013887651)) (lf 6510190665) (lf 3359031) (lf 1117015860944044086))) (node (node (node (lf 79174032212100) (lf 1117018059967332438) (lf 79174032212100) (lf 79174032212100)) (node (lf 3154468903) (lf 8560027928508030550048) (lf 3154468903) (lf 3154468903)) (lf 1153045214430691488) (lf 9060286516)) (node (node (lf 10403111059) (lf 14899675230) (lf 10403111059) (lf 10403111059)) (node (lf 1581121) (lf 1044943977549987910) (lf 1581121) (lf 1581121)) (lf 16040911055) (lf 1116978477548355612)) (node (node (lf 8117288054694580748428) (lf 6272640657369000624136) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 7047028805) (lf 17249018049) (lf 589876)) (node (node (lf 125355869642884) (lf 7969876222341210996748) (lf 125355869642884) (lf 125355869642884)) (lf 186922681532436) (lf 3195211) (lf 15302344804)))) (node (node (node (node (lf 1138821) (lf 136347495596104) (lf 1138821) (lf 1138821)) (node (lf 1333122667527847972) (lf 1044936278552674324) (lf 1333122667527847972) (lf 1333122667527847972)) (lf 16711950553) (lf 3457383)) (node (node (lf 6346382602072256233604) (lf 1103478674856214536) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 532529) (lf 828759099465662500) (lf 532529) (lf 532529)) (lf 1892455) (lf 5637734411)) (node (node (lf 12416376969) (lf 6493884492663606050824) (lf 12416376969) (lf 12416376969)) (lf 5033746499) (lf 16712130791) (lf 125354795368476)) (node (node (lf 14966841503) (lf 882806691161735176) (lf 14966841503) (lf 14966841503)) (lf 130305886871749) (lf 3326223) (lf 12482936886))) (node (node (node (lf 4630585349) (lf 119860458340428) (lf 4630585349) (lf 4630585349)) (node (lf 11068262641749675245580) (lf 882806692101259286) (lf 11068262641749675245580) (lf 11068262641749675245580)) (lf 15101305037) (lf 3383707)) (node (node (lf 1433735) (lf 118757188632596) (lf 1433735) (lf 1433735)) (node (lf 34638307581975) (lf 882806693175001126) (lf 34638307581975) (lf 34638307581975)) (lf 9076870067985174806694) (lf 136347495596043)) (node (node (lf 1269787) (lf 8191020976244990836744) (lf 1269787) (lf 1269787)) (lf 97926681079912863791333380) (lf 2105589) (lf 8412580083304722071596)) (node (node (lf 123708011454621) (lf 8191264170624869285896) (lf 123708011454621) (lf 123708011454621)) (lf 6375989323) (lf 3457321) (lf 688182))) (node (node (node (lf 1105927) (lf 1026943867054456916) (lf 1105927) (lf 1105927)) (node (lf 130303739076749) (lf 7305676349792728727578) (lf 130303739076749) (lf 130303739076749)) (lf 53332690018337) (lf 1008892084880637963)) (node (node (lf 9731940489) (lf 118758396592166) (lf 9731940489) (lf 9731940489)) (node (lf 12685107357) (lf 7305793455477668479024) (lf 12685107357) (lf 12685107357)) (lf 136904835916005) (lf 1117019160485757030)) (node (node (lf 15944730714125) (lf 7231844327605877866504) (lf 15944730714125) (lf 15944730714125)) (lf 126457193447558) (lf 16577847487) (lf 12482691124)) (node (node (lf 3557072931) (lf 7969741114352389636108) (lf 3557072931) (lf 3557072931)) (lf 794697) (lf 3440961) (lf 15435874358))) (node (node (node (lf 352267) (lf 15302606948) (lf 352267) (lf 352267)) (node (lf 11879702699) (lf 7969786161343779700768) (lf 11879702699) (lf 11879702699)) (lf 15504007363) (lf 136347495333899)) (node (node (lf 14161240211) (lf 1103490773510832196) (lf 14161240211) (lf 14161240211)) (node (lf 175926222913568) (lf 1044953873154637912) (lf 175926222913568) (lf 175926222913568)) (lf 860209) (lf 105563585773596)) (node (node (lf 8117414157133615890572) (lf 7231871349203642138632) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 7047159881) (lf 3227907) (lf 13690830900)) (node (node (lf 95668720124038) (lf 8781559983183671934988) (lf 95668720124038) (lf 95668720124038)) (lf 48934106488855) (lf 3391829) (lf 8412634137495366893632)))) (node (node (node (node (lf 1138823) (lf 136347495612488) (lf 1138823) (lf 1138823)) (node (lf 102815948431523) (lf 7969876226739257507860) (lf 102815948431523) (lf 102815948431523)) (lf 122610245066955) (lf 3482023)) (node (node (lf 253969) (lf 1103500665089097736) (lf 253969) (lf 253969)) (node (lf 105564995961004) (lf 891813892295540772) (lf 105564995961004) (lf 105564995961004)) (lf 1612349146718330918) (lf 125353386082376)) (node (node (lf 14563942549) (lf 8190984947447971807240) (lf 14563942549) (lf 14563942549)) (lf 15235326147) (lf 25233924200) (lf 864785690750517292)) (node (node (lf 10625756950164884652048) (lf 999900281473581064) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 130305886822541) (lf 3227927) (lf 12885426230))) (node (node (node (lf 2483200005) (lf 8486511192379956658252) (lf 2483200005) (lf 2483200005)) (node (lf 1351106279510409228) (lf 7969849206241004863510) (lf 1351106279510409228) (lf 1351106279510409228)) (lf 1826911) (lf 9060401163)) (node (node (lf 1695919) (lf 1103490770692259866) (lf 1695919) (lf 1695919)) (node (lf 105016045559963) (lf 1071957877524906022) (lf 105016045559963) (lf 105016045559963)) (lf 8121032807) (lf 136347495612427)) (node (node (lf 102814874558611) (lf 7305586267904576503816) (lf 102814874558611) (lf 102814874558611)) (lf 112163408068740) (lf 2007277) (lf 1026915279752036396)) (node (node (lf 8265006124671624773776) (lf 7305586270103599759372) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 16040714443) (lf 3457325) (lf 704566))) (node (node (node (lf 581639) (lf 15301640276) (lf 581639) (lf 581639)) (node (lf 8707709976289488486540) (lf 7305703371390492999706) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 123710025212121) (lf 102266124468235)) (node (node (lf 11879456905) (lf 1103489672657010736) (lf 11879456905) (lf 11879456905)) (node (lf 1564735) (lf 7969885249331675054128) (lf 1564735) (lf 1564735)) (lf 136355080093924) (lf 94568469331996)) (node (node (lf 1279038238836817932) (lf 8560009900915381501960) (lf 1279038238836817932) (lf 1279038238836817932)) (lf 48933166964805) (lf 140753999085758) (lf 112162668904500)) (node (node (lf 6778429477) (lf 7305703363693911605260) (lf 6778429477) (lf 6778429477)) (lf 12396644405983100600336) (lf 3195205) (lf 13691732044))) (node (node (node (lf 1400971) (lf 8486529217773582450784) (lf 1400971) (lf 1400971)) (node (lf 11745452199) (lf 7969849211738563002400) (lf 11745452199) (lf 11745452199)) (lf 195720049893444) (lf 12482936843)) (node (node (lf 10537312403) (lf 1103509465343000646) (lf 10537312403) (lf 10537312403)) (node (lf 106115691323553) (lf 7969876249829001691198) (lf 106115691323553) (lf 106115691323553)) (lf 2007251) (lf 10469572636)) (node (node (lf 6375612447) (lf 8191102041038283653128) (lf 6375612447) (lf 6375612447)) (lf 120410416455883) (lf 3178761) (lf 14630436916)) (node (node (lf 1035923583015338118) (lf 7969669061156398088212) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 1777753) (lf 3539285) (lf 12885606464)))) (node (node (node (node (lf 1335435) (lf 15033172040) (lf 1335435) (lf 1335435)) (node (lf 837765199746654346) (lf 8560009908611962896406) (lf 837765199746654346) (lf 837765199746654346)) (lf 999920078253867210) (lf 3424633)) (node (node (lf 1187979) (lf 81373255860236) (lf 1187979) (lf 1187979)) (node (lf 105564995944592) (lf 8560172045895129923620) (lf 105564995944592) (lf 105564995944592)) (lf 131407277777095) (lf 1008918475777507404)) (node (node (lf 12416458889) (lf 6124985639985762959368) (lf 12416458889) (lf 12416458889)) (lf 14161633475) (lf 136905775456473) (lf 11543150636)) (node (node (lf 10805829789) (lf 7305793433487435923464) (lf 10805829789) (lf 10805829789)) (lf 1062970472097464460) (lf 3391773) (lf 112155958018102))) (node (node (node (lf 11074084997) (lf 123151745466452) (lf 11074084997) (lf 11074084997)) (node (lf 130304007577771) (lf 8560181045397803286550) (lf 130304007577771) (lf 130304007577771)) (lf 123710025195727) (lf 864776894657298443)) (node (node (lf 2214731789) (lf 96768029491236) (lf 2214731789) (lf 2214731789)) (node (lf 102816351084699) (lf 828759099868315690) (lf 102816351084699) (lf 102816351084699)) (lf 8121032805) (lf 1026943869403299936)) (node (node (lf 6862900449933387776138) (lf 5903651732698609958920) (lf 6862900449933387776138) (lf 6862900449933387776138)) (lf 47833655337027) (lf 1941693) (lf 1035947772606201900)) (node (node (lf 11476967587) (lf 7453178237092054122508) (lf 11476967587) (lf 11476967587)) (lf 1071978770998051014) (lf 3424565) (lf 1785910))) (node (node (node (lf 1630343) (lf 1035951066443415638) (lf 1630343) (lf 1630343)) (node (lf 3288719403) (lf 7305793443383040573466) (lf 3288719403) (lf 3288719403)) (lf 1153045214564942040) (lf 1008900883591462956)) (node (node (lf 1812127763) (lf 1103509463866605616) (lf 1812127763) (lf 1812127763)) (node (lf 12953575583) (lf 891820490707484740) (lf 12953575583) (lf 12953575583)) (lf 15906676909) (lf 119857236852764)) (node (node (lf 121506572230797) (lf 7231862342004387381256) (lf 121506572230797) (lf 121506572230797)) (lf 4899528713) (lf 2105593) (lf 1026926274868150324)) (node (node (lf 94569074278532) (lf 1044936278015803404) (lf 94569074278532) (lf 94569074278532)) (lf 48933972254741) (lf 3211591) (lf 125356808634454))) (node (node (node (lf 81000833945388945089052676) (lf 136354475212896) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 16040452263) (lf 7969885240535582031904) (lf 16040452263) (lf 16040452263)) (lf 130307766132933) (lf 1523851)) (node (node (lf 47832447049751) (lf 1103509466550960216) (lf 47832447049751) (lf 47832447049751)) (node (lf 141300197695665) (lf 7969885260326791331908) (lf 141300197695665) (lf 141300197695665)) (lf 2023603) (lf 10469670940)) (node (node (lf 10805829787) (lf 7231889363602151653384) (lf 10805829787) (lf 10805829787)) (lf 981897982156300426) (lf 3195149) (lf 125358956118068)) (node (node (lf 3288653833) (lf 7969732111551181389844) (lf 3288653833) (lf 3288653833)) (lf 53332287348809) (lf 3342687) (lf 123158187999296))))))
set_option maxRecDepth 524288 in
private def p17238 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x182423b4c0b8bde0f82604c42b011a301e09d816c980b0ff45fecbfd07c5300e2168c01827610825ffc46d004d2ff62fa8bfb8c4a14625fcc46d08d6009a5fbc40707c20c8c1d14bf580d601bc145823297e70b342a14bf18a322dec1764bef81e6055a5f6c55105852fae036806b02ab064c0aa4be9876e13aa5f3c01103bd2f96039816a97c710ac2124bc1832a2f0403e4be1809207925efc5930af92f760a8807c974710c40b74359805e0d641a48ba300a127be4f78ad706d62b3a4f7c35906c22b424f4c9ef092a27a2587c4e10741119620c8b0e88c31194299846097b701f45e0819697b3035c5ebc041163d2f560bd82af02012f4e0618035071602025e8c13f028603bc20f431d84e60a6a180c31d0636141a17dc30105f6150a178c2f105352f3e0f28bcd804a0ce25e5c48309b50be617c854296bf164c5af4bc984ea0a525e3c18f05c92f1602683369787065c03f8bc18afe169a5dfc3b906a52ef61dc8350977716442c04bb986222ede1dc834a976b0e2c03f4bb3814a028c1724bad854e16f42e682ea849f093c1268542973b0c441a54b9987be03d25b7c54b0a852cc659882e4966f006c0ef4b318502155212ac30b0691094612a853f04a12c9602280d1049a05840474b2388a6065a2cdc0df02e215f42cd81308c5b120c0f0462b86220ce218bc42f036d0c5618b83150a0d18a62af8b228c330ac42e385ba8c2f0054592461180d62dba307c0c71739182e2588b368c0f05cc5d645e580d62e620c6c3711661018e02d818c80a30144031408180d60202098c06d02610d2602b834880fb01ac03e434780ae0d1a081c0530205041602981048203014c080437580e20dd203fc06b00fd16ce31685b28b3f18b42cf400b8c32002a2c8c6190b21161e31485868ad718a42b545d58c5217922e9c5d50ba517162ea85c48b7317542dc46058c0e18122fdc6070bf517d630385f48b47181c2d145ff8c2e183a2edc6170c1517262e485fe8baf17242ed45ab8c2216aa2b6c62b0ad915be31585d6801715bc005456d8ada002a2b5c56b001507be02e81ee968f01dc5a34b4380ee2d0a59fc509167d0dee03c837a812701cc04944878a16121a1bec07906f907ce02e81f283e301740f8422380ee088a10dc0770435087603b821c843f01dc10f422180ee0882294c5090a51041e02d8106812301cc048408f80e6023a242c50b09091236285848c8913142c244448b8a16122a295c5090a5514b6284852c961f01d4587414180ea050209fc075027d051603a8144869f017c1a7435180be0d42597c319165d2ec601f806683ef01740fb4baf8ac2150a2dbc4dd0a85059e30b85b682cb059c2a08164807700ec0678b1e86a7017c1a9459b8c52166a5d6c0dd0201185602e8614975706f413f8b62962f06f40f2458d80ee2c5a04ec58d01392ea6010801b020d2dbe5b78080974f0ba40ca4ba5855e2d9a5d1c5dd0aed2e862ef85e78c56179a5cfc07704de02e21bfc07906fd2da604e8b6902050e0603c8380973b0da41eb4b9b814e02dc14c41f580ba07d25ccc02b01012e5e053829c972b2dbc03e458f8b1e02722f4c0a301660a622bdc57b0bd1161e2c3809c97270c4419b436d80a200bc1b680629723089414a4b61801602745b0856c8bb318642ec4b8f85e60a725b7cb6f01392e360228241171706fc0ef45898b1202725c4c57b0b012dde02e8b76970302cc5c0421580de08525c3c28905dd2e1602880c502e606540808b838b2e16a25c0c0a305392dfe06c829c8bd717ac2e4858496fb03cc3fa4b7b8c3e173a0f7c27103dd2de62e085af8c2e16ba2bac5750be92dde138861496eb2d0422a4b738dd603cc3ee4621851e0baa30fc6210c3d17be31685ee96e306bc183457b8c3215ea2bfc62b0afd16c631585b096df161c314857c8b17162c04e45e18c3217825b6c03f163d2dae5b4809c96cf2d9c04e45978c32165a5b4c5970c32162a5b3c58d094604022c9c6290b252d9613e8b6380ba07ba2cec6110b39177631485dc96c318ac2c44b5f8b4a065a0a1c0750285079e03b81e6965b01e459641e784f2087a0f0c1e10026079a30ac1bd03dd15ce2b9861496bb005401281de828f01d40a341c58772117a0e1c1c3038a141a2bac5750c492d6e30e85bd8c5a16f22b8c61f0ae2173c175462f86860fca301c4550c0617c41f145cb8b96171e31785c696b317bc316860096af064c17645bf8b7e0bb42b885ce96ab07b41584b538b4217c631085f096a314342ab4b4f835e119a5a6c5ed0bf318bc2fc4b4b85860b14150821c969318842df41ad886602140d6816a968f072413d821c968b0b4c2a14b4384ee08725a0c61f0c42180a59fc55f0a552cf61fd83e096770b0c1638077037e09e410e4b3985b60b0a59bcb3106ba269a59ac0a3014e112a599c56305a2150a598c36f06b626aa1a5c05f069516662f184a38c22166224cc4990946141a0c6c18d020d02ae05580b1004d2cbe02f83b306952cb61da8380965703941ee4b29885e0e7a593c18508952c9601180fa96471424286852c964302cc0db406780b2035c0334b1f80b2019a58ec0d905fa0a721a6c05f06220d3258dc43305aa150a58cc4330a852c5e13d821e962b145c589c4790c3a18263168608962310bc2a14b0f81de05020fbc1c104ee07da586c1ed041d) (ReplayFast.packedGroup 6 0x4122d7c4e1011a0e8a2bcc0fd082115de18783748acf02b400c81411632051a290c01900360a9416582b4898f18742de82a6897b12f4484814f127d12f60a8814b120d0fd60ec847a81eb01fc5dd80f487ab016403580710c6a24441c88992868b18dc5b440fd8b9a0f5407e8527068a02bc050805f00ba0fd4558829d18e10fd605780a100ba016400e800d06be0d544b5898f0672120c14e8c8086db149c34380af0142017c02c829d051e26041af8ac486b332644c843458b9a0f5407e85270d0602bc050829d051e235216cc05f00b226441ae89988563017c02c893106ba24a2106c05f00b2255c1ae895081fb0f5407e820d079e1a1a106c0fd0a1a0f5405780a1003a00341e786a90d62083463b83390d7e0a742638329051e2b4a106c6c1135212f207ec0fd039f143459f40fd87aa17341fb85210d061a4c34686710d22199c07e81cf054e170c2fa860507c211542dd80cb0cce0a9c2e085af0c660164027800d0036171c2fc83f307ea0ea407f830b041a1a641ac8c7703ca222a106c1ed05620b641748587161a08342bb836c839f07340eb81d30d2e31e432d40fd8d1a18cc1fb804f003a0034191833907c231dc2f685f70bde1a642e385f90b8a18040f683f307ea0a9c154845505620ea41a280ff01fa00dc0e780cb05b22d8223cc2cf19190f56159856718a617341fb805d00b2180c078847908e6133c2f986930d1a1a641ea83cd0d22304c2f685f907e60d1464b862f12d600bc028832f0ade15e2317c5f308f21a4c1e6868b09ba142405880af015a028402e8c97155e2acc241844b18fe10ac59982988be711e4267860301e218bc2f983cf0d5117ce2e683f7079e17ca317c369193917ce35886c10c5e2d341f244798b9a180c07884b107ee11e434986a90d7e0ca41f285f30bb611da23cc0f109620f3c34686970d22304c2f985db08f2075c33346038c8200740068603124e0ce426783cf00be1ac436083431415180e32085cd07ee016c02c86930d1a049c0c886028c8326c402c805b024e069c02f801d001a31ec26783391932190263dc9b1193e017c00e800d192e0ce464c8c7a993f016402d8127034e017c02e8ab106be1906320868c9363016c02c89b10d1a049c0d386409363017402c801d001a32744b589b1131d327602f805906aa2642493c05f124e0d7c1b48a14924f017c02c892906aa249a64cc35f06d22b7a648c01d001a11fc19c4a8989be2cca543c4df0a8526c664b83388b9b1734314850d0566157c294805f00ba003400d8a8713620d7c55d8c9703f6079455049b1815e028402e8059001a006c4ba8c9703ca26c2543c0af0142017402c800d00362a240f28a8712ea26c64b181f913612a2605780a100ba325c341829d051e2aaa543c0af01420174006801b03ca2a1c544820519212a1e05780a103f607fc14e8a928b9b173415986288b9b2a1c05780a100be0164006801b193207942e6835b06e225840fc829d1309173664c86830cce1a4c34b845303ae0a9c2de85cd051e0bba64cc05f00b2325c0c6867103da1a642878c76992f133c64b83cf13512a1e64c8c9c92e3017c02e805912e22a1c1028aa8993b1a3464dc05f00ba01641ad837112e1326664c869307f61ac264cc3f9080a1a4264bc4cf18f5325623c8c93987e0a9a648c29d155526c614e8988935319cc0f686c09277017c02d8059136224ec1f789a88c8319040798666991f0b9c644498b83f2262a60ac2d518293236216813b02d1322e2198336991302bc050829c990f0b6c642c2cb060d320e2168542990325740fc898098ff017402c896b154e08145424c7d83fe07ec5474c7b8ce207b434c44bd80be017425e8343157931e626f848c98ef017c02e8c7588d212b2639c05f00b226440fd8a9698e3017c02c899103fe2b12637c00d00360792636c2cd058531ae216816e98d30c2c1ab834698cf0eec1a94c658832051a0e1c1c316c52c661678b1898c70c842834c6181d6041a4ffc049091527ce4fe89ff07de27ca62fcc0d0c393176165854298b714442aa4c598862118a5b8c53f0a622dc262bc18318310aae0eb8c410555315616a84e1011a095a629c50d0a55314656189df04522b224e8c22d13a1313e07883e2989b01e403a842d084514b6207852c989717d41f04c4988660e7a623c44b0ab530ee2148c3a988b0aa42e28c438c4e1462618c07300ee095c12884df1861310623c8c3f8bb6170261ec1d3054e17143138c38987701e403a8441084530e62658516986f130c23c4c35855202a62e285f6801f003c00f81de813f02a404f829c9863003c00f81e49713171461845e5805601445c485e4986715d41f14b1396261452618c6270a2d071e0e381c90a0d30be29a852f0542141c0e482c6985b062415e813e98570364614c1830171309e06c8185017130961dd8350984709bc14c4c21830609cc17b82e4983f277c0188a0e983b13c42b98622983701ac5b4413182f2037c0984b9980722e6260cc07704f202e222cc45902c606da076c0ed028d2da60298b6896d7120c0f241878ac21552073c18701ce041a19ec3b3067904160b98b6b0209305e0c482bd04f20b9214fc24b01a6024a14bc29f014a0a5a60ac433011a05ba609c3f907c53046159852c867b0c641a94335866a005419e4c0f808e0e441898336981b)) (q (ReplayFast.packedGroup 6 0x91416982d5015e0284341424f8a7e017c00e800d07ca197c20d86b913c900ae2a08535005a118c21b84670a7e196c08a80f1015a007400c800d00f6054412282cf02ca051c20d8b2906d20cdc0a880c500be017402d804f157228e457e80dd02e60e1c1d3802a848b0fdc20786490ca20fcc2fd8bfa805b086c016811501e2017c12281650b7609261e7864c848b150429d85350a7e196c127869305f20922016c65b00be017432f802d13960914445c1ff13ad1a5e05780ad056e0b92122c05d00be272c2a0853b0a7e02bc05082f9052a07ec12289c684370454078805b00b2049a016c11502a2197c10d865b005a0f3c0b980c5015e02845ed864d044a0b4c341c295112a1a4a10dc11500be016c51889b7079e086a32fc0ad01420064006815d0d06023a10dc53f015e017c02d801b02a2193416782d50436197c51482290456150429d805f112a222c5484249815e028412446938d2e017c3498970912b003459b488b815e028417c82948d9f0544367488781420034120808e8d9f02fc03f46b996520cda0adc0ad0032056c15b813e8cb7016402f88948c6705445e1424f801a006c12781de81eb00c405f80f48c03017c02c894f06aa25422c7c05f00b2163c4cf83671355163e1ae858b86aa269211dc355122507ae1aa8982822b08ec0f5805f00b204544c8852186aa263a08ac1eb022a0474493423b86d208ea24ec22d010111862348484847707ac1af805f022a2b7c08e8a1483d7007400683370476045408e81ea887b017402c80cb12910f4e2e382ff99120be617f82f883d707ac23083b10476045402d805906be246c1f883d308a2048c48e43d380b212741e9843c893b01ac0388905072224aa21ec0590a42016c48d817d009e10f42c7446188c2017c02c892906e6286c02f80590b1624a2230c23b023a04521f2c0ad0032051c1678140847707ac230823b00b2045421b835f1246045c4a6845107ca158423143e580b2016c1f28934887b172421e446180b2017c3198990847704540f5805f003a003419b842f085608ec1af8a0b022e1ae42288a708477016400e800d066e10ac2178923022e1ae4228894c822b07ac21b805f003619c424e8461022a196c11d86030bc60dc41b4860115fd196e21b8461022a196a230c11508c11afe0ff8a2a8d57145c5ad82a88d17016444b8bae893b017c24e835f06e2286224ec05f00b21274494467180be1a2c1af86708d230da4477465b86be0d6c02d805912a624e422883e587e21ac211dc05f00b601644a889a708a624dc1f686b083d707ac1af823a856330fc23d423b85620f9411d81eb0cb60dc402f8ae306d21a4457f469983fe2ae234bc28303fe25c2349c1fb1521196e1af805f0cb619c61b88ae28cb715942b482b483d708ec1f282b100be016400d860b0d1619c44d3860313560d944cf81eb12c21a442b48c890cb519c6345805f00b2182c057805d00360d6c4ba89b306aa268c34681eb12c61a4c2338b1d0ce11a4e02e805912ea15a464486708d231a3408a84668d1b0074006842f066d1a2e02f805913220d6c4ca4683859a04fa338c1f91311196e0fc89848c831434294445782e6066a12fc05d00b2098412f896685e30074006850b067108ee32082b100b208ec08e899684770ac41f286410cb60d741e780af0142017402c845d08ae116c1aa811d12d6224c4c7894d0c5e150c338826704d209844be898d130208ec178467186aa01644c7801d001a0cdc1c183d500ba25ac4cc81e312ba032c02d893502e60ea405780a1009e161c2d2819b05ce07e414e898089030ea402c804f0ce225fc03782670b0e15f426d80b10142016400e800d09ba137c240809306fa257c48989a104560e1c0404671815e006c10e84df09b5199e05780a10531196e32082b100be016408e89908c830ac402f811d193218ce02f805d06be18ca317c01d001a0ce426e833687cb15e431783cf01fa1b1c02c86a9081219041f2835513450f961e780fd0d8e1aa420480590c82017c191860b07c919061af862f879e03f4363805f00b218bc35484090af218d64d3836915fd18be1e782b101fa1b1c02f805900361aa420486350c5e180a31ac05f00ba016408e89910c672ac41b98ae703c631ca317c9a70bc618060f581fb0c01180e02f805d19362aea300c3711541178e1b8837316110ac6158805f00b224a41b98a1b124e162e02e8a0303c607ec4fe4575803a003419b42b186be0ac2290c05900ba247c05780a104d209844928b8f12410ac602c892305622474091849d86b624b2158c05900ba247c497805b00be0074006819102520fdc2bc840f124e0ac41ae8355067211f424e8933092a148428884ae893b0164443805b032204a422b845b124e0ac46488543003a003419c847d01960d541ae83a9081e0fdc49180190aea0d0c290849d08820f722bac05900ba247c02d891b009e18dc08285531249148636786ab07cb0f942ba8514893b0164443849d0a42141a251c32308fa11dc35f40058bc61784251858b000a040a2f9c469090d17b64c589788b9b136c26c84690915171e05780a109b6137c14c41eb89062f820f1c48318dd0406241824703c500ae035802b00fe16042be85970b0e07ac08040f582a203d22ddc5bb1486053c4e045bb82a2052c4de424984920a52082c2af04d2) (ReplayFast.packedGroup 6 0x18dc35a81030b2e04145b485a904c2066c2b8851a819b00ac02f83cf0d620fc42bc40ad80020074006833700020bc401b838d071e0bfc000839104ce00ac02e8059015a01ac486890f06ba24640f181f9121502b60008391071a0e0c02f8267006e048c015811501e202b402c80190262252c48483a9041a03340b0817d02f2255449f841b07ca05bc0a041618062016402e894904c2013c308822d03c6251a098c00107220e0c02f8267006e048c08a80dd005602b402e8059009e00640b98161121a243c1d480cb079e0984098815b07e2065c48b8149097a06de20d814082c305cc08a8031017e0f3c319413182e603245b4410183be122a047c59502621622000c02b04ce023c02c810103d6098402f803702461804064858f0a4e05cc08a80dd009e058411d81b706aa0f3c0cd815b00de00044bf8481171a17320dbc05904ce0404015828f03d505860158267011e016408081eb04c2017c01b81230c0203240b9811501ba013c035815102b60f3c0cb415b8b5216942cb858702630d04081410184ce017c01b81230056045402c86010b1e05cc29385c70cce32242e6822505ce091c11d803101ff054405f8bc0811f017402c835512dd017e015835f00560d6c08a80f100b6016409480370056045402c83550752268c16c80ff011e04040bd805f1339040606e8059009e2d9c0358071122a26b41c88574811f016405780cd0489017e02c802b06aa268c047868d02f225140ad805e81ff016401583551346023c346805d12ea0abc4ce856108be154c08080ff131104060b0803681ff016427689b4811f00dc01582d9022a037402c83a902020d544d180b1015e02b4050804f036e05240dd821b133a023c17280ff013a2da42ce83f1127604c4593813b128903fe17a80ff079e1ac217ac037005601641aa89a3022a03741d48101011e086c05680a1036e06ec16c8191009e2d9c0be83cf01fa1a1c5f886c685b3017402c8975015e0984122cb1d1311023e02c889707a20f2c06180cd0d3e24544c4808f072e0bfa10dc059015a028408081b70376225c02e8975009e09a4157817b0c5e2d9c1e883cb019a1a7c4c4808f05fd06ee035806d122a05644a2410180ba01644ba804f05fa0bd44c4899d04c20334157817b0489017e317868a806f00ac08a805b00b2003400d8267126a03741aa83a905b2263c02f817d07e20c5c4c081bb006200dc488810112b906ee1ca8383068a0164133811500b624d406e802b07520d544c7805f02fa0fc418b898106da16542bf821b05b201744b58893015e0284027862f03c625740dd856d061e264c1c6839105f624440618b9101010e5602c826700560d542ba898e868b099c02c802b06aa263c1ea83830ae90c5e02c805b126a01744b58261019a0d1202fc21b04ce01640158355131e0b641ae867107ee265c22e83cf0ce603f43638059132e016c49a805d12d6017c157831713190db610d826700b200ac1aa898f05b20d7433883f7022a016c49a80dd00ba25ac02f8bd5131a09344cb845d079e03f436383178aa615444cd84950d8212bc25185db0c46145217cc01d001a0e5419b426786be00aa126c17d07e2040a015c05f0cb600ac64c865b00be00ac126837315cd093602f802b0cb60174558800d003607ec5b58a96848b18c45b3402b848a196c0158161049a078c349424f845a01f2126c16100be01741b98abd03fe2b62122c65b0056058402f805d024627bc12281ff1575091602f805d06d61a620f4c36906e62c020b0c2fd1911023e05680a108660c5a016c1610a8500ae32d802b00be017453481fb0406298c54081e306d229e2015c02b0cb6017c02e836906e61a4c01681ff1572078c55e402d80be2b3c0f18ad88057086c1e7865b06e60dc41b4802d022a03c405780a100be0074006802b05e60a5460a8337056a2bfc580840f06d900ae08a865b00560da41b9802d03d20dc412280dd191e023a0f4c05f00ba00740068603119a2ae40f48abc848b017c02d801d001a22cc51c8a3d147e07a62938c8b07a5023e02f8b85055e07ec57a8afb03c62a6a016c02b022a03c402d805902520fdc32d836906e6092420786470ca21454605861c805704540a881490cb6017c050805d00b600341b4837106e600ac4598a31144a26dc51c8a3d147e02441ca852707a61afa015c019029202b408a865b06d20dcc016814102a200ac02f80a100ba00340f48603119a2ac44e58ab9157a149c10a8091011e0f4c1cb8245110e1a4a122c05f00ba0854466852707a62f2c12941e9822a02b40a480190cb60da41b9802d02820dc40a8805f03d2276c4f289ed114a27ac293821507a6222a10ac01d001a10ac19b41e9815a00640a0865b00b2045407880a100b60034048808f09c207a4093842b042a0bc417f421580be1a4417f41e983d20284006809106d2017c1c881ff159d07a610a805f048a0f0c0f4424580e207fc56a421580be0064130826904ce2b2c6168ac083d30284006808f044a05cc06e80c500be013c2c48b670b6207fc34981e9110e0854560402d8296052402f80a100ba003445b85bb1492296c52f8091072a0e5c17f81ff14ad00ae32d811500be0284006853f0a6a14ec2a0802d08c600ac122814902960da412785bb011e093452d82ff0d25091632d802d0a8214d42338463086e))) (q (q (ReplayFast.packedGroup 6 0x2c603a801f0ce502be21984dd016202ba080c82107f6218a057c101015d205e073810701662d2a057c5b50866137416783a3102e01cc04484ff0a9202bc1604817886613741d1881700e6022434c86c688cb211c1ff880e816302c41cc40af88ca02bc10c86c6902f0b3c280850507ba122c09b8b3a8203009400a846b02010dfe1bf8813876a0edc3184807815e0872264c4c90ecd1b6e16182c500ee1afa369c07500ee0b12367c3bd164d1b1e16786bf004e1b0609b86728d7f0a8415180268d7301d4039816c8d530b14161807709fe1aa22fdc5fb0d351ad616d83048d630a343a646ad84de0872354c56305b62d2c16286a584f6155a22cc13b059e16d41bc85470a9630bc22c8b4a8d3f02dc225469d85822d1c283469b8ac60b6c2ac46998a160a8423685068b9f06ac18344ad895a12ac1dd834a8b6b142c26e8b1884670b3c2da85cf05d60bbc16b8191058205bc109807b0465176e2e085db03d518de31b80b88d2f03cc37b469383a60a9a348c4e509e11a361e687f08d170f3441d4687879a20ca32dc3cd1059033628880cc8c63157c31843c385960f0c2b1865a8d071fec3a0886f051a07645d643e587ca1682205c40108162052339c2c7058609e410e467185ae0b1224fc193093d199e5ba85188cc7085c12c446588ca087232fc2830c6512a60af825888cb11b4232425f86563032124c4f309ea12a2110c53d049208841db825e8cb70b6c11d43e9986a0fa20f7c01303dd04f609e82e3084213f42ac44b587f612d2328c1ed06862aa2326c48d090e0ccc5ff458f8b1e213a1c8c2cf08560ddc09d8247084214042828b3b0586122c13c8391043a05ac31b801b18ad192661a8c128c8f0ff420488128c830764263c4c70a3113de167813b09ed18de04281a502d518ce0c882ee8c6314342aa4247885a0b3c123462f863e318a308c3fd080e217227bc42109ee150a305c3b70171181e20380f317f9180e1fe87788c0310a45f945fb89fe0bc22f1c5c30bea0f9a18cc31907660df211dc23b0ab1171e5a98c128b7f11545a085148b77008c1c045b18abe0e5a000c0010d3516be0108023044602dc1c04567816602d42b340b1803a02c22cec5090aca150a2c7c401108102c605883808af310cc30e85ef17ed15d62b08c5a8ae3158c2aa456d876e09ec2b341c9839206fc2434567844600941c0455187fa102440a451b896e145225ec4c90a2912d605483e28967131c28d44af8b7e0aa21e1c2db0785128e26784690945118626784608947143c254414b8802102c40341318262052a24fc2ef16f6145a24ec01b015e088a240c29304b50f0e2b183c288cb06fc245445d86522cf222dc34b095d11660578026880b03cc60243f9880a0fe440a443d8666077424543e596920aa21eac33307450a76137829c87a7187428a43d187d202a415643cb963e049a1e1c55b0ab214440c643978a1a15621cac405080e0fe440b438f80a62e921c6c405080e1da21b6c4b31929013e25a804e8033032400c400d817e00321a2c03309390d060618bb4830b061422c431784e630aa17fc03117b90bf61678c08849f10b412741b7831606da17dc0310d9d0be621985ae85eb014c30342f185962ce2077c18b01dd0b662af864084e3062c23242678abe2d42110c37f06fa009418f8c01044109860098015043a02dc1be425f8a7a14c42aa855b09fa0af4210424f8276108a124c53f0a7a091e09d84210a0a0b1a122c3bd04f602e211dc4ff05810856336821507921a7210dc1af18b1085610a84dd0d41085636582150cc61384350421580de01ac0ec8235041b16d45a482a683d7075c61b41e384e207d20ddc021002207920c6c3b704f613aa0b0c5610ab1012602480fa82b70d7c0f441318262182a0a5c131031a26ca098c35f0bc5045626684cb104903be0778c64819b141c18a80ad88e2009a050c4071625024624f8c66811f07045a1405f80be1b4c0eb86d480bf074c0ea86da809f317c28b402b80561aa420086a48057101c1fe86b0800300ac1af8000806f10cc0b7400180b2000402d888880330544127400d806218ca000c05f022a00dc02c801d001a048c133800105e2006403d804f0a7a14cc3468215066e159c21984bd0491013e0568001003201ec00e800d066e18bc1cf40198056045401b805f04ce0004056835d07520bc4091805d00b2023c21e8973121a25e41e7807105f2149c00c83d312d1006602c805d024625240b980dd0032013c0818b690b2e098c12f85a912da065c0a4814b185a2502027c2f900b20174091894907e225dc027826304ca25b42a9897a809f05cc17880dd0142017402c804f001a056c0cd819705ce0ba40a4814b12da02444a08697072e2dba047c03700be099c00082f102460164066868d0c5e023c10681e305fe251c0fc894a811f000400e800d00be033419b8383022a00ac13380ad0c5e1a341cf840f089a0d741d482f107ee037402c8131067e0fc40b0808f037601c403689af1286116c32f85428377032c0b980dd009e056c147819a811f0454015803704ce000405680cb02e60ea417880dd009e06ec038808f0bce0dd20ddc05905fe261a0b0c02b022a037402f83f700020ea41ae80cd081e04c4191826104d600ac1ae81610d5a13c430985ef1679058660e85148263032c0b9844d009e) (ReplayFast.packedGroup 6 0x1e418942c3831e0b0a1a0c0350681100e0c4814687bb00845f343138626009a18ac0dd020509e613c8222834b09f40f840ab885a0f6c09c80ab04c21092055c42d034a10841be8139015504d609a8420843b08744ae8c7d1509083e0e9820e84670d741b98990843b08cc10e42b9927a0fc44d54233840a07e44b5423193322b240ff8ab484430234624421d954e31f44c04213854a0c52072c4310b39038e07180e50a0d02860508aa7040626020d6c433161d0696216841e82b307b443e414b810605aa050c201041625aa049c4310ad22d3a047c551101a100c422401d803a0fdc00b85610862023a00ec01d01420b3c232813b0125028600e80a1012614140ac80168127024c3c140a1814200740d2884d0e82005c218828d0295069605087fa8297146430e861f029608ca00ec01d034a141400b815910e9069600b84ff0a0a056407e81a50f061fec3a0881b03b20a3419484c105d611ea0d2c7f5101a1ce43ba828d098207643cd8bad0b820b5c2b982b882b31104601414b8bde313a07ec565081e3042047c1a908cd007600e80a1011e21d2058cc4b0b85023e16780170862138c2ce401d814202b405080170ac216e416780b1011e052c05088750142005c2b085b9059e02c428486b9003a03f416b8682811f06bc23282db0d360c1c09982c10aae110c047826f168e087401281bf0c8e0f741c0808501fa14dc594414b81421e0a07ec69d0aad02b62868874803b04cc2b082cf09fa0f7400e8315063e02b417086a5058102b62b08431073605640428c59088602e2050c0170ac20b3c0588431027611041618673027a093c27b82e1003608840d68821017102260e984c680b311bc0564017802e016443c801700b20b3c0448465027621ba044c01700b21d240448059002e215c203880110de0b3c09d842d0f120a3422c4089802e03f402c8882802f0b3c00b8465027621b400b80890142052c20382cf08ca04ec049414b859e119409d87828143005c1678465027603f443a4089802e0b3c232802b8276213200bc01710a600ac044874710c207641fe84c68113005c3c3402b81fa21fa00bc0a10056052c20380170112024e26381d90e81022601580a102961e0c00bc407059e04ec21681a501262ff4621823101e2174c282816902da10940c8808906f2005c17641a5859e04ec21684070e3e1dec28c8c430c3a174c2f78c1301e205a40c88b86829703f443a80a101fa0b3c09d878d0e9a1ac40ec8bad04260a9a050c02b02961d8439881d9097e02820a5c0fd100500ae42680fd10b21dd40a58231005612fc25981d90e7100ae09d842d0a0a109403c802b034908c609d863684270b5c2e082c502ce084c11843958b9e02e2150c7ab05b103f615080fd00b221e2150c0fd10da0a841678394854303f43ff8747059e0a34150878703b21b145d6836d05ae21ec13384e9169604cc1fa42a18d8e03f43ff80fd0e8e0b3c146813b0f0e076431b82a10ce22eb2175c60d0c12174c30982eb0a8a13c22dcc2cf00421b021fac55f072e209422541a5885a04ec1678379034a1afa155c4c3055508d60ec83f5046a16e4306401785ae005a0d2c0f9011205b207ec71901fa0f3c40d40fd8abe142458c8433059e04ec41086370a0a0a845f18c03058a01e41c9843708920b840b580fd034a02e215cc69104cd0a8615082b90d5120c613d8266904b157c13383bd072d18de2198821059e02c433982c70586006c13c82e30c6d208622383770845205e1da844a900f0edc31783808f570a9c2588c408d8f01642af8509059e1b1a3cdc1d9054d1c6602c85090abe0b3c34386c7885a138c2a146b98ce60b1c010802507ba071a354c26704f60872346c3cd0e3118ce05b827b0a91152e1de844a8a93158c62345478a22155a2a2c4e505ae099a1cac13b08c901661ca80590abe16d41e683cf10090e5602c855f0b6a0e52244c28909e10f5614580cd851e1cb202cc059019a0f541e6876e87ab1e1c066c0cd02760b3c1ea846585b61aa21eac05907aa1a2c1ea887e84c30ed41be414b829609821eac0cd00b20f5222cc519188a189c07885d30c6605a21eac101072a024c34643bf864e2cf2130c7f5012704ec21682cf188a310c07885d3012605a400981910ce60bb428282d7084a09841624395903e0f2441c439188d21222199c3fd1061033602c884d10da21d420380cd0c3a1462049c16902da034404941c98026009419b40cd8bde0f844198327103502be21984dd01120f5200bc2cf05860b1400b82a1100d016e3d584090f3501662da843309ba0b3c02c813b00b6152c16182c50a0a140c1518077084a1164044833313fe05b202dc4dd0722093a02cc5b50866137428580af06620ccc02c8b2b0432000435f86c700b600840e480cd09b108660398079073d016602c85b50ac60ad202dc2cf0d7e1b1c16085491041016605784110432016402d812c84330b3c198833308661ae42da85630202104435f86c70042208428885470a9215141a786db0582205c0998219072a00dc0d2829b01720e945068a33158e2b6c5768ae313ba03740be80c304c60fc460d4395810a303c1df80b8802f01d400b86da820304041ca814b08c9208601083dd0d31202e35f82c08c8f006c0e582190171040640586470201201e40386c6901720fc42a84031015)) (q (ReplayFast.packedGroup 6 0x158442345d780d6175a22dc50f08b502ae00880aa88cb0b74319441b8596119209ec449027908be597839e82f3106c117414d817e053206fc17901bd18d631a835b0c9918d631a836506e2267a323c27d03e918de19584070f35186e00b84e1163117e615983808833141427e869b08320bc2086c10d0f0e0f3c3b345f388e6134a2c2c563059618da264c1ab061105162b18144897b143c2518c75175617ca07ec50d01f90e4e1c9826088c710bc5d7410d821a11043c1445d983a145a086c56102190fce2708bf28573142c543410d8b0a043421787750ede0fdc20787670f1a191c3bd410d8b0a0434207878c821b1dec23185850a260fdc090810d0ece13243ba83c9097a1dbc30e861b0bde17e422e8b3d0f120c8c1b483550a1613741cc83a307e62ebc5978b250b9a0ae22c2c45f08521e0a1d0c1a503ee0b020a9c0f302a50de621584dd06f20cc41d0447188e2088a0a2c1450ab10cb616d81450d3501fe01a832d0b0a01fa42ec4010a3121560b98196909f128435c48478a22110c2738554828b158c18283030c1a155a09fc13f028a062c20f422980f608a422c430186020d2a422c27d178d17f601080250392131419c440d8762113c1f583470bfa1032420c5110ab120fe5988558875f0ebc1ba42b183ae0ac4156460b865611da03cc2d502d1017603c805d04fe182a117c18b102d0836106822e9077137c245422189c20882140c281185114ce169830688df14cc237423d81a608f4611477d814a2d8a104c1c116ee0962003c26f0ef900161d4817306b60fbc0028007041100161ad817307de001212ac3a906aa09523fdc27509d500160028346838f071c111477d84720a623bcc02506950ed61a580a7163d07be0f78b1e863f0ed418f476385aa020c0b7464d86aa0d7c4d14135885a04d2315c50b162d179606e839c817b02f42f24043808603ea025c04b01f517b6023862a84132da40028009068d07f60fe8a99156a07ec4cc41fd8412080c0fe895c84132a14104896a8463103c29440a1814208c2103c5ed040e19343b185ed040e19344ad42078bda081c10481fd12d11d8e10089588b170d7c2c5476180262f32164c07900ee01d416282c90a821414212470588622eba1b1c4e1163507a6258836303d11936101820b04122a0a0a6c14d032d184e03b80750a5f0b2c16244c589ba1932152c02500460a9224ec4dd090911ee12c825b093a2e7a21fc4c50ec10c5616a831486ef0ddc21f841e881322641af88f6858f13e429d82c70cfd0e36204850908f60e343b8447b8c2611ec1ef850b0a1214bc43381d70a1614241ca88668a5f1024203886088f7142c2848847108214bc58a440988f606a438287630c2610243fd46f197120a9a204c47b03521c143b1840901e61bc23b1c5090ee21df42048762871b0e343bc478b8f16075439048218f0a075438d4803809a2f3a3a1c1d703a61d0a3fdc5170c3a16f429782a68f9f165c07985a90d891eae285850909b514be285884103ae1dc223dc47b0a5d06fe285803f03ca06fc0f0853b0a6e00ec5d882568bfb17742fe452f8a12040223dc3f70a7214bc2334395992611ea18ac6710729031e0bd8314805f031c01747058a121df4284884701e61c12315c50b0c55184e28585090996130c4334417956a28d41578adc841f2de4107438185b620942d882670596158c309843c863f0c7c20b838083b3076458a479b981a0f4a3b0c1d71629121e26f84868c1b0ef430642c383160b0a2f6c7610bda25923b0c76103fe07ec54a47619516081455647318a7a14fc0b5401b804a007c00d8013059e202a246c4dd09191c7e27583bd0ab11c6638c8a99159207e455a47198e32081c0fe8aa68e332a3c1008a848dc3132c370470b83a607543c546e1898612e444040df81be040a363c51309b5175e037806d1375084e0128023042516162eb85848d8b032c59146c18dc207b4385427788d2133c24341c1838209dc5b144218852110421046b984fe07d235ac43f08bd1406298846086431404210842506420982248c49509222b9a0b1c17f027d00b60b1802c8d6305f41f683148d530ec4634430f875a0c3c1a342f585f62f7c17a40a98152304a1b6c1d706d91a9627f84fd0276300c1678bec8d2303cc15446838786107a339c4070ccd15466198514803300c400c443d8ac615420d6c08d0359086e2b4821a868b138421e40c181820d120c2c0d103090bfe05f82fe872f157c1cb44b389be12ca082c05502090e760298b66800b014c002439b873a14f41cd405182e60c52017c369005e0142338c293052202e22cec5610852167231bc2db060e0a4c23243978a1a155414083968c3f14442748556809f013c2b0861f0c6e118a323c327167a17d431284bc809f158430f8637009e1f44207845e809f013c31b81610ac206d43cb82d70c3e064422f83f717e118de22087be809f14343e881b50f2e14443e784f30c3e06442b084b70a2e189c2e98b870e4a013c5f98790809f137c27087cb0f46013c19587ae8c3f10a43df46138606183613a8c268b9f0b7c16e80b88b73158416e855704ea2dc22cec44108c5154616586b48a8b064c22a44818106120227bc07500f21092278c33d073112fe16981af174512ce23681db090d0b1e03a8077058d11be29a816e88b32afc4e88a8c8627) (ReplayFast.packedGroup 6 0x66460a41eb8fee17ec3ff82d503d6142c26f870483d71fc43fb84cb10021fd41fe81ea8bf7132c2008515079a1fc4270808d0af21fd22e6c5fb0ee210043b94575888215d2246c4dd0b9a12320ccc1990219190634987288c471a4c3a4461190ae180e0eb82a6833b1dbc0ce81e4893b0be4189822083ab075c0ea871688ab11543874247989a091a0a5c2d102950fae00f83ea85c711ac17140ab804602aa235c46b093915be036856e8463159411844bd899e12f2114c28304510fae00983ea87af1b4c1eb45fd89961f2c0ec872488ab132c37e81eb0dfd0fb6216847907da06440438455086e091a29ac5310a6a094a02dc05b080e10043d345fb880e180a2c7c6110b1d0fa607983e884e3062c13841e983d20d741b3899e88c7142c26e8462866f084c19b4117822e047418245f981661a7a2e7c2d5057115566338bbf0aa91276198849c862311a463a83110959162e2188569168915ce21482b88667101c199455d8b16157420085728b17101c1fe84bb10bd15ce25d88508abb12ec421454b8852150a2a2c2d318d5011e023816e84af094c02282568a5f06cc14044e989d2139c05c451b81e20aa408644c9885e119a0b5c08d086605aa262c71f0aad016628880590a0d12de0528b20834306ac0d08b27000204ec29742f78ac60bdc1d64445888a13ac2ad44898ab21b3c2ab4439854e0aa4205c1cd01e2305432f876e83cb0b540f2429b853609cc13a855c85470a94180429d85b6158c34d854b0aad09c6138814105461a72122c441053900060008244865b000419643ad80020eb21c0c00107010516000814487d700042fe405980020162140c00105010c56000831487b700045fc43d78002202a1e9c0010ce10d2600085ce86270004189431780021afa175c0010db50b8e00084c4858300045cf42ab8002306213dc001062d02e600080b8804f0004013425f97a2108a12cc4e11665093e0da859c847710a417141eb84be0f4a0f2c4e1011a09620b8c001028a0b7c2c58671099100e64068039103605c42d88441103e0fe440d803902e216c4220881f086e209413381eb101a08ec3f587d303ca13ac26782d9039e04340808123023a11e437b41e5903600e42d88441103e10dc133880d04761fac3e9827b021a040437b82cf02760b120b8c1eb101a08ec3f580390abe206c3e982d7021a079440f81710dee0b3c21682b9002d079640d844103c907ae086882303d600e40e782d9101a206c3e98123023a11e434b82aa83d708ec3f58039096207ac14782ea83cb00e440d8429081e07920c6c2cf1905040607983da807320a4047823b103600e42208411081500e640d880d0bf20634288848f105220540808161103e104447e8439049e2cbc47a803901e20faa01cc473115e217430e85ef07c200e418583490bbe0f341eb424f8fa6093c37b860702190636414880d04761fac40d87d3104e146c25b86250aa21814078818d086e110440f854508aa1bdc0c88478831b20a441384b70a36188c2b98101031a104426c8900831b08ec3f5881b0fa6158421481610ab613f427f84e5083e12240c682c10e6517e641487d31046045428a85510c3a03c412f810d100a1904079873305fa1bda205c2b511c90fb61678c0687d70434414881f102a100462242e388820792080c23b056a102c16b881b02020fdc4148c430ba60bb40c8859d08210406472881b05c6110408042e391ca1f4c171881b11ce20541f683eb1162238c0738c61165e109a205c23b0fd5061e220818687b70f8c5ac8544847708ec1ed844110350f6e40d800107b608ec2248447086e1f4c16d86130596158c40f85f91052102c2df85150322187418385bd0ce21ccc349810c8bf300042fc87d287b700043e983db0a220cb426582b310510f6e3e983db000217e616d86130bf10f6e41484b7104d08ee3e982db0ac621041ed85fb053a08ea2fdc5b1103a12dc40c43db8fa60b6c2d8823b053a086c4048811103a1bcc1fe855101e61d9211dc7d305b6158c2d8855b108230942fd80e7059608ec0fb8101082223f447688cf11ea22d41f882af0f310a7634d84fd08521a0a123c001048e300c10b83da833b036414e419981e21aaa04bc19d012e0662333c4010ccd1dbe16a808d09c2096a2a3c5610a8d052e0d5814a865b0b2c16d86d30659162e2e7814482b7056c2c589aa874700dc219853f07451d0e3a188208ecf045447444c393be054453943b5876a004c3b34115898604523b3cb63016e0d2a113c227138917ae5828355161115be0358071137d0b0616682c087af15bc1974081874e0e1c1eb85eb01010f6e1ed876680f306a421880788ecf0f6401341e58ac2117a024c0490096122a022c04503c9091603b82448e9f0b6c36ec2cb058105f60bb817d143d01560298055144d18363be8b1e875b155c3068558861f0eb45d0830e8d6b158c16d853284232de410841438316050a0e2c5410a6a071206fc0df0b511aa63a786dd01e61e3a06fc59701bd054e07983e502a513e605f808088eb28d45108475145d12be5b9810c82e3064c07984ae829b13fc27c8505038d04fe09f8424819705c40a64005819600122c5c35d0b1515de21486b481570084055448185a6120200ec473003911960598464875b0eb42bb41ef81ae07ba1bbc42906ed19361f586a88c67)))) (q (q (q (ReplayFast.packedGroup 6 0xcc62d8447069201d45f2403398420bcc112814909a6191c33f805514e623a454c8ab515e628d41e9846704d605cc1d2823f04962b0c4ef806f006602fc5ca40f9899601ec216811705b60b7404982d30ac630c407c851118b6111c1a484810296020c29b80ef080903e608b86470a26022c26984cb00f60b4c0498c31085a03e41a484470ae213f420f831909a61c641038141824a0d9a07cc2db05a6158c0d580830ec60c241288279023a046407c80250676122a08bc4cb00f6158c28d811709ca0a0c22e41178116132c2b1807b0a36024c1488117021a10fc43741178ac6155c27e855b085a112422384f70629024e265807b03d6050419585630a3609d414c80d30126005c3f1409385a6024c08b84be828307ac04584cb00f609142a9821b028109162b184e308ce0b1c27982d30a36051413a829901a60bdc222854501e20434622843f0b1d07ae04584cb00f607ac271824506570b6c3f1424585a6158c28d85570bd22e6c27987050a9107ae04584cb00f6158c271846709e6061c0a0c01703d610fc0a041eb802e1f9a0a0c5170eb21d5c31b876b0656317a03dc1eb048a10fc3ae814100f50916045807b0a820ff40a0c51505060504272845c82830b6c30985630a8e156c21a844307a501ee1228141087e01ec346871a82830f5c0a0824500f61c521ebc43f048b022c12283d71872127c30e85bd0a650f5e3b683cd0f09091604587e702830b2c16d8245083614542f481410042004401186ad07ad145616d82cb0ac614522a0c75b048a1dfa1fec6e90fb61f7c1fe8520846f0a2c11b45338e6e1c7434886d48a37069c2994487854a18ba233c2d3190502060618080808f03e4023404981c6012211ec4d9090d022e11e84df0a36022c233850b0b161a1c4364467847a137c28d850b085a2ccc045423d821a30f4394851b002e022c285858b035e10c42b482d305b61ad42338117097e08f4069874f053213fc2dc452181e6154228dc01d03d6146c42682450fb9146e08684cb0a2e18742de8691003a07ac2b4850b0d261b5c16884df0a961c2228ac1b5060d127e28b861d0b7a1a4a246c54104b510765eb80d50255088620e822086cf0cd426b83670071122e0f48038878705e41e1447791a623840ff889a88db0cc424644638ac60b7430f4445885211042b0859d0246117a094c107025110e628b861d0fc218243ec860b0fa910d62b180b3016a0b7c222431d863a156a205c39709d50f861f08038834b0f3c1e486fa805707c40d2802a83cf16340f38556880f0b942624135889204d21b7c3fb0e0107160e2835086cf0d9c1b7836506b62c021b3c5eb06ce0d7457f4405838e09421f0c4d104650dc619a82ea83d30dc41b781e886e307a41b2837113490e6e011833883d307a41b3836913650d660cc803886672b841c589de85d7056c01c41e9960a0dcc4d14131873610d205ec1310179056e0f4815a846708cc175419983320d62175c99906be2b9a0eccbbd184a18c20cccc990a4105a65748ab709262bca0aac139004d007600e808b0dca04343d784050f6d022e00e804f003a1edc00e87c50802132c28a808b0f4605540b480170f2105a626e808d02d1055600e87c50802132c28a86270ba6022c0aa87a282d315e43d74155803a1e5c08685fd188a102c263408b803a0f343e240798a16137c16a8704805709fc2ab401d821a132c37881d3021a132c03c86ab003a1b5c0798738803b043403c808b003a132c01585170c3a16f432085610b6900ae03c810d0996145c30e85bd0c82022c08684cb0d5603c421881a9059e11e40b4802b1065022e0aa8079011604320aac079021a132c28b861d0b7a005c3498154803b132c28b861d0b7a01e4086801d03321c3c34888568333132c28b861d0b7a076436b86910e71007604584cb0a2e18742de801d0c4505563a386d70c0e1ce2045c4cb0a2e18742de864080f707640864079866601e4265810d08721aac03d84af059a118a03dc4cb0332145c31385d30c3a167c08686f1039a1aac199843909c20f84079885316ae127c16b82830fba0b3412d807b011605540978c6d05d6140c198883a87c301e437582cd00f20ccc08684390dfe1c3420384cb0a2e18742f786f1039a138428983e10646122c281846d08d21c441d082b508ab07b44654439821a01e426585170d5618742de843901e6184221cc70f07db132c28b861d0b7a180c086433380f20ccc1f684390996145c30e85bd021a1a4415484af109a0b342b08572887301e419983ed09be142c26585170c3a16f408682a90e1212bc2b0860087db132c28b861d0b7a0434154860907da1a4430843ed8996115438786ff07be11da1dfc03b04b50cce03c81eb821a132c28b861d0b7a07ac37e8691105907ae26585170c3a16f408681eb0d220f3442941eb879a1c320ccc0790dde04342658b7d0d5501e626581990a2e187431385bd0ba601e421c810c80f30ccc0f584cb0a2e18742de851b00f21f5c09d8832866707ac26585170c3a16f428d80790057132c28b861d0bde023c2fd802b0fb907ae26585170c3a16f428d86250c0a07ac1df88390d460ccc1f68832877f07ac26585170c3a17bc32d8861077e207a32dc4cb0a2e18742f784070bf70f84193803887db0fb43eb41eb8cb6214a0ccc4cb0fee17ec3ff81a903d6) (ReplayFast.packedGroup 6 0x157c09d8083010e0b54216813d031a091c1218447058a0b8405c413b811a01b4038837f117104d62af815f05aa1424072c2150a85015607282d500a90396336840f00aa1594035806f059e195c33b86750cf20fec072850f015614a433e84b1065208d2072c2cf0cea19e4036806b0d9a07141a189eb02ba2982000c00101fa1b4202ac21501c9000600086bd00d20acc1c0867a800308dc0ab86810ac60b2c16d84190d6e08ec329813b0d4a300c09a82c50aae000402a8584847719bc036806b0d5e03cc2e38bee82af055c1e7866882cf01ac0b34157842a1434284856308ce055c159832d0c79055e036806b04760f940ab423b81e60f3c347423780da01ac364810d046e193c42980f317de1acc34a85a10be206a211bc5090ac60b4c119c215190508862158258835f005c0d7843c84332c2c1c389f08037006c00b421185ee2f4a022c1bd008906ce168830304721b720d4c3fb07c504fe1be813e8347191c0f18302833309ec1d6419796c62d9430f418783da1e820c1c2d50a7a12a20bfc6190551058e07982b082c310c42e7415b85fa005a0acc175032d01d603b807482a70624163414384e2050a02ac1af00a9052e2678390828305643e3412f852e2b5a050c50b1511017614581d304221a4a027cc3b009e18cc2ba84410ac22104297859c809f1674050812f028211042d885610ab6058427e842102fe10a420f805d01ce117c37084d1009e048c20b4141825e11040b084fd0ac2156c214841f076e0294275412f8366028461d84410ac210a409782810776117c207844502420f82097c183014204bc13e82e1030e13f421084290882107c19e86310142093c0d481630282047c00e888509a205a20a0c03909a20a440ad412f885211040c384fd083e0cf43188c3b0ac202e40a08577024200e4268814a8143093c22085610852028406c815305720b34610855b04ea036412784410ac210a40d481a317d204ba0a9cbc9063904be211841f04be13f42ac829b056e0ae2050c50b0322093c22085610852066411d8423083e04bc0bf84fd0a0a0f642ac883f0aaa04ec15b854b04a2007420781230242054c0e4847f074202820ccc24f088210a41108631067a08620a9c199101e1da40a986f88433158410c4221876e13ac12784410ac210a41cb833d04330ad422f81210072136411941e5899622120eec563190d076e18a82768157133c05541d587e205320e3c2df0ea9017e02f8743032607520d6c4dd0a16016400b858b0039067e2348485173a12f20cec4df08c209dc25e804d172501ce217807282d3232c248816883370af413c40c386d200e203fc6b10b321932004c3410b02164406183df1732002403f419781922e9a06fc0dd049900be017857b05b9032e06f80ca8273169409c41038bba164c1a38009020505b6241821c80ff0e2c03f416b8b9216b40cb415581d2041a0a6c15116be014209cc287033504de241880281ef157c2868631178e155a070c5090abe186a057c52715ad02ae287852880eb0c5c0a640598a160d8c0558c1505aa05ac070805903ca07740ed849c80b301640558c1505aa05ac0708075011a142c057830906620de40d6862f057e159c07640af8156305416a816b01c201d411b876f01ee02bc1ed883b0662009c10b813681ef1dbc13782d5015605ac02c850b027608840e340598156305416a816b01c201d428584fd09fe13ec1a280f705c6147402c41379702051a07bc0ab182a0b540b580e100ea0c24235851d09f60d1427f84fd0a16016602c84d8815708dc046843305aa137c0cf80af05f2312410c833101ee05b40ce81db061204dc09c80ab0b5e02dc5bf8c5481ef137c17c83310866086407b823706120672055c0ab06f2055211bc4330a1609620b3c69303a617040b38236869318d401c42df85be1b9a040cc1f15d602044ef433b89b61d9a0b8c1710e410ce619c870b0e950ce60eb878a8657144c236808a83d70b4c285856303d50c662b2852c848b143c122431588d2133c28784ad0c2a02dc13f834b0945083e25c828b03da083c349431392b62a441b08a92861307740ed802685ef0e2c1aa85810bb217841858255065e123c2f941d583aa1d7c0e9872e843f005c10f42f390e607b43e042a385460d2a128c50b04a10b7e07987b085bb0e9c1c2860e858f0aec0764293816e2e5a148c011073509ae317837a84a31374588424b8c8e1ae41334245899e14aa11fc40b0c6106960d286f4843714242af836283d710cc2db41ab86260e7a0d0c71301e621620b8c73b01e61b620a5c33502b504b620e812c8037085c00d4141885e13dc1bb80b8822f010419c40f98236048460a40ab8b76051a049c3b90776156a03dc44709ce316a039c033003901561de81a08067132c03d8093022e0b6c01980550526308405584e700e502ae045811700aa0bcc0554055822e00cc2a782db0126022c265807b05a6158c61880f909ce0d240b881ab010601542a2825102320704363820681f3045c019808b099601ec28984d305ba13ac1dd81a705a6158c184814106e101ce16d82df05a60d2403a80730e6211ea055c4cb0a26134c4754033822e022c265803305b610e202ac2d303561204041853d0e6205bc07084028067045c16d82df0126022c265807b05a6158c289842d0156041c07c82931842)) (q (ReplayFast.packedGroup 6 0x2db45eb803d15322b84507800915e2004457383b1001616042d4807115de04440908a3502fa29cc26180dd07e202fc00c82ff032a2da4564822505ce097414a407186160f7c1ab807f081a28d40858a72802300245788b1f007a2f5c01d801115c2283c57789df00e2042c51a86b10b2a179c5978aeb07120c341d74071941e2bbc4ef8a7302ee113c199800c80232c7c01e8a0f17ae005401d8121098601c41a5400980762f5c58f8011002a00f40048a0f15c2277c0a484c3029e04840858a5d15de28d40db8aeb07122edc573835707de0c3a004cb1f002a0224004834b15cd02261dc800915cd002e2f085970c9a2bbc08880df146900260008bd715c20c2c02b8b1f007a283c5b68a99005200ec4ef838b06820d542c080090bb22bbc197811108ea074406e800a80e30e9457089df07662bac199830d068215f42ea837480b700ec08d89df183e03fc507403389e6016c110804f0a2200cc0e680710b9a1574378407189e6016c1108033039a131c086405b89e6158c044850d00b6023c041803300e2144426584d3012a013c3a18099879e00e204ac001153a2a8c0918113023a04941838a67144628044b2828303c605d406e80c508ba2a2c13683ab071d020e0e684cb01050226288850d110a1f44086820f0e9901c621585b680b701c4036804f0ac614440d188cb060a0c0c06c850d09e613fc27e805b0142150c14c8b9b04de1b740d384dd11960224019888503da0262044cb5d07ba04fa02dc04f0ac6143428884ff085610b40448095013200cc02d81b30a3218742f786a90fca0f343cf8c130f3902660a083cd0f49025606c84ff053209bc36e879081131434288808903da0792044c42b0a1a14440f6888500660734041c6f1021901c603885630a22068c182850d09a61b8420b810b0302041c0dd81fc80e3158c18281a700da013c2b185110346232c182850d00e205043e687550f72075c0414071809e14441f680710f6a1f243a986e3080212ec29087ac80db158c18281b50ac614440d188cb06060a0c286806d086e156c27282f300f7132c22e407190ee07b43e1406f890604c2036c5110a1a158c0d188cb00f60504182819100da01bc03881ed0eaa1c9c0e980838eaa1ec404181a7038d020e05482ac80f7158c18281910a22068c036850d00de01c446581ed00f619cc3d4407b8ac60c140c88511034601b4286806f00e212ec46581ed021a1444429805b0a421b040d787e480e30434288850d110a01c461e874480e31004044873e80df068c0378083110901be465806f03da1ecc33987a680df11543dc406d8ac6144403883ed00f601bc036886480df0644288806f0107217c265808f0b7d01be26f85630a1a1444037407b80e2064428886670f76115443540718a1a14442b1888500da137c037c4d91196144427d848500e2024c0b4854d00dd01c6593834d00df2bc42498ae480db143428886e109a601b45788093164d01b628685110dc2134c578854d02d101ae2b1846300f602e2034c5630aae13a426c40559092176c301402d8d360a7416582c28003000461c802d00020fb402a86cb01421aec027842b02690156036800107da18742cf806b00aa198404586550cba2fbc32b81ad0c71015630e85b317e900b600e8001805a0004332805502ce1962016c05500de1954037802d00aa01a432e406f80de074c086406f821a0a34035806f041900b602a802d00d601bc31c863b00e2074c1064071805a000431f8055051218e2034c06d00d601c202ac0690b422d2402a802d0c9619ac34886a680d30154016806d00d6192c3358bef0d4d0156086800100da01ac03480550d0a01c65f780f307c901560348055042a1b442af8509000201b40388beb032616842d18b490ba20a9c34882ef05da073414182d70b6219dc1668bf304b61054209818514890156027806900da01ac04185c30b460152041c04f0d22214a034c02d009e193c368855f0c7a142410a8bf3085619141e3864280ab2fbc429402d8da2000402a8083002e020c0a4809501360264034806d00de14342af80e11026039401685b10c62079c5298bb305022904228816b087500b607280e11026020c2af850d0a1201b403780ed01de099c526848700da01bc2eb8069026611241c98261005a021452080b904ea292c17486888267201c1528b2c81df01b403780e50106038407685d70aa629540c788130a1a01a4225842d01de0c8404280b904e613b452540ef863e1424283806f00da29541528845148e116c366833d092a293a076c55f0a1a079a072c0e102f216c41cb818905c90386041855f0a1a01b4038806f01c2079c52840e1810603842af850902ba057c07240e18abe1434038806b00de079c4e9408380e201ac03780830276038407680ef13a615bc2d883970806008411140ef902603b409d80830a1203bc2eb850d043616c40a9826a81df03b4070813b0ada18c2076c0e10276020c036806b00de03b40c5818f0ade26ec2b6826681db04ec0708083102e1434284856f028e03b407780210a0e112c035807100de274c05b83bd077211c409e86cc81c30384041806b00e2055c03789d3042e15bc0cd813302760fd20abc13b06fd04f64f481f1139904ee16a85090abe08ca041c2d50a12157c11980830cf504d635083cd0d85020e0348509026a) (ReplayFast.packedGroup 6 0xa4283401d8856002200ccae704062642004c03900120f3c43640098012006400e887480cf0f2401c404d865200e200cc01910e900be003832c805300a4017853b0a6e019c1df804c80cf06fc014404d805200ec014804d023204940338039005a14e429d850902de01d403d807311762284460815106de0e3203dc02f115222ac116889e80eb00e4284873b02e222b41fd873c80cf013408f802880c301445ef82fa809b142c284833a808b0d9401c40298052142c2848045009a223403384db113101362858509041607fc26d88d0808b00bc28580290a12231c03384db11bd00a6017850b0a1200a426986e103ee226446f8075005e142c29d8537037a0182014c02901120134044808b008a00a428581e100f6128403a407b8a16078403d408b8052022425284a709da240a022c02901120114026c899094213b444e40458052022402288f7094213b447c4045811201142508409007101161128029091e142c026808b11e609542ef857f17a6081445380451189022e2768028809b013403dc4ed040a2312014c089005e14ec29b88df094a236c014807b005e022446f84a511b600a445e80738a1614240394029805e142c284804d0c5601140f088d70052228c1128210811300bc277888f01030dcc01c404d809a18aa03dc1c104a501d610288c280cf00bc1018201111d018612b81e0805f01ec285850909b6018401781ef1131018601784f509e601843d584ad11320054033406180c200bc2858509184a135c47b889900762ec403a4061805e00e4285850900c2135c370889901ae2f6458f88f1002a0d3c47b835711fe049447440618f5600bc28584f509e61424255824900c2045444c406181ae2c7c00a83b4805f022459785390a6e00bc040822e805f1eac0448b2f00c200e42858509066a07a4208844d022a23ec01788f0811300e4285850901060dcc26d88f681070d7c01c40818bda0e6203dc50b0a12045203ac0390a72142c29b889906aa23c419a829107d601040d54073805a0ce2037c6210b962d52036c06b00720ca408683cf0982058c386406b8132214a001c125000501a60278874800f00b4003804f015900b600c801c800f00b4003801c805b0434286887f005a143401980690d4a21d2034c50d0fd100ce43481a10c9100b62868858800b1164002822713a90066034806b000e02840418072800f001c01987e2800f01a42b1806b01420b44112803305b6132c047800709fe13ec288801900da1d3c1788093078600b411c824103ba146c08f812300de27c410c80bd136500b6289823c800f01a403582db0ac60b44019869b09120a7401685f9166a32140c58503058a020403a8007065501ae01987e300d201ec0f5806a80f7022c034406b80d6158c16d85570d36142c16580330286106a035c511006604343a087bf041e21c2034c3ed10de00ce03483ed0fce0b6c2b182cb0066155c272806b03ba0a0c03d406b80d20b2c16d82c900661a6c22480890a2606c4091806b0dc213540478900811300cc0a24069809e144c20880950ac6142c04484670a26025c16582db0592317401985590892105403481b10b09025e258808f0fba12bc2a84095811e132c480408989ba022a02ec17504c605642d5805c81030d1404540498a160122000c0010bc901fe0008b6080fb0004082407180020e72032c0010ad50176000809c80b700042c34055848a14c413b403d8312062c2d84009801200f4437400981fa157c286840f046202ac0ec824b00aa216c02d800900ca00e4328873f0f0212c40e9805d00c227bc241831280cb03f402d80090abe103c05580390f7a0d0c038812e80b7143411884b10abe103c0558319007201943c987bd051e0d0c02d807187f61ea2032c039081e157c055824b00ca1fe40f6834315760fec3f940658abe058420780ab049600e4032834303da0a3c55440558072157c20780ab03b2143407e82970526058404f81990992015441e882f0eee1c0c34880f3064e178a02ac55f0a1a066420784c9007201541fd83c910550156286823109620c64207824b007201941a18abb00720d0c0f687510f521b7c07981a9143217dc08c85c500aa07ec156406580721e04383884b0d2203cc25a405b815e2b6202ac9a70a4e26aa01ec10d00721304239805503ae0ca41ca401989fe1d3c232851105b6158c275855b05861522004c28b051e1caa002c459045208ac54740038076277c00480bb01ae0354564800500ca00f408d8109003200045398a3502e6014c577845313be2cbc57583a7070e000c2d38589050e115a001c5e70afe0dd400184f8807b0024032800501aa29cc06b80bb0076277c507803d09860bfc2c185ab00b628d40958855089a073c208405b93be283c17f85830b56044457784530d8a05dc5788bb9165e2b841b28080800b2b9c00483a901aa29cc06b8ac9017600ec032805b15de114c1ad8071021228d41f7800502e6040c09c407194e6114c56489df141e00f426182ff0b0616ac147809680b7000400480650752015c06a8a7301ae2b2405d803b13be044408d8a35141e05cc0058af1007a016c17f82e90afa2b742c3855304ca2bca01ecac913be0066112822d18a22e2c54c4011800205cc06e805116d216542cb857f0b5201f41428194801705cc22881d48013000401d89df163e))) (q (q (ReplayFast.packedGroup 6 0xfa200dc14302d211a409885310092283a001c00d001e02a408180f1003605a4234813101fa14c4242800301da058c093401b81e2003400988cb0132043442980f30d81003e007801789aa020a009c00d03ea07cc052816300260f2a007c1470286003408f84b1021a003c008c09910f1003e03581d7009a0e52006c14d020500065b6800f16ba0f7401f8001004d002e10480e28003028c02180cf00222ea405081770002002c44f800d01be114c05e89b7021a214c0b987cf00a1004604d80428003002c01080d1008600b40128013003e0c5c0508001001a114c05e80df008a04240678011022e072424183db02620e0c020812d039605242da801713ea28940a886c0802f05cc06580610252054c4fc4011947228540b98076801700040068043019e035c05d81b9002e034c04d800b01ca28f44f58a1900a600d41c580dd05f6019407a400b9476279c57f8ad100a605cc1d48a1701ba00c40a8800b00222c0c01c855300fe09945834017800200340108043005a0094009801f062e028408480cf01ae029c05281170392120c1ed8131070601040e584eb042e005c07d801b14122b344ec8a2d02a20bec0a9859b14b1006e00d89c903f2273a00dc01b09da2a9200dc22d01320332006c1090086035c0688025001a29fc53780e514f6045c241804114ca07e4535400d804a011406f8a7914da045c2418a63008207e4534400181a2010c08480d70002003402280df14f20104062400d8212010c06780d701a202ec0128a7f14de28744e1805701ca0ea4131817b14f6016c08b81c9090615f41c180c114c9000602180d7019e0084068802d0026028416b801b01f60424006805d01ca02ec08c80410001017651e89eb14322b5c029815105d201741e28140801b011406f845302ea0b5c0108013017a0434429801b01f6003403e80710082285203ec85302ea01f2016c1090086033c06b80d10176029401280a10206026c07b8091109e043c0b5802d02ea000402280df08a602f4086885300fb00340388a0714060ba4157811280e305d403b80f3018e275c5c18158801b28e44db89f503920e0c0064001800227dc4dc8a3d01b628b2000c05300022aac50289cf01aa2aea000c17504d20abc03889eb14320bd4070800080e30abc134817501ca0ea408c807d000204dc4f981f9141100b6062802d14de27ec50e8a6b0752098c0bd80dd055e01c2062c04501be29e45368a69026e07e453140bd817a0314429416b8086042401280a501ee02440a38007014604cc0698117026205aa094c129031e064453a80df14ed0646030800d08a628da0c7ca1301be2842094c9e101be278a08cca1715fe2b4453d89e701b7015c06ac3a902a20172069c0d315f2039457b40d3808a037c57a409b8232040a042c0990349010e04d80d509aa029c01280d506a60d240e480d301a2028c01080db010a010c09440d38136063c053802501aa0d4c06983490ec2120c23f812f059a198a04dc48b0392064425980130042063c06880a309ba026c07d812883231d84245418f8146029409980d5000e051c262408580b2021409780da81ab029c012834b021204c40c740d181aa0424068813102ee063e3b0834882ef029c3bc40d181aa029c01283530692042426a847f0392051c00380d1014e028c052801d073e05dc0b5831f0d3100ce26e84d4805f00bc1ea402d806600b202fc02f00bd01a6034802c831b067401640cd805e033201ec03d0059062e150802c80ab0154016418983b600b20a5c14b0059013e027802c81ef00bc07b802c830b00bc5d94181805e0a4a0bec21b005905de11f802c82e300bc5c0416b805e101a0b4c2450059059e0ec802c82c700bc25b4161805e20fa0afc82500590576318802c82b7128c01641578b6200b20a9c02f182d053e133802c829b103c01641498a4a00b20a3c55f0059051628f802c8287143c0164141805e1bb209fc02f100104f60178796827700bc3f64139805e1fba09ac02f0ff904ce01782e48263133c016412f805e0a5a095c5270059047e295802c822b00bc3964113805e1e52085c5230059042616c802c820b092c016408785aa022c0b78075010e0a7a020c02d17ae0294020860d03ea133c3b041038c5200b2044c02d0a3e11f404440ff814201aa017c02d05660264050802f0fc9020e0e7802c8103020c4c8808301022b9a07ec02d0a1e133c12283110a0103be0fa81f301662ea2076c02d0c2a2d8c02a87608033232c041801881c7095c0de853481932cbc1cc408381c6020c4cc40c381ca030c4c8409b859e026c00b4065819201942be4039867e00e2072c3550071038e1ae803881c30f0401c40df86b600e206cc36b007103261928038818b0ffc01c4009884a002205fc427001102b6216800880ef02fc0a6406980ee02b2027c527033d00ce538852714fd00b6016810d009e01a443f803310b101a60168068809f00b43f48009005a013c434887f018a056c34540c5805a0434027887f01e2192442c405d8192017205ec3fb007102e623c8008815f11f403940ad81720aac41840ab8a7a1232054c4cd007102860278008805300a419b409f80520a8a04ec0290931026e0148704812f00a430d409580520fca049c0290601023e0148212811700a41b140898052038a03dc029038501d6014854280e7) (ReplayFast.packedGroup 5 0xfe45554001801e0a3446e88bf0c5a236406c80011121000e07f8003003a042400c800706460034003804d0013028400840078012001c0098015000e000c00e8109003213840054015815207840848017014229f402f8a9e8027001c001801d02120064006c4dd001703240054007800600740848019028e001c04a812f001a13742358189020a02a423b400d828e000c00e8007012a04bc0848019100600340828206801b200c3b08147000600740038095025e042400c8207028e065a004c109002e004c05c8007814202643f240038212005c00c8013028e001c004800b066a072400680ad0172173c00d808f005204bc5e280470a7e000c0158206801b042400c800b0646028408483f7021a03fc1f480848013042400b801307ee001c0b3800d013e2e741a580930172009400a8009004210dc011814b031a077a004c109002e004c0038167001a027c05c834b06362cbc1fb80bf001210dc29e8003004703fc050810d00da04fc387810110f100860ab8147000e0aec01e8160803f0264033813a803702dc05a813302bd000e02780028033049400140178246000a009c11d0005003e0958002801b139c1dc815c8017000c1a4812b05d500160c087fa80070034001800f0026002c04184d5000a05b41ac40138106000c073800d0026018c08380b5002e0d64597834b063602fa00bc0030026041c0068171001e04dc10e4013801a003c07e800301d203ac148809d06b1003e0068003001e050c041849b094a004c63080b301da0d62009c07b00e602cc0aa400f81de000a006c0030222040a005c34f06a2008c05a8106800b040c00181710302041c630835101d202041ac8145015d000e04c800500060034005816908d204c400780fd0a62121405b827f173a056a005c10310a604341fb80170016019c0098834801710cc08182d501f213840468075045e042c00c81c10015005e09781e10e8600bc5474013809a02c4301400f80aa185407e4005801a00140078105119500160018433000a020c00b810502fa00cc097821d090613c41ac400582060034001811b024200ec2378165000a02940fa88cb001e025c01b81850a7e31240bc8156801f019c04c8187106d001601d8165007a2f5c5b6803b08de0594007801b016e0e8c00282d5015605ba002c21f00ce0014009401b874602b40b782d500ce004c03480048027026439a400f830204bc1608183010d000e081800d001e02a4001801b0026046c30b834f0152006c08183f70132030c1ac810d10a60f4402581cd004202240f981fc8027003c00680a90006006c08183f70026232c04c810d10a61b040b38a0b01ca)) (q (ReplayFast.packedGroup 3 0x60508147001a002c0028001000e022c09c83cd026900360028001000e016403c801e800f001c050800309620014086800d01320502003c13d000b004400986e50142123c0088013020a000c00781ed091e0a3c03782d7029e1c3407f8005000d004e000801300b201e403380991071004e005848f020a1f2c0f6848f051e01bc46482d7000a053a008c10d01fe03cc15480ff01e6170c2fa83e3008a0f9a006c0ff01e607b4348817f0b820b5c2ff814f09ca125a000c10d001a083c0868003025e074c000813c801b028400680990e4500362478105014204bc0068099022900360f6828f1191002e1b6810c800f) (ReplayFast.packedGroup 0 0xa1000a02640008003026221ea002c003001e043400481d70315)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17238 : (runProg 6 (evenMask 217) (s17238,get4 s17238 0) p17238).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2934 := (m.upC 56 0 [57, 60] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 10] [60] 0 0 (by decide))
  have Z5975 := (m.poolC false [3, 17] [60] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 23] [60] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 34] [60] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 51] [60] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6195 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6219 := (m.poolC false [10, 43] [60] 0 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6407 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6435 := (m.poolC false [18, 43] [60] 0 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6443 := (m.poolC false [18, 51] [60] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6503 := (m.poolC false [23, 33] [60] 0 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6519 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6543 := (m.poolC false [27, 34] [60] 0 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6559 := (m.poolC false [27, 46] [60] 0 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6587 := (m.poolC false [30, 43] [60] 0 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6691 := (m.poolC false [43, 46] [60] 0 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  intro h20 h28 h30 h40 h46 h54 h56 h61 h64 h76 h84 h90 h91 h100 h106 h107 h117 h120 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u104 := (R u40 Z2030 40)
  have u57 := Z2931
  have u121 := Z2932
  have u58 := (R u61 (R u57 Z2934 57) 61)
  have u59 := (R u61 (R u57 Z2938 57) 61)
  have u49 := (R u61 (R u57 Z2942 57) 61)
  have u41 := (R u61 (R u57 Z2943 57) 61)
  have u25 := (R u61 (R u57 Z2944 57) 61)
  have u125 := (R u61 Z3124 61)
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u53 := (R u62 (R u61 (R u57 Z3129 57) 61) 62)
  have u45 := (R u62 (R u61 (R u57 Z3130 57) 61) 62)
  have u29 := (R u62 (R u61 (R u57 Z3131 57) 61) 62)
  have good : Claims4 f s17238 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z5639 u53 53) u117 117),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u20 Z977 20),Z7093,(R u20 Z977 20),(R u20 Z977 20)⟩,Z2248,Z3759⟩,⟨⟨Z270,Z5855,Z270,Z270⟩,⟨(R u71 Z1175 71),Z7472,(R u71 Z1175 71),(R u71 Z1175 71)⟩,Z2599,(R Z4415 u29 29)⟩,⟨⟨(R Z514 u12 12),(R u61 Z6695 61),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1652,Z7801,Z1652,Z1652⟩,(R u121 Z2961 121),(R Z5019 u106 106)⟩,⟨⟨(R u71 Z736 71),(R Z6829 u28 28),(R u71 Z736 71),(R u71 Z736 71)⟩,(R Z1923 u117 117),Z3375,(R (R Z5392 u45 45) u90 90)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z5691 u100 100),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1074 u117 117),(R Z7205 u28 28),(R Z1074 u117 117),(R Z1074 u117 117)⟩,(R Z2344 u125 125),Z3861⟩,⟨⟨(R u71 Z319 71),Z6046,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u121 Z1279 121),Z7548,(R u121 Z1279 121),(R u121 Z1279 121)⟩,Z2646,(R (R Z4539 u53 53) u117 117)⟩,⟨⟨(R u76 Z590 76),Z6737,(R u76 Z590 76),(R u76 Z590 76)⟩,(R u65 Z1704 65),Z3107,(R Z5206 u90 90)⟩,⟨⟨Z787,Z6857,Z787,Z787⟩,Z1975,Z3454,(R Z5457 u91 91)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5755 u106 106) u107 107),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1108,Z7295,Z1108,Z1108⟩,(R u127 Z2430 127),(R Z4074 u100 100)⟩,⟨⟨(R u7 Z337 7),Z6386,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1495 u125 125),Z7636,(R Z1495 u125 125),(R Z1495 u125 125)⟩,(R u56 Z2678 56),Z4654⟩,⟨⟨Z647,Z6766,Z647,Z647⟩,Z1770,(R u126 Z3209 126),(R (R (R Z5288 u45 45) u53 53) u117 117)⟩,⟨⟨(R u65 Z849 65),Z6939,(R u65 Z849 65),(R u65 Z849 65)⟩,(R u40 Z2031 40),Z3568,(R (R Z5486 u45 45) u91 91)⟩⟩,⟨⟨⟨Z141,(R (R (R Z5798 u53 53) u107 107) u117 117),Z141,Z141⟩,⟨(R u7 Z1135 7),Z7379,(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R Z2502 u104 104),Z4231⟩,⟨⟨(R u65 Z418 65),(R u61 Z6527 61),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u127 Z1594 127),(R Z7746 u28 28),(R u127 Z1594 127),(R u127 Z1594 127)⟩,(R u126 Z2818 126),(R Z4959 u91 91)⟩,⟨⟨Z692,Z6799,Z692,Z692⟩,Z1827,(R u127 (R u126 Z3293 126) 127),(R (R (R Z5348 u53 53) u90 90) u117 117)⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z7002,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,(R (R (R Z2157 u41 41) u46 46) u58 58),Z3645,(R (R Z5560 u29 29) u45 45)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z5664 u45 45) u100 100) u106 106),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u20 Z986 20),Z7124,(R u20 Z986 20),(R u20 Z986 20)⟩,Z2256,Z3776⟩,⟨⟨Z291,(R u61 Z5963 61),Z291,Z291⟩,⟨(R u20 Z1193 20),Z7497,(R u20 Z1193 20),(R u20 Z1193 20)⟩,Z2610,(R (R Z4455 u53 53) u117 117)⟩,⟨⟨(R u76 Z574 76),Z6716,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1658,Z7828,Z1658,Z1658⟩,(R u126 (R u121 Z2992 121) 126),(R (R (R Z5032 u45 45) u53 53) u117 117)⟩,⟨⟨(R u71 Z745 71),Z6835,(R u71 Z745 71),(R u71 Z745 71)⟩,Z1931,Z3384,(R (R (R Z5404 u53 53) u90 90) u117 117)⟩⟩,⟨⟨⟨Z35,(R (R (R Z5703 u53 53) u100 100) u117 117),Z35,Z35⟩,⟨Z1079,Z7231,Z1079,Z1079⟩,(R u126 Z2377 126),Z3866⟩,⟨⟨(R u71 Z325 71),Z6114,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58),Z7581,(R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58),(R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58)⟩,Z2660,(R Z4562 u106 106)⟩,⟨⟨(R u76 Z594 76),Z6741,(R u76 Z594 76),(R u76 Z594 76)⟩,Z1726,Z3118,(R (R (R Z5231 u29 29) u53 53) u117 117)⟩,⟨⟨(R u76 Z797 76),Z6866,(R u76 Z797 76),(R u76 Z797 76)⟩,(R u40 (R u7 Z1984 7) 40),Z3471,(R (R (R Z5465 u45 45) u91 91) u106 106)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5762 u45 45) u106 106),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1116,Z7325,Z1116,Z1116⟩,(R u127 Z2443 127),(R Z4086 u107 107)⟩,⟨⟨(R u7 Z342 7),(R u61 Z6407 61),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1499 u125 125),(R Z7695 u28 28),(R Z1499 u125 125),(R Z1499 u125 125)⟩,(R u56 Z2683 56),Z4667⟩,⟨⟨Z652,Z6780,Z652,Z652⟩,Z1788,(R u127 Z3244 127),(R (R Z5299 u53 53) u117 117)⟩,⟨⟨(R u65 Z856 65),Z6955,(R u65 Z856 65),(R u65 Z856 65)⟩,(R u56 (R u40 Z2042 40) 56),Z3613,(R Z5494 u91 91)⟩⟩,⟨⟨⟨Z194,(R (R (R Z5812 u53 53) u107 107) u117 117),Z194,Z194⟩,⟨(R u7 Z1146 7),Z7416,(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R u121 Z2535 121),(R (R Z4267 u90 90) u100 100)⟩,⟨⟨(R u65 Z427 65),(R Z6562 u28 28),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1614,(R Z7753 u28 28),Z1614,Z1614⟩,(R u127 Z2869 127),(R Z4973 u29 29)⟩,⟨⟨Z701,Z6807,Z701,Z701⟩,(R u40 Z1831 40),(R u126 Z3306 126),(R (R Z5361 u90 90) u100 100)⟩,⟨⟨(R u20 Z919 20),Z7016,(R u20 Z919 20),(R u20 Z919 20)⟩,(R (R Z2162 u46 46) u58 58),Z3691,(R (R (R Z5582 u29 29) u53 53) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z5672 u45 45) u100 100) u107 107),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R u20 Z996 20) u28 28),Z7138,(R (R u20 Z996 20) u28 28),(R (R u20 Z996 20) u28 28)⟩,(R (R (R Z2289 u100 100) u106 106) u107 107),Z3823⟩,⟨⟨Z295,(R u61 Z5987 61),Z295,Z295⟩,⟨Z1210,Z7515,Z1210,Z1210⟩,Z2620,(R (R Z4478 u100 100) u107 107)⟩,⟨⟨(R u76 Z581 76),(R Z6721 u28 28),(R u76 Z581 76),(R u76 Z581 76)⟩,(R u65 Z1689 65),(R u127 (R u121 Z3055 121) 127),(R (R Z5047 u53 53) u117 117)⟩,⟨⟨Z758,(R Z6841 u28 28),Z758,Z758⟩,Z1957,Z3415,(R (R (R (R Z5427 u29 29) u53 53) u91 91) u117 117)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5718 u107 107),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z7250 u28 28),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,(R u126 Z2390 126),(R Z3915 u91 91)⟩,⟨⟨(R u71 Z329 71),(R u61 (R Z6195 u28 28) 61),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R (R Z1363 u25 25) u28 28) u59 59),(R Z7590 u28 28),(R (R (R Z1363 u25 25) u28 28) u59 59),(R (R (R Z1363 u25 25) u28 28) u59 59)⟩,Z2666,(R Z4594 u107 107)⟩,⟨⟨(R Z621 u45 45),Z6746,(R Z621 u45 45),(R Z621 u45 45)⟩,Z1744,(R u126 Z3201 126),(R (R Z5243 u53 53) u117 117)⟩,⟨⟨(R u76 Z801 76),Z6878,(R u76 Z801 76),(R u76 Z801 76)⟩,(R u7 Z1995 7),Z3519,(R (R Z5471 u91 91) u106 106)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5769 u106 106),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1123,Z7337,Z1123,Z1123⟩,(R u40 Z2463 40),Z4114⟩,⟨⟨(R u71 Z362 71),Z6442,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u126 Z1541 126),Z7708,(R u126 Z1541 126),(R u126 Z1541 126)⟩,(R (R Z2713 u100 100) u120 120),(R (R Z4715 u53 53) u117 117)⟩,⟨⟨Z663,Z6786,Z663,Z663⟩,(R (R Z1816 u100 100) u107 107),(R u127 Z3256 127),(R (R (R Z5319 u45 45) u90 90) u91 91)⟩,⟨⟨(R u20 Z868 20),(R Z6972 u28 28),(R u20 Z868 20),(R u20 Z868 20)⟩,(R u40 Z2048 40),Z3618,(R (R (R Z5504 u53 53) u91 91) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R Z5828 u45 45) u53 53) u117 117),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1161 71),(R Z7446 u28 28),(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R u121 Z2548 121),(R (R Z4322 u91 91) u100 100)⟩,⟨⟨Z440,Z6622,Z440,Z440⟩,⟨Z1634,(R Z7766 u28 28),Z1634,Z1634⟩,(R (R u56 (R Z2900 u54 54) 56) u64 64),(R (R Z4993 u100 100) u107 107)⟩,⟨⟨(R u7 Z707 7),Z6811,(R u7 Z707 7),(R u7 Z707 7)⟩,(R u40 Z1836 40),Z3333,(R (R (R Z5373 u90 90) u106 106) u107 107)⟩,⟨⟨(R Z966 u84 84),Z7032,(R Z966 u84 84),(R Z966 u84 84)⟩,Z2207,Z3710,(R (R Z5604 u53 53) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5682 u45 45) u100 100),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1060,Z7154,Z1060,Z1060⟩,Z2334,Z3854⟩,⟨⟨(R u7 Z308 7),Z6022,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z7529 u28 28),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,Z2642,(R Z4494 u100 100)⟩,⟨⟨(R u76 Z586 76),Z6729,(R u76 Z586 76),(R u76 Z586 76)⟩,(R u65 Z1698 65),(R (R (R (R Z3094 u28 28) u58 58) u59 59) u64 64),(R Z5197 u90 90)⟩,⟨⟨(R Z781 u12 12),(R Z6846 u28 28),(R Z781 u12 12),(R Z781 u12 12)⟩,(R Z1971 u104 104),Z3427,(R (R (R Z5445 u91 91) u100 100) u107 107)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5734 u53 53) u117 117),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1103,Z7265,Z1103,Z1103⟩,Z2406,Z4055⟩,⟨⟨(R u71 Z333 71),(R u61 Z6271 61),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1484,Z7605,Z1484,Z1484⟩,(R u56 (R u20 Z2673 20) 56),(R Z4622 u45 45)⟩,⟨⟨Z632,Z6760,Z632,Z632⟩,(R (R Z1762 u100 100) u106 106),(R u126 Z3205 126),(R (R (R Z5273 u53 53) u106 106) u117 117)⟩,⟨⟨Z811,Z6913,Z811,Z811⟩,(R u71 Z2021 71),Z3534,(R (R Z5479 u91 91) u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R (R Z5784 u53 53) u106 106) u117 117),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1127,Z7349,Z1127,Z1127⟩,Z2484,Z4203⟩,⟨⟨(R u71 Z368 71),(R u61 Z6503 61),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1558,Z7716,Z1558,Z1558⟩,(R (R (R Z2717 u84 84) u100 100) u120 120),Z4935⟩,⟨⟨Z680,Z6793,Z680,Z680⟩,Z1822,(R u127 (R Z3260 u125 125) 127),(R (R (R Z5330 u29 29) u90 90) u106 106)⟩,⟨⟨Z882,Z6988,Z882,Z882⟩,(R u121 Z2126 121),Z3635,(R (R (R Z5543 u29 29) u45 45) u106 106)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z5839 u53 53) u117 117),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1169 71),Z7461,(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R (R (R Z2582 u49 49) u54 54) u58 58),(R (R Z4387 u29 29) u107 107)⟩,⟨⟨(R u76 Z477 76),Z6650,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1643,Z7778,Z1643,Z1643⟩,(R u121 Z2953 121),(R Z5000 u100 100)⟩,⟨⟨(R u7 Z716 7),Z6816,(R u7 Z716 7),(R u7 Z716 7)⟩,Z1902,Z3352,(R (R Z5383 u90 90) u107 107)⟩,⟨⟨(R u20 Z971 20),Z7061,(R u20 Z971 20),(R u20 Z971 20)⟩,Z2243,Z3716,(R Z5627 u45 45)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z5648 u53 53) u117 117),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u20 Z980 20),Z7100,(R u20 Z980 20),(R u20 Z980 20)⟩,Z2250,Z3760⟩,⟨⟨Z287,(R (R Z5858 u53 53) u117 117),Z287,Z287⟩,⟨Z1182,Z7490,Z1182,Z1182⟩,Z2602,(R Z4422 u100 100)⟩,⟨⟨(R Z515 u12 12),Z6710,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1654,Z7812,Z1654,Z1654⟩,(R u121 Z2962 121),(R (R Z5021 u45 45) u107 107)⟩,⟨⟨(R u71 Z739 71),Z6831,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1924,Z3376,(R (R (R (R Z5393 u45 45) u53 53) u90 90) u117 117)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z5694 u53 53) u100 100) u117 117),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1075 u117 117),Z7213,(R Z1075 u117 117),(R Z1075 u117 117)⟩,(R Z2345 u125 125),Z3862⟩,⟨⟨(R u71 Z320 71),Z6058,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u121 Z1280 121),Z7562,(R u121 Z1280 121),(R u121 Z1280 121)⟩,Z2647,(R (R Z4540 u53 53) u117 117)⟩,⟨⟨(R u76 Z591 76),(R Z6738 u28 28),(R u76 Z591 76),(R u76 Z591 76)⟩,Z1712,Z3114,(R Z5215 u91 91)⟩,⟨⟨(R u76 Z791 76),Z6859,(R u76 Z791 76),(R u76 Z791 76)⟩,(R Z1976 u104 104),Z3456,(R (R (R Z5460 u53 53) u91 91) u117 117)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5756 u106 106) u107 107),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1112,Z7300,Z1112,Z1112⟩,(R u127 Z2435 127),(R Z4075 u100 100)⟩,⟨⟨(R u40 (R u7 Z338 7) 40),Z6394,(R u40 (R u7 Z338 7) 40),(R u40 (R u7 Z338 7) 40)⟩,⟨(R Z1496 u125 125),(R Z7650 u28 28),(R Z1496 u125 125),(R Z1496 u125 125)⟩,(R u56 (R u20 Z2679 20) 56),(R (R Z4659 u53 53) u117 117)⟩,⟨⟨Z649,Z6773,Z649,Z649⟩,Z1773,(R u126 (R Z3210 u125 125) 126),Z5292⟩,⟨⟨(R u65 Z851 65),Z6942,(R u65 Z851 65),(R u65 Z851 65)⟩,(R u56 (R u40 Z2036 40) 56),Z3569,(R Z5488 u91 91)⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z5800 u107 107),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u7 Z1137 7),Z7404,(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R Z2504 u104 104),(R (R Z4239 u53 53) u117 117)⟩,⟨⟨(R u65 Z421 65),(R u61 (R Z6543 u28 28) 61),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u127 Z1595 127),(R Z7750 u28 28),(R u127 Z1595 127),(R u127 Z1595 127)⟩,(R (R Z2821 u117 117) u120 120),(R Z4960 u91 91)⟩,⟨⟨Z693,Z6802,Z693,Z693⟩,Z1828,(R u127 (R u126 Z3294 126) 127),(R (R (R Z5354 u90 90) u100 100) u107 107)⟩,⟨⟨(R Z913 u84 84),Z7005,(R Z913 u84 84),(R Z913 u84 84)⟩,(R (R (R Z2159 u41 41) u46 46) u58 58),Z3647,(R (R (R (R Z5562 u29 29) u45 45) u53 53) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5665 u100 100) u106 106),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u20 Z989 20),(R Z7130 u28 28),(R u20 Z989 20),(R u20 Z989 20)⟩,Z2259,Z3780⟩,⟨⟨Z292,(R u61 Z5975 61),Z292,Z292⟩,⟨(R u56 (R u20 Z1195 20) 56),Z7499,(R u56 (R u20 Z1195 20) 56),(R u56 (R u20 Z1195 20) 56)⟩,Z2611,(R Z4470 u100 100)⟩,⟨⟨(R u76 Z577 76),Z6717,(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R u1 Z1663 1),Z7838,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u126 (R u121 Z2996 121) 126),Z5037⟩,⟨⟨(R u71 Z746 71),Z6837,(R u71 Z746 71),(R u71 Z746 71)⟩,(R u40 Z1937 40),Z3385,(R Z5406 u90 90)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z5709 u45 45) u106 106),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1082,Z7241,Z1082,Z1082⟩,(R u126 Z2382 126),Z3868⟩,⟨⟨(R u71 Z326 71),Z6126,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R (R Z1312 u25 25) u28 28) u58 58),Z7584,(R (R (R Z1312 u25 25) u28 28) u58 58),(R (R (R Z1312 u25 25) u28 28) u58 58)⟩,Z2661,(R Z4570 u106 106)⟩,⟨⟨(R u76 Z595 76),Z6742,(R u76 Z595 76),(R u76 Z595 76)⟩,Z1729,Z3119,(R Z5239 u45 45)⟩,⟨⟨Z798,Z6867,Z798,Z798⟩,(R u40 (R u7 Z1987 7) 40),Z3472,(R (R Z5466 u91 91) u106 106)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5763 u45 45) u106 106),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1118,Z7332,Z1118,Z1118⟩,(R Z2449 u107 107),(R Z4091 u45 45)⟩,⟨⟨(R u40 (R u7 Z343 7) 40),(R u61 (R Z6411 u28 28) 61),(R u40 (R u7 Z343 7) 40),(R u40 (R u7 Z343 7) 40)⟩,⟨(R u126 Z1530 126),Z7698,(R u126 Z1530 126),(R u126 Z1530 126)⟩,(R u56 (R u20 Z2684 20) 56),(R (R Z4679 u53 53) u117 117)⟩,⟨⟨Z653,Z6782,Z653,Z653⟩,(R (R Z1813 u100 100) u107 107),(R u127 Z3247 127),Z5301⟩,⟨⟨Z859,Z6964,Z859,Z859⟩,(R u40 Z2043 40),Z3614,(R (R (R Z5495 u53 53) u91 91) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5818 u45 45),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1148 7),Z7419,(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R u121 Z2541 121),(R (R Z4283 u45 45) u90 90)⟩,⟨⟨(R u65 Z428 65),(R u61 (R Z6563 u28 28) 61),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z7757 u28 28),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,(R (R Z2874 u117 117) u120 120),(R (R (R Z4975 u29 29) u53 53) u117 117)⟩,⟨⟨Z702,(R Z6808 u28 28),Z702,Z702⟩,Z1833,Z3317,(R Z5366 u90 90)⟩,⟨⟨(R u20 Z922 20),Z7018,(R u20 Z922 20),(R u20 Z922 20)⟩,Z2194,Z3696,(R (R (R Z5594 u53 53) u100 100) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5673 u100 100) u107 107),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1023,Z7141,Z1023,Z1023⟩,Z2323,Z3827⟩,⟨⟨Z296,(R Z5990 u28 28),Z296,Z296⟩,⟨Z1222,Z7518,Z1222,Z1222⟩,Z2623,(R Z4486 u100 100)⟩,⟨⟨(R u76 Z582 76),Z6723,(R u76 Z582 76),(R u76 Z582 76)⟩,(R u65 Z1692 65),Z3071,(R (R Z5052 u53 53) u117 117)⟩,⟨⟨Z774,(R Z6842 u28 28),Z774,Z774⟩,Z1960,Z3422,(R (R Z5435 u45 45) u91 91)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z5728 u45 45) u53 53) u117 117),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z7253 u28 28),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,(R u126 Z2394 126),(R Z3927 u100 100)⟩,⟨⟨(R u71 Z330 71),Z6206,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u76 Z1439 76),(R Z7594 u28 28),(R u76 Z1439 76),(R u76 Z1439 76)⟩,(R u56 Z2667 56),(R Z4595 u107 107)⟩,⟨⟨Z628,Z6747,Z628,Z628⟩,Z1757,(R u126 Z3202 126),(R (R (R Z5254 u53 53) u100 100) u117 117)⟩,⟨⟨(R u76 Z802 76),Z6879,(R u76 Z802 76),(R u76 Z802 76)⟩,(R u71 Z2016 71),Z3528,(R (R Z5474 u91 91) u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R Z5770 u53 53) u106 106) u117 117),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1124,Z7340,Z1124,Z1124⟩,(R u40 Z2472 40),Z4115⟩,⟨⟨(R u71 Z363 71),(R u61 Z6443 61),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u126 Z1542 126),Z7710,(R u126 Z1542 126),(R u126 Z1542 126)⟩,(R (R Z2714 u84 84) u120 120),(R Z4921 u90 90)⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z6789,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,(R Z1817 u107 107),(R u127 Z3257 127),(R (R Z5321 u90 90) u91 91)⟩,⟨⟨(R u20 Z875 20),Z6976,(R u20 Z875 20),(R u20 Z875 20)⟩,(R u56 (R u40 Z2049 40) 56),Z3619,(R (R (R (R Z5528 u29 29) u53 53) u100 100) u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z5830 u45 45),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1163 71),(R Z7451 u28 28),(R u71 Z1163 71),(R u71 Z1163 71)⟩,Z2560,(R Z4342 u91 91)⟩,⟨⟨Z459,Z6626,Z459,Z459⟩,⟨Z1637,(R Z7768 u28 28),Z1637,Z1637⟩,(R u121 Z2949 121),(R (R Z4994 u45 45) u100 100)⟩,⟨⟨(R u7 Z710 7),Z6812,(R u7 Z710 7),(R u7 Z710 7)⟩,(R u40 Z1837 40),Z3335,(R (R Z5375 u90 90) u106 106)⟩,⟨⟨(R (R Z967 u84 84) u91 91),Z7039,(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,(R (R Z2210 u41 41) u59 59),Z3712,(R (R Z5609 u45 45) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R (R Z5683 u45 45) u53 53) u100 100) u117 117),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1070,Z7156,Z1070,Z1070⟩,Z2336,Z3858⟩,⟨⟨(R u7 Z310 7),(R u61 Z6023 61),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R Z1232 u120 120),Z7532,(R Z1232 u120 120),(R Z1232 u120 120)⟩,Z2643,(R (R (R Z4498 u53 53) u100 100) u117 117)⟩,⟨⟨(R u76 Z587 76),Z6731,(R u76 Z587 76),(R u76 Z587 76)⟩,(R u65 Z1700 65),(R (R (R Z3097 u28 28) u58 58) u64 64),(R Z5201 u90 90)⟩,⟨⟨(R Z783 u12 12),(R Z6847 u28 28),(R Z783 u12 12),(R Z783 u12 12)⟩,(R Z1972 u104 104),Z3441,(R (R Z5447 u91 91) u100 100)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5748 u53 53) u117 117),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1104,Z7268,Z1104,Z1104⟩,(R (R Z2425 u45 45) u63 63),(R Z4059 u90 90)⟩,⟨⟨Z334,Z6294,Z334,Z334⟩,⟨Z1485,Z7614,Z1485,Z1485⟩,(R u20 Z2675 20),(R (R (R Z4635 u45 45) u53 53) u117 117)⟩,⟨⟨Z635,Z6761,Z635,Z635⟩,(R Z1763 u106 106),(R u126 Z3206 126),(R Z5275 u106 106)⟩,⟨⟨(R u1 Z814 1),Z6920,(R u1 Z814 1),(R u1 Z814 1)⟩,(R u71 Z2022 71),Z3563,(R (R Z5481 u45 45) u91 91)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R (R Z5792 u45 45) u53 53) u107 107) u117 117),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1128,(R Z7355 u28 28),Z1128,Z1128⟩,Z2486,(R Z4206 u100 100)⟩,⟨⟨(R Z386 u104 104),Z6506,(R Z386 u104 104),(R Z386 u104 104)⟩,⟨(R u127 Z1583 127),(R Z7737 u28 28),(R u127 Z1583 127),(R u127 Z1583 127)⟩,(R (R (R Z2718 u84 84) u100 100) u120 120),(R Z4946 u90 90)⟩,⟨⟨Z681,Z6795,Z681,Z681⟩,(R u40 Z1823 40),(R u127 (R Z3261 u125 125) 127),(R (R Z5334 u29 29) u90 90)⟩,⟨⟨Z897,(R Z6994 u28 28),Z897,Z897⟩,(R u121 Z2128 121),Z3641,(R (R Z5545 u29 29) u106 106)⟩⟩,⟨⟨⟨Z247,(R (R Z5843 u53 53) u117 117),Z247,Z247⟩,⟨(R u71 Z1171 71),Z7464,(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R (R Z2586 u54 54) u58 58),(R (R Z4391 u29 29) u45 45)⟩,⟨⟨(R (R Z491 u90 90) u106 106),Z6666,(R (R Z491 u90 90) u106 106),(R (R Z491 u90 90) u106 106)⟩,⟨Z1646,Z7780,Z1646,Z1646⟩,(R u121 Z2955 121),Z5005⟩,⟨⟨(R u7 Z722 7),Z6817,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1919,Z3353,(R (R (R (R Z5386 u53 53) u90 90) u107 107) u117 117)⟩,⟨⟨(R u20 Z973 20),Z7078,(R u20 Z973 20),(R u20 Z973 20)⟩,Z2244,Z3722,(R (R (R Z5628 u45 45) u53 53) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R (R Z5659 u53 53) u100 100) u117 117),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u20 Z982 20),Z7103,(R u20 Z982 20),(R u20 Z982 20)⟩,Z2253,Z3762⟩,⟨⟨Z288,(R (R Z5864 u53 53) u117 117),Z288,Z288⟩,⟨Z1184,(R Z7491 u28 28),Z1184,Z1184⟩,Z2607,(R Z4431 u106 106)⟩,⟨⟨(R Z518 u12 12),Z6713,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1655,Z7813,Z1655,Z1655⟩,(R u121 Z2963 121),(R Z5027 u107 107)⟩,⟨⟨(R u71 Z740 71),Z6832,(R u71 Z740 71),(R u71 Z740 71)⟩,(R u40 Z1925 40),Z3380,(R Z5397 u90 90)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z5696 u100 100),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1076,Z7220,Z1076,Z1076⟩,(R Z2346 u125 125),Z3863⟩,⟨⟨(R u71 Z321 71),Z6074,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R Z1282 u90 90) u91 91),Z7563,(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,Z2649,(R (R Z4554 u106 106) u107 107)⟩,⟨⟨(R u76 Z592 76),Z6739,(R u76 Z592 76),(R u76 Z592 76)⟩,Z1714,Z3115,(R (R (R Z5218 u53 53) u91 91) u117 117)⟩,⟨⟨(R u76 Z795 76),Z6861,(R u76 Z795 76),(R u76 Z795 76)⟩,Z1977,Z3469,(R Z5462 u91 91)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R (R Z5757 u53 53) u106 106) u107 107) u117 117),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1113,Z7301,Z1113,Z1113⟩,(R u127 Z2437 127),Z4079⟩,⟨⟨(R u7 Z339 7),Z6398,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1497 u125 125),(R Z7690 u28 28),(R Z1497 u125 125),(R Z1497 u125 125)⟩,(R u20 Z2681 20),(R (R Z4660 u53 53) u117 117)⟩,⟨⟨Z650,Z6775,Z650,Z650⟩,Z1779,(R u127 Z3242 127),Z5293⟩,⟨⟨(R u65 Z853 65),(R Z6949 u28 28),(R u65 Z853 65),(R u65 Z853 65)⟩,(R u56 (R u40 Z2038 40) 56),Z3570,(R (R (R Z5490 u53 53) u91 91) u117 117)⟩⟩,⟨⟨⟨(R u76 Z178 76),(R Z5802 u107 107),(R u76 Z178 76),(R u76 Z178 76)⟩,⟨(R u7 Z1139 7),Z7407,(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R Z2505 u104 104),(R Z4263 u90 90)⟩,⟨⟨(R u65 Z422 65),(R u61 (R Z6555 u28 28) 61),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1600 u91 91),(R Z7751 u28 28),(R Z1600 u91 91),(R Z1600 u91 91)⟩,Z2825,(R (R (R Z4962 u53 53) u91 91) u117 117)⟩,⟨⟨Z699,Z6804,Z699,Z699⟩,(R u40 Z1829 40),(R u126 Z3302 126),(R (R (R Z5355 u45 45) u90 90) u100 100)⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z7009,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,(R (R Z2160 u41 41) u58 58),Z3661,(R (R (R Z5568 u29 29) u53 53) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R (R Z5668 u53 53) u100 100) u106 106) u117 117),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R u20 Z991 20) u28 28),(R Z7133 u28 28),(R (R u20 Z991 20) u28 28),(R (R u20 Z991 20) u28 28)⟩,(R Z2264 u12 12),Z3783⟩,⟨⟨Z293,Z5978,Z293,Z293⟩,⟨(R u56 Z1197 56),(R Z7502 u28 28),(R u56 Z1197 56),(R u56 Z1197 56)⟩,Z2612,(R (R Z4474 u100 100) u106 106)⟩,⟨⟨(R u76 Z579 76),Z6718,(R u76 Z579 76),(R u76 Z579 76)⟩,(R u1 Z1666 1),(R u127 (R u121 Z3045 121) 127),(R (R Z5038 u53 53) u117 117)⟩,⟨⟨(R u71 Z749 71),(R Z6839 u28 28),(R u71 Z749 71),(R u71 Z749 71)⟩,Z1955,Z3386,(R (R (R Z5413 u53 53) u90 90) u117 117)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z5713 u53 53) u106 106) u117 117),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1088,Z7244,Z1088,Z1088⟩,(R u126 Z2384 126),Z3875⟩,⟨⟨(R u71 Z327 71),Z6154,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z7586,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,Z2663,(R Z4582 u106 106)⟩,⟨⟨(R u76 Z596 76),Z6744,(R u76 Z596 76),(R u76 Z596 76)⟩,Z1734,Z3120,Z5240⟩,⟨⟨Z799,Z6870,Z799,Z799⟩,(R u7 Z1990 7),Z3475,(R (R Z5467 u91 91) u106 106)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R (R Z5764 u45 45) u53 53) u106 106) u117 117),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1119,Z7334,Z1119,Z1119⟩,Z2454,Z4094⟩,⟨⟨(R u40 (R u7 Z344 7) 40),Z6422,(R u40 (R u7 Z344 7) 40),(R u40 (R u7 Z344 7) 40)⟩,⟨(R u126 Z1535 126),Z7701,(R u126 Z1535 126),(R u126 Z1535 126)⟩,(R u56 (R u20 Z2685 20) 56),(R (R Z4695 u53 53) u117 117)⟩,⟨⟨Z654,(R Z6783 u28 28),Z654,Z654⟩,(R Z1814 u100 100),(R u127 Z3254 127),(R (R Z5308 u53 53) u117 117)⟩,⟨⟨Z864,Z6965,Z864,Z864⟩,(R u56 (R u40 Z2044 40) 56),Z3615,(R Z5497 u91 91)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R (R Z5819 u45 45) u53 53) u117 117),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1149 7),Z7437,(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R u121 Z2542 121),(R (R (R Z4299 u53 53) u90 90) u117 117)⟩,⟨⟨(R u65 Z430 65),(R u61 Z6587 61),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z7763 u28 28),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,(R u56 (R u40 Z2888 40) 56),Z4984⟩,⟨⟨Z703,Z6809,Z703,Z703⟩,Z1834,Z3319,(R Z5367 u90 90)⟩,⟨⟨(R u20 Z926 20),Z7020,(R u20 Z926 20),(R u20 Z926 20)⟩,Z2196,Z3707,Z5601⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R (R Z5676 u53 53) u100 100) u107 107) u117 117),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1044 u29 29),Z7145,(R Z1044 u29 29),(R Z1044 u29 29)⟩,Z2325,Z3829⟩,⟨⟨(R u7 Z302 7),(R u61 Z6003 61),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R Z1229 u84 84),Z7520,(R Z1229 u84 84),(R Z1229 u84 84)⟩,Z2632,(R Z4487 u100 100)⟩,⟨⟨(R u76 Z584 76),Z6727,(R u76 Z584 76),(R u76 Z584 76)⟩,(R u65 Z1694 65),(R (R (R Z3092 u58 58) u59 59) u64 64),(R (R Z5194 u29 29) u90 90)⟩,⟨⟨(R Z779 u12 12),(R Z6844 u28 28),(R Z779 u12 12),(R Z779 u12 12)⟩,Z1968,Z3424,(R Z5436 u91 91)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5732,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z7255 u28 28),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,(R Z2396 u106 106),Z3931⟩,⟨⟨(R u71 Z331 71),(R u61 Z6219 61),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),(R Z7595 u28 28),(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,Z2668,(R Z4614 u107 107)⟩,⟨⟨Z629,(R Z6754 u28 28),Z629,Z629⟩,(R (R Z1759 u100 100) u106 106),(R u126 Z3203 126),Z5261⟩,⟨⟨(R u76 Z803 76),Z6880,(R u76 Z803 76),(R u76 Z803 76)⟩,(R u71 Z2018 71),Z3530,(R (R Z5475 u91 91) u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5772 u106 106),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1125,Z7342,Z1125,Z1125⟩,(R (R Z2477 u46 46) u64 64),(R Z4191 u90 90)⟩,⟨⟨(R u71 Z365 71),(R u61 (R Z6495 u28 28) 61),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u126 Z1546 126),Z7712,(R u126 Z1546 126),(R u126 Z1546 126)⟩,(R (R (R Z2715 u84 84) u100 100) u120 120),Z4931⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z6790,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,(R u40 Z1819 40),(R u127 (R Z3258 u125 125) 127),(R (R Z5325 u90 90) u91 91)⟩,⟨⟨(R u20 Z877 20),(R Z6982 u28 28),(R u20 Z877 20),(R u20 Z877 20)⟩,(R u56 (R u40 Z2050 40) 56),Z3620,(R (R Z5534 u29 29) u45 45)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R (R Z5833 u45 45) u53 53) u117 117),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1165 71),Z7454,(R u71 Z1165 71),(R u71 Z1165 71)⟩,Z2576,(R (R Z4375 u29 29) u100 100)⟩,⟨⟨(R Z462 u12 12),(R u61 Z6639 61),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1638,Z7769,Z1638,Z1638⟩,(R u121 Z2951 121),(R Z4995 u100 100)⟩,⟨⟨(R u7 Z713 7),Z6814,(R u7 Z713 7),(R u7 Z713 7)⟩,(R Z1893 u45 45),Z3337,(R (R (R (R Z5378 u53 53) u90 90) u106 106) u117 117)⟩,⟨⟨(R (R Z968 u84 84) u91 91),Z7046,(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,(R (R Z2212 u41 41) u59 59),Z3713,(R (R (R Z5613 u53 53) u106 106) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z5685 u45 45) u100 100),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1072 u117 117),Z7198,(R Z1072 u117 117),(R Z1072 u117 117)⟩,Z2339,Z3859⟩,⟨⟨(R u7 Z317 7),Z6026,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R Z1233 u84 84) u120 120),Z7537,(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,Z2644,(R (R (R Z4499 u53 53) u100 100) u117 117)⟩,⟨⟨(R u76 Z588 76),Z6733,(R u76 Z588 76),(R u76 Z588 76)⟩,(R u65 Z1701 65),Z3102,(R Z5202 u90 90)⟩,⟨⟨(R Z784 u12 12),Z6852,(R Z784 u12 12),(R Z784 u12 12)⟩,(R Z1973 u104 104),Z3446,(R (R Z5454 u91 91) u106 106)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z5753 u45 45) u106 106) u107 107),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1105,Z7274,Z1105,Z1105⟩,(R Z2426 u63 63),(R Z4067 u29 29)⟩,⟨⟨(R u7 Z335 7),Z6358,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1487,Z7616,Z1487,Z1487⟩,(R u20 Z2676 20),(R Z4643 u45 45)⟩,⟨⟨Z641,Z6762,Z641,Z641⟩,(R (R Z1764 u100 100) u106 106),(R u126 Z3207 126),(R Z5283 u107 107)⟩,⟨⟨(R u65 Z840 65),Z6925,(R u65 Z840 65),(R u65 Z840 65)⟩,(R u71 Z2023 71),Z3564,(R (R Z5483 u45 45) u91 91)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z5796 u107 107),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1129,(R Z7360 u28 28),Z1129,Z1129⟩,Z2487,(R Z4215 u106 106)⟩,⟨⟨(R u1 Z389 1),(R u61 Z6519 61),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u127 Z1588 127),(R Z7739 u28 28),(R u127 Z1588 127),(R u127 Z1588 127)⟩,(R u126 Z2815 126),(R (R Z4952 u29 29) u91 91)⟩,⟨⟨Z686,(R Z6796 u28 28),Z686,Z686⟩,(R u40 Z1824 40),(R u127 (R Z3263 u125 125) 127),(R (R (R (R Z5336 u29 29) u53 53) u90 90) u117 117)⟩,⟨⟨Z909,(R Z6997 u28 28),Z909,Z909⟩,(R (R Z2131 u106 106) u107 107),Z3642,(R (R (R (R Z5547 u29 29) u53 53) u106 106) u117 117)⟩⟩,⟨⟨⟨Z268,Z5845,Z268,Z268⟩,⟨(R u71 Z1172 71),Z7466,(R u71 Z1172 71),(R u71 Z1172 71)⟩,Z2589,(R Z4399 u29 29)⟩,⟨⟨Z509,(R u61 Z6691 61),Z509,Z509⟩,⟨Z1649,Z7797,Z1649,Z1649⟩,(R u121 Z2956 121),(R (R Z5008 u53 53) u117 117)⟩,⟨⟨(R u7 Z723 7),(R Z6819 u28 28),(R u7 Z723 7),(R u7 Z723 7)⟩,(R Z1920 u117 117),Z3372,(R (R Z5388 u90 90) u107 107)⟩,⟨⟨(R u20 Z974 20),Z7088,(R u20 Z974 20),(R u20 Z974 20)⟩,Z2245,Z3725,Z5632⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R (R (R Z5663 u100 100) u106 106) u107 107),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u20 Z983 20),Z7121,(R u20 Z983 20),(R u20 Z983 20)⟩,Z2254,Z3763⟩,⟨⟨Z290,Z5958,Z290,Z290⟩,⟨(R u56 Z1191 56),Z7494,(R u56 Z1191 56),(R u56 Z1191 56)⟩,Z2608,Z4442⟩,⟨⟨(R (R Z545 u91 91) u107 107),Z6715,(R (R Z545 u91 91) u107 107),(R (R Z545 u91 91) u107 107)⟩,⟨Z1656,Z7814,Z1656,Z1656⟩,(R (R u121 Z2964 121) u125 125),(R Z5031 u45 45)⟩,⟨⟨(R u71 Z742 71),Z6833,(R u71 Z742 71),(R u71 Z742 71)⟩,(R u40 Z1928 40),Z3382,(R (R (R Z5399 u53 53) u90 90) u117 117)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z5698 u53 53) u100 100) u117 117),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1077,Z7225,Z1077,Z1077⟩,(R Z2347 u125 125),Z3864⟩,⟨⟨(R u71 Z322 71),Z6098,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58),(R Z7578 u28 28),(R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58),(R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58)⟩,Z2658,(R (R Z4559 u45 45) u106 106)⟩,⟨⟨(R u76 Z593 76),Z6740,(R u76 Z593 76),(R u76 Z593 76)⟩,Z1723,Z3117,(R Z5220 u91 91)⟩,⟨⟨(R u76 Z796 76),Z6865,(R u76 Z796 76),(R u76 Z796 76)⟩,(R u40 (R u7 Z1981 7) 40),Z3470,(R (R (R Z5464 u91 91) u106 106) u107 107)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5759 u106 106) u107 107),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1114,Z7320,Z1114,Z1114⟩,(R u127 Z2441 127),(R Z4082 u106 106)⟩,⟨⟨(R u40 (R u7 Z341 7) 40),Z6406,(R u40 (R u7 Z341 7) 40),(R u40 (R u7 Z341 7) 40)⟩,⟨(R Z1498 u125 125),(R Z7693 u28 28),(R Z1498 u125 125),(R Z1498 u125 125)⟩,(R u20 Z2682 20),Z4666⟩,⟨⟨Z651,Z6779,Z651,Z651⟩,Z1787,(R u127 Z3243 127),(R (R Z5294 u53 53) u117 117)⟩,⟨⟨(R u65 Z854 65),Z6952,(R u65 Z854 65),(R u65 Z854 65)⟩,(R u40 Z2041 40),Z3572,(R Z5492 u91 91)⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),(R Z5805 u107 107),(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨(R u7 Z1141 7),Z7409,(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R Z2506 u104 104),(R (R Z4266 u90 90) u100 100)⟩,⟨⟨(R u65 Z424 65),(R u61 (R Z6559 u28 28) 61),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1606,(R Z7752 u28 28),Z1606,Z1606⟩,(R u127 Z2868 127),(R Z4964 u91 91)⟩,⟨⟨Z700,Z6806,Z700,Z700⟩,(R u40 Z1830 40),(R u126 Z3303 126),(R (R (R (R Z5359 u53 53) u90 90) u100 100) u117 117)⟩,⟨⟨(R (R Z916 u84 84) u90 90),Z7012,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,(R (R (R Z2161 u41 41) u46 46) u58 58),Z3663,(R (R (R Z5573 u29 29) u53 53) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5670 u100 100) u106 106),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R u20 Z992 20) u28 28),(R Z7135 u28 28),(R (R u20 Z992 20) u28 28),(R (R u20 Z992 20) u28 28)⟩,(R u76 Z2287 76),Z3789⟩,⟨⟨Z294,Z5986,Z294,Z294⟩,⟨(R u56 (R u20 Z1200 20) 56),(R Z7512 u28 28),(R u56 (R u20 Z1200 20) 56),(R u56 (R u20 Z1200 20) 56)⟩,Z2613,(R (R Z4475 u100 100) u106 106)⟩,⟨⟨(R u76 Z580 76),Z6720,(R u76 Z580 76),(R u76 Z580 76)⟩,(R u1 Z1672 1),(R u121 Z3046 121),(R (R Z5043 u53 53) u117 117)⟩,⟨⟨(R u71 Z751 71),(R Z6840 u28 28),(R u71 Z751 71),(R u71 Z751 71)⟩,Z1956,Z3390,(R (R (R Z5421 u29 29) u91 91) u106 106)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5717 u45 45) u107 107),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1097 u30 30),(R Z7249 u28 28),(R Z1097 u30 30),(R Z1097 u30 30)⟩,(R u126 Z2388 126),Z3881⟩,⟨⟨(R u71 Z328 71),(R u61 Z6155 61),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1358,(R Z7589 u28 28),Z1358,Z1358⟩,Z2665,(R Z4583 u106 106)⟩,⟨⟨Z599,Z6745,Z599,Z599⟩,Z1735,(R u126 Z3200 126),Z5241⟩,⟨⟨Z800,Z6871,Z800,Z800⟩,(R u7 Z1992 7),Z3512,(R (R (R (R Z5469 u53 53) u91 91) u106 106) u117 117)⟩⟩,⟨⟨⟨Z88,(R Z5768 u106 106),Z88,Z88⟩,⟨Z1121,Z7336,Z1121,Z1121⟩,Z2461,Z4095⟩,⟨⟨(R u71 Z361 71),(R u61 Z6435 61),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u126 Z1536 126),Z7705,(R u126 Z1536 126),(R u126 Z1536 126)⟩,Z2694,Z4702⟩,⟨⟨Z657,Z6785,Z657,Z657⟩,(R (R Z1815 u100 100) u107 107),(R u127 Z3255 127),(R (R (R Z5313 u29 29) u90 90) u91 91)⟩,⟨⟨(R u20 Z866 20),Z6967,(R u20 Z866 20),(R u20 Z866 20)⟩,(R u56 (R u40 Z2047 40) 56),Z3616,(R (R (R Z5499 u53 53) u91 91) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R Z5824 u45 45) u53 53) u117 117),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1158 71),Z7440,(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R u121 Z2547 121),(R Z4307 u90 90)⟩,⟨⟨(R u65 Z431 65),Z6602,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z7764 u28 28),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,(R u56 (R u40 Z2897 40) 56),(R (R Z4987 u53 53) u117 117)⟩,⟨⟨Z704,Z6810,Z704,Z704⟩,(R u40 Z1835 40),Z3321,(R (R (R Z5369 u53 53) u90 90) u117 117)⟩,⟨⟨(R (R Z964 u84 84) u91 91),Z7026,(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,Z2198,Z3708,Z5602⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5678 u100 100) u107 107),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1054,Z7148,Z1054,Z1054⟩,Z2332,Z3830⟩,⟨⟨(R u7 Z304 7),Z6014,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z7524 u28 28),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,(R (R Z2635 u49 49) u59 59),(R Z4490 u100 100)⟩,⟨⟨(R u76 Z585 76),Z6728,(R u76 Z585 76),(R u76 Z585 76)⟩,(R u65 Z1695 65),(R (R (R (R Z3093 u28 28) u58 58) u59 59) u64 64),(R Z5195 u90 90)⟩,⟨⟨(R Z780 u12 12),(R Z6845 u28 28),(R Z780 u12 12),(R Z780 u12 12)⟩,Z1969,Z3425,(R (R (R Z5439 u53 53) u91 91) u117 117)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z5733,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z1102 u30 30) u54 54),Z7261,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,Z2401,(R Z3939 u107 107)⟩,⟨⟨(R u71 Z332 71),Z6266,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1476,(R Z7596 u28 28),Z1476,Z1476⟩,(R u56 Z2671 56),(R Z4615 u107 107)⟩,⟨⟨Z631,Z6757,Z631,Z631⟩,(R (R Z1760 u100 100) u106 106),(R u126 Z3204 126),(R Z5271 u106 106)⟩,⟨⟨Z808,Z6910,Z808,Z808⟩,(R u71 Z2019 71),Z3531,(R (R (R (R Z5477 u53 53) u91 91) u107 107) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R Z5775 u53 53) u106 106) u117 117),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1126,Z7346,Z1126,Z1126⟩,Z2481,(R Z4199 u29 29)⟩,⟨⟨(R u71 Z366 71),Z6502,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1553,Z7714,Z1553,Z1553⟩,(R (R Z2716 u84 84) u100 100),(R (R Z4933 u53 53) u117 117)⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z6791,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,Z1820,(R u127 (R Z3259 u125 125) 127),(R (R Z5329 u29 29) u90 90)⟩,⟨⟨(R u20 Z879 20),Z6985,(R u20 Z879 20),(R u20 Z879 20)⟩,(R u40 Z2052 40),Z3633,(R (R (R Z5538 u29 29) u53 53) u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z5838,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1167 71),Z7457,(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R (R (R Z2581 u49 49) u54 54) u58 58),(R (R Z4383 u29 29) u106 106)⟩,⟨⟨(R u76 Z467 76),Z6646,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1640,Z7772,Z1640,Z1640⟩,(R u121 Z2952 121),(R (R (R Z4998 u53 53) u100 100) u117 117)⟩,⟨⟨(R u7 Z714 7),Z6815,(R u7 Z714 7),(R u7 Z714 7)⟩,Z1899,Z3351,(R (R (R Z5382 u45 45) u90 90) u107 107)⟩,⟨⟨(R Z969 u91 91),Z7049,(R Z969 u91 91),(R Z969 u91 91)⟩,Z2242,Z3715,(R (R (R Z5621 u53 53) u107 107) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R (R Z5689 u53 53) u100 100) u117 117),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1073 u117 117),Z7200,(R Z1073 u117 117),(R Z1073 u117 117)⟩,(R Z2342 u125 125),Z3860⟩,⟨⟨(R u71 Z318 71),(R u61 Z6031 61),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R Z1234 u84 84) u120 120),Z7544,(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,Z2645,Z4526⟩,⟨⟨(R u76 Z589 76),Z6735,(R u76 Z589 76),(R u76 Z589 76)⟩,(R u65 Z1703 65),Z3105,(R (R (R Z5204 u53 53) u90 90) u117 117)⟩,⟨⟨(R u76 Z785 76),Z6856,(R u76 Z785 76),(R u76 Z785 76)⟩,(R Z1974 u104 104),Z3452,(R (R Z5455 u91 91) u107 107)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5754 u106 106) u107 107),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1106,Z7276,Z1106,Z1106⟩,Z2429,Z4071⟩,⟨⟨(R u7 Z336 7),(R u61 Z6359 61),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1490,(R Z7633 u28 28),Z1490,Z1490⟩,(R u56 Z2677 56),Z4650⟩,⟨⟨Z646,Z6764,Z646,Z646⟩,Z1767,(R u126 Z3208 126),(R Z5287 u45 45)⟩,⟨⟨(R u65 Z843 65),Z6926,(R u65 Z843 65),(R u65 Z843 65)⟩,(R Z2024 u104 104),Z3566,(R (R (R (R Z5484 u45 45) u53 53) u91 91) u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z5797 u107 107),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u7 Z1132 7),Z7370,(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R Z2501 u104 104),Z4226⟩,⟨⟨(R u1 Z398 1),Z6526,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u127 Z1589 127),(R Z7741 u28 28),(R u127 Z1589 127),(R u127 Z1589 127)⟩,(R u126 Z2816 126),(R (R Z4958 u45 45) u91 91)⟩,⟨⟨Z687,Z6798,Z687,Z687⟩,(R u40 Z1825 40),(R u127 (R u126 Z3291 126) 127),(R Z5346 u90 90)⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z6999 u28 28),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,Z2151,Z3644,(R (R Z5553 u29 29) u107 107)⟩⟩,⟨⟨⟨Z269,(R (R Z5848 u53 53) u117 117),Z269,Z269⟩,⟨(R u71 Z1174 71),Z7470,(R u71 Z1174 71),(R u71 Z1174 71)⟩,Z2598,(R (R (R Z4408 u29 29) u53 53) u117 117)⟩,⟨⟨Z512,Z6694,Z512,Z512⟩,⟨Z1650,Z7799,Z1650,Z1650⟩,(R u121 Z2957 121),(R (R (R Z5017 u53 53) u106 106) u117 117)⟩,⟨⟨(R u71 Z733 71),Z6821,(R u71 Z733 71),(R u71 Z733 71)⟩,(R Z1921 u117 117),Z3373,(R (R Z5391 u45 45) u90 90)⟩,⟨⟨(R u20 Z976 20),Z7091,(R u20 Z976 20),(R u20 Z976 20)⟩,Z2247,Z3757,(R (R Z5634 u53 53) u117 117)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17238 ok17238)
