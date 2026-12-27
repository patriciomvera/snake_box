import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1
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
private def s29461 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 9060171828) (lf 155653) (lf 155653)) (node (lf 90068884532267570048622602) (lf 981894675969933364) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 130306155323533) (lf 1130525562596212762) (lf 130306155323533) (lf 130306155323533)) (node (lf 1859795) (lf 7674593213570546450452) (lf 1859795) (lf 1859795))) (node (node (lf 221195) (lf 1117015861950873696) (lf 221195) (lf 221195)) (node (lf 3691421747) (lf 109958276907066) (lf 3691421747) (lf 3691421747)) (node (lf 2023647) (lf 1130500274902138922) (lf 2023647) (lf 2023647)) (node (lf 3260675) (lf 828755800930730020) (lf 3260675) (lf 3260675))) (node (node (lf 10403094675) (lf 954848890023739420) (lf 10403094675) (lf 10403094675)) (node (lf 175926223028272) (lf 9150566961834990714964) (lf 175926223028272) (lf 175926223028272)) (node (lf 57731139264581) (lf 1130525565817438282) (lf 57731139264581) (lf 57731139264581)) (lf 3408183)) (node (node (lf 6375596055) (lf 116555346772008) (lf 6375596055) (lf 6375596055)) (node (lf 57729259987013) (lf 1103473177566429196) (lf 57729259987013) (lf 57729259987013)) (node (lf 61030076801067) (lf 7010528434717234380808) (lf 61030076801067) (lf 61030076801067)) (lf 3482023))) (node (node (node (lf 1204363) (lf 918834388870463542) (lf 1204363) (lf 1204363)) (node (lf 97318390292621) (lf 1008926169741606964) (lf 97318390292621) (lf 97318390292621)) (node (lf 7449731143) (lf 16845946950) (lf 7449731143) (lf 7449731143)) (node (lf 974903) (lf 114359276273686) (lf 974903) (lf 974903))) (node (node (lf 112711552835717) (lf 981870486713860124) (lf 112711552835717) (lf 112711552835717)) (node (lf 105015777091763) (lf 1117012562409111610) (lf 105015777091763) (lf 105015777091763)) (node (lf 136354475966664) (lf 1130511270421233712) (lf 136354475966664) (lf 136354475966664)) (node (lf 3244301) (lf 828759099868315690) (lf 3244301) (lf 3244301))) (node (node (lf 117108525670533) (lf 900814488306286632) (lf 117108525670533) (lf 117108525670533)) (node (lf 1153027620231119024) (lf 137998105485324) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 65427854647335) (lf 7674476113383164837896) (lf 65427854647335) (lf 65427854647335)) (lf 3547567)) (node (node (lf 12013838499) (lf 900814488306352172) (lf 12013838499) (lf 12013838499)) (node (lf 15638012103) (lf 1130534357749841932) (lf 15638012103) (lf 15638012103)) (node (lf 7315497005) (lf 7305793433487435923464) (lf 7315497005) (lf 7315497005)) (lf 3391869))) (node (node (node (lf 10000343173) (lf 9328951354) (lf 10000343173) (lf 10000343173)) (node (lf 4228243499) (lf 100062672142390) (lf 4228243499) (lf 4228243499)) (node (lf 6510223437) (lf 138001058660388) (lf 6510223437) (lf 6510223437)) (node (lf 25502318700) (lf 1044936278955327514) (lf 25502318700) (lf 25502318700))) (node (node (lf 1433745) (lf 85768618278940) (lf 1433745) (lf 1433745)) (node (lf 136352328261814) (lf 9150539929242110165056) (lf 136352328261814) (lf 136352328261814)) (node (lf 14832853197) (lf 138002266783818) (lf 14832853197) (lf 14832853197)) (node (lf 3244315) (lf 891820490707484740) (lf 3244315) (lf 3244315))) (node (node (lf 1269787) (lf 136347495333928) (lf 1269787) (lf 1269787)) (node (lf 15235375299) (lf 1130488177992351752) (lf 15235375299) (lf 15235375299)) (node (lf 8781695141208057757862) (lf 6051225685288554807304) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3375445)) (node (node (lf 94569074278532) (lf 954857685714108460) (lf 94569074278532) (lf 94569074278532)) (node (lf 58829979623499) (lf 1130517865612050452) (lf 58829979623499) (lf 58829979623499)) (node (lf 131407076245678) (lf 6051225687487578062860) (lf 131407076245678) (lf 131407076245678)) (lf 85771235524636))) (node (node (node (lf 1368199) (lf 1035937874518523976) (lf 1368199) (lf 1368199)) (node (lf 1450033) (lf 1008906378800791606) (lf 1450033) (lf 1450033)) (node (lf 1794259) (lf 138001058676774) (lf 1794259) (lf 1794259)) (node (lf 7986864223) (lf 15570763880) (lf 7986864223) (lf 7986864223))) (node (node (lf 3288473609) (lf 7822284264148849655836) (lf 3288473609) (lf 3288473609)) (node (lf 35738356244535) (lf 1008916274808094792) (lf 35738356244535) (lf 35738356244535)) (node (lf 14967070879) (lf 1103496271069052996) (lf 14967070879) (lf 14967070879)) (node (lf 3195179) (lf 7674737355146901635140) (lf 3195179) (lf 3195179))) (node (node (lf 156132597514260) (lf 1116998268757737512) (lf 156132597514260) (lf 156132597514260)) (node (lf 954873085387358340) (lf 1103490769484300296) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 57731139051561) (lf 828752500516749320) (lf 57731139051561) (lf 57731139051561)) (lf 3539297)) (node (node (lf 8486322024707295297670) (lf 112155286782004) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 59928820162635) (lf 1103496267982045206) (lf 59928820162635) (lf 59928820162635)) (node (lf 811091) (lf 96766955749396) (lf 811091) (lf 811091)) (lf 116557292929064)))) (node (node (node (node (lf 548883) (lf 116557292929076) (lf 548883) (lf 548883)) (node (lf 95669055742090) (lf 109958276907060) (lf 95669055742090) (lf 95669055742090)) (node (lf 8707854109071898132620) (lf 16443031590) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 2007157) (lf 891813891221798932) (lf 2007157) (lf 2007157))) (node (node (lf 1269899) (lf 136348770959460) (lf 1269899) (lf 1269899)) (node (lf 12282388643) (lf 1035940071326974010) (lf 12282388643) (lf 12282388643)) (node (lf 2023575) (lf 1130512369530224682) (lf 2023575) (lf 2023575)) (node (lf 3416479) (lf 7453277329477995986980) (lf 3416479) (lf 3416479))) (node (node (lf 12013723795) (lf 981870487788011548) (lf 12013723795) (lf 12013723795)) (node (lf 21475369008) (lf 1008926170010091610) (lf 21475369008) (lf 21475369008)) (node (lf 107598678076773038304280644) (lf 1130534361910591562) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3440955)) (node (node (lf 14966579355) (lf 1035947767908483112) (lf 14966579355) (lf 14966579355)) (node (lf 57729259986953) (lf 1130500272888872972) (lf 57729259986953) (lf 57729259986953)) (node (lf 13355938164705535475754) (lf 7305703361494888349704) (lf 13355938164705535475754) (lf 13355938164705535475754)) (lf 3424627))) (node (node (node (lf 1597587) (lf 1035927978913873974) (lf 1597587) (lf 1597587)) (node (lf 6936768500368374268044) (lf 123152013983796) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14966989007) (lf 16846028880) (lf 14966989007) (lf 14966989007)) (node (lf 2023655) (lf 882806692101259286) (lf 2023655) (lf 2023655))) (node (node (lf 7527046280383705464964) (lf 1116978477548240924) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 135802102669479) (lf 7114358842) (lf 135802102669479) (lf 135802102669479)) (node (lf 50033349713947) (lf 1130514568956166192) (lf 50033349713947) (lf 50033349713947)) (node (lf 3244303) (lf 936849889374634032) (lf 3244303) (lf 3244303))) (node (node (lf 116558232961156) (lf 94564711235624) (lf 116558232961156) (lf 116558232961156)) (node (lf 5033730115) (lf 138000118751274) (lf 5033730115) (lf 5033730115)) (node (lf 128108608643239) (lf 6493920521460625080328) (lf 128108608643239) (lf 128108608643239)) (lf 3227975)) (node (node (lf 15235080355) (lf 1116987273641361452) (lf 15235080355) (lf 15235080355)) (node (lf 128107132035269) (lf 16845537300) (lf 128107132035269) (lf 128107132035269)) (node (lf 909419) (lf 7674737322161552801800) (lf 909419) (lf 909419)) (lf 3506557))) (node (node (node (lf 11074117765) (lf 7114014731) (lf 11074117765) (lf 11074117765)) (node (lf 7449600047) (lf 864791191127326774) (lf 7449600047) (lf 7449600047)) (node (lf 1008921229322191048) (lf 1130512369127571492) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 2056381) (lf 107763145932836) (lf 2056381) (lf 2056381))) (node (node (lf 1695883) (lf 8043600157037493141532) (lf 1695883) (lf 1695883)) (node (lf 16644571321) (lf 105560230625344) (lf 16644571321) (lf 16644571321)) (node (lf 15101304989) (lf 134705745166440) (lf 15101304989) (lf 15101304989)) (node (lf 3375389) (lf 1044942878038360132) (lf 3375389) (lf 3375389))) (node (node (lf 50031738740763) (lf 116553870164008) (lf 50031738740763) (lf 50031738740763)) (node (lf 55530505183301) (lf 1130493675550572552) (lf 55530505183301) (lf 55530505183301)) (node (lf 1908841) (lf 90169080578056) (lf 1908841) (lf 1908841)) (lf 3539285)) (node (node (lf 1368103) (lf 9150566939844758159404) (lf 1368103) (lf 1368103)) (node (lf 99740291179273090748661770) (lf 1130534358286712852) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7449747505) (lf 6493992581253686394892) (lf 7449747505) (lf 7449747505)) (lf 1035913683047514123))) (node (node (node (lf 4899086345) (lf 1117002668079775816) (lf 4899086345) (lf 4899086345)) (node (lf 4362477613) (lf 1035927976967716918) (lf 4362477613) (lf 4362477613)) (node (lf 1744981) (lf 1103490771497566246) (lf 1744981) (lf 1744981)) (node (lf 210014640652382) (lf 108864805060676) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 11879456909) (lf 7822320292945868685340) (lf 11879456909) (lf 11879456909)) (node (lf 4362592287) (lf 1035937872572366920) (lf 4362592287) (lf 4362592287)) (node (lf 23623114846) (lf 1103512763743715396) (lf 23623114846) (lf 23623114846)) (node (lf 3457325) (lf 8781695123058330501190) (lf 3457325) (lf 3457325))) (node (node (lf 103914386186389) (lf 1008916274136809512) (lf 103914386186389) (lf 103914386186389)) (node (lf 12027628456416746422278) (lf 1103496267042521096) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 66527500509225) (lf 8560027915313891016712) (lf 66527500509225) (lf 66527500509225)) (lf 3457381)) (node (node (lf 26940786663433) (lf 6711361588) (lf 26940786663433) (lf 26940786663433)) (node (lf 44535388872717) (lf 1130534358420930582) (lf 44535388872717) (lf 44535388872717)) (node (lf 2023669) (lf 108861583835156) (lf 2023669) (lf 2023669)) (lf 9328951336)))) (node (node (node (node (lf 1138821) (lf 126452897726516) (lf 1138821) (lf 1138821)) (node (lf 26941055131685) (lf 112156897542196) (lf 26941055131685) (lf 26941055131685)) (node (lf 5436465227) (lf 2007224) (lf 5436465227) (lf 5436465227)) (node (lf 958517) (lf 7305793440084505690132) (lf 958517) (lf 958517))) (node (node (lf 24740152582149) (lf 1117019159478976523) (lf 24740152582149) (lf 24740152582149)) (node (lf 1387172460461703188) (lf 1008922871206674490) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 1745097) (lf 1103509463463952426) (lf 1745097) (lf 1745097)) (node (lf 3383707) (lf 1044936279626416164) (lf 3383707) (lf 3383707))) (node (node (lf 7748434236364146507923) (lf 85769021325340) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 141300197744825) (lf 1117012562409242714) (lf 141300197744825) (lf 141300197744825)) (node (lf 107598678076773038304034852) (lf 1130534362313244752) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (lf 3277119)) (node (node (lf 1335331) (lf 123152416636968) (lf 1335331) (lf 1335331)) (node (lf 57729796874249) (lf 1103490769752735756) (lf 57729796874249) (lf 57729796874249)) (node (lf 893035) (lf 882806691161735176) (lf 893035) (lf 893035)) (lf 3424633))) (node (node (node (lf 872488965) (lf 109960223064122) (lf 872488965) (lf 872488965)) (node (lf 8707709974640019669132) (lf 136347495727156) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 16040714443) (lf 16443621486) (lf 16040714443) (lf 16040714443)) (node (lf 1693419988264583272) (lf 8560226081394077073430) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 385041) (lf 9150359765465805717532) (lf 385041) (lf 385041)) (node (lf 7010591510958326464662) (lf 8043681241621995257920) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1558295504352788506) (lf 1103509463866605616) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3227927) (lf 8781541988576371720240) (lf 3227927) (lf 3227927))) (node (node (lf 3691241495) (lf 3892740136) (lf 3691241495) (lf 3691241495)) (node (lf 6644392003) (lf 138002266234954) (lf 6644392003) (lf 6644392003)) (node (lf 128108608413863) (lf 7674512142180183867400) (lf 128108608413863) (lf 128108608413863)) (lf 3162443)) (node (node (lf 1351717) (lf 981879282807029804) (lf 1351717) (lf 1351717)) (node (lf 128106595131529) (lf 1103478675661520916) (lf 128106595131529) (lf 128106595131529)) (node (lf 7449960551) (lf 8560199052099731406856) (lf 7449960551) (lf 7449960551)) (lf 3408255))) (node (node (node (lf 13221798021) (lf 136347495383051) (lf 13221798021) (lf 13221798021)) (node (lf 16040468655) (lf 8486421108292781178934) (lf 16040468655) (lf 16040468655)) (node (lf 1008921229322158224) (lf 1130525563267301412) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 2105533) (lf 127554489745446) (lf 2105533) (lf 2105533))) (node (node (lf 1433759) (lf 900805692213379100) (lf 1433759) (lf 1433759)) (node (lf 1414164371814629418) (lf 918844281857867848) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1826911) (lf 1130514569895690302) (lf 1826911) (lf 1826911)) (node (lf 3522845) (lf 1044943977549987910) (lf 3522845) (lf 3522845))) (node (node (lf 85232590957989897410068490) (lf 126450682773544) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 117111478853827) (lf 1130496974085505032) (lf 117111478853827) (lf 117111478853827)) (node (lf 8121032807) (lf 107761266884616) (lf 8121032807) (lf 8121032807)) (lf 3490139)) (node (node (lf 88859811120682653817520134) (lf 1116987273641754668) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 981897982156300482) (lf 1130493676490096662) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 7047094321) (lf 7674638245168773726220) (lf 7047094321) (lf 7047094321)) (lf 9060122664))) (node (node (node (lf 79174032212100) (lf 1035944469373550603) (lf 79174032212100) (lf 79174032212100)) (node (lf 106114751783085) (lf 1008911876090232890) (lf 106114751783085) (lf 106114751783085)) (node (lf 14295916693) (lf 1103496269055787046) (lf 14295916693) (lf 14295916693)) (node (lf 17249018081) (lf 127556637229126) (lf 17249018081) (lf 17249018081))) (node (node (lf 14027202705) (lf 7822338307344378200092) (lf 14027202705) (lf 14027202705)) (node (lf 106115691372703) (lf 981896875664425036) (lf 106115691372703) (lf 106115691372703)) (node (lf 1153045214564942032) (lf 1130517868967493702) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3309873)) (node (node (lf 990895282651873420) (lf 954875276826345512) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 12027736546106338197510) (lf 1130531058946473992) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 15638249672) (lf 828753600028393480) (lf 15638249672) (lf 15638249672)) (lf 3391851)) (node (node (lf 57727649128485) (lf 918839882200645684) (lf 57727649128485) (lf 57727649128485)) (node (lf 121510062301387) (lf 1130496975293464602) (lf 121510062301387) (lf 121510062301387)) (node (lf 2007219) (lf 127553281785876) (lf 2007219) (lf 2007219)) (lf 9329000488)))) (node (node (node (node (lf 1138823) (lf 100059450884103) (lf 1138823) (lf 1138823)) (node (lf 59926403915789) (lf 116554944118836) (lf 59926403915789) (lf 59926403915789)) (node (lf 5302214727) (lf 16845881406) (lf 5302214727) (lf 5302214727)) (node (lf 991351) (lf 8560226080294565445652) (lf 991351) (lf 991351))) (node (node (lf 81000834017446539126980612) (lf 774704900767809564) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 34638307581975) (lf 1008926169741606970) (lf 34638307581975) (lf 34638307581975)) (node (lf 2040009) (lf 138001058758704) (lf 2040009) (lf 2040009)) (node (lf 3293449) (lf 8560081975002093977638) (lf 3293449) (lf 3293449))) (node (node (lf 5704491029) (lf 94561490010152) (lf 5704491029) (lf 5704491029)) (node (lf 869299194305118384) (lf 126450951569508) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 57731273252903) (lf 1130534363923857512) (lf 57731273252903) (lf 57731273252903)) (lf 3440961)) (node (node (lf 3422904355) (lf 1117019159478976552) (lf 3422904355) (lf 3422904355)) (node (lf 110514274869385) (lf 1130517865075179532) (lf 110514274869385) (lf 110514274869385)) (node (lf 893005) (lf 999900281473581064) (lf 893005) (lf 893005)) (lf 3539321))) (node (node (node (lf 2483134469) (lf 116557292929082) (lf 2483134469) (lf 2483134469)) (node (lf 3288719399) (lf 918834384642457654) (lf 3288719399) (lf 3288719399)) (node (lf 8781650092566125297862) (lf 1130496975964553252) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 17249018041) (lf 6493992588950267789338) (lf 17249018041) (lf 17249018041))) (node (node (lf 81605370723245044590002182) (lf 900805692213329948) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 9076653869361651826838) (lf 8265060184905422045248) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9224362949183415074970) (lf 104465953628222) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3424537) (lf 891817192172601406) (lf 3424537) (lf 3424537))) (node (node (lf 819742003734659206) (lf 119852807651368) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 15235326147) (lf 1130480481410842632) (lf 15235326147) (lf 15235326147)) (node (lf 131407143297191) (lf 7231799291609604079624) (lf 131407143297191) (lf 131407143297191)) (lf 3342667)) (node (node (lf 55528894341157) (lf 9150449846254446313516) (lf 55528894341157) (lf 55528894341157)) (node (lf 15638012041) (lf 1103489670777962516) (lf 15638012041) (lf 15638012041)) (node (lf 16040902830) (lf 81373255860236) (lf 16040902830) (lf 16040902830)) (lf 3539327))) (node (node (node (lf 319495) (lf 1035933476740448320) (lf 319495) (lf 319495)) (node (lf 12819226791) (lf 8265123229802647207990) (lf 12819226791) (lf 12819226791)) (node (lf 1745107) (lf 1103475378334548006) (lf 1745107) (lf 1745107)) (node (lf 1941725) (lf 13154844740) (lf 1941725) (lf 1941725))) (node (node (lf 1187857) (lf 1008892084880883740) (lf 1187857) (lf 1187857)) (node (lf 12953559213) (lf 9150539933640156676168) (lf 12953559213) (lf 12953559213)) (node (lf 6376087583) (lf 1130531062570352702) (lf 6376087583) (lf 6376087583)) (node (lf 3260711) (lf 1044949475108126800) (lf 3260711) (lf 3260711))) (node (node (lf 981870491076804746) (lf 954868679756480552) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 117111747289221) (lf 138001058430984) (lf 117111747289221) (lf 117111747289221)) (node (lf 7047258185) (lf 127552476479496) (lf 7047258185) (lf 7047258185)) (lf 3408225)) (node (node (lf 127005875364007) (lf 100062672109620) (lf 127005875364007) (lf 127005875364007)) (node (lf 981896882577490058) (lf 138001058545686) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 974965) (lf 82473304375316) (lf 974965) (lf 974965)) (lf 105562176487464))) (node (node (node (lf 109960827576454) (lf 1117012563415990362) (lf 109960827576454) (lf 109960827576454)) (node (lf 97318457409680) (lf 918844280247222330) (lf 97318457409680) (lf 97318457409680)) (node (lf 9003002017000365523092) (lf 1130531060959739942) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3162371) (lf 828753601907441700) (lf 3162371) (lf 3162371))) (node (node (lf 1812127763) (lf 8043735265026314502172) (lf 1812127763) (lf 1812127763)) (node (lf 105565935485086) (lf 112157300392012) (lf 105565935485086) (lf 105565935485086)) (node (lf 7181492323) (lf 1103512763877933126) (lf 7181492323) (lf 7181492323)) (lf 3473717)) (node (node (lf 2080595991) (lf 1117004865827602472) (lf 2080595991) (lf 2080595991)) (node (lf 15503843527) (lf 1130488178260787212) (lf 15503843527) (lf 15503843527)) (node (lf 61030211084363) (lf 7674593206973476683784) (lf 61030211084363) (lf 61030211084363)) (lf 3375473)) (node (node (lf 1400875) (lf 105559827677236) (lf 1400875) (lf 1400875)) (node (lf 121510062301381) (lf 1130511268944838682) (lf 121510062301381) (lf 121510062301381)) (node (lf 2023603) (lf 7674584206371291693076) (lf 2023603) (lf 2023603)) (lf 1035922479140667403))))) (node (node (node (node (node (lf 286725) (lf 9328607284) (lf 286725) (lf 286725)) (node (lf 90068884532267569981440010) (lf 1008916274136809524) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 8707854109071898132676) (lf 1130534358689366042) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1859763) (lf 828759098391920660) (lf 1859763) (lf 1859763))) (node (node (lf 352267) (lf 126450683117579) (lf 352267) (lf 352267)) (node (lf 3959857203) (lf 1117002666804314170) (lf 3959857203) (lf 3959857203)) (node (lf 1826967) (lf 138001058709546) (lf 1826967) (lf 1826967)) (node (lf 3293443) (lf 828759099465662500) (lf 3293443) (lf 3293443))) (node (node (lf 12013707411) (lf 9150539909450900865052) (lf 12013707411) (lf 12013707411)) (node (lf 175926223028272) (lf 1008922871475208276) (lf 175926223028272) (lf 175926223028272)) (node (lf 59930430971973) (lf 1103509465611436106) (lf 59930430971973) (lf 59930430971973)) (lf 3424567)) (node (node (lf 6375858207) (lf 1117009263874179112) (lf 6375858207) (lf 6375858207)) (node (lf 40136939708425) (lf 1130494775330652172) (lf 40136939708425) (lf 40136939708425)) (node (lf 61030076604459) (lf 7305676339897124077576) (lf 61030076604459) (lf 61030076604459)) (lf 3539313))) (node (node (node (lf 1335435) (lf 954863185621057590) (lf 1335435) (lf 1335435)) (node (lf 95119232770189) (lf 119853479051316) (lf 95119232770189) (lf 95119232770189)) (node (lf 7449862223) (lf 16845979722) (lf 7449862223) (lf 7449862223)) (node (lf 16712130791) (lf 122055857782806) (lf 16712130791) (lf 16712130791))) (node (node (lf 112711552966797) (lf 1008892084880736284) (lf 112711552966797) (lf 112711552966797)) (node (lf 105015777091751) (lf 123152013983802) (lf 105015777091751) (lf 105015777091751)) (node (lf 1794139) (lf 1103490772168654896) (lf 1794139) (lf 1794139)) (node (lf 3326221) (lf 1044936280029069354) (lf 3326221) (lf 3326221))) (node (node (lf 85771907383428) (lf 954857684640038952) (lf 85771907383428) (lf 85771907383428)) (node (lf 1153027620096901296) (lf 2056309) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 108203214782563847118798886) (lf 81372987424776) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3195205)) (node (node (lf 15235063971) (lf 954857684640104492) (lf 15235063971) (lf 15235063971)) (node (lf 13490512009) (lf 1103464382010146836) (lf 13490512009) (lf 13490512009)) (node (lf 15906480301) (lf 7674728314962298044424) (lf 15906480301) (lf 15906480301)) (lf 3416479))) (node (node (node (lf 11074084997) (lf 126450682773515) (lf 11074084997) (lf 11074084997)) (node (lf 7449468971) (lf 1116992771199549494) (lf 7449468971) (lf 7449468971)) (node (lf 6510223433) (lf 1130507971080994852) (lf 6510223433) (lf 6510223433)) (node (lf 2105595) (lf 91270471270436) (lf 2105595) (lf 2105595))) (node (node (lf 1695889) (lf 1035913683047710748) (lf 1695889) (lf 1695889)) (node (lf 136352328261814) (lf 981890278594658368) (lf 136352328261814) (lf 136352328261814)) (node (lf 14832853149) (lf 134704134553680) (lf 14832853149) (lf 14832853149)) (node (lf 3277083) (lf 909834889216999492) (lf 3277083) (lf 3277083))) (node (node (lf 50029859676187) (lf 1008906378532012072) (lf 50029859676187) (lf 50029859676187)) (node (lf 8338874188302428700867) (lf 16442785800) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 9076843046387410583718) (lf 828747002958528520) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3391829)) (node (node (lf 11074289796) (lf 981879283478380588) (lf 11074289796) (lf 11074289796)) (node (lf 58829979639883) (lf 1103509461987557396) (lf 58829979639883) (lf 58829979639883)) (node (lf 7449976937) (lf 12349177868) (lf 7449976937) (lf 7449976937)) (lf 954848891969896476))) (node (node (node (lf 1630343) (lf 1035937874786959432) (lf 1630343) (lf 1630343)) (node (lf 4362477615) (lf 1008906379203444790) (lf 4362477615) (lf 4362477615)) (node (lf 1728707) (lf 1130507971215212582) (lf 1728707) (lf 1728707)) (node (lf 7986864191) (lf 15973417070) (lf 7986864191) (lf 7986864191))) (node (node (lf 5435957257) (lf 8043645193033766928412) (lf 5435957257) (lf 5435957257)) (node (lf 4362592315) (lf 9150593976835685220424) (lf 4362592315) (lf 4362592315)) (node (lf 1008928926708908190) (lf 1130517868833275972) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3244331) (lf 8560181070686570725444) (lf 3244331) (lf 3244331))) (node (node (lf 156132597514252) (lf 918844280247222312) (lf 156132597514252) (lf 156132597514252)) (node (lf 954875284410613892) (lf 1130512367248523272) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 8121032777) (lf 7010501413119470108680) (lf 8121032777) (lf 8121032777)) (lf 3375461)) (node (node (lf 26940786663461) (lf 116553870164020) (lf 26940786663461) (lf 26940786663461)) (node (lf 44535388921869) (lf 1130517865746268182) (lf 44535388921869) (lf 44535388921869)) (node (lf 811059) (lf 12349243412) (lf 811059) (lf 811059)) (lf 123154362794024)))) (node (node (node (node (lf 548899) (lf 116557561364532) (lf 548899) (lf 548899)) (node (lf 94569476931722) (lf 1117002666804314164) (lf 94569476931722) (lf 94569476931722)) (node (lf 8707854107422429315212) (lf 16845684774) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 991349) (lf 936849887495585812) (lf 991349) (lf 991349))) (node (node (lf 1400971) (lf 126450951569419) (lf 1400971) (lf 1400971)) (node (lf 12282388627) (lf 112157300195386) (lf 12282388627) (lf 12282388627)) (node (lf 14966907031) (lf 1130514568553513002) (lf 14966907031) (lf 14966907031)) (node (lf 3449251) (lf 8560081973902582349860) (lf 3449251) (lf 3449251))) (node (node (lf 14161207443) (lf 9150566931048665137180) (lf 14161207443) (lf 14161207443)) (node (lf 106115691421881) (lf 119853881786458) (lf 106115691421881) (lf 106115691421881)) (node (lf 107598678076773038304280612) (lf 1130525566220091472) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3473723)) (node (node (lf 12819095703) (lf 119853881704488) (lf 12819095703) (lf 12819095703)) (node (lf 57729796874309) (lf 134702523580428) (lf 57729796874309) (lf 57729796874309)) (node (lf 13355938164705535279146) (lf 8560081958509419560968) (lf 13355938164705535279146) (lf 13355938164705535279146)) (lf 3252619))) (node (node (node (lf 1597603) (lf 100064618692662) (lf 1597603) (lf 1597603)) (node (lf 8707709976289488486564) (lf 123152416636980) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 16040730831) (lf 16443490398) (lf 16040730831) (lf 16040730831)) (node (lf 16577781943) (lf 936849887629803542) (lf 16577781943) (lf 16577781943))) (node (node (lf 7527046286980976582794) (lf 774704901304713244) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 105015642841255) (lf 136347495727162) (lf 105015642841255) (lf 105015642841255)) (node (lf 1558297154224275530) (lf 1103496269726875696) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3260687) (lf 1044936280431722544) (lf 3260687) (lf 3260687))) (node (node (lf 954848892909928580) (lf 1035922479140667432) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 5033746499) (lf 138000521404464) (lf 5033746499) (lf 5033746499)) (node (lf 131407277777095) (lf 828743704423596040) (lf 131407277777095) (lf 131407277777095)) (lf 3293511)) (node (node (lf 12013887651) (lf 819749696892747820) (lf 12013887651) (lf 12013887651)) (node (lf 114912455598217) (lf 1103472078591655956) (lf 114912455598217) (lf 114912455598217)) (node (lf 7449960527) (lf 8191246156226359771144) (lf 7449960527) (lf 7449960527)) (lf 3539325))) (node (node (node (lf 13221601413) (lf 9329000506) (lf 13221601413) (lf 13221601413)) (node (lf 11879702699) (lf 9150449851752004452406) (lf 11879702699) (lf 11879702699)) (node (lf 8265082710607389065360) (lf 1130514568150859812) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 2105589) (lf 127554355527716) (lf 2105589) (lf 2105589))) (node (node (lf 1302663) (lf 819740900799725596) (lf 1302663) (lf 1302663)) (node (lf 34638576115739) (lf 1116998268758032448) (lf 34638576115739) (lf 34638576115739)) (node (lf 14832804045) (lf 138004280049768) (lf 14832804045) (lf 14832804045)) (node (lf 3391773) (lf 909835988728627270) (lf 3391773) (lf 3391773))) (node (node (lf 85231410240267290920763402) (lf 119852807700520) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 55531042054213) (lf 1103473177297993736) (lf 55531042054213) (lf 55531042054213)) (node (lf 7047274597) (lf 91268592222216) (lf 7047274597) (lf 7047274597)) (lf 3359067)) (node (node (lf 56628540153895) (lf 1008900881242652716) (lf 56628540153895) (lf 56628540153895)) (node (lf 99740291233317385855918090) (lf 1130488178931875862) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 7315726417) (lf 828752500785184780) (lf 7315726417) (lf 7315726417)) (lf 94560953106439))) (node (node (node (lf 40134926016521) (lf 981896878281670732) (lf 40134926016521) (lf 40134926016521)) (node (lf 4362477609) (lf 900825483422728250) (lf 4362477609) (lf 4362477609)) (node (lf 1531287650685304900) (lf 1130512369261789222) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 210014640652350) (lf 114362363281476) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 14026940557) (lf 8265042150715703230492) (lf 14026940557) (lf 14026940557)) (node (lf 4228341815) (lf 9150620998433449492552) (lf 4228341815) (lf 4228341815)) (node (lf 193520556818512) (lf 1130534361507938372) (lf 193520556818512) (lf 193520556818512)) (node (lf 3522861) (lf 8781695128555888640080) (lf 3522861) (lf 3522861))) (node (node (lf 846763051944411276) (lf 109957874253864) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 98531217785703672605851654) (lf 1130517864806744072) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 136904835915977) (lf 8781388844198808289288) (lf 136904835915977) (lf 136904835915977)) (lf 3539301)) (node (node (lf 57727649128487) (lf 7114014772) (lf 57727649128487) (lf 57727649128487)) (node (lf 12249124497688531386436) (lf 16845586458) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 2056437) (lf 111060607123476) (lf 2056437) (lf 2056437)) (lf 126450682626059)))) (node (node (node (node (lf 1204357) (lf 126450682724363) (lf 1204357) (lf 1204357)) (node (lf 26941055131661) (lf 1117004865827602484) (lf 26941055131661) (lf 26941055131661)) (node (lf 5436465223) (lf 2056376) (lf 5436465223) (lf 5436465223)) (node (lf 2040053) (lf 7674728321559367811092) (lf 2040053) (lf 2040053))) (node (node (lf 42334217805837) (lf 1117019160754192486) (lf 42334217805837) (lf 42334217805837)) (node (lf 1387172460461588500) (lf 116554944118842) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 2040021) (lf 1130531061228175402) (lf 2040021) (lf 2040021)) (node (lf 3178761) (lf 8560226089090658467876) (lf 3178761) (lf 3178761))) (node (node (lf 1220629) (lf 1116978477548732444) (lf 1220629) (lf 1220629)) (node (lf 141300197744817) (lf 123152416669792) (lf 141300197744817) (lf 141300197744817)) (node (lf 1892455) (lf 1103509466953613406) (lf 1892455) (lf 1892455)) (lf 3350935)) (node (node (lf 2617548835) (lf 126450683117608) (lf 2617548835) (lf 2617548835)) (node (lf 12101532530700077006856) (lf 1130512367516958732) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 7315742821) (lf 891813890416492552) (lf 7315742821) (lf 7315742821)) (lf 3449251))) (node (node (node (lf 1409359877) (lf 109960491499578) (lf 1409359877) (lf 1409359877)) (node (lf 8707709976289488437388) (lf 1117019159478976564) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14966972615) (lf 16846274670) (lf 14966972615) (lf 14966972615)) (node (lf 1693419988264583272) (lf 12349292570) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 647185) (lf 819740897712701468) (lf 647185) (lf 647185)) (node (lf 9076653869361651925158) (lf 900825485301841984) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9224371956933029675210) (lf 1130531061630828592) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3277079) (lf 8560226095687728234544) (lf 3277079) (lf 3277079))) (node (node (lf 10256632915856606773254) (lf 105557411659816) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 13356277955) (lf 138002668888144) (lf 13356277955) (lf 13356277955)) (node (lf 131407143526599) (lf 8559955857719852957704) (lf 131407143526599) (lf 131407143526599)) (lf 3195211)) (node (node (lf 29140078370853) (lf 94565114003500) (lf 29140078370853) (lf 29140078370853)) (node (lf 15638077641) (lf 1130500273425743892) (lf 15638077641) (lf 15638077641)) (node (lf 7449960527) (lf 8560226073697495678984) (lf 7449960527) (lf 7449960527)) (lf 3441023))) (node (node (node (lf 1105927) (lf 900825487650652224) (lf 1105927) (lf 1105927)) (node (lf 11745452199) (lf 918834386655871030) (lf 11745452199) (lf 11745452199)) (node (lf 1008921229187940496) (lf 1103509463061299236) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 2007277) (lf 12349472816) (lf 2007277) (lf 2007277))) (node (node (lf 1695903) (lf 918820090991296540) (lf 1695903) (lf 1695903)) (node (lf 1414164371814629402) (lf 918844282260521032) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 6510338139) (lf 1103496270666399806) (lf 6510338139) (lf 6510338139)) (node (lf 3162407) (lf 936859785516154954) (lf 3162407) (lf 3162407))) (node (node (lf 711654513434574986) (lf 7114014760) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 117111747289283) (lf 1103478674856214536) (lf 117111747289283) (lf 117111747289283)) (node (lf 7047274569) (lf 108860778528776) (lf 7047274569) (lf 7047274569)) (lf 3277151)) (node (node (lf 88859811120685952419553286) (lf 1116987273641803820) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 8043708269824413548682) (lf 1130496975025029142) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1657385143260479568) (lf 936849886958714892) (lf 1657385143260479568) (lf 1657385143260479568)) (lf 9328558120))) (node (node (node (lf 900799099506311300) (lf 1117009264881107028) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 106114751766673) (lf 105559827677242) (lf 106114751766673) (lf 106114751766673)) (node (lf 14832804037) (lf 1130517866820010022) (lf 14832804037) (lf 14832804037)) (node (lf 17249018049) (lf 127557308317776) (lf 17249018049) (lf 17249018049))) (node (node (lf 1204243) (lf 8265060165114212745244) (lf 1204243) (lf 1204243)) (node (lf 864796144030826654) (lf 9150566957436944203852) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1859683) (lf 1130525565549002822) (lf 1859683) (lf 1859683)) (lf 3375413)) (node (node (lf 8117414155484147122316) (lf 1008918473160097832) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 13893181639) (lf 1103512759717183496) (lf 13893181639) (lf 13893181639)) (node (lf 136355080093896) (lf 7010510420318724866056) (lf 136355080093896) (lf 136355080093896)) (lf 3441003)) (node (node (lf 57727112224777) (lf 954868679756480564) (lf 57727112224777) (lf 57727112224777)) (node (lf 114912724082829) (lf 1130500273828397082) (lf 114912724082829) (lf 114912724082829)) (node (lf 2056439) (lf 6125057704176870785044) (lf 2056439) (lf 2056439)) (lf 136348502523944)))) (node (node (node (node (lf 1204359) (lf 100064886734902) (lf 1204359) (lf 1204359)) (node (lf 11068532859376786292772) (lf 1035944469373550644) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 6375989323) (lf 16443277380) (lf 6375989323) (lf 6375989323)) (node (lf 8121147495) (lf 12349259798) (lf 8121147495) (lf 8121147495))) (node (node (lf 95118293082253) (lf 85765396955164) (lf 95118293082253) (lf 95118293082253)) (node (lf 65424633159703) (lf 119853479051322) (lf 65424633159703) (lf 65424633159703)) (node (lf 16711950549) (lf 1103486374122078256) (lf 16711950549) (lf 16711950549)) (node (lf 3326217) (lf 855785095410728998) (lf 3326217) (lf 3326217))) (node (node (lf 5704687637) (lf 819749693805658152) (lf 5704687637) (lf 5704687637)) (node (lf 9445602264933595545776) (lf 1117019159478976612) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 56631493189671) (lf 5534653800828964536328) (lf 56631493189671) (lf 56631493189671)) (lf 3473729)) (node (node (lf 6644129827) (lf 136347495776296) (lf 6644129827) (lf 6644129827)) (node (lf 14027399367) (lf 1130525561656688652) (lf 14027399367) (lf 14027399367)) (node (lf 892973) (lf 1044936277747367944) (lf 892973) (lf 892973)) (lf 3187075))) (node (node (node (lf 4630618117) (lf 116553870163979) (lf 4630618117) (lf 4630618117)) (node (lf 4228259887) (lf 981884780365168694) (lf 4228259887) (lf 4228259887)) (node (lf 1712209) (lf 1103478676735262756) (lf 1712209) (lf 1712209)) (node (lf 16712016057) (lf 882806692369694746) (lf 16712016057) (lf 16712016057))) (node (node (lf 1187979) (lf 918820090991247388) (lf 1187979) (lf 1187979)) (node (lf 9076653868811560468630) (lf 918839883811356736) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9224371956382669815962) (lf 138001461477438) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3490073) (lf 936853188446388286) (lf 3490073) (lf 3490073))) (node (node (lf 1543675913) (lf 123151745187880) (lf 1543675913) (lf 1543675913)) (node (lf 13624729795) (lf 1103463281693196296) (lf 13624729795) (lf 13624729795)) (node (lf 135805189808295) (lf 7453160220494521352200) (lf 135805189808295) (lf 135805189808295)) (lf 3457357)) (node (node (lf 55528894275589) (lf 900814490185564204) (lf 55528894275589) (lf 55528894275589)) (node (lf 8560226109437932765320) (lf 1130511268542185492) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 131407076245678) (lf 6051198665889813790732) (lf 131407076245678) (lf 131407076245678)) (lf 109960223064075))) (node (node (node (lf 581639) (lf 918844284206678088) (lf 581639) (lf 581639)) (node (lf 16040452263) (lf 981884781036519478) (lf 16040452263) (lf 16040452263)) (node (lf 14698586323) (lf 1130496976098770982) (lf 14698586323) (lf 14698586323)) (node (lf 1941693) (lf 13289062470) (lf 1941693) (lf 1941693))) (node (node (lf 1140957193) (lf 85768618328092) (lf 1140957193) (lf 1140957193)) (node (lf 12953559197) (lf 981894676641169480) (lf 12953559197) (lf 12953559197)) (node (lf 12913153249393756454942) (lf 1130534361105285182) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3309863) (lf 1044957171689521246) (lf 3309863) (lf 3309863))) (node (node (lf 981871590588432522) (lf 981890277923356712) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 954875284611965122) (lf 1130507969201946632) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 7047258153) (lf 6125057697579801018376) (lf 7047258153) (lf 7047258153)) (lf 3440993)) (node (node (lf 819750800901554310) (lf 1116992771199516724) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 981897982089117834) (lf 1130507970141470742) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 958515) (lf 84672327663636) (lf 958515) (lf 958515)) (lf 105562444922920))) (node (node (node (lf 109960827576452) (lf 1117012563684425818) (lf 109960827576452) (lf 109960827576452)) (node (lf 105564995960976) (lf 954873077803057210) (lf 105564995960976) (lf 105564995960976)) (node (lf 1728711) (lf 1103512761730449446) (lf 1728711) (lf 1728711)) (node (lf 3187075) (lf 7674593222366639472676) (lf 3187075) (lf 3187075))) (node (node (lf 3422773267) (lf 8265096193911231774748) (lf 3422773267) (lf 3422773267)) (node (lf 864796144030826654) (lf 1117004865827799116) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 15504007363) (lf 1130534361642156102) (lf 15504007363) (lf 15504007363)) (lf 3506485)) (node (node (lf 4228112411) (lf 981901273039798312) (lf 4228112411) (lf 4228112411)) (node (lf 8486430125394151096454) (lf 16845471756) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 61030211084331) (lf 8560036922513145774088) (lf 61030211084331) (lf 61030211084331)) (lf 3408241)) (node (node (lf 58827831877675) (lf 1116998268757737524) (lf 58827831877675) (lf 58827831877675)) (node (lf 130306155323589) (lf 1130512368456482842) (lf 130306155323589) (lf 130306155323589)) (node (lf 2056419) (lf 6494001592850987663380) (lf 2056419) (lf 2056419)) (lf 1116987274916986924))))) (node (node (node (node (node (lf 548869) (lf 105562444922932) (lf 548869) (lf 548869)) (node (lf 783720904639398026) (lf 109957874253876) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 8117504253868195217548) (lf 16443015204) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1728691) (lf 8560081965106489327636) (lf 1728691) (lf 1728691))) (node (node (lf 614411) (lf 126453166162020) (lf 614411) (lf 614411)) (node (lf 3557187603) (lf 981896874993221690) (lf 3557187603) (lf 3557187603)) (node (lf 2023623) (lf 1130507971483648042) (lf 2023623) (lf 2023623)) (node (lf 3318163) (lf 7010555471708161441828) (lf 3318163) (lf 3318163))) (node (node (lf 14161191059) (lf 8265123215508996046876) (lf 14161191059) (lf 14161191059)) (node (lf 21475369022) (lf 116555346903124) (lf 21475369022) (lf 21475369022)) (node (lf 57731139018789) (lf 1130531063375659082) (lf 57731139018789) (lf 57731139018789)) (lf 3359035)) (node (node (lf 10671579287) (lf 1008926169741606952) (lf 10671579287) (lf 10671579287)) (node (lf 57729796874311) (lf 1130496974353940492) (lf 57729796874311) (lf 57729796874311)) (node (lf 58830516477995) (lf 828759097586614280) (lf 58830516477995) (lf 58830516477995)) (lf 3359091))) (node (node (node (lf 1597579) (lf 954863185889493046) (lf 1597579) (lf 1597579)) (node (lf 97318390243469) (lf 119853881704500) (lf 97318390243469) (lf 97318390243469)) (node (lf 14027448523) (lf 13959602256) (lf 14027448523) (lf 14027448523)) (node (lf 2040055) (lf 127553416003606) (lf 2040055) (lf 2040055))) (node (node (lf 6346382602072256233604) (lf 85768618180636) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 105015777091735) (lf 123152416636986) (lf 105015777091735) (lf 105015777091735)) (node (lf 52232909905947) (lf 1130512369932877872) (lf 52232909905947) (lf 52232909905947)) (node (lf 3162383) (lf 8781505956480817807402) (lf 3162383) (lf 3162383))) (node (node (lf 954848892909928580) (lf 981879282806915112) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1597507) (lf 137999716098084) (lf 1597507) (lf 1597507)) (node (lf 131407277777123) (lf 6051198663690790535176) (lf 131407277777123) (lf 131407277777123)) (lf 3162439)) (node (node (lf 11476983971) (lf 981879282806980652) (lf 11476983971) (lf 11476983971)) (node (lf 128106595147913) (lf 1130488178797658132) (lf 128106595147913) (lf 128106595147913)) (node (lf 1957999) (lf 8560172030501967134728) (lf 1957999) (lf 1957999)) (lf 3441021))) (node (node (node (lf 13221568645) (lf 126453166161978) (lf 13221568645) (lf 13221568645)) (node (lf 4228243495) (lf 8043645207327418089526) (lf 4228243495) (lf 4228243495)) (node (lf 53331750363153) (lf 1103489671851704356) (lf 53331750363153) (lf 53331750363153)) (node (lf 2056429) (lf 96768029491236) (lf 2056429) (lf 2056429))) (node (node (lf 1302667) (lf 1116978477548339228) (lf 1302667) (lf 1302667)) (node (lf 16644513974) (lf 9150566950839874437184) (lf 16644513974) (lf 16644513974)) (node (lf 15101305045) (lf 138002669437008) (lf 15101305045) (lf 15101305045)) (node (lf 3293467) (lf 936856486981271620) (lf 3293467) (lf 3293467))) (node (node (lf 50029725442067) (lf 100062672109608) (lf 50029725442067) (lf 50029725442067)) (node (lf 1613893) (lf 16845438984) (lf 1613893) (lf 1613893)) (node (lf 9076870068535266164902) (lf 7305604282303086018568) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3424597)) (node (node (lf 94569074278532) (lf 8486484153190006341676) (lf 94569074278532) (lf 94569074278532)) (node (lf 58829979607107) (lf 1130531059751780372) (lf 58829979607107) (lf 58829979607107)) (node (lf 7449944145) (lf 104463000387596) (lf 7449944145) (lf 7449944145)) (lf 954848892238331932))) (node (node (node (lf 1122313) (lf 109960223342664) (lf 1122313) (lf 1122313)) (node (lf 35737416605737) (lf 9150593966940080570422) (lf 35737416605737) (lf 35737416605737)) (node (lf 1728659) (lf 1103489671985922086) (lf 1728659) (lf 1728659)) (node (lf 7986733119) (lf 114361960628286) (lf 7986733119) (lf 7986733119))) (node (node (lf 5436219409) (lf 864776897073512476) (lf 5436219409) (lf 5436219409)) (node (lf 4362592311) (lf 109958277136456) (lf 4362592311) (lf 4362592311)) (node (lf 1843297) (lf 1130525565414785092) (lf 1843297) (lf 1843297)) (node (lf 3260715) (lf 8560226106682844512324) (lf 3260715) (lf 3260715))) (node (node (lf 156132597465100) (lf 954873077803057192) (lf 156132597465100) (lf 156132597465100)) (node (lf 954875284611965060) (lf 1103492968507588616) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 8121032745) (lf 7305649318299359805448) (lf 8121032745) (lf 8121032745)) (lf 3391845)) (node (node (lf 22542605918217) (lf 119852807700532) (lf 22542605918217) (lf 22542605918217)) (node (lf 42336231399437) (lf 1130525562327777302) (lf 42336231399437) (lf 42336231399437)) (node (lf 679987) (lf 104463537258516) (lf 679987) (lf 679987)) (lf 9060515880)))) (node (node (node (node (lf 77978150488493595035746308) (lf 119855827861556) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 95668988559498) (lf 954875276826345524) (lf 95668988559498) (lf 95668988559498)) (node (lf 8707854109071898083468) (lf 16845717546) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 958565) (lf 1044936278552674324) (lf 958565) (lf 958565))) (node (node (lf 1663115) (lf 126453166194790) (lf 1663115) (lf 1663115)) (node (lf 100067571941522) (lf 1117004865827602490) (lf 100067571941522) (lf 100067571941522)) (node (lf 1108007568218308758) (lf 1130517867088445482) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 3482023) (lf 8781442902787499622436) (lf 3482023) (lf 3482023))) (node (node (lf 12013756563) (lf 1008892085149630492) (lf 12013756563) (lf 12013756563)) (node (lf 106115691421873) (lf 1117012562409193562) (lf 106115691421873) (lf 106115691421873)) (node (lf 107598678058756990325784612) (lf 1103509466014089296) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (lf 3522875)) (node (node (lf 14966579351) (lf 1117012562409111592) (lf 14966579351) (lf 14966579351)) (node (lf 44535120437257) (lf 1130507969470382092) (lf 44535120437257) (lf 44535120437257)) (node (lf 13355929156955920744490) (lf 8781442887394336833544) (lf 13355929156955920744490) (lf 13355929156955920744490)) (lf 3375481))) (node (node (node (lf 7158066364012550996100) (lf 100064887128118) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8707655931444491223180) (lf 1117015860944044084) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 13893198023) (lf 16846143582) (lf 13893198023) (lf 13893198023)) (node (lf 2023607) (lf 1044936278686892054) (lf 2023607) (lf 2023607))) (node (node (lf 7527046286980775231620) (lf 7822194192156302082076) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 100617327796375) (lf 126450951569466) (lf 100617327796375) (lf 100617327796375)) (node (lf 1558297154224275482) (lf 1130517867491098672) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3293455) (lf 1071957878195994672) (lf 3293455) (lf 3293455))) (node (node (lf 116558702747780) (lf 94565113888808) (lf 116558702747780) (lf 116558702747780)) (node (lf 5570617411) (lf 138001460928574) (lf 5570617411) (lf 5570617411)) (node (lf 131407277777063) (lf 7231790284410349322248) (lf 131407277777063) (lf 131407277777063)) (lf 3342663)) (node (node (lf 15235113123) (lf 819749697295401004) (lf 15235113123) (lf 15235113123)) (node (lf 15638012101) (lf 1103473178103300116) (lf 15638012101) (lf 15638012101)) (node (lf 909415) (lf 8560181037701221892104) (lf 909415) (lf 909415)) (lf 3359103))) (node (node (node (lf 11074183301) (lf 136347495383047) (lf 11074183301) (lf 11074183301)) (node (lf 11879702695) (lf 900819987743703094) (lf 11879702695) (lf 11879702695)) (node (lf 941365585509941392) (lf 1103496268921569316) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 2105581) (lf 96768163708966) (lf 2105581) (lf 2105581))) (node (node (lf 1433735) (lf 8486322014807327686684) (lf 1433735) (lf 1433735)) (node (lf 34638576050203) (lf 1116998268758081600) (lf 34638576050203) (lf 34638576050203)) (node (lf 14832803997) (lf 1130511271360757822) (lf 14832803997) (lf 14832803997)) (node (lf 3440925) (lf 936857586492899398) (lf 3440925) (lf 3440925))) (node (node (lf 85232590831888008332066826) (lf 123151745237032) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 55531042086981) (lf 1130494775062216712) (lf 55531042086981) (lf 55531042086981)) (node (lf 66527500755045) (lf 96766150443016) (lf 66527500755045) (lf 66527500755045)) (lf 3391835)) (node (node (lf 88858040197222780681601030) (lf 9150593961442522431532) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 99740291233317385788735498) (lf 16442900502) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7315726385) (lf 828755799320117260) (lf 7315726385) (lf 7315726385)) (lf 94560953106443))) (node (node (node (lf 4899282953) (lf 981901276059746388) (lf 4899282953) (lf 4899282953)) (node (lf 4362477585) (lf 954868679756480570) (lf 4362477585) (lf 4362477585)) (node (lf 1531287650685304852) (lf 1103492970520854566) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 210014640521278) (lf 127556503011396) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 11879456905) (lf 900805694092541980) (lf 11879456905) (lf 11879456905)) (node (lf 96111964126363120197550110) (lf 954875277900152908) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 23623114832) (lf 1130514570432561222) (lf 23623114832) (lf 23623114832)) (lf 3178801)) (node (node (lf 990878240020267148) (lf 1035937872303685672) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12027736542807803314182) (lf 1130525561388253192) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 136355080093896) (lf 6272640657369000624136) (lf 136355080093896) (lf 136355080093896)) (lf 3408231)) (node (node (lf 57727112241161) (lf 136347495383092) (lf 57727112241161) (lf 57727112241161)) (node (lf 12249124497688531337228) (lf 1130493676758532122) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 2007267) (lf 114359142055956) (lf 2007267) (lf 2007267)) (lf 126453166161960)))) (node (node (node (node (lf 1335429) (lf 136348502523956) (lf 1335429) (lf 1335429)) (node (lf 24741897609229) (lf 981901273039798324) (lf 24741897609229) (lf 24741897609229)) (node (lf 6376005711) (lf 12751642686) (lf 6376005711) (lf 6376005711)) (node (lf 2007253) (lf 8191237155624174780436) (lf 2007253) (lf 2007253))) (node (node (lf 80999653353768227677749252) (lf 136347495776267) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1499191) (lf 116555346772026) (lf 1499191) (lf 1499191)) (node (lf 1843401) (lf 1130534359763107882) (lf 1843401) (lf 1843401)) (node (lf 3211529) (lf 8781695104366632828964) (lf 3211529) (lf 3211529))) (node (node (lf 29139004465171) (lf 1035913683316555804) (lf 29139004465171) (lf 29139004465171)) (node (lf 106115557171377) (lf 1117015860944076896) (lf 106115557171377) (lf 106115557171377)) (node (lf 61029942616135) (lf 1130534363252768862) (lf 61029942616135) (lf 61029942616135)) (lf 3375425)) (node (node (lf 2885984291) (lf 136347495727144) (lf 2885984291) (lf 2885984291)) (node (lf 114912455614661) (lf 1130514566540247052) (lf 114912455614661) (lf 114912455614661)) (node (lf 7315742765) (lf 909828288926007304) (lf 7315742765) (lf 7315742765)) (lf 3473785))) (node (node (node (lf 2483101701) (lf 112159514787898) (lf 2483101701) (lf 2483101701)) (node (lf 1433647) (lf 136347495776308) (lf 1433647) (lf 1433647)) (node (lf 16040714439) (lf 1103473179177041956) (lf 16040714439) (lf 16040714439)) (node (lf 206716307161204) (lf 104463939911706) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 253959) (lf 85765799706652) (lf 253959) (lf 253959)) (node (lf 9076653869361651925142) (lf 900825485704495168) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9224371956933029675162) (lf 1103512762401538096) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3293463) (lf 8781695110963702595632) (lf 3293463) (lf 3293463))) (node (node (lf 12282159251) (lf 109955995041832) (lf 12282159251) (lf 12282159251)) (node (lf 13624713411) (lf 138004682154094) (lf 13624713411) (lf 13624713411)) (node (lf 131407143526567) (lf 5682272789415183171592) (lf 131407143526567) (lf 131407143526567)) (lf 3244363)) (node (node (lf 55528357437477) (lf 1116987273641410604) (lf 55528357437477) (lf 55528357437477)) (node (lf 14027399305) (lf 134702523645972) (lf 14027399305) (lf 14027399305)) (node (lf 7449927759) (lf 8560289124092278980616) (lf 7449927759) (lf 7449927759)) (lf 3473791))) (node (node (node (lf 73735) (lf 105562445217856) (lf 73735) (lf 73735)) (node (lf 12819226795) (lf 8043735279319965663286) (lf 12819226795) (lf 12819226795)) (node (lf 1728595) (lf 1103512761596231716) (lf 1728595) (lf 1728595)) (node (lf 2007261) (lf 127555160834096) (lf 2007261) (lf 2007261))) (node (node (lf 1695919) (lf 954848888547131420) (lf 1695919) (lf 1695919)) (node (lf 1414164371814563866) (lf 9150503904843137646664) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 6510338079) (lf 1130517868430622782) (lf 6510338079) (lf 6510338079)) (node (lf 3211559) (lf 1044946176573243466) (lf 3211559) (lf 3211559))) (node (node (lf 8043492070650799079562) (lf 136347495383080) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 117111747322053) (lf 1130500272620437512) (lf 117111747322053) (lf 117111747322053)) (node (lf 7047274537) (lf 114358336749576) (lf 7047274537) (lf 7047274537)) (lf 3318163)) (node (node (lf 88859811120685952352403462) (lf 900819985864507444) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 927853687049044106) (lf 1103478675795738646) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 1657385143260479536) (lf 1044936278015803404) (lf 1657385143260479536) (lf 1657385143260479536)) (lf 100064618266664))) (node (node (node (lf 900799099506311300) (lf 1035947767908483083) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 864788446912544912) (lf 105560230330426) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14832803989) (lf 1130525563401519142) (lf 14832803989) (lf 14832803989)) (node (lf 17248821441) (lf 130857453863016) (lf 17248821441) (lf 17248821441))) (node (node (lf 1543675923) (lf 918820093004709916) (lf 1543675923) (lf 1543675923)) (node (lf 105565935550638) (lf 1008918473428697164) (lf 105565935550638) (lf 105565935550638)) (node (lf 6913040483) (lf 1103509465343000646) (lf 6913040483) (lf 6913040483)) (lf 3391797)) (node (node (lf 990895282651824268) (lf 112156897542184) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 15503794375) (lf 1130534357481406472) (lf 15503794375) (lf 15503794375)) (node (lf 136355080093896) (lf 7305658325498614562824) (lf 136355080093896) (lf 136355080093896)) (lf 3457387)) (node (node (lf 57727649128457) (lf 981890277923356724) (lf 57727649128457) (lf 57727649128457)) (node (lf 130305886871749) (lf 138001058578458) (lf 130305886871749) (lf 130305886871749)) (node (lf 2023651) (lf 6493992585651732906004) (lf 2023651) (lf 2023651)) (lf 136348770959400)))) (node (node (node (node (lf 1335431) (lf 864791193073483830) (lf 1335431) (lf 1335431)) (node (lf 11068532859376786292748) (lf 116555346772020) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 7449731147) (lf 16845930564) (lf 7449731147) (lf 7449731147)) (node (lf 8121147447) (lf 107762206408726) (lf 8121147447) (lf 8121147447))) (node (node (lf 112710479126669) (lf 900805692213231644) (lf 112710479126669) (lf 112710479126669)) (node (lf 11437512784544503578662) (lf 1035947767908483130) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 16711852233) (lf 1130507971886301232) (lf 16711852233) (lf 16711852233)) (node (lf 3178765) (lf 1044936279760633894) (lf 3178765) (lf 3178765))) (node (node (lf 46732801187861) (lf 94561892663336) (lf 46732801187861) (lf 46732801187861)) (node (lf 1153027620231151800) (lf 136347495776356) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 65428391780423) (lf 7010393326728413020168) (lf 65428391780423) (lf 65428391780423)) (lf 3506497)) (node (node (lf 11208532131) (lf 94561892728876) (lf 11208532131) (lf 11208532131)) (node (lf 128107132035271) (lf 1103509461450686476) (lf 128107132035271) (lf 128107132035271)) (node (lf 7315693645) (lf 1071957875511640072) (lf 7315693645) (lf 7315693645)) (lf 3219847))) (node (node (node (lf 4630814725) (lf 119855827861562) (lf 4630814725) (lf 4630814725)) (node (lf 7449485359) (lf 100062269489206) (lf 7449485359) (lf 7449485359)) (node (lf 53331750395977) (lf 1130500274499485732) (lf 53331750395977) (lf 53331750395977)) (node (lf 9445854497302812360888) (lf 891813891624452122) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1187975) (lf 981870486713958428) (lf 1187975) (lf 1187975)) (node (lf 136902151184567) (lf 9150503900445091135552) (lf 136902151184567) (lf 136902151184567)) (node (lf 15101305051) (lf 134703329247300) (lf 15101305051) (lf 15101305051)) (node (lf 3522841) (lf 1044939579503476798) (lf 3522841) (lf 3522841))) (node (node (lf 18790662164) (lf 6711312424) (lf 18790662164) (lf 18790662164)) (node (lf 14161600707) (lf 1130484879457419272) (lf 14161600707) (lf 14161600707)) (node (lf 9076870068535266394310) (lf 7674521149379438624776) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3490125)) (node (node (lf 94569074278532) (lf 918828889097732140) (lf 94569074278532) (lf 94569074278532)) (node (lf 1663051) (lf 1103490770289606676) (lf 1663051) (lf 1663051)) (node (lf 16040706222) (lf 6272559594774731063308) (lf 16040706222) (lf 16040706222)) (lf 85771235426332))) (node (node (node (lf 1122439) (lf 954873081225707592) (lf 1122439) (lf 1122439)) (node (lf 16040583343) (lf 8486484158687564480566) (lf 16040583343) (lf 16040583343)) (node (lf 14295916739) (lf 1103478676869480486) (lf 14295916739) (lf 14295916739)) (node (lf 1810621) (lf 13960151120) (lf 1810621) (lf 1810621))) (node (node (lf 3288473613) (lf 85769020981276) (lf 3288473613) (lf 3288473613)) (node (lf 12684992669) (lf 981894677043822664) (lf 12684992669) (lf 12684992669)) (node (lf 15101321435) (lf 1103490773510832196) (lf 15101321435) (lf 15101321435)) (node (lf 3326247) (lf 1071984267011932264) (lf 3326247) (lf 3326247))) (node (node (lf 1286173) (lf 105559827677224) (lf 1286173) (lf 1286173)) (node (lf 7822338331541218279556) (lf 1103489669972656136) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 66527500738633) (lf 6272631650169745866760) (lf 66527500738633) (lf 66527500738633)) (lf 3490145)) (node (node (lf 1035923583015338118) (lf 105557411708980) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1679437) (lf 1130512368188047382) (lf 1679437) (lf 1679437)) (node (lf 974931) (lf 91269397528596) (lf 974931) (lf 974931)) (lf 109960223064104))) (node (node (node (lf 1138699) (lf 123154362826848) (lf 1138699) (lf 1138699)) (node (lf 105564995944592) (lf 981894675969933370) (lf 105564995944592) (lf 105564995944592)) (node (lf 1728663) (lf 1130534359494672422) (lf 1728663) (lf 1728663)) (node (lf 3195139) (lf 8560036937906308562980) (lf 3195139) (lf 3195139))) (node (node (lf 5570256915) (lf 954848889621086236) (lf 5570256915) (lf 5570256915)) (node (lf 105015575691422) (lf 1117004865827848268) (lf 105015575691422) (lf 105015575691422)) (node (lf 15504007331) (lf 1103496271471706186) (lf 15504007331) (lf 15504007331)) (lf 3522869)) (node (node (lf 6375596059) (lf 1008922871206674472) (lf 6375596059) (lf 6375596059)) (node (lf 1646665) (lf 1103472078054785036) (lf 1646665) (lf 1646665)) (node (lf 59930564976683) (lf 8781397851398063046664) (lf 59930564976683) (lf 59930564976683)) (lf 3441009)) (node (node (lf 90067113590792198824411146) (lf 918844280247222324) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 114912724033677) (lf 1130514567479771162) (lf 114912724033677) (lf 114912724033677)) (node (lf 2056403) (lf 828753600833699860) (lf 2056403) (lf 2056403)) (lf 100064618266676))))) (node (node (node (node (node (lf 286739) (lf 109960223064116) (lf 286739) (lf 286739)) (node (lf 783720904639398026) (lf 1035937872303685684) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 8707800064226900869260) (lf 16845668388) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 9224480056518695862450) (lf 882806691967041556) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1155211) (lf 7114358795) (lf 1155211) (lf 1155211)) (node (lf 3959873587) (lf 112156897542202) (lf 3959873587) (lf 3959873587)) (node (lf 1630359) (lf 1130511270018580522) (lf 1630359) (lf 1630359)) (node (lf 3350935) (lf 7305703376888051138596) (lf 3350935) (lf 3350935))) (node (node (lf 10403111059) (lf 981870487385358364) (lf 10403111059) (lf 10403111059)) (node (lf 175926223028272) (lf 1117009263874310228) (lf 175926223028272) (lf 175926223028272)) (node (lf 59930162274341) (lf 1103512764146368586) (lf 59930162274341) (lf 59930162274341)) (lf 3391803)) (node (node (lf 12819095707) (lf 119853479051304) (lf 12819095707) (lf 12819095707)) (node (lf 44535120453641) (lf 1103478675124649996) (lf 44535120453641) (lf 44535120453641)) (node (lf 13355938164705535475786) (lf 7010555456314998652936) (lf 13355938164705535475786) (lf 13355938164705535475786)) (lf 3391859))) (node (node (node (lf 1335443) (lf 981884783653765174) (lf 1335443) (lf 1335443)) (node (lf 130304007577741) (lf 1117012562409111604) (lf 130304007577741) (lf 130304007577741)) (node (lf 14027448519) (lf 16443375696) (lf 14027448519) (lf 14027448519)) (node (lf 16712130743) (lf 6493992586751244533782) (lf 16712130743) (lf 16712130743))) (node (node (lf 7526974222789667537028) (lf 85769020833820) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 101717107859607) (lf 1117015860944044090) (lf 101717107859607) (lf 101717107859607)) (node (lf 52232909840411) (lf 1103492971191943216) (lf 52232909840411) (lf 52232909840411)) (node (lf 3211535) (lf 855785096081817648) (lf 3211535) (lf 3211535))) (node (node (lf 116558702747794) (lf 1008900880973791272) (lf 116558702747794) (lf 116558702747794)) (node (lf 4765294659) (lf 137999850315814) (lf 4765294659) (lf 4765294659)) (node (lf 128108608643271) (lf 6124985639985762959368) (lf 128108608643271) (lf 128108608643271)) (lf 3211591)) (node (node (lf 12013854883) (lf 1008900880973856812) (lf 12013854883) (lf 12013854883)) (node (lf 14027399365) (lf 9933070356) (lf 14027399365) (lf 14027399365)) (node (lf 7449960551) (lf 7453376393276635529224) (lf 7449960551) (lf 7449960551)) (lf 3473789))) (node (node (node (lf 10000375941) (lf 9060565050) (lf 10000375941) (lf 10000375941)) (node (lf 7449468967) (lf 864791190724673590) (lf 7449468967) (lf 7449468967)) (node (lf 101553310987325458780586000) (lf 1103490771363348516) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2056413) (lf 12349374500) (lf 2056413) (lf 2056413))) (node (node (lf 1433739) (lf 7822239228152575868956) (lf 1433739) (lf 1433739)) (node (lf 136352328261814) (lf 9150593972437638709312) (lf 136352328261814) (lf 136352328261814)) (node (lf 15101305037) (lf 138003608961118) (lf 15101305037) (lf 15101305037)) (node (lf 3326235) (lf 999906881764573252) (lf 3326235) (lf 3326235))) (node (node (lf 50031738724379) (lf 109955995090984) (lf 50031738724379) (lf 50031738724379)) (node (lf 46734412161093) (lf 1103472077786349576) (lf 46734412161093) (lf 46734412161093)) (node (lf 9076870067985174806694) (lf 8559982879317617229832) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3490133)) (node (node (lf 11544076420) (lf 981879283881033772) (lf 11544076420) (lf 11544076420)) (node (lf 99739700883462732043010058) (lf 1103512760522489876) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7449944113) (lf 114358605185036) (lf 7449944113) (lf 7449944113)) (lf 981870490002604060))) (node (node (node (lf 2751602697) (lf 1117002667811340360) (lf 2751602697) (lf 2751602697)) (node (lf 3288703017) (lf 100062672486454) (lf 3288703017) (lf 3288703017)) (node (lf 14698569923) (lf 1130511269750145062) (lf 14698569923) (lf 14698569923)) (node (lf 7449862207) (lf 127556100358206) (lf 7449862207) (lf 7449862207))) (node (node (lf 9731940489) (lf 9150449837458353291292) (lf 9731940489) (lf 9731940489)) (node (lf 4362592303) (lf 1117002666804543560) (lf 4362592303) (lf 4362592303)) (node (lf 193520556818512) (lf 1103509465208782916) (lf 193520556818512) (lf 193520556818512)) (node (lf 3309867) (lf 8560226107782356140102) (lf 3309867) (lf 3309867))) (node (node (lf 86322065875085) (lf 981894675969933352) (lf 86322065875085) (lf 86322065875085)) (node (lf 1630279) (lf 1130514566271811592) (lf 1630279) (lf 1630279)) (node (lf 7047028777) (lf 7674584199774221926408) (lf 7047028777) (lf 7047028777)) (lf 3424613)) (node (node (lf 57727112241189) (lf 123151745237044) (lf 57727112241189) (lf 57727112241189)) (node (lf 59928820162629) (lf 1103509462121775126) (lf 59928820162629) (lf 59928820162629)) (node (lf 13651122103079349665842) (lf 107762072190996) (lf 13651122103079349665842) (lf 13651122103079349665842)) (lf 6711214091)))) (node (node (node (node (lf 1106053) (lf 123154362794036) (lf 1106053) (lf 1106053)) (node (lf 1417261) (lf 1008918473160097844) (lf 1417261) (lf 1417261)) (node (lf 1695823) (lf 16845766704) (lf 1695823) (lf 1695823)) (node (lf 958549) (lf 7305766418486741418004) (lf 958549) (lf 958549))) (node (node (lf 1155085) (lf 1117019160485757030) (lf 1155085) (lf 1155085)) (node (lf 1387172460461703204) (lf 981901273039798330) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 1843413) (lf 1130525563669954602) (lf 1843413) (lf 1843413)) (node (lf 3514795) (lf 936849888569327652) (lf 3514795) (lf 3514795))) (node (node (lf 14161240211) (lf 9150593952646429409308) (lf 14161240211) (lf 14161240211)) (node (lf 106115691389105) (lf 1035947768177016922) (lf 106115691389105) (lf 106115691389105)) (node (lf 107598678076771388835266596) (lf 1103512764549021776) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3244351)) (node (node (lf 14966841503) (lf 123152013983784) (lf 14966841503) (lf 14966841503)) (node (lf 57729259970569) (lf 1130511268005314572) (lf 57729259970569) (lf 57729259970569)) (node (lf 1941613) (lf 855785093397463048) (lf 1941613) (lf 1941613)) (lf 3408249))) (node (node (node (lf 1089541) (lf 1116992772206690358) (lf 1089541) (lf 1089541)) (node (lf 8707709976289488486540) (lf 7114358836) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14966972619) (lf 16443572328) (lf 14966972619) (lf 14966972619)) (node (lf 2039929) (lf 8560181045397803286550) (lf 2039929) (lf 2039929))) (node (node (lf 253969) (lf 774704904525938716) (lf 253969) (lf 253969)) (node (lf 105015642742935) (lf 136347495776314) (lf 105015642742935) (lf 105015642742935)) (node (lf 1558297154224209946) (lf 1130525564072607792) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3326223) (lf 8191210149419573297200) (lf 3326223) (lf 3326223))) (node (node (lf 1237015) (lf 1116987273641295912) (lf 1237015) (lf 1237015)) (node (lf 5570650179) (lf 138001997799494) (lf 5570650179) (lf 5570650179)) (node (lf 135805324288199) (lf 7305577260705321746440) (lf 135805324288199) (lf 135805324288199)) (lf 3408201)) (node (node (lf 8338730055520019054755) (lf 9150404810258172526636) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 13490495625) (lf 1130494775867523092) (lf 13490495625) (lf 13490495625)) (node (lf 909359) (lf 8781541966586139164680) (lf 909359) (lf 909359)) (lf 3383707))) (node (node (node (lf 13221666949) (lf 136348502523962) (lf 13221666949) (lf 13221666949)) (node (lf 12819243183) (lf 9150485880549023481910) (lf 12819243183) (lf 12819243183)) (node (lf 1008921229322190992) (lf 1130517866685792292) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 2105565) (lf 12349390886) (lf 2105565) (lf 2105565))) (node (node (lf 1695879) (lf 864776894657544220) (lf 1695879) (lf 1695879)) (node (lf 32439015923739) (lf 7822338331533634011208) (lf 32439015923739) (lf 32439015923739)) (node (lf 14832738461) (lf 1130512370872401982) (lf 14832738461) (lf 14832738461)) (node (lf 3490077) (lf 999907981276201030) (lf 3490077) (lf 3490077))) (node (node (lf 85232590957989897477251082) (lf 6711361576) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 97926681079912863791333380) (lf 1103475376321282056) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 57731273498665) (lf 12349145096) (lf 57731273498665) (lf 57731273498665)) (lf 3440987)) (node (node (lf 88859811084653856798556166) (lf 94565114347564) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 120410282221763) (lf 16845553686) (lf 120410282221763) (lf 120410282221763)) (node (lf 7315529777) (lf 828759097855049740) (lf 7315529777) (lf 7315529777)) (lf 94567328481320))) (node (node (node (lf 79791760605864921497911300) (lf 1035944471588290644) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 91880723694654925561987088) (lf 981890277923356730) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 1531287650685190164) (lf 1130514568285077542) (lf 1531287650685190164) (lf 1531287650685190164)) (node (lf 210014103650366) (lf 114362497499206) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 14026940553) (lf 9150485866255372320796) (lf 14026940553) (lf 14026940553)) (node (lf 106115691372719) (lf 9150539935839179931724) (lf 106115691372719) (lf 106115691372719)) (node (lf 15101321425) (lf 1103496271203270726) (lf 15101321425) (lf 15101321425)) (lf 3244337)) (node (node (lf 990895282651873428) (lf 1117002666804314152) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 12027736546106405347334) (lf 1103509461182251016) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 16644907238) (lf 6494001586253917896712) (lf 16644907238) (lf 16644907238)) (lf 3457383)) (node (node (lf 26940786647049) (lf 900825483422728244) (lf 26940786647049) (lf 26940786647049)) (node (lf 114912724082885) (lf 1130494776270176282) (lf 114912724082885) (lf 114912724082885)) (node (lf 2007251) (lf 122055723565076) (lf 2007251) (lf 2007251)) (lf 9060565032)))) (node (node (node (node (lf 1597573) (lf 136347495333899) (lf 1597573) (lf 1597573)) (node (lf 26941055082509) (lf 1008922871206674484) (lf 26941055082509) (lf 26941055082509)) (node (lf 7449747535) (lf 16443228222) (lf 7449747535) (lf 7449747535)) (node (lf 2023543) (lf 7674737328758622568468) (lf 2023543) (lf 2023543))) (node (node (lf 81000833945388945089052676) (lf 136348770959466) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 30239992635415) (lf 1117009263874179130) (lf 30239992635415) (lf 30239992635415)) (node (lf 2040033) (lf 134702523875376) (lf 2040033) (lf 2040033)) (node (lf 3227913) (lf 828759099599880230) (lf 3227913) (lf 3227913))) (node (node (lf 3557007381) (lf 1116978477548781596) (lf 3557007381) (lf 3557007381)) (node (lf 141300197695665) (lf 1117015860944126048) (lf 141300197695665) (lf 141300197695665)) (node (lf 61029942616103) (lf 1103512766159634536) (lf 61029942616103) (lf 61029942616103)) (lf 3408193)) (node (node (lf 2886000675) (lf 126450951569448) (lf 2886000675) (lf 2886000675)) (node (lf 128106595147973) (lf 1103496267310956556) (lf 128106595147973) (lf 128106595147973)) (node (lf 893029) (lf 936849886690279432) (lf 893029) (lf 893029)) (lf 3506553))) (node (node (node (lf 4630585349) (lf 116553870163975) (lf 4630585349) (lf 4630585349)) (node (lf 3288719403) (lf 900819985864540214) (lf 3288719403) (lf 3288719403)) (node (lf 16040845519) (lf 1130494776941264932) (lf 16040845519) (lf 16040845519)) (node (lf 17249018089) (lf 114359544709146) (lf 17249018089) (lf 17249018089))) (node (node (lf 385055) (lf 864776894657495068) (lf 385055) (lf 385055)) (node (lf 9076626847213796245654) (lf 9150485886046581620800) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9224371956933029609626) (lf 1130534360165761072) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3408153) (lf 882809992917844030) (lf 3408153) (lf 3408153))) (node (node (lf 12282224791) (lf 116553870114856) (lf 12282224791) (lf 12282224791)) (node (lf 14161584323) (lf 1103458883646619656) (lf 14161584323) (lf 14161584323)) (node (lf 127008828350631) (lf 82472499068936) (lf 127008828350631) (lf 127008828350631)) (lf 3260747)) (node (node (lf 55528894308389) (lf 864785693166534700) (lf 55528894308389) (lf 55528894308389)) (node (lf 128107132035209) (lf 138001058529300) (lf 128107132035209) (lf 128107132035209)) (node (lf 16040902862) (lf 8781695088973470040072) (lf 16040902862) (lf 16040902862)) (lf 3506559))) (node (node (node (lf 188423) (lf 1035933474257109003) (lf 188423) (lf 188423)) (node (lf 16040452267) (lf 954863183674900534) (lf 16040452267) (lf 16040452267)) (node (lf 6107603027) (lf 1130534359360454692) (lf 6107603027) (lf 6107603027)) (node (lf 2007229) (lf 12752191550) (lf 2007229) (lf 2007229))) (node (node (lf 7600842271574581133446) (lf 981870486714007580) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1414162721943142426) (lf 954873078876897352) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 6376087631) (lf 1130525565012131902) (lf 6376087631) (lf 6376087631)) (node (lf 3227943) (lf 999913478834339920) (lf 3227943) (lf 3227943))) (node (node (lf 981871590655615114) (lf 900825483422728232) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 117111478853765) (lf 134702523547656) (lf 117111478853765) (lf 117111478853765)) (node (lf 8121032805) (lf 122054918258696) (lf 8121032805) (lf 8121032805)) (lf 3375457)) (node (node (lf 127005875298467) (lf 954863182198259764) (lf 127005875298467) (lf 127005875298467)) (node (lf 981897982156300426) (lf 1130500273559961622) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 1657384043480219696) (lf 8560226075896518934540) (lf 1657384043480219696) (lf 1657384043480219696)) (lf 9328607272))) (node (node (node (lf 109960357789828) (lf 119856096428122) (lf 109960357789828) (lf 109960357789828)) (node (lf 105564995961004) (lf 1116998268757737530) (lf 105564995961004) (lf 105564995961004)) (node (lf 14295802005) (lf 1103509463195516966) (lf 14295802005) (lf 14295802005)) (node (lf 141303889002688) (lf 6494001601647080685604) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 1812111379) (lf 9150503880653881835548) (lf 1812111379) (lf 1812111379)) (node (lf 105565935550622) (lf 9150593979034708475980) (lf 105565935550622) (lf 105565935550622)) (node (lf 7181475939) (lf 1130531063107223622) (lf 7181475939) (lf 7181475939)) (lf 3424565)) (node (node (lf 1302559) (lf 112157300195368) (lf 1302559) (lf 1302559)) (node (lf 15503777987) (lf 1130485979237498892) (lf 15503777987) (lf 15503777987)) (node (lf 16644907208) (lf 7453232278088559411208) (lf 16644907208) (lf 16644907208)) (lf 3285391)) (node (node (lf 10920940892388331913224) (lf 1008911876090232884) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 112713566560397) (lf 1130507970409906202) (lf 112713566560397) (lf 112713566560397)) (node (lf 2023635) (lf 828752501322055700) (lf 2023635) (lf 2023635)) (lf 900814492802809900)))) (node (node (node (node (lf 1597575) (lf 900819990092513334) (lf 1597575) (lf 1597575)) (node (lf 97318390292645) (lf 1117009263874179124) (lf 97318390292645) (lf 97318390292645)) (node (lf 6375989319) (lf 16443293766) (lf 6375989319) (lf 6375989319)) (node (lf 974951) (lf 108861718052886) (lf 974951) (lf 974951))) (node (node (lf 95118293049477) (lf 954848888546983964) (lf 95118293049477) (lf 95118293049477)) (node (lf 11437512784544503578646) (lf 119853881704506) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 16711950537) (lf 1103489672657010736) (lf 16711950537) (lf 16711950537)) (node (lf 3195149) (lf 8560226090190170095654) (lf 3195149) (lf 3195149))) (node (node (lf 117108525670547) (lf 864785690750451752) (lf 117108525670547) (lf 117108525670547)) (node (lf 1153027620231151792) (lf 1117019159479009382) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 61029808136231) (lf 7305541231908302716936) (lf 61029808136231) (lf 61029808136231)) (lf 3522881)) (node (node (lf 11476967587) (lf 864785690750517292) (lf 11476967587) (lf 11476967587)) (node (lf 114912455614601) (lf 1103512759985618956) (lf 114912455614601) (lf 114912455614601)) (node (lf 7315693613) (lf 7305766411889671651336) (lf 7315693613) (lf 7315693613)) (lf 3375485))) (node (node (node (lf 9463472261) (lf 119856096297018) (lf 9463472261) (lf 9463472261)) (node (lf 3154468903) (lf 1035927976698921014) (lf 3154468903) (lf 3154468903)) (node (lf 5436448841) (lf 134702523777060) (lf 5436448841) (lf 5436448841)) (node (lf 2056411) (lf 936849887898239002) (lf 2056411) (lf 2056411))) (node (node (lf 1302673) (lf 1008892084880834588) (lf 1302673) (lf 1302673)) (node (lf 12886417590) (lf 954868680830386240) (lf 12886417590) (lf 12886417590)) (node (lf 14832853205) (lf 138001998348358) (lf 14832853205) (lf 14832853205)) (node (lf 3195163) (lf 1071961177267748926) (lf 3195163) (lf 3195163))) (node (node (lf 18790645768) (lf 7113965608) (lf 18790645768) (lf 18790645768)) (node (lf 15235342531) (lf 1130485978969063432) (lf 15235342531) (lf 15235342531)) (node (lf 9076870068535266394278) (lf 8191029983444245594120) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3178833)) (node (node (lf 11544076450) (lf 9150503889449974857772) (lf 11544076450) (lf 11544076450)) (node (lf 50032947060803) (lf 1103496267847827476) (lf 50032947060803) (lf 50032947060803)) (node (lf 131407076245678) (lf 6493920523659648335884) (lf 131407076245678) (lf 131407076245678)) (lf 85770967089180))) (node (node (node (lf 1237127) (lf 109960223293512) (lf 1237127) (lf 1237127)) (node (lf 8781505959783715651750) (lf 981884781439172662) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14295916691) (lf 1130500274633703462) (lf 14295916691) (lf 14295916691)) (node (lf 9445858999802391134396) (lf 14899675230) (lf 9445858999802391134396) (lf 9445858999802391134396))) (node (node (lf 5435957261) (lf 1116978477548388380) (lf 5435957261) (lf 5435957261)) (node (lf 1564735) (lf 9150566955237920948296) (lf 1564735) (lf 1564735)) (node (lf 15101321423) (lf 1130512371275055172) (lf 15101321423) (lf 15101321423)) (node (lf 3457321) (lf 8560172060188781084734) (lf 3457321) (lf 3457321))) (node (node (lf 15944730714125) (lf 105560230330408) (lf 15944730714125) (lf 15944730714125)) (node (lf 918844288368394372) (lf 1130511267736879112) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 66527500738601) (lf 6493992579054663139336) (lf 66527500738601) (lf 66527500738601)) (lf 3514795)) (node (node (lf 1035927981531652230) (lf 109955995090996) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 44535388921925) (lf 1130514567211335702) (lf 44535388921925) (lf 44535388921925)) (node (lf 974899) (lf 93468420816916) (lf 974899) (lf 974899)) (lf 112159514787880))) (node (node (node (lf 106507) (lf 123154631311456) (lf 106507) (lf 106507)) (node (lf 1466419) (lf 109957874253882) (lf 1466419) (lf 1466419)) (node (lf 1827015) (lf 1103478677137915946) (lf 1827015) (lf 1827015)) (node (lf 3252619) (lf 6494019616045590200356) (lf 3252619) (lf 3252619))) (node (node (lf 10134659219) (lf 8486457122796149047324) (lf 10134659219) (lf 10134659219)) (node (lf 1581121) (lf 981901273710936148) (lf 1581121) (lf 1581121)) (node (lf 126459072495778) (lf 1130517869235929162) (lf 126459072495778) (lf 126459072495778)) (lf 3359031)) (node (node (lf 4228112407) (lf 116554944118824) (lf 4228112407) (lf 4228112407)) (node (lf 44535120453701) (lf 1130493675819008012) (lf 44535120453701) (lf 44535120453701)) (node (lf 61030076801099) (lf 6494019600652427411464) (lf 61030076801099) (lf 61030076801099)) (lf 3457393)) (node (node (lf 90068884478223274941366282) (lf 954873077803057204) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 121510062301325) (lf 1130517866014703642) (lf 121510062301325) (lf 121510062301325)) (node (lf 2056371) (lf 7010510426915794632724) (lf 2056371) (lf 2056371)) (lf 100064886702132))))))
set_option maxRecDepth 524288 in
private def p29461 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1a443d6866c8ec73bcc3b14ff599e2122c6854f818bce3e043b14ff381d63fc602480a49fdf1b547f6c79d0dc13ede7db86d69fd701647e74fe98d4a1e6c34e4fe7810e00fc0524fe58b522ab27f1c05f00e63ec63248647007e01040b94f7f884a3dfa343c41d084233b2342c72d01721a1c357467b8da61b6c33d86850d261cac7d84fe18cfe3f7e35480b89fbb17246464fdb81721a94354867b0cfe1a4c3948fb19f6201ba7ecc0b906d61aa47ebc78b0e513f5602c805b18d53f4e11e85c918e633c47e784210db61a14395836e9fa306441064fcf832e073a7e5c51f1f953dfe043863f1efd3f3632486430bfe17cc15b832305e93f2e19583709f9301640e68f6d0322320412a820c9f8f18fc20e84211f8b32a47908ca482b702240ad4fc39e4233ca64cc0f301f23e245f8468998661a2464c8c129e1f010c7874fc18b9233127dfc04100e13ef6046842501ad32667cf8f7304b2018431f82a305fa076c06280d3031e061c015819d07b6303c6068c23193208441098b7e9f733ee405c4fbb8f161ac27dcc6b11f6f1e2c35446899f4e1a227dac0b90d5219fc35881328de31a143784bcb9f6630040c08bca9f6705e40be8be49f6300141b54f558b062f7a5ebc08101062fc2380c0e501c22daa344c2590c92190c34482f905fa0a8c19146c397e605e45eb4689980e303c6198259010e3ebc34486c3030e063c06986490c8a08ac03082110e02021c31f85c9198a32647bf8cc097a3096403087018546076a361c25900c2076c1518c828d1319243228259010e3ebc1158c330c7e0054015868917a202fc0698177031e02a405283db07ba057460680271f120054324864504b23ebc115806101061c046038f5517e632bc65480f90846129c2c183cb0d8605327aac1ef042232640388b66993318fc2c189c717d62f662538c2c97a3096403082fd05463d540388c41193207bc5ac47018c92191412c8faf04561c0417e82a3055e2f62380c0271f1200ac31f80d3031e062c1ed8bd717a22f2c5ef8be50422160c25389c68d1319243228259010e3ebc1158c330d120a8c0eb87011f663ec46414f558c92190c05f8f549f6716b44cb4fb183f616c44a84701925a16c44954689805609640438faf039218fc16f82fd01a6063c1ed86490c8a08ac6068c230b06251431f8583125a254c4c582870c420a7438086890e0e0b4c2538c51042232ba7d7c1a504193eb618782a305e93c7678e826e9f5708e402c80b91ed61aa417f867f05ea1b5c14a81cc9f0f3e1c3694fa984b20ada7d3c0491f4b06740e14fa384de3c740e64fa18f361b4a7cfc6490c8a3e761178233011609547cdc19f04193c261ee863f1e420fdc1f98cfb19d6344402d8413064e0dfc7cb8d15085e138c2728f089f331e6c3924f978826016c0be80b90d521cde33f872906d11b0e36187770e6d3d5e32486431ead3e5631f8f938112055a7c8c6490c860bd47c7c2fd049e0c8a7c6c5ff0be6017c03082b71ec53e2e07380709f13061c7a740ff81fe04e27c3c79b0d253e1615182fc9f070f741e34f818f5e1e127b9c08b1ee53dfe1f983d69efb1a1436d4f7b807e01c27bcc7a30ee13dde15281389eeb1b6c05c86850d59056e31f815a9ee7095410441bf837e00540e34f71875e3d6a7b7c08902b502d605b80b51edb065c0e6415b820e056a7b5c26f01721bb43cd86a49ed3011c0524f678c7e107c20d8f6599f63c846844f638196033417e4f61817e3d7e06082fc9ebb09640ce81da9eb7017403b4f5988ee04a23bfc5d50d1b1a343bf4f57818203b47aac32305f13bd677a8630875701141d54f538f5a1a443cfc79f0c813d4607682789e9f18fc77cc08902b50bde30c8ef885eb0bdc06882f49e4f110c2b18f269e9b0b4c38287070d221a24379878d0e020a3c31981e705393ce679c8704834f069c0d486069e570b6c795468f88da1d1c31a868f0f2d3d2e0a381609e931e3434887ad1e8f18643364f3b8f1e1bd63d186f48d171e443458719060513ae32084eb1e761e827a2c75d0d1e1c741824f43809207027a0c6210cd91bfe3d786fe9e7f139c79ec7431e771e8c3ac46f78dee0c1434587189e731ebc3794f3785223c563208f150ded3cd630586348f131e242f34f338d9a1d163c987448d771a3c35d474b809a0702381c7af0e950a7e3458703053d3cc63668f2f8f261bda796c027005213fa795c4cf013a05c2794c2db0cbd081612a8204840f094c10347798cd2174c3d687af0ef13c9e3188f2589ce114e3c887930eb5112622480c308a53c8e02e80ed00e13c86046842d06760f6a78fc123004e070a78ec6d30f361bb2297c2d90cbd149e1bd85270a5e181a78dc0c9019e00b278cc60d0a223c5e32087671e2b1e4c3d241a38342068c3034f1380ba01c2788c4c708193c3e02e83b700e93c3621484509e170174076807487630ec403a4f0986d2111c392879b0e7d3c1e5b384a716d90f4e046833507a50e562138063072a0ccc1bd4f0580ba109c1cf837a8757017407783ab00e50f4e1f7842507a53c0e32083030f421e8c38b4f01899e0b7432f4eff895619043a58efd8f5e1e7a77dc60b0c66142c3c787658f461d9277cc6331def19ac77ac78d1de71ebc3d64ef18c16187431a4eef850e0b8416843eb8b320faa318c60b0c613bb621f844315ed) (ReplayFast.packedGroup 6 0x40ac2e04ba5954a2faa383c7a30e0d2a967a7810102b62a567878bce94c701340e14a49817e09ea4f5c04d1f49276631d82c88d471c4c35149c7810e03a41128ff0935b17ac38c4981834a094c1064901822e046c48046e78dce00343aa86829057089413c47af849a076a319c6330dbf19043c787a30f41055e3c086de815f02bc0ab82eb105a1ebc0578157105640e481e82df0c92191c31f8643063e2fac5d4815b179e04ec5a280ed00e2211e009803f02ea05623d7c0af02ae40e481e82df0c7e2fac0808f4f031230b41758a5f0cce134c61987af14c520ae175882a8fdf02fc0658fbe8f5f19243238643063e13c4382c25109b11a3e30584570d1d055e0579039207a0b7c0ab8beb108e18fc54f86490c861c140808f4f017e062418e82c50932125c5408079154a01b42698b6c8e0b2ea44f586490c86046c54a8493058a0c72057cc191f221c1452089eb05ea055c4258847015e1fbc3248647174a05bc08b88dc815f19243228fab17ea1e445f987af17da06cc0f180af17de08ac12c8fae8f5f3eac3c88bf31ec23d740268bef03d201c45a04791861e0bd2382c9810e0a06c44e389d88e0b1c143c8898118262fac0c382fd04aa292418781570c92191411589d9135a184414181b31e711c164c089d9165a26040ab828305a61c143d786f3051e06dc53350138c3218ca7c8cf91030e2fd27a6c0270026070a512c7b10e9b1e8c3a64981850e055c4c08a250c220b4c382870d0f5e1c8437987b9051e06dc58e8f410c7e2c2c2698497162528964c08a35144a3d0480987b0944b18fc51284d3092e28aa4c0c62102ae182c4c08f4d0c661e3c809c7a30e0e3d5a7a6c55f145d260630582871e991fbe0ad830f030e3e247b082fd002609740388bcf02623c3c8098b548f23055c3f782870f211fbe0ab89d905061e4616987050f5e1c5431ac26b060517ae3c9879082af254c0ab82eb128a192432182df05c6257c18e893f05060af44cd86190c162fac0ad8bcf0bd60a4437e87210f3218d22f5c6490c8e17ac2fe81130236045c09d8981114e2d1423c8175008a1fba0abc7f10c92191c31f8c1917d6056c7d581871f12055c5e78ba9002605d43f7c7ef1f1604ec5a247438f461d0a820c61105060a4281fc4d71f6940ee1068c84a0730bfc81d9038a07b29d481dc2eb05c6292281cc2e5148140de7e790358a2616da819c283051d405e668841d19b53f060448fc09f9b061c17e4fc18416082401380d11e9d056e0c2815a9eaf0a1c17582d29e1f04ec5d44f0784ba136621585bc838f071c61984d9202d332e305828305a61c143d7878d0c6531065f8858317f9136613081c70d1230cc0578c6103c607a40f58c4116b2332c26c80bf1ead13667878fc0838f02bc12e903309b231840f181e918822d6402181c68f973c1c5a044d99ee63f342f985ff04ba0bf40579033056e056c5eb902d05f20bfc31f891d124a1f2c2de840f086210ac21b84d91ed603946858cff094e2ffa26cc14909b23002819c25d1f9a0bf415785b90be617f429c848d086e16f27e6c25d015e09842f985fd01a6062c0c785c120563f32818c42b01ad40b611b823918b5326602b8c8f1932060409940af84c202bc816900ca05f107c20d9004a05b097480a85f30bfa302c03082a305fa077c0c7902b8a72123280ac18b054a0bf2808c0e71fcd3fde12e85bc9f5704047c44f69817e03147b44f7797522fac0af8b7a938f184481540af815e271c12e82612022071e02e8071018616f2057c0af138e3dcc7fd81c700263e245eb8c0d1f5607a45a247cd80be062c7bb41c79ee61f347c48bd7138e3fec0578c0d1f56071c80a4fab84ba065c05a8faa8f9b271c12e87cd1e3b034c2de47cd804e271c12e8ffb015e08e402c82f905fe06f480a87cd1ed602d620785bc815f271c12e82391ee61924323863f02ee02bc60682fd05f20a5415282ff1ff202247a78157004e006c009810102ea06f47c590151e3a02d24e3cff7138e40b40bb8f4f0202004c044863f02ae017432486471f1605d2816c05d02ee40b40098f771ff140b602e8ff9054a3d84038502b85063ce24e3cff702ee18fc81489c7125a26cc0f4901502922d047a7802700260702814c5a918653fe67fc8bce9fef098480945b580b21aac36c80b90b6a075261ccc391fee2e12812c4ef09c5408e31f8c8b1e42322233fc059047a02e4354867f0dae408a809d00d18661a2431f85fb0be6404c7fd8b4503d240946118f210a8e308428f89978b52265a812c059047a021420e80b90d5219fc36b9025181a409e04582550412083410781911f55409602c823d204716b47e75021832e147c0ea501f80b23db40e9851f191140767db8f6ca0371e2c36b501981f23ed280bc5a9125940560f181e9169130e610b82131871404e02e901100e203bc2e48c28a02319243238013007e010c0208f891f3e2dec0b88c0717522fac0af821703c6226234bc78b0d2d403e31f8b671e422d8a806c6891815402e14a8fb4a013160c63750078c7e1074210900598de3c846354fb580ae3ed279cc28f1e720b4a801c7af0e09400628b851f19ed3ffe06982fc9ffb18fc0468f2107ae2e4c1f98cf09ff703845a24ff982f22faa7fbc21116fd3bf6637851f19d91a7e3ce869e8f0b179c3208efd0f091eb67a9866c8d23)) (q (ReplayFast.packedGroup 6 0x344065819d05d9419614b9013181a41e484a80af20a60a5c8098bd7211a05dc02a906b01721a9c3ce86e1059a41940fe820f2139419683c9095015e0b34829829720262f5c846817700aa41ac05c86ab0eee1c4413280bf01a2032c0c8901320d60bb60ed829520ca0bb284ec265213702fc0688278a133414c14b901317ae42340bb805520f241ac05c86ab0eee1c44354878b0e52099405f80d101960dac289905583be09d414a82ff05d9310602a80b90d561ddc38886a90f161ca4353879d0dc20e0c193836b0a2607740ef8191052a07f482a82ec815f0a5c8099053015e310460143cd8b060f3284bc667191d41ae120906aa12b423483c9053052e404c5eb817701a6034406580c500aa18fc1eb83db07de425464a8c870492423c05c5095a11a414c14b901317ae05dc06880cb00aa090405c908f1839424e2688367212317cc2fe848ca11f1aa43c58729064a00ac02a838320ce0daa846d079084230ca845c3db191542267d68cc6a10f16843c2508584820b34004800b02a20f141014265981e034c06885bd04c9420e0fa83891fb701547ed50778d0a0dba132c2970d123064132829720261a24823905317ae05dc02a86490c8630cc36280b90d522fac606831f0f160b3453a87290b0641da132c265186541f61b4838319d5099602a9053052e1a24809904718322f5c0bb8265181a160c36280b90d521e2c39490778d8a034c06280550c7e16c46118f2107b63084192833506d60e0c60e426597ae2fac1328c0ca0d340645e9426582ee0b3413286e10f3a1a9c36280b8a0c73c846804265840209944a946878d0e33ec20c8d08a0bf3dfc6685047a0e208ec642429781a603442de82968e1f32cc2958ca4860318fc20d841f19a23c846674297852e062c18084238846091c1248c62884731f41228cda860330cc38782970316108c829863f208e31d466b8c010602323c166905f083a10847e1cfc31a01417e1808c8f032e414c600808102ee034c06280550c7e02e435386a90f3a1e2c37087290406160c6808f2107b633cc19283350a3e41a46724301a0a63004040817701a6034406580c500aa18fc106802b0322067c1ed8c511a02079401a841d0b6a02e4289851f0d4a33cc3cd86930601411e14b818b0cce306281dc66719093dd602a8c0b18423074415c51f20d11b6631f86d918311e1e2c18a9e8e1f0a5c0c5842320a6034431f80e101b6038c5f58c19185a30cc6078b7b185241147bf8c0d0db3308c1668583094e2a7a2dacf75039d0a5e14b8bce88470a5c0c68bce852f302c14b85b508451b1631f841d0842417a2dac245053216d4831905317d516d68298beb03ca07a414c824502ee034c06880550102303c415905b032e0b34176870f0e221e2c3bb86d70b6a075483a8c328847108c60c46838b063212211c29b185a302c8298beb0d06420c8298beb010205dc06980d118260c3c60780e120ae303c21190270cfe3032341c0bf01a207a46099047181d0a5e82986d905360a5c5f5429b831e306214bc2ff181602fc068907d01a204bc36c8c2d05fe302c06985ff0be6420c15d9085207603e4040817701a6034406580550c7e0a5c66a80e3082a02e435286a70d521e6c3ce878b0d2619f435f87330dae073c28985c119b6147c6678f2119a2129c0a6815d05360c94002830186f60df4037429b817e031402a800d078e00bc01883dd014e2e3214bd08719760a6c14b903b01f20bfc02a8683039e1b6c3aa872b0d8a334420d84a706011b1606980c50c7e3c841ed8ccf064a107c1b8468381a6034428985c119b6145c66c863b05850c06596808102ee015435686830d8a02e40a680e102ba41dc180800d0e2e0cbc19885e78f461e1c2f35087a07603e40bb8055210e1ad40e6508781a60344842c2470b7a336a841cc0b01a6034417a829520c6091c82b506380aa03e40bb90630d6b1b6c3aa86b502651b6617f8c0b20a62fac14c82450db142060cb82cd20ff083c0fe46d981f205dc05f80d100aa04cc35987770db2418c83ec1e904f6303a830c2e520c1291631f8a4505d629ba2d5c5ab14bd41ee16682eca0f3034c06885bca0ef02fc062802f006200dc5c69077199940ee06880c50322065c81d507787fa029a83ac5130b8141ce64a821f18ad41c61208237193941be29c85c0a0db160c680502f8c7e40ba835c249192941a61c1836aa0cf144c0ee506585fe09ea831c0d1018a3db40e68fd118193d9e2118f669f6f3edc0e950618c7e0b8c51d505f984641667908c20a0a74164829505d8cce325282dcc0d043e301a415c0bf01a2036c603882b16f541660c480d301a230b433390578b7a30ca82ac2ff041e09d2829c18718313eee1278fcc9f373eec3604c3d987a32040458f9aa09f413c601421f833e087a828c0d508a1413e1668c94a09b067c117504b863e0b22824c7130e59411e187827aa08b021c1108208a08709442de4fe99fd202e281ec0490446067c0de502b99020b3464e5013811626027f8c9ad0611087e045821f04153ebe18782ba97a306745e84fa5859a052a7c8c6970d413d7616681fc9e73061c787c24f05f12fd6305901297e73d3c080817497db09941844ba985c60c0a5d2c24b041902be5f5815b015e17fc2f98ba5030e0aec0ad81870312034c06885f30bfa306461686671866) (ReplayFast.packedGroup 6 0x8d406a80c7094e05f4040863f04ca3d0c79083db064a0cd481a9052a15b0e0c058c0b10171414e0be808120a631cc6568cf119c607a4070841f213f0e0c7ed505382fa020402a80e3082a1b9c6358ca5032e07a42da4f4380aa33fc6548c6f01c610540cb81e9206a16d234bc5bd0d2e129c2f985fd086a10c47a1848c8d2f136434b4b958116083400e90528d2f417c1328241213e129c0be86970102015484a8cff01f2038c20a80b90d4a1a9c354879b0f3a1e2c39f86bf0dc21ca436b814b172a170428990ab19da41bc6378299032e07525caccff082a038c06480cf018610d46768387183a2e540fe4265894e18fc6118265011a10c400f83daa13f136484f50538c9219140458209041a035c0cf9052a13f017c34b82650482417c253817d0102015467f80e3082a02e4354878b0e521b5c84f85c10a2642ac676906f0a5631bc68281ed1f9d42ae20a8055070e0dba84fc081094e33fc071817d00aa105405c86a90f161ca4353879d0dc21afc352879b0e7e017c06480c3086a33b41c38c1d03fa2e540a5906780120da260ec0550322002c0cb836b20ce31ba5cac15d0c8e19141078b95014a02ac0258402972b33fc20a8b950126134c2234265894e308c7cb826520451a5e61681470292020402a8c1d0d2e10ec84f823504a2097412b8297190a0c0464e80db0062084c7f48094a153007c06b4697983a0204323863f0c8a41fc046843107ae0f6c1928335081a023c84f823504ba0a5c34b908ea13f417c83f508b8422071a83fc4a718453076253863f059a307400e8019003e0334067820d2115417e21885bc9e87334412e901519813076253814901020b3460e908d0116260412b820d0322067c7cb8ced1e86109c2de505381d608ca7cbc08b04ae0834015863f08620f6a7a1c05519da33fc6378c4b086a038c20a824503ca170428985b4983b0b34132c26517fe3032603c2350b792ffe2158b7984ae16f2132c4a7015e191c31f86451846023421883d707b600ac1928335081a023c13286e7044a095c10646e781021a5e07183871f2d099611a823b01ae08340748c8081631aa434b806e815f0344069905304ca036c07180b116f22ffc7bf85bd015d1b665cd8f7f1a150bb65d08f7f1a210a5e66b8cd5171a129c82f4225991e2e1464684a71efe322a058c26501c20a5c6078bbb04ca036c5bd80e318523dfc61182972026303483c8c330b0618fc60c80b1059a0ca454f8c1d077e0ff454540b184ca036c5bd80e318523dfc61182972026303483c8c330b06038460780b120a62f5c60c86d9059a30b40c68bcf01f20bb4603819d044a3d0a176c055006a0654373820284cb0a5c82980d301a218fc176826517f63c8483780ae99b72fa466d80f905370b340a84265a0f209940c7829b05da18fc83f909f18423c8480b90a7859a2a7c2d98c32a13f41fc83c80d101a60a5c1768265031e3d540c6829b20a6404c5eb817700aa18fc05c86a70f3a1afc37087331866308479090a501f2427c0a850a597b62f7c84283cca1473eb46414265a0f20a5c13282ed0536404c5dd90a11866306431f82cd18422a7c790906d8cce41b2850cc8520ba323a84cc6af017142565f284a717bd0a6e176829701a6034484c818f1eaa0a6c84a906f21393e965f4841d17bd3d567aa82410486333c8378cda9eab404c6428c8920de41aa14dc29b213206340c782ed20a60a5c8098bd702ee034c06880550c7e02e4353879d0d7e1b847d28f2120de41fc850814b000e03e41018f5517d1428684c907f031e427e1668c189f4b2f746448ccf01f23e9214dc29b20f242763628c32853742640c782972026427414d9065a0d6419214dd099213a051c0ae82ed20a60a5c8098bd702ee02fc06280550c7e02e4353879d0d7e1b84399907f18423c84619829b184642142c183c904020f74049820f01562dea84ec2ed052e034c068906f18414266616863f094e42547908c22a12b0bb46104f658c7e3d92847c63f199e335c79084a719a1423681184a7191d4196642824319b52fe61ed908f066a3332176c2ed04ca0a5c5ddcfad18250bb660c829720f2414c8098bd7211a05dc02a906b01720bb48469079052e414c06980d10196031431f80af07b6423c19a8bf885db0a5c8098c0d05da414c14b901317ae42340bb805520f241ac05c86a70f3a1b8435f8265017e0344166814b000e07f41078278971f11dc2504a9587ba0f5a176d053052e404c5eb908d02ee015483c906b01721a9c3ce86e10d7e099405f80d1019603140ae8a9505da3ddc60682cd1882054400380f703fa2eec107804b01490bb654a815d20ca414c14b901317ae42340bb805520f241ac05c86ab0eee1c44353879d0dc21afc13280bf018a41fc16682ed02a242740048007171e07f410780a521320e1c5cc507f852e3da68098c0c952b0a5c809905317ae41e4835908d02ee015405c86a70f3a1b840a382650d561ddc38882ed213a057484a818d152a414c14b901317ae2dec6068c071ed2065483f509d981a301c0ca821503f942560a39094971f0a5c809907920d64234132905317ae05dc05f80d10196013c0238b8518822e3a84ac297202641e483582df211a09948298bd702ee034c05f80d10196031431f8c33181a30b462086d9183a0cd41ed42ed852e404c8358177017e))) (q (q (ReplayFast.packedGroup 6 0x339421b817b0102015405c86a90f161ca436b90452112322483e825720e9422621b817b0102122c5bc8c5b20ff0efc5e9507d80aa31ac6448ca50116095c10681e90322073a822c63f015e10dc271805518460cac1b883690a260e1c2e082571e1313bc6464ce5886e410a1dfc0f905323ed214bcd15077e090c210808100aa065c14b851f1e1216d236cc6d9010205ec1668ce48db3036c07186d899cb3454121863f1e4233cc210808d00aa02e4352879b0d3a339465785c91a163dfc2128a951735339631f8f2119ca345467984210486015405c86a90f161ca482280610d4e1e7437080af049a3264685907d216a144c0ee81910b62080a83ec243001616a410150459a2a33cc210805518ea147c1b74f0983d232ba672c63f1e4233cc1c1838719ca0f4c6854b898a2a2ab2415cc751a2a17ec2f98cf30a8e1a5e28f8aac8cff092c82243bf98ea422434441c1838230b214bc0af049e1a5c17c42658a3e0dc2112d0bf012a0efc0a2c1450019070613280af20fe070433f82251056036c071829704b23f84344482b8382099483f867f044a30cc121808d1ece05f404080550c7e02e4352879b0d3a20ac3448c9d0b9233545c48296952b084c54a482b84ca3d9c040817d038241fc33f82251866090c02a80b90d521e2c39486a50f361cfc057824d193242a466a8fad198908960be808110560934863882b049a0892415d08d048220ac112c6671ece090402a80b90d521e2c39486a50f361cfc34e863f1e4233ec65b8225011a18fc1768d111713084c2128a95952a42fa415c667015e32647b3805501721aa43c587290d4a1e6c39f863f1e4233ec1128d108cff41fc1328f0920fa19fc07080db01c60a5c1278b888cff099483f81c11e1241f4619808d0c7e03541ed8335064a08d47908f6702fa020402a80b90d521e2c394882b049e19fc858851f201920ae1328c3300aa423c631882b199941f6046863f01aa0f6c19a8325046a3c847b3817d0102015483e80b9211b036c071866705d941f633386a90f161ca47b3805520fa33ea784d07f015e3c2407080e317123f8664c8c289e1307041328f091866090c31f907f1e4202347b3817d0102015405c86a90f161b5c846867f21563f841e9842507b60c9485790ad8a3e302a855cf67010205f4619824300aa02e4354878b0e5242b428f90aaa15b4034631467f986631ac33f8ca4a11b09947b3808102fa07047848c330486015405c86a90f161b5c39486a50f361cfc31f907f1e4202bc64c908d215318fc79080af044a427e66782f9061e32fa846cfe119e141760578c6198c6318417c5015852a0bf264cc08d0c7e32627f0c243015e01546398cd5032e147c17e829503a93c26132907f038205f404082cd0cce3c2406d80e305d93c2663e8197048218fc790808d1ece015405c86a50d4e1aa43cd879d0f161a4c39f86e10e5207f47848cb72186084c19a8ba107ee0f62784c63f1e4233ec0468f67015e08946888c99884a03c485483da844b01541c3808d0c7e134c1b48447064a0f741ec41c18c7e41fc79080af0be617f40e082252026321412c8c3985fa0abc246422584ca0704619907f011a3d9c0be80810c7e089461c80d5046a095412583db211e318c64e83350a3e03840f4909f199930e61128265186641fc05790c11872108c11e824705f2317c630c30f18c130e631f808d041a00ac1ec83dd07b610940cf8209041e17cc79085fb0a8e3d9c0be808100aa02e4352879b0d3a42fc85e80a30dcf16a42d68fe5028e2452112c1c120fe09947b3817d0102015464a8c5b190a091c37390c11fc20892373c265192a316c12381c1190a423483f808d0c7e035412783db064a0cd437390ac844b1ac405782fd052a32645e990151905070683f808d04ca3d9c0be808100aa192431f86451e12035411a83d707b60f740158017064a0cd482e9013049a42346438c810dce00dc07082250172023c352822f0f361a7404c81c11871417683f8f0901aa08d482e824b218a431e07080e317132e247bf8caca18b099431f907f1e4202341ed83351ece05f4040805501721a943cd86930cce430e02a8c7d19f632dc67581e9006e0e0c037505d84ca4172784d07f04ca4304784901320b9430604680af01b2038406d80e3044a083400e80d7084a32b48228b989e13099416f842320fe3d9c0be808100aa02e4352879b0d3a199c78450bf8062026285ecb9917062e4c5bf83870a3e07947ed4f09811a0204057863f192a0824106820f0056067c1ec8c5707ba3c2401a8099174119fe0f4867ea177172465450b980aa3db40f48cc1061e32a285bc6671a1142ce2088055065642ca85ac05521670e1c1b550539eda135c33d426584ca30b234bc30f198d135e28985b884cb099421d869704ae096c128823501aa031c253817d010218fc8298f2107ae3dfc1f783db064a42b45c480550b6e144c8588c6b09ae3292858c055083e3f848574b8981c2036c5c450af80aa1ca436b836b0706319c650819703d2073a856c4a702fa020402a82251902408c62d8c8701b600c420f81e92159414e12b825b04a208d406a8055191632a463780e109af07a426b4f4381c2107c28c908289af065c2db851309ae16d2132c69704ba08d406a80c7094e18fc132908f19a233541ed83250dcd099634b825b04a2) (ReplayFast.packedGroup 6 0x410c15d8bcf1866432e14c90c78b062902858c429086633c20ccc25f01b6038c5bd808701c2303c36982cd01b202bc0cc906f20b23dfc614506f80c2093406b4199838210bc0cc505986ce17ec2f990430a8e308c6198c0b0b061a5a369cc0d0cfe2dea176cb990cfe32320ccc25f01c6036c07080b3038201542148c6719fe32b45cc832b0cfe3234166858303321e74393836900d6254a0ccc6bf0dc21ccc0cc425f84be0bb43694a75882e42a47b246d38c7e4162176ca750382097c21782ed0842104c61990a90cf3023431f842f07b60cd41928029003e02bc271904309de090404080af00aa31cc6568ce3032e07a401b838300de1a4c3cd86790da600347b680f9052a04e45f14a758c7e0704057825f085e138c272808d07b60cd419283d707ba3c84176824102f6020402a80b90d4a1aa43cd878b0d3a1cfc3948a7519be00dc83790c11e2232948588ffd04260262858c38d088d3c46046863f07b60cd400f83d70c8a093464c80d701d23c42837c25f011a18fc0e0842f07b60cd479080af09c60c941768241010205ec02a80b90d521e2c3948a7520730efc2418bdc94eb01545d78369070613bc671425f8382097c5908a7520d52c9612d906e94eb0704176825f1642103c166841d078629d4854851c94eb103c16f85ff0be629d48218687164a31f424582990576290253ac2df0c9217fc2f986431842122c15d9039063e29d2590c63f015e103c2718419082615ea12fc2ed048205ec0e0808100aa02e4353879d0d7e1b84399825f16420664835c47f19d92c8612f81c1065a14748548b20983b09342de4b2183820cb41768241010205ec8608197077e2c945908b318e1e16da593cff517c51c3e02a85130b6a07a40f6870e964309445904b2599f6122c5f443bf82f602041df4b21865a16f428ec47f19f50cb6219843719f5097e1768241010205ec02a80b90d521e2c39486a70f3a1ccc37086bf059a070426880af0c7e097c0cc8b310a3a138c3b8832d06d11dc61c3857b89de33fa196c6e10102002c19682030af63bfa28ec2ed048202040bd805501721a9c3ce86bf0dc21ccc12f81990a3a0184354878b0e520b340e080d5085233fc1c38c1d03fa083c85d819b8186035413c4199859a09040bd8081095242142c183c90406212c10083dd0b42001c0ca819b0332083c331814b02ba024c3c28b21164a0124056451d84be16941b382ed048202040bd805501721a9c3ce87330dc21afc16685fb0be6151c28e85219dfa3f9228ec5a50be60d9c2fd8547059a09040bd8081095242142c183c904062ab410085a1032e066c0cc851d164e1e1212fc1c104be14846848437215114861768241010205ec02a80b90d521e2c39486a70f3a1b8435f81c1015e18fc84290b101aa096c2718369070e3dd212fd06b05da0904040817b00aa02e4354878b0dae1a9c3ce86e1059a0704268825f18de32a40cb81e9040607f47e7859509f2161c29087710f461ec4334425f85da0904040817b00aa02e4354878b0e521a9c3ce86e10d7e07e416f81c1210a2ebc633905f04be40d41b850b185da0904040817b00aa02e4354878b0e521a9c3ce86e10d7e07048428baf20bd41ae0e0906b19ca3422835c2ed048202040bd805501721aa43c587290d4e1e7437086bf038202bc31f9085175e319c82f84e304a23dd282fc0af00aa18fc63384e306e2144c2e08f7589de3442633c429086e34425d7c05518cd0bb60bd81c1010218fc5d7808d1e4210bc1eb83db07ba00ac19a8f75181a26047cb820d0416092c1078c210c7e3c84210841319d60bb486180371f2202627bac63f085e02341ed8335064a00ac79082df00aa417c4c08f97041a108c12580b90d4a1aa43cd878b0d261ca47ba90c2a0bf18fc217808d07b60c941de80552046431c394878b0d5202e411a905f20d52ebe8588baf083a308a5d7d0b1049205ec0e0808100aa02e4354878b0e522ebc8098c8b218a432623f8c88a18b404c02a832b218a431e05780550c7e138c1b483871e1143162148c8d18cf0e1c1b44bafa16209240bd81c120fe05145d78c670381430623f8c6a98cf11fc6104baf849202040bd805501721aa43c586d70e520d9c1128c6f1dfa32a40f481cf00160dc2112c08100aa02e4354878b0e5202bc31f832b044a317c13280d509c60da41c38b7f89de31ca132c08b0d4e1e7433e86a50f361a4c0408055041a00540138191033e30dc01a81ef001a01bc07b8383175e3d6463342258656015405c86a90f161ca413241458116020402a80b90382092c10f867f041208341078191028a11fc67686a70f3a19f4352879b0d3a020402a8c49172600d411241458102015405c86a70f3a19f4352879b0d3a2dfc01a90bd18de2e0c1958144a17b015428f81e50b692dfe353879d0cfa1a943cd869d010201546258b7f065600c40a2c145012941fe124808102f6015405c86a90f161ca46458c5b217a3224245907ea17b01547e550b18382411461950ab815e18fc19590ab070e3444857c429204942ae02a8368a0e71aa43c586d7192a022c4c08c7d05be108c057805520e6092c0f28193041a073400e8027052a0a6409c8be8a08b10dc82290a984b616f2822cce52112411423f908da11a33b4644841117fe33c2846c4190826322c5ff8cfea11308ec1228c5ea08b)) (q (ReplayFast.packedGroup 6 0x33ea671c17b081e03540648081086210d46768c6b048a02e435286a70f361e7434e86bf0dc21ccc62483c7000a421466fcc890cfe08245c9820f0131312612280c3019202041ee83df07c6337c5c9867f0096322484080a8970b05ec0408055000a42140378c8903ca087c62441c18102015420983870382410c2118ce319ae05f45c24ce38382410c21183870826020402a817b170b02e4354878b0e520d761b3836906de0c94195905d1dfa34220e0c3870826020402a81c119ae318c0be835d1866108c396c51f20ed0d7606a84130062020402a843119a20cac1ae86a389ae42ca1aec7270e521e743c587330d520f1c05c83e3047e2e3433f8c848383104c040805502f6070421180b90d521e2c39486a70f3a1afc0bd8387082600c4040805506d20dbc0048151059a42b483941c1886205ec06a80c9070e104c0408055033202e412082451846316c195867f04120da45c1820f0e5a0f8c35190be83330154354878b0e5203641b4414582f603540648081004e03cc1068151059a303206cc32b184500c605781c1033200c406c80e101b6038c60c8c0f16f6093c17c808718520c3c2148fd280630d74018863f038202bc0a284e309de11fc67843d19fee30ca1aec14507a242a45c2868906b92e160cc8145038202bc01883d1215230cc20b9013010209341ae82fd052a0abc39f847f19122f74121901887a300c40e080af07a230cc1ae8b8508fe265a5c2c5ff0be6093c17c82fd061e120c15b43d1828a3fdc1aec0310382066411ac47f199d00c60e0863f015e05142718199006208d41e890a90d120d724a8c00506d10f4611a803106ce05140e0808100aa17ec2f983d11866151c2108b7f15161ca43c586a9017205246078c0b0a3e07a44a8457b8a3e3f921e8c235038218fc057814509c606647fb835d89de335211ac031028a066411a90a91f5a30ca11ac387082600c431f81c1015e051427184e50332020402a820118662a2c11a814901721cdc1e842358be60d9c2fd8547170908061c3841300aa16f411a825d04ae32146318c9d032e07a41008369064a0cac82e8cd084031cac3aa86db206a073a018c3670c7e0704057814509c60664040805500623c441268201183a30cc343844704861cfc05c857b0b060d7239fc1411ff230641e4c2af05f90d76195824d00c202bc02a86a70d521e743c587330e520f241b4837107ba0df41c1851303ba0054011802b20de03c4671848f06b9111e809863f1e12138a100c031015e18fc0e0814509c63c446118055028a070431f80af09c61394018824d070e16f4619841301020cac1b487250e521e6c3c5873f0d52111c1e085af0172052424a8a808063066405782010062308c60c824f1fc100c60a290431866108404080af0402405402a81c116fe1ca43c586a90172050c0a487250f361a740a086490c8e0ef482c86d3011e00c404b83c102e223725bfc42106ce18fc05784e300aa2dfc192832b20ba3bf43b8836ea0bb18fc1edc08d07b5405611a8243048e108c17c8c5b18e60c3c04580f11fa73e3406b4b7f884218fc05784e300aa0dc428f8b7e840305148218c33215a01540a281c10c7e02bc27184e503320d9c8218c33070e3f4c1e884210be617ec2a3808104023f921e8c42106ce18fc35286a90f361e2c39f8729088e0da41b783dd064a0f4477e4fd3870e06641b38145208630cc21085f30bf6151c040805506560da4394878b0d523184100c149017208d4123905c828b07042198437186605148588201132f17246524201815e03540cc81c10866427c0a2c199038210dc6198433085217ec2f9814519aa0804656868918e6151c28f81e9132d080605780d503320704214814519aa0be41878cc4828b06640e08437186608040a28fad8d1233062e48c9c828b070421b8429040230cc0a28243070e10bc219840f010201542fd85f30a8e2ebc39b80b9029231862d68fe4975f01546548c6f1dfa07a47e947378d521e2c39486e3870e01546304201833207042178baf040233447d68cc0840340545d781c1086e30cc0a28243070e103c06180d5019e020402a832b0b0608040ee819104061cdc37142018a2642cc39382790f3a083c3708200a02b07042178c23081e02040e0843718660514121805502923f7605c86a90f161ca41c38c6186560da25d7c1990382051421780d5015e2ebc6308cd105f20c3c6604c61838210dc2f984330bf6151c0cc8c3301aa02bc2c18aad0a3e31825d7c199038210dc6198145048610bc20780d5010202bc02a814901721aa43c587290dae41740cb851f2166075480a8cd0828b070421b8199028a2ebc809868919092ebe0e0843708520514619842f0866103c2fd85f30a8e2a241128149170b3f9428f85c918bd0896545822521752a2e11e824718bd2a267ee8c80828b06640a29013214632120a2c1c1086e30cc2178433085217ec2f98547028a1484369825f8c8e191404783e308122a2c2d88a88828b066420780d5010202bc0a48147175e097c0a2867f190a0be41878c82828b070421b8c33085e103c5c2814517052ebe0e08437186610bc2078c8b18de0516123814484bf00c419583e3012e1a843c58729175d06660e080af0bfe17cc16f825f01b2038406d80e3181e1b4c1668b7b010e0664858906f1ffa308c6108c0b0916) (ReplayFast.packedGroup 6 0x1ccc53e8b2d190a333c6198f210866334466b82cf8b06406454f83cb065e0cc4167866107c21e1253ec00520263eb4832808100aa02e41aa80310c7e3f4c3338a7d059a40e62d48a9e94fb323c2198c8886ab3eb40028031010201541c3835502f605e47db8c3317b610bc668832b20321cd43c5872914f90d5600290131f5a4194018808100aa02e41aa86a70f3a1ccc81c8cd7186610bc668832b203140e600290131f5a4194040805501721aac3bb87110d521e2c39486a70f3a1b8435f83550186093403080311fca0b340a88009000e42d40fe8513041e41527f2d013191e10bc7e8c6a90f161ca480990c519150d561c38fad000a020402a80b90d521e2c3948355212629f67e88cba86ab020402a80b90d4e1e7435f843b06ce134421c838701860324002824d00c200c431f8fdb059a310453e814f02a2199c675815d01e603dc19a8bc907b2013c1aa81249fb7199c8394fd1849a018415381df0a260dba7d6c005202600c404080550c7e10dc21884351f6e3eb46678b2f191233cc676857d859a09041aeca9f017215f42c286650d4e1e7435f835d02a13ede0bd817d19ad3eb621880052026020402a8fad017230641208c0c9f5b00141268fa589ae3dd6354878b0e52036485a4c13815e304a002c0af000a304e12782f9061e304a671cfb70171337e0be8c2c8d0708fc7b64005800a30622d5c63f01161a0c43b43d79866338c63141c1989630ca002c005006218fc2ff85f30382103c1eb904319be3c24790848b05763e9428e9007053216aa784c63f081e02bc27184ef19e1337e31f840f015e138c2108f7487af18fc1eb8f671a2a108420e90631e110f5e2079042838305ec002808100aa07041eb9043084602e4354878b0e52146c5bf90c1038200141eb817b010201540579043084602e4354878b0e52146c5bf863f09c613441df84ef164d146e31f80af1eea138a1ebc0310c7e17ec2f98429086610dc63390b119be31ca0e0c1c120863f940bd808100aa00140e09043084602e4018863f0a360d9c7908fad07ae0b348368a9e87af018c05786671a16323c07883d69f5b05ec040805501721a9c3ce87330dc21afc018863f1a2241cc7b280f1059a065c84283c7107e053c0fe83dd0126057410780ab1741146e21180310c7e17ec2f985471e12146c625c51f1895146e353879d0dc21afc0bd8031010218fc68a8b3520e60b340cb8a9f02a207f454e866501fa03ec2ca851b0f09070600281c108463eb478484271a16199c6884fad8bf617cc1b385471fca05ec040805501721aa43c586d701aa0324018863f1f5a147c54e82cd05d6199c6478fd103a93eb60bd808100aa02e4353879d0d7e00c431f8d15166a34448398425216e0b34624ca9f02a215f42c2866506bb03f407d8784838303540bd800501020154218842b086a33fc6398cf10656091405c86a90f161ca426b8370800b0d740028c63038200c46249043186608d4671c63f0bf617cc1b38cdf8a3e151c625c5a9161d31260188081086610dc2178ccf1866334428f832b216640645c2c7270dc71e743994005800a0d762078413082e10448218f64800b07040029043084611fc1ae43d78116092c06b435da08602040bd805501721aa43c58729064a40e4635432d811a0f5a192c055070e0d72002c17b0382020402a8433086e10bc21180b90d521e2c394800518d61b8c6374005810205ec02a80b90d4e1e7439986e10d4a1e6c34e842f086603540648031064a0e1c1968ced18920f2c1e38583000a337a192c08102f6015405c86a70f3a1ccc37086bf0d4a1e6c3498437086610bc018832519da31245c283c6864b02040bd805501721aa43c587290d4e1e7435f8031064a0b344e3d06702a10c96040817b00aa02e4354878b0e5241cc83f851f043e3f6c85981e51895070621d80310102015431f81c119c63fe47d68cd718c6333c0be80631e4233448218423186602e435286a70f361e7434986bf0e664064192800b138e0df482d4ff98c7e10542088fc29f5b338c0e0904308463c247f2863f1e4202040bd805501721a9c3ce873300623eb48408ff920ee05ec04080310d4e1e7435f848719b542061be8063010205ec02a83250016416e1bd851300da16d27d6c63f1e421a9c3ce8733006202047d6905b186641de1e69014a0b718fc7908ff98d4e1e74399803101023fe4839505980aa02e4352879b0d2601bc00185b499c70704018808100aa18fc06480d5081e338c66b8b2d199e05f4790843519a2108c61980b90d4a1a9c3cd879d0d3a1afc370873320320014004800b065e0cc40a89059190a0b3c2c181ff0796198484350598cfe08245c6820f07c6026280cc3cd078e32141f1867f1719271e31f8f2119a200c404080550c8e1914192800500120ca4037814d199a07b40f2815d19b2310c1cb8051138e10241af50158cce34027fcc6671a02323c1e3867f07c62e6a671c1c100aa00c4671840f010205ec21180b91fa63c247f2840f077e199c2438be49fa71a9c3ce86e10d7e05ec0408f6520e642147e94fe598ea3f863338c7c9fa71a9c3ce87330d7e05ec20780c3019200c40408f6520e60f1c16683dd07be0f8c0a78ceb1742057402580a69f5b1a9c3ce86bf0d4a1e6c349817b0062020402a8005001201bc0a881e5059a416a784ccf30cce)))) (q (q (q (ReplayFast.packedGroup 6 0x1542118325017205ec6608c32864b1aa43c587290649148664e8cb70403199c6574199816e3fdc00280b7215206640bd820083330e1c002808100aa066483880b90d4a1a9c354879b0f3a1e2c34986bf0dc21ca41e48001059a318c0f4895100dd0f260408055000a41c405c86a90f161ca4353879d0d7e07e4018902b138d066600281990792422411c8c628793066405b83870102015405c82971f2e095c83a8f74852f020462d81e9206a41620ccc005193a32047cb8296816f00c400280b7202606643448225844a0b3e2e48c32800300c4040805502a20004003806f04ce07f2112c63f205640e465b4199816e0354057843703323edc1e48fb2833310dc05b80d506ce02bc2f985fd187210c4002808100aa089483880b9070e0662112c431016e404c1c382ce816f0e1c1b3843b000a00c431f85fb0be602dc2a385b3044a05ec0be8c330b92327462f8caf0a42147c2178b0f0b062eba290c0d500aa317c61e8a7d0a3e079433d4225800a02dc2d980d5010202bc02a80b9044a1aa43c586d70a420bf4619829520424032290c005016e16cc11281f90102015405c83670be617ec2a3838700622a24545886b18ea318c63e842f059a1cdc2904a8b86ce17cc2fd85470c7e317c8158cb70a3e2a72544c0050b661c944358fe118c521ae04081e920b2147c6194725993a199c65b45b3951630ca112c6450c92001406a80c9087602dc3518209041a067c119802b06ce020402a80b90d4a1aa43cd878b0d261ca42d98725087208948558d088e4b0d9c31f83d907ee172486146a3951232522d9cc5f187a32dc0c990bc816f03541c38005015e015421b85b3016e05f47db8c75195e0be417e81e905fe0a543519053191d1a8e06a80c9041a08240c8820f1f4516ce00286a303f216cc816823f18bd16ce35180af01aa16cc17e829505f210c4040805501721aa43c586d70e4a42e46374725810201547ee46a381aa16cc21880c9070e0014040805510d608340cf8b2d166608e46378c37006a07bc03786930f361c943514b3381aa001402a8c5f195230f4195803503ca01bc349879b0e4a0da2596c0d501920e1c05782f905fe21ac104820f0862015405c86a90f161ca436b8a7d0b723dac28981e9216631ba53ec0af01aa0bf414a80c918be30f40f28fc890d7320462d823903d2135c82c4771859a252a2d9c43101aa03241c38005010201543b885b3041a067c14b8c63193a310c11c81e9006a02c214bc387000a020402a9089052d1dc621880d5000a020402a90711f4a02e22d9c431059f001404080551902321411d8297833202e2002c031015e18fc0028061049a0a5c20782cf0b7a3d9c619841d065e03c406b85b310ed0cbe31f8d0b19fe3c4427142cf881e18fc209841708223fe47b284e3164a3c446764297800a0934057832f059e0014126901300c200c4057863f052e1dc42de8c33181a30a40788c9901ae21dc2c18c228ee330a42138c208e7f335461980f1193229f406b4331a1620a6c19884470a3b199c3c3444799aa109c6674331853634442138cfa853710ac21a8cf0852f0b3c002824d20260204057829b05fa0a541578331208630cc39f80f921260a5c22382431f690cc614d8005015e093417e82af059e404c018808100aa0cc46199093052e10a42178c8d19fe090c28e473f85360014057824d05fa0abc16790130062020402a8be317a632641218bdf0a3b02e41aa86e30d4d0cc61b385f30bfa0cc214dc2cf000a09348098031010202bc02a863f0a3a16f483280b90d4e1aa43ce878b0e661ca439f886b05361b642718f111fa21dc4195835520bd21ae0408055000a404c12682cf0a3a16f483280b900c200c4057863f1fb60b3441f866701ae03c4688451d859e0014809808100aa14742be9065017221ac66a842919ad21ae353879d0e660b3c2be8005202600c40408fe50db210a42178c6706aa33fa2bec4370856342a28ec2cf000a09348098031010202bc02a851d20ca02e4353879d0e6615f439fcc8519aa30cc64c835519a115f6040805501721a9c3ce86e10d7e030c1678005049a0184018863f1fb60b3454f8c4102a2199c3328ceb000e03f407d8b351a220f4c0fe90b70b2a16143c2451d810218fc218842b19fe3354599857d19190d76166835c859f001412680af059e0cbe0bd873e859f0b3c5dd8004859f0cbc002886b059e42a428e8235846a335a53ec5ab19a114768098031015e18fc3c384e30a3a3c4486482cd153e160c83547878c7e33cc6478d151e420b343c38d00859f020402a832f000a09344358f5501721a9c3ce8733202600c431f8a7d183a2cb46428c33199e3c841678cd090d70cbc00290130062020405780550c7e0e1c5fc886b20ca02e4353879d0e660a6c6428c3319ae0d542718f1119a10a6e354878b0e521a9c3ce87330d7e00148098031010202bc02a863f0db2138c78883691fa2002414d46d98062020468a8c8f0db20d546804bf9865e0014126901300c200c404080550c7e29f483280b90d4e1e743998c1d190a30cc1aa8cd1011a2fe260ec667186529f6197886b983a0012330c3e310d50cbe0028bbb065d0f8621a8cbe86ab0cac1e64297852e323a198c43709190cbe1aa832f02f63edc2198cce865f0d5400290131f5a4194018808100aa18fc05c86a70f3a) (ReplayFast.packedGroup 6 0x82c66a8ccf18c630cc79081e919a23f3c1e6851306520e54666420b806200040fc833108460b3c040863f059a2a7c0a8800703fa084c7fe820b201231f2105c2cf010200c4166815101e618fc41e80af00aa07a47b68fcf052a16b409c8cda8383066400082cf0102015406c842301721aac3bb87530d4e1e7439986a50f361a4c1008005006202bc31f81c119aa333c2238c63190a3c845ca81e919a203041058395199a00dc194806f078e0df41ee844b08fe139426d8cd6841702e4353879d0e6617ec2f985130a7e16d41ce83e08383066406c81c118fa430414d41c183320b3c040805501b2108c100803103d2082c0e085ad06ba33ea105c19901b200c464a9023077a41fc28e41c1811602e4352879b0dda338c2da829503224184105820f04dd066600082cf0102015406c842301721aa43c586d70d4e1e7437086bf0d4a1e6c349820100620d9c0cc81c1052e0b346318c3303d2147c7e742978be617ec2a380050062020431f8a9f107e05440a78a9d000e03dc0ae85b103fa2f24861820f0426013c5d0826581d602920e0c5f301b217ec1b38547006218fc13281c118c50996018800101b20664167808100aa108c05c86a90f161ca4100829718fa316c1328b7f0537199c63a426581aa1094132832b18dd0a5e0188005000203640cc85f30bf60d9c2a382cf0102015421180b90d521e2c36b8201015e07a414b829b172a03042f985fb06ce151c018863f189600c4002800103320d9c040805501721a9c3ce87330d4a1e6c34982010c7e146c8618d1507a63d0c6848d1906560ea41e8429b86ce18fc64a901f0a3e0bac54e42978062000406c8199059e020402a842301721a9c3ce87330402032406a8429052e08341928208852f325481d86d8833317cc2fd83670a8e18fc6398c4b1a21036600082cf000a020406c829b052e41c41e485210332318a290c08100aa02e4353879d0dc21afc000829b04020014018863f059a20fc0a8814f000e05740fe820f042608445988520879300041678081000a0a5c83880d905360664639429780020b3c06c829b052e2de464242978792000416780d90536080411d8b792046316c14b837d0102015405c86a70f3a1ccc000829b000a00c42de85b701821c3c1f0c44d00163e0a167c17b1831036606c82cf000a41c410080310102015431f80b90d4e1e7435f86e107c2318c166883f02a2053c003815d03fa083c10982110a432e0c7f98c3687c31aa43c586d7085601540f49036859f080400080310c7e31cc1678cd481b30804018808100aa18fc1e4842b17fe301c642817b01720a5c353837d07061e74643873307a603642de8c2301820f461e383dd08990f26100800118e6323466a82450116095c106820902f60c960c8820f064908060008005006202bc31f8cad04020f2465b868918be0f4465280b7084e0f846408583131607b4659839d00da2b721f0c25517290f463448c5f196e192431f85fb0be619141b3851f0a8e2c3c54e898903ca0f440fc858303f632a44e28f7f045d0f46640825518790f261008001000a32b42d2842b07a1080600283c90402001464e817b010201541e48cb7049202e4354878b0e521a9c3ce8733000232b4057863f07c2404c39290af0db10f8665b8cad0a4210a45bf43c9800a0004656842b215200040028cad085632740bd8b2b0062020402a863f211202e4353879d0d7e0f2465280b716f211fc640902b189232ba1e4c005193a05ec0008cad006202045ff8c8120560f240a8814f070603cc07b815d19422ecc02784770249000600280310c7e17fc2f98001081e104c20b84111ff23d9453a8ff7016e16cc790848b19a231bc1f090448b67105c20984111eca00c431f8c6b199e33b40f48f970ee230321f0c2bb17be0e5e166829914750b3e0f48770816f18fc7e24001800230cc2e480b6844b07a480640b7816e001400082250d1230cc4cb85b30102050402a8c5f059e02e40be86c3091632ba167c0af00aa1a9c354879d0f161ccc36b82cf1902022c12a820d05fa30f40c8829503ca0732167c63f1e4232a401880810b060f341e5898b065207b421f8ca119660e5c56e422580020b3c112435d890e0efc5f443258102015405c86a90f161b5c01881e91ed6073414a9060844b001400080b7040332746528cb708fe0802000c0b7015e000412e82fd044a42a415183e0844b00141128ff7015e097417e82950102015421b843518d633cc0f4823902fa409c05c901d1911089665284351fed000605b80050062020402a863f044a000480990a9208e10dc21884351f6e2cbc6768cf3199e0d746444001816e00040bd81791f6e333c2458bda800302dc1128325000a02040008c6316f208e40cc8c848003020402a80b7044a08ec05c86a70f3a1ccc37086bf0d4a1e6c3498325000a00c431f85b70e6e0b3400081510012001c21f870f078e401239bc0b7044a0c942db85130b7a095c040805501721aa43c586d7000a41f414b852b0722324a192c0050102015406a8437086a3edc6358ccf048a07a405c86a90f161b5c26b8c6b00aa3f3c83e4225800a020464e8ca502f610d45bc8b251902317c8448199832e2cc205bc005006218fc2fd85f306ce066405b86891866151c2e48c4b18bd02de0cc80b7202600c40028224816f00140cc80b70102)) (q (ReplayFast.packedGroup 6 0x3b406b808708120704668908f19aa19845c641c18c7e0b3440d883f109620d484a83c1053231ba0ccc5ff0be60aec000863f169a2cfc5ad87cb072d054638282510bfe17cc15d80010c8e18fc3228b51190a322c62d8bd300ba03b414c80b7086a035c043882d104e10241e08820816f17cc2fe8ce50919001e606800717d602dc60c848b06ce2fac61981510cce06620a8c2cd091618fc2c18bd9153d02de2f985fb0a8e02dc076805f02a233446318ccf18660f5c28f858302fb2ab40a389151f6201c20a8c5f30bf6151c166815118de33b42bd8d0882a3120c0a2c2cd01fa160c333882a81fb307468a40fb876e15c205bc0010c7e17ec2f98b4d16b62d9c5ba82cd0b062a7c3e5848b0a8e1a5c5b1400797d6410c3828c0d00ce2f5c2078437086a02dc60c8c23185a0b347ea86430c8e13c431f84a7000e2a643ce8727184230a4195844506d1001e37086bf094e0b3400381fd0406054433285950b0a03f407d8b230f0901ee022807a81b300fc7c5406780ce090411f8c6280cf019c64240b7886a3f542078bd701721a9c35486ab0f3a1e2c3bb86bf0dae1c4460680b701b103de2538cc681b3030c128827a800f001c0cb815118de129c63a40b7886e030c02f8001016e0a5406c80f716810366061805f000203645ad80f780e2004c09c40d98186017c00081390026051403887ca816f0bfc21a8fd501b241ec05b8bee81b310d47ea8c63016f09440cb84d703a902be79c8fbb061e0ada055c0ab17d1000600080af154900060008bea816741c48238c808157160c5e9406b992a147c62d4067848a316a018cf990d2500260bf818317ca056c600400580aa021434290b2800300040708c0f182600040708c0f015602bc018800101c2036c071800900ce18fc05b824d193200146198cd10b06262c0408031000202cc0558009000a30cc07180af016e0934030873f088e038406d8067193233441aa87350f161ca4195805500d60da205bc0ab015e00c400080e101b6038c00480670c7e00145c68c3318c63dfc6688583016a262c0558009186602bc018800101c2036c0718067171a3dfc66885830c7e01ac0f68add073a336205acc63186618fc2fd85f30a8e333c28f8b0e800b18fc0188005015700040708c0f0002036c36940678c7e17ec2f98cad19aa344417682cd0cce2a7c68585830b6233fc54e8f21085e0cbc2a34009801210ac821800101c202bc31f803101c602ac0028c9c8013000407180db01c200c431f8cad19aa0bb4002c2cd1296019c000c031000a002400080b518661a240be900703d2036205ac0010012103c7fb4001801200c431f80f7016a429c00480b51ece000431f90171866335c79084211e1102d600480b704b602d205bc009038202dc1808234816f070400280310c9217fc2f98643016e0c7c10082bb0916308205bc20b0c7e00c407b82cd016e31d40f4894a8417002405b902f03d203dc16680310c7e252a0e0c1c1016e03dc004840f015e18fc20f820b204a335a105c009083e1064000800500620b3410586791641082e0fc86490c7e19146808f7f045e2e6c10989b0838303dc004840f000200c431f85ff0be6335485482cd18e607046788f2119fe106c5938ff505320aec51d41c18012103c85480010832107c67f86791a1502de004840f2152001464e80f7001200c432485ff0be6190c0e08ca5016e106c657848b063e0aec100d061148907060048001000a106420f8ca90cf232ba07bc00901ee42720ccc63f1f8505f67e38cb681ef0024606840f16f102ae6568c8104ae2e52004c0050062080400480ab1866089406cc63f0b52262a055c00904ba000405782fd040202ac11b80d909b20a540408c73055e2f8c07c81791f69036610080ab046e02bc004825d05fa0a54000808100aa07a47b686db0eaa1ab405c817d0afa16f2055c2010002002412e8f07015e0bf414a82f905fe0154646808b13023dcc1068c73041e06440f482391f4500261008001000a00c404080550c7e0b3c06c9013208e02e4353879d0d7e1b84399819903820a5c07b8cd51866333c7908cd10b56160c1e683cb0012002c1ee814d03fe05741078213171a03ac05540f78662411c16780810c7e0b3454f883f02a2053c105800701ee03e40ae81fd041e084c1088ffd04ca429433385830f0e122c67642978382066400082cf01020154100800501b2404c82380b90d4e1e7439986a50f361a74018863f052e3354619835519a202347bf8425152a2e3214bc1c103320004167808100aa080400280d92026411c05c86a90f161ca4353879d0dc21afc018863f059a2a7c41f8151029e002400380f702ba07f410782130422082c13285b106e109965e48ba118ae0134132420b8c7e2a7c2d48d10838303648098c8301b2404c64282cf0402001482380310c92190c0e09061063e29120e0d01301020a54153906883330004167808100aa080400280d92026411c05c86a70f3a1b8435f825b0332070466a842b0b822c94289852d199e420c66c41c184b6000401880810c7e0b3441f8151029e001c07b815d03fa083c109821109b22f045cc8c4f2152013406180a48333096c8098c8d0856170459285130a5a32248418c9281b3000416782010062020402a863f01b2108c05c86a70d521e743c586bf0dc21ccc36b81990382) (ReplayFast.packedGroup 6 0x3452003cc23000e002460780fb0292053e000806b16890526844817b0102302c61986c516f6016406e80b9077e1aa45e7878b09161ca47e58c2081f7002407e40a59f7e3dda004cc23000e002412b8f1d0c8a19240458257041208340cf82330322009c00e80a5086e035c0738144814b303c0a280e701ae10ac21a8fd5181602040bd908901221aa43c586d70c86192418f85ff0be603ec15d8201094e029462881e3039903ee040817b21120244354878b0dae135c0ea82950271002683c8008816f0e7c03a400998460024215863f204a001c0a2806b016b1924322822f181a0b346078bd90c7e26c41098b7a80130024605407386fa01ca035c03f00ba3e2a004c007028a0174844863f0012039c01f806b086e138c24a807280d7039c02c817b01023034166819701221a9c3ce86bf0dc207f41078fe700d605740a7814b01f24252048cc29082202e40728c0e80d700fc07380870c8e19147f380a91fc60ebc20140098c92001c32385ff0be6191420481710012120c15d80b480131924322822f0c7e30341668c2d094e235c54289b101262dea003cbeb1832002400380d1018a00042ff85fb0be603ec0358b6718de342404882bb17be0a6405b8c8b041a00ac165853f1a0a3c142e28cfe816f342416685a91481024607d806b1a120524003406b81f6002400380d1018a17ec2f9806b041a00ac04881990289024600380d1018a01ac106802b0412083c33f821f0be603ec004808102ee034c06585fb01220b2c29f83a306f501ae00385ff0be605f415d80fb001202fc06580b700d60e7c0a885ff0be60aec05b86490c8e05c460682cd1866160c46e81c18fde3dda035c0b7017e032c2fd85f3016a00fc14d853f181a0b3463085fb0be614fc322864718fa2fa468c8299147e01ac2018553073228da0ccc2cb0a7e3c120bec007031a03ec07ecc2d0cce03f207dd079000d02d6323864508123034166822500d718fc5208a3b078228e2004cc190be6001c06990430bf6151c2ff800918de342477e817d01a6410c0a48d08801302d400380d3208617cc2fd85470c92191c2ff800905760664035867f02e2089400081c1040631ac5a6851501f631e2101c1c1028a03ec80041c18c7e28fc52e8147119905160008b4480d717cc2fd8547016e01ac07d814518d6316c63c82cd0b062e220ccc5f30bf6151c00086490c8e18fc5ba8c7d17d233ec07d82991a32146451f8a5d209e051c33f8171119902d62f9800701a6410c2fd85470bfe02d46378d091dfa05240bec2bb17be0a642d48a688293063480a40b5800e034c82185f30bf6151c2ff8009057602d433f8c3300d6302c0a2c29904160b345e9406b80d60b3486340b780022d4416681c0816b17cc2fd85471866302c3228647081208d410181988013001c069904301a203140c68149028a02d48504007801200040038b40816b05f41064009801200045ad800781da001c045824b016a0832004c0810012001c045824b041a0074104820f0cfe087c0bd80b704ca097c14b42cb81da007400a829b874a01d214bc00101222d9a132c0f1084e035a12fc0070116092c106801d016e005407680d706e601d2048c00116ea10745a68059012108d614c8be316ee0bac12f41998c7e066452e42038a3e33c45c983e30b62294a0ccca690782294205bc08102f600243438fd5000e022c125820d003a0824107867f043e0664101817d016d080e078842901ad066600480070116092c106814902fb03b405a414980022dd43338b6c8013001c045824b041a00040a480c3001202d45a04009800e052421a80c30116092c1068001001202d45ad4149849616f2004c08100121c14003808b04960824107820d0cfe087c0fc8fd52086423406180b5016f00040488b66816b0074055c01500e102460008b4d16d62d2459c824500720f8c06f80679fd20262003c5fb0be6001c0048beb02f605e47db8cd118c632146198bdb0916160c2a38ccf016a147c0a48aac8013019c5fb8ce50011019e6728fb6800f2f5c00380b717d606640be8c190bfe17cc15d8067059a02446378bdf1a1201640cb80f9053229042d886b503a9024616685ff0be60aec033863f038203b40488203153e02ac2c1829918f9080e16681c101da024423f80a5894e425414c8c7481230b3431f8819103628ec52083c30156160c1e280f918fa065c1df81330d661ac43bb878b0d021b94360800d03fa052c0178091041e05740528ba082fb066405b8beb0be600042fd854704062d6c6688c63199e30cc02e80ed0a3e160c0be80b4840717cc05b85fb0a8e06645f585ff000e0aec166820318de2f7c6848efd053228fa101c199016e2fac16685ff0be6001c15d9091038208d42148202846b03b402e863f09c6125403c420b85322f745f480ab0d2d080e166863f04062a7c51d8583041631f2101c2cd0382080c112cc0b04170a645e742038186033c2f985fb0a8e191c3228a41147e160c1e08c7d19f628e428c84090806346401f83b0838300045a68b3f21962dd20ccc0b717d617fc2f98007057632146458c5b17a6325414c806b08fe425a0a8c03f00e901ae64a8b290c7e17ec2f98c890a8e01ac51f8a5d14d20b2c25486630afe15e43c240b797d6001c0a880b700c60d9c21a847f0e0a09442ff85f30576191c31f86450332))) (q (q (ReplayFast.packedGroup 6 0x20c2c646ad8dbe3cd22c6c4f70b1912c622b84b08d5709547e644038cb6197420146a9898208d2353c0e301b603846e846a586560e24351c36b0d2f00c40374689806e03840fa838f00dd1a1e26481748d07061408381528d03168c205467f818603042de467d849e09e233dc185027100ee06f803b07d2026233cc1531f26043c1124665806a01ba331c4ff0c0d1986266865e8c8302fc17c433f876a01e219ec33f067a181a31ec427043d17f621483b508a1170609484cd02e116d6078827a862b0c5432f45b38996197a1b4c32706d116ae19b83608b0b10dc12e451b85fe146a2bfc47706c115f60d181c28897109c225457b8c7615da188c311059115e6188865e8a4f400c3cf452180560d7a12ec25d0b7d147605f82fc85db01bc7c382ec8a370a5415f422d864e0daa0c5c18b015d08a6116865b045114462cb83208a1f097417c450d9e2e0dc2285c0eb07fa02a2284c33306c1136e01381c489af0a9415f4339865e0f14182433786720cdc30344bb84ba0bea25cc39f09cd0e5e1cb8324857318b415d42b1856217e415c405781f2015a25bc183207d019e03f8066896b01642da44b380b2338a254c61d1995122e0318526800b1064002447980b619ea237c0831eb911b60268f1e88d701fc85f444780021f2a037c05500dd10d6306850c86e31834287414b8102052a04cc07f013107fe04181fe829b02040a6436d80b60db21b5c05b06d5025603f809486d3016c1b4436f80b60dc20eac05b06dd074602c81d083a701640ea41cf80b2073a099c05903a5015e02b8132878f02141e3409780fe025a1f5c44107d50a4630882908527184414944238c1e11ba207c60f08d90a3e308828e87c3183c23543d98c1a14421ebc60d0a110f56306850a87a71e4c3c443d18f261ae21e6c7930ecd0c863d1832087971e8c36543c98f361cc21e2c7210e3d0f0e390870c877f1c8437e43b18e421baa1d4c7210da10e9639086bc873f1d7c3ae439d8ebe1d421ccc75f0e8d0e5e3af873c872b1d7c367437b8f021dd21b9c7810edd0d763c0873a86ab1e043b4400d8f3a0032198c79d0e450cbe3d58640864b1ea432043218f42190218cc7a70c810c063d28640801b19f400642ed80b21a0a167c0610f5d0b2e3089032840f022c103420581160812056c087015902a604380a883b701840ed429b811a0f5214bc08d07b1078603081e083bb01840ee41df80c2077a106c08b04190826045820884cb18fc25a425f8c7e12da11ac63f0971089631f84b2843f018c1bd413980be04e203cc05d00f1029e04380a68417185423c407580ba01d2101c6130c790556044815482a702240a9415981120562100c63f097500261de800883fb022c5d241cd8002403a0e0c0431e1506660008b6c82fb00045b5417b80022d9a0bbc00116c505b60008b5e82d700045aa415b80022d4207fc001169903f60008b4881ef000459f40d980022cf205cc001167102de0008b40816b00045b840af80be03fa055c6770cbd02963c086e880ef05b432e816a80e7138c23084b880e30c8432883188013001c2ff85f30012056c0574009800e093c324864700120bf47b08f63018a034c038867f174a05c400a85bd186605140558073016e2faa039c0070012093c17e80d30b7a40a2038c00900ee029403880070f2218fc52f80b3007e3d8c7b0898b00e602ac58781cb181502ae2fd85f30a7e0a6c2a3407197d6001c127800900e1029603b8beb000e093c00482fd0f221924323863f02e2051405281c11211029600382fd031e03da039c007049e01cc17e40778012001c3c8824f05fa034c641858320ad01c617e818f0f2203da004c00700e23e3403b80ed0012022c0558ba4801301dc00385f30bfe01c415b8f8d0bf6029400480b5091633942a380b9186502de31f86e7016d02e65f586490c8e05c4076863f1f7e3ddc3738908816f16b458740b597d61924323817101da3e3431f8fbf1eee03dc48440a5800e3e3406c4009801233946198583181900265f5800700ee093c0388f8d016a1924323817101da18fc00484a7014a1f1a004c0c90b7a002205ac00719be01dc07685f30bfe01c415b818b1f1a093c04280d7081e302c6168c0d16f6016411f84a70b0630cc382843503fa30a461080b907c60cac35783c701231c4c39c4077816601c6003824f061e292417c4007800e051405a809100ba192432380711f1602fc03b40b582021fbc7a740098012323a059c00116b1024602080890c92191c31f884680ef05d47ca407381a6410a003cbeb1832308c0038061028a01dc0778f69059a024405b8007028a01cc03b8f69059a024416680ef00c217ec2f98075076e14f46308c3280ef001c0bb8145202601cc35182cd012203f403080710c7e02fc06184e3092a01da039c00704b6136403940918c8e18fc3228041007e3ec40228f770816235c46e83c111a501ce003817d04b605dc0a2817b202602cc5eb90a9018610dc05a8c0d0332303c01f80910d4e1aa43ce878b0d7e1b8439490850b7205f40cc80610a2614b403981cd06d633c42e88cf683fb30a406f8b7a839b10642088cf082ef001c0bb81448333016c610417d886a2c920bbc64902a203b4126901300c2191413c8f7b046105460218f22800f2fac0038c188293095c2e040fb80ba010c03a40098b06) (ReplayFast.packedGroup 6 0x17c02e801b001e1894249880b10ba1f74403812902361e4a524c3e10b2e1bb2522c6f50e2e28fe1358308903b09ac40e4a3b8f820a3a51cc5bd0a89271e02f8981138b01746a749819bc604ec70d48fd893223f24b8c01b001e04a247ec4930036003c44888fd12e204a4705497180be01746cb813b1c5523f631d88fd12e226043ee47b780ba355a25cc66d09721eda4d8c303078a1ee24cbc1e31b151c2e16e870a93171bd414849899e5e1d6a4c0c7d100c6006c00787e10252046c70b83891c3125c63ee806300ba007c0078da91b660e046d1849306c1254631d801b001e04ec24981291be123f6007801d038623f248ac4c30cbd2426030805d1be237740f68d228f0b1e1482048fd80c2017447e89091cf607b46b3490980c201740f381f31af123f6030805d1b663a7c0f28e92919b07a40f28e829183003c00e81c29123033c05e845091170ee403c44b5847212d223cc479039d220e0c98247039d21d601f883e90e301147b8486b9e36087a42bc1a703b5015e0bc80569097118c1a0860683a708fc0e94847809e11dc1b1484382ce04b241fc0e700e91af635e8bf4907b040477c480986320dec2c347c38f86045c08d88fc8f87230408c8a188f7f20243df811b0f85202608c8117101120d63c7876507ad20ce22c862d0c0d14be33a852e905b01047ad482b89ee0f5a3c4c5dd0bbe1e22413c461044a09f424643ed8b2e15641a586e486bb0c641ae83ec8dd73cbc1e686eb05211c162cb85a909ee1c142c343eb89a612aa1cbc39707d5206e16e85a3014608ba3f8c2e506091ea602580ac8b7718443d441cb8732072c2dd8625039516ee40584990ae1072e2b7881b0732072c3f680c9018e1fc42dd85a71db9072e40d83990192031c046808b03963a8c76a85bb111a160c76e41cb9036031c1cc80c90b76031c01181db0396209c76e477d879a1df2413c5a71059072e0e58e9c90370e642a4881b104e202c41588930aaa1fd2413c81b104e20ae2b285510fd9209e40d88270c4a1fd2413c5670aaa224c24c88629037206c3118821103120961ba85429037206c410c5570aca1fa240dc3990a92202c40cc7f50ab62222409c623101719cc10147ff842e37323fcc0c70fdf008c0ed47eb8e4a13a23e3c7c720811f7e26784088f971e3c37a90408f930a443e3c3bf0f323cd23bac0870022022c01187748f8b021c045876f04511f061aa86f88f670a0408b82908f5f0a0414847a185b6021c04487a08f57182c17582f68f533c5416547a78f1e1bd4165439987320b123d2c4f707a91e8e2b286308f4313240b8439987320b6c2e0479d8ab60f523c5c11b05221e063c2879a8733124c1cc4753811a022425f87808733008400881230ed21d4c40d87ff104a0a0c14886fb0d760e6420780c70046076c046808908aa115c41386a90f151da63b48119022e202a3b4c7c102361f123a9c0210022048c063802303b602ec78987530ed21ef43c9cddd1a46376414c81e91bca0c3c6f047698ed2200c3eb828105221bec35d87928f37115c2074793827e01b424c88328ed300840088123018e031417e82eb0ed11e2e0468087027e108c6ee8db91bd618ec1f28df103da1f7a3c4c40f0f0f0a443c2c3bf0e9117060438021002202242e080768f03116c11a477f84f608a23bbc3190d1a174a3bac1c304611dce3bf83188ee30c641aa83d68d4b1064352476f8022008c0e14769810e022471a8de502be371214fc29f0f651d9e1418f368ebf134c256475d811a02243aac46104691d4e01080c502710f4e1e987b28d9f1b3c18047518dda0f823a3c65d064518ce30586328e7f094c0d281dc835b25fc4b8834912c906ae0d581ad0c0d1cf614d83db09821afa39dc61f0cd51ce622b84ac8e6f09a478147358baa1cce34687948d2f104c1c3869703a91cc625383c68e530134094414b82f203e40a54725873e0c92391c25903b51c8638b83048e3f01440e1471389f618ac3034709802a01d213ec42d0e1109de13e80c104ed1c4679787188e1f07ec2d48ea48e17133c05181748d731ae44a0855b14611ae62b2855712791ace0e58e9a8b1b13d41ea44b1873e1eda16bc7450f650b56339865e843b1864347412d8202054a093c12d0026049a052c5a90cd501fe10e839500fe02943e4808102c5087635988830c1a0c92052c0a510ea1ae4448821d0962046c409421d892621c2052c8830b2e183435c889109860294309863f0b1a197c33988570102020c42182e3065e0f0c16a40a58102020c16e87f91026210c14182d70e1602942cd821c8b1b220c306858c8e1b03ac22747098676087a382c3d70dfb0f343b943658c220c621adc35b002e0d922ebc3190d1a175a376c399064916362c786b50b191ba626984e88d731ba43c786b88dd7178c1eb46e99106165c373c60b06411b963a1876507ae17841f0458b8b22162a370c45b04151b6e316848c8db318b415a46b98c321ae431846d78e123cbc820458b8b52162a369c395064912be26984ae8963020404284b108ae1b463a786cf8e8a103a365c6191e691b0e36182908d8b048410546c38bbe3cd2360c45b04491afe23082648d7b26b4182421d80fe020c16d82dd10ae1fe4134821c8d7315943f546b586f60c62359c59711051ac63cf828320060b5a357c28305ad16364458883010a)) (q (ReplayFast.packedGroup 6 0x2c7236fc6df17e92a2e2cb8591145d20d62a688348d2f038c34b400581c600123cec5970f39016621d8aea807300e4545400d80b20032542c389150920ce30a883288df090423742f78c160bda1e3c411078d23f626788fc8cf7041c33d446b81b611aa03fc0810c7e02145fe8f2117f6020c5f8901317de3e5c60185fb0be601fa2a2c63f02b200a47c980d307b6061c003401f803a0334106801b01963d3c5eb805f00ba03dc05b80f900c605dc00f863f019e0f6c0bd84190a8a018407f823902f2001c7fd900b05f92a762948a9c96cf0cb414d845b066a082a001c51f000501fe28f854700fd1e760db879c96c70984191458d8a9e06d42cf858c96bf180c2a14b5b81c2000a23cc605056d0db6193836c8007000c23c4b59886e063e0c784e283a7065c0e94b558e86103a5a8c5910b32165c57c4b458ab22d125a6c5590aa6158c58d4aeb870e29f2574c5ad0b522ba24b6caeb0aa215944b64aeb92de15545754b49968a2b9c2b2896a968b159c2b1899496830d341a58962967f1df42ea483f807e0edc41f4b3d88b6099259cc18902592cce3038337164313f40164b0f8c323bd433443c786520f7c1e34207834a081a2dcc6290a7916de2db80d50b712a762fa85ed0bf618040d3824d03b9222e076888a94bf16741eb48358c3613d441a86309123133c0ba447188e22a744488a5f0712017c1be857b1c49297e02f805d08e234da4a8c4cb041511c6238813b12a22a74448837d00ba297c6a883810aee2c3a52fc05d0c762c3c1c08d5087c3115c1f0495194be11c41be813b12a2033c05e805d091e11446aa4b0f80ba356225ac1930969297e4488a9d070e297c31d83871642297a56ec31505911c9639284ec8bdf17bc2f4848c955b0c242768aa5873e1c7254ec4710226271a54cc9ad17e929f653e838d071e3b9a53ecee107223b8a4e2c38f19b922462388891022629f24b8c597065d2246031805d1aa500360418197001913962658459041511c64b8889109ca018c02e89c51aa601746a8805d1a460e042388d58938b25c44e2423f847208fa542c38515491cce39985d2847f08fc6bf4971950a25c40318e5a950b2a141c7897100c62c3c7384a8b842e0262542c063112239a44b8c3831122379c56e8387070622441be8a9c88e31344542806300be18a4246847112e12a1631d8aac9123006c0078f59150a2ce44488b3306fa2a2c1c48b0f15310c5618b83149533033c05e8a989517017406780bd15152ce6448838716660e1402e8d33161f18ec5904891961e224259ac3bf05252cce4e3897116660df406780bd091e1142599c06300ba2ccc23b8d2b1c120e1c7054b3396662c3c7054b33966a01741c38b32966b018c5878e08966725c46954b318c622cbe79d8290965b167c0dc829307b31f041ec4b2b847e3faa594cf4917e92c9e1f283c6964b0bcc6cf44b583c612d22a2c05d0a8a05aa591d08b02b51516067806100ba007c82e8009801205ea272c54515ba1392587c47712e12b762478970955b0df42ba44e5801615142728aad16422c3c005888106fa033c05e805d15ba158c6d2837f08a236ca556caad09ca002c440856300c601746d68b2186fa15da56ec37d171d2ab62728b0e8a8b1514448c0631bd115162a284e506fa2ab4448838715b92c3e03687e295bb2b744608df895bb018470081e50fc52ab61be854507060e1c2478aad12a23852556c48f09de25447094a8b88a234c2542c37d091e25422a2c05d1a45139602e84e5088615145458a851a612a2e272854508860df406780bd00c6017454584511b512a961c08da2953f13dc2c983d4951715141be80cf017a11445454997932e35ea545c05d08860df40058b8f1b460e042bb8db28a8b110c1be854515160e0c0058b8f153b033c05e84511cd52a2e06780bd00c61144737454588860df406780bd151615141c48a9988a2386254ac6f50525217642e836e8a8b110c1be80cf017a018c54a45418a8a17d42a04a9588a2385a545c37d001615da544c3831d892a161be889094fb018c02f8e1f027637a253ac6190cd123f62d180a3081921765c283c68f970b8c7a347bb86560f1a3c9c78f0e5b1bd414746a3836e0b2a029c7cb17e9002e47e800b0c76014c249837d00c6017400f800f0d46364c1b08a5c8d470df402e801f001e0e1c1bf83611b2112ee52e8d9280a7002c31d879300c2017c00d800f138e044c02982b102520b7c24e883110a6201c098c6f72081014e24c80cb0f26002c31d88fd00c6018402f805d00a61eec40f8e5b1c9e353c70d84130532038c0988e570976398c123872c801723f424c8493001629d452f400b8036003c094885d100e29f43ee40038016000c3514a7d8236242253ac063072229a61c38e7094bf018c02e8d59070a354a3c9c8fd00c6017c02e801b001e1e4c31d84930252126452f895114d229d453e837f1b2529f602e8d9094eb0e3409d8e2894d3018c5348387071a3842534c06300ba34bc1bf8d2c94bf006c007812900be017442e8807023626046954a5d870e0e347604951803e003c1b047938fc212643c947e18c4e0af440547938ce623f43c98a510fc20e1c02e83851ab11f86031805d12a236b42b3805d00c6006c00787d1092604a43f0811b1a5d2546031805f072225447174a518c4a080a3c9c81f00c2) (ReplayFast.packedGroup 6 0x9c406b4e1b808201d270bc26b1e0538562e683089c273d2c79890409c23115c08c840f1e663d2a388c7111a592bf62c8859915f938062698f409bfb01147ad4df9810e02342054deb8112023411a4dd1826a0ada3ddc41b094e1eea5c9cd0b1725373617189de9b8b180c2fa82b48d0f0b6c3434c8d8c56150a22fc45b08be3be210dc62d191907ee0fd821a9b47137435f41c79302353a05cc16b038e02e26cfc2831af50c0e10883029aff19440ba47ff9d421ffc74047f78f9e01b43fb4d37811a34da6bdc2e305a52c8e0b58007164603f26bcc0bb018e09d25f9c65f17e605c20e3cf73038e084c0ad4d67830e3be26abc01f02e205d40448d3102023eac02780071a6f0cd4016425584aa0832591cf73164507fe2c181fe9a6300ac013863f1df23e2406986f7a0ba001a2f3c6f7051d129638385e7094a0b4a697c25903b934b617183049a3311c446687dc99e700d434b4b598c56342c3034a4b99e6292a466cb591ac2233473c4d1583660b2a085c2b70216181a320c0c10c8134461c283911b252e4e3168b929a170a246854ce580c20334672450b8096142a244c48919ff11f43034b5996b233fa685c28b0059325630c8c949a130b240594a4b94ee0bac5254b5983de078c6b842b99d5607a474e418d96b2138c0c682b88fbf028c3ef4d058c5a181415946b18c221ac2680c26b127533fe74b88cd1b0933ee146833699ef013c0944cf385ca0b8c5214cd9826e1b6a082c62719b1040e08181050c0d336614582b28d03336474b81ed1b09118e26786808687118c1a147a78f4e2fd2678c10102e133b631d8ec499d70b8c40345d7887e175a672c05f01960be41584ce38b320cba04dc09b02e1337e13587dc99b70b8c49845d78b32175a66cc1eb03ea35c23b9c26b0ee51de62d4877899af18a429f43d987b20a3a66ac5591415334627b858699270d3464949238372248a5cdc7651735322e645879e99270d2c56a4b1d8c16273c58e4bd799262f5a667c6290c0e2c8627d8b20999b0d4c10544ad8bca12b2665c60d16e92dde30c8b7686e3167c30681b906020f347978293051e044c2f18371041528962ad898c8ebf1184354469d89a61d7c5128f4087930f2434e4cc785022f22492c1b7124933060a0816e89b7013426d4cbf8bba12b265bc11b17670c046338745176532ce135855b0ba9273e2c889ce86e30d141b8458989ee1622657c6110f5a177c63347a5836e1e923e0c49302511e965ff87c10f4928ee51d87a4995b0e943b0471b8e360c0a388c71105211d3e37a86b68e731d3c39c4ca9823631f2652c6e50e5e0e4a650c4410bad2f963068be4993b05bc0b880470251326608d8786992b3bdc79a471b8d1a1c6a649c42f0659323e13385d4991b118c3034c8b8e0612b2644c015004e04a23a7c74f0e8a0f82567c443159d321e0258172990b046c6334c838b52188433447b186421ec43374795885e0a6a1b9c79506e6148a640c11b0f352096314882498fb0a0463345b986ea16e263ccf251e691d7e22b875e853b0a0430e829c98eb0eac2044c738882110c4fe4c6f88821c92635c60b0dbd319e3088f3697af3c841968bd709192f765ee840a98c7102c075845098c318643e44b6b96d612b2399c73317e9274e2c889d2937b16444de4c5b8c22316a62fc1b317fd2fae30e8bea98b70c8438b830893a7166c4e9472d8c321cb262bc335052d273e2cd8597139d1cb65fa8efb0f1e178c3964b95972a2fd2628c4d30f59313e30886d2989706e40db89269893045c5d24c438c5613f43034c41837206dc4974c3d80da04fa5b8c60b16e11ab630586ac924b06e44924c398c162c725b8cbeb0602177c5b84c378366263a616c4bf08b630a6028804d0415308e30883208d171a2c3184c218b3e0c8248fc1b9036e247a60ecf171055306608d8bba982717a42f6853c981f06cc4bf47878f0e108a606c627057a0aca491c1b71245302e30c8bea980f18ac15b4c03871637c23a8c60f0ea11e4e3c98ef08a9b186c2a64c01809202b25ffc281051d2cd659a832e97fb06e41494af98862035a4decaf90b3e16744de4af9939e168457c4bfb823a2eea5fcc471103d2fde172833897771e245dd4bf188c21b6a5d2c2e517490d061a084fe97df050435f454d8a9a18c25f5c6110d591bb63768422927f28bc2af893e97d30cec216829a97cb13dc2c98f1707a91e4e1408792901313dc2c9880897c718a43034bdf884a1142520c281148123b60a388ec97bb0f6c212840c906b165c41a46c589960d643624bdb85b20b525ecc60b0c1a28c2433c47110cd214e238885297af034c09c4bd3830e0be2357c1410d5d2dd62cb8b74979f00a400b81289793046c148468f8c321a3a5e0cff11e691a3e08d868e8cd71884172866a8ecf18443b34107830a041c0aa4bbb9e6a1e3c5b6c6f50e862db25d9c5e5081d2ebe3c98bf4974b1bdc3d74ba19ef22e6e3bd85d2973318ec6a7479d89ee1e725caca950f1d2e4e2328606971f18042464b8d88ca04d436d4b89826a11940884b859c0637f40f18df69707005c0e14b7f803a033410642d58c260b525bdc4ed08a7114c5fa4b779e923cd25bac5570dbd2cbe140811d165e3bc25b8cf2f0521201e2d6873a8d6b11c4403458b8b16164435a4b6d881e2dae2f28290963b18643564aeb8b2e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x39da227c2e3011609a43878eaf10fe134c43b42fd8bf22d7a0f0c087011636f46dd82111b7d065e0cb80bb00223c4a0cbc1e105fa031c0628549032e224c42287e105f2216417180c70022008c0ee87ed038635cc0f38d62832f078417e81970a921464227854f0fea031c06280230fc20be40ee87d7100a35ca227c0c7018a008c44488410fc20be442a82e303ba35ca0f0c2fd032e078428c846f1125078606380c90b7e031c01181e1011a35dc045844f1afa1454446446f8a32221424c88630ac21fb2227cd6d0b0635f217ec0c7018a1fe4227862b05f9113e2278801093e04bc2a4846f171e14f2227c08d01123bec3fc87530a921aa431f81970192031c06280bb011a0224039864f098218a43bf844f0b7a2a142a08869164a080a3a9c08d0112152425e82350bee1804237853c8d531d4c0468025002202243af8362893f144c0cb849f090620043a984a3011a34ec1958419010e346c0128011011211841b786a90e4e0d8c3718b271a7120060cb80c9018a009400884e31002123c24a84ef06c22a14434449f893e15243fc80c5004204e406480c70c560abc51c449f8a26065c04680890a9234d469f8d3b094e107c195885d1a7e023469d80891a6a129c0438d1b004a00441ee83e307ca34f469c849f06be225c43d449f811a34ec0438d1b019202ec012801107ba0f9469c835f093e113a3fcc7f91031200606480c5092e138a3fcc5491002188c06480c70ff228e2400c5490fc2004401181c31002201442087d7100606dc6a448058022008c0e1808b01120b8c42a88050fb606dc5ad48018022008c0e1808b010e34746c08d63042a20046b180c7017607c413d8d869003031c05d827b10012d6e6a082cd1ab9225e046808904be1dfe06480bb004a004425e87530982113c1b183ba832f3bd40cb877f112d2c9606380c51f091dfe0458d83011a369c2c18daf08df032406385bc832f02246a2808b1b0602346d381770192031c06285490c46065c101864f0ce216f40398daf16b6097c77b4197810e031c05d80110116008c2a481970fc2070c6b2877f010e347c0458d83042a35e43e781f11b11065e2898399018e008c0ed8d7500223b8c0458d8303ce065c7f78b2a832f022c6c18197011235140438d1f018e031410a846f16493bd677a854b0aaa1fa277dc46104013bde2c188769deb1fb40638011004607746ba81e71dc7070c6b24873805600a414647a58b261e92233c02908ce1aa443982248e5b157c3964705881a10241a283bd0e093b8611880e9014d1df62ac877c822b0a1408a82909d632dbc7588d0c9d330e1c1c68e9919e93ac61c38cf49d57038c0708caa83a3064c0f281d0989700c40ea4c37927628a40da89a69397312c61b89ca9d4b06dc454428f8bc60a3a751c6130aed3a861f980eb084a113274fcf8107ad3a6667380510a113a5e123823919693a2e0c98e818472073a73ec3f706c530762c98c1c8a1318542844e7b8aae2b5a735c9030236231271ac11d114538ce1ba8e2f8c261542715c62b0575388e0db87a685333a7471682991d79162613085888cc3185416e86609c3f06d454f4b3996720892290c0150a411cb60db872c97272e4c01649979c3e265c6b44e1f9c3e07a40f28e8a9c3f39f40f78e98862318e418844178826105c7584e0f8dee0cd40034dff85d60a1c1684dab886e3fda3f7c7ef1b8533ee266820a80071084001425784ae083265fc4d31de61c0c65f8668998f183c19047ef82be38ca2a8c5510fde26542a58998979326544a081b9125d264e0d981b5146115462b285570aa2264a3f7c55b0aaa2c6a154c7ef01ad077e0ef81dd0552069a0a6c0f902992e8616d817096b736ac2538da682ab128c0aa4b3d8a8a02da52fc32b08320daa4d8c59b0b2e26ea4bbc15310df004c437488f850e0b4a439c18902a521be014835e90b700ac0148cfa867f03bc19f42538086070a0d2c1a504a6076a41cc0410251201e403826b13611e5619a8794838b01440e243d387a619b241ac5a917362a7a3bec43f0692174c3be8a5e8b1313dc1aa837b0b120f52417cba10b0d1c360288d368d030fcc38642b980ca1a0415c482384722d6a408c5910b3225da14fc621053e3d02058c05501612006045808704521f3a3fec4bf16791f46070806e8f6f017c3db8def0276388a1cbc599072d1cee14182d28d670e0c772451f8a3e1acc312849110cd1ace28f862908e21acc24888608d6718b428f86b308e2185c248881f05021cec3e884e502261f223e8c51f08e2124442d85990a3e18b4359849108e22fac40f473b89220d14238883510bd1ace24886b48a3f18a431686250d66223c40a88730036003c094811b105e0334065806300c2213c17e904105d61bcc6ff8e0f1de6147c39d46b38c5218b431280cd0196018441187fd10220bf440082eb0fa20b1435948238c5a20e460c88229073185c31488391e6a1e3c37a8cc710dd20e61408551179216b43d588389793185c79a878f0dea2f22440c13b1ab121f6030805f101f180c2fa82b68fc7203c3f145898b1206c40fc822a901f203c43e81b70b2e002c44085650e59368e0d5820c88c7028c2314cd18b2633422c4c5930b1120ae2c9882a8073037401c4bd9897a368a203c61117b110162038659080930863068c208ddb183c376427184e6) (ReplayFast.packedGroup 6 0x164c1f68a4b0c321d5408b88a70abe23723aac7c90f8e2902283c62d08c20a240d38a7d056d0cd62488b1f0926166423082d90cba0cd41058113157a1d54365878f0dea141c82086df13e1141e4f08a79052615742838e6c8eab2aec36f8a86866b0b6432e82dd0eaa124c53e8477066a0d7c02282c9038d1d562308755147621bc1054b1f89222be62498576957b284c546807d15790a8615082f495530b8c5bb4a9d830e0b323e5c9e70f9627da545caa9159201f41f64a7d89061a0c35f4a478dbe27e251ec9e91526236c5fd8aaa8bff180c2fc85ff0c0a06ac80982570a7d28ee4108234946b04340ac461f85d63d0227cc61f09f109d61c282748177185405d4467879e119a0fdc59503f5157e2af8e228bef0e442fb4a2f81e2148a515c4cb199902e67cf80b88d031094340443188622de2360c4bf0d810cae1da832a943b06147b7410b8516042a50dc5931475063621b818c941319246ab49ad8512310a354c60b0c22289a1fbc04b066a0fdc1af45f7806a07cc354430d861a0c4c32f44798bee11e225dc4bb1d99114e22984e88dbf34b44d686ca87db0fb436f8a34934721ec3b0495188861c92258c4b109d10fb624c8a09092628744a88a2b08860fb43ac84ec87db0fb4517499789a612e24bac56b102525b6739863b1cb906be0eb81ae92a31b7c24b8a34927f051c64547358e6a18c236fc93f0dbd23fe0898cc08dbf182c54586de8fef183c3fb48c38b360c02455c1871f2516c62d485ad163d148e215845089f313e42d885228b1b099c2c648978c1a183c56b489389fa0832439c5970b522e6c415485588ee21522bfc04f0afd1d4e439833c84b30ad415b82590ea5223626887fc8d9f183c36748898c3a18ca442c1b710ff184418c832f06aa0efc14783d490f70f14696487786421c5c696486b8c2232da434c72d128d218e3de853e88bf117c03b485d8766112242cc11702362382256c117023623521ecc28307b10b4e383874d095a0b4a1edc42f07b520860a98159031208920d6c821035a25d242ac04f179e0d82109c08f04261ffa422ca05108327f41a689fe835b06b4410834712d520865a081ac87330e6408c811714351d8e641876310551cc620d87308eab2ce43aa46d38da63d2a053c047014d20663a7904090132d344b64805900a20246a681e51c9920260f781e31a9520167228d4903d2390a401c0431eb516362ad859b0b5a2cfc2c6435986b22542400c2dd02dd1c6e38d85d48ff3045c63343db866a0f6a3fbc1190d9d1fd608c811b117d1fbe3f788f9022e28523f7c119023622f23f6c3a10a6209f2046c08d00c2096c57c43f3884a0fcc19647e98b32165c57847df83123be23edc67505b60c7218dc6130c4e19cc3f08c0d056a0c6c54e8cfe8faf36ac61947d381e23c32211c78508451f3e1df859b065d1f161a283bd08c51f062d187de8f7b180c2fa82b28eff049c0e3476985b60c7a3afc64f1afd1cde24c82c88e3f00dc1c686a88a5f067438f444d889a1cdc22885a30a5d07460e886d1806a1b423a9c1a703b9094e0ce8252876f0edc36b422d88260dfc1164737889a131c228424381e2090a388c4a307b50a6e1ed829b0982099229dc5370a76181a387c1e90fa1090e128903083ff090c0ff46d781de01e2058c0e301611b467c3806e82673e1c09946a981c601ba0eac42103a91a1636b873a8297015c7cd814a8ce31fbc6f145c185c625222decabf05c62a4a2a7c54f148e0bac539454f85ca0b8c51e43e9989a31141f48b7c8a33342c36c45178a2e22b408d88aa8a2f045c08c89a28a2b13c4250450996ba2d9424fc04b0c2a127a095c04f0255127e19a8e7c88df184c1648bb4889f113c28b851919f1113e63d851518d1106616486d8881f012c28443e187c23a4474e81e51b350f861f081ed03ce35821f0ce7903e635c21ccc8ff0236230a1b5c4570da212aa166c10d02a50ae64cb82cd08de0ae44cb82cd08de357a195c0ef1c350b5e499891f12b90b364cb81f103e6079c6b742b983d6356a154c2d707c109d61c3837f1b490906076807883c300540158360817711645f14025888213b2011c11d18cd006622b8119081d00464108819003200940108011004602ec24c886a817702ec0088087011201dc01087c08177124c15480bb018e09ec0088021024a1da415c82750046070c00880bb00ea021c04582291a461fdc12081e08573022c6ef42a98a921f841cc881284eb0dd400c4241842a084c6fa41cb8c1a20220cbc5a31e0103262cd873680fb0a0c38840738a920e2453e4019832e031c05d88190396006413d87c48033032400c81cb0176031c13a81f303ea0154046808700fa00440458023011206f40398e831d1238e47438dc91cfe077415382a308320cac1c480db0a26389c742836b02f2090434240c98396032406380c505f103263eb802100221f4c30882830192044c09182910b820efc16e87cf065e167c3f440c9810e022406480770f7903260458089022e376c6ef82cd1bc900660e582bf003101ce06380bb0022008c13a81bd08dd006600c80c5019202ec06382a90396152417d8a510a92000406480c7018a02ec046808701160224326864f0ca219c42de807304f6097c11782b90176031c13d87db0fae113c3e741cb8a921f841cc8813039511be0f681f503e6)) (q (ReplayFast.packedGroup 6 0x116432e820b068a0fb43e4860b0aba307220ec41d05ba0b64665811711c9107636f82e88823134c55443e38b9e13b21d2c59118d50ba602b82dd05d2124419a83a5022e23621d2c2dd05d2124419a83e30ac60e921f1c11711a10e965fa8797073e045c276844311a10cd602b89e713be110c2b18b7a85d30ba43058b7513d10ba616e862f05d20cd451e42e985ba0b6417489490aca2a6451f436b878a3852174c8cf022e2772161c597157d0b06779866f054316a41f642858b5216443bb421d8aae2d22096c9ed15562abc2c98cae822b1864598410d8b2e2212063c0c71a1618b47d4851880cf0f8c208806680d3058436686c91e5e1c0c5b5405780460b7424b848f00ae01a408681151216096448180d111bd045636f846711a9043646286df116901a602b8497091e12540118069022a04b44f6810d13c904b670886df144d045650f86df13c501a608b807d025a312417382e900d22a5c41d8a8f0c323cd46308bc10f1e1e343cb85e5050a0f2c3a68ef30d76059409e80dd096e3ed453a841d095501a617482e71892045c03e8bbb0f1221445418aa10f361d043a48ef3074a0efc09f813d022a01a425b8fb50cd210741b5412d822e0874096830515421c5c3a1879a843b045c0968a971c262c02096c3050e2e1c6437a85eb0d8503463c2879a80af123c24b802305b20b7402b80d113ea27cc4fd810d82320872068c05701a22b145608e1114ed034602b8619022e1f1c5dd8a6c80af238c47088e70d1e22da011c0d105ba008c32e8057091e12545ec868309ba0b64230810d0c5a1b6c41382c9025909667358119022e287a096c1270d06135416680bf00f2071a086c2f50586292c72b405785b20b7412c802300ae18b408686170d59043652582f5021a04b419c88e714ee0a0c3fc412d867227ea086c2c31971015e32e846100ae099401182d904b20434150865d08c20994268802305ba096409682e305821764308866d096228b2160c7ad0bbe1fac51687f9121d0a862688ac7164a27ea13fc75909d10436305865d08c2015c13284d105b20964086827f1ea61f2a13fc65d08c2015c13284d104b2182c3f5410d84b2302a02bc05701a3096461c405785ba0344268814100460b6412c812d00ae27ec141810c80af015c51689a309d1015e171861100ad04b65538b2513d9034623082dd0d06123406883a309220b6401182c90efd034609684610cba089416e8683091a0cec21682590cae192406882c118720b6432b84610c92122c16e82a104fe05040118259021a27ec4f682e3182a0ce2086c6110f3e400c3fc88e71b3e237a068c65d05ba1a0c413812d08c2123401182d901a20b2426a40d188c20b74341848d0cba08945f4812d0cae192441389ad0676018c6f582cd021a342c2ff80d1017e02842228461091a1974112842d08a1111616c865d0cb6111226ac6570c9228ea222c40d04f61c3411442c1867610b434187ed09162a74158412d85b20b742308683091a008c09684910746049c222412d8282008c12c812d0a920b0420384d504b231aa26ac9db13da149c7ab42c185b2008c12c8611058104b616c814100460964203812d05831e7c1979003078a30e41608a4314961cea160cf570fe229da096c12d01a20b6401184d505b20b7417a86830046096423086570c920b0442b8c3913b6282c4a08561053104b6230865d044a0b74341848d025a2fa226ac75513d112b62ab8cd4888b0b0c0e3412d8cae192423082dd059a181c0a98683091a111416c82dd00460b0c0968683150d11161ba8f2c866b184408e8b7511bd015e293873a8047125c16e80570926096416c8023066a27744f18cc70e2e0c241358930866b0b6416e825900ae008c2498335088a184416e865d09260964192839f065e0ea454884ad106d11162498023167d0cd643588d4804719742498023088a0b8c69683390e2e1c542ec85db0e0e3bcc33683351af511164f889f713e6111424c89ee888b331c3ac843d09d9008e24982830c221354011844489ab184459388f118de23ea02bc25905ba0b6432e84991576124c24b8a7d00ae1354593860f198e1c5c3ac86ed065e0ea45a08d2d13ed2d0632e8119106f13a419a81608ddb34b445b44d5824e13544f982e3067218343e18ba689ab1844222c767065e0f1408b8d2d11c1015e09386ed11aa29b44f18a7b10762a4441b8117189218443928c4f0fd6376419c816100ae105422284d505ce3ee2376c1270c1e2cfc45a89df13ce04643928c030dd92cfe30784ad17652ce608b87f70bca319a593c28319092c9630887ea957b37c469181f51bc122066f888811c492aee16e8493024e18ec32e8a7d09322a1e54381c694370a0c0db8a1a9517183c3088936950f197432d8a4790ea37f4520c33f081927862b882028a0f09ac2218aac84b30b7412c82d90a0d237632b86490a760aea3aaca471461141e2cb87c30b222a2a233c4ad17750cd62688bee84b3124c16c875511ba339432486570cba0b7419a84670a0e18b42308deb04b227841ac8a7d005a342c28c82b7022207645e949e18226278251dc53b056d278616c89e084b30b643aa88dd19ca192432b865d05ba0cd4233862d08c237ac53e82591a160d6408989e18b22165c54548dd85b20b223e4ca4713d11d5616c82c105b20bd416e8e570a9e) (ReplayFast.packedGroup 6 0x378a02fc01b001e0494131806300c2017c31682fb0db618143df82bb061e230406640bd803a125402ec01b001e04943df84d10fc6018402e80bd102a13a46ee8d230eb2079454a40bd8f7e006c007812508a61524484401f80c6017c5f8401d8036003c00e8129058a271a00ec00f003604a428f801d017a070c13182db02ea018402e8317100a098c00f806100be089c32f85f11f5e09ea18bc26300c2017c255831706260ac2255c64d16fe08aa066c06100ba03342558d2703c634a2255c1e503de37ea13dc06100be17c42f482b6819b018402e8df31a4a07a46fa40bd819a02f413c806100ba003c00e81bd1009098e13189d904f5122e25f86e084f7122c030805d019a02f413d88c10571122e23887dd091612643f9430385c20c0c777448b84c618bc16442e985020ba223cc2dd0146168c1194307954a0c1a131c263060b124402f805d0036003c09481c685f7018c030805f08f21b6a136c2e11cad098e24586b504c6219c23882fb04da207a17dc06100be0ac443e82df08e2018c03083050d7a1c642a485eb191a3cd430d886084db3bc43cc83c50f260c240d8826104d90a6623b8cf684c7339417d826305321524245847110be165c255866b0f6a1a3466f85d4895716a443242fb84c62fe2136c06100ba3462131c2990ad6033406785bf017a09ec13188290faa16b440e8eac84c7122c14c856b019a032c17d80cf0b7e02f413d837d05ca018c030805d1d4e3afc75c8d8f1d3609ac131826d00050a6624c80cd01960bec238885f095611c440f88610a960a62255c0cf019a018c03086231471122e06680bd001e00743ec827b0386122c030805d11990dce27a83728533018402f829889171cdc4294275809e321a02cc0591b661acc773405980b209d46d644678886110453c41bb8376174a217c82b0dfa3342216c891099e196c2064411939630da0afcdc702be37b21d8c84514320d1c50841fb876207ea10ec21d168a2d242ad896e87d708446e543e7803208ca1d4c9790ab62bea02dc32700b5086e10d8b9280b7016c2108fd8873b24bc134896086d716d406a8142866b1f5c00342e78092070a169c4ef08910b0e308811d16690a4e1c38822852302fc069845083770f9c1ef858682af18542d9414381e21142096c189085e3d3c014905c81bf17e4301853e80d301a457d85a113a101a62cf859d137d019e2ad888480af183428840238c1a307200cc2c300ae008c00c8067145a289c26982c30032019c4f681570046289c0a382d913f601a4169872080d327b417189fa80cf0b64161801900ce29dc0ab8023158a051c02b8ac700d2165c565406985b229dc30886b1064a1e7c1ce8cbf095e160c566406780460064161836b1542055c02b8aa7066a083c03384110df5019e55084d300d2050c426861105260a442f28aab155e04b40dd859305ce0c9462784eb073a059406f806707d50dae03e8335822e055a165c1171c250066165815700320cd47098157022e0cd200cc33502ae0b2c02b82dd05b2119c08b801906d615241d4436b8926049c5488b3f0f361d241b58df08033184424c848b0926049c6f8842d14f6006459f836b0e9110b64a884430859122e24c85490c22122c4a885070b2e253a245c947021a29fa233ca71093229ac221861114e6165c39243a9929a0434551433580ae0b6419a89e713ba12644ef850712610cd6165815709320cd4708849313fd0cd6165815700ae0b641d489f905b2015c0ab82cb075228a40ab8335059511161718e168753051c1d489f7092627cc1a584d30e710ea6249860d066a285c22b834b14910cd62838e11092624da165c15700460b641658a6f13ea256c24c8ab1022e41043a78c3c8597055c02b80230596045c19a8445036e2914149433587520cd4222c07d12950ea624c8ada866b01b409f881915350b2e51089390932141c500415780460b740ab88a105b2238c45e88d703ef0a0c48381b705c6179a0abc2c300ae0b7416c83350752236445f890f093223ac451806d121a06dc2b082cb0df2055c13581f687530b6416e82c3066a0ea4222849911be244c2cb8ea50b75111616c82dd05860cd422288ef05ba141c454444585ba0b64161833507521114249889f0a0e23a2222c6e90eb21d0c64043a9918a126445c850711350cd646788b711ce0a0c45b878b09262382174c61d16610b0e19a83a905d2014c2b1833507520ba403e833507520a0c17482d918ce2eec2228491058511162cb8ab28753015c1d48ccb15450ea616c83a9199629ca208c39f0dd10ea619a82e907520c245e087170bbe262a1d4cb710b9a2dc45fa8797073e0f8a114c1ab04510cd602b80230752279c4f283350eb61ba219ac3a90046279417487450f360cd424889e28753104402b802305b20ba41d489f714423d2c1ca871d1a590ea6208802305b20ba41d486df13e910b62e68aac8753182c7a586d30d9a0ea42f5876117ea172c276441185ba008c45e8057117e22d416c8410883b1244093410f82b2043c014844485d310b401182dd05d2119c3f742e9883a10b417482d90dbe27ca233c41d05ba015c216846705d20b6408c8411882222da233c7f5142d10b632e82d90c5e044c20e849108b2082c1a2860b085a0fb450284ad183911163168a351f26041c069818919b2061c46e821e885b))) (q (q (ReplayFast.packedGroup 6 0x1d0e2cd85971251102e63a840a8e8309a448e473b8696329238cc59115d5007e38c801e8a1b18342864739888610fc47947378272220219bc521066e13fa201c43b08050f5632e865b081a102c14880ef07a91cb65ef840a8b13315c3ca858916cd1c366a7870d1cb1152e2a580bc8e4718fc48a47219dc208aa38cc719160e0d1c1a58afa8e330d241a58aee8ddb3bb437644bd8c7e12f2386c3831cb5062e0c58669031e1232196c6470c7e19140038e0f06591c0e2bb87028337066c0a146bb9dd21aec6db46d38aee1b4a381c21d01691bfe5eb8029052d1bf65348e7288730de421c436180520d8237dc443087e25ca379cae91cc51bb656a844115c51b8626684cf06b51b7e635896e8db701441af46d38bd60332167c2cf0e460c7a366c04f06c11b261ad84ba81b7036c6e1432d881a0cb2361c66905223d7c2284073884e050a02cc07300b11aee1c38eea8d6705f40b6837f02ed17ae2f586b307220e2c6c846b39b360e3476442cd859a1aea25dc4bb0d662a246cb46bb9b363b641c38ed08d6729741bf8d908cd303547ff46319a5e0ada2f5ced91b2e0e3c76240cf8b2e183c0da88c3019e1fda2f1c44300da046409fc4ed195a04fa2cec60f06320d541a583d70bc21d4221acb991ab10c0e389847107990b8623c80cb0496368a118c01b0c162fd42f586690601022e045808704610a7627b8e9e84f70e9413d83ed053a306452b429d874a09ec00d894517ea1e3c3b28a670e5a06dc2ce8baf172a294c2f18113086a0d14272427b84f60e94359801b0c3a18c43c686ff0f1e1bd41f687b30d76229a13dc27b0d66006c30e86310f320f143c686ff0f1e1c1c37a83a507da2ffc00d8303053a317c1704303925a0c0c4a9427b874a09ec1f646bd85ea32ea35dc2e5053909ee00d861d0c621e3c37a827b0d6b2d4463546b3874a257c00d861d0c621e3c37a8ac907da06dc5ff468b8b220c8214ec61d17fe1a2c0f1829c8d630ecc2bb46ad8f86378a1d2c01b07491a8e43a882d02e91a4648f82d7036a267a2fcc119023622e2128c24d04a113ae2fa84ea8a3f17e428f468f85b2026a336c37d0cd91a0e3238a0888bb117451541fd8c921914020c23303fa08c201fc6490c8e00fc020817486370af418d466f8b2220ba109c261042507460f281d08cdb0e4474c42478b3a1df2001c247000519ae2cb88348cd3165c2c88a6685c30b844d9462b802e02840278bdc8b13034c2c444538c7e1d7422943db800e3c841ed848c8c2f0274448460589921a1c0808ba08bff1934328822a8bcf2c145fd89108bb700c452f44e1823a1e1a25bc62f096d055e2d1815680e701cc5428da1071636a2166cd111b2e0e24766423588b212fc11282350aba1384166445388c2114a064c0c91231077639f81dc8ba7012402681748af3132433a8f2883bb0774126822a86170c2c2bc45238cfe148a05cc0b9000d173e4f382e313ed170e09a82ba8a1f061c28741df849a077a2d9c1ab045512f625e865e8b431164246459f9c6a25f22c4c48b12ee1ff22c3c46109c233622afc9251271157630a863f08b6181a05cc0090171149e42383ba8a3f1814156848c8a3300641184511822e378a173c22b05ce08ba17ec2b10566121c17e44eb8c0214dc24644d58c32134c63c401b8aae006a128c62b049e0944431401b8aca18bc10e894f0d72159430c801b092225fa06bc2f101ad12de10e84b718d512a634886f284370b7405184cf02e10336066821b15ce165c5278a0b150613ac56f84a90de61352254c2eb1de6400c7a084d10952223a275ca830c1a0bac3108c51091e2b8a254c1410ff9086e10e821b019a14446658a4d140a0bac2548b2902822234275421b843a033410d85110a0e0b6c2668a4d140a0bac25488ff00a5144653f89df0b2e21a210dc0cd099a141c10d40cd819a282c5278ae715b2165c65440cd819a2b5c73d8506819b03342ab8507019b03345268a0505d61444502811b00a514465f585c31929033653f8a37019a165c44445078b2e31aa27ac5a9017913ae4768ada89c718343b844d58d4625ba25bc5970963164457244af8b32165c568426384c624d2256cef9174112ae42d835e84c706e449040cb85ba032a10dca7f15ce2acc5268263140903360668a828017002c10d40c78016031a238c00b1641114e0058cce87ab002c7de42438016090a1e6c00b16b109c60058270862f002c69b43058016342a17dc00b1665035e00580d6805b002c01640678b2e280c033896884f71ebc089870a8263045c098410d8ab60432131c2e10c3a0a0c59884a90d16044c0a08269100226ea0fdc5a317b5049656b89ff0b2e019c4b2406380c62a7a067c3cd0bc20f52066c55714fd032e2d180a3046102f634685970b121752031c1fb0ed5018616c832280bb165c358401f95b2324c573401d9e8a13b2007c2a30349002e0058497001d002e005800f803a003c66587e4803b1fcc007c00f10ce11c400788310d6a11c4007855f10bd006e08d87c6801f0c1424a801b001e0b142488129003a007c40687e3019e032c02e401f892a0c14162801d001e006c24881290fc6033c065801f10da017627184d30f6d007e08d8bbb109e034443c401d8922007424a801f0986017200ec4910039017e0f18b4a803b007405e805f0036003c09282c50f7e) (ReplayFast.packedGroup 6 0x122436c48458f86145c0da85948fab2ed45db865e8f631fc401d47938e62049a3c5c0c120a11e2622184ec82f322e44ff817914011e063ea88c7023622ca39dc1b70cd51cc603586908e37164465446e98d46196439146df9e9a1ca235fc3fb089117d6820884c83e317d403e41e78d7e079c72681f11ca1079e0f381e31ca91afe7228e4303d6392a286ce1d1aa204ec6f3428f865e14341df828e8d4f26ac66589ae8d1b043403e46858d4e039406e8d208c670af405945a789a61ec22cac7310232046c44d45938b4e21122b0c7810f5d0a76306829c82f30464374409f85ba027a04dc2dd013505360bc814c8a0f0b743c9429d8b260a72254c11702c101f603e895709520b8c4a3407d926a01f425786130ce60b6c249894712ca0a0c3c5811b12ce141c63344a9895e158449a807d023618cc4b384c30b2a13444a390410f1212a2319c935023603444a34595926a1afc34289468ac3124c4b244b184821da203ec9350962255c44e811700fa251a258c4af092e227449a84b112ca047425789690dd2259c59c85610fc616644b145618b362482258c493095f0c8410e85970dbd0c861908ab3140a15845738a7f0506165456b863318ce03444d884b1095d18ce502859502362b5a2cac4930ac22b9a258c7e315b50c86258882306421c5c51f896a8ac3186400d84b10c650dee2c985610e7506ee1f685950b9e0b642c88a2909ee214c2d4871b06aa0dec34680bd1056168c0dd8a0e8e3728a430685910631173e49d885707da16a42c889f710b2173c38d48599a0227da2a5c54b0631165649d859510af156c51445958542269c49d826707da16542ea877b0eca387c514477783961ddc1ef84e290a7156c49d468582821a12152c881054a399a428c63b1c15213e6c2863b1b15213655189e7021a2532425cb6f19ea0e0c6734631859218c2423c859116d21167388e6d0706356241dc5d30b7520e6086898c906f045c487483590ea2e82418c58307d920be48b890b078223da3fbc5d3187d1fae2e98e9083f316a426785a303f11f66355822e8fab046408b89d68e6721d434841738b2216a439940cb899e0b74051817301951e6650b877d960604344be472390061fda283c58f0e450e763be839d0faa141a3bec7eb073a1f545fa8799078a1df418482d68efb1fac0df877c8fab006c1ce47b58faa244a3bec2770ef90e7613b81bf073a174c3bec2c91d051d4643f87b4879b0f3442b41f383e61d446db81ef1d291d460fa81f11ad507ce75a8d8d03e63a320ffc65b0c9a1f1c33e831c82231df445d85bb11a503160628189022200b20cac19503fd1c167c8803a83ab3f5c0ea46af978a2f0c32f41f989ee028c382843b0ea1018e13381b50ab6018a0b9c17303f21aba2fcc5f911d2045c4ff4731913e045c49b460196361804519461b8c420bac62842a985523802300c10d1331153e2b785511db90f963e18ccb04b10f265258ccb0a9d0ca64f78957021a2aca04bc32907ca1cc41e480968223180430181108a9b18343ec43738c360dcc2a645f58bea20bc1c483851aa920be73783911aa5209e0df8c530ba7209c5e441bd8ba606f2413c827132631044d44829a1360c7a413c99513262742196c017028a21d403a80c301de3d84196481f8b36323a3f5c7eb103d208e30686111409207e4ae8267136d1bf66e689ee8beb1bf46ac4511859a14420efc5f50c06077c6e247f18d423f5c11685130add1a463f8817485af1a4416b89f9036626da40ec49900f1206624c80791eb602fc0098138902b27046078a18901b0144025804084c71f1413147f99b2a36642538d428b4f1fe41c0838f1aa5152e2d3854a900b184459a48018b8e394a3fcce69071235421b0c01306c11fde035877100f11fd66f68d5502763882288c8ef0a22282a2d5c013051616aa3f9c8750fe333c441c45bf885616fa3a3c64f0e8d1fbe2d683988fdb12644f047eb84d609a449447e585ba168c05184cf17e5057e0af8e3680170c14016800b0a8a1f7239cc73911d51e6e2698f3f0f351f8e31f84c103f51ba63748f3d0f351f2631687c88fbb0a2c5c44403868a100a22fc45f19f51f66307861114311f5e18b84088fab156c45447c5836e06d44d0424789ee16a4123475190e61f1433745e18ea21784271455f8abe24940da89a48e5b1cb422447cb822e22c23e4c28b1ba10a5e42582968f8f193432d83228f7f1334090827519f50bc616d82f106391ede1a58a0c8e4306ac39046059126404c646409f813e18123dacbe507d91eb67c7831c8207040c64e479f80562e0a3cbc565130d029e053804089fb28a448687b314c10a4e0f48292835f13f40d7440b8c8a191c205429388260a4a3cac15d0fdd077e0ef82ba8f2713343308227020205c2256c4ad044e15e2080c1750202359a35ac01b0d691476060851d063d06ee2d481ba8e93006c3a445578aae1594494478585b61c8a3a0c26b0e81029e02380a68c0b13340908174835f0a240d744ad8992181425644d5888613523bec5910b3223d23b8c0ed04651dae21f8c7314051d7632e8232814f1c8405380c1041912f633a84bc8e9318644de8632873b1d241ce43d5a0220f523aac8710cba196c0358a408e9f01ac0a8822e8e9309ac3a446638346198a3a6c9830ab62c1a3a4c26713711d164aa855b1555)) (q (ReplayFast.packedGroup 6 0x18b406180fb0166011c15182a707b5011e2bb8542805b191c2fd862d08b2123c10580210186386c05989eb0af6150a010c63f0c5a1bdc82e818f171a1684401834080130004323863f00160a5422c836706ee0de479086f70042123c105818f1f56121c03f8803179603dc0e680b3033202dc151841b01f202e407f8009044608fc0b58ffb1f69008622c800b0c8e30a41af86f70c7e3c841b38001052a123c0c78855090e200c07b81cd01b202cc0cc80f5010a0a8c0c0841b017203fc004822307fa08fc0b587011f69002e2488493008e123c57c800b09ca0442005caf90042011c2478493009e37f4050800b0d6a1c0c419821d0dda00b422482a71db100b627582d31c3236cc09d8e308017008405081d715f2002c6fe8019008e124c22c86150996168c1ac845d011600b409a80a70096028c28840a78b46132c02780190c2a02cc36c8157061a09542ff40a180422be40058dfd092600640278047091e18b422c86150222132c2d183590116028405987c905f5028600c85a3011618b4381830b0b860bea025c2330e060c52005caf90042124c0278047091e116430a800b0b1e191432c85a310661c4c10586bf09e60d7c1a28045059208747068ed91b361bb409d8bf51c5a1e3c2438765059a0f5c190400b95f2124c0238407091e002c27286b515fa057c1648e591cc21414723400b88e600640458021009e124c31684590c2a028411988750096029c321871305f60d7c23c800a814f342432f40a18032022c30a80a110ea0fdc053865f016600241518006814f008411081af07ee012c074887515f2013c02384930c5a116430a864310661c4c17d835f026a0ff405180ab01a6029c062847f20de1502053c04f0c8620cc27580a681a710cc21c40ab8a6614d406940a180322be4010848f0926185405080aa814f18b42a0848703be203a050c519049617ec31f81fd2026181466b85211e4228bc2044021892615cc0238493009e18b400c84590c2a028426585a309ca0d6422e82cb014e20cc0ab84ff035606a428c822b07fa0084069831506261ef2069c2c907c207c2010c8330c5a116430a821f090e034c15d80211e1d029e02384931012029a050c047091e124c4048449014e028457485b71dd61ad437640a7803211643228647016a082c02282ca8143011c027862d0032116430a8833066e33ec10580a70cb20cf405040a7809e20cc023862d0032116430a8cfb0416016432c82cb002e0282043c33d034e14ec27f40478926011c2c785a3091e101c35a86ed0e4a091a023c019010e00540238040810f021c00c8493009e18b422c8615014e20cc07e8123034e13fc0ec852908ea087409b86d9041a2b74115413785463982091c0870c5a013c15d80a71066203c00c861508ea0c4432f40fd809e029c41980870032185401584fb08ea197c07e880f0c5a013c00c823481fb0064053804f106613ec01581dc814f006416584930e05021e23b849300322be407e80870c7e191c2438123002a18ac05341238bf60b2c05980b5054e3234404408781fa04d4316801908b2185404384cb14fa0cec0914087810e029a07ecaf9091e04d400c808b0926013c22c8615099a04842438483059604dc07e83410606198409a801905960d0423181f3101239820f9c2cb1012112402c85b70cee2ba418a81f2868302cc3e6800681fb00641658487009e18b430a834101460fcc14b86b301fa05b420e80b48683133400c8a1d02e104de09084cd026e04d4027862d08b2185431f855d08a608943fe8341108606ac28c433b899618aa11ac1dd03bf0c4415d40a189fe198c043c0150e41013e249849103be013c14582890142021a0efc48f0469044610e81de8143132c2d18df90142139401681230676118a043c04f05160a2430184590996168c6fc80a109ca00b4091834304360f3c1e6404f85160a240278111010e00b41a98351091e124c11ac6b5089215dc376821d1ce5057e58a8c6f15f5044624782890516013c18b86030c5a006422c8491092611dc2398175046a20841ab811108ba1dbc182411185120a2c02783170c0618b400c847708e605d411a849109261164410835703620d1422484070d6a1bb40af839702210d5e1a280410b461afc35a84070a89013e1a2828b0512180c316801908b2123c050804f06ae012c406865909261afc0ba84070b121ad411a88210a8b1bb40af88f7072f243c41783968143006422c85a301420d640268040848f2c5c57b8ae3048e2c52232c5770bd510660388676818f12dc06343cd85161f7c66c8ef8859721d43b8807483bf1ad437684491ce5031e56f8a0b15060b2c4774021861a077a005c4910926004c010802900163d6c7a6813508b2185431684190592119406387c901660f342948e590e1a3984723841d8a0a0c82005c1350052004c01080270032185420e85450016124c1648419018e224a288c57f002604d47ad841d092614420f9c1f30d7601f22a2c02710de168c1734433883a15fc09a8013018610cc3f080750a2308744404433885210cc061841d0fba15fc2a2862d0a22184c24985aa8a231074009857f00ea0b24288801b1cc115fe2488135075a0ebc24c841d1102006c35c874d0e322ce43da4419826a0a2c013862d0c62106220ec41d005215fa232c46505161f24059853a8913) (ReplayFast.packedGroup 6 0xc8434680fb09260172050c09f10ba03f4676405d814203ec08081bb13aa01742cb860d0ce6012430989df022a1e1430d8a00822b17e4081c1271bc5017607d86230092184c31d805d13be0a1c08185f9024e05e408f863f06163792081c9ff0c4203ec33980490c261e1416d8a0109a60aa434e8115053e027c280814109e604bc2678a47016a040c440411f8bf2049c0bc84c106b6027c6f3410182020ca208ac60f09a60482040ca3f078a0202080c10100fa0b9431a871700ae0c82080c07d064204344ea40a181420c843468a068143012408f810105b202840918320814302841904101822a2ad40808a80822b01f42c881150c221a2c3bd876d0a262ba42aa84f90baa1dcc0f185bb14d5045608a807c82471644306854a8243115c1e9411f864201f42c68107134104564f786fd100d012603e832100921834083858f022327bc22289de820f1a34190410199d621ec3dc40ff89ee1dda050c07d021a0fb2024c07d064204341f680ff009201f419080630ab6286c4d089d50b460a1c05040ff80fa03fc2ad832081ff0c84024858f00fa03fc4ea879d06aa0d9207fc07d01fe16a42d187c5153e1d943bd881f0f4a268207fc07d01420a044ef40a18c4219642c780fb0f4a27f407f80a109a21de41ef876281ff13dc2d4842f0cde027c24d876a814327f41de83c1140208943608455013e0a72024c07d0202208c190865b01f6168c3f08549057a19342c780ff01422b4c0248ae0814303ec3f085490142286c07e88730926027a050c9df01421cea080c0fb0fc215242c7832104c61d4207fc49701f503f663981ba81f712dc5058321021a12ba06ec0dd042e09ba07cc7b313121e2207bc5e707d903d637d807c81b720dc0dd40918ffe02441f58dce81af06fc3f5409d85b63cac04e883d1121034e16d81011741033655f8959021a27ca063cc670bca1b3a062c7990b9e213408d842280bb0bac4ef405b80ba016a058c05d016102ee02e84b48173017484c40b780ba3f7a055c05d0965029e02e8f6a8143119c426409f90820d243db409b95fe241c08e8114812f046c5b640918ffe084c10a8e828117136c394408980d60b6412088030f8e08ca043c97b021a2bfa042c0a30d0d01fe50988c5012626a202ec07f0c3201fc665805d0f461f9a02ec78f00ba1644373807e810318344b8407f810201fa041c799023606ea040c4930a9a021402ec0810106221c424805d07d9021604280830b1501fe40b8611010a020c2c5889480eb2efc5d885c9178d01667b08070809f1854250404d85de035a025c6110e4901265b18ca0808f17d40dd402d8922123c22440218042133400c802d02dd008623b80190922133401684590f7e012402384930012185401082f51ec219a4226804c804311dc24780190922133401684590f7e01242498009009600842d18449009b033416284648043011c01684cd0d1e11dc2478019092211643df8049023e124c0048615009a11240108059009e0c5436940598eea11c2010c491091e133423b802d0d1e013424980090d6a0082027c0090032116430a862901760a340d085b2809b028c39688fc809711dc24780190922133401684590f7e012402381130926002430a82c704f6292c75b8d8f00960e341c18ebb1d72026c2258427090a11fc3a9829b08c5012e55b8a4f174a282a024c07501ce05c2023c493005a1334248800908b2123c23b8047058e09ec52586bc808f18fc2f9868f106a011c0c5800704361bfa023c16d016e18fc0ae8367090e11fc79081cd01ee111c231814d08961b1c0be8091078d00b6249802d023e048404484910012116430a8047009218a4238804d1e1602cc05d828d03420b8406684ab00961192026c019001200b40b380470092013413d82f5009e292c65d404f811200b4090811f08e218a40b3800908b2185405d828d034208a2026c0710f8e1f62024c02d092220b4024804b008e1244027804c8097123c023802d02ce047c266849100120064148844900963d3c40d81570d561062027c491009215d402385ea809b16dc379404b81e211242d1872c809311dc016404780120b12016c45919f600b4199845d002e00a424880090cf6185402386290b4206247a784aa808f12440168019099a005c0238493001219ec2b688091101011e03a80e702e900b6385845919f6124404f835e80570b1476c40218b6216dc162854e8017413411940098922185422c862d009e002c0048493004220242b98803016900863cf86628013002c249804f0c5a006422c8615001220cc010802d005e123c028804d185a010c614804906b233ec14b8659005611242bb80c70bd6016424382bb061e3e72015c2c9101e120c08386710aee08740158ec8805b116430a80090c5a15f4005402188b2013c30a80090e26002c01084cb0db61164316800b0012013c30a88330a52008426584cd097e131404382530926112402c80c68057366c6ea8edb1daa390406d80968043002430a862d001611640d18c290385002600584930c5a11642fd864700120084023804b13d6082a010c00b08b2191c40180b3004227ac1518e0f0415008600584590c8e00240278493004200a4401802b0c7e17ec322862d0032151c821825714c608bc247820b07ee06341a085a080431164016804b091e0082025c63f0bf6)))) (q (q (q (ReplayFast.packedGroup 6 0x33bc67a852d0b9233e2007c005007a144c00180110cae194c01b852d1a1a3ac402483bb0a5e08cc629849f006a029c0078d02806f083c0028513000617b42f486130a7a15dc1be805500b6023c6748037045a1c9c824869f0d3600ec0538b9f1f4e3152047c5c90009016e0088eab0c26343c670823d00b6330c16282a3054e334c0bf8be080ab004432b86530a5e08cc24f8055189a33f401a85db014d01562e48c551a0e00d4053800f806242ca002c03d0a26000c00886570ca632c46558b530a6214b40718ca3196a0e1c055808f170e015411581a5192e003c1538c9b17aa09240bf805b000a02e464f40558022000c289803d16a632c42988ca30a5a32d4655808f170e02ac61d84170c26174c35a8c9707ba026402a8c9f093e329c85982070e4e31fc7f6819480ab015407180110c2608b47eb82c505460a9c2d78c9b17aa05fc05b409980222d4c01a80031956328c1c3804901c6144c1d68c9f064e08b4393904906621a6c1a781b500dd023e0088cb11956038c0558c3b006a0e1c32b86130ca6023c11985d30d6a0f7404c821918d5026604c81d50d4102ae00886130a5e3e9c0df8c9f170e083c3d8403d802200f45a9800319560e4402485490a26171465a853919460eec1c880110a5e30ec05585f68173127c65340ab8826312a01ec5490a26000c01e85c70ba2343c29c8cef071201241dd852f03ea004475586570c26194c62680350d4a33f424f8b970466085c2ab85d2807b000c2e88b688007000c309821d073600f4055825b09b102ae1cd80030a9202562f685e90c2614f42a8403d800615242f685e90171000e0018011007a02541be839b074e0ecc0058ce716de32c46298cf5014e1a4c7cc836d06d2144c20f84211a26161468b40a783de1f4201ccc53002232c432b86130ca608cc5ce85d30e920f7401c40958c2615dc617403d807a0ecc617403d9d46332400886570c96184c825400b819e2d7401e8b468007002c001408b802207b40f58b528007000c2a480fd0bda17a404580f3014e02ac2a189eb012a2e8a055ce2f0005029e07e8003011603cc053854906fa17b42f480ab01c22cea079c549002217b42f4864b0c2618542a883e50a862f443b482c8815702ac079813b177103ce2a485ed0bd203864f580b98a8638ba055c613058a04bc09d80ab0022184c5de8bb10d121a4c7cc836d0a261542055c01b0a9217b42f485f10c2627ac2a182bb0c02113c215825c8117000c71980a68007029c1cd80a706fa03f400886550cae192c32980ab017232c46738cf5006e0c9c04586af02762f9c04a8c7700061a5438740958022195c329819d054e0694006c2e7037d000e0088cb101c233d432a85ed0bd2195c30986150a8631dc0f480031a2e025464882ed001a0a54079867b193a0f9204ac42b0291022e0088cb101c218544f5808b024e31dc394820f02ba1c3c0798695001a1a7c648809504462e7205cc3b3014d02ae05383b316dd029e0248ea3017203f475180110cae194c213810716de32c402a80e1037e1e7c107821f0a2611fc2438d1317ce0604088853918ee07a4053841b1a063a84218822e814f08e4055851b014d044632a85ed0bd2195c32586530a7e27ac09d86ae820f184c10e40fd81fa32f4005c0510022195c30a8653037e1e7c0e1836307fa002a07ec1b10c2606fc5ab80fd0d623322080c1e9047204cc38740fd8022325c10786130c2a07d434486b90d2a173434f801b132a260c1a682c312f211ac45480a31715033e01b8035188902e642580b9138a2d8205cc38107122d72022c0490caa18543298d0d16de0dfc673835b06c2078402287d680cf184c1d4401180ce144c309801101fa033c0838101090e120c2bb837d075a0ecc02a8c09183e305c6158c27183609140c1841f01c60db482480b8820300442f480fd00ce17b40804107802217a407e80670bda041c080c4870a85033e067830f182103f600880fd019e019c2f485f1056e0c3c7154011819e019c28980110a5a14c40808c11061e041c60f8c31179a305c124817f1d460df41d683b31836309c071805a820f222c5a1410181fa0abc32b80cf0c960a9c18e40d18c2602361dc8576802330bc30980fd011a006c15380670bda185435c821d0e9a0dd42dc811b0bde10dc00881bf0ba63012008c61500ce184c07e821d06ea006c3a686b90022033c13885870e8a0a0c3b380d10f0e140c586408d80ce03f406786550bda195c32586130c2a194c66480110036040413986b9043a1d341ba85b902361f540938bcf05e2023412187c10f26149a080c613037e1fda07ec613058a304207dc5ed0c261524412821c819f184c1648c1080cf184c2b7806680fb184c41340678c26154403386130b6e16c468b4067803616dc68b85ad003616dc68b8ccb0b522c6202ec5d31755012607d849701f6124c1908067024a041c03e83210092225c50084d308ae017422b859713be0b8c269832f1dfe31442d383c30bbe20c4168405d80ba01245008321112e03ec4f787e113be15240508597127e22e40fc83ec80fb012408389a11402134c1908c2104fd012602483210d1a27bc040807c80930124190805d01f61f842a4807d021a27fc05087e3019e2682024c32100fa225c02480fb0c26043445c80fd0ce61e1207ec597022102861ad80a080bb) (ReplayFast.packedGroup 6 0xc047978a271a2a2a82005c011001600be5868839144d00466658a5b0f2e288c483800f822e0ba2005c49709320124249800b0376241452c8799050213841a58b088017124c24c8049001e126402480110016232447c828119320d2c483401191421264024878901f21d6404b8a54801f22f4006ca150bc624e2005c795187a1adc37a80970f5e2952002c4971309000e30980030aee002c001c00d00060ed40028011000a000c1d18094801b0034002800300ca195432b864b0c2618543298875090e304c4048d1719ea011419586af02ea1fba006c00d000a000c309800f0062304c0198551000a0046008802e806703bc27785fc80630344001400f88fe0036001833f0006184c006808d0caa192c3098615001e1452017cd1719621724686400f800a000c30983a319ea304c2a8400d86ce17ba002c0030ca6195c00281bf0086070c0cf874e800b003400280030022195432b86130ca60ed41d783b900d608cc206807d0ba60fa4033400d800a000c00886550cae184c30a8653100621d4399823304b2003402e4005800a13442d2801b161d001600286150006195432b8730800b000c00283b5001a001400180110caa195c32586530772003c5d88bbf0ba21aba007c6130c2a0f92006c615024d001600280030caa192c19f84f080170ee400140058c26013a001c00500060044309800b0a2600c4007800d16a631fc62e8eab16563e84349802f06fa2d142bb8cb0805f004430a866500de30ec01780331e9a04a45d8400d8c26003c018800b0a26001400180110cae194c00681bf1e9a083c1738015032200d4755803918e208e4740901b1f421bbc349826f05fe00dc1be8b450aee343201cc0111d56194c32b81bf05ce064400a820f1e9a144c32a864b0c2a174401c803b05fe00f4037803302522eb43578075052614ac5de403d8d261a647d086f11d0209bc11b8c58807700e430986530022195c0df82e7032200547a68513006e1a4c7d08e810592393a01cc61306fa15dc33640378c2a01bc019812908dd00d601886530022195c00681bf05ce06441178613001e002c289800500062da45a585d10b923a045b78b730dba15dc295904906fa00e2007c0310016001400180110cae184c329800f037e08bc01a803716d22d2c5ab8b4f01162dbc2bb837d0a26184c162829503a61b7482485c916e614ac01c403783d2302201ac0310022001400580030c2632ac63f8c5d192e022c6588577006a0eb464f40358a2600443098375194608b43958f7d058a0a540e94031800a000c0088613006206fc0cf903d041e070c0288035006e32ac5a98c5d170e327c045803b071a32c43f880490742328a01bc0350062067c0e18051037e083c81e80050006184c01b81f503d231c45c08c6518ee00ec2bb87f1074231a201bc003006240f401a819f038601440df820f001600143098b6916962cdc5ae808b007900d63298031207a1954001819f03860144206802f037e083c00580050022184c40880350d0a00dc5b48b3716ba174401ec5c900762dbc5b987f10a562d8201bc6530caa103428986150c1200dc6388ce1047206b41be806f02021a643788bf704dd00de28985d10b9200dc6738c6519d20a4c2958cdc806f144c38f86930d2a3e6434f822d00762e745cf852b172100d60088cab16a62e1c64f87050e3d00c600580050022003401880fb196100c6008800d1876001462e819316a600d40018eab1956184c007800b0a2615dc1be86650d263e840e78e970a561a5c651400d8c260014007800b0a26000c00886570ca600c401b8b69169617442e48e8b16de2dcc36e8577001a14ac824837d046600e65b08a5f045a142201bc00b0c26001400780310a26000c00886570ca63aac01b8c710ba2172463b8c7b0aee0034295837d046631a433286931f3242cc1168c6d093e319201bc00b0c2600140078031006a144c0018e8b0daa3e8434f86930e1e0df45a2805b0aee343401c871f081e339a018c513000a000c5a38c35189a0a4c2e885c9188e314c2958c54801f003c0188b4703d230d2018c1ef00bd003e0088b531876079462e400d8016144c309857706fa00342a48005000600443a1800f16a630ec62e8eab03a219942e9861d0d261cd47d08882801f152428985c9001e2d1c61a8c55052614ac623400f81ca184c2e982f7161e08ec20a818301762d2c01a80b0801b0014001801116d231c46558c4d1d5607a43688e8a8017000c30985510ade34340088cb10b9216dc68b40058006004432b86130ca60724002856f0aa21cfc5b78cb11a1a002c0068c53045607bc2e9892b125217241b9400d8022195c329819d0019002e10781bf002232c4629821119210016002803d000600dc01e805500b6003c00280030062002a02dc0030c260df42bb8eb0806306fc28980310a5a343467a8c5303de33ca018c613073a0bfc0df85130062172462a81ef006a1a5c67c40319a1e33bc626823d03de00d405386930d323e643788a5f01ba33f424f8b968017184c02a800f037e001401e8513000600c4296857700160df402d8cee80633ac41dd80488017002c28985ed0bd2184c29e857706fa172467c8ce918aa08b401880a680ab001401e80030a6214e468685c91a2d003e002803d0006003c01bcb6f0a5a2dcc2e48b68801f001401e8003001e)) (q (ReplayFast.packedGroup 6 0x18b422c8491041604041a2811f014602e405d813301c602ac1ec812d0e5e1d640248025000203cc362845d060a010c27984e2825b1d94415809481c7028c07184ed0dd61d6a08fc00901fe11641b8800e81ff018c05140d7858a035a074c17f1da502c67a581650156024c05840e79a56055c704405f821a003a026c48f009a017a054c31f05b2145c1338e5480bf125c1f2403987ca1654059813100710136089804d003e19d426482db02de03fc34384f101d6125424b8ea101ce017c20080a900260632073c68710ea1c0a026c49702261a1c02680e7090613bc3fa849508fe060c2bb8880809b044c26482db02de1a1c08f8497092a1e8400f82db099219d443a812d01d20b1426f804c825b3f04096833502b605ec2c18094823f125c00f867505b60c7c13c8113099205bc12687db090606241628481023e0aec1458128831b04a40b3418b81a6045c06840e98646013c074822703fd060e0a681591aa506066e98ea9042e3a3a0bfced7094e38fa0bcc17702b205f20b9cdb9100a01fa0b8c60d051d03de05180e301ed05ae0a88ed882cf043c0464049872601220afc37f009105661c2804882af0e0c0244151870e01220a7c38d009105361c8804882930e24024406d80da01220a2c38b009104de1c08048826b0e3c024413388860122098c567009104be2518f928253128c77c412589460562002c2650009048e12f800482430804002411f89ba001208ac4c30009044625f8004821f1184002410b8c7e0012083c5970bc103fe0c38828817b18943f6409d8542003c04a84070036027406986b901fd0276150800f012a006c20383190d72168c0e583bd00460a1420180bc80c70254065809d00c6003a080c559009103f61a4804881f718ec72d40f98b26012207bc0a318fa1a9a079c0d303720372076c43d0091021e3648048801f003c043403f801e00fa06bc00f01ad036e00780da80ff003c03f40e5801e174a071c00f0f9501a6007806881c3003c4e940dd801e26fa069c00f1425034600788f6819f003c45840cb801e27b205dc00f139902e600787fa816f003c53240b1801e2a32055c00f1369029e00789548147003c4d440a1801e231204ec00f1281026e00789828133003c57e4095801e0fb404a810d010d0256007899a80371c64007c01b18d6273c1d2800f19962c1460c83ec801f0024248800e811f122c002404190ea1974037804101da1c22046c2250009022e1a38048805f00bc16d814f0c8e19140208d3102e100be0a281510c8e18fc32182db063e01ac069401f892a008424b802f0d6a0d6c10e8577003e39b2043caab1462022c0438a311556274c41d408b9226045c38c8766810f2aac51887190506319c08d8021160d02167638ec3094e38ea03eceb31d26085c6eb40758b46291a037c6590eb9000e001848880cf000c185405f800615e202ec0030619016e001853a80af000c0cb40558006042a029c0030629014600181a2809f000c32f40438006181a01fcc7d148500ee12885b4806f248c40a401189820012007c27b163a1ad401b8ccb001e004402486cb00761e3c37a84fc807713540028ccb0d961e3c1e586190076132c22d856308863c9c0b984d104ca050425489108077332c01f801b007500fe6658a61121a2cbc3be403b888605cc07b4037801e18bc01084a0801f003c35a802f8006132433a82d90b4602140cb80a3043612f43158d3103860102007c01b002200bc0078230805f006c66588cb12220a045fa878f0f1a3bcc35a80030e0e186416c860b0b4612f446d80050f56187c1758dff0b021292008cccb127a18bc2bb80490ad218bc1628e60801b189c1014005805e125c01b8043000a012401d8939142a06ec1f6806d08860dea002c0051446296c585871b15fd002e25d8048800b00140178043001600fc15e867305e20b6c18e832304c2003426781fb013a19f2006c00b005e00340218a230c221f842a480490bae2bc2006c003000a00bc021800b007e1f842a482bd0ce60bc416d80490b2e0044027831d0646141c256800d014100fe319803f1eb5013e00182bd0ce60bc43f240118b2e157c017800b0fc215243a8400b8022002a022c2dd0dd1010e24c802e8023010c0088a228087004449c859704d6010c6598783078a2ea44f2404380220a8201bc493005d00460088036807b154c024403b810e165c43540398c7602d201bc987006e1644585403784d6316a017c02f19962a6c5118987005e00dc4e181b30aca1e9a01bc987005e1594017800517ea014c3d3878f022606c438380cb0fd2308a01ac43f009100ce1a5804880631644063400d910a16744bd4005800a0034005c00b13e9003601889e51a5a003438b40318062235c0fb88a08063004454d82e302610046308859710ee04344a5400b92b60434561400580620014008800b0d961e3c00d8c3900ae166c54d89c300120a0c04d4031800a0044365878f001b015c511400580160af424c84970926049c00687e100622edc0198005021e28d4455831a8067012448288a1088601b442886d71a550016024800500da34ac43a8670800b25ec00280970eb21e22006c493117a125c0dd8499001a0122018c117023623e2008caa100220b644858a270d52045c82086f9077e338c57985a3161a2c4451284f4802326344e4859b0d52) (ReplayFast.packedGroup 6 0x16602c842700e609f43a387c70109016600d807f052219cc01280890c4e1eb432d872d01e20162044c01b0ce62782012c2910892007c1f880110e8e04bc3e9802480ff0a44224801f07fe100434080eb010a3c342138679004a048a03ec06d1a5500ae2208ace803f006c03e801f0ce600e4528854900fe00ac224807701ea028203fc07d0072022203ec01b0ce60b6c18e8323049e3d4401c802b00020d6c72c81ad00ef01b46a7402b8036126400d8673000201bc528854905b6133c399802f063a0c8c1278279033600ac42a8d4f1cb2053c0504075813e0ec2037c497003500be00d8673005e015a033c4c70036000409381fb00ea01fa014c01b092e12640dd81330051010e32286470166331443a83ab01de1cb2014c029127a006c24c8001005224dc0198067020d00a600d806700de120c24384970932000403680770fc2206433d8dad1b6636d46a384490522107c1ee813900520d846d283270086144c1b787270dc61eec6d884250e79010e00d806f00ee1f8424b807d093201b403388191b660a4409c862508fa0424796804280ef006c31d849900da125c03b80951b2d012602486e50e5d02561f685230b52367203ec01b000e18ec059807780361264000806b105a0904401833f0112378c0c080770a2d01be037806780361264033406f8036025416d8499092e19cc03b80a10152006c04a807701420b6c24c806f00da125c31286730fc2202c440807d059e026415c830f145e399c6db86670fa636d204cc0010dbd01f60008c8880ef006c16d84990ce601ac41684b10d463d6c03b8187022a004c094406f8036025416d84990ce60264035824110061a8c19f832300de18ec03e89188133006c04a82db0932125c33980990142029c054c63b01660c8c0cd805710b9029e00d8001179e126405386cd1cd9029e0008937006624f2050c96d0035026604c81c6813b134c0874099803618ec44040958036025431d8001024e126404c87f51102027405080a382621652050cd23026a143204ec01b0c76126424b844907f60fe4023409980360af431d84990482200c19f8f5b00f2005406081db0131026e098807c8133000409381e70b2a37b204ac01b0002049c31286730406071c1db8e5c812701b40988db280cf0404098893c80a7006c31284d109a6123408a827d0119011e00d8007000219cc03380530072011c04981310151024e00380530002049c55e804680d301b40988d32808f006c000800717b600e4093859500022a2c03489270f9e011a034cdf11a4604d40a681491bce37b46f4844908f611fc1f78def09a6023201cc4990035001e00d8499003619243f08093016a00e4017800700d205dc09b816d0a161a0a01cc001024e00e2049c01b0ce6090428e807880ff000401cc03901b1001e00d87e10c8e17cc405800706ce0cb4324802f0d4606fc03f81cd084e0ef437b87911645001e1b3810b0c92191c6fe847f039a06641de84a7088e001c59e8d310f2200bc0de8b22810b318c224407f816a05b40a2817c80d305e405a4025804a021202fc0231b2600d601180351da1017651f899080a3006c24c8130807f1d642ee8b54806b053476640258ff2055c012401b800200d400d80fe806b027400dc05f0036026c59380a6805b0b6c08a804e80570b6c30b402781d21fe40a880259d9e38f42538eca8047008c0a481591b2d008e0b58d9a8043057c0a78d928033039c703400f9cc2200473140018926124410e8493004a027400081b1001e0064013887e803300640128021000211b427240198926008c0074001891e124c0128021013a006400784910002165c09980db18fa02da012c493092200042bb80d6803300642498001058e0f2417a8e5680470d140114019807e00b400c85a3091e009200cc493005a00fc00780010032123c2728113004a02742cb802a804b124c00080e1001e00d43a84019891e009401683fd068a124c01f8491000200640a183e700a100662488025007e0eac01683fd068a124c2658001085210ac028801904660b142bb870300ba395c76d86671db9014600780e1006a3c6201fc49300421244055402d805a009201ac60d064a03dc1cf81b909da06ea011c023012900ae3b3803e804f124c04c4025963e124c000802a801304cc01a8af48003124c0128027002a116400086470012132c26680ad0c5a0144034800f0222049405180a0804b0004265800900d2101c2668025036230043a58491099a002426584c5064a05cc1cf818b0126036a012c0010996002403484cd080e003c0128141064a02841ca816302c2045c03f40258002132c0048069080e003c26680b10f52124400484cb098a0c941cf802501760374049c0ed09d9009605084cd06023cbc26584c50172024c01240b981a6062c5fe4025804a3922050c4cd0012132c05040b18002132c0048069099a003c05c80a1814202c406740b98012028e07280a2812706e404981bb004a0d7424880ec816303440dc80b881470004265800900d2133400781110162028c06e80b9804a05c2058c00f0172032c08b80b11e622ff205cc069028e37042dd807e8003124c00040ab81ca06fc10e85771c95018e1e8813c80030024000800f08b202ac1b880628157044c05180ab01c21d9a000c4930001009624880fc8003123c00480e1001e))) (q (q (ReplayFast.packedGroup 6 0x861cc8de2803704cc2d68e5d0f1616fc7314015802a008c01c8487004200a400d8e5c8053008c00a8487007201bc000829102720d840164021802a121c01c806f004600a405f8291004100a600a808500821944031864f0cf600e400080af02de00a2013c0270241008e04c80148043008c72e8021006a01ea03ec75907c60c22012c025020500be22480868053040c05587c302023af200bc44918e6397200ac03900de00bc0dd801512860a04014898e802b01bc017801700ee21c4035824100f2200c7ad882d018202fc00a845f03b6020c5c24029800200a2021c1bf0822391a017c06f005e00e4021826b0266397404a833f00da3612030c449014d010e0378039026639743c58291012a02a4017801700860cfc6a78e5304d201f400f805700c21d04136891a80fb0cfc0e38e61026a215472c405380d602943af402f805e0004039402f807211a400b806f02663974021833f0892014c00f802f1cc2040403e4053838e015c36f80911c8d009604e8052802f00040564013810221d4416807910e23d6c19f8025017e030c00980171cba055433880a30e221012056c039015902c609385951bc502b60378103010604cc72e833f0efd02ae3c082e5000e0464039407192e609ac03840a981ea112472e408b811603b43cc407b9d8201ec6c940a782663972051c1330e71006e2a480a302a2006a052c64f0ca21e4a003c007108d006e07d801a814710d400d400d801a006a01dc0070075028600380c4813f213c00d409b800e143a04cc81900350256003836a8127001c3204091800e0b5a047c10500350226313801a810b189400d4081893a006a03fc007159101f6003895c80e7001c0664071800e2ae2034c00713e1019e00382f880c7001c17a4061800e0bca02cc0071265013600389f8809715ac00d4047800e09da022c63b00350106101801a807f001c4cf401f8c6e006a008c007057d0016025803f1cca006c0038e5d000a18ec24c80111266024c03588030482007c45b80450136267a008c01b1cba18ec023800505c613b43b083c5008224c45f680111339010600d8e5d0c7637b40518e72807f00fc00384d71cb900fe002801b000e1fd4320881c803f04646f64005808e044c01c8005126e01b409f4005808e010416f812702261e6c08a801f021e001426884e7007e12e2025c007019a24dc0408a188083006c089804700821e6c49b804b027d01060208295024e05740898047003e399409f804d05c613b471b875b0296018a026c0070036012c499401f824e0454085804702d2006c72e8639009e163c00f404b893201b2023c06f0375010600382bf1cb900de3f9875e805f01b40288d9a805b006c07c85490c7603ec21a81571cb100a63cc80330f3206ec0418786804b37f4416808e803f3094392401d803601b4034863b1a5500260038009003a16f400380cd0c6a1c5c38a8ef3160a1a2c2ec80a4803b00244bf401982660072004c007019a18342cb80810b820ce2003c01b003e00240038001093200a400c881505b200bc2d181270f860092014c01b0012126401481b70033006c0048131000e000403787990266006431d806d005a3a4c19f8d68805b006c0048131000e000403787990266006415e863b0dbe3d34401809305221cda00fc01b0012001c000806f0f32006431d8029003e2bb40db855b093204cc224809310063a4a00fc007000201bc3cc84410b32012c0144011808a024a004c01b000e0004037897f0012126400f4009800200442ca800712fe165c014802f129200242dd4011800e00044bf859700521d9c4a440098052000401b40078052046c00d8019057a01042cd859700de00244d5801b0b1e006431d8007005219cc2b0802d137a004416a8755008d002600d80190c76001c2c78bdb005216442cb804d0ac20044037801b0b2e204424c8008809b006c00c82bd14cd01060638028804b006c00c863b0e4601a200fc01b003218ec000844906b603d40d681011dc9002622480090036006431d8131012620b470c40198036006433980bc8033006c4ba80290082165c00c81330095006600d8019004a01042cb88130a9225d400f80290002049c02680331672381c59688991146019c1ad404d8036000424b87988083007c00c88a5000225fc014811d003e00040814019809a006c02c801b12ea006401481b7008201840388133092e00a40188b1280e3006c409801f0002049c428406180520004549828318ce16445824041805206dc00f804080b325d400f8001024e37dc401807c809b007c014810d008300043e14025809a007c01480010b3d006600d8497003619cc14880190f5a1b0c16c819b00e1006600d844900320fe41fe82910fc2009431981fb00b2050c038801f00020d840f08153040a010202cc01b003e112400c83f9004a18cc0fd87e107de0ff414880d50852082433c819b008315241a2801f00020d840f0812b038a19c404888af020e22b2012c3ab0033006c1488449003e19cc00c80ef08a2035402083230f5a00943f0404185b20f52012c01b038203bc2288425089220fc205819b03f6168c020401980360a4422486730032066c03982d90b4600943d6863305a9006600d80590ce6018403f801b1026152421d801f005200040938019108a1f0c335890080ff007c00084870efd) (ReplayFast.packedGroup 5 0x1bc0dd84d109a604540b3800105ba005c037800d0376044c385817500d61a0400180050ba2172c008400f80de06ec27482c10ead002e023806d0262003c00f800b1b15003e0008dfd001e01e452380931dbe000403a40178072005a00cc9310ab627a200bc01700320164036806f037604cc09f4019803201b4098801d105a356200cc01712620b8c00b806f003206ea00fc03f00b2099c00f40178002005c03980c70062165c03f401d84d604c400e82411c09007e0368131013d005e000806f002e1e6404b87170062017200bc001003e005c004401f8e3a0e7c276801b807204ca00bc86b012e01f200ac30709d9000e15280028027011400140119e061104034400f80d6196432d8690801b0044001400b84d209ac48c400380de000c00d800b0102012c05880511cc1002e0018013000201dc0584003802e005400980b30036002c01c800d0042025400f82ad000614a40074021802a02cc00f82ad000614a429b805e8007000c00a401f802a02243de84870a8d003601c800b002e004c00d801501120ad414582b11cc6071c14c8e59001a398409a81450b8e397401d8d84801b14c4016400b801600e4291400b8036005472e800b0ca20b74006804b0041002e00b8013002a022400f802305620acc682808f09060a2401c84870016009c3708275062d008e00d80130a5a008a00fc01b002a005c044801f0312061415882b50a72147a00fc01b002a004c05980170112009400f804b0a4a14b4295805505623414005812909061b84000808d009e0fd40174025802e006c012801501120bf2012c01b0026008e29c803900bd005e01c8017002a004c059801b0046003402f864f0ca200940148487180e0a2c06f809b00023272014c2ab00b50096011801308f6017a011c013003e3974059802100ae01dc07a40218266010a00bc78b0522019a009c01b0026008c00b887510e201e441680bf08bd005e01188750042222c438833f105a397421680171c0e380c045806100e10086010801480470054040804b0043014c00640138072008419580130d5a008421d801300ca1834080859700461c943cc402380660122010ce5d0002049c09980831bc5006e011801b1a9d005e0418449002e397408d802a8037006c01c8570803700e443a8001002a00343278651006e00e40008127004200f470680390002006c0414023804600e4012863d00022f3c2438980804b008c01c8e5d029e00a423f8ec7090e38a4000813b004a0282014c023090e00a2011c0391cb605440118e5c8053019401c8855038d008e0328039000200b422483ef07f221540e38de30906020c72f84d302cd)) (q (ReplayFast.packedGroup 2 0x3562003c55b00320b8c026400599b60162001c001002e01bc0dd80030012165408c800704d6006c00a4003800201bc0dd8003001a00e4099800b000a133c224400d80022a2c06480588007000416e801700de06ec0898003001a265c25c8005022a043c268808d0d0205d2006c06f003606ea001c00f0bb2) (ReplayFast.packedGroup 1 0x26000400b800302360022001c003000a0fb42d480071cea19fc01c807900da))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29461 : (runProg 6 (evenMask 217) (s29461,get4 s29461 0) p29461).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1.H1 := by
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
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
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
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
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4381 := (m.poolC true [28, 41] [2] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5934 := (m.poolC false [39] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6109 := (m.poolC false [9, 15] [57] 0 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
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
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 30] [57] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6329 := (m.poolC false [15, 39] [57] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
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
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [27, 30] [57] 0 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h12 h16 h28 h30 h46 h56 h63 h64 h76 h80 h84 h90 h93 h107 h108 h114 h117 h120 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s29461 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4258 u90 90) u93 93),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1047,(R Z5355 u90 90),Z1047,Z1047⟩,⟨Z1966,Z6284,Z1966,Z1966⟩,⟨(R u121 Z2961 121),Z7102,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4666,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u57 Z1239 57),(R (R Z5528 u93 93) u117 117),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u108 (R u107 Z2221 107) 108),Z6452,(R u108 (R u107 Z2221 107) 108),(R u108 (R u107 Z2221 107) 108)⟩,⟨Z3323,(R Z7502 u28 28),Z3323,Z3323⟩⟩,⟨⟨(R u65 Z418 65),(R Z5017 u117 117),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R (R Z1627 u16 16) u28 28) u30 30),Z5766,(R (R (R Z1627 u16 16) u28 28) u30 30),(R (R (R Z1627 u16 16) u28 28) u30 30)⟩,⟨Z2563,Z6664,Z2563,Z2563⟩,Z3574⟩,⟨⟨(R u7 Z723 7),(R (R Z5153 u84 84) u117 117),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1821,Z6050,Z1821,Z1821⟩,⟨Z2732,Z6820,Z2732,Z2732⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4328,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1105,(R Z5390 u90 90),Z1105,Z1105⟩,⟨(R u7 Z1996 7),(R (R Z6324 u16 16) u80 80),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u63 (R u57 Z3031 57) 63),(R (R Z7197 u16 16) u80 80),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨Z292,(R Z4913 u84 84),Z292,Z292⟩,⟨Z1368,(R Z5564 u93 93),Z1368,Z1368⟩,⟨(R u108 (R Z2294 u76 76) 108),Z6504,(R u108 (R Z2294 u76 76) 108),(R u108 (R Z2294 u76 76) 108)⟩,⟨Z3375,(R Z7633 u28 28),Z3375,Z3375⟩⟩,⟨⟨Z484,(R Z5061 u84 84),Z484,Z484⟩,⟨(R Z1657 u80 80),Z5878,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨Z2633,Z6726,Z2633,Z2633⟩,Z3620⟩,⟨⟨(R u65 Z845 65),(R Z5196 u90 90),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u108 Z1852 108),Z6100,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R u62 Z2792 62),Z6856,(R u62 Z2792 62),(R u62 Z2792 62)⟩,Z3874⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4400 u93 93) u114 114),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u7 Z1143 7),(R (R Z5427 u93 93) u117 117),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u56 Z2044 56),(R Z6364 u28 28),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R (R u62 (R (R (R Z3194 u30 30) u46 46) u61 61) 62) u64 64),(R Z7360 u28 28),(R (R u62 (R (R (R Z3194 u30 30) u46 46) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3194 u30 30) u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4946 u90 90) u114 114),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R Z1442 u84 84) u90 90),Z5615,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u126 Z2382 126),(R Z6548 u28 28),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3445,(R Z7741 u28 28),Z3445,Z3445⟩⟩,⟨⟨Z599,(R (R Z5086 u84 84) u90 90),Z599,Z599⟩,⟨(R u65 Z1704 65),Z5968,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2662,Z6765,Z2662,Z2662⟩,Z3707⟩,⟨⟨(R (R Z913 u84 84) u114 114),(R Z5271 u114 114),(R (R Z913 u84 84) u114 114),(R (R Z913 u84 84) u114 114)⟩,⟨Z1879,Z6152,Z1879,Z1879⟩,⟨(R (R Z2877 u117 117) u127 127),Z6918,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,(R Z4060 u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4494,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1182,(R Z5488 u114 114),Z1182,Z1182⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z6412 u28 28),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u63 Z3228 63),(R (R (R Z7451 u16 16) u28 28) u80 80),(R u63 Z3228 63),(R u63 Z3228 63)⟩⟩,⟨⟨(R u7 Z340 7),Z4981,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1554,(R Z5689 u117 117),Z1554,Z1554⟩,⟨(R u107 Z2440 107),Z6610,(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3519,Z7798,Z3519,Z3519⟩⟩,⟨⟨(R (R (R Z675 u16 16) u30 30) u46 46),(R Z5125 u84 84),(R (R (R Z675 u16 16) u30 30) u46 46),(R (R (R Z675 u16 16) u30 30) u46 46)⟩,⟨(R Z1762 u114 114),Z6002,(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨Z2682,(R Z6796 u28 28),Z2682,Z2682⟩,Z3764⟩,⟨⟨Z969,(R (R Z5329 u90 90) u93 93),Z969,Z969⟩,⟨Z1927,Z6214,Z1927,Z1927⟩,⟨(R u57 Z2945 57),(R (R Z7071 u16 16) u80 80),(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z4150 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4274 u90 90),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z1073 u93 93) u117 117),(R (R Z5359 u90 90) u117 117),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨Z1974,(R (R Z6298 u16 16) u80 80),Z1974,Z1974⟩,⟨Z2965,(R Z7130 u28 28),Z2965,Z2965⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4688 u114 114),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u121 Z1276 121),(R Z5537 u93 93),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u108 (R u107 Z2225 107) 108),Z6468,(R u108 (R u107 Z2225 107) 108),(R u108 (R u107 Z2225 107) 108)⟩,⟨Z3331,Z7516,Z3331,Z3331⟩⟩,⟨⟨(R u65 Z427 65),(R Z5032 u117 117),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R Z5817 u114 114),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨Z2581,Z6672,Z2581,Z2581⟩,Z3593⟩,⟨⟨(R u71 Z746 71),(R Z5167 u84 84),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1828,Z6060,Z1828,Z1828⟩,⟨(R Z2741 u61 61),Z6832,(R Z2741 u61 61),(R Z2741 u61 61)⟩,Z3837⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4350,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1123,(R (R Z5397 u90 90) u114 114),Z1123,Z1123⟩,⟨(R u71 Z2012 71),(R (R Z6332 u16 16) u80 80),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 (R u107 Z3058 107) 121),(R Z7249 u28 28),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨Z296,(R Z4919 u84 84),Z296,Z296⟩,⟨Z1376,(R (R (R Z5573 u93 93) u114 114) u117 117),Z1376,Z1376⟩,⟨Z2313,Z6512,Z2313,Z2313⟩,⟨Z3385,(R Z7692 u28 28),Z3385,Z3385⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R (R Z5067 u84 84) u114 114),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R u1 Z1666 1),Z5906,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2643,Z6737,Z2643,Z2643⟩,Z3645⟩,⟨⟨(R u65 Z853 65),(R Z5206 u90 90),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1856,(R (R Z6112 u16 16) u80 80),Z1856,Z1856⟩,⟨(R u63 (R u56 Z2827 56) 63),Z6864,(R u63 (R u56 Z2827 56) 63),(R u63 (R u56 Z2827 56) 63)⟩,Z3878⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4407 u93 93) u117 117),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u7 Z1149 7),(R Z5439 u117 117),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2077 u120 120),Z6376,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u126 Z3199 126),(R (R Z7403 u16 16) u80 80),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u71 Z326 71),Z4958,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R Z5639 u114 114) u117 117),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R u126 Z2390 126),(R Z6562 u28 28),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3451,(R Z7746 u28 28),Z3451,Z3451⟩⟩,⟨⟨Z615,(R (R Z5105 u84 84) u93 93),Z615,Z615⟩,⟨Z1724,Z5976,Z1724,Z1724⟩,⟨Z2666,(R (R Z6779 u16 16) u80 80),Z2666,Z2666⟩,Z3715⟩,⟨⟨Z917,Z5290,Z917,Z917⟩,⟨Z1894,Z6168,Z1894,Z1894⟩,⟨(R u56 Z2888 56),Z6948,(R u56 Z2888 56),(R u56 Z2888 56)⟩,Z4103⟩⟩,⟨⟨⟨(R u12 Z159 12),Z4508,(R u12 Z159 12),(R u12 Z159 12)⟩,⟨(R u56 Z1197 56),(R Z5499 u117 117),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨Z2136,Z6422,Z2136,Z2136⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R Z7461 u16 16) u80 80),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u71 Z363 71),Z4992,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u63 Z1563 63),(R Z5698 u117 117),(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨(R (R (R (R Z2477 u16 16) u44 44) u46 46) u64 64),Z6626,(R (R (R (R Z2477 u16 16) u44 44) u46 46) u64 64),(R (R (R (R Z2477 u16 16) u44 44) u46 46) u64 64)⟩,⟨Z3531,Z7832,Z3531,Z3531⟩⟩,⟨⟨Z684,(R Z5131 u84 84),Z684,Z684⟩,⟨(R Z1787 u43 43),Z6010,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2686,Z6804,Z2686,Z2686⟩,Z3780⟩,⟨⟨Z976,(R (R (R Z5334 u90 90) u93 93) u114 114),Z976,Z976⟩,⟨Z1937,Z6232,Z1937,Z1937⟩,⟨(R u121 Z2949 121),(R (R Z7075 u16 16) u80 80),(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R (R Z4168 u84 84) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4294 u90 90),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1077,(R (R Z5367 u90 90) u114 114),Z1077,Z1077⟩,⟨(R u7 Z1981 7),(R (R (R Z6310 u16 16) u28 28) u80 80),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7145,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨Z259,Z4703,Z259,Z259⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5544 u93 93),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u108 (R u107 Z2270 107) 108),Z6486,(R u108 (R u107 Z2270 107) 108),(R u108 (R u107 Z2270 107) 108)⟩,⟨Z3341,(R Z7529 u28 28),Z3341,Z3341⟩⟩,⟨⟨Z436,(R (R Z5043 u114 114) u117 117),Z436,Z436⟩,⟨Z1639,(R Z5833 u117 117),Z1639,Z1639⟩,⟨Z2586,Z6688,Z2586,Z2586⟩,Z3610⟩,⟨⟨Z811,(R (R Z5174 u84 84) u117 117),Z811,Z811⟩,⟨Z1837,Z6074,Z1837,Z1837⟩,⟨(R u62 (R u56 Z2774 56) 62),(R Z6840 u28 28),(R u62 (R u56 Z2774 56) 62),(R u62 (R u56 Z2774 56) 62)⟩,Z3860⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4374 u93 93),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1127,(R (R Z5406 u90 90) u114 114),Z1127,Z1127⟩,⟨(R u71 Z2019 71),(R (R Z6346 u16 16) u80 80),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R Z3092 u44 44) u64 64),Z7285,(R (R Z3092 u44 44) u64 64),(R (R Z3092 u44 44) u64 64)⟩⟩,⟨⟨(R u7 Z305 7),Z4935,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1388,Z5590,Z1388,Z1388⟩,⟨(R (R Z2320 u46 46) u61 61),Z6526,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3425,Z7717,Z3425,Z3425⟩⟩,⟨⟨(R u12 Z499 12),(R (R (R Z5074 u84 84) u90 90) u93 93),(R u12 Z499 12),(R u12 Z499 12)⟩,⟨(R u1 Z1678 1),Z5930,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2649,Z6743,Z2649,Z2649⟩,Z3661⟩,⟨⟨Z864,(R Z5227 u93 93),Z864,Z864⟩,⟨Z1860,Z6126,Z1860,Z1860⟩,⟨(R u63 Z2836 63),Z6872,(R u63 Z2836 63),(R u63 Z2836 63)⟩,Z3882⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4415 u93 93),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u71 Z1165 71),Z5459,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2081 u120 120),Z6392,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u126 Z3203 126),(R (R Z7421 u16 16) u80 80),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4967 u93 93),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5657 u114 114),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2401,Z6580,Z2401,Z2401⟩,⟨Z3458,(R Z7752 u28 28),Z3458,Z3458⟩⟩,⟨⟨Z625,(R (R Z5110 u84 84) u93 93),Z625,Z625⟩,⟨Z1740,Z5984,Z1740,Z1740⟩,⟨(R u56 Z2671 56),(R (R Z6785 u16 16) u80 80),(R u56 Z2671 56),(R u56 Z2671 56)⟩,Z3739⟩,⟨⟨Z941,(R Z5301 u114 114),Z941,Z941⟩,⟨(R Z1918 u117 117),Z6180,(R Z1918 u117 117),(R Z1918 u117 117)⟩,⟨(R u56 Z2897 56),Z6987,(R u56 Z2897 56),(R u56 Z2897 56)⟩,(R (R Z4126 u84 84) u90 90)⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z4571,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1210,(R Z5514 u93 93),Z1210,Z1210⟩,⟨(R u108 Z2166 108),Z6430,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u126 Z3302 126),(R (R Z7472 u16 16) u80 80),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u71 Z370 71),Z5002,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1585,(R Z5726 u114 114),Z1585,Z1585⟩,⟨(R Z2504 u80 80),Z6636,(R Z2504 u80 80),(R Z2504 u80 80)⟩,Z3550⟩,⟨⟨(R Z702 u80 80),(R Z5138 u84 84),(R Z702 u80 80),(R Z702 u80 80)⟩,⟨(R Z1791 u43 43),Z6024,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R (R (R Z2715 u84 84) u114 114) u120 120),(R Z6808 u28 28),(R (R (R Z2715 u84 84) u114 114) u120 120),(R (R (R Z2715 u84 84) u114 114) u120 120)⟩,Z3803⟩,⟨⟨Z983,(R Z5341 u90 90),Z983,Z983⟩,⟨Z1952,Z6248,Z1952,Z1952⟩,⟨(R u121 Z2953 121),(R (R Z7080 u16 16) u80 80),(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R (R Z4176 u84 84) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4313 u93 93),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1095,(R (R Z5376 u90 90) u114 114),Z1095,Z1095⟩,⟨(R u7 Z1990 7),(R (R Z6316 u16 16) u80 80),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u63 (R u57 Z3019 57) 63),Z7165,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨Z270,(R Z4904 u84 84),Z270,Z270⟩,⟨Z1358,(R Z5559 u93 93),Z1358,Z1358⟩,⟨(R u108 (R u107 Z2276 107) 108),(R Z6496 u28 28),(R u108 (R u107 Z2276 107) 108),(R u108 (R u107 Z2276 107) 108)⟩,⟨Z3357,Z7586,Z3357,Z3357⟩⟩,⟨⟨(R u12 Z453 12),(R (R Z5057 u84 84) u90 90),(R u12 Z453 12),(R u12 Z453 12)⟩,⟨(R Z1653 u80 80),(R (R Z5853 u114 114) u117 117),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨Z2623,Z6712,Z2623,Z2623⟩,Z3616⟩,⟨⟨(R u1 Z828 1),(R Z5185 u84 84),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1848,Z6084,Z1848,Z1848⟩,⟨(R u62 (R u56 Z2786 56) 62),(R Z6845 u28 28),(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩,Z3864⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4382 u93 93),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u7 Z1135 7),(R Z5420 u93 93),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2024,Z6356,Z2024,Z2024⟩,⟨(R u108 Z3116 108),Z7309,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4940 u90 90),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1392,Z5601,Z1392,Z1392⟩,⟨Z2346,(R Z6533 u28 28),Z2346,Z2346⟩,⟨Z3434,(R Z7734 u28 28),Z3434,Z3434⟩⟩,⟨⟨(R Z540 u76 76),(R (R Z5080 u84 84) u90 90),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u65 Z1695 65),Z5956,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2658,Z6756,Z2658,Z2658⟩,Z3670⟩,⟨⟨Z882,Z5245,Z882,Z882⟩,⟨(R u108 Z1864 108),Z6138,(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R Z6886 u16 16) u80 80),(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩,Z3886⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4452,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u71 Z1172 71),Z5481,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z6402,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u126 Z3207 126),(R (R (R Z7445 u16 16) u28 28) u80 80),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z334,(R Z4972 u93 93),Z334,Z334⟩,⟨(R u126 Z1541 126),Z5670,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u63 Z2417 63),Z6596,(R u63 Z2417 63),(R u63 Z2417 63)⟩,⟨Z3503,(R Z7761 u28 28),Z3503,Z3503⟩⟩,⟨⟨(R Z650 u93 93),(R Z5117 u84 84),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨Z1756,(R Z5992 u28 28),Z1756,Z1756⟩,⟨(R u56 Z2678 56),(R (R Z6791 u16 16) u80 80),(R u56 Z2678 56),(R u56 Z2678 56)⟩,Z3759⟩,⟨⟨Z961,(R (R Z5323 u90 90) u117 117),Z961,Z961⟩,⟨(R Z1922 u117 117),(R Z6196 u28 28),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u57 Z2933 57),(R (R Z7038 u16 16) u80 80),(R u57 Z2933 57),(R u57 Z2933 57)⟩,(R Z4138 u84 84)⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),Z4642,(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z5521 u93 93),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2187,Z6444,Z2187,Z2187⟩,⟨Z3317,(R Z7491 u28 28),Z3317,Z3317⟩⟩,⟨⟨(R u1 Z398 1),Z5013,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1603 u93 93) u127 127),(R (R Z5739 u114 114) u117 117),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨(R u57 Z2518 57),Z6650,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3568⟩,⟨⟨(R u7 Z716 7),(R Z5146 u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u107 Z1808 107),Z6040,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨Z2722,Z6813,Z2722,Z2722⟩,Z3826⟩,⟨⟨Z1023,(R (R Z5346 u90 90) u114 114),Z1023,Z1023⟩,⟨Z1961,Z6264,Z1961,Z1961⟩,⟨(R u121 Z2957 121),Z7090,(R u121 Z2957 121),(R u121 Z2957 121)⟩,Z4235⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4260 u90 90) u93 93),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1049,(R Z5356 u90 90),Z1049,Z1049⟩,⟨Z1971,Z6292,Z1971,Z1971⟩,⟨(R u121 Z2962 121),(R Z7118 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4675 u114 114),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u57 Z1242 57),(R Z5530 u93 93),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u108 (R u107 Z2222 107) 108),(R Z6456 u28 28),(R u108 (R u107 Z2222 107) 108),(R u108 (R u107 Z2222 107) 108)⟩,⟨Z3325,(R Z7512 u28 28),Z3325,Z3325⟩⟩,⟨⟨(R u65 Z421 65),Z5019,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5768 u114 114),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2572,Z6666,Z2572,Z2572⟩,Z3575⟩,⟨⟨(R u7 Z725 7),(R Z5155 u84 84),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1822,Z6052,Z1822,Z1822⟩,⟨Z2735,Z6822,Z2735,Z2735⟩,Z3832⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4330,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1108,(R (R Z5391 u90 90) u114 114),Z1108,Z1108⟩,⟨(R u7 Z1997 7),(R (R Z6328 u16 16) u80 80),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z3046 121),(R (R Z7199 u16 16) u80 80),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z293,(R Z4914 u84 84),Z293,Z293⟩,⟨Z1372,(R (R Z5566 u93 93) u114 114),Z1372,Z1372⟩,⟨Z2295,Z6506,Z2295,Z2295⟩,⟨Z3380,(R Z7650 u28 28),Z3380,Z3380⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z5063 u84 84),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R Z1658 u80 80),(R (R Z5894 u16 16) u80 80),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨Z2635,(R (R Z6733 u16 16) u80 80),Z2635,Z2635⟩,Z3633⟩,⟨⟨(R u65 Z847 65),(R Z5198 u90 90),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u108 Z1853 108),Z6102,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u126 Z2818 126),Z6858,(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4403 u93 93),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u7 Z1145 7),(R Z5429 u93 93),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u56 Z2047 56),Z6368,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u126 Z3195 126),(R (R Z7398 u16 16) u80 80),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4947 u90 90),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R Z1443 u76 76) u90 90),(R Z5626 u114 114),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R u126 Z2384 126),(R Z6550 u28 28),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3446,(R Z7742 u28 28),Z3446,Z3446⟩⟩,⟨⟨Z603,(R Z5095 u84 84),Z603,Z603⟩,⟨Z1706,(R (R Z5970 u16 16) u80 80),Z1706,Z1706⟩,⟨Z2663,(R Z6769 u28 28),Z2663,Z2663⟩,Z3708⟩,⟨⟨(R (R (R Z914 u84 84) u90 90) u114 114),(R Z5286 u114 114),(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R Z914 u84 84) u90 90) u114 114)⟩,⟨Z1885,Z6162,Z1885,Z1885⟩,⟨(R u56 Z2879 56),(R (R (R Z6936 u16 16) u28 28) u80 80),(R u56 Z2879 56),(R u56 Z2879 56)⟩,Z4082⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4496,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u56 Z1191 56),(R Z5490 u117 117),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6416,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u63 Z3229 63),(R (R (R Z7452 u16 16) u28 28) u80 80),(R u63 Z3229 63),(R u63 Z3229 63)⟩⟩,⟨⟨(R u7 Z341 7),Z4983,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u63 Z1557 63),Z5691,(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R Z2451 u127 127),Z6612,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3521,Z7801,Z3521,Z3521⟩⟩,⟨⟨(R (R (R Z676 u16 16) u30 30) u46 46),(R Z5127 u84 84),(R (R (R Z676 u16 16) u30 30) u46 46),(R (R (R Z676 u16 16) u30 30) u46 46)⟩,⟨(R Z1763 u114 114),Z6004,(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R u56 Z2683 56),Z6797,(R u56 Z2683 56),(R u56 Z2683 56)⟩,Z3775⟩,⟨⟨Z971,(R (R Z5330 u90 90) u93 93),Z971,Z971⟩,⟨Z1928,Z6216,Z1928,Z1928⟩,⟨(R u57 Z2946 57),(R (R (R Z7072 u16 16) u28 28) u80 80),(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R Z4162 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4276 u90 90),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R Z1074 u93 93) u117 117),(R Z5361 u90 90),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨Z1975,(R (R Z6300 u16 16) u80 80),Z1975,Z1975⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7132 u28 28),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4695 u117 117),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u121 Z1277 121),(R (R Z5538 u93 93) u117 117),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u107 Z2233 107),Z6472,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3333,Z7520,Z3333,Z3333⟩⟩,⟨⟨(R u65 Z428 65),Z5034,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1633,(R (R Z5824 u114 114) u117 117),Z1633,Z1633⟩,⟨Z2582,Z6680,Z2582,Z2582⟩,Z3594⟩,⟨⟨(R u71 Z748 71),(R (R Z5168 u84 84) u117 117),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1830,(R Z6062 u28 28),Z1830,Z1830⟩,⟨(R Z2743 u61 61),Z6837,(R Z2743 u61 61),(R Z2743 u61 61)⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4354 u117 117),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1124,(R (R Z5399 u90 90) u117 117),Z1124,Z1124⟩,⟨(R u71 Z2013 71),(R (R Z6338 u16 16) u80 80),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z3059 121),(R Z7252 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z297,(R Z4921 u90 90),Z297,Z297⟩,⟨Z1378,(R (R Z5575 u93 93) u114 114),Z1378,Z1378⟩,⟨(R (R Z2316 u46 46) u61 61),Z6514,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3386,(R Z7695 u28 28),Z3386,Z3386⟩⟩,⟨⟨(R Z491 u90 90),(R Z5068 u84 84),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R u1 Z1672 1),Z5910,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2645,(R Z6738 u28 28),Z2645,Z2645⟩,Z3649⟩,⟨⟨(R u65 Z854 65),(R Z5216 u114 114),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1857,Z6114,Z1857,Z1857⟩,⟨(R u56 Z2828 56),Z6866,(R u56 Z2828 56),(R u56 Z2828 56)⟩,Z3879⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4408 u93 93) u117 117),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u71 Z1158 71),Z5441,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2078,Z6380,Z2078,Z2078⟩,⟨(R u126 Z3200 126),(R (R Z7409 u16 16) u80 80),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4960 u114 114),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1459,(R Z5641 u114 114),Z1459,Z1459⟩,⟨(R u126 Z2391 126),(R Z6564 u28 28),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3452,(R Z7748 u28 28),Z3452,Z3452⟩⟩,⟨⟨Z620,(R (R Z5107 u84 84) u93 93),Z620,Z620⟩,⟨Z1726,Z5978,Z1726,Z1726⟩,⟨(R u56 Z2667 56),(R (R Z6780 u16 16) u80 80),(R u56 Z2667 56),(R u56 Z2667 56)⟩,Z3733⟩,⟨⟨Z926,(R Z5292 u114 114),Z926,Z926⟩,⟨Z1895,Z6172,Z1895,Z1895⟩,⟨(R u56 Z2890 56),(R Z6949 u28 28),(R u56 Z2890 56),(R u56 Z2890 56)⟩,(R Z4121 u84 84)⟩⟩,⟨⟨⟨Z160,Z4524,Z160,Z160⟩,⟨(R u56 Z1200 56),(R Z5509 u93 93),(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨(R (R Z2157 u44 44) u46 46),Z6424,(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R Z7463 u16 16) u80 80),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u71 Z364 71),Z4995,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u63 Z1566 63),Z5700,(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R (R (R Z2478 u16 16) u46 46) u64 64),Z6628,(R (R (R Z2478 u16 16) u46 46) u64 64),(R (R (R Z2478 u16 16) u46 46) u64 64)⟩,⟨Z3534,Z7848,Z3534,Z3534⟩⟩,⟨⟨(R Z699 u80 80),(R (R Z5132 u84 84) u114 114),(R Z699 u80 80),(R Z699 u80 80)⟩,⟨Z1788,Z6012,Z1788,Z1788⟩,⟨Z2700,Z6805,Z2700,Z2700⟩,Z3783⟩,⟨⟨Z977,(R (R (R Z5336 u90 90) u93 93) u117 117),Z977,Z977⟩,⟨(R Z1945 u46 46),(R (R Z6236 u16 16) u80 80),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u121 Z2950 121),(R (R Z7076 u16 16) u80 80),(R u121 Z2950 121),(R u121 Z2950 121)⟩,(R Z4171 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4295 u90 90),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1079,(R Z5371 u90 90),Z1079,Z1079⟩,⟨(R u7 Z1984 7),(R (R (R Z6312 u16 16) u28 28) u80 80),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7147,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z267,Z4704,Z267,Z267⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R Z5545 u93 93) u114 114),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u108 (R u107 Z2271 107) 108),Z6488,(R u108 (R u107 Z2271 107) 108),(R u108 (R u107 Z2271 107) 108)⟩,⟨Z3351,Z7559,Z3351,Z3351⟩⟩,⟨⟨Z440,(R Z5045 u114 114),Z440,Z440⟩,⟨Z1641,(R (R Z5839 u114 114) u117 117),Z1641,Z1641⟩,⟨Z2613,Z6702,Z2613,Z2613⟩,Z3613⟩,⟨⟨(R u1 Z814 1),(R (R Z5178 u84 84) u114 114),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1844 u44 44),Z6076,(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R u62 Z2777 62),(R Z6841 u28 28),(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z3861⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4376 u93 93),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1128,(R Z5410 u90 90),Z1128,Z1128⟩,⟨(R u71 Z2021 71),(R (R Z6348 u16 16) u80 80),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R Z3093 u28 28) u64 64),(R (R (R Z7297 u16 16) u28 28) u80 80),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4937 u90 90),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1389,(R Z5592 u114 114),Z1389,Z1389⟩,⟨Z2342,Z6528,Z2342,Z2342⟩,⟨Z3427,Z7725,Z3427,Z3427⟩⟩,⟨⟨(R Z519 u43 43),(R (R Z5075 u84 84) u90 90),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R u65 Z1689 65),Z5934,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2651,Z6746,Z2651,Z2651⟩,Z3663⟩,⟨⟨Z875,(R (R Z5231 u93 93) u117 117),Z875,Z875⟩,⟨(R u108 Z1861 108),Z6128,(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨(R u63 Z2839 63),Z6876,(R u63 Z2839 63),(R u63 Z2839 63)⟩,Z3883⟩⟩,⟨⟨⟨Z88,Z4422,Z88,Z88⟩,⟨(R u71 Z1167 71),(R Z5460 u117 117),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2082 u120 120),Z6394,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u126 Z3204 126),(R (R (R Z7434 u16 16) u28 28) u80 80),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4968 u93 93),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5659 u117 117),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u63 Z2404 63),Z6582,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3498,(R Z7754 u28 28),Z3498,Z3498⟩⟩,⟨⟨(R Z646 u93 93),(R (R (R Z5111 u84 84) u93 93) u117 117),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1743,Z5986,Z1743,Z1743⟩,⟨(R u56 Z2672 56),(R (R Z6786 u16 16) u80 80),(R u56 Z2672 56),(R u56 Z2672 56)⟩,Z3754⟩,⟨⟨Z942,(R Z5308 u117 117),Z942,Z942⟩,⟨Z1919,Z6188,Z1919,Z1919⟩,⟨(R (R u56 Z2899 56) u64 64),(R Z6996 u28 28),(R (R u56 Z2899 56) u64 64),(R (R u56 Z2899 56) u64 64)⟩,(R (R Z4128 u84 84) u90 90)⟩⟩,⟨⟨⟨(R Z189 u76 76),Z4582,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1222,(R (R Z5515 u93 93) u114 114),Z1222,Z1222⟩,⟨(R u108 Z2173 108),Z6432,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R u126 Z3303 126),(R (R Z7481 u16 16) u80 80),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z387,Z5005,Z387,Z387⟩,⟨(R Z1600 u93 93),Z5730,(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨Z2507,Z6644,Z2507,Z2507⟩,Z3563⟩,⟨⟨Z703,(R Z5141 u84 84),Z703,Z703⟩,⟨(R u107 Z1796 107),Z6026,(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨(R (R Z2716 u84 84) u114 114),Z6809,(R (R Z2716 u84 84) u114 114),(R (R Z2716 u84 84) u114 114)⟩,Z3805⟩,⟨⟨Z986,(R Z5342 u90 90),Z986,Z986⟩,⟨Z1954,Z6252,Z1954,Z1954⟩,⟨(R u121 Z2954 121),Z7082,(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R Z4182 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4316 u93 93),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1098 u30 30),(R Z5377 u90 90),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u7 Z1992 7),(R (R Z6318 u16 16) u80 80),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z3020 57),(R (R (R Z7192 u16 16) u28 28) u80 80),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z287,(R (R Z4905 u84 84) u90 90),Z287,Z287⟩,⟨Z1361,(R (R Z5560 u93 93) u114 114),Z1361,Z1361⟩,⟨(R u108 Z2280 108),Z6498,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z3359,(R Z7588 u28 28),Z3359,Z3359⟩⟩,⟨⟨(R u12 Z456 12),(R Z5058 u84 84),(R u12 Z456 12),(R u12 Z456 12)⟩,⟨Z1654,(R Z5855 u114 114),Z1654,Z1654⟩,⟨Z2629,Z6714,Z2629,Z2629⟩,Z3617⟩,⟨⟨(R u1 Z830 1),(R (R Z5188 u84 84) u117 117),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R u108 Z1849 108),Z6092,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u62 (R u56 Z2787 56) 62),(R Z6846 u28 28),(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩,Z3866⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4383 u93 93),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u7 Z1137 7),(R Z5423 u93 93),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2030,Z6358,Z2030,Z2030⟩,⟨(R u108 Z3117 108),(R Z7354 u28 28),(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4941 u90 90),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1393,(R Z5602 u114 114),Z1393,Z1393⟩,⟨Z2347,(R Z6536 u28 28),Z2347,Z2347⟩,⟨Z3437,(R Z7736 u28 28),Z3437,Z3437⟩⟩,⟨⟨(R u12 Z548 12),(R (R Z5081 u84 84) u90 90),(R u12 Z548 12),(R u12 Z548 12)⟩,⟨(R u65 Z1698 65),Z5958,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2659,Z6758,Z2659,Z2659⟩,Z3675⟩,⟨⟨Z884,(R Z5252 u114 114),Z884,Z884⟩,⟨Z1867,Z6140,Z1867,Z1867⟩,⟨(R (R Z2874 u117 117) u120 120),Z6887,(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩,Z3927⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4470,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u71 Z1174 71),(R Z5482 u114 114),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2115 121),Z6404,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u126 Z3208 126),(R (R (R Z7446 u16 16) u28 28) u80 80),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4973 u93 93) u114 114),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u126 Z1542 126),(R Z5681 u114 114),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R Z2423 u43 43),Z6600,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3505,(R Z7766 u28 28),Z3505,Z3505⟩⟩,⟨⟨(R Z651 u93 93),(R Z5119 u84 84),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R Z1759 u114 114),Z5996,(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨(R u56 Z2679 56),Z6793,(R u56 Z2679 56),(R u56 Z2679 56)⟩,Z3760⟩,⟨⟨(R Z964 u84 84),(R Z5325 u90 90),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R Z1923 u117 117),Z6200,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u57 Z2937 57),(R (R Z7053 u16 16) u80 80),(R u57 Z2937 57),(R u57 Z2937 57)⟩,(R Z4140 u84 84)⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),Z4644,(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z5522 u93 93),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R u108 (R u107 Z2217 107) 108),Z6446,(R u108 (R u107 Z2217 107) 108),(R u108 (R u107 Z2217 107) 108)⟩,⟨Z3318,Z7496,Z3318,Z3318⟩⟩,⟨⟨(R u1 Z404 1),Z5014,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R Z1604 u127 127),(R Z5741 u114 114),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u121 Z2547 121),Z6652,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3569⟩,⟨⟨(R u7 Z719 7),(R Z5149 u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1814,(R (R Z6044 u16 16) u80 80),Z1814,Z1814⟩,⟨Z2723,Z6816,Z2723,Z2723⟩,Z3827⟩,⟨⟨Z1032,(R Z5350 u90 90),Z1032,Z1032⟩,⟨Z1962,Z6268,Z1962,Z1962⟩,⟨(R u121 Z2958 121),Z7096,(R u121 Z2958 121),(R u121 Z2958 121)⟩,Z4248⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4264 u90 90),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z1070 u93 93),(R (R Z5357 u90 90) u114 114),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z1972,(R (R Z6294 u16 16) u80 80),Z1972,Z1972⟩,⟨(R u121 Z2963 121),Z7126,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4676 u114 114),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u57 Z1245 57),(R Z5534 u93 93),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u108 (R u107 Z2223 107) 108),Z6460,(R u108 (R u107 Z2223 107) 108),(R u108 (R u107 Z2223 107) 108)⟩,⟨Z3326,Z7513,Z3326,Z3326⟩⟩,⟨⟨(R u65 Z422 65),Z5029,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R Z5775 u114 114) u117 117),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨Z2576,Z6668,Z2576,Z2576⟩,Z3589⟩,⟨⟨(R u71 Z742 71),(R Z5165 u84 84),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1824,Z6056,Z1824,Z1824⟩,⟨Z2738,(R Z6829 u28 28),Z2738,Z2738⟩,Z3833⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4332,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1114,(R (R Z5393 u90 90) u117 117),Z1114,Z1114⟩,⟨(R u71 Z2007 71),(R (R Z6329 u16 16) u80 80),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 (R u107 Z3047 107) 121),(R (R Z7200 u16 16) u80 80),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨Z294,(R (R Z4915 u84 84) u114 114),Z294,Z294⟩,⟨Z1373,(R (R Z5568 u93 93) u117 117),Z1373,Z1373⟩,⟨Z2308,Z6508,Z2308,Z2308⟩,⟨Z3382,Z7659,Z3382,Z3382⟩⟩,⟨⟨(R Z488 u76 76),(R Z5065 u84 84),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1659,Z5898,Z1659,Z1659⟩,⟨Z2640,Z6734,Z2640,Z2640⟩,Z3642⟩,⟨⟨(R u65 Z849 65),(R Z5200 u90 90),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1854,Z6108,Z1854,Z1854⟩,⟨Z2825,Z6861,Z2825,Z2825⟩,Z3876⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4404 u93 93),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u7 Z1146 7),Z5435,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2048,Z6370,Z2048,Z2048⟩,⟨(R u126 Z3197 126),(R (R Z7400 u16 16) u80 80),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4950 u90 90),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),Z5630,(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R u126 Z2386 126),(R Z6552 u28 28),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3447,(R Z7743 u28 28),Z3447,Z3447⟩⟩,⟨⟨Z606,(R (R Z5098 u84 84) u117 117),Z606,Z606⟩,⟨Z1712,(R (R Z5972 u16 16) u80 80),Z1712,Z1712⟩,⟨Z2664,Z6772,Z2664,Z2664⟩,Z3710⟩,⟨⟨(R (R Z915 u90 90) u114 114),Z5287,(R (R Z915 u90 90) u114 114),(R (R Z915 u90 90) u114 114)⟩,⟨Z1888,Z6164,Z1888,Z1888⟩,⟨(R u56 Z2884 56),(R (R Z6937 u16 16) u80 80),(R u56 Z2884 56),(R u56 Z2884 56)⟩,Z4084⟩⟩,⟨⟨⟨Z141,(R Z4498 u117 117),Z141,Z141⟩,⟨Z1193,Z5492,Z1193,Z1193⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6418,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u63 Z3230 63),(R (R Z7456 u16 16) u80 80),(R u63 Z3230 63),(R u63 Z3230 63)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4985 u114 114),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u63 Z1560 63),(R (R Z5694 u114 114) u117 117),(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨Z2454,Z6620,Z2454,Z2454⟩,⟨Z3522,Z7810,Z3522,Z3522⟩⟩,⟨⟨(R (R (R Z678 u16 16) u30 30) u46 46),(R Z5128 u84 84),(R (R (R Z678 u16 16) u30 30) u46 46),(R (R (R Z678 u16 16) u30 30) u46 46)⟩,⟨(R Z1764 u114 114),Z6006,(R Z1764 u114 114),(R Z1764 u114 114)⟩,⟨(R u56 Z2684 56),Z6799,(R u56 Z2684 56),(R u56 Z2684 56)⟩,Z3776⟩,⟨⟨Z973,(R (R Z5332 u90 90) u93 93),Z973,Z973⟩,⟨Z1931,Z6224,Z1931,Z1931⟩,⟨(R u57 Z2947 57),(R (R Z7073 u16 16) u80 80),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R (R Z4166 u84 84) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4282 u90 90),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z1075 u93 93) u117 117),(R Z5363 u90 90),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨Z1976,(R (R Z6304 u16 16) u80 80),Z1976,Z1976⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7135 u28 28),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4696 u117 117),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R Z1282 u90 90) u93 93),(R Z5540 u93 93),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨(R u107 Z2241 107),Z6476,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3335,Z7521,Z3335,Z3335⟩⟩,⟨⟨(R u65 Z430 65),(R Z5036 u114 114),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1634,(R Z5826 u114 114),Z1634,Z1634⟩,⟨Z2584,Z6682,Z2584,Z2584⟩,Z3596⟩,⟨⟨(R u71 Z749 71),(R Z5170 u84 84),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1831,Z6068,Z1831,Z1831⟩,⟨(R Z2744 u61 61),Z6838,(R Z2744 u61 61),(R Z2744 u61 61)⟩,Z3858⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4356 u117 117),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1125,(R Z5401 u90 90),Z1125,Z1125⟩,⟨(R u71 Z2016 71),(R (R Z6340 u16 16) u80 80),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 (R u107 Z3060 107) 121),(R Z7255 u28 28),(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨Z298,Z4927,Z298,Z298⟩,⟨Z1381,(R (R Z5577 u93 93) u117 117),Z1381,Z1381⟩,⟨(R (R Z2318 u46 46) u61 61),Z6516,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3388,(R Z7696 u28 28),Z3388,Z3388⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R (R Z5069 u84 84) u117 117),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨(R u1 Z1674 1),Z5918,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2646,Z6740,Z2646,Z2646⟩,Z3651⟩,⟨⟨(R u65 Z856 65),(R Z5218 u117 117),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u108 Z1858 108),Z6118,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R u63 (R u56 Z2830 56) 63),Z6867,(R u63 (R u56 Z2830 56) 63),(R u63 (R u56 Z2830 56) 63)⟩,Z3880⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4413 u93 93),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u71 Z1161 71),(R Z5448 u114 114),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2079 u120 120),Z6382,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u126 Z3201 126),(R (R Z7412 u16 16) u80 80),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u71 Z328 71),Z4961,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1461,(R Z5648 u117 117),Z1461,Z1461⟩,⟨(R u126 Z2393 126),Z6572,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3454,(R Z7749 u28 28),Z3454,Z3454⟩⟩,⟨⟨Z621,(R (R Z5108 u84 84) u93 93),Z621,Z621⟩,⟨Z1729,Z5980,Z1729,Z1729⟩,⟨Z2668,(R (R Z6782 u16 16) u80 80),Z2668,Z2668⟩,Z3735⟩,⟨⟨Z938,Z5296,Z938,Z938⟩,⟨Z1897,(R (R Z6174 u16 16) u80 80),Z1897,Z1897⟩,⟨(R u56 Z2891 56),(R Z6972 u28 28),(R u56 Z2891 56),(R u56 Z2891 56)⟩,(R Z4123 u84 84)⟩⟩,⟨⟨⟨(R u12 Z161 12),Z4558,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨(R u56 Z1202 56),(R Z5511 u93 93),(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨(R (R Z2159 u44 44) u46 46),Z6426,(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R Z7466 u16 16) u80 80),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4996 u114 114),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1574,(R Z5711 u114 114),Z1574,Z1574⟩,⟨(R (R (R (R Z2480 u16 16) u44 44) u46 46) u64 64),Z6632,(R (R (R (R Z2480 u16 16) u44 44) u46 46) u64 64),(R (R (R (R Z2480 u16 16) u44 44) u46 46) u64 64)⟩,Z3545⟩,⟨⟨(R Z700 u80 80),(R Z5133 u84 84),(R Z700 u80 80),(R Z700 u80 80)⟩,⟨(R Z1789 u43 43),Z6020,(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R (R Z2713 u114 114) u120 120),Z6806,(R (R Z2713 u114 114) u120 120),(R (R Z2713 u114 114) u120 120)⟩,Z3786⟩,⟨⟨Z980,(R (R Z5338 u90 90) u93 93),Z980,Z980⟩,⟨(R Z1950 u46 46),Z6240,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u121 Z2951 121),(R (R Z7077 u16 16) u80 80),(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R Z4172 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4306 u90 90),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1082,(R Z5374 u90 90),Z1082,Z1082⟩,⟨(R u7 Z1986 7),(R (R Z6313 u16 16) u80 80),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7149,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z268,(R Z4715 u117 117),Z268,Z268⟩,⟨Z1341,(R (R Z5547 u93 93) u117 117),Z1341,Z1341⟩,⟨(R u108 (R u107 Z2273 107) 108),Z6492,(R u108 (R u107 Z2273 107) 108),(R u108 (R u107 Z2273 107) 108)⟩,⟨Z3352,Z7566,Z3352,Z3352⟩⟩,⟨⟨Z446,(R Z5047 u117 117),Z446,Z446⟩,⟨Z1643,(R Z5841 u114 114),Z1643,Z1643⟩,⟨Z2619,Z6708,Z2619,Z2619⟩,Z3614⟩,⟨⟨(R u1 Z817 1),(R (R Z5181 u84 84) u114 114),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1845,Z6080,Z1845,Z1845⟩,⟨(R u62 Z2781 62),(R Z6842 u28 28),(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z3862⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4380 u93 93),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1129,(R (R Z5413 u90 90) u117 117),Z1129,Z1129⟩,⟨(R u71 Z2022 71),Z6350,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R Z7298 u16 16) u80 80),(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R u7 Z311 7),(R (R Z4938 u90 90) u93 93),(R u7 Z311 7),(R u7 Z311 7)⟩,⟨Z1390,(R Z5594 u117 117),Z1390,Z1390⟩,⟨Z2344,Z6530,Z2344,Z2344⟩,⟨Z3428,Z7732,Z3428,Z3428⟩⟩,⟨⟨(R u107 Z535 107),(R (R Z5076 u84 84) u90 90),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R u65 Z1692 65),Z5950,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2652,Z6748,Z2652,Z2652⟩,Z3665⟩,⟨⟨Z877,(R Z5233 u93 93),Z877,Z877⟩,⟨(R u108 Z1862 108),(R Z6130 u28 28),(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R u63 Z2842 63),Z6881,(R u63 Z2842 63),(R u63 Z2842 63)⟩,Z3884⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4448 u114 114),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u71 Z1169 71),Z5465,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2083,Z6398,Z2083,Z2083⟩,⟨(R u126 Z3205 126),(R (R Z7442 u16 16) u80 80),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4969 u93 93),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R Z1471 u30 30) u61 61),Z5661,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u63 Z2411 63),Z6584,(R u63 Z2411 63),(R u63 Z2411 63)⟩,⟨Z3500,(R Z7757 u28 28),Z3500,Z3500⟩⟩,⟨⟨Z647,(R (R Z5113 u84 84) u93 93),Z647,Z647⟩,⟨Z1749,Z5988,Z1749,Z1749⟩,⟨(R u56 Z2673 56),(R (R Z6788 u16 16) u80 80),(R u56 Z2673 56),(R u56 Z2673 56)⟩,Z3756⟩,⟨⟨Z943,(R Z5315 u90 90),Z943,Z943⟩,⟨(R Z1920 u117 117),Z6190,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R (R u56 Z2900 56) u64 64),(R Z6999 u28 28),(R (R u56 Z2900 56) u64 64),(R (R u56 Z2900 56) u64 64)⟩,(R Z4130 u84 84)⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4631,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R Z1229 u84 84),(R (R Z5517 u93 93) u117 117),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u108 Z2175 108),Z6440,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u126 Z3306 126),(R (R Z7488 u16 16) u80 80),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u1 Z389 1),(R Z5008 u117 117),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1601 u93 93) u127 127),(R Z5732 u114 114),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨(R u57 Z2509 57),Z6646,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3564⟩,⟨⟨(R Z704 u80 80),(R (R Z5142 u84 84) u114 114),(R Z704 u80 80),(R Z704 u80 80)⟩,⟨(R u107 Z1799 107),Z6028,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R (R Z2717 u84 84) u120 120),Z6811,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,Z3806⟩,⟨⟨Z989,(R Z5344 u90 90),Z989,Z989⟩,⟨Z1956,(R Z6256 u28 28),Z1956,Z1956⟩,⟨(R u121 Z2955 121),Z7084,(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R Z4184 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4318,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1100 u30 30),(R (R Z5378 u90 90) u117 117),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u7 Z1993 7),(R (R Z6320 u16 16) u80 80),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z3022 57),(R (R Z7194 u16 16) u80 80),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z288,(R Z4909 u84 84),Z288,Z288⟩,⟨(R Z1363 u28 28),(R Z5561 u93 93),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u108 Z2282 108),Z6500,(R u108 Z2282 108),(R u108 Z2282 108)⟩,⟨Z3372,(R Z7595 u28 28),Z3372,Z3372⟩⟩,⟨⟨Z459,(R (R Z5059 u84 84) u93 93),Z459,Z459⟩,⟨(R Z1655 u80 80),(R (R Z5858 u114 114) u117 117),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2630,Z6722,Z2630,Z2630⟩,Z3618⟩,⟨⟨(R u65 Z840 65),(R (R Z5194 u90 90) u93 93),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1850,Z6094,Z1850,Z1850⟩,⟨(R u62 Z2789 62),(R Z6847 u28 28),(R u62 Z2789 62),(R u62 Z2789 62)⟩,Z3868⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4390 u93 93),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u7 Z1139 7),(R (R Z5425 u93 93) u114 114),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2041,Z6360,Z2041,Z2041⟩,⟨Z3119,(R Z7355 u28 28),Z3119,Z3119⟩⟩,⟨⟨(R u71 Z319 71),(R Z4944 u90 90),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1427,Z5606,Z1427,Z1427⟩,⟨(R u126 Z2377 126),(R Z6538 u28 28),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3439,(R Z7739 u28 28),Z3439,Z3439⟩⟩,⟨⟨(R (R (R (R u12 Z569 12) u16 16) u28 28) u44 44),(R (R (R Z5082 u84 84) u90 90) u114 114),(R (R (R (R u12 Z569 12) u16 16) u28 28) u44 44),(R (R (R (R u12 Z569 12) u16 16) u28 28) u44 44)⟩,⟨(R u65 Z1700 65),Z5960,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2660,Z6759,Z2660,Z2660⟩,Z3677⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z5264 u117 117),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1871,Z6142,Z1871,Z1871⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),Z6889,(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩,(R Z4052 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4474,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u71 Z1175 71),Z5483,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 Z2117 121),Z6406,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 Z3209 126),(R (R (R Z7448 u16 16) u28 28) u80 80),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4975 u93 93) u117 117),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u126 Z1546 126),(R Z5683 u117 117),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u107 Z2428 107),Z6602,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3506,(R Z7768 u28 28),Z3506,Z3506⟩⟩,⟨⟨Z652,(R (R Z5121 u84 84) u114 114),Z652,Z652⟩,⟨Z1760,Z5998,Z1760,Z1760⟩,⟨Z2680,Z6794,Z2680,Z2680⟩,Z3762⟩,⟨⟨(R Z966 u84 84),(R (R Z5327 u90 90) u93 93),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1924,Z6208,Z1924,Z1924⟩,⟨(R u57 Z2940 57),(R (R Z7069 u16 16) u80 80),(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R Z4142 u84 84)⟩⟩,⟨⟨⟨Z194,(R Z4650 u114 114),Z194,Z194⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z5524 u93 93),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R u108 (R u107 Z2219 107) 108),Z6448,(R u108 (R u107 Z2219 107) 108),(R u108 (R u107 Z2219 107) 108)⟩,⟨Z3319,Z7499,Z3319,Z3319⟩⟩,⟨⟨(R u1 Z405 1),(R Z5015 u114 114),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R (R Z1605 u93 93) u127 127),(R Z5748 u117 117),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R u121 Z2548 121),Z6654,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3570⟩,⟨⟨(R u7 Z720 7),(R Z5150 u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1818,Z6046,Z1818,Z1818⟩,⟨Z2729,Z6817,Z2729,Z2729⟩,Z3828⟩,⟨⟨Z1044,(R Z5352 u90 90),Z1044,Z1044⟩,⟨Z1963,Z6272,Z1963,Z1963⟩,⟨(R u121 Z2959 121),(R Z7097 u28 28),(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R Z4254 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z4266 u90 90),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z1072 u117 117),(R Z5358 u90 90),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1973,(R (R Z6296 u16 16) u80 80),Z1973,Z1973⟩,⟨(R u121 Z2964 121),(R Z7129 u28 28),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4679 u114 114) u117 117),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u57 Z1248 57),(R (R Z5536 u93 93) u114 114),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u108 (R u107 Z2224 107) 108),Z6464,(R u108 (R u107 Z2224 107) 108),(R u108 (R u107 Z2224 107) 108)⟩,⟨Z3328,Z7515,Z3328,Z3328⟩⟩,⟨⟨(R u65 Z424 65),(R Z5030 u114 114),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),(R Z5777 u114 114),(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,⟨Z2579,Z6670,Z2579,Z2579⟩,Z3591⟩,⟨⟨(R u71 Z745 71),(R (R Z5166 u84 84) u114 114),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1825,Z6058,Z1825,Z1825⟩,⟨(R Z2740 u61 61),Z6830,(R Z2740 u61 61),(R Z2740 u61 61)⟩,Z3835⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4340,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1118,(R Z5395 u90 90),Z1118,Z1118⟩,⟨(R u71 Z2010 71),(R (R Z6330 u16 16) u80 80),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u121 Z3048 121),Z7204,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z295,(R (R Z4917 u84 84) u117 117),Z295,Z295⟩,⟨Z1375,(R Z5570 u93 93),Z1375,Z1375⟩,⟨Z2310,Z6510,Z2310,Z2310⟩,⟨Z3384,(R Z7688 u28 28),Z3384,Z3384⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R Z5066 u84 84),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨(R u1 Z1663 1),Z5902,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2642,Z6735,Z2642,Z2642⟩,Z3644⟩,⟨⟨(R u65 Z851 65),(R Z5201 u90 90),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u108 Z1855 108),(R (R Z6109 u16 16) u80 80),(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R u56 Z2826 56),Z6863,(R u56 Z2826 56),(R u56 Z2826 56)⟩,Z3877⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4406 u93 93) u117 117),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u7 Z1148 7),(R Z5437 u114 114),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2052,Z6374,Z2052,Z2052⟩,⟨(R u126 Z3198 126),(R (R (R Z7401 u16 16) u28 28) u80 80),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u71 Z325 71),Z4956,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R Z1445 u76 76) u84 84),Z5636,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u126 Z2388 126),(R Z6560 u28 28),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3449,(R Z7745 u28 28),Z3449,Z3449⟩⟩,⟨⟨Z609,(R (R Z5103 u84 84) u93 93),Z609,Z609⟩,⟨Z1723,Z5974,Z1723,Z1723⟩,⟨Z2665,Z6777,Z2665,Z2665⟩,Z3713⟩,⟨⟨(R (R (R Z916 u84 84) u90 90) u114 114),(R Z5288 u117 117),(R (R (R Z916 u84 84) u90 90) u114 114),(R (R (R Z916 u84 84) u90 90) u114 114)⟩,⟨Z1893,Z6166,Z1893,Z1893⟩,⟨(R u56 Z2885 56),(R (R Z6941 u16 16) u80 80),(R u56 Z2885 56),(R u56 Z2885 56)⟩,Z4092⟩⟩,⟨⟨⟨(R u12 Z158 12),Z4506,(R u12 Z158 12),(R u12 Z158 12)⟩,⟨(R u56 Z1195 56),(R (R Z5495 u114 114) u117 117),(R u56 Z1195 56),(R u56 Z1195 56)⟩,⟨(R u121 Z2126 121),Z6420,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u63 Z3231 63),(R (R Z7459 u16 16) u80 80),(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨(R u71 Z361 71),Z4989,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u63 Z1562 63),(R Z5696 u114 114),(R u63 Z1562 63),(R u63 Z1562 63)⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),Z6622,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,⟨Z3524,Z7825,Z3524,Z3524⟩⟩,⟨⟨Z683,(R Z5130 u84 84),Z683,Z683⟩,⟨Z1765,Z6008,Z1765,Z1765⟩,⟨(R u56 Z2685 56),Z6801,(R u56 Z2685 56),(R u56 Z2685 56)⟩,Z3778⟩,⟨⟨Z974,(R (R Z5333 u90 90) u93 93),Z974,Z974⟩,⟨Z1936,Z6226,Z1936,Z1936⟩,⟨(R (R u57 Z2948 57) u61 61),(R (R Z7074 u16 16) u80 80),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩,(R (R Z4167 u84 84) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4286 u90 90),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1076,(R Z5366 u90 90),Z1076,Z1076⟩,⟨Z1977,(R (R Z6308 u16 16) u80 80),Z1977,Z1977⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7138,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z247,Z4702,Z247,Z247⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5543 u93 93),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u108 (R u107 Z2269 107) 108),Z6484,(R u108 (R u107 Z2269 107) 108),(R u108 (R u107 Z2269 107) 108)⟩,⟨Z3337,(R Z7526 u28 28),Z3337,Z3337⟩⟩,⟨⟨(R u65 Z431 65),Z5040,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1637,(R Z5828 u117 117),Z1637,Z1637⟩,⟨Z2585,Z6686,Z2585,Z2585⟩,Z3609⟩,⟨⟨(R u71 Z751 71),(R (R Z5172 u84 84) u114 114),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1834,Z6072,Z1834,Z1834⟩,⟨Z2772,(R Z6839 u28 28),Z2772,Z2772⟩,Z3859⟩⟩,⟨⟨⟨Z35,Z4362,Z35,Z35⟩,⟨Z1126,(R (R (R Z5404 u90 90) u114 114) u117 117),Z1126,Z1126⟩,⟨(R u71 Z2018 71),(R (R Z6342 u16 16) u80 80),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3071,Z7276,Z3071,Z3071⟩⟩,⟨⟨(R u7 Z304 7),(R Z4931 u114 114),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1384,(R (R Z5582 u93 93) u117 117),Z1384,Z1384⟩,⟨(R (R Z2319 u46 46) u61 61),Z6524,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3390,Z7702,Z3390,Z3390⟩⟩,⟨⟨Z493,(R Z5071 u84 84),Z493,Z493⟩,⟨(R u1 Z1677 1),Z5926,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2647,Z6741,Z2647,Z2647⟩,Z3653⟩,⟨⟨Z859,Z5220,Z859,Z859⟩,⟨(R u108 Z1859 108),Z6120,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u63 (R u56 Z2834 56) 63),Z6868,(R u63 (R u56 Z2834 56) 63),(R u63 (R u56 Z2834 56) 63)⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4414 u93 93),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u71 Z1163 71),Z5452,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2080 u120 120),Z6384,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u126 Z3202 126),(R (R (R Z7413 u16 16) u28 28) u80 80),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4966 u93 93),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1464,Z5653,Z1464,Z1464⟩,⟨(R u126 Z2394 126),Z6576,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3456,(R Z7751 u28 28),Z3456,Z3456⟩⟩,⟨⟨Z623,(R (R (R Z5109 u84 84) u93 93) u114 114),Z623,Z623⟩,⟨Z1735,Z5982,Z1735,Z1735⟩,⟨Z2670,(R (R (R Z6783 u16 16) u28 28) u80 80),Z2670,Z2670⟩,Z3737⟩,⟨⟨Z940,(R (R Z5299 u114 114) u117 117),Z940,Z940⟩,⟨Z1902,(R (R Z6176 u16 16) u80 80),Z1902,Z1902⟩,⟨(R u56 Z2894 56),(R Z6982 u28 28),(R u56 Z2894 56),(R u56 Z2894 56)⟩,(R Z4124 u84 84)⟩⟩,⟨⟨⟨Z164,Z4570,Z164,Z164⟩,⟨Z1203,(R Z5513 u93 93),Z1203,Z1203⟩,⟨(R (R Z2162 u44 44) u46 46),Z6428,(R (R Z2162 u44 44) u46 46),(R (R Z2162 u44 44) u46 46)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R Z7469 u16 16) u80 80),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u71 Z367 71),Z5000,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1584,Z5715,Z1584,Z1584⟩,⟨(R u108 Z2485 108),Z6634,(R u108 Z2485 108),(R u108 Z2485 108)⟩,Z3547⟩,⟨⟨(R Z701 u80 80),(R Z5136 u84 84),(R Z701 u80 80),(R Z701 u80 80)⟩,⟨(R Z1790 u43 43),Z6022,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R (R (R Z2714 u84 84) u114 114) u120 120),Z6807,(R (R (R Z2714 u84 84) u114 114) u120 120),(R (R (R Z2714 u84 84) u114 114) u120 120)⟩,Z3789⟩,⟨⟨Z982,(R Z5340 u90 90),Z982,Z982⟩,⟨Z1951,Z6244,Z1951,Z1951⟩,⟨(R u121 Z2952 121),(R (R Z7079 u16 16) u80 80),(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R (R Z4174 u84 84) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4307 u90 90),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1088,(R Z5375 u90 90),Z1088,Z1088⟩,⟨(R u7 Z1987 7),(R (R Z6314 u16 16) u80 80),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3018,Z7153,Z3018,Z3018⟩⟩,⟨⟨Z269,(R Z4716 u117 117),Z269,Z269⟩,⟨Z1355,(R Z5549 u93 93),Z1355,Z1355⟩,⟨(R u108 (R u107 Z2274 107) 108),(R Z6494 u28 28),(R u108 (R u107 Z2274 107) 108),(R u108 (R u107 Z2274 107) 108)⟩,⟨Z3353,(R Z7578 u28 28),Z3353,Z3353⟩⟩,⟨⟨(R u12 Z452 12),(R Z5052 u117 117),(R u12 Z452 12),(R u12 Z452 12)⟩,⟨Z1650,(R Z5848 u117 117),Z1650,Z1650⟩,⟨Z2620,Z6710,Z2620,Z2620⟩,Z3615⟩,⟨⟨(R u1 Z823 1),(R (R Z5183 u84 84) u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1847,Z6082,Z1847,Z1847⟩,⟨(R u62 (R u56 Z2783 56) 62),(R Z6843 u28 28),(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩,Z3863⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4381 u93 93),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u7 Z1132 7),(R Z5419 u93 93),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2023 71),Z6352,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u108 Z3114 108),(R (R Z7302 u16 16) u80 80),(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4939 u90 90),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1391,Z5596,Z1391,Z1391⟩,⟨Z2345,Z6532,Z2345,Z2345⟩,⟨Z3433,(R Z7733 u28 28),Z3433,Z3433⟩⟩,⟨⟨(R u107 Z538 107),(R (R Z5078 u84 84) u90 90),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨(R u65 Z1694 65),Z5954,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2655,(R (R Z6749 u16 16) u80 80),Z2655,Z2655⟩,Z3666⟩,⟨⟨Z879,(R Z5241 u114 114),Z879,Z879⟩,⟨Z1863,(R Z6132 u28 28),Z1863,Z1863⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),Z6883,(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩,Z3885⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4451,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u71 Z1171 71),(R Z5469 u117 117),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u57 Z2089 57),Z6400,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 Z3206 126),(R (R (R Z7444 u16 16) u28 28) u80 80),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4971 u93 93),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5666 u114 114),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u63 Z2415 63),Z6592,(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3501,(R Z7760 u28 28),Z3501,Z3501⟩⟩,⟨⟨(R Z649 u93 93),(R Z5115 u84 84),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨Z1753,(R Z5990 u28 28),Z1753,Z1753⟩,⟨(R u56 Z2677 56),(R (R Z6790 u16 16) u80 80),(R u56 Z2677 56),(R u56 Z2677 56)⟩,Z3758⟩,⟨⟨Z958,(R Z5317 u90 90),Z958,Z958⟩,⟨(R Z1921 u117 117),Z6192,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R (R u56 Z2904 56) u64 64),Z7029,(R (R u56 Z2904 56) u64 64),(R (R u56 Z2904 56) u64 64)⟩,(R (R Z4136 u84 84) u93 93)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R Z4636 u117 117),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z5519 u93 93),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R u108 Z2177 108),Z6442,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R (R Z3315 u120 120) u127 127),Z7490,(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨(R u1 Z392 1),Z5010,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1602 u93 93) u127 127),Z5736,(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨(R u57 Z2512 57),Z6648,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3566⟩,⟨⟨Z705,(R (R Z5144 u84 84) u117 117),Z705,Z705⟩,⟨(R u107 Z1805 107),Z6036,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R (R (R Z2718 u84 84) u114 114) u120 120),Z6812,(R (R (R Z2718 u84 84) u114 114) u120 120),(R (R (R Z2718 u84 84) u114 114) u120 120)⟩,Z3823⟩,⟨⟨(R Z996 u28 28),(R Z5345 u90 90),(R Z996 u28 28),(R Z996 u28 28)⟩,⟨Z1957,Z6260,Z1957,Z1957⟩,⟨(R u121 Z2956 121),(R Z7085 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩,Z4208⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4322,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1103,(R Z5380 u90 90),Z1103,Z1103⟩,⟨(R u7 Z1995 7),(R (R Z6322 u16 16) u80 80),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u63 (R u57 Z3029 57) 63),(R (R Z7195 u16 16) u80 80),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨Z290,(R Z4911 u84 84),Z290,Z290⟩,⟨(R Z1364 u28 28),(R (R Z5562 u93 93) u117 117),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u108 Z2285 108),Z6502,(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨Z3373,Z7625,Z3373,Z3373⟩⟩,⟨⟨Z473,(R Z5060 u84 84),Z473,Z473⟩,⟨(R Z1656 u80 80),(R Z5864 u117 117),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨Z2632,Z6724,Z2632,Z2632⟩,Z3619⟩,⟨⟨(R u65 Z843 65),(R Z5195 u90 90),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1851,Z6098,Z1851,Z1851⟩,⟨(R u62 Z2790 62),Z6849,(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z3873⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4392 u93 93),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u7 Z1141 7),(R Z5426 u93 93),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u56 Z2042 56),(R Z6362 u28 28),(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z7357 u28 28),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4945 u90 90),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R Z5611 u114 114),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R u126 Z2380 126),(R Z6544 u28 28),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3443,(R Z7740 u28 28),Z3443,Z3443⟩⟩,⟨⟨(R (R (R (R u12 Z572 12) u16 16) u28 28) u44 44),(R (R (R Z5084 u84 84) u90 90) u117 117),(R (R (R (R u12 Z572 12) u16 16) u28 28) u44 44),(R (R (R (R u12 Z572 12) u16 16) u28 28) u44 44)⟩,⟨(R u65 Z1701 65),Z5964,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2661,Z6761,Z2661,Z2661⟩,Z3689⟩,⟨⟨(R (R (R Z912 u84 84) u90 90) u114 114),Z5266,(R (R (R Z912 u84 84) u90 90) u114 114),(R (R (R Z912 u84 84) u90 90) u114 114)⟩,⟨Z1876,Z6150,Z1876,Z1876⟩,⟨(R (R Z2876 u120 120) u127 127),Z6890,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩,(R Z4058 u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4490 u114 114),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1177,(R Z5484 u117 117),Z1177,Z1177⟩,⟨(R u121 Z2119 121),Z6408,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 Z3210 126),(R (R (R Z7450 u16 16) u28 28) u80 80),(R u126 Z3210 126),(R u126 Z3210 126)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4977 u93 93),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1553,Z5685,Z1553,Z1553⟩,⟨(R u107 Z2432 107),Z6604,(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3512,Z7774,Z3512,Z3512⟩⟩,⟨⟨Z657,(R (R Z5123 u84 84) u117 117),Z657,Z657⟩,⟨(R Z1761 u114 114),Z6000,(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨Z2681,Z6795,Z2681,Z2681⟩,Z3763⟩,⟨⟨(R Z968 u84 84),(R (R Z5328 u90 90) u93 93),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1925,Z6212,Z1925,Z1925⟩,⟨(R u57 Z2941 57),(R (R Z7070 u16 16) u80 80),(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R Z4148 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4660 u117 117),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1235,(R (R Z5526 u93 93) u114 114),Z1235,Z1235⟩,⟨(R u108 (R u107 Z2220 107) 108),Z6450,(R u108 (R u107 Z2220 107) 108),(R u108 (R u107 Z2220 107) 108)⟩,⟨Z3322,Z7501,Z3322,Z3322⟩⟩,⟨⟨(R u65 Z415 65),Z5016,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1606,(R Z5762 u114 114),Z1606,Z1606⟩,⟨(R (R Z2556 u114 114) u117 117),Z6656,(R (R Z2556 u114 114) u117 117),(R (R Z2556 u114 114) u117 117)⟩,Z3572⟩,⟨⟨(R u7 Z722 7),(R (R Z5151 u84 84) u114 114),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1819,Z6048,Z1819,Z1819⟩,⟨Z2731,Z6818,Z2731,Z2731⟩,Z3829⟩,⟨⟨Z1046,(R Z5353 u90 90),Z1046,Z1046⟩,⟨Z1965,Z6276,Z1965,Z1965⟩,⟨(R u121 Z2960 121),Z7098,(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R Z4256 u90 90)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29461 ok29461)
