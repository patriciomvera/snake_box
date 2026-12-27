import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s37818 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162479) (lf 57349) (lf 57349)) (node (lf 15101075615) (lf 8043735265026314502172) (lf 15101075615) (lf 15101075615)) (node (lf 11953940561512599404548) (lf 9150621013826612281444) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 57181383442468) (lf 81370840498196) (lf 57181383442468) (lf 57181383442468))) (node (node (lf 221195) (lf 1116991672695062580) (lf 221195) (lf 221195)) (node (lf 12416589991) (lf 8486529189186280128556) (lf 12416589991) (lf 12416589991)) (node (lf 43985633050636) (lf 134701180977188) (lf 43985633050636) (lf 43985633050636)) (node (lf 1957999) (lf 101166210547750) (lf 1957999) (lf 1957999))) (node (node (lf 1812111379) (lf 1035953267681312868) (lf 1812111379) (lf 1812111379)) (node (lf 11745452199) (lf 8412580091001303466042) (lf 11745452199) (lf 11745452199)) (node (lf 16174948497) (lf 6272631650169745866760) (lf 16174948497) (lf 16174948497)) (node (lf 974951) (lf 999910174259609674) (lf 974951) (lf 974951))) (node (node (lf 10268876937) (lf 9150449835259330035736) (lf 10268876937) (lf 10268876937)) (node (lf 16711622809) (lf 8412670172889455689804) (lf 16711622809) (lf 16711622809)) (node (lf 122610245066955) (lf 792710507210866700) (lf 122610245066955) (lf 122610245066955)) (lf 3326229))) (node (node (node (lf 1597573) (lf 1116976278524854279) (lf 1597573) (lf 1597573)) (node (lf 1008911880117485712) (lf 9150611967044938924060) (lf 1008911880117485712) (lf 1008911880117485712)) (node (lf 117111747289221) (lf 1103486371437723656) (lf 117111747289221) (lf 117111747289221)) (node (lf 65427989127207) (lf 101165136805910) (lf 65427989127207) (lf 65427989127207))) (node (node (lf 112711552835717) (lf 954868679756480523) (lf 112711552835717) (lf 112711552835717)) (node (lf 10994520702001000833034) (lf 9150422829054728552500) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 8117504253868195217548) (lf 1103492971191943216) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 62129856913489) (lf 855777394668585002) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 46731190542357) (lf 131949851967499) (lf 46731190542357) (lf 46731190542357)) (node (lf 16174686383) (lf 8486511182484352008250) (lf 16174686383) (lf 16174686383)) (node (lf 1744981) (lf 936823496263729160) (lf 1744981) (lf 1744981)) (lf 2105581)) (node (node (lf 102815008776339) (lf 9150566928849641881624) (lf 102815008776339) (lf 102815008776339)) (node (lf 855786745484361882) (lf 1026932873683042380) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 14832804045) (lf 909804096448970764) (lf 14832804045) (lf 14832804045)) (lf 3227943))) (node (node (node (lf 4630683653) (lf 1116978477548142603) (lf 4630683653) (lf 4630683653)) (node (lf 29140078338083) (lf 810742499382820908) (lf 29140078338083) (lf 29140078338083)) (node (lf 15503843527) (lf 1103496267310956556) (lf 15503843527) (lf 15503843527)) (node (lf 1108016365720617126) (lf 765696606027989018) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 647215) (lf 1035940071326973963) (lf 647215) (lf 647215)) (node (lf 26941055082509) (lf 9150503893848021368884) (lf 26941055082509) (lf 26941055082509)) (node (lf 14027448523) (lf 1103503967247908926) (lf 14027448523) (lf 14027448523)) (node (lf 1085498367919390896) (lf 96764003287088) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 117108525703317) (lf 8264916047727113371672) (lf 117108525703317) (lf 117108525703317)) (node (lf 3557187619) (lf 8412634137495366893632) (lf 3557187619) (lf 3557187619)) (node (lf 14967005383) (lf 8191020978444014092300) (lf 14967005383) (lf 14967005383)) (lf 17248821441)) (node (node (lf 10537361549) (lf 1116976278928293912) (lf 10537361549) (lf 10537361549)) (node (lf 105565935485086) (lf 8855464092651374805076) (lf 105565935485086) (lf 105565935485086)) (node (lf 14967070927) (lf 6272631656766815633428) (lf 14967070927) (lf 14967070927)) (lf 3178821))) (node (node (node (lf 1122439) (lf 94566456066059) (lf 1122439) (lf 1122439)) (node (lf 15369412773) (lf 8486421102795223040044) (lf 15369412773) (lf 15369412773)) (node (lf 13893214411) (lf 1103512760522489876) (lf 13893214411) (lf 13893214411)) (node (lf 15235375275) (lf 792723701350400036) (lf 15235375275) (lf 15235375275))) (node (node (lf 5435957261) (lf 1008926169741606923) (lf 5435957261) (lf 5435957261)) (node (lf 1062946280693858444) (lf 8855446060660679245876) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 12396716473473078771728) (lf 16442523736) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 2023635) (lf 114361558171728) (lf 2023635) (lf 2023635))) (node (node (lf 10256524826167014998022) (lf 7084387477402337886232) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 1098979476296319140) (lf 8412724209487914467392) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 66526963769369) (lf 693631315408535564) (lf 66526963769369) (lf 66526963769369)) (lf 3195149)) (node (node (lf 6375858207) (lf 7084387479601361141788) (lf 6375858207) (lf 6375858207)) (node (lf 4765294659) (lf 9150621008329054142554) (lf 4765294659) (lf 4765294659)) (node (lf 1153045214564942032) (lf 936849887495585812) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3244369)))) (node (node (node (node (lf 548869) (lf 3252619) (lf 548869) (lf 548869)) (node (lf 12953297041) (lf 8855392004271011168284) (lf 12953297041) (lf 12953297041)) (node (lf 14295802051) (lf 1117018060370149476) (lf 14295802051) (lf 14295802051)) (node (lf 130307497435301) (lf 738672809240461334) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 42334217805837) (lf 918836583665713163) (lf 42334217805837) (lf 42334217805837)) (node (lf 11879620745) (lf 8855473077860397006892) (lf 11879620745) (lf 11879620745)) (node (lf 114912724082829) (lf 1103486373450989606) (lf 114912724082829) (lf 114912724082829)) (node (lf 13503521126143398363182) (lf 855775194571587622) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 12013707411) (lf 1117018059967332359) (lf 12013707411) (lf 12013707411)) (node (lf 16040452263) (lf 864793391492759610) (lf 16040452263) (lf 16040452263)) (node (lf 6107603027) (lf 6494019600652427411464) (lf 6107603027) (lf 6107603027)) (node (lf 2039929) (lf 130849266532440) (lf 2039929) (lf 2039929))) (node (node (lf 1269787) (lf 8486421091800106762264) (lf 1269787) (lf 1269787)) (node (lf 34088820293674) (lf 954875279644983372) (lf 34088820293674) (lf 34088820293674)) (node (lf 999920078253867210) (lf 936849886958714892) (lf 999920078253867210) (lf 999920078253867210)) (lf 3277079))) (node (node (node (lf 1335443) (lf 810733698323546123) (lf 1335443) (lf 1335443)) (node (lf 2886000675) (lf 1035913684658733084) (lf 2886000675) (lf 2886000675)) (node (lf 1630279) (lf 1103496267042521096) (lf 1630279) (lf 1630279)) (node (lf 4353927054535982596134) (lf 891795195497594902) (lf 4353927054535982596134) (lf 4353927054535982596134))) (node (node (lf 918828891648401540) (lf 1026926274868150283) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 102815948431523) (lf 8043645206227906461748) (lf 102815948431523) (lf 102815948431523)) (node (lf 8707854109071898083468) (lf 134701986414640) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 62129789796432) (lf 855785096081817648) (lf 62129789796432) (lf 62129789796432))) (node (node (lf 46732801187861) (lf 7084252369413516525592) (lf 46732801187861) (lf 46732801187861)) (node (lf 16174686381) (lf 8486529196882861523002) (lf 16174686381) (lf 16174686381)) (node (lf 48933972254741) (lf 5682263784414951669772) (lf 48933972254741) (lf 48933972254741)) (lf 1941725)) (node (node (lf 837756402579759250) (lf 8855446045267516456984) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 8523358271) (lf 9150666036628746534988) (lf 8523358271) (lf 8523358271)) (node (lf 1826911) (lf 8191291194421656813580) (lf 1826911) (lf 1826911)) (lf 3162411))) (node (node (node (lf 11074084997) (lf 837764092583575563) (lf 11074084997) (lf 11074084997)) (node (lf 10773348923200854310916) (lf 837764097147093036) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 14027366537) (lf 1103472078591655956) (lf 14027366537) (lf 14027366537)) (node (lf 66528037642343) (lf 7674701303260138422298) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 1433745) (lf 981901273039798283) (lf 1433745) (lf 1433745)) (node (lf 26391299260428) (lf 8412670159695316156468) (lf 26391299260428) (lf 26391299260428)) (node (lf 13893198023) (lf 1103503967650562116) (lf 13893198023) (lf 13893198023)) (node (lf 974947) (lf 936853188446388286) (lf 974947) (lf 974947))) (node (node (lf 99516339626117) (lf 9150359763266782461976) (lf 99516339626117) (lf 99516339626117)) (node (lf 12148170899) (lf 8043735284817523802176) (lf 12148170899) (lf 12148170899)) (node (lf 14966907031) (lf 6272568601973985820684) (lf 14966907031) (lf 14966907031)) (lf 3227907)) (node (node (lf 121506572230797) (lf 8855211860285916020764) (lf 121506572230797) (lf 121506572230797)) (node (lf 532542) (lf 9150621005030519259220) (lf 532542) (lf 532542)) (node (lf 53332690018385) (lf 738671709728833556) (lf 53332690018385) (lf 53332690018385)) (lf 3162439))) (node (node (node (lf 1122313) (lf 954862086109429812) (lf 1122313) (lf 1122313)) (node (lf 125906229436549) (lf 8043735273822407524396) (lf 125906229436549) (lf 125906229436549)) (node (lf 13893198019) (lf 1103475377529241626) (lf 13893198019) (lf 13893198019)) (node (lf 129757540335786) (lf 855774095059959844) (lf 129757540335786) (lf 129757540335786))) (node (node (lf 9731940489) (lf 1117012562409111563) (lf 9731940489) (lf 9731940489)) (node (lf 4228259887) (lf 8855464075059188760628) (lf 4228259887) (lf 4228259887)) (node (lf 132505178595533) (lf 5460866824533992112136) (lf 132505178595533) (lf 132505178595533)) (node (lf 1728691) (lf 130854232637544) (lf 1728691) (lf 1728691))) (node (node (lf 711652314142883974) (lf 8412553050711841521688) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 1098979476296204436) (lf 1008911878103760960) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 1549304248956297240) (lf 738667311682322444) (lf 1549304248956297240) (lf 1549304248956297240)) (lf 3326221)) (node (node (lf 1826975) (lf 837755301054070812) (lf 1826975) (lf 1826975)) (node (lf 13624713411) (lf 1117012562812010586) (lf 13624713411) (lf 13624713411)) (node (lf 1876195) (lf 855765298966937620) (lf 1876195) (lf 1876195)) (lf 3227993)))) (node (node (node (node (lf 548875) (lf 954846692946640920) (lf 548875) (lf 548875)) (node (lf 15100747921) (lf 8486484144393913319452) (lf 15100747921) (lf 15100747921)) (node (lf 125908377182403) (lf 1117024657439916144) (lf 125908377182403) (lf 125908377182403)) (node (lf 9003074083391570215076) (lf 765694405930991638) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 81000834017453136398098442) (lf 1035930175722176523) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 101166882275492) (lf 1080958477025542188) (lf 101166882275492) (lf 101166882275492)) (node (lf 121510062301381) (lf 1103478677137915946) (lf 121510062301381) (lf 121510062301381)) (node (lf 16175194319) (lf 792726999885283370) (lf 16175194319) (lf 16175194319))) (node (node (lf 14161207443) (lf 1080990363466727526) (lf 14161207443) (lf 14161207443)) (node (lf 11215908654132681342992) (lf 9150503897146556252218) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14698586323) (lf 7674638242969750470664) (lf 14698586323) (lf 14698586323)) (lf 8121139288)) (node (node (lf 85232590957988797898440714) (lf 8043735262827291246616) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 105015911276715) (lf 8412724216084984234060) (lf 105015911276715) (lf 105015911276715)) (node (lf 999919527894007962) (lf 7453340366678639755276) (lf 999919527894007962) (lf 999919527894007962)) (lf 3244315))) (node (node (node (lf 1089541) (lf 954848888546885643) (lf 1089541) (lf 1089541)) (node (lf 15235063971) (lf 7527082324569524437036) (lf 15235063971) (lf 15235063971)) (node (lf 1468229558850871302) (lf 1103463281961631756) (lf 1468229558850871302) (lf 1468229558850871302)) (node (lf 135805726941383) (lf 1071939182068957206) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 139271) (lf 1080969471201902603) (lf 139271) (lf 139271)) (node (lf 11745452195) (lf 8855301945472603127860) (lf 11745452195) (lf 11745452195)) (node (lf 6376005711) (lf 134703463465030) (lf 6376005711) (lf 6376005711)) (node (lf 132507192107185) (lf 1071957878195994672) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 83418980840614172431630340) (lf 8412417942723020161048) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 12953460881) (lf 8855473085556978401338) (lf 12953460881) (lf 12953460881)) (node (lf 48384216432660) (lf 6493920523659648335884) (lf 48384216432660) (lf 48384216432660)) (lf 69826908110910)) (node (node (lf 981886983952621714) (lf 8855464059666025971736) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 8523341855) (lf 9150566961834990714964) (lf 8523341855) (lf 8523341855)) (node (lf 12913153249393756454942) (lf 8781650055176219508748) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3326251))) (node (node (node (lf 13221601413) (lf 954857684640038923) (lf 13221601413) (lf 13221601413)) (node (lf 15369281699) (lf 8412580083304722071596) (lf 15369281699) (lf 15369281699)) (node (lf 13289160840) (lf 134702523645972) (lf 13289160840) (lf 13289160840)) (node (lf 1621361844068098148) (lf 8781587012478017601562) (lf 1621361844068098148) (lf 1621361844068098148))) (node (node (lf 1695879) (lf 1035944469373550603) (lf 1695879) (lf 1695879)) (node (lf 130303739125925) (lf 954862085505450036) (lf 130303739125925) (lf 130303739125925)) (node (lf 16040714439) (lf 134703462678598) (lf 16040714439) (lf 16040714439)) (node (lf 811059) (lf 1071961177267748926) (lf 811059) (lf 811059))) (node (node (lf 6641530511650192507012) (lf 7822230218754297856024) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1482805) (lf 8855392024062220468288) (lf 1482805) (lf 1482805)) (node (lf 122059885166742) (lf 675616915825278988) (lf 122059885166742) (lf 122059885166742)) (lf 3326211)) (node (node (lf 121506572181645) (lf 7822230220953321111580) (lf 121506572181645) (lf 121506572181645)) (node (lf 12953575601) (lf 1117009264277127252) (lf 12953575601) (lf 12953575601)) (node (lf 6510280784) (lf 747678907909849108) (lf 6510280784) (lf 6510280784)) (lf 3293511))) (node (node (node (lf 1188963496369373188) (lf 1008905279020367883) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 10847144907794593103878) (lf 954857687458938924) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1679437) (lf 1103473179177041956) (lf 1679437) (lf 1679437)) (node (lf 1941709) (lf 1071946878650351652) (lf 1941709) (lf 1941709))) (node (node (lf 1187977) (lf 1035951068658057312) (lf 1187977) (lf 1187977)) (node (lf 7449468971) (lf 9150620987438333214772) (lf 7449468971) (lf 7449468971)) (node (lf 15101206733) (lf 7010393326728413020168) (lf 15101206733) (lf 15101206733)) (node (lf 2007253) (lf 999903577189843006) (lf 2007253) (lf 2007253))) (node (node (lf 48929945346057) (lf 837753102030815256) (lf 48929945346057) (lf 48929945346057)) (node (lf 64874541793302) (lf 1026926276613275712) (lf 64874541793302) (lf 64874541793302)) (node (lf 50033349713947) (lf 7010528436916257636364) (lf 50033349713947) (lf 50033349713947)) (lf 3260687)) (node (node (lf 12819095703) (lf 8412580074508629049372) (lf 12819095703) (lf 12819095703)) (node (lf 14161600707) (lf 1026943868799320160) (lf 14161600707) (lf 14161600707)) (node (lf 15504007363) (lf 7453367392674450538516) (lf 15504007363) (lf 15504007363)) (lf 3211615)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1035911486239457304) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1008893188419813520) (lf 8855446047466539712540) (lf 1008893188419813520) (lf 1008893188419813520)) (node (lf 15369674949) (lf 1103473177297993736) (lf 15369674949) (lf 15369674949)) (node (lf 57731273482279) (lf 8191147084731138834454) (lf 57731273482279) (lf 57731273482279))) (node (node (lf 112710479126669) (lf 102263642112058) (lf 112710479126669) (lf 112710479126669)) (node (lf 101166882259080) (lf 8264979113515059462196) (lf 101166882259080) (lf 101166882259080)) (node (lf 130306155323533) (lf 134702523875376) (lf 130306155323533) (lf 130306155323533)) (node (lf 16040911055) (lf 1071957877793341482) (lf 16040911055) (lf 16040911055))) (node (node (lf 1220629) (lf 126452897923174) (lf 1220629) (lf 1220629)) (node (lf 11879702701) (lf 9150539925943575281722) (lf 11879702701) (lf 11879702701)) (node (lf 1728707) (lf 101164197281800) (lf 1728707) (lf 1728707)) (lf 1153058410315284664)) (node (node (lf 120407194837147) (lf 9150539907251877609496) (lf 120407194837147) (lf 120407194837147)) (node (lf 104466155454634) (lf 1008918475173527628) (lf 104466155454634) (lf 104466155454634)) (node (lf 14832853149) (lf 7453367388276404027404) (lf 14832853149) (lf 14832853149)) (lf 3195173))) (node (node (node (lf 4630585349) (lf 1035913685262712860) (lf 4630585349) (lf 4630585349)) (node (lf 12013887651) (lf 8412526040109193527340) (lf 12013887651) (lf 12013887651)) (node (lf 15503777987) (lf 1103478675124649996) (lf 15503777987) (lf 15503777987)) (node (lf 1108016365720846534) (lf 7453250302382673575962) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 385035) (lf 105561572507659) (lf 385035) (lf 385035)) (node (lf 1417261) (lf 8043699249423435006004) (lf 1417261) (lf 1417261)) (node (lf 7449731147) (lf 16443179112) (lf 7449731147) (lf 7449731147)) (node (lf 132507057660081) (lf 855780693203468336) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 99516339626131) (lf 6641602569237720039448) (lf 99516339626131) (lf 99516339626131)) (node (lf 8855301943827497320592) (lf 1080966173606936634) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 1098999269653364884) (lf 7305577262904345001996) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 17249018081)) (node (node (lf 1946370060) (lf 9150620972045170425880) (lf 1946370060) (lf 1946370060)) (node (lf 864796144299262110) (lf 8855446078252865290324) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 123710025195727) (lf 675621313871790100) (lf 123710025195727) (lf 123710025195727)) (lf 3309873))) (node (node (node (lf 73735) (lf 1035922479140667403) (lf 73735) (lf 73735)) (node (lf 12148121765) (lf 864785694911365164) (lf 12148121765) (lf 12148121765)) (node (lf 50032947060803) (lf 1103492969312894996) (lf 50032947060803) (lf 50032947060803)) (node (lf 15906463915) (lf 765702102512386084) (lf 15906463915) (lf 15906463915))) (node (node (lf 927837191354318982) (lf 1117009264881107028) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 130303739076749) (lf 9150566944242804670516) (lf 130303739076749) (lf 130303739076749)) (node (lf 62128917192783) (lf 1103512764146368586) (lf 62128917192783) (lf 62128917192783)) (node (lf 2007267) (lf 1071965575314260038) (lf 2007267) (lf 2007267))) (node (node (lf 7822230220957683957892) (lf 8486313005409049673752) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 3557064724) (lf 8486484164185122619456) (lf 3557064724) (lf 3557064724)) (node (lf 1108007568218308758) (lf 7010456379322219577356) (lf 1108007568218308758) (lf 1108007568218308758)) (lf 3260681)) (node (node (lf 4228112411) (lf 8486313007608072929308) (lf 4228112411) (lf 4228112411)) (node (lf 17248559289) (lf 8855464095949909688410) (lf 17248559289) (lf 17248559289)) (node (lf 15101321425) (lf 7674638249566820237332) (lf 15101321425) (lf 15101321425)) (lf 3244363))) (node (node (node (lf 10268844169) (lf 1035926877187244043) (lf 10268844169) (lf 10268844169)) (node (lf 1035923583015338118) (lf 8412724198492798189612) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 44535388872717) (lf 1103489671851704356) (lf 44535388872717) (lf 44535388872717)) (node (lf 16175177901) (lf 882806693175001126) (lf 16175177901) (lf 16175177901))) (node (node (lf 1712273) (lf 1117015861950873696) (lf 1712273) (lf 1712273)) (node (lf 11879702699) (lf 1116991672091082804) (lf 11879702699) (lf 11879702699)) (node (lf 123709085556881) (lf 7674512142180183867400) (lf 123709085556881) (lf 123709085556881)) (node (lf 8121147495) (lf 909835982286176326) (lf 8121147495) (lf 8121147495))) (node (node (lf 84122774184073) (lf 8265006119719660945432) (lf 84122774184073) (lf 84122774184073)) (node (lf 12416622745) (lf 9150666030031676768320) (lf 12416622745) (lf 12416622745)) (node (lf 50033282596890) (lf 765688909446594572) (lf 50033282596890) (lf 50033282596890)) (lf 3195157)) (node (node (lf 12953313437) (lf 8412634117704157593628) (lf 12953313437) (lf 12953313437)) (node (lf 8338874188302428700867) (lf 9150666047623862812768) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1876069) (lf 936830092259754004) (lf 1876069) (lf 1876069)) (lf 3342687))))) (node (node (node (node (node (lf 90117) (lf 3285391) (lf 90117) (lf 90117)) (node (lf 10537345169) (lf 8265096193911231774748) (lf 10537345169) (lf 10537345169)) (node (lf 11953940565910645915652) (lf 1035953267077333092) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 55531914428452) (lf 6272631657866327261206) (lf 55531914428452) (lf 55531914428452))) (node (node (lf 352267) (lf 1116991671687872523) (lf 352267) (lf 352267)) (node (lf 11879637129) (lf 8855464070661142249516) (lf 11879637129) (lf 11879637129)) (node (lf 114912724082885) (lf 134701181108260) (lf 114912724082885) (lf 114912724082885)) (node (lf 69826572574823) (lf 999900283486847014) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 1812127763) (lf 1035953265466703883) (lf 1812127763) (lf 1812127763)) (node (lf 12819226795) (lf 8486367067296275890234) (lf 12819226795) (lf 12819226795)) (node (lf 132506252353681) (lf 6493992579054663139336) (lf 132506252353681) (lf 132506252353681)) (node (lf 16712130791) (lf 1071967769371279434) (lf 16712130791) (lf 16712130791))) (node (node (lf 12416393365) (lf 864774699795087384) (lf 12416393365) (lf 12416393365)) (node (lf 1116998273120764056) (lf 8486457149184428113996) (lf 1116998273120764056) (lf 1116998273120764056)) (node (lf 122610245066907) (lf 855785093665898508) (lf 122610245066907) (lf 122610245066907)) (lf 3162391))) (node (node (node (lf 1204359) (lf 1116976279532273688) (lf 1204359) (lf 1204359)) (node (lf 1335331) (lf 1026906485403975708) (lf 1335331) (lf 1335331)) (node (lf 125907840311429) (lf 1103489669972656136) (lf 125907840311429) (lf 125907840311429)) (node (lf 57731273252903) (lf 101165136936982) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 112711552966797) (lf 981890277923356683) (lf 112711552966797) (lf 112711552966797)) (node (lf 10994520702000933650442) (lf 837768495193604148) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 8707800064226900869260) (lf 1103496269726875696) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 62129856913457) (lf 891806190613872682) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 29138736029701) (lf 136348502573176) (lf 29138736029701) (lf 29138736029701)) (node (lf 132504104607919) (lf 8855446063959214129210) (lf 132504104607919) (lf 132504104607919)) (node (lf 48933972369477) (lf 74773770731528) (lf 48933972369477) (lf 48933972369477)) (lf 2105565)) (node (node (lf 120407194820755) (lf 981868290106933272) (lf 120407194820755) (lf 120407194820755)) (node (lf 1564735) (lf 8855473095452583051340) (lf 1564735) (lf 1564735)) (node (lf 14832803997) (lf 8191264172823892541452) (lf 14832803997) (lf 14832803997)) (lf 3260711))) (node (node (node (lf 4630814725) (lf 85770967695388) (lf 4630814725) (lf 4630814725)) (node (lf 55528894275619) (lf 7084387488397454164012) (lf 55528894275619) (lf 55528894275619)) (node (lf 14027382981) (lf 134699570364428) (lf 14027382981) (lf 14027382981)) (node (lf 9076870067985174806694) (lf 7674638252865355120666) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 81605370723245044590002182) (lf 1117004866834595916) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 26391299309604) (lf 918833288486420532) (lf 26391299309604) (lf 26391299309604)) (node (lf 14027448519) (lf 134702925938750) (lf 14027448519) (lf 14027448519)) (node (lf 9445818464107209818288) (lf 1071953475720118320) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 99516071190661) (lf 8412490000317058220056) (lf 99516071190661) (lf 99516071190661)) (node (lf 483379) (lf 8855355995265201438784) (lf 483379) (lf 483379)) (node (lf 14967005335) (lf 666609717644263436) (lf 14967005335) (lf 14967005335)) (lf 1157561459784024256)) (node (node (lf 14832345243) (lf 7527046286976412385308) (lf 14832345243) (lf 14832345243)) (node (lf 105015844126878) (lf 9150611997831264501844) (lf 105015844126878) (lf 105015844126878)) (node (lf 14967070879) (lf 6493992585651732906004) (lf 14967070879) (lf 14967070879)) (lf 3195205))) (node (node (node (lf 1237127) (lf 837768490630152203) (lf 1237127) (lf 1237127)) (node (lf 15369281669) (lf 8855355984270085161004) (lf 15369281669) (lf 15369281669)) (node (lf 120410282221763) (lf 134702523662358) (lf 120410282221763) (lf 120410282221763)) (node (lf 130857723248842) (lf 855785095276511268) (lf 130857723248842) (lf 130857723248842))) (node (node (lf 3288473609) (lf 1026940568519524363) (lf 3288473609) (lf 3288473609)) (node (lf 1433647) (lf 9150593965840568942644) (lf 1433647) (lf 1433647)) (node (lf 12396716473473078755344) (lf 134706147213400) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 2023603) (lf 1071971072872398928) (lf 2023603) (lf 2023603))) (node (node (lf 10268893331) (lf 7822257240352062128152) (lf 10268893331) (lf 10268893331)) (node (lf 1098979476296319124) (lf 8486511185782886891584) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 1549304248956297300) (lf 8781343810401557757964) (lf 1549304248956297300) (lf 1549304248956297300)) (lf 3244301)) (node (node (lf 1302683) (lf 8486340029205837201436) (lf 1302683) (lf 1302683)) (node (lf 5033730115) (lf 1035947769519194202) (lf 5033730115) (lf 5033730115)) (node (lf 1859683) (lf 101165002588180) (lf 1859683) (lf 1859683)) (lf 3293521)))) (node (node (node (node (lf 155655) (lf 3187075) (lf 155655) (lf 155655)) (node (lf 15100780689) (lf 9150539909450900865052) (lf 15100780689) (lf 15100780689)) (node (lf 15369543875) (lf 9150666050922397696102) (lf 15369543875) (lf 15369543875)) (node (lf 1099008066820260036) (lf 828753600967917590) (lf 1099008066820260036) (lf 1099008066820260036))) (node (node (lf 80999653353768227677749252) (lf 954865381221548043) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12416491657) (lf 9150620983040286703660) (lf 12416491657) (lf 12416491657)) (node (lf 112713566560397) (lf 1103496269055787046) (lf 112713566560397) (lf 112713566560397)) (node (lf 13503584177088541343790) (lf 8191210143922015158310) (lf 13503584177088541343790) (lf 13503584177088541343790))) (node (node (lf 14161191059) (lf 1117018060974129252) (lf 14161191059) (lf 14161191059)) (node (lf 16040583343) (lf 8265060181606887161914) (lf 16040583343) (lf 16040583343)) (node (lf 6107586627) (lf 7010528434717234380808) (lf 6107586627) (lf 6107586627)) (lf 66528440295513)) (node (node (lf 50031738724379) (lf 8855355973274968883224) (lf 50031738724379) (lf 50031738724379)) (node (lf 34088820293658) (lf 8412697194487219961932) (lf 34088820293658) (lf 34088820293658)) (node (lf 999920078253867162) (lf 101164465717260) (lf 999920078253867162) (lf 999920078253867162)) (lf 3326231))) (node (node (node (lf 1597587) (lf 837755296490422283) (lf 1597587) (lf 1597587)) (node (lf 11208532131) (lf 9150666010240467468316) (lf 11208532131) (lf 11208532131)) (node (lf 1468216364241534982) (lf 134699301928968) (lf 1468216364241534982) (lf 1468216364241534982)) (node (lf 131407143526599) (lf 909809594007109654) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 918828892453732493) (lf 1035933476472012864) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 11611234467) (lf 8265006135112823734324) (lf 11611234467) (lf 11611234467)) (node (lf 1695823) (lf 1103512762401538096) (lf 1695823) (lf 1695823)) (node (lf 62129789796400) (lf 936849889374634032) (lf 62129789796400) (lf 62129789796400))) (node (node (lf 46732801122309) (lf 7822122132363240767512) (lf 46732801122309) (lf 46732801122309)) (node (lf 106114751766673) (lf 8855464078357723643962) (lf 106114751766673) (lf 106114751766673)) (node (lf 48384216547396) (lf 6051198665889813790732) (lf 48384216547396) (lf 48384216547396)) (lf 140753864851676)) (node (node (lf 981871590655615122) (lf 9150593950447406153752) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 69823350956063) (lf 1080976069211586636) (lf 69823350956063) (lf 69823350956063)) (node (lf 53332690034767) (lf 8781587004781436207116) (lf 53332690034767) (lf 53332690034767)) (lf 3195179))) (node (node (node (lf 13221568645) (lf 864785690750451723) (lf 13221568645) (lf 13221568645)) (node (lf 10773348927598900822020) (lf 7527136367765052981292) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 13960265924) (lf 1103473178103300116) (lf 13960265924) (lf 13960265924)) (node (lf 66528037642341) (lf 7674755346455666966554) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 1695889) (lf 1008922871206674439) (lf 1695889) (lf 1695889)) (node (lf 97318390292645) (lf 8486457135990288580660) (lf 97318390292645) (lf 97318390292645)) (node (lf 14966972619) (lf 134703328591940) (lf 14966972619) (lf 14966972619)) (node (lf 974931) (lf 104465953390654) (lf 974931) (lf 974931))) (node (node (lf 117108525670533) (lf 774702707247513624) (lf 117108525670533) (lf 117108525670533)) (node (lf 12550824099) (lf 8265096213702441074752) (lf 12550824099) (lf 12550824099)) (node (lf 16577716375) (lf 6493929530858903093260) (lf 16577716375) (lf 16577716375)) (lf 3252619)) (node (node (lf 10537312397) (lf 9150359765465805717532) (lf 10537312397) (lf 10537312397)) (node (lf 532528) (lf 1035944470984310868) (lf 532528) (lf 532528)) (node (lf 53332622901328) (lf 828753600833699860) (lf 53332622901328) (lf 53332622901328)) (lf 3211591))) (node (node (node (lf 9739988966106397196292) (lf 954862082686615563) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 8412526040113556504708) (lf 8265096202707324796972) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 14698537163) (lf 134702523695130) (lf 14698537163) (lf 14698537163)) (node (lf 130857051963562) (lf 855774096133701668) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 1187981) (lf 119855828156506) (lf 1187981) (lf 1187981)) (node (lf 7449485359) (lf 9150611980239078457396) (lf 7449485359) (lf 7449485359)) (node (lf 15101206735) (lf 6051162634893771505672) (lf 15101206735) (lf 15101206735)) (node (lf 1108019663920054450) (lf 891817185730150462) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 1253401) (lf 8486340027006813945880) (lf 1253401) (lf 1253401)) (node (lf 3422871575) (lf 8486529200181396406336) (lf 3422871575) (lf 3422871575)) (node (lf 12691900407449987481624) (lf 828753600296828940) (lf 12691900407449987481624) (lf 12691900407449987481624)) (lf 3162383)) (node (node (lf 10671579287) (lf 7822284264148849655836) (lf 10671579287) (lf 10671579287)) (node (lf 14161584323) (lf 8486529217773582450784) (lf 14161584323) (lf 14161584323)) (node (lf 15369789635) (lf 8191210134026410508308) (lf 15369789635) (lf 15369789635)) (lf 3277145)))) (node (node (node (node (lf 286739) (lf 954846689523597323) (lf 286739) (lf 286739)) (node (lf 15101075609) (lf 9150566931048665137180) (lf 15101075609) (lf 15101075609)) (node (lf 14295867589) (lf 1103458883646619656) (lf 14295867589) (lf 14295867589)) (node (lf 1099008066820014244) (lf 765694407004733462) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 95117487743109) (lf 1080966172666970123) (lf 95117487743109) (lf 95117487743109)) (node (lf 96768164659336) (lf 1116987274044571692) (lf 96768164659336) (lf 96768164659336)) (node (lf 130306155323589) (lf 134702523826218) (lf 130306155323589) (lf 130306155323589)) (node (lf 16175194287) (lf 936849888971980842) (lf 16175194287) (lf 16175194287))) (node (node (lf 12013756563) (lf 1080990361923141643) (lf 12013756563) (lf 12013756563)) (node (lf 11216124826914795126800) (lf 8265096210403906191418) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 14295916739) (lf 792708308187611144) (lf 14295916739) (lf 14295916739)) (lf 8121024600)) (node (node (lf 85232590957989897410068490) (lf 8412670144302153367576) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 105015911276699) (lf 8486511192379956658252) (lf 105015911276699) (lf 105015911276699)) (node (lf 15101305051) (lf 7674701295563557027852) (lf 15101305051) (lf 15101305051)) (lf 3277083))) (node (node (node (lf 872488965) (lf 981870486713761803) (lf 872488965) (lf 872488965)) (node (lf 11476983971) (lf 7822230229749414133804) (lf 11476983971) (lf 11476983971)) (node (lf 12027736546106338197510) (lf 1103466580496564236) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 135805726941351) (lf 828753601236353050) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 253969) (lf 1116998269764829248) (lf 253969) (lf 253969)) (node (lf 12550791339) (lf 9150449850652492824628) (lf 12550791339) (lf 12550791339)) (node (lf 7449747535) (lf 134703731900490) (lf 7449747535) (lf 7449747535)) (node (lf 141303419363537) (lf 7453340386469849055280) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 86321931657363) (lf 8855139800492854706200) (lf 86321931657363) (lf 86321931657363)) (node (lf 16174817457) (lf 9150620990736868098106) (lf 16174817457) (lf 16174817457)) (node (lf 117112149942421) (lf 828743704692031500) (lf 117112149942421) (lf 117112149942421)) (lf 69826907979838)) (node (node (lf 1286173) (lf 9150611964845915668504) (lf 1286173) (lf 1286173)) (node (lf 96114251527134608856825886) (lf 981901275455766612) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 12913288357932668928030) (lf 828744804740546580) (lf 12913288357932668928030) (lf 12913288357932668928030)) (lf 3178801))) (node (node (node (lf 11074183301) (lf 981879282806915083) (lf 11074183301) (lf 11074183301)) (node (lf 99517413499043) (lf 8486367059599694495788) (lf 99517413499043) (lf 99517413499043)) (node (lf 13960265864) (lf 1103486372243030036) (lf 13960265864) (lf 13960265864)) (node (lf 16040960203) (lf 8781650062872800903194) (lf 16040960203) (lf 16040960203))) (node (node (lf 1433759) (lf 1080980467862077524) (lf 1433759) (lf 1433759)) (node (lf 130303739125901) (lf 8412697181293080428596) (lf 130303739125901) (lf 130303739125901)) (node (lf 16040845519) (lf 134703462809670) (lf 16040845519) (lf 16040845519)) (node (lf 679987) (lf 909834889216999492) (lf 679987) (lf 679987))) (node (node (lf 7822122132367603810436) (lf 8043591147639215128600) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 3557179428) (lf 9150539929242110165056) (lf 3557179428) (lf 3557179428)) (node (lf 135254830104726) (lf 6125012663782550487052) (lf 135254830104726) (lf 135254830104726)) (lf 3178761)) (node (node (lf 990878240020267148) (lf 8043591149838238384156) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 141300197744817) (lf 8412724223781565628506) (lf 141300197744817) (lf 141300197744817)) (node (lf 123710025212113) (lf 6494019607249497178132) (lf 123710025212113) (lf 123710025212113)) (lf 3342663))) (node (node (node (lf 1188963496839159814) (lf 1026919680147488820) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 11745419427) (lf 8412697176895033917484) (lf 11745419427) (lf 11745419427)) (node (lf 44535388921925) (lf 1103475378200330276) (lf 44535388921925) (lf 44535388921925)) (node (lf 1941677) (lf 828755801064947750) (lf 1941677) (lf 1941677))) (node (node (lf 11879456905) (lf 1035951066443415563) (lf 11879456905) (lf 11879456905)) (node (lf 4228243495) (lf 1035926878798266420) (lf 4228243495) (lf 4228243495)) (node (lf 16174948557) (lf 7453115184498247565320) (lf 16174948557) (lf 16174948557)) (node (lf 2007221) (lf 104460584681534) (lf 2007221) (lf 2007221))) (node (node (lf 48929945329673) (lf 7527136356769936703512) (lf 48929945329673) (lf 48929945329673)) (node (lf 12953526453) (lf 8855473088855513284672) (lf 12953526453) (lf 12953526453)) (node (lf 51683154083914) (lf 7231889365801174908940) (lf 51683154083914) (lf 51683154083914)) (lf 3293455)) (node (node (lf 14966579351) (lf 8855301932278463594524) (lf 14966579351) (lf 14966579351)) (node (lf 15235342531) (lf 8855473106447699329120) (lf 15235342531) (lf 15235342531)) (node (lf 15504007331) (lf 7674728321559367811092) (lf 15504007331) (lf 15504007331)) (lf 3244383)))) (node (node (node (node (lf 1106053) (lf 1035911484024225803) (lf 1106053) (lf 1106053)) (node (lf 1008911880251736216) (lf 9150593952646429409308) (lf 1008911880251736216) (lf 1008911880251736216)) (node (lf 14295801989) (lf 1103475376321282056) (lf 14295801989) (lf 14295801989)) (node (lf 61029942616135) (lf 792716004769005590) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 112711552868493) (lf 102263037575179) (lf 112711552868493) (lf 112711552868493)) (node (lf 1400875) (lf 8412553066105004310580) (lf 1400875) (lf 1400875)) (node (lf 121509793800333) (lf 1103486374122078256) (lf 121509793800333) (lf 121509793800333)) (node (lf 16040911023) (lf 7453340383171314171946) (lf 16040911023) (lf 16040911023))) (node (node (lf 29138736029715) (lf 126452293746699) (lf 29138736029715) (lf 29138736029715)) (node (lf 106114751783085) (lf 954865384040333370) (lf 106114751783085) (lf 106114751783085)) (node (lf 1728659) (lf 7674701293364533772296) (lf 1728659) (lf 1728659)) (lf 136905708437688)) (node (node (lf 102814874558611) (lf 954846692342661144) (lf 102814874558611) (lf 102814874558611)) (node (lf 104466155454618) (lf 8486529206778466173004) (lf 104466155454618) (lf 104466155454618)) (node (lf 15101305045) (lf 7453376395475658784780) (lf 15101305045) (lf 15101305045)) (lf 3227941))) (node (node (node (lf 1409392645) (lf 1035913683047514123) (lf 1409392645) (lf 1409392645)) (node (lf 15235113123) (lf 8486313016404165951532) (lf 15235113123) (lf 15235113123)) (node (lf 1695943) (lf 134702523580428) (lf 1695943) (lf 1695943)) (node (lf 1108016365720846502) (lf 7674611231267590848538) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 647179) (lf 981896874993221643) (lf 647179) (lf 647179)) (node (lf 26941055131685) (lf 8265060178308352278580) (lf 26941055131685) (lf 26941055131685)) (node (lf 6375989319) (lf 134706147819630) (lf 6375989319) (lf 6375989319)) (node (lf 141303419117745) (lf 891809489148756016) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 117108525670547) (lf 7084324427007554584600) (lf 117108525670547) (lf 117108525670547)) (node (lf 1466419) (lf 1116994970625966138) (lf 1466419) (lf 1466419)) (node (lf 1098995421161226388) (lf 7453151215494289850380) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 17249018049)) (node (node (lf 15944663597068) (lf 1035911485635477528) (lf 15944663597068) (lf 15944663597068)) (node (lf 105565935583406) (lf 9150593983432754987092) (lf 105565935583406) (lf 105565935583406)) (node (lf 123710025195679) (lf 675621314945531924) (lf 123710025195679) (lf 123710025195679)) (lf 3326257))) (node (node (node (lf 188423) (lf 1080958476085461003) (lf 188423) (lf 188423)) (node (lf 11611185285) (lf 7822338316140471222316) (lf 11611185285) (lf 11611185285)) (node (lf 99739700883462732043010058) (lf 1103496267847827476) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16040878283) (lf 765702103586127908) (lf 16040878283) (lf 16040878283))) (node (node (lf 1187857) (lf 1117009263874179083) (lf 1187857) (lf 1187857)) (node (lf 1062946280693907620) (lf 981883683269722164) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 62128917192781) (lf 134704133767248) (lf 62128917192781) (lf 62128917192781)) (node (lf 2007251) (lf 936859785516154954) (lf 2007251) (lf 2007251))) (node (node (lf 7822230220957885309060) (lf 8855247886883911794712) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 101716973740181) (lf 8855419045659984740416) (lf 101716973740181) (lf 101716973740181)) (node (lf 66526963769429) (lf 7453178237092054122508) (lf 66526963769429) (lf 66526963769429)) (lf 3293449)) (node (node (lf 6375596059) (lf 8855247889082935050268) (lf 6375596059) (lf 6375596059)) (node (lf 17248559281) (lf 9150612001129799385178) (lf 17248559281) (lf 17248559281)) (node (lf 17248821471) (lf 792714905257377812) (lf 17248821471) (lf 17248821471)) (lf 3342667))) (node (node (node (lf 1187977) (lf 1080962875676033076) (lf 1187977) (lf 1187977)) (node (lf 11879637157) (lf 8486511174787770613804) (lf 11879637157) (lf 11879637157)) (node (lf 43985633099844) (lf 1103490771363348516) (lf 43985633099844) (lf 43985633099844)) (node (lf 15906676941) (lf 891813892429758502) (lf 15906676941) (lf 15906676941))) (node (node (lf 14027202705) (lf 1117015860944044043) (lf 14027202705) (lf 14027202705)) (node (lf 11879702695) (lf 7527136375461634375738) (lf 11879702695) (lf 11879702695)) (node (lf 132505178579089) (lf 828744803935240200) (lf 132505178579089) (lf 132505178579089)) (node (lf 991351) (lf 936857580050448454) (lf 991351) (lf 991351))) (node (node (lf 101715094462613) (lf 8412580072309605793816) (lf 101715094462613) (lf 101715094462613)) (node (lf 16711622837) (lf 1080969472141819968) (lf 16711622837) (lf 16711622837)) (node (lf 122610379350219) (lf 828759097855049740) (lf 122610379350219) (lf 122610379350219)) (lf 3227925)) (node (node (lf 15100797085) (lf 8855355975473992138780) (lf 15100797085) (lf 15100797085)) (node (lf 1613893) (lf 1080987064327864416) (lf 1613893) (lf 1613893)) (node (lf 57731139264549) (lf 8191291198819703324692) (lf 57731139264549) (lf 57731139264549)) (lf 3228009))))) (node (node (node (node (node (lf 155653) (lf 3309935) (lf 155653) (lf 155653)) (node (lf 12953297049) (lf 8412670146501176623132) (lf 12953297049) (lf 12953297049)) (node (lf 11953940565911115702276) (lf 9150666049822886068324) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 57181383196708) (lf 6493992586751244533782) (lf 57181383196708) (lf 57181383196708))) (node (node (lf 614411) (lf 98964502642699) (lf 614411) (lf 614411)) (node (lf 12416508041) (lf 9150611975841031946284) (lf 12416508041) (lf 12416508041)) (node (lf 121510062301387) (lf 1103512761596231716) (lf 121510062301387) (lf 121510062301387)) (node (lf 69826572574767) (lf 101166210678822) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 10134659219) (lf 1080989263955099748) (lf 10134659219) (lf 10134659219)) (node (lf 16040452267) (lf 8855301948771138011194) (lf 16040452267) (lf 16040452267)) (node (lf 8855446076609906966672) (lf 738665112659066888) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 2040055) (lf 114356189331536) (lf 2040055) (lf 2040055))) (node (node (lf 12416393353) (lf 8265060162915189489688) (lf 12416393353) (lf 12416393353)) (node (lf 1531963) (lf 8855392030659290234956) (lf 1531963) (lf 1531963)) (node (lf 122610245001371) (lf 882806691430170636) (lf 122610245001371) (lf 122610245001371)) (lf 3211543))) (node (node (node (lf 1335431) (lf 83571944439832) (lf 1335431) (lf 1335431)) (node (lf 2617548835) (lf 8855473069064303984668) (lf 2617548835) (lf 2617548835)) (node (lf 125908377182341) (lf 1103490769484300296) (lf 125908377182341) (lf 125908377182341)) (node (lf 61029808136231) (lf 7674701301061115166742) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 774704907479523460) (lf 1008911878707740736) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 102816082665643) (lf 7527136372163099492404) (lf 102816082665643) (lf 102816082665643)) (node (lf 8707854109071898132620) (lf 134701986283568) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 62129856716849) (lf 909820589123387434) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 46732801155093) (lf 136347898544139) (lf 46732801155093) (lf 46732801155093)) (node (lf 12953460909) (lf 9150593969139103825978) (lf 12953460909) (lf 12953460909)) (node (lf 48933972369429) (lf 1071931485487693832) (lf 48933972369429) (lf 48933972369429)) (lf 2007277)) (node (node (lf 120409073901723) (lf 8412724187497681911832) (lf 120409073901723) (lf 120409073901723)) (node (lf 4362592315) (lf 9150621000632472748108) (lf 4362592315) (lf 4362592315)) (node (lf 14832738461) (lf 909804097522712588) (lf 14832738461) (lf 14832738461)) (lf 3309863))) (node (node (node (lf 9463472261) (lf 85770362912779) (lf 9463472261) (lf 9463472261)) (node (lf 55528894341157) (lf 8855274919476792344620) (lf 55528894341157) (lf 55528894341157)) (node (lf 13356277897) (lf 134699570495500) (lf 13356277897) (lf 13356277897)) (node (lf 62129454243941) (lf 8191147086930162090010) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 1187975) (lf 1117004865827602443) (lf 1187975) (lf 1187975)) (node (lf 26391299309580) (lf 8043735278220454035508) (lf 26391299309580) (lf 26391299309580)) (node (lf 14966989007) (lf 1103512763341062206) (lf 14966989007) (lf 14966989007)) (node (lf 1153054011731607728) (lf 891817192172601406) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 117108257235077) (lf 8486276976612030644248) (lf 117108257235077) (lf 117108257235077)) (node (lf 12550840499) (lf 9150503900445091135552) (lf 12550840499) (lf 12550840499)) (node (lf 14161600663) (lf 8781316788803793485836) (lf 14161600663) (lf 14161600663)) (lf 3162371)) (node (node (lf 86322065875085) (lf 8043555121041219354652) (lf 86322065875085) (lf 86322065875085)) (node (lf 1581121) (lf 1026937271729553492) (lf 1581121) (lf 1581121)) (node (lf 1008928926708908190) (lf 7010501419716539875348) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3227973))) (node (node (node (lf 1368199) (lf 864790088797028363) (lf 1368199) (lf 1368199)) (node (lf 99517413499013) (lf 9150503889449974857772) (lf 99517413499013) (lf 99517413499013)) (node (lf 13758980291) (lf 134700241453078) (lf 13758980291) (lf 13758980291)) (node (lf 130857723248810) (lf 101166076330020) (lf 130857723248810) (lf 130857723248810))) (node (node (lf 5435957257) (lf 1035947767908483083) (lf 5435957257) (lf 5435957257)) (node (lf 3288719403) (lf 1008905281033994292) (lf 3288719403) (lf 3288719403)) (node (lf 14027448525) (lf 134705073422430) (lf 14027448525) (lf 14027448525)) (node (lf 1859795) (lf 12348883032) (lf 1859795) (lf 1859795))) (node (node (lf 10671562903) (lf 8043618169236979400728) (lf 10671562903) (lf 10671562903)) (node (lf 9002839869819446395028) (lf 8855446067257749012544) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1549291054346960920) (lf 828752500785184780) (lf 1549291054346960920) (lf 1549291054346960920)) (lf 3260685)) (node (node (lf 1302679) (lf 8855274910680699322396) (lf 1302679) (lf 1302679)) (node (lf 5033746499) (lf 9150666044325327929434) (lf 5033746499) (lf 5033746499)) (node (lf 6913040483) (lf 999900282278887444) (lf 6913040483) (lf 6913040483)) (lf 3342673)))) (node (node (node (node (lf 155659) (lf 3219847) (lf 155659) (lf 155659)) (node (lf 15101075613) (lf 954848891365916700) (lf 15101075613) (lf 15101075613)) (node (lf 117111747289283) (lf 1080990362862747750) (lf 117111747289283) (lf 117111747289283)) (node (lf 1099008066820260004) (lf 747680007421476886) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 81000833945388945089052676) (lf 981886979388424203) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12416589961) (lf 1035922480751755308) (lf 12416589961) (lf 12416589961)) (node (lf 121509793849485) (lf 134701315194918) (lf 121509793849485) (lf 121509793849485)) (node (lf 110621361578709332299202606) (lf 828759099868315690) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 10403111059) (lf 1117018059967332363) (lf 10403111059) (lf 10403111059)) (node (lf 1450033) (lf 8412634134196832010298) (lf 1450033) (lf 1450033)) (node (lf 6107586579) (lf 765686710423339016) (lf 6107586579) (lf 6107586579)) (lf 66528373178456)) (node (node (lf 85231410240267290920763402) (lf 9150503878454858579992) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 34088820228122) (lf 9150566957436944203852) (lf 34088820228122) (lf 34088820228122)) (node (lf 999920078253801626) (lf 101164465848332) (lf 999920078253801626) (lf 999920078253801626)) (lf 3162395))) (node (node (node (lf 1597603) (lf 864776894657298443) (lf 1597603) (lf 1597603)) (node (lf 11476967587) (lf 1080949680932519964) (lf 11476967587) (lf 11476967587)) (node (lf 12027736546106338197510) (lf 134699302060040) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 131407143526567) (lf 936831191771381782) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 918828892453707908) (lf 1035933474257109003) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 12550774955) (lf 8412580087702768582708) (lf 12550774955) (lf 12550774955)) (node (lf 5436465227) (lf 134702926594110) (lf 5436465227) (lf 5436465227)) (node (lf 62129789599792) (lf 101166881636400) (lf 62129789599792) (lf 62129789599792))) (node (node (lf 83417800140907063963435012) (lf 8043483061248158040088) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 132504104607917) (lf 9150611983537613340730) (lf 132504104607917) (lf 132504104607917)) (node (lf 48384216547348) (lf 6124985642184786214924) (lf 48384216547348) (lf 48384216547348)) (lf 69826438225983)) (node (node (lf 981886983952629915) (lf 1008889887871205400) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 8523341883) (lf 1117004866230616140) (lf 8523341883) (lf 8523341883)) (node (lf 69825498701915) (lf 1071933684510818316) (lf 69825498701915) (lf 69825498701915)) (lf 3244331))) (node (node (node (lf 10000375941) (lf 918828891043889196) (lf 10000375941) (lf 10000375941)) (node (lf 11611185315) (lf 7822284272944942678060) (lf 11611185315) (lf 11611185315)) (node (lf 114362498449544) (lf 1103475377126588436) (lf 114362498449544) (lf 114362498449544)) (node (lf 1621357445551800420) (lf 8191291202118238208026) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 1302663) (lf 1026937269984591883) (lf 1302663) (lf 1302663)) (node (lf 97318390292621) (lf 8855392017465150701620) (lf 97318390292621) (lf 97318390292621)) (node (lf 16040714443) (lf 1103512763743715396) (lf 16040714443) (lf 16040714443)) (node (lf 974899) (lf 999903583229689918) (lf 974899) (lf 974899))) (node (node (lf 117110136348821) (lf 7084360455804573614104) (lf 117110136348821) (lf 117110136348821)) (node (lf 12550824083) (lf 8412670166292385923136) (lf 12550824083) (lf 12550824083)) (node (lf 16577519767) (lf 7010438364923710062604) (lf 16577519767) (lf 16577519767)) (lf 3260675)) (node (node (lf 14832345237) (lf 774704906270769180) (lf 14832345237) (lf 14832345237)) (node (lf 106115691389105) (lf 9150666041026793046100) (lf 106115691389105) (lf 106115691389105)) (node (lf 6510329944) (lf 7010510426915794632724) (lf 6510329944) (lf 6510329944)) (lf 3227975))) (node (node (node (lf 9739988966106397196292) (lf 981883680853491723) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1368103) (lf 8855392013067104190508) (lf 1368103) (lf 1368103)) (node (lf 14698504387) (lf 1103492969715548186) (lf 14698504387) (lf 14698504387)) (node (lf 1974509) (lf 891802892078989348) (lf 1974509) (lf 1974509))) (node (node (lf 11879456909) (lf 119855223881739) (lf 11879456909) (lf 11879456909)) (node (lf 3154468903) (lf 1026919679543509044) (lf 3154468903) (lf 3154468903)) (node (lf 16174948559) (lf 6272523563778688778248) (lf 16174948559) (lf 16174948559)) (node (lf 2040053) (lf 909831584239665214) (lf 2040053) (lf 2040053))) (node (node (lf 13745439023113) (lf 8855274908481676066840) (lf 13745439023113) (lf 13745439023113)) (node (lf 4228177943) (lf 8855464081656258527296) (lf 4228177943) (lf 4228177943)) (node (lf 1794139) (lf 7453232280287582666764) (lf 1794139) (lf 1794139)) (lf 3211535)) (node (node (lf 12819095707) (lf 8043645193033766928412) (lf 12819095707) (lf 12819095707)) (node (lf 15235326147) (lf 8855464099248444571744) (lf 15235326147) (lf 15235326147)) (node (lf 15369789603) (lf 855765300040679444) (lf 15369789603) (lf 15369789603)) (lf 3342681)))) (node (node (node (node (lf 548883) (lf 1026904286984699928) (lf 548883) (lf 548883)) (node (lf 15101075601) (lf 8412724189696705167388) (lf 15101075601) (lf 15101075601)) (node (lf 15369609413) (lf 1103463281693196296) (lf 15369609413) (lf 15369609413)) (node (lf 1892455) (lf 7010555464011580047382) (lf 1892455) (lf 1892455))) (node (node (lf 112709673787525) (lf 1116994971229945914) (lf 112709673787525) (lf 112709673787525)) (node (lf 101166211170440) (lf 7084387492795500675124) (lf 101166211170440) (lf 101166211170440)) (node (lf 114912724033677) (lf 134701583630378) (lf 114912724033677) (lf 114912724033677)) (node (lf 132507192058063) (lf 101166478983210) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 14161240211) (lf 1117019160485757030) (lf 14161240211) (lf 14161240211)) (node (lf 11216124835161333678096) (lf 8412670162993851039802) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 14295916691) (lf 855785093397463048) (lf 14295916691) (lf 14295916691)) (lf 141303956299961)) (node (node (lf 87421711769747) (lf 8486457120597125791768) (lf 87421711769747) (lf 87421711769747)) (node (lf 105015911211163) (lf 8855446073854818779212) (lf 105015911211163) (lf 105015911211163)) (node (lf 14832853205) (lf 855760900920426508) (lf 14832853205) (lf 14832853205)) (lf 3293467))) (node (node (node (lf 1409359877) (lf 1008892084880637963) (lf 1409359877) (lf 1409359877)) (node (lf 12013854883) (lf 8043591158634331406380) (lf 12013854883) (lf 12013854883)) (node (lf 13893165251) (lf 1103472078054785036) (lf 13893165251) (lf 13893165251)) (node (lf 131407143297191) (lf 6494019610548032061466) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 385041) (lf 1116998268757737483) (lf 385041) (lf 385041)) (node (lf 12550758563) (lf 864790092957876276) (lf 12550758563) (lf 12550758563)) (node (lf 5302214727) (lf 134704134553680) (lf 5302214727) (lf 5302214727)) (node (lf 141303419363505) (lf 855780692129726512) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 99516071190675) (lf 9150287705672744402968) (lf 99516071190675) (lf 99516071190675)) (node (lf 16174686353) (lf 1035930177333149754) (lf 16174686353) (lf 16174686353)) (node (lf 121510330671253) (lf 7010429357724455305228) (lf 121510330671253) (lf 121510330671253)) (lf 69826371108926)) (node (node (lf 15944730714125) (lf 1026904286380720152) (lf 15944730714125) (lf 15944730714125)) (node (lf 106115691405487) (lf 8412724220483030745172) (lf 106115691405487) (lf 106115691405487)) (node (lf 12913288357382577569822) (lf 7010438369321756573716) (lf 12913288357382577569822) (lf 12913288357382577569822)) (lf 3211569))) (node (node (node (lf 13221666949) (lf 1008900880973791243) (lf 13221666949) (lf 13221666949)) (node (lf 125905692565667) (lf 8855301941074556616748) (lf 125905692565667) (lf 125905692565667)) (node (lf 13960249480) (lf 1103489670777962516) (lf 13960249480) (lf 13960249480)) (node (lf 16040960171) (lf 828753601907441700) (lf 16040960171) (lf 16040960171))) (node (node (lf 1695903) (lf 1080980466318344203) (lf 1695903) (lf 1695903)) (node (lf 97318390243469) (lf 8486484157588052852788) (lf 97318390243469) (lf 97318390243469)) (node (lf 1712209) (lf 134703731114058) (lf 1712209) (lf 1712209)) (node (lf 64877763379250) (lf 936856486981271620) (lf 64877763379250) (lf 64877763379250))) (node (node (lf 7822230220957885309074) (lf 8264952076524132401176) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 3557179412) (lf 954868682575216704) (lf 3557179412) (lf 3557179412)) (node (lf 135254024700054) (lf 6272586616372495335436) (lf 135254024700054) (lf 135254024700054)) (lf 3211529)) (node (node (lf 1302559) (lf 8264952078723155656732) (lf 1302559) (lf 1302559)) (node (lf 17248559295) (lf 9150593986731289870426) (lf 17248559295) (lf 17248559295)) (node (lf 15101321437) (lf 7674611227969055965204) (lf 15101321437) (lf 15101321437)) (lf 3162443))) (node (node (node (lf 10268778629) (lf 1026919677798285323) (lf 10268778629) (lf 10268778629)) (node (lf 15503515811) (lf 9150566939844758159404) (lf 15503515811) (lf 15503515811)) (node (lf 44535388921869) (lf 1103478676735262756) (lf 44535388921869) (lf 44535388921869)) (node (lf 16175177957) (lf 828759099599880230) (lf 16175177957) (lf 16175177957))) (node (node (lf 14026940553) (lf 1080987064931844192) (lf 14026940553) (lf 14026940553)) (node (lf 7449468967) (lf 9150666023434607001652) (lf 7449468967) (lf 7449468967)) (node (lf 14027432081) (lf 828743704423596040) (lf 14027432081) (lf 14027432081)) (node (lf 2023543) (lf 1071961172301512766) (lf 2023543) (lf 2023543))) (node (node (lf 48380189507592) (lf 7822284261949826400280) (lf 48380189507592) (lf 48380189507592)) (node (lf 106115288703129) (lf 9150620994035402981440) (lf 106115288703129) (lf 106115288703129)) (node (lf 51683154083866) (lf 7453250294686092181516) (lf 51683154083866) (lf 51683154083866)) (lf 3326223)) (node (node (lf 14966841503) (lf 9150449837458353291292) (lf 14966841503) (lf 14966841503)) (node (lf 14161633475) (lf 9150621011627589025888) (lf 14161633475) (lf 14161633475)) (node (lf 1859779) (lf 7674737328758622568468) (lf 1859779) (lf 1859779)) (lf 3277151)))) (node (node (node (node (lf 1204357) (lf 1080947482513244184) (lf 1204357) (lf 1204357)) (node (lf 1008911880251736208) (lf 8486529180390187106332) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 15369543813) (lf 1103478674856214536) (lf 15369543813) (lf 15369543813)) (node (lf 61029942616103) (lf 855785094336987158) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 95118293049477) (lf 918839882200645643) (lf 95118293049477) (lf 95118293049477)) (node (lf 90067113590792198824411146) (lf 8486340042399976734772) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 130305886822541) (lf 1103489672657010736) (lf 130305886822541) (lf 130305886822541)) (node (lf 1080995317645164718) (lf 855777393594843178) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 29139004465171) (lf 1117024658043895920) (lf 29139004465171) (lf 29139004465171)) (node (lf 132503030849709) (lf 9150566947541339553850) (lf 132503030849709) (lf 132503030849709)) (node (lf 14698569923) (lf 855758701897170952) (lf 14698569923) (lf 14698569923)) (lf 140754200461496)) (node (node (lf 120407060603027) (lf 8412697165899917639704) (lf 120407060603027) (lf 120407060603027)) (node (lf 104466155389082) (lf 8855464088253328293964) (lf 104466155389082) (lf 104466155389082)) (node (lf 15101305037) (lf 891789697939456012) (lf 15101305037) (lf 15101305037)) (lf 3162407))) (node (node (node (lf 2483134469) (lf 1080949679992307723) (lf 2483134469) (lf 2483134469)) (node (lf 8338730055520019054755) (lf 8855247897879028072492) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1892551) (lf 1103490769752735756) (lf 1892551) (lf 1892551)) (node (lf 1071983720075411622) (lf 765696604954247194) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 385055) (lf 1008918473160097803) (lf 385055) (lf 385055)) (node (lf 26941055131661) (lf 8412634130898297126964) (lf 26941055131661) (lf 26941055131661)) (node (lf 7449731143) (lf 1103489673596534846) (lf 7449731143) (lf 7449731143)) (node (lf 1153054011731837136) (lf 909823887658270768) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 117110136283283) (lf 7527046284777389129752) (lf 117110136283283) (lf 117110136283283)) (node (lf 434227) (lf 7822338327135587500096) (lf 434227) (lf 434227)) (node (lf 9003002017000365523092) (lf 7674512144379207122956) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 17248952545)) (node (node (lf 1946320908) (lf 9150666008041444212760) (lf 1946320908) (lf 1946320908)) (node (lf 105565935583390) (lf 1008922873220038740) (lf 105565935583390) (lf 105565935583390)) (node (lf 15101321423) (lf 828747003763834900) (lf 15101321423) (lf 15101321423)) (lf 3162431))) (node (node (node (lf 319495) (lf 1116987274648551468) (lf 319495) (lf 319495)) (node (lf 15369347237) (lf 8265060173910305767468) (lf 15369347237) (lf 15369347237)) (node (lf 12175202411205714526218) (lf 134700107235348) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 16040878251) (lf 828759099465662500) (lf 16040878251) (lf 16040878251))) (node (node (lf 1140957193) (lf 116557293273172) (lf 1140957193) (lf 1140957193)) (node (lf 1062946280693907596) (lf 8412724202890844700724) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 12396644407632502292496) (lf 134704133898320) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 2007219) (lf 111063023157322) (lf 2007219) (lf 2007219))) (node (node (lf 1237015) (lf 9150395792063801491480) (lf 1237015) (lf 1237015)) (node (lf 99517816152213) (lf 9150566950839874437184) (lf 99517816152213) (lf 99517816152213)) (node (lf 53332287332377) (lf 7674539165976971395084) (lf 53332287332377) (lf 53332287332377)) (lf 3326217)) (node (node (lf 4228112407) (lf 9150395794262824747036) (lf 4228112407) (lf 4228112407)) (node (lf 1153027620231119024) (lf 1026940570264436826) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 15101305041) (lf 855785094202769428) (lf 15101305041) (lf 15101305041)) (lf 3178833))) (node (node (node (lf 1253513) (lf 1080962874132037643) (lf 1253513) (lf 1253513)) (node (lf 12416508069) (lf 9150593961442522431532) (lf 12416508069) (lf 12416508069)) (node (lf 43985633099788) (lf 1103492970386636836) (lf 43985633099788) (lf 43985633099788)) (node (lf 15906676909) (lf 909828290939273254) (lf 15906676909) (lf 15906676909))) (node (node (lf 1204243) (lf 123154363039840) (lf 1204243) (lf 1204243)) (node (lf 12819243183) (lf 7822284280641524072506) (lf 12819243183) (lf 12819243183)) (node (lf 16175079633) (lf 7010438362724686807048) (lf 16175079633) (lf 16175079633)) (node (lf 8523800679) (lf 1071965570348023878) (lf 8523800679) (lf 8523800679))) (node (node (lf 10268893321) (lf 8486367048604578218008) (lf 10268893321) (lf 10268893321)) (node (lf 12953526425) (lf 1116998269160849472) (lf 12953526425) (lf 12953526425)) (node (lf 122610379350171) (lf 7674638245168773726220) (lf 122610379350171) (lf 122610379350171)) (lf 3277077)) (node (node (lf 12953313433) (lf 9150503880653881835548) (lf 12953313433) (lf 12953313433)) (node (lf 55531042086981) (lf 1117015861346893920) (lf 55531042086981) (lf 55531042086981)) (node (lf 57731139018789) (lf 936830093333495828) (lf 57731139018789) (lf 57731139018789)) (lf 3309929))))) (node (node (node (node (node (lf 286725) (lf 3342703) (lf 286725) (lf 286725)) (node (lf 15100780697) (lf 8486457122796149047324) (lf 15100780697) (lf 15100780697)) (node (lf 13758931139) (lf 1080989263351119972) (lf 13758931139) (lf 13758931139)) (node (lf 125909316706469) (lf 738672808166719510) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 1155085) (lf 864793387331960843) (lf 1155085) (lf 1155085)) (node (lf 12416589989) (lf 1026915281496997932) (lf 12416589989) (lf 12416589989)) (node (lf 130306155323595) (lf 134702523793446) (lf 130306155323595) (lf 130306155323595)) (node (lf 13503584177088541540398) (lf 1071957877524906022) (lf 13503584177088541540398) (lf 13503584177088541540398))) (node (node (lf 10403094675) (lf 1080989262411497483) (lf 10403094675) (lf 10403094675)) (node (lf 12819226791) (lf 9150449853951027707962) (lf 12819226791) (lf 12819226791)) (node (lf 1728595) (lf 828753600028393480) (lf 1728595) (lf 1728595)) (node (lf 2023655) (lf 1071971067906162768) (lf 2023655) (lf 2023655))) (node (node (lf 828746454143238280) (lf 8412634115505134338072) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 34638576050203) (lf 9150539935839179931724) (lf 34638576050203) (lf 34638576050203)) (node (lf 120410684874907) (lf 909828289194442764) (lf 120410684874907) (lf 120410684874907)) (lf 3227927))) (node (node (node (lf 1597575) (lf 774704900767711243) (lf 1597575) (lf 1597575)) (node (lf 2885984291) (lf 9150620974244193681436) (lf 2885984291) (lf 2885984291)) (node (lf 8412670172895966150788) (lf 1103492968507588616) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 4353927054535982596166) (lf 855766398478565398) (lf 4353927054535982596166) (lf 4353927054535982596166))) (node (node (lf 918820095555379332) (lf 1008911876090232843) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 11745468587) (lf 7822284277342989189172) (lf 11745468587) (lf 11745468587)) (node (lf 8707854107422429315212) (lf 1103503966308384816) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 62129454063665) (lf 1071950177185234986) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 29139004465157) (lf 6641530511643681980440) (lf 29139004465157) (lf 29139004465157)) (node (lf 11879686289) (lf 1008908579568877626) (lf 11879686289) (lf 11879686289)) (node (lf 46734814781461) (lf 5534689831825006821388) (lf 46734814781461) (lf 46734814781461)) (lf 2007261)) (node (node (lf 120409073868947) (lf 8486511163792654336024) (lf 120409073868947) (lf 120409073868947)) (node (lf 69823350956091) (lf 1035940072937799756) (lf 69823350956091) (lf 69823350956091)) (node (lf 8265136760400524181660) (lf 8781559983183671934988) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 3326247))) (node (node (node (lf 10000343173) (lf 810742494416699403) (lf 10000343173) (lf 10000343173)) (node (lf 10773132750418740527108) (lf 9150422824656682041388) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 14027382921) (lf 1103464382010146836) (lf 14027382921) (lf 14027382921)) (node (lf 66527500755045) (lf 7453340374375221149722) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1302673) (lf 112158642372619) (lf 1302673) (lf 1302673)) (node (lf 24741830492172) (lf 8265096207105371308084) (lf 24741830492172) (lf 24741830492172)) (node (lf 16040730831) (lf 134703328460868) (lf 16040730831) (lf 16040730831)) (node (lf 1153054011597390000) (lf 909831590682116158) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 117110136316053) (lf 8855211858086892765208) (lf 117110136316053) (lf 117110136316053)) (node (lf 12148170915) (lf 918839885556187200) (lf 12148170915) (lf 12148170915)) (node (lf 16577716423) (lf 6051207673089068548108) (lf 16577716423) (lf 16577716423)) (lf 3187075)) (node (node (lf 121506572230805) (lf 8264916049926136627228) (lf 121506572230805) (lf 121506572230805)) (node (lf 4362584112) (lf 8855473099850629562452) (lf 4362584112) (lf 4362584112)) (node (lf 1843297) (lf 7674584206371291693076) (lf 1843297) (lf 1843297)) (lf 3342661))) (node (node (node (lf 1630343) (lf 918833285130780683) (lf 1630343) (lf 1630343)) (node (lf 125905692565637) (lf 918828890439909420) (lf 125905692565637) (lf 125905692565637)) (node (lf 14698520779) (lf 134700241584150) (lf 14698520779) (lf 14698520779)) (node (lf 130857723052202) (lf 101166076461092) (lf 130857723052202) (lf 130857723052202))) (node (node (lf 5436219409) (lf 1080983764853276683) (lf 5436219409) (lf 5436219409)) (node (lf 3288719399) (lf 8486529193584326639668) (lf 3288719399) (lf 3288719399)) (node (lf 123709085573325) (lf 134706147213416) (lf 123709085573325) (lf 123709085573325)) (node (lf 1859763) (lf 130854232637528) (lf 1859763) (lf 1859763))) (node (node (lf 10671546515) (lf 8264979098121896673304) (lf 10671546515) (lf 10671546515)) (node (lf 1098977826827436180) (lf 9150593972437638709312) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1549304248486494232) (lf 738667310608580620) (lf 1549304248486494232) (lf 1549304248486494232)) (lf 3293453)) (node (node (lf 1564831) (lf 9150422815860589019164) (lf 1564831) (lf 1564831)) (node (lf 13356277955) (lf 1080983765792981082) (lf 13356277955) (lf 13356277955)) (node (lf 15504023779) (lf 7674701299961603538964) (lf 15504023779) (lf 15504023779)) (lf 3178841)))) (node (node (node (node (lf 286731) (lf 864774700399067160) (lf 286731) (lf 286731)) (node (lf 12953264273) (lf 8412697168098940895260) (lf 12953264273) (lf 12953264273)) (node (lf 125907840311491) (lf 1117019159881777254) (lf 125907840311491) (lf 125907840311491)) (node (lf 1099004218327990436) (lf 6494019608349008805910) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 81000834017446539126980612) (lf 1026922976333217803) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 828759099600830600) (lf 9150666019036560490540) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 130305886871693) (lf 134701315325990) (lf 130305886871693) (lf 130305886871693)) (node (lf 16175194343) (lf 792726998811541546) (lf 16175194343) (lf 16175194343))) (node (node (lf 12013723795) (lf 125352782102539) (lf 12013723795) (lf 12013723795)) (node (lf 62126769446957) (lf 8855355991966666555450) (lf 62126769446957) (lf 62126769446957)) (node (lf 1745107) (lf 7010555456314998652936) (lf 1745107) (lf 1745107)) (lf 8121139304)) (node (node (lf 85232590831888008332066826) (lf 918817895323631640) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 32438948806682) (lf 981896877409255500) (lf 32438948806682) (lf 32438948806682)) (node (lf 990912328639266970) (lf 1071957875780075532) (lf 990912328639266970) (lf 990912328639266970)) (lf 3195163))) (node (node (node (lf 873787397950718084) (lf 918820090991050763) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 12013838499) (lf 1116978477951549468) (lf 12013838499) (lf 12013838499)) (node (lf 1468229558381068294) (lf 1103512759717183496) (lf 1468229558381068294) (lf 1468229558381068294)) (node (lf 127008828350631) (lf 82470352125974) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 139275) (lf 1080969472745799744) (lf 139275) (lf 139275)) (node (lf 102816082649251) (lf 8486367063997741006900) (lf 102816082649251) (lf 102816082649251)) (node (lf 5436465223) (lf 134703329247300) (lf 5436465223) (lf 5436465223)) (node (lf 62129386946608) (lf 101166881767472) (lf 62129386946608) (lf 62129386946608))) (node (node (lf 83418980732527781374738436) (lf 8264843990133075312664) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 132503030833297) (lf 1026922978078392378) (lf 132503030833297) (lf 132503030833297)) (node (lf 46734747664404) (lf 6272559594774731063308) (lf 46734747664404) (lf 46734747664404)) (lf 69826908110942)) (node (node (lf 981886983818403986) (lf 8486529178191163850776) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 8523341871) (lf 8412697198885266473044) (lf 8523341871) (lf 8523341871)) (node (lf 69825498701855) (lf 999876090070286348) (lf 69825498701855) (lf 69825498701855)) (lf 3309867))) (node (node (node (lf 11074117765) (lf 918828887084204043) (lf 11074117765) (lf 11074117765)) (node (lf 12148056227) (lf 8043645201829859950636) (lf 12148056227) (lf 12148056227)) (node (lf 114362498449544) (lf 1103478675661520916) (lf 114362498449544) (lf 114362498449544)) (node (lf 1621361844068098150) (lf 936833391868379162) (lf 1621361844068098150) (lf 1621361844068098150))) (node (node (lf 1433735) (lf 1035944471588290644) (lf 1433735) (lf 1433735)) (node (lf 95119232770189) (lf 9150539922645040398388) (lf 95119232770189) (lf 95119232770189)) (node (lf 14966972615) (lf 1103492972668338246) (lf 14966972615) (lf 14966972615)) (node (lf 811091) (lf 104465953521726) (lf 811091) (lf 811091))) (node (node (lf 117110136283269) (lf 7527082313574408159256) (lf 117110136283269) (lf 117110136283269)) (node (lf 837768498751226002) (lf 8486457142587358347328) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 135254830104774) (lf 7453160222693544607756) (lf 135254830104774) (lf 135254830104774)) (lf 3318163)) (node (node (lf 14832345229) (lf 7084360458003596869660) (lf 14832345229) (lf 14832345229)) (node (lf 12953575609) (lf 1080980467258097748) (lf 12953575609) (lf 12953575609)) (node (lf 6510329936) (lf 7674593213570546450452) (lf 6510329936) (lf 6510329936)) (lf 3260743))) (node (node (node (lf 1188959098322862084) (lf 1008905281637974068) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 6912598055) (lf 9150539918246993887276) (lf 6912598055) (lf 6912598055)) (node (lf 981897982156300482) (lf 134700510019610) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 1941733) (lf 909817290588504100) (lf 1941733) (lf 1941733))) (node (node (lf 14026940557) (lf 1026943867054456843) (lf 14026940557) (lf 14026940557)) (node (lf 4228243499) (lf 8855473082258443518004) (lf 4228243499) (lf 4228243499)) (node (lf 132506252353743) (lf 6493884492663606050824) (lf 132506252353743) (lf 132506252353743)) (node (lf 2007269) (lf 936853182003937342) (lf 2007269) (lf 2007269))) (node (node (lf 48929945346069) (lf 9150422813661565763608) (lf 48929945346069) (lf 48929945346069)) (node (lf 64875347197990) (lf 9150611986836148224064) (lf 64875347197990) (lf 64875347197990)) (node (lf 52232909840411) (lf 828755799320117260) (lf 52232909840411) (lf 52232909840411)) (lf 3244303)) (node (node (lf 14966579355) (lf 8265006121918684200988) (lf 14966579355) (lf 14966579355)) (node (lf 13624729795) (lf 9150612004428334268512) (lf 13624729795) (lf 13624729795)) (node (lf 1892579) (lf 8781505944386189901844) (lf 1892579) (lf 1892579)) (lf 3162463)))) (node (node (node (node (lf 548899) (lf 1026904284635267083) (lf 548899) (lf 548899)) (node (lf 864778000343957648) (lf 8486511165991677591580) (lf 864778000343957648) (lf 864778000343957648)) (node (lf 13758931077) (lf 1103472077786349576) (lf 13758931077) (lf 13758931077)) (node (lf 57731273482311) (lf 792716003695263766) (lf 57731273482311) (lf 57731273482311))) (node (node (lf 95118293082253) (lf 1116994970222805003) (lf 95118293082253) (lf 95118293082253)) (node (lf 101166882275464) (lf 7527109350565335220276) (lf 101166882275464) (lf 101166882275464)) (node (lf 121510062301325) (lf 134701583761450) (lf 121510062301325) (lf 121510062301325)) (node (lf 132507192058031) (lf 101166479114282) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 7748434236364146507923) (lf 1117019159478976523) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11216124835161333661712) (lf 8855392020763685584954) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 1794259) (lf 936849886690279432) (lf 1794259) (lf 1794259)) (lf 140754200477940)) (node (node (lf 102815008792731) (lf 8855392002071987912728) (lf 102815008792731) (lf 102815008792731)) (node (lf 102816351084699) (lf 9150593979034708475980) (lf 102816351084699) (lf 102816351084699)) (node (lf 14832853197) (lf 8191210129628363997196) (lf 14832853197) (lf 14832853197)) (lf 3178789))) (node (node (node (lf 2483101701) (lf 1026906483658555403) (lf 2483101701) (lf 2483101701)) (node (lf 15235080355) (lf 8264952087519248678956) (lf 15235080355) (lf 15235080355)) (node (lf 1630403) (lf 1103475376589717516) (lf 1630403) (lf 1630403)) (node (lf 135805189808295) (lf 7010528444612839030810) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 647185) (lf 105562176995392) (lf 647185) (lf 647185)) (node (lf 837765199746654370) (lf 7822338320538517733428) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 6375989323) (lf 16443179096) (lf 6375989323) (lf 6375989323)) (node (lf 132507191877809) (lf 8191210149419573297200) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 117108257235091) (lf 702645113209454616) (lf 117108257235091) (lf 117108257235091)) (node (lf 132504104607889) (lf 9150666026733141884986) (lf 132504104607889) (lf 132504104607889)) (node (lf 1098999269653364932) (lf 7231790286609372577804) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 17249018097)) (node (node (lf 1946370068) (lf 8855473066865280729112) (lf 1946370068) (lf 1946370068)) (node (lf 106115691405471) (lf 8486511196778003169364) (lf 106115691405471) (lf 106115691405471)) (node (lf 15101321435) (lf 7674521155976508391444) (lf 15101321435) (lf 15101321435)) (lf 3244337))) (node (node (node (lf 13221798021) (lf 1026915279751708683) (lf 13221798021) (lf 13221798021)) (node (lf 125906229436579) (lf 9150449846254446313516) (lf 125906229436579) (lf 125906229436579)) (node (lf 1663051) (lf 1103490770289606676) (lf 1663051) (lf 1663051)) (node (lf 15906660555) (lf 828755800930730020) (lf 15906660555) (lf 15906660555))) (node (node (lf 1695919) (lf 1117009263874179079) (lf 1695919) (lf 1695919)) (node (lf 130304007577741) (lf 8855419039062914973748) (lf 130304007577741) (lf 130304007577741)) (node (lf 53331750412365) (lf 134703731245130) (lf 53331750412365) (lf 53331750412365)) (node (lf 2023669) (lf 108863999901766) (lf 2023669) (lf 2023669))) (node (node (lf 7822230218758660702340) (lf 8412526029114077249560) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 29140413874196) (lf 8412697187890150195264) (lf 29140413874196) (lf 29140413874196)) (node (lf 135254830006422) (lf 6493947545257412608012) (lf 135254830006422) (lf 135254830006422)) (lf 3227913)) (node (node (lf 2080595991) (lf 8412526031313100505116) (lf 2080595991) (lf 2080595991)) (node (lf 12953526449) (lf 8486529214475047567450) (lf 12953526449) (lf 12953526449)) (node (lf 141302345490641) (lf 765693307493105684) (lf 141302345490641) (lf 141302345490641)) (lf 3195211))) (node (node (node (lf 1122437) (lf 1035926879402246196) (lf 1122437) (lf 1122437)) (node (lf 15503581351) (lf 981879285223211052) (lf 15503581351) (lf 15503581351)) (node (lf 42336231399437) (lf 134702523777060) (lf 42336231399437) (lf 42336231399437)) (node (lf 16175177933) (lf 855785095410728998) (lf 16175177933) (lf 16175177933))) (node (node (lf 1450129) (lf 1080987063388209163) (lf 1450129) (lf 1450129)) (node (lf 7449600047) (lf 1080962875072053300) (lf 7449600047) (lf 7449600047)) (node (lf 132506252353741) (lf 7010429355525432049672) (lf 132506252353741) (lf 132506252353741)) (node (lf 8523817079) (lf 1071964470836396100) (lf 8523817079) (lf 8523817079))) (node (node (lf 10268893333) (lf 8043645190834743672856) (lf 10268893333) (lf 10268893333)) (node (lf 136902151184565) (lf 1035933475868033088) (lf 136902151184565) (lf 136902151184565)) (node (lf 51683154018330) (lf 765688908372852748) (lf 51683154018330) (lf 51683154018330)) (lf 3178773)) (node (node (lf 10671595673) (lf 864776898818342940) (lf 10671595673) (lf 10671595673)) (node (lf 15235375299) (lf 1035951068054077536) (lf 15235375299) (lf 15235375299)) (node (lf 1859747) (lf 7674755343157132083220) (lf 1859747) (lf 1859747)) (lf 3318163)))) (node (node (node (node (lf 1335429) (lf 1080947480969019403) (lf 1335429) (lf 1335429)) (node (lf 1008911880251703440) (lf 8855464061865049227292) (lf 1008911880251703440) (lf 1008911880251703440)) (node (lf 125908377247941) (lf 134702523547656) (lf 125908377247941) (lf 125908377247941)) (node (lf 65427989127239) (lf 936849887629803542) (lf 65427989127239) (lf 65427989127239))) (node (node (lf 112710479093893) (lf 954868683179196480) (lf 112710479093893) (lf 112710479093893)) (node (lf 10994466657705893576714) (lf 8855274923874838855732) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 8707854109071898132676) (lf 1103490772168654896) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1974385) (lf 8191210146121038413866) (lf 1974385) (lf 1974385))) (node (node (lf 29139004497941) (lf 1117024657037197323) (lf 29139004497941) (lf 29139004497941)) (node (lf 12953460911) (lf 8412724206189379584058) (lf 12953460911) (lf 12953460911)) (node (lf 14698569875) (lf 8191210127429340741640) (lf 14698569875) (lf 14698569875)) (lf 2105589)) (node (node (lf 120409073885339) (lf 8486484142194890063896) (lf 120409073885339) (lf 120409073885339)) (node (lf 102816283967642) (lf 9150611993433217990732) (lf 102816283967642) (lf 102816283967642)) (node (lf 15101304989) (lf 7674755338759085572108) (lf 15101304989) (lf 15101304989)) (lf 3211559))) (node (node (node (lf 4630618117) (lf 1116978478555529244) (lf 4630618117) (lf 4630618117)) (node (lf 1351717) (lf 9150395803058917769260) (lf 1351717) (lf 1351717)) (node (lf 15503777987) (lf 1103492968776024076) (lf 15503777987) (lf 15503777987)) (node (lf 1108012517094375590) (lf 8191120065332397817882) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 647199) (lf 1026932871938015243) (lf 647199) (lf 647199)) (node (lf 24741897609229) (lf 8855355988668131672116) (lf 24741897609229) (lf 24741897609229)) (node (lf 7449862223) (lf 134702925807678) (lf 7449862223) (lf 7449862223)) (node (lf 1153054011731837104) (lf 936845485422542896) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 99516339658901) (lf 7822194189957278826520) (lf 99516339658901) (lf 99516339658901)) (node (lf 3959857203) (lf 8265060184905422045248) (lf 3959857203) (lf 3959857203)) (node (lf 1098999269653250196) (lf 666609716570521612) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 17248952513)) (node (node (lf 10537361557) (lf 1080947481909264408) (lf 10537361557) (lf 10537361557)) (node (lf 864796144299262110) (lf 8486529211176512684116) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 15101321375) (lf 7674539170375017906196) (lf 15101321375) (lf 15101321375)) (lf 3350935))) (node (node (node (lf 581639) (lf 1116987273641295883) (lf 581639) (lf 581639)) (node (lf 12148056197) (lf 8412634126500250615852) (lf 12148056197) (lf 12148056197)) (node (lf 12175256455500754599946) (lf 134700107366420) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16040681643) (lf 792723700276658212) (lf 16040681643) (lf 16040681643))) (node (node (lf 3288473613) (lf 116556688949259) (lf 3288473613) (lf 3288473613)) (node (lf 1062944631225090188) (lf 8486511179185817124916) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 12396716465226540220432) (lf 1103512764549021776) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 2023651) (lf 114361558040656) (lf 2023651) (lf 2023651))) (node (node (lf 2080579607) (lf 810731504266543128) (lf 2080579607) (lf 2080579607)) (node (lf 101716973625493) (lf 981890280339488832) (lf 101716973625493) (lf 101716973625493)) (node (lf 66526426865689) (lf 8191048000041778364428) (lf 66526426865689) (lf 66526426865689)) (lf 3178765)) (node (node (lf 6375596055) (lf 810733703289798684) (lf 6375596055) (lf 6375596055)) (node (lf 1597507) (lf 8855473103149164445786) (lf 1597507) (lf 1597507)) (node (lf 17248821457) (lf 909828289731313684) (lf 17248821457) (lf 17248821457)) (lf 3211601))) (node (node (node (lf 106507) (lf 1116991671687872519) (lf 106507) (lf 106507)) (node (lf 11208532105) (lf 1008900882987483180) (lf 11208532105) (lf 11208532105)) (node (lf 42336164282380) (lf 1103496268921569316) (lf 42336164282380) (lf 42336164282380)) (node (lf 15906480301) (lf 936849888703545382) (lf 15906480301) (lf 15906480301))) (node (node (lf 1543675923) (lf 123153758814219) (lf 1543675923) (lf 1543675923)) (node (lf 16040468655) (lf 8265006138411358617658) (lf 16040468655) (lf 16040468655)) (node (lf 15101206673) (lf 675614717875765256) (lf 15101206673) (lf 15101206673)) (node (lf 1040503) (lf 936859779073704010) (lf 1040503) (lf 1040503))) (node (node (lf 12416393367) (lf 8855301930079440338968) (lf 12416393367) (lf 12416393367)) (node (lf 16711688377) (lf 8265096220299510841420) (lf 16711688377) (lf 16711688377)) (node (lf 121510733373595) (lf 792710506137124876) (lf 121510733373595) (lf 121510733373595)) (lf 3293461)) (node (node (lf 15100797081) (lf 918820094346887196) (lf 15100797081) (lf 15100797081)) (node (lf 11953868503918561476612) (lf 8855473108646722584676) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 57181383442500) (lf 8781587009179482718228) (lf 57181383442500) (lf 57181383442500)) (lf 3342697))))))
set_option maxRecDepth 524288 in
private def p37818 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1bc429e43638de60d8a1b4c6f306d10d8637983608e371bb438d47198dda1c627b1c6f31ec53c2e0328f0aa1130c2c7fb47a98f520a7a843c7010da9421603181e502fe05a23d1c1e500c605dc3d150838bea00ba840c4991e6541fe03181e502fa05a283ec2b91f9d41ee33f849ea0f3171483bc5170b1d41d633982dca0e71c8c1ee47db8f7e1f6a838c4f3093d1e36405878ca0df01fc06f82c1007a022a836c02b084d41ae0f79054a0d3041c017506780ca07940b4506583ca0362831c02d084d41860b28554a0bf10f42aa47ab8f560a8a82ec6ff0da93eae35384e08187030c3528faa8ae315c436a427180ba09c23b8c7710185416e23a8b0ea0b303ec82bc4c301b1415607d9053898a03624f0c3a913c1414626880d8a09f0c7c06c504d86420362825c0f301b11df6401877ca0931a9426f504789fa1b1a822c7c90ea5410e07780aaa08303bc052476d81861f5c3b6503f87ca117a81ec4d30ab140ee3e587d7901a1f5a81cc2f901b11dae02c80c30ed6202c3a9806f000e1e0a81bc32f01b140d607b8218a0670144053503180ca0bec06c502f809e02b227ac4f501b140b6019808ea0571d5c3d6502981c612d43a55027895a01647ed442d80b210b2812c0c30ed6202c3ee84dea04703b4363502189f603623bac77501853ece02c8fb28b6b1cb42da501f80a2029280ec7570fc11d2e02c874a94b31dac0614a4394860eb452c4fab9f560c527d9c0c30ed6202c3a9806e8f073ecc138407380b21e0c039406b80b201aa80dc7570f6d1e0e3a9880b0f06058280cc05900e501ae01b806aa02f016401c806ca02b10f431f50138f0e1e423d7c7f70f5d1f1640487c4a02304147e147d38f7e1f4a7f1cfe301853f161c380c31f8a063279bc0c309c23cdc3b5500f85fe1af2806c05901ba022c036900b8eae1d8a14ec38705394026041829ca00f0e9c1e350058fca1efc3b447678f5e1fdc3b34fe981da0b547f450038a12157c29647738ee6030a7b6c33f06a91ea63d48f6d0621400619f838e9fff0ea41e34ffd8c8e1c3a7fdc343075a0e2a7e7c0eb1f9d1de63bc880d0ea93fe619f838a9fef131c06c4ff589a617123d2c0e90f493fce0638fa69f87018c0f881688f57030c7e187aa9fe3202c3d44fef878a0c523d0c8090f411d5e40487569fdb0cfc1a94feb81aa0f0a7eac7ab1faa0c4a3b0c80d0ec13eb67d683129fd3013c0524fdd810601741148fdd053e1e7c7f3c80d0f553f9602e8fdc9fc71dac405875e9fa303bc24a87cd80a202a23d2c04501491e76022804703a51d3e5e389b70abe302a3a3c79d0f4a1d1c3a787530fa23f423b7c76f01851d2e061876b0ede1d1c3a587530f9a3f467e8806e9fc320243e64fdf8f4a1fdc3e84fdd845209c27edc3e508653f660f383c29faf022c18887611fab20343da4fd3898203623c3c8090f0d1ee63a787b89fa300242164fcf83963e9a7e6c80b0f053f0602d8fc09f5301ac0618fa90ea51e4e40187929f970c0c1e14fbb9f761e727e4c80b0f391e3e406878e8f93202c3e44fc781863f163c78fc3901a1db27e0c1031f7f030c3b7874b0f0e05823d1c10502d11e263c488030f453ef63c18fbb90161d4a7dcc80d0ef13ede223854e9f6b1d3c3d24fb38f4a030c3a787729f6304340d84faf86223eb60618fab8f663ea6405876a9f4f01340524fa581920f0a7d1c6f70e613e8637e8730877b1bdc38743bb877a034c1dd4f9f8de2104c2d085369f3b1bc438c4237846a08dc3754f9b80fa0a5a7ccc6d30ae93e5e04c84a89f2b062c0db4f938dee1cca7c8c50101b13e3e18683c69f1b08c40174f8b8a1215d27c4c6ff0e653e1e378850f0b46050429c4f8580fa114a7c1c73b0dda0dfc38c47178dda1c5a191c337064603627c0c6d91e453dfe18182b68a1b142428683ff00321f0440587449efb19c42cb8467093d3dee377860b0e5214da7bcc22f045a0e7a7bbc5490a82045a7b9c7230b363dca7bac7230b3a3dce10d821903ce0f727b8c35d021205427a8c4af0d4e3d422abc3ef0aad2e8e379837306c12e760bb8b9b820a0542587cb0f173619143258ba497372ea43238ba2961f2e7c5ce864917352c365868b110c962c3a38ec7390e393dbe3ce8f6d90161eca7b5c0c7019617123dec80b0f793da606580d5043100060048005000212bc21581611ecf1f3c7b2c8030f113d8e1a283609ec307a42e24f5f81a200ba118c22f04621baa7aec7050e2d3d6e07881e502fa085a7acc6bd0d8e0bfc7abc4d301b13d562ce84a49ea71b7c37285529ea30024000842b1e72137a7a7c73b0e393d36381871a9e9716b42e74f4981e207940be82188fdf202c3f74f4782ee3d1608281529e8716742544221818a033410e421b8442031c10d4f418dda1c7279fc0d304393cf607b83389e77137479cc7c91e6f202c3ee4f3585fe1a722abc4c908dd15462ab86e10aa13cce2ef85dd0e55175e2eb85d30e553cc637982610c253cbe0f4821704321d042ea872a9e5b110c2a84f2987d23ca2795c4c50b893ca62418269898211ba12bc26904ae00ba793c6fb1e4b15843884f238b4a1caa790c233056d3c7e36d8f1d8cfe3c6e2ce872a9e3318d47854f1789d613fc06c4f15822a06aa789c6fb0e213c462898515005d3c3e38886cd06a53c361a183a507113c2e119830104f1) (ReplayFast.packedGroup 6 0x45fe8bf88e502320204042807f22e615e40dd88d10da6467441d517fa36a470c8bf51b58a2e46d44798119237546f6156839ea377164c48d808100fe06ec41d91bb112246f40cf8f930b52162a8e1c91b0dee19bc48191c18c961c3a8dfc5e90cc546f61d185931236067c1cd86dd0e561d041d488aca377246c0408ffaa373165c2338588a36b246c8da88d1236f156c8d251b58232020403f91b5037620ea8dac91b0dee0504792881a9ef710647bd51b386760d528d8c5ed005d46be0408085235b16b42bb51ab80fa11528d4c081010a45ca8d3c6d3071d469637b8710a3470c0c1df51a18a5a1b2c388519d829a46728cfc6c90bfd46761aa8878a337052c29e502d8bda40b28ccc19f232f145c2c55037863a40da8cac20b03f603628c9c14d06cd464642c918f861e0b128c6c1290375460e04080850b26166c8c1518b855a19928c4c5e90c19461e1568398a30b45f4460518391a246068b988e4a2ff19b4489517d810a01fc8bc517b864a0f728bcc4db08f945de040807f0371140e28180d8a2eb053429c51738a1215e28b8c05d0fa23f847da876f001e09c28b7c0eb01b145b62cb858ea20703e4881516b8ec21f2a75bc1e103be385270cceb703ba38628b4c3e522cf10cc8b2d04500dd458e0f480f920a545867e6875ea2bf00e48aec0e300dd456e2f78662a2b3037c23b803f011d455e02280a6a2ab170428b8588a2a707ac08681a8a2a319fc253514f8b063c528a6c6a10c361a228a5c57d0ba617128a4c113068a06a28a3cf4f0e3a0872815c0e305da08a481551458a2e164c2db8588a287041c0f181bf0351439633790e4a28306a40d681150b1144fe15d82271fa944f60f283d1043d44ee8998fcf0396013416b82d5043643d43788f32a273079c10f5137a0ca3d6a871d0e30d39420e2fb9082a26b18ac31886eaa2670f5c07b8fcf0396013416b82d5014e43d42d086f1224d44c62d1872aa25f0bf419c512d87e60fc4375512b8926449a7e2c08305de3f123d5c08305de0e1c3d54fbb9f7609c2894c00500e1449e1ed872aa24b143c29b510b8396442a857c2d7215d448e0f883c0a243079410b511f8bb2087a88ec03308f2446e0369119a016023288bc75d0fca138288ac17b02a1444e0f98168a22319c4334510f8bd2182a886c3cd0771442e0bb8216a0cb0c943d246bb80c6419235cc6bb0d721caa884c5e50c05441e06e803300d94416178876ea207176410e51018b421caa87fc38705de1e347f890fd00260a8a87ec38703b2063287dc3b701b143e617e81f520a943de0fa8f56a1eb054c0ad810906c143ce34e85ef0cd143c62878f9ea1df0f8421550ed8d220362875c7bf0f4d42260f88063211143a626990c6a1cf0b9c30e86a30d113d5e1858f56a1cb17a433450e38bde18fa870c66d0cd13c0e80c901d09b93c0678184bf1e01437e3c6818ea1bb11e404650db9b36188c6d250d980da435e3a98fcd215543560b0874d9eca1d32869d06700e1434619f838885b30b6439541d181de074424b80a6a19f0d0c1c550cd805209aa865c139049e00ba864c529025d3f5e15c8fd6a18f0c2c34e50c583ea422a809c1612026063a861c6690bd217dc13550c18ea64062815c2bd006640aa85fc385031942f6118826aa17700dc03750b99f6a1d6c80c50b78de61bb41c150b581c64062859c0a721020872858cf33043d42be24c80a8a15b04140b450ab83ae040c0b050a986164142853c67305b5429627986c69fab0b947ea829ea14719c439550a183ae058284fc029021e0d8c1354f81882a19ec7c0860aa13b0c2c1dc509b87460f2284cc385078a0ee2815c29f205601b23d4c0830576089c3d4509781f2086284ac08b0ec6424e3ab806ea1230fb41f586eaa11f013c16c849d015142360ed8800a1170c2c1e050678ea641667e68160a0931cdc7a0503f87aa0eea3c1c0df007a0b043c1502d8bd600ba7ebc1b301491ea617287a88f0701fc7eb450d80ba1e0a285c50b0a1940a60739048a01b0214814474780be1d1a14ec08305393f7607284dc9fb7021481f45b5897e16d27bac4b71fb53dce03f900c9ea3039c7a84f5d8b4a3dd252cc5a31ee520360339058885b12bc216480b80fe40b2404c2ed1fb901be02c806e80e30164038406d80b201b20c6c0810319023e03f808e853f020c14f418f8102063a0c9c081032510be02f842e811701fc045445d810a1172215c05f085510ce02f84328863017c218416180b6058222dc08508b5023603f808c812301fc048480789b611ea151c0830545117e042845e8543020c150419181020642402c6ed1eb9200e0bf90668e9320243a447fb90121fea3f4c8090fd11e6e404879a8ef720243bd4801901629623a2c80b0e891ffe40588008fab202c3ea47bf8f7e201a3fec7bf0ffd1fe63df87f88fdb1efc3f647e58f7e1f923e3c7bf0f8d1fde3fb88048feb1fdc3fe47eb90061fd23e1c8030fd51e6640687c28ea320343cc40198ea200623a6c74d00311d263a480188e8b1d1400c4f9d8e0a3e7238ec6ed0e393d363768f4c9ee3014c7b84f4f8dda3d3a306c6ef0c190d96379836486cf1bcc1b34f1980ca3c6213cc06504f114e6378853882d3018c0b4460b8dde182a309c6ef0c25183e377860e8c231bbc308453f8de214fa29dc6f10a7514de37885368a7b)) (q (ReplayFast.packedGroup 6 0x19c0308452a5fb1c1497b52fba0360c4a97cd2270e0a4bc606880cd00ce018c97885c4a5ef019c031850f0aa94bd637e92f38d061cba978c5170aa94bbe1d48f88a5db0c3414952eb8b321caa974c06700ca4b9e2f3863ea5cb197c3308638a5c707fc06c52e185ce14323a3c74704e14b7e11292dd85ea09c296dc15702a2168c29b509389ba424c3f052d98d3217bc31c521b89161ebe1f4846e8b0704040da818e831b160c0d84005870e0af43d7818d000a004c90d47af8f2a1e4c3d78765053a001c04552d78ade064a90dc2e524354b561e78398a5a714641fb86ea8d8b16142ab46c18d821c84362527ba4f61a22968c42500a61842967c65b0dd54b362f092271e2d0e2e0c4838a940b4b349678931024a2812967c11f0252264a966c95713ae048456452cb8c960ef2964c7410e554b1e3688356a58b1804961c6c90e1d4b060f39216a57f1bdc38645278d9e149c30152bd88ce129a95dc5e70c154ae62f285fea56f17a41538664a56b1c8c390846109494ace1a4813d06cd4ac62d68572a55f19fc05182dca55b102c20e802ea0db007483652ab87520f22954c05101594a9e12c8368a54b10642284fbb9f7601ba951c07d053135be1608d6ea543179436a529f89b6172a94ec3fd0bfd4a6e2d284a4a5330ccc3635297861a0b1294ac6810e614a4e03e9291887a1142947c68f0d7d4a360928354a51704a41aa52898df61c3a943c33d250b047c1aa5283867a0d52940c72905b9417e383905ea4ff166c8da527d8d1a49ee3fb8772a4f3156c8d04dd1a4f205c41b68dd0a4f333dc0b88de8a4ef14242ae81250a5949d6288858ea4e700cc8b4c4b522d149be1a1926ea4e31bcc395526f83160e2a936c5ad0ae949ae019806d2016202a934c55b1e25499e18686aca4cb1cec38c52638e3e498611c823b0dd5497e25a83e524bb10cc81d845ea4b703ec28244b9897249661f286250865495e04284b71001495617981e10edd494e1128246a4a30dd4927c14306d149362e485b2a49703b416680a8a49303dc902524781ee49160f480d8a4870be41659241845a0ada91fc6f90e1d48f66088a9324662df2918c64b0c0948be324870e87e714642a383f30dd547e691783832462079c10b821f077648fc2ec83c1019e0c0c1cf81bf03360d9c8fc825f049e48f4229523f83ce0eec91f80d7078148fe91381e7242e0e7c0df819b06ce421412f824f0aa248f621b802ea44f018c91351758a1e45d291dcf0b052548e6372863ea46f1424296523588ea11cc69b5233861e0f1a918c345077548be0f3922da3ee087a915cd3f02e2349a8fcc28b06ce47e2914c66b0ce211ba913c0670aa1489607c80eb1a79488e25791650861488615d9008a43f15bc22d521b857a486a3d8c7bf0f6148760298156a437022c3b39008a43318d413c50d98066037486c50c98082432290bc30301b148563388664a4271d640365211806a483e072806ca41b14a42b247798a521de4036520b81fe040c69447798ef204ba904c1130361481e88b806ca40b079c06c5203879e48060f380c9078147fe01a806c9f7f016c7df51fd80ae00ba8fdc227057e40228fcc38323ef1c148fac7390e2d47c6172822705760a7a8f6c4bd0c3610ca8c8c6a5062946160f68395234538e61ca8f7e92370224240491785ae244e07680a89207179430048f386fe3d3a472c13f06c5234612c8360915b051c1ba83629077166c395481b8b3614da0adc107035105560ad801d02a90dde1bb917710750dde1bb88f31036245c39c91ec86ef0214040891b06ee46b447248918a6e1b9430543779036245c2cc86ed06ee1cac39d88ad11a2244c03f808311224642460c3fb0a61224640d89170b321bb41bb872b0e7622b448d8081010622440cf881b122e166437683770e561ce447988c1010201fc0418e39055a355243cc30307810dde1bb866f12050dde339837690b3144429b437790b21c8446889131182206c48b808100fe020c16382c5047e0914186830f10f222b41bb836107ba3d8c1a381cb037e3dfc6aa48d18b3247d2460c5991036245c37688c123e2244a460c5991036245c376891b0102020c460872b0e76461445681d3033e22468ec88909183021403f866f0ce2240c460847f07fa460446851859036245c39c88f323ee21640519184a3ef206c48b873b23ae22b271cc599038a38e28fac81b122e47ce37691f09c73206c48b86ed1c7247c639b91d18cda1caa71cc081010a020c8e884670ce2163c2c68e390dca198c18284d30d3947be0778504a3db1c1440d8717122d47ae39b872aa3d301fc04191e7848a0b1a8f2c6d10c05478e33a86c6a3c303bc054517f867a0d4a40dd17f103623448da917f103623448c088e512360204042859b235a23ca8efc5ad0b9946062ca85110a71206e48d86f70e22206c4608081010a156c479918108ce451240dc81b1206021403f91dd87fa11fa8edc5110a7947661d3838ca3af01fc041918ea3ab067c0e951d38e7e0ccc35f51d1918245f4489481b903623cc8bf891b0dee1c442ad88d1239f10648e6c50f0a75460e2ad8710903745fc8c191cd11a245dc41d8f13040e157c40d51cd883214fa8e5c26106d147262af8710a38f1d042f051c581ee17840f48f58a3871cf439551bb8b521cba8dac50f0a71467633d8415221d) (q (ReplayFast.packedGroup 6 0x1b1aa1fc1290da71b4c297543d82524682a1dc6e9073550e6225804b08a550de12e82daa76b0fa49da54358b5a0ea47c9543383c6079c1ce5431873207b40d5542f87820e62a16c0a105b950ae040807f231950a646f91a911d9509e3d18550a84b16b47c95423826e00baa10c0d5078141a629b853907d241a2a0fc23f0c09466e2d08421233550760838150a8370c0c0f683bea83304647b65417805600840ab5415867a0d5aa09c6f72391504626a86aea81f1bb439c872aa81b1464017540b861a0f2aa04c11906a9501e37f940587521cc2a01c64b251150060fb80d8a7ff062c80053f182523db21fbc3f727e14ff628d802ea7f719241de53f98df248ba9fbd3c314594fd61d18730a7e7105495d53f187d2182a9f7c64b0d554fb6995870ea7d710549d853e9874606241cd53e7825206f29f2c5e50c8a17fa9f1c5090a5d421e19e9086a7c31c142a753df9e160a429eec7030c714f6e38286ea926f04a40928936a7b305a42ac53d7805e0d349eac51b0dd524a6094812512514f4e2d692eea563142495853d181ce40928f5c6ed23d54f3e0909002a4db142493653cd86560b829e5c0d3043d4f261d38b2ca78f0c9417053c580ae12a29e1c1292505184621182670c214f0620b84a8a77f28ac0948bcca77b1a0c7d053bb83c603629dcc32d26f94ede0948358a76b097430853b3874e0f229d8c25d0c254ebe12e860ca75b10f431e53ab825214c29d4c10702b14e9e0f1821ca74b14b4369c6d306a94e862ad855d12b9424e0729092800b0ba400250cb84be432a7e2c1d91f891eae0ec87aaa13f041484f539980824e629b4c647247d4d0e37e9342a323039c8c8525580ba4952926c4b12499488e0729222a29707bc8a5514d897a4532814c4b320514d363399368a27b03dc89e534782024d3296bc03d268d4af60ed92d6a4a7165c95e5249806e494a86ec0e121b93ade17e92489c333adc70c50478e7a411a852c67721494476070911c853b0bbc14e45b583c216d27bac05f1ee921c62cc887088b712b422d537383de4dca9aec1ef26b94d6693f9358a633169498c52b78ce64ada9cfc645120548661849218a33316648cc510383d2440a9bbc6752311472e1b991caa15f03bc857480b81ba202a8dfc3450731453e33791be831b07bc0c64f2183de453a0e8c04d03a1219e1808f2088fb19b423e866f120e219c339885b048a4dda9cdc04f04d54dde03f8083058e216a8f4c28d0d8122fe312874690e3067c2c6486d833e21ae2c586e9073d214604080832001204e2698577860a036223ec86708fa15dc435917d10da0834433886b08fa15dc337807f010a11fc8be886d10a2084c339847102aa085405588bf140a0ff4418811f10252146042807f10d611fc1fd917d10da19cc3948081010614fc40d81e91f9e14449bb8d5b0cb235522bbc67323d216a44358081010a01fc8eb887122fa11fc2bb886d07f60ff4429939b10a147a6339866f00fe020c42591e7115111f6433886b08fa45f4436447d90ce21ac3948721010a01fc2f084d508f922fe042807f010634bc32c8d3a90e319cc337885690db01fc04186730cde21548f388ee90d719bc4358671117d21ae8f486730ce2213a433d39f010a01fc23e866d10fa19c443384db10e2135443587290e4216dc2f0486b90da4e8443891a910d61ca43908081010a15e42bb85070b524e8e40d938b0bc21e8c79653a18cda21f48be939f8ce2219a9cec7031f054e6e288881aa73314a409853978dce18fa9cac5e90cde1832914d2290cc94e4e0718746a7230d141cd516787c210ba3a3d1670e8d4e3e0fa85c4a71b014c0ac538b8b3614e29c4cbc907fa2e927b9c0331ee5063608a818c9eaf01840748f56a2af03a48ab53878a22162a9c2c1ef02b54e0e3759091270317cc017537f8ab61c329bec73f0d85116e1f1847308b54dee1cf83c2a6f304542c381b0a6ef06fc78a510b83ca03ac8855375808617f42005373899616142e24fc3821a3f0a9b8c6710bea1194331536f8b3e4cc639e9330a6db1c1c31c536b845609e29b4c2ad05b53cde17480e70d4e3cda9b3c2192592085a9b2c33d0da94b7631292dca6c71d8c3cd8248a6c30704053535f823249fa9aec58503554d6e36d86d70ab14d6603180670aa2034406691810b8948e691c8554a6af03fc0b0535583be05823c1c2c105ce1e0c9aa83c50ec61e6c929835107054d56160808aa6a70c3c1e553518b2e12929a7c5a323694d3601d81b5025d4d2e033806526931c1c31f53478582023a8fcc3cf23f11fe62d887f90f154d163ba87f90b614d0e3418626a683019c03186e50dbe156299fc68307523e822d9c78b0ff216ca99ec6e90dc6156299dc5a9244d4ce6114850ca66f09141ac53358c3a4b7a7f2c2ed1fc94cce3a887b4a66319e4395532f80ca0184976532d8046006c37986f102ad4cae3668354a6531f3c7f08f650ede00340b053278bce1832992c6e50dbe1552320c73f0e5518f632086df0c794c8e2d091b4a6430044219531f8d720a5a98ec6f70e5d4c6e2338662a63319fc05184a8a62f0894970531587ca116a7e0c1d71f814c4e284852aa62309143025167802e001c8b3530f88e2109a986c6750c154c2e01c806d26131004983c7990ea94c163a993038f9210aa8b5d16b01194c060928530a5ff) (ReplayFast.packedGroup 6 0xe6a6b3cd671d1e35fc15f8e5e9acf359c15d82c11aed359e6b382bd1cb157862d49196abbf04fc10f52e9833a4ba2aeec2f905fe1992aedc2f9056d576602b860aabaf2f449898be8a1bb00fc86e55d5868a0d8aae9c1eb021a05a2a89c3452a2557461f4802eab9f17a433a86650cd21a44a4a846eab9b0cb417055cb8ab6258a1fac3f508dd57269789226ab8f1b9c36f932511ca0d8c2a781f3027205a2ae2c3a51675570e2f48675229e19a411695aeab83118c24f55bf8a36045aadec1990b1556ee01b9222ab2f565c6f455a587525692adcc2fb0c7556de1f395aaab6b19d4ad7914eab67032406383be9ccb3ab473282bb1d2956c630686e706c156be3348693056d56b609c802eab570d1c1a4802eab53145cac455a783d25352ad2c3ad160d568e0b485509daf111476b48dd91ba248c2ad88fcab43168c788802f027614e28e1c59f2385567e39a8fa117c216b45fa559d81464a6aacdc13f06d1565eacb8e26ab330e944b8559782da3472acac3ad15f9564e1d38388ab232d742d68b66ab1f167ca07558d8212042c375558b8196035410f5401840650028a8c5a522a156262cc8588ab0f17a49d7c673275d1b2e36591eb0b3211ba9dac10f0aa91eae11487aaa5d3147c2c5486b875a2a52308c5e90ce60ab4332861125d2067c2cc886b218a0e72974d3b50ce60ab4051825d05bd3e0604b82dc8c2317a433982ad0cca19a426686ef2b023e043718611033e1664435839d0c8243dc97490e88c234ed437782ad0bd219cc3348665099a56047c086e30c224abc232953d29ae4ba479a53b5855a17a433986690cca13349da846ea1f70ed487d55858ce6560e2cf92c89f030e7c1cc8197033e0ed406c802708de3e041e992aeab03025c19582dcaaff006c013806100ce109c228557d86fe1c72abdc4cf08a555e6243872aaaef1c1c31d5575886e114aab9c5552226153aab8c6470c962bbaab7c19f0b1d140e0fd81bf10f113be2778502aadb13f4229556b8df61c32ab4c2fd0781559eaa78360a33316dc8cc5565951e091457a5563847e180aab0c7d70fbd47d638191f489f30ea491944e789f2139c06c555f8b4614e2aaec561132553f6a0491b4a7031c1c37585f18be24e02838c677082641c22f9c5f329f9556e0cf839aaab306247cc5557a36e2b12a3fc73f28fd55460cf9551233155562d1952b848a54aaaa9c5a90b9954ae1ac835302321b44a95853caaa3170c43c509ba1360e62aa7c24f04be00baaa6c5f1087218faaa5d4691521552621e844aaa8f1bfca5d553d8e7e54f2aa2c36f078e09b49765543a00a1372aa0c07d08a154fe19a85010d8154f633b8f22aa77082406c5539848a4e7aa5bc05321991b2e2d294b68aeb1b2c2ba5537a8d22b6aa9ac4db0ba154ce2ae8125274954c60928358aa5f1c14a96c3810e3554ae1fd8602a6574cac399552986720a4aa68c41329a113d627284f4a0a3019c8285527848a0d4aa92c125266d49d62d1819f24e9548e4bb9521824a4a0aa8fc5530aaa133c2e2551d809a055aa8dd25b08a554662af8f12aa2f03e410f80d50a09545628c843707f1544e1ba88e4aa230984307550f9f721f2aa86c5ad03123e2aa85c05103a55426956860a90f30e7c43c839aaa0f0c3c35555058d061aaaa81c2f9073154062f394f6a02b1c1c80a54ff887a114aa7ec2750c7d53ee31f94f984fe1142a46c55f291953de21e936ca9eb19d499354f38d0253c62d4931ca9df19d430954ed83a603ac05454eb80960a4aa74c7110d9614aaa73c2630c25539637f8730a9c72ef42b0899aa9c30cf437d836ea9bf535c1cc4f9781f23e5aa6ec1e70735536e20c94cea9b30e6ca6bc34b069a00baa6ac1d301d6087aa69c6ef069617b437554d18b46050429f54cf8b4644929f9c67b27e5531ea638356a99b09fc31e54cb8da20d4a891c39b073e0c0c89154c98d021aaaa63c23f0c1d5316341830f0d59530e2f3860ea9830b041ac54bf8b5a4bd2a5ec67b0c1552ee2d68732a97304648da54b78cee47aaa5ac707270552ce141863ca96351a453a54af97b630245f793d316dd10862d08420a95b2bb4556943515b9108604f8421095152ae37886770b421902a54c6e70731529e287949aa94b17b4128860ca94717b412a860ca9431c1c375549f8dea1c42a4ec23f289e0f1aa4dd283023214e2a4cc5950a22015ca4bc0530a79525633a83f6a77319e49dc4f978b4a3e5aa49c1c905bd52463fb87d0a3cb47941a9548f89e64c62a46c1252341522e07580a4a91304844af54878dae1b6431c54738b3a51caa42c6e30dce18e2a41c3fd0da5520619a86c6a363156c56f44238c26183421191b0a8ef1354a3b547f86660f72a3dc73f28f5403e80786c68b0f161c375547d81a6085aa3dc333214951e619a80d8a8ef0f2c18686c6a8eb09149db547389ee1782826c335209951c6383843d0a9d51be28b854ea8db0914884505d867a4172a35c681280d51a6122917e90db166443654678e6e2012a32d27917e1518e39b86bca8c31c6414086bea8bf13f435e545d8b32067c39586db0b15516e2e48530a8b302241635457811211faa2ac04f014d514e19e944ca8a30ca416d544f861a0b6a93cc12924f1513611f8352a8970a64a24d15705c1511e28f81a70b15511604382e0a8871bdc7fe544189aa)))) (q (q (ReplayFast.packedGroup 6 0x4db422893250dca1b9c0b194b4acd356ac017813506c54eb67938a5d09fa1b0413d93acacc72134199837328fe079c347953f0d8213b406c83072cbf18f42238296a7074e0c5258ba306660dcca3f83450522079c13b83c2a7071c1c9c196632cbd599e21e8638accb1a04a038a66acc7143cb29843d2ae604f48e65383acc61b9437386df2706597eb2f8a5aa7071bcc426841b25664e0ab31d65f14b61c1c20d884d081256ac533946b0c7218ec22186c105020d82b30c59b09fa1cf42f0565f9e2659762ad855f14ba24f427e965b80fa53fab2cc84d04c2179c307841d08161064ad58a5b06c20de4a8c893cacaf058c2aa565589fa1152b29c1470a750fb633a8261294a3cc4306836507da015409a802eaca30dbc1b881dd02c1593e2cc91eaac9b132c23749ef8dd21b8c2a9494193de25042ad893e943329bc53e855d129127be2b0855f14d51fc62d8818f0f1e1fc24e3c3ad163d1cee4f7873b11e6286a39dc9c7142e1cecb2693fb1431593633a94431429271e39d964d13de593c33c83330cea271c50a965328fe0a640f380f100fa0862b27c9ef0e7628649ce8a1b0cde4b2c50a564d93de08fcb268a152c9e285c9ce8a1b0dee59448e08a18aca3593c50b872110de19e419989c72ca659441ee565386e651a44ea56518666079cb2886c12c0e1a5406c80f108a618d414b564faca6593c7a78a1aaca70dfca218a1aaca3079c27680f901b208641838f9aac9f191c48155e38bde18ea95dcf110a6d499614d90d09ccf0c949a64a0388da162239dc73b13dd0ebe0f083af2c891cee39d89c714064aec50c8e6714360ef49fd864b142e4c9c50a4e67a73a0dfc9328a170dc61b7c5d1860d13aa285412286451ccd4aee5019189142a0ccc39f873b0d7e4aec4798a1b0c8e1a3c50b52bb938e0ef450d837f2c8e0a643d295e2940708fc5018a1711e6286c9b492bb1429593611f92bb84c245fc4ea4a0390de4e7450d83bd234a4a3c50c864b142a4aec20c840b04a2098c501802f0abe24bc0b1843d0e0e592e28d8554a51f1cfc199928eac930e740f1960c8e770c94b248a150e76286c1de93690c96285c50c873f251d1cee437939d06fe1cec50b83dd0746079c9de8a190d8e1afc185960cac9309748c45647a73a0dfc9ef564581ce12c47d7564380ae57428f7c48923dd590603194d9021a00ba9c9c2e7272558fe3388f22ac7b078c07c8fd2a1fb073c3954fd7a1fa3f5c14e563b838a06aab1cc0e70626137cb1bc7e50f7558d62399374ac67077c9ab5631897643bab17c4af21dd04c63c28fb9026158b607a806103ea414ab15c4b507ca10aa88dc477223508ee15b823b0cc558a6086935cac4f122482180a7009e4d32b0ec1e502fe08623bcc0350ef1556e1ea872aa70f0f8429483fea68303bc2608489014e0084237533b8bd2199297cc4db0b9d23e62ca938691eb03748b444018f8a100246ec23f052920fe2f7918a84431c1441f822110de23e447a85610ab620fc46e889f1f0e203a46ec86f11f223d42b092270b524bbc46e8f87104923d641f88f51bc7248c91388fd8b524bba47cc83f293e23d499d92f925de248a47ac705116523c611f829291b3162c1c5c3430715230e22b8662914b247426d88c2912b1064986483f8e0a20fc44a8881067a50249ac4895907e1c1c44a80d1019a489c2e285950dc2526a44ac0d1019a21dc91385c510b210649b48872907f1c1437a886f107e22048c18868907f21bc41f88950dea018c0308023003623641028159114a061a46cd1831021229637a918306fa204244ac86f107e1bd4792483f81a2033491385c50e0a1b8c43780c511b2229441f8823024a157444a8de323f2556c10c483f8e0a0cf4102928b107d2296011801b02b208140ab48959eda2252437d2f911f221bc47a934127f223c2437c06700ca018447e8453114a13cc149945310de09841af93592afd23f60328061052e229619988a5244e16a497788fca6834be447c934b268216a4b0e5625867a0dc2b11c343074a0dbab10c6790e7e0cb435f561fa3160ab4a54518b8ce6462ab0ec06700ca18f4340931d11f946461759190a29713148a54e958cda3a528a8c0a322a155be2cc956ea0e3168483855e58cea539a9d8c67d27613d5e0fa8f56a5af037c96b52538ce2494aa51c5932bc94ba62cc92e8a65319f4a5148598b2a21623c1c0dd0f0542ce07790b29ba305b46e844a380b64ca2250c4a30e5212827e0c0811f81586e0248f8ca98353041e556198652096414c561786560c6c06c561584ba4c9ab09c2770c75584630594a52559583e1a48362ac1b03e47fb560b85fe491a68ccde31a3205b471053cd812e4f32b04c4b70ade4c52b03c3210d2e1b02b02c6e10dc6045ab01c3210d261b02af4d4d7005e04cc0cd851b2bd1580607480a8abff17ac208860a800b037c00255898b325622afec675084a539aafdc6330dd557e60fa83beab1356242c7915503de0362afbc1e7234557d606493caabe7078c0d855f180aa055aae2d5c516f957be0bf8550abdb00bc0cd94d8abd714641fc55e982c6045a5bfc56116fd579e3498664abcb16dc8cb55e39cce363415f8e96a7ab0aec1e34e958d1e1992747c70727a93a3643395769caf19d43064d6f9d1a35bc72b4d8b9d2a3ab415e8d8a9cbf17149b98e5983ea) (q (ReplayFast.packedGroup 6 0x1bc4b6596cd8c92192c5df56cb8dde1bc4b64cbc10c8e2f1ab63c6d70db605940f48552a9031c7c3929480ad8310f403e936d28f21c9c36b871f0e4a1b6cb60855302ca03649668bf329031404a4056c1887a4db4a3c871f0e4a07a48b1924701b21b1c1088bf2ad7b01f4a3c86d70db6153c8b18452ac4b1bbc379855b02522b729b6c6d70db610ec2a784c508a53e46a3c86ef0dda1bc43798f9117862bac094940114413e46a3c86d70db63e449b69625087a154c0f486ed01b25004a9f96c6ac4b4db421d843d28f205942a496cb01b254fcb62536d80fa51e436c86d70dda1b6c2a78453098a50049b696252d8d3e46a3c96bd1f2151e636b86db00c6019c2aa4f918dae1c7c39286db2d821344b64855302ca5b2cb628f9128f21b1ab65c6d70db6154c0b296cb0c8a036407c871f0dda1c9406c940101ee1b1c51556cb8dda500451356c9ad82134438f86ed0e4a07a4b06924728021b1cb63d6bf2d8b1bb437886f32d8619145e6812915e95b0e37686f10de62f240948af0ad8301f436b86db0a9e114c26286db0dae589434e56bf944e191451556bd80fa1b6436b86db269610f4a7f91630a9d4716393871f0e4a4712b5dd60b0d79471627e91c5208d3d6636b871f0e4a1b6c065843b09da3d642a756b98a021b1ab5bc6ed0de65ad64dc812515e15ace07780e908a54e1e02093868187039c06156b18dfe0eb439856af8ce65ab62f786649c473a14711836d1d9d513e1d28f0d078e0a6ca2756ab874a0f1a898c6f122615aa69c28588ad4f091496256a5848a3fb2b51c0f104315a862d0841f0a6d582e269960a90e3119c438569f85220a4c03e83829cb307bc72c569d8a2e0fd2b4dc5970b11091e07182e5044e00dc15d83112666091ab4cc0e30d4e563ab4bd01b00d55a563258a1cad271bc42ca872aad2316b498e568f8b26167c0d552bb8b464aeab00c0452c015a3602791e0ad1749fc2cd968980aa14dab43c3ad06860e222c3c587073d585633e96149d2b17bc74a56858cf6184ab41c489009a4782b40c1070216162ab3fc5a30a7959f6347915aacf70c14b0656799d8a188c73b5677a77a27027efcfdf22cd390604180811c8159d638385f32a9a00bab39cb77075a2c0a45fc4bd117d4c2601c83e308ee4c24b38c0dd00dd59be2d685750e5d59b62d0853ea6c700f4160936325ad59ae019808aaccb498415b514183da0e548a0566389961ebab2ec56d0355596615e82e50621406e80d8310a22b041488a565787ca12d42194a45947a3db45225651810602046aa40c385d6030aafecd351a4e57961b68d2c9f5f020c17282bb1f5d563e1728314a9ab1f1c3b454c78ce6563aa5ac0f1293f079410f4f2b83e63caaa48c1e529a92e6e0238b9aa847011c0ab53b581e2087a9c1cbeb177e156c600533b8c3a4b7c3d387fd0c9945c68b8843300224bee00b850ca5c7524434450638cea474a792c66f2675299e33c82da8e9b0dc4b28805b0e99298e1be947e94c3119c8b64a5fa1f646fc81c83dc94bb162c2c784cb07d243eca6c4a5b828e0da24e1c66d23a524f607192fb00dd2136184936a8d2b015c831826a87db4e0c532884d07da1b7c3838a610c8e192452f8a630cea4c3420c8a5b0d2a156c2af8a5d127a1cf427e904700fa403c35e833508a613449714695a7062994a4f83eda70629941f68a31109a1a54531864b0c92297c53086ef0bce10f42f9833d13860464ac692ad298d270e5338729138646d452d49c3a706299434a8a630c92298421e864b14be179c31f89c329f2183a4e1ca670e524e0c532869514c61924530843d0c96297c2f383ed14620cf42f986ef109a1074956851b0dd6044ca76928b1385299e9c18a650d2a298c3248a61087a192c52f85e70dde2134b0888c18a364ed43754695a7062994426869514c2191c37c8a5f14ce10ec79294b514ba23048e7918314b523067928a67086e4e0c532869514c2191c52f8675294a21344608a5b2bfa508a460c84d2706299434a8a610c8e297c533843b1e4a52d452e855b118152d603e8675294a1cf427e90472caa403c19a92ad01b2146c0b185bf0aa523067928a67086e4e0c532869514c2191c52f8675294a0fb4518884d118257940178133287a270a460c11911813c969c18a650d2a298437c86471e4a297a8d0c4ad09bd3c9649e8f2514b64e0c8e48a649e4b4e0c532850f0832206c7928a5c94cf4e0c532869514c2191c52f8675294a0fb442691a1127a299c52d850f083257f42aa853b020a4b6a533d38314ca157c53351a180fa1144956851b2cad299e1f68a31024a4e0c8d08a648d2b213421e94b50dca299c34a86972c4b153c2aa81f301b21404a78c07b08a5299e9c18a6514ce1bdc21e94b50dca0fb4518863d04da09dca78855902ba5892a78d53f109a53c406c81f3264953c627686c10506114aa5ac43d2706299431c868114ce1bdca5a8a5b2cba1c42a5ac50f29e2153a9d6c05704d54e0e38c837f14963cc69558a668e331c1438d43ed87da29941bd871914be3cc439b8a630c8a3d345304f3187da29941bd8f408e330dec13083610dc61b9c38c87210c190fb6426938314c2191c3248a5f14c6098433a8f310c1a10643738a5b1e26157c49e837907d94e0eb2c8a5f0c96298c9c196631496097cb3286f3109a4eb449e807d087a) (ReplayFast.packedGroup 6 0x1c7c39286c6a47f191c4db51c5aae22b9c3248ae8a08b0ff45604c6b879e43125dbc0e501c6328a4e3d0310c75265624590328bff0f9c21342438f921f9a095d2e30861046e08d812b18d614a412181250bfe0ef408d812b18d614a412181250bfe1bbc4da89c726d226ea46bc0710e8b4114b1545ff8dda1bbc4d989c7257226e2121c6ef0dda1bcc1218aeb138e4ae457842438de61bbc2af96ef12ad046e09586ed0de21bcc08d8acf077a2b4208dcc6b02561bb4378811b132a266208dc11b025605bc0b985611972046c2e38c6b02561b746338c2d296a0f3c66195d307365b5208dd47902361bc463586ed1776271c5db86ef26d22ed208dcc6b02561bb4378811b2512266208dcc6b02561bb437889c702362f2c91f8bd082475b7c105955c823731ac4e391c52de2048c08d812b0dde1bb437888db17862f342b18bc911ae1f9c2ff874504864e7a2ffc5e50bfe17941f09342ade304ac1de4995938e48fc4ca555d8e4e1c7caae80d8addf1bcc376895d138e4da44ac4c6b98d60df4b7556ed85ce09c2b75c12b19715ba68228070ad8f171c2824f3b895e3cecb1556b38916109a850c45108a65acc7acc495206531ae03e8f5902d6046436b86db21425b1cb7496eb0aaa05fcb768cb1183e00d403887530eaa1f247dc962b19665bbc61d934718d65bc4b1456ef899603ac8f796ef08995bb603e812b2dda00d461656ed8db61b5cb75855502fe01f4b768c1ea2d70384b15847522d55bc639396f0addb04ac7ac807d21425bac294816b00e21d4c3e496ecadeb1bbc37686f315d604a451056f384f20a3ab77c7530f9258ac08c821d2dde32cc39386ef0de20fa43d784270b0a542ab77c7272dde122cb78d37303a55bbe3e4962b19655bb6665936d08a6334c07c85052c56120c66b56ebadd251e403e816b0256133c2a496eb0a5230b401a80710ea61d6c7e687b91996319c22196ed19ba330c8628eb719ce32a41e49190add75bac01a816b2dd601c43ac87c30ace1bec095870eaddb07749ab56eb80fa04ac61656e982561b5c36d855302fe32e2b73c0f705c15b160729016a14301f4b6285d908aa5b142ec81ff040e171c03e816b02561bbc37896e7185a337401a80710ea63f342db854918ce03fc9ab90a1017e31bc84981ab08e241b2b73c07d2d8a5b962ec8452ad8b1c9c36b871f0db61784b6284430a9d5b1609596c50a52332ab62c5c700fa05ac09585650f861d646658c2d008201c2af3c6d90e4a579ab5bc6d70db6154aa40ca1b02522eea7acc12b290205ac03e8c2d006a01c43a98fcd2d6e3d640ea81e526ae319ab5bc71f0e4a0c8435f83090616323c14b8cc306da05fc6334f918dfe0eb4399412ba8f21bbc37686f30256271c50e96c52dae3e44b5b56d78dde1bb437896c2ad8b5b1438f87252dad5b5637686f117a20eb458c56c5a8f2271c50e96c52daa52047ac96df8dae1b6c0f481e50aa53d66a3c8f5901b15b16a3c87270e3e4714b62919503f655762de92cc943b1bbcaae855f2dbe471450e96e3935e5b8632489b0adbf157c2ad96d90c8e2692aaec6ef0de25b2c8e296dd0c8e55745da56dd976e15844ca4f919f222bac3228af4adb7257412289b2adb3156c2af89a6adab1bbc37686f12d861bb43798f9127422b8ab62c6ef0dda1bc43798a05143a5b1449a96cf941604944ee4a1dad96192c3238a1c9353156c2af89a8ad872f0c5e695458c8a2f227c8c6ef0dda5adc09289bd0c8a26ca50ec55f136d271ea3c86ef0db21b5c37886db087a18e431f85550a9e0c240f984d302d2007401580d900f6114c22884f5084d04ae36c86d71f2204ac21e82770c7d04ae7c8807d0dda1bcc09589c72d862bc4513820516ea303c19e86ff075245fc11f9544938f51e437786ed0de21bcc4e396cb0ab65b3c9c18ae70252081c50e56cfad961bcc325957117e604a41038a24938f01f438f86f10e4a1bcc8e283210d7e0c24149823f138e45fc56549c78ab645fc56f412b9f2201f4b639479138e04acb6780c900fa1c7c39281b32d8a471419086bf06120a5c1be821cad9f1c0403e8f910256179437686f10de65b3c50596d513b95b3e03e8f910256191438f86ed0e4a1bccb678af52daf0c84b69c6930d7d5b3e03e82050e023e4409586450bca5b5cb698c190c3a5b3c61756d382d600d403887590f86159c29296d2adaf1c7c37686f10e4a0c2417d86bf179a5b562929364ada70cf4380807d1f224a8409556cf8dda1bcc17f8c21a8a65a7a095c6ef0dda1bc43798bc315d604a40958a2118421bb43778c090d061bf4b678730ada305740c356cf8dde1bb41d49625840a2dba610c16b0dde1b7438f86ed0e4a301432883210ffa1afc3ae8305061601c41cc8c0918420eb459649c780fa1b5c36d86470c925b3c2ad96250a9e114c2d485d90dde1b7438f872517da0c8435f830506160e645f889c71f115b3e37786dd0e3e1bc439286f32d962b2419086bf060a0c2c184839905262c54b5ec23f1fd95896a3c86ef0dba1c7c39285290ab65894b5e8bed201e0c8422186bf060a0c2c65e83992d83271c5f856bda8f21bbc8e28207143d589637786f32c4a04a48e28ae89f2301f49b68f912d7a10f403e96c726da51e437780d904225204b65855b2d9e2fb432396c0ad9f1bbc37686f10c92192c9c156cb8dde))) (q (ReplayFast.packedGroup 6 0x133469d84d11a720f942698d4105da34bc1798d35018203f41c283951a524af43c88fe12ef91efe0b597611a6516be30e82f504e21e9c3f287bf0b5d10b630a8635085a34e2bc7c4b305ee1dba825c2ff20953fde17f8ff68947128c215578d81ca5ddab93d72709b95e2e04180851a5e197c69d520ba41634b40f281e71a4e5d1e1b68d34add30bd47dd520badd25d1c905578981c65dde6848ce8a417482c0f28d26a41707a46a097771f9a078c9059354aeef1d4cbbb96e89edf0bac7b75777a16a58b2bb7c78b0fa610c2bb6c7eb0f9d5d1e0f2922aadd33f7c674562d9a624b861408d329edf1a8c18a400780ce036490b830705fa34bc6968d31010608a47b780e3000e4b822d7c2f50956133c26184c90d1a350469e8d3b01ca1dac2d784e0abfb186cb748430a66703dc35d51a1895a0f8c22e50a985065dbc6984d099a123f7e1428d329a13342469f4f3781ce1a9c8d04d09aeee34b407880611a1234f42638f37215234ba79bcd2d1a863cdc69c86232f1234dc7ef8fe49e6f34242238d3c9a135e24bbb8d2d1a8603c40308f371a721344ba38d2f1a12036435d81e72bf93426bbb8d2d1a860bfc69880e70d4e5db411482ed1a6e34ac6848043057658b49998248aeef5ddcbc4cd3f1a8611242228d3d1e6e34e2bbbcd431a5a3514bbb976d2f115dde6a186a32eed5e266958d09267558d61f19634ae8f1344078806121534b041828d350d765d9a7b7c6230c3a34e48548d448d0f1a9407382e3060e0c0c6968d2f0d0e34ac7f28f6f2c594f4635293d0ad2f351425e843d1a71426661884af096234e4ba38d40a0130b9415d96972132402278cc7c91e323c2c69c97878c2a10c27e5c39503ea3f2a886d10d1a655e16699827d1a555e0e30e8d428fa35db46954789802a005c0b0878904e1004e3e787d11eca3ed40b0801304e1412e030904aaf03020c177876eaeff05fc69951fda12247f2bbec4332ef7188c6a1577981e248946749775806e5dce072806e9e6f03c403084af00be5dd400883e51a765de4bb984cd2ef6188c696830901b207540f481e71a8234d42e48f372eed5dee2578430aeeb5dd4bbccd4507565ddabbac4af08565dce0788061095e1f447f08fb50fc25de4bba8d312ee63eaabbccfe10fc212bc2698d410b923eacbbbcd312eeb0a346994fab81ce3eaabb9c5c91a8207a406c82e3060a0c246978d2d04525dc63118270aedf0eac6a1562d85760c4a99cc4bd08611ec6178829f0f621a2296ec08326711a1e343976e8f43189425e8fe10f4210cc7f7c01725b91a1e07382f5117d001e059861d1fca1e9c3df83a30d46187417390e70d0e12cc25f8d3d1a8207d4bb88007045234bc181962d19d201bc3ad87b91fde0f02bb8c6a30c3a0b9c13887a70ffa3e4c32757218d461874173927b001e09c43d387bf0d1149ee173805d24f53eee30e8fbb2e415dbe674976d851634cabb5cd272ed315246a04fbb8006003c7dd476b810a12b43b5576786da349a875d0eb04e14536bb18d3287575d9c8c8861b05d612bc1d584330fa21fdc8a643ab8d4a0bac073861b095e017c00884310fa23f843fa87f70fc21dbc327868d09c20eac2d78f92aecf186c25787b71fc210c2addd5bb2ecb09f469955bb9a86186cadd8d2aaec742140bf810d1a52076469a9761879e48048fc575fa5ba34e2ba2c6a52e895d7631283e1097a10ca497c92b125e156c49a575b882e5d6603b8454aeaf014c0a957558a1e154aba9c55f0ac22ed2ba8cb190aba2c92b6ac67906525b52ba7cb610ab62d329e4d3c916dd5d2e5a683a716295716ba5974d2ce64da4ae25673ace60e9459a574d96e20e94597574bab4a29249b4974987520eb45804a49875259ca521ca4307520e9452457478a82151c11b574581ce3f52ba1d59f163656642ae855f17f95666acc8982ae834dac14c573fab4a5712acfd5a5075256542ad8e05875a2bfa6a5cfa32b3d351e6a382bf0576352a6a3cd47057a3812b75cc512dd632da50ccb5313ea04a4559494192822862b9ec93713355cee2a297398a9a1baab9bc4b11f7d5cd60b28186ab7b1664ade57338b4a127a91ad2351be55cc6b988df708ee34f2b98c47908e634eab97cc8102363122b96c3e123d95cae02b8426a4d703749355729809a0562b59c0510dde1bc4b5957278fbe5c963eb845cae4701540ac56b387d25aca8d0c47323415c8617a876aa40f0394903571f99a2046c62b571d82363052802d00509bd5c6e0d29390ae331c0caf1c68f2bc55c5e7df84a32e2b00542155713873e07b41cc548983de15f40d64937926e52244ef57118dce19749bd570f822606a258dcb1b074a2d52b69c66d2bba5b4a1b2d54f06c95c3628794a0ab6319d413095b0ae17110c30557098bf61b529f3c08927cd55b62b091a49b87528c10c4d03857e0af46e14d018cfe3c8a677d56d043933ae6808d0319d60aec6774d03857a0afc68153978dc64e5ab83c7fd0f4d342669585fd1a6d34066768d0105823422211c67b08455c16016802b069d5c0e12c959aae0319e48f556ff826e058c0c356fd859a0bf41cf81ed01b10aa6b7d82a929bd5bee01781a729b15be62f4802b055a0d348c590e5073e13340d3846eadef0ab49a696f185be5bbe07680a6adab096416d555d86161992822d045159d4d0e2d491b8a5c7) (q (ReplayFast.packedGroup 6 0x18ae0158023003a0174693836d1a6a58b41c3861508be1e4c9058d330c5634c41e683b929ae203469e978d25ba34bc8c295be8c5701746938d3306da34d41e783870f4218ac318962d08be185402e8d2706da34d43c9802b003a008c014920b18621d2a3d0d78908be3514b908d428f270bf41818d311a5e5e2496e445f88be33a402e8d270f2634d41b68fdf1a591e4e22f8ce909560e1c011920b00f60364185969688bf0174915845e8e974f5c1dc445f88be02dc80c445f817e017469380fd20cd0e1e02e8d2701fa1e4c69e844719d248ac1c380bf016e05847de845e870f1e4c69e844719d2110c69b803900ba48ac69380fd070e35040ef90d2870f1e4c69e874b00ba349c011920b070e34c487c80fb1a6a40c4af243878e961e4c69e844719d2350c02e8d270046482cbc4838703ba34d491290f7000e35123c9c74b00ba349c01187931a823424674922b0f4207740eb8d351a523adc6988fcb1a5e33a4bc68d4320321d6c3dc83c92d311e8602e8d0919d248acbc68d2701fa01ca3c9d78d00ba349c0ef84b12eee0e1e02e8d272c5a03f43c98161070e3efa3c9c05d24551dc6b168f0b1a5e020c7d9474b80ba349c01480d70956133c26184d104f2350469e8d451a5a077cbc68d090f4233a22dad7892031117e221922b202e34da1c3cf650006484a088d2e11a590176b1680fd1862043408781111a52020422f85b50e96351417f830b060a0c246988d351a5e34b4bc4838700ba1dc469c85491a824bec69d92bd096e3f1a3b8c45f0e9635141848d2d060a34bc114962d0ee25dec138477188be1d2c6a283091a5a0434694830b1a6a0c146978387045258b43c9474b88be1d2c69882f905f634bc69687710f3e1efc30a8fe48f7f1dc43cf845f0e9634c417d8d2d05f234bc114975f08be1d2c69882fb1a5a043469482fd1a6a0be46978387021e0e847bb8d411a861cb430e8b348ee30434694845f0e9634c417e8d3505f234bc1c382fb1a5a08a4b1687708e971d2c6968d0919d201640868d2908be0c1c69a83011a5e5e242da80c9010258b407e920b2ec21dcc7e281630f7206cc3df83c5042d1efebc48f6f1a851d2ebc485b5021a34a4040874b1a8212fc3df8ce92f065e2498b87d08f7f16d43d0d6e91a851d2ebb097890b6a01740868d29010258b43b785490f4234e22dac45f01920434694962d004602cc0ed81d91a8234d487b8d09060e35146748d2d0a9222fc69c445f821a34a43df8d3908be076cbb4445f8046482c22f80d9244a16d46a293331a621a9425980db0e9634b40868d29010249ec2da8d450e965e0c69647bf8b6a3514011920b08be03643a58d2d2c5a036c3bacd09117e33a22dad20b0b6a34d40868111021e30c43ba97110dd51dd622f87750d3a1a7c905810d021e16d469a87bf1a76008c06c80db1a5258b407e83c307820e141e283231a620c543da878f257a152c6a047759862482c086810f022216d469a87bf1a76185489a87751a711efe32f937a8eeb008c905845f01b2036c3a58d2d2c5a12d4684874719d1117e3ba845e8f573f84b1547758b6a34d4bc68d3d1a1233a40718d3102c613ac89e445fa29a12ac3a58d2d00ba043469480812c5a1dcc3b787751f6a3f843ed87ab1a8a117c2648d390c4a3fbc255843288bf043469480812c5a12ac3a58d2d00ba1dd43ed87ab0b6a34d469d8d4509560204b16805d0eea1f6c3b787571fc2117c2b78d41099e496469c445f8956117c1f283e31a7234dc2228ce90f7e40623d5c4ab09a2134c2668d391a8234ec2b78fda8f271e7c3b8cfe7054516d62da87710fd60434694874b1a5a043c088924d00ba30c42a586eb0cba1eaa3b8c5b50fd6043469480812c5a07643a58d2d00ba043c088924d0eea1f6c3b8879301fa30c46a097391a7615bc95e83871a5e1974375845f07ca153469c57399a52017432f87ab8f5634ba926cc31249a350425d84b71a7234ec97dc65b2e71493661885491a72493425a8d3aa49b196c2a586ea8ee316d43f5810d1a5207643a58d2d00ba0204b16802324161dc425580d9249a350497d84af0a9234e297dc5b5021a34a40ec80812c5a1d2c696805d0fd61dc4011920b0956489406c524d896248923f5c0232416036cbc680d9098e34f22dac10d1a521d2c6968023241635143f580db2f1a036469e84c3098a130469c8d411a7615bc25c976d0b691fae6a2810d1a5207643a58d2d00ba0204b1697610ee21dbc3f58fe1249a34e431292fb086549360868d2903b2008c90585491a8234fc39685b5249a15b42b78d3d1a7613d42ab5761821e043425f84bd1a823ddc69c474b8222043c0148c3104f21d2c69c925d8c5e18dc375474b98620444087802904f218b46a28615021a34a4b1697610e9612f4bc68d3d0982131469d8d4107ca15bc92e474b9fbe1d2c674576198620444087802904f218b46a2802324160364bb08ce9215203d469e57618046482c06c80db0222043c0148279021a34a4b16874b986218b46a284bd0c2a02048a6874aac5b0b8c011920b2c5a3514014976104f21a6406c86152efa34e406084311a661f4c13e875d2ef234aabbed7612efa58b46a2577d80524862b16d76105d658b2afdc2790c5b18b4afd57619a5a0bcc69a82e71a625d840118eb6aec334b41798d3505c6482c1e182f51a8a) (ReplayFast.packedGroup 6 0x4c1d58d2d05ce3424674978900b2020c3b787479a1233a43b880128d0f00e4bb9462b8b5e002469c806700260eac69682e71a1233a4bc480592416130c31580d9060a34bc04186870ede1d5c8af84431a6d1a1e31580091a72019c261920b01b20c2c69a862f83ba0784bb5462b9a8a16bc0048d3900260eac69682e71a1233a4bc4862b1a6a350cbb38fbb0a9207846a0462b801234e426185af1a1233a49058007800e350a2d7c0091a72019c00983ab1a5a34246749789241612ac3469767245634d490b8d2f0b5e34f43158d45088634dc01c806d0ea6350c7e4861d1fc916be2d78d41075634b434697671a6a002469c8067096643dc6a2462b8b5e35041d58d2d0d1a5d9c69a80091a72019c87b45af875634b434697671a6a002469c8067241612c425f84b71a7a351469d830b1fa500262d780bf001116be6848ce900265e241d58d2d05ce16ba004c68700c618ac25a80091a7518ae00983ab1a5a0b9cbc4862a801318bc69e920b1fa6004c1d58d2d05ce34246749789117e35146a183050c4634bc7f287a71f921f4c3a9842f00124572343c013075634b417397890d0e351425e874a8d0f004c1d58d2d05ce342467497891a86188c8068d3b0cbe34bc7f28fc90ea648ac80c462f80260eac69682e71a1233a4bc484af0b5f5dec3a3457d8afa06aa25cc03700de1d4c7f891f087570eac1808d2f0612351400997891a861a8cbb2913f1a550eae032920b075634f47e98d3b0b5e12e469c45af875634f4032920b20ad12e61d58d3d00ca482c25c90531a8112e61d58d3d00ca350c0098d0919d2482c06c84c71a8a186c175900d088316bc69943ab80ca004c186920b1a86036425c8d430756110469c43ab80260eac34c8d448b5f5d8c0ef8d26802734c40098d428223172488b977280270444009920b0c3a188c6a28d3904e30bfc82840139a1233a42d7806300ca019c0098d2d1a7234cc1438d2b044a00dc03787530f923f2413880c1086116be08887931a8a482c2d7903901b234bc3178fe51f921d4c6848ce9203205ac343922a8b5f0bd46848ce92416035c25587a10e8e34e440684cf099234f46a08d3b0d421dac2d781db03c208a46948d351a5e0e5492182251a551e866848ce90d1a004a3c9cd0919d2482c0af82ff1a7a0364bc684ab09a213342698d391a76350481380851fc245a401b8d2b04f634b490592551a6a1e261e883c08b6b133482544b99a621a9cbc48279045608cc695913f1a5d117e97084cf00ca01649058d310a92349c91585b50eae12e422f80d889735e341838301061234d46978d4503ba020cbc7445f8f1201749058d311a6612e402e845f1006349a22fc7531fe21e4c69a81dd01b6032422f8279213248923c9c0c904fa34ac06d920b04f23c2c11190091a5d1e26bc280370eeb036c0374773846a09e23b8d78900ba482c3ab9019097305ac0b4922a816b3eac6a14013a456349cbc48d312f1a34f4905862f101a34e405b80b3016a12e46a0905500ca34b43118789002610ca25cd22b1a4e5e24698978d1a7a482c317880d1a7202dc3b884b9086201943118d2c8ee31f3c3e98f650eba44a49aa462f8c5e1a36bbf868780ba482c0b4462f9a4e5e2469882fb0c5e34b225cd20b01b65e3469e97891a623fdc6a2880d01b234e426091ed07ca34ea22fc0591e164dac6978d2b01060bbc01b8fa8879b19cc170415f81f63fda02ec02b02be34e422f8d2900ba12ac25d84b5095e350469d8d3d0b0a11bc278937280bb057c69c87711a5a008c02e8d45079a3504b058d311a1233a4bbd939280bb01741e68d4102be34e43b88d2d0d1a58b43ba405d8ee234b40af8d3900ba349c3b987931a8a18941b68d3505fa0c0c6988d2f0d0e3f9469e87a70fa612e4bae8d3b1e5234da3c9c7711a5a01743c98d268ee71dc4696805d1a4e1dcc6a2879386165d1a3b9c45f1a520f346a085851a7615b43b88d2d02be34e4312925e8ee33424674877105f634c4bc4805d1a4e0c1c69a81dd060234bc041962d01fa48ac7df477188be34a408a8113005230c43b895fb1a891dc63b8877319d2057cadd8d388ee7057c8548d388ee30f346a0802322c634f2346c0232416036cbc680d9098a34f21e6c3cd1a5a017469381df02be34e4b1692e11a6234ccbc4828504fa33a4695803700de1d743b88fb30fa6185499043cd8d1a34c43b9805d1a4e482c1e6836d221a34d23b9c05d0c5e349a1e6c68d1a62117c694805d1a4e066c1e6862f85fa5d1a1e6c68d1a6203dc0af8d390ee63514312805d1a4e077c22f8d292c5a008c905862f2f1a34f41b6963d1a6a34cc69d83cd1eea085c0b580128ee71a34698805d1a4e077c22f8d292c5a03f490582ff0fd65e2c7df816b06da34d41e880f70772066c10b474b8c4a45c2346d7890c5f017469381df02be34e4b16862baef645c222fc05d031258140af964a870f0bec13c415f80ba349c02d962d18620e1c30a845f02be34b431a8d451a8618ac694808103ae1d2c3b987b90fee18bc69a92e11a621a8c7b7863787521a32317cc31070e057c69682770c6e18bc015801d004600a490593d707851d2e1c3815f1a5a09dc011920b01b65e3406c84c31a7918ae089811524b9057e6848ce9070e185402e8d2706da18ac69a8d330166075c0af8d29079e461469790b91fc9))))) (q (q (q (ReplayFast.packedGroup 6 0x579612e94eea8cb2f14a328a22ab9b5d24ba652f184424bc2ae4c3a71ff106a60d4858eab8304dc0a2802ea43f03e490f55bf8de25c32addc0df2cb1447e0f4911eab6f03bcb13400583b2001298ac4b5262956be23991a0a7d719fc9f54fb58e7e3ed2806c06120190eae07d83aaab3b0de4b814b9b82f22e6aaccd6cb2dad56261968a66aa9b00ccb3854b582fa52d2a73c7072a9947be26091eea9ab05bcb1954cb8cf2573278dc1cb1e353dd60df8f74a8fb19bc88754738cda59f2a1bc07f2ca150b6287968a9f6307ac7d84f5981de3d62a0fc0612c35397e2658e5ea823145cac4540d8cda56ba365c66d0d9537460348dd0a727038c8b4509f803a427a9b0c5972b811fe63fc93568aef198c33484d10aed4c86ba08296a63703ac819531781d64d827c6c0531f194c1e0a8815500aa216297dc2e72ee1485e15e966a8afb07b490b41c783de041c0e3857c87a70f4c395527d83c21cb493e52e18e7a51ca2b9c5cb0ae6135422b9732a5bb136c7a552bd861a504294cc679226149ee33f8397285a535a92fc73f0666478a92ec73f066e19d4b5c5203ac42480c6985259899e3e1292ac145083614ea926c4090a6d491621e87070a1e153a915c55f0e19489634186a8a43f131c3154fa98312528a69fc2511a7d3ac6184829690771bc441d4e998cfa0c94a1b4c318e7e30c26c7d10d1e160e62219ce991b1e0af4758426f81ba00cc03687531f9a1f2403f805903be12ec9aa8fa9002a09bc21952138e0e1552905d58908d60364902c5c32b790b2604482c8869f043c1a75203898e51fc07c862aa32317a48b8c415261945963348663229b0c1434e513f8e8249c2401c6831005380eb5d86c69a93168429b4d479c06351c6a4513d81ee087a89ac555020a55ca894cfe121dd445e15a823ca21b0c1c13c50f98bca4a72876c4db0d5d438e33786128a47148c36a50d38a2e46e285cc03f07fe535404650a9a996180284cc5e30d924a5433250678ed61b945305057a1064382829c70721c51ac635a86b10e5527ae08f812513d5383e20a9684835f019cadb41a9835206bc0f785889c07021c6a38e030582383a825c087057a35ba820c01f0052054a813c0c928f9405e1af921ca02703ac055500d81e24b02804c7cb0eaa10ac05b806c9fef155c134844c9fdf17f4038930708053f7e08087789fb712dc90f4fcbaee612bc9824fc780a6013c0e94fbda2ca58aa7ddc10b28190d961bc859b028e14e437485130a2a0d927dac6792d253e5eb5490769eef041c0d54f75820e078c0d54f1b81d63c6602680a69d231c8c39492989cc33c3c5174e5b8a3e147412b4e1f8e7a47426f0c6f32b561baa6c0c0d705fe0be49144d798cd20b7c6b4c4cd24352e965d2933f17593516338931a9a8700b415b830526e135062fb876a9a7f40b43074d3d8ce60ab416f4d3b89b61aa269cc6770e7a3c6a41dc73d107534de336967d1d2a155c9724d35ac22529481692ad29cd34ce347883e9a631cfc33c832d0d8d34be34990ec9a5b0a6c1c44d2b8cfe0b82694c02b00420542562cac5024204944ed4ac59412047c5664a019a52280408f8ac49a53048409289d29a4f2a3c53e84db14c93466b6c96dc9a2f132c922442d885a36046b482bb1af1342639083dc99f713c47a14cf59c3e37840b68d1699d3078cb514c6b9a3231ac6d9817319f531ae0b8816f19e930c619683dc901b01fc17282bd1f59200e32286a88fef143cb5047f5883214ec372930c8fd70de4b0c47db8d023c923e8c77b025d1efe19e944d27291e8608190128f270feca0f47758ce60ab43344771829e5264009476b88ce44423a5c0c51f2e03e4b2184a48e8f1c8c390849f2082129a346c67f2b3918de11095c88c5f12c40f088008c570c2c90245af80c2568222fc1072c751106acc83a9075a2582216c42d1d220afc730442d85820af472d43ab85fe1adc19c40b58d3a1334334406b891202aa02ec461001319c48ad40078012001c07b8d3105ca34bc1758d4505ce34b4060805d1e321d4a02ec00701ee34c400482e71a5a5de4bc240098d1a001c0049225096212cc02e8d411a8a34b4bb38d3318d634d202ec05d1a72342467484b1096635046a2863508bd017600384af244900260048007240634ca009c34506cd0026003800901ee34c2004c68d1a4e34d4af2868d1a4e34d40ee8d0919d2016400380db002620043a9806b1a6e002401880371a5608ac00380c9018a3424674805d04f2185401795d107ce34ec8068d3880131a346938d3503ba34246748059000e036c00988010ea60022009cd350d1a349c0098d2b06da5d94696406b800e342467486872449004e3468d271a6a57940038d35244a342467480831a5e000c3468d2701b63c2c30a801302e2350c353806f0eb61fd4789864e802718546848ce90022001c06d806b0ea61d6c3e487ff0f7210b46a28d430d4618dc8c840099a1233a43ba8007801234e41d58007099e11046a040078c5e34d41d585af001234e40338d0919d2482c0098d2703be350487b80071a89004e3158d3d0b5e002469c80131a1233a42a48d3f1a8217243b887e1016918be1d580090c5e34e21d5c74b1a5e16bc0048d3900ce004c1d58d2d05ce3424674978900b2482c3a3876f010a34ec26480d9060a351421e83ab1a5a5e0c1bb474b8b5e) (ReplayFast.packedGroup 6 0x33bc485806100ce11441fd956290bb204440780d1018a019c031806108a2114c20a84d510f6141444088b3264a4ebc49194c510b922ce43d806100ce114c2288415018a03448fb8504910347dc48e487baca203341dc80c5043d204637c9369102248bc43d4811a6d21be41dc806700c21c4422888b32ca221bc2b088150832204243dc3b900ce018440e890508a210648e488d290e70e949ea8f0c90d3019c0308450904b049436943b9916e0ee44128869027e0e041bc823f00ce018422883fb10e645fc4404873a2fe21ec918887290d304fc1bc823f1bc645fc4344de380ce01849524d2b8c922402677d40b052522de45b8207027e0de431b4825a65e33ba1dcc82507723c4c2ad820710dd30860518d2a904b04fc4128cef061a01941bc8c21110133be1e5880e91fb02cc03648b7819a0314033806119dd210e11f8012904b0e0409f426f84c20a5209fd765027e203c91388fd104904fe42188b704de03340629653043a046409f928310d122de06680c52ca6050410e4843840e0ee6033806300c21544881845284df1c644078de32eca09bc0338063264a20949a583bd234a5d9c40c426faed221bc2909653116e04fc031806704de154440785a9074616dc7ba939125de210a137d76500ce01940318061077238747628e771a2a42842298d83220609bc76643b98de6033c06683b91ec6019c03080270036114c22884f11e66182421357698ab6019c03195530aa15d9e32488b3103922de03188b6abf71ba4afd5765818a05ac0338061244e447c22952f1829a59fc500c6e906c522de1038a009167019c030855b08a613f443748af8b361782455c06500c6388a407c80f116d227e20c947c901f203c0338063244e4c942d4934b25ea22aa407c8af28ce22cc37b965110de489c97887110ab6158444f880f028e4d62b28c06109fa5942bb1c2b5073d542e02a950aaccb0ab48de839d0dce07d4845918a872f1bac1cb9664aebf1ca4bb048ad828e0dd4456965380c2018c0c348ad915a1ba41ba975f2ca55d863318669060a5992b29d2552cd21024b29575f868e22b2810c4e920415d7620a94bcae9b08fc707489188321c5c390872311215d262d1853e9ef71b7c3708f7aa9a71bbca6993d6ae8f1bc4ac685331f195d1635086a71d8541ee8ab87a50b3a41ea061c4b301855c5e5ed85ad17dd3596044800689470aec6b24011ae2e00442514d5b80fe02146ad5741aede0582b9ec679208d5ce62cd853eae433c4429e571187fa1202a42c43929095c3eae0853aae1b14a40208402aca73c44b2957038dd65ba628f96e8a7fb417c28c93fcadd314740174ead9dce1a9475656dd96f20e9459b56d98cfe33eab6bc0f707a20ce2b65c1e90bc155de2f4950922c94f463ba84cd2315440659b8b7927663042690cbfb18220bb657b9279179d08a611482ed053d34466888d130d4a3482688c6a10d463442846c6730bee0aac332407382e201ca806c6a1136248fc4de4fd59e1619927d4c2ad20e93afe0d3851f022d27a6040908c93c30894bb8439383da0e4cb8748bf81ba22fa4c8c9e1132227a2757c5f50bee5702749c6f12201370e0d185c3232d363602584269a07145c2a949338dc21b7c2c587290cc9195e2fa846d0cd50fb603e83ed01e2079c0c48dc288672b14499812912b50fb607881e700c206242cc900d20ce5b3cb65846d01b218ac18383ed11f2162c97486e50dd21994339879d29da00bc0c09423219608f21f6c189201a018407896cb07da1b9c36c8657086529e625993d088671664aad8432948b340c0034433aaa20eea1f6c18900c203c480696cb0b0216a42cc96cf0c563c940f380d9060e3adc23690670746199439087250ce619b43ce94ed2c0204640c08fa90a0a4ed41da83cf1e820a44abb90cb04d6088c11886f508663a4c6938d8d07da291432584db14f13aae78386a31d7d3a5e6078c110c8a3022219c4331d2636343508e970e6630349b48c069d2f2bd49958c109b1b3abc6c68eab1d2d3ba65e8855d17f93b8e1dd94d710f13b865458a8f0c8a2a12755c0e1057a3f54ba286a71dd13a4e7718d891d2639fc7558ee10c3a0af440456cb8b325b2ab67c46b2d9716342c790f70dca19aa806c59901e20184806846b2d9616342c790f70dca1ba4288851f0a3a351433186730f3a53b40178181284608b45d1958aad97164c2dc858cad77101c9b056af9ece42aab54c1e91fe94c5604182e50edd40ee98a903b2c55407e37485130a2a553c8c9449f894a407c24f56a1899a1ebab4cc2ab04795a5e2338008ad17206c29f91ab2d0b14540a8567d8dfa52eaa7ec33f29f959c60f781acacd7133423748eb83163fea44cc6a3078d210e44c884311d60e949374a0d99ee05c46da4937926e5cf4506811f15a1596614d96ae9403006c0118061140136f61c18dbcaa131a6c8ad5329a6525422b28c06708a527864c889e0940305640c349f7849a096c0174991874a0eb44fb4953940226440948952ac77143c40d563392ba46944af562dac5a5b3c090811f159d58b64cc893502522572b13c3a515454a361d290ce9da30cfc9464ea99d923aa43528ed096ff157c5bf561b97f215745e649ff973227fc93c8b88ac3316dc97052f78cc21baa177c2f305de39ca110c22125ed5846785827906123c92afdc6e30aa9)) (q (ReplayFast.packedGroup 6 0x3ab476f55e987f6136c48d55d1a1f64ab267ac5a519e957062f795beab5b0d14aa85547875a551a7d2c1e71f4a08629d1c59b0a1e4e8a84cc66d213145d62d1917487170e2c8cb55ab8b32465aad0c67928a155feb848fecaac70eb47c485a92ac6433aab3d2ef251a16a4ab1c18911f15026a04927eaa9f528c2db91531a0537462ce8dd0aa7717bc90a551b8d321a6c06c54df8d324b64264915aa9b30df490154d78de2168c8e854d3869a55ca8bdc37d22f54c1eb4093069e7f0c6419380d89db7032479f4ed58196035410b4ed3832e4aa26c4c56f207536166c48ed308ea11cc6c24ed39da611e46c34d899b123b6c23b8ed4a98b007c15b54a9abe6074a95ed2bd263151e6ae99490a8bf41041b3504f8662413a00dc01b2e8d504600d97209027006c40953bb80364eea810c01b2041500600d9702a7fb006cb7453d780365c3a9eac01b27f93abe00d8eaea703006ca694f8d80363e3280fc01b203d27de00d89f6a6b3006cae0534b80365b3a771c01b1dc515de00d8576a653006c994520b8036482a90fc01b243d15f600d857c9c07006c701527b803649ea901c01b2405413600d904ca0af006c82b436580360d9272dc01b1cb5345e00d8d169f77006c7dd45f1803617c2997c01b2701378600d8de09a5f006c6974fd380363f4a8fec01b23f94cb600d964282bf006c0af462b803618aa97fc01b2df94bf600d953a8553006c15452ed80365bea816c01b2059048e00d8122a5a3006c9eb504f8036413a95dc01b25754b0e00d9674a583006cb3d52ad8036537a50ec01b14394aa600d9616a54b006cb064a5d8036297293ac01b2c79297e00d8a5ea48f006cb3452318036582a69ac01b1a6948b600d9648a44f006caf651db803657a28e5c01b280146e600d9410a33f006cae850fb803643ea8cac01b2b4145be00d95aa89cf006c27344ef803613ba27ac01b09e9458e00d954ea283006ca6b513f80365362211c01b084541a600d9068a257006c95650f780364b0281cc01b2071432e00d92469d6f006c75b5037803640da854c01b22dd420e00d9194a0d7006c8b150558036432a829c01b21ed3c5e00d906a9e23006c82a432380360c8a12bc01b04ad036600d80d89e1f006c78b402f803600ba749c01b1e21388e26a97109bc70d141bc88d09ba319fc9384d67a81630826a4c221231534fe37991d09a57047c7b64cf58036028c98c91512c7a074a677c3fd233e4dfa501c55f0e25248e2ad8f0e8ae74c4c1fd8572923b062414d900092331bcc69c491585361992488c2452151242e33f80a305bd24168cf870e9203115c23d48d38d4211ea467d2c3253922ce1fe93e491571b9c8628664914b006c53081a508ce19b47be84fb204234bc1598666872b006c53081a72372119c336839520ae199c87b84fb012a4d42437c2ad29521dd2434c01b033e49d423694d890471094968853c903b02b4954804f21c52056aee87db81da0ce231bc637072a29823b3c4d320f118de33884670ed6199c2f790e886eb46e443886e50b2e119c3b591410b190a7600d96e9140600ba137c6eb0443006c84140d1826a033e00d9566819b165c85140c585361f6a033c6730e55019600d8d3e80c710346a440619e36072c0a8815502163e7a013c03d057e089c04587670539009600d81492b59008e39e945e8037033c00d837f00363d3c067401b804e018c1ba8025265a234c067801b06ea018c011802502ae0dcc032806104dd0096a3c8063019e009c01291cb11a5009606780c5041a009c434833301a2019c0308025082a546a012c0cf004e0f5c192806500c2006c01288b280c703142d19125019e018c1b980c5041a0882031c4130832009c067832500ca018400d80251166009c06780c506660344033806500c601840a6836906c608349cb83d110de496c0668cf5114a009c03280630c6e388a066c3751046205445540c586ea0334062806700c2489cb728218902b0dd401380cf066620741b9806500c2192c14a826110290dd601380cf06ea233c37988ad11a7033c033806108a61144abf84912255233e1ba8027019e0194030801b004a0c941be88b384d60a521bac375019e008c00d837d2ca608146f1815886eb033c032806106ea09ba31bc261019e0ccc45986371a5622ce323864b122118de067833304c22412013c027019e0194030837d052d174e2cd86732591009e45992ff0c6e019c030845100ca0a4c013801b09e2233c21386ef0c12234c2e9922691a74b2406748cf8046006c467820d019d233e0a89358917f19c42ce913e916f1cfc8f148b3819e01940308373052d220633b8e9290f705348c986e92cfd21de339866490bb1ba49c54839829a59fa40cc59523b520466758d6702e2351a407c4af08551a162b6846e827f09648c940cf90f604fc03280670c7a03440679052877309849ca413f90f6204403380611222114422984d51232217409f91a5122904fe408887b1222019c030813f08a2114c26a885d1232033c068869d0772206440780cd00ca018c1bd887707824a1c1d488391dea3a247138eeb1a3a1a146e888bf0396365242ec3b910322174467855f0aba24548fb886e90bb0fec20c890110ba4bf448a485d80ca0184918864b047e4bb4357481190220ee406680c52459204642e881112161794030880f00ca) (q (ReplayFast.packedGroup 6 0x3b043528f04b02359241b1580f8cfe4d9a7f5c0d71fd53d161b0836300a63d12babc43d0e0e5e8c2aa836106c6146cbab57fbaff60da2c06ca1f03162f624bac9750ac2157c5a5470d8066044625881108a47148c386580b89fa46aac04c23f258945261d693bc8a5f1b3c297415ba292056ac03c4f323551fae03e87ea92eb25d42ad8978b00b0ef44b8580392a2156c4aa49eb934e136c4c44929925227ac4ba502d829604ec81653dfac2a097433e93df05b54af695e8c20b0030ba4b22443388662b144cb57ff8dc65e8abfec6e32f4610dc8b756d7a04e42a280fc6f3238520e680f8838a237037488d40d1868a034290bc0dd242d57c629995f0a3ab16648ea511f85fa5b5a2f5c0f9223d103e2f5840e9ab702046ad4d799af219923a5c0990e951e0e01987829fdf00dc7f7480d81be2032afec4bd2bf916be02585ae822303940884a7985d629e288dc03f22351fc60ed87f0ab8f1b94ae3520b8a2e482a887c67b221d412e186904a9fbf05cc7ef4f978a2e3e5ab7bc6732ded1de60b98778aff7015487a483b8cf220eabfcc4072a8150beb89942eafeb015421357a78e0e10f428795728d2f0de434b524f84be493aacad38b103518b610c80f101f218b414b4b1b96360ea4aca4e2f82da38ba997c517265d5e9612f805506d15d16b24916306d110fe015843f2f4d59d621e87070be65e9228ac37922de5fd2067c3730dd2145428980cea717106c20496491d264e2a959c43d0e0e143c89a91cc9d575d14755487b80d20a5209fc13f10f64acc1a3841b2ce95e96bd1837317460d8c12f97a4afef3ffc3519406afd35f6cbf4855b2d9106be1bc807d23563e14aba81af2feb491c01480ceaca31394b28551184c254441bc8360afe7301c3238c0caa231b9c1a3834922565442489c2d512255fc65b6864716e55fbe2cd97aaa47f48fc4d840d186f20344aea525184be4942bf3d1c912b55a56bf386492d295fb628b85b728e15fae564926915b948ee8ab923aafd32fb43238bf2afcf28943238a1eafcb046440c440387f64a4a00cc0190f8e100a307c60f06a55f8e8d88f12afc30df4bce57df94aa4aac54857dd82325ce2bbcd7792ae15f6e383843d2a8217cc2038417005e058c9ea57d995c2156c56657d7936a0ea44bd4e1d9c3a05c468a57d59e2626a43259720afa7102489241ed83da422a99dc5fd26755f4620d80530a7d4936749924d02a200bc2049410a49b14e49269358af9f191c52457cd887a4b0abe5c64715d917fe7c285ff23555f265568647155d5f1e56e855b1591533622394ccaf8b114c22a8439084d5f0619486792f825b52be1d15705255f06785825928915efe0d2979f0b1a1ba472c579f834a163ab39c4f32f3d06861a6851b02ce068408b4a49949259cabdec43d20c21ba4bb9c1651cb21542212c6750b46225420c84250dca5dcc816556daada2562bddcd190c8e5c82bdccbc50abe26d2bdbcb4f0abe25f2bdac59513395ece50a8bb527862b72bd8cbcb0ab62fda8d8d1b115953afe1a68ebeae435d4cb9057af80fa0df4b7ec33305320a5c9b58309060e5bf20adc15b06c55eb62d18f872f554bc60a692f106c6106c204916eaf571c1c21e850f226a46d22ddc5bb20994f662d493d8af535e8412f824f2cbd4f66902851725d24f62bd3c5192ae55e967dd9134af471ba41a49572af430d841b4814922dd597e012916f06c5581e0fa81f10aa11a5e199947f03ce0f0c34b82772cbe581abcfc4070872113a830c707087a418293ec4bf24f9517e1a3945ea4731c1c21e9238af3b01f4383850f087a5bfc92a95410be659d2bcdd6cf20e6487c363579986fa4a8abcbc4d52cb55e561d19294af275b94360576baed60b6abbccbc72ef22fcabc8c0eb05b95e362df93a2af174d648da578982aa001abc2c59303515e0e33c971305b60b7436e936f28a95dfe8b18012a9f30de437983451ec65754127825f026a17c4a505449a8920a4aa5ec2ff0521103e20794bc80f30c9c03c8298a5cf53e4973558dab1a054a04dc09b09495df668c864913515dee4be864912fd108e33d8422977310645dc460f847e183a5dcc81b0c1e144c28a9776935326a45dc8561132d5de693c8a24aeef098c128802eac174c9ca528263005d57c608595f08c1f183c30986e52c154ca633e9328aed3032406b85048a7b03e42824425803a1094bb495ff0dde182c37286df0a795dce09d967eaedb44942ca976d0aa55dc6895902d0c155dbe34887ae8bdb10642f6576d83ea547a84ec1ed21395daea2a82dc8bdb57fc30586e50bda4f5abb4c6130c1a109481644238c26103c21157678bda4d62bb2c0cb01aa0872ba3c931130e02244a1573d86524d32b90c9a50ab6264ab88c40923295c3e19482ad255d5c0e2c9872aa40b145c90256fd8e7e342435f56fb8476199ab74ca23150e02245d056e589da140406c462d8c5a1b024ffc9ff158518b6971862ca0d35a248345649829e5922b44d6890a71380e39e84f78cee13dc70192e0ad9f1ca439186be8a7b3e3429e54eb80ae53aab3dc3292e7959d6204802eacd3134c17f80d8aca73c3c06c965188763e12b24c13d005d590e09d802eac7b2bb4ab68956ac2f0c3c803560d86e657541a28ba3049e097c37985ef29433eeca50560b8e5214daaf9c519265d57b608381529d5b) (ReplayFast.packedGroup 6 0x40441cd48bf86725bca11dc6e70c5a45ba067c0cf042608ea248cbcf0ab62fea1b9cb950ab62e1211dc23b019e22fc1a280d1086e5dcc016960d1b1e0dccaea84370bea11b4af59251005a3eec03e8373052e55d424881771e5922fe067823b2a260d14068802b086e5dcc0d5839b06e600b4b068d8f00fa0f4414b4697afe619243258c028caf546c31e46438cda5e6a183c5f50c5a19a405a83ef07d25da4226423b819e08ec03e83730d2e5bf211dc30706e60d8c37186e906d24a9c06792510a2a00b421b854f03fa083c248823b07ba3dfc7f590530cae4e3a11dc0cf24a214542fa83730e423f6411d4491a4a20c7c78881ae860f0c1c1ae8259019e494428a802b005a0dcc37995f3086e08ec3948671092234247bf8feb1d5a400a248d2510a2a490c0d7925b0982131c692423b84b2033c92885150bea00b403e83730c861244c0f83e904761132321c02b005a0c7c9218f5e860f2e8c06792510a2a1b8c37484370f46155211dd769042b0adc05a40cf86e608ec3a08215019e0ccca3f84fd208e079c36087290616414c96640cf86e6033c1b490f906c509962369784819f08ec106823b04ca093c067825f04c20dcc10a874102a60c1c14483dd03ce2f5c1da90fb117e3c3c836864297af08ec132824f019e098412f815300562f5c45f842697af08ec3a0837304ca0c1c14483dd042a3fac3158259049e3dfc067871d0746097c0a9810700560d747a28bd7294648a47a985a91f122fa4517926f16752f5e86586fb04ca098411d824f019e1d041b9830705120f741d18259042a3fac3158f7f04be054c083802b06ba3d1408c94a324523d4c2d48f9317ae1c3a7c9cf93167228b49378be6a19708ec3a0837304ca0c1c14483dd042a3fac31594cd2a910c1e13282610476093c067835d060e22fc12f8153020e0e7c15990f31e1e41b422a46438876112a183c23b04ca093c06783730c861d041ee825f02a6041c1ae82591efe079c9bd8307052d190e132825f0476093c067815304c20c7c321831f0bb255ec865464380561d041008f0f08aa17842ce8426819f166c9c580cf0a6d099611d86f317461ba437186e7068e5654106958d00ee190c3798ba30dce08ec37483472b2a1b8c106958d00ee583a11dc37304760d8c13290f984be5ff282ad1ef089d3f6631f92d904f609fc43398270c5a0fa429e844e9d5b195c874829c8c5b1194888423b86e608eca3f81e706661cfc132835d04be093c3798fbb0c5a07348e849ad8abe26b2316c2191f4a18b403d93209a4b17d433544918bea3f6211dc265049e3494012825f1f7608ec248846d2add1246692823b04ca12441ae824f004a17d4c1486f304be3eec37586f5027241540b490f9086e053408c826106e660841d185510b5217147fa8e5f098a57ac75697d32c36609497a98109d5b0feca7d8ead0e663042a7dd4fb17ae55aaa7dd7a1257e17345fd423b9a4a08ec132824f004a1664236914320ed08ee1328259049e3494012843709220dccae394fb1a1207e4a138f611fea035c265823b0cc953ee8088feb271e15427ecc6630cd20c147ec539188724244a7d4ec184d2155c2254d2589220994127825f06e63494b06939102a6041c8798ec0b04b26e45e4855d17e9604677489c0ac37586c4de57d3ae424da468c515588d64552b3acc0b17ca3044b3e8bf8ab470ff45e6539184ca093c1b9813d2e8a102421b88591ed2400e7b094269a4b099412f824f09220d7412c83731a4a1c8c80181531e8a5d5c9c88dc31d835a8c760539182a600ac69287230e423da4760807b0432034c920869d272259d422395a2aceb1e9425484452b474c9405a539188de199a87cc265049e097c379835d2e61400e1b9813d2fa65d125ebc64b0c9226bc5df900317ad41560cb90f289230994248905502720cc4144843708a2114c203850501aa1314ad14933a1f22ea2248c49106620c7c21d80d903d20994b3a9163020e0c7c1988491087603648799243087a3cd41b9810b04b2098484f85531ea624cc91450f3876e4e42272c6450c96289c6078be111d62cca249d82518111246132967522c6041c1b9825904c2427c127825f30220c7c14486f308a2114c21384830922139424983d32722490c879932524295e8629896c8aceb0994144825f0056054cb2fc409086e1142132c3732cbe01dc132565f86e60a64b07c373063e59d4b074265affa0d82129d7a104a60994b2f582982921bcc38286eb037e3de47dd582790ce3f64184866aaf371cfcbcd582594422f6c4758b2cac1f0d8414a834704f1190e1b982988be31c1c2f886429c5f1e8cb0781689c0300dc7de4d239c0238bc69157318bde37c291ac66d0d8d37c674795f3005d344e3d79164826303fc09893569a1b5cc491a8df09a0b341468982bb1a19608e39f96cf243f487c1ee58219eea4e427ecd2410cd23f646844ec19d824c843a08fa4b02345bcc084a01940214eac0fc4650a29607674081711c15606e33993c69db3606c30e86231db1606e73d861b1d0d6066339865f08ca5bc205ac0b50cc9605e18282b69ebf605479a80b50bea3d7ac0ac2210cc9425e7999096b02739546b582bf1ce54436015802102a543d687a83689f4b032406982189e0b00d401980069d830a5c88683dc9a4b3e941ee4d119a223492755ceab1e12)))) (q (q (ReplayFast.packedGroup 6 0xfa4383813508961acc0e68d3e826b133434e80d308da400c7fa855081a3141403d845080f301e40a780d1026a4dc41838079029e03441a286f307e601e40a780d1060e0fc40a181352d36033c0a780791bc6050c09a80d1060e0f9c379924f068a57540158747225a18c41a384a109a22f5c06984f30d390d1e7f980cd17ad0c1e09a8079029e5fe406842658e5e501cac84143826a053c927981e826b01e40a780d1086e053c09a8079249e01f4068802b005a0d14067814317ae45148cf8450826b053c03c80d1086e04d40a7807d00f20344016834508a6114427683e928e6363c14b8143209904d603c814f01a200b41a281351b1e378c06782652ed201f414b80fb0671099603c814f01a201f4aba42158c0a30120a1c4372ee504d60a794f900f304d446886e7275e04d446886e30e36053c927814300f2145403e84f1080e10dc2264079826a096403c83290cf2512a03cc14f028601f409a88d1068e1b9c37186e9249e1bcc339851504ca01e410a830707d2344c33184d30a9d0c1e22685d70a9d08561f7843522c901e6067814f026a234412c8a5b249e145403c807d07761854951948508725bbcc0c8d831a2a398c7628ec7007a23d203cc33b2b9a01e487c838680f31ba4a42807920c2546a0add6f105b5050e09a814f0fd6053c9278135028619fc28a88d1080e1b9c374981f07f210d421c9164828704d412c867302860ca4a254143829e493c09a86730a2a096452d88d10dce1ba4067874324e2169c23686630286459406a84d302b616420a1c07d0ce6198c34c92a324b655d209ac1432b62050c09a86f31a72053c9278135042a050c27e85fe8287053c183924f303e050c28a824f0bea22fa183c14f2a2204d438e814f249e04d41838515005a0992183c0cf0776053c92780ad09ca5734183849325122c3c34b96951b06022454193bd15011396183814f249e04d410a871d0a4608fc12784e504cb14549fe802b04c9139627f84e5161e1a5c36783fd0c06179442eca25166223ac5ef46cfad922f3227fc605120613fa291c14f00fa0c1c1b08347035113fe9449388870f5cfc5248b1b0df6179429192b8860f053c09a924f042a01f4be280cf09fe0c1c1c385ef0de61c1c9c8842725250e1e06786e9220651c2183c07d2546432c14a4215828e217209ac719026906a614c83870529050e1b4836102861ba437186e7140104d60d4814f1f2604d20d4c135128a053c130825f049e08fc0678215248e01f401585f51fd65cfc03e81a921ea124cb3a84e50c0a4e7c9c44215829e04d412f824f248e053c03e813504be093c01585f51fd6251409a824f04c2097c0a7807d019e0eec81786cf0352427c03e816b086e1464795821527064a2458796950c92360c04497de842b365468e956b1dd65ba401995fd1a9506a62fa802b08da4ff47ec81a90e520c1c33183050429427e4a28135049e098412f814f00fa033c84f90f5887211441f58f2aa13f4a2432597f125561a5a795c07d2f8a4f5479594708d9f25140a7807d026a098412f824f047e033c4c89247148600ac2fa86cf1fd73c448cf83ef08a11b3eae686cf149243e448146cf88725f1422884d507f6246c30286030c961b3c1b9852b17093f6601585ef08da4ff40d487291fd53e4e12f824f303e22fc2fa9246917f19c488898170cc504d64a2814f06d20d840a1834700fa04d414c8295064209e445f9673248d22fe1b0834700fa0a5414c832104f21b9c72b86e306d2050cbe286b72ccd04d64a2814f06c21b9c37186e906d2050c09a8a011f26033ca88807d06c20d1c37186e906d2050c7ec842707ce153c2aa8f2b2cb622fa7ecc07d06c20d1c37186e906d2050c0679293117e145421b854e9f271bcc7c9846d0a293e4ebaf81a894031bccc0f86712ec125160a7814714b60d8c12783492e8a1024500414f819e053c4a283451ec6575412f95ed29ba427a7a2c593288d251e5ec8bc1279e287a4a2d16f029e1c744a282592ff64a9c87a804d2db201dc88688d12cf619cc37386e32f4610f421d91652a9e3fda4a2c94522de053c4a38261029e45bc4a2894704be093c27e873d0de63e4c91a8d39084e38761448454928f13f4bfd975921e92516067814f1fb2098412f8e1d08823d14bab8945128e3a5e4de96771371251e37d89470e1e48ccbbd4947937e48fc1de4945928a251c9de894a9c3b053c7ec826104be093c067916f1e8a5d5cae283bb1c3a1e94bab8e972946164c2db815b1b860a7274bc3bb1c3a3a5c2a8938b088a3d0c2ab4e978b523e2476786978d2e3a5a9c5c5511ea610ec22391650e421ca42f04e1d9c3a3b2a9bdd36914913f660a78fd89e8713c43388f429fb343d403b945f06d2033c7ec9757204e3cf4b7952d9af761c3a966c645137949be325923e9e8b5ff47a24d199a3226e245fd26f0b8a3dac06b88bea4df034c06388be829f053c127825f22de49467499594a2df033c10d50f9ab9a5f3cb9f414f86c20da40a797fca1e734bcc0a50cb85f60ce284fc3452baa4046af68878a007427c0b44e2f83ca38ba42ec85d06c53fae3349509056d3f660678f45215a0d74756829884770d148b78d4304753a3674a85ef0d1e3a327c9c02b0bea054c1b195d50dc63c441f797a29e2319b4a0686629d5b034c063833897af06ac43c4ba3aba6) (q (ReplayFast.packedGroup 6 0x13e45454139868a01e4067835f029204e4012822109c90986067807906f60da447a8515029a24cc1c38013047e240c1304387819e01e41bd8369042a23d428a8345029a1bcc08c835f029204e411084e5004a0e1c281493394de2f3427c8b52870f0e1cb1f48f5829a1bec03c837b11660da4067807906f605341bc8633877a18cc937864b11cb546436746338c661dc43249519247d1dc65408bff09f22daa319c6cf177e4cfc5a644ff8026097c1278345019e458c913819b03ce21e21b4c345019e0964156934d063250ba10ac21506d204f6067807906f20d142f8813d0026206475f840922c504f63b88595068a01e4067835f027a088489288e509cb445c15a8273285d0da610a807906f6033c0a68379068a17c41ae801304be093c92887430de61394749828b0a7614e4b2f872922c6068408b951f0dbe344c21d85512296114a1aec345027a2f5c72c9713056a0da4b244215819e01e41bc83450be205341bd84ff002608fc12f828b050e086c1ae86330e36085434b8c0f1206302210ac515042a0984468c6450bfd09869558b74842b145413090271daa522c34e88f50242140c7a188d107f6085247ad2ab13e923462788d111a4605c40b98dba91671a5c387435d8026097c12780cf00f20de41a285f10b263afc1ae46338df61c3c319936924de192c8e48bc68c6718cc4a3923e8c6719244d791c9177d17fe9558b788be3574c89144ff868a053403c8379019e0d7c5d1910d0a5e13fc2f8807702a657b443c80d51cb23d14237938a8be341046c785f1052513fe03c834506f2033c27f95ed29ba21e22f8c5f10c660e6caf6805508a914be067807906f2086a281c5031266302a281c503174a148e1fe852f2539140e5ba88b3168913fe02a804d1e8511a62338f7d2f7e0154808443598124aac5b743eb8b521cd2162c08905890e1e1fc874286cf0f24583435b8e0e10f4bd195c0829b05342f7807906f21c1c21e97a30c7e09f41b342b18bde53da11ec0fb070d053603c86f306be0d6c1588149029a17fcb98414d87d60ac403c835b06be17bc234823d050a05342239348829b04e40a4814d0de610d4aa44439a1061d0a11ec1390292053437997c5047a09d421c8451084e140c84844398872009211ec0cf052613fc07d8439047a0092234c2b1029201e41ad835f0bde1bcc29194a087d70ac409c814900f20dec06786f30b4a428c3a183f9004a09d4be642b180f20d6c2f795bf00f20ac403b83ea856301e423488d0847b17bc13a823d056254a238dc71b17a1239620496488a4717bc29148d1a522015403c83eb86b617bc1bc86f307d51faeaeb85310e374aac5a94633a40244ba302cb4507522eb22ffc5ef04ea5a622f8c0fb225e540c19c4515950a14545b783a91811149e6a3816d19d5148e13a91168a2b30149198b6e89ff13fc14945038bde09d44338633233e19aa27fc3ab0c7913962d090a289430f245b74493ac925dfa234c35b2b8110d6af9842687e70c8481c86b71fa6199a1f5d04129410e1eaee83388477496c14c40d1875a0ea457d40798de601e4068859f1c3e08ea1b0c435295108ee11d807901a2033c1a285032ba9098674b89c10752260211dc0d10e3a01e4bd480cf00f208ec1b1814d06c2098447283bb07e61bcc28c85f50dd61bd421b83871c5e15442d48ecf070e1ccc34b4387ae7e43e458d922b08810d762db829c869326e434189c0847701e4bd480210dc61ba4068859f070e08ecacd83ea84770d7412c8349295208eca7684358152031c0d843f9880e19c423284f12e650fce37983f306c2093c12f973087e7034403c820707d701e4bd480212ff90e1e8a285b72f520fbc2a74347833e166428e846d0b1d034606895d5068a01e44728ba32f52033cad68347060e4e3c1b4c4370aa10d1e068834500f257540df839a835f06bc367864b2a890c1e06b9420826b2d4ca038bd081a301e4bd4813500f20344a9f8021005600b406793710cda17d4331981508da0c1c468825906520a9ca42827905210c1e05482b72bb6034cb67834681a304d49b8843701a106be5df8bc50d062f02068c1350bea034433187211e82008409a802b0bea034433186731a4a219c01682b701a61ca40678079019202a41a385f10a3a0fe41fd97692bb6453c1dd92f1052206bc11f9573060e1bd4ba192d91d52586a1a3d5df295103461f4846901a2112a07ac0f50a0904d603c97a9086e04d213fc5310a4e14aa09ac079026a09fc1a391512f5217d46a1862c868f101cbd4427f80f204d423297a8826b1c6409a414f964e0e945b441438192032c34e4135819e01e409a959d00fa3e140fb83ab1d624a9209ac14300f245d409a814f04fe01dc1c38369049e09841a38426870f01e409a95c72bd65ea21a3c5f51e2109fe067807922ea1bcc22884532f4a0eac14b82990612098499084270c665e8c848414f819e01e48ba81350d020e1c03b9601029e0fec2248369047e098413f906d084e0fac18397432ae6539c1a34307819e0eeca7383071dda3bbc779905b1b290c1e87c830686d301e41b4836102721ba4371957287e30bfc19c414f829e112a1c3c453098e14f21a3c6f525b21cc4c0843078c0a57320a7c4c701a104d603c81352f520fa4aa04135826a050ebff88d0826b1bcc03c97a92ffe4b4c1b1836104c2) (ReplayFast.packedGroup 6 0x33bc56648f58ce623d24bac73f29ad259e39f91d092c75c1496948c38d02230a4a9c50f27ad251e2f4866f0cd25dbc792492d92a624b24a2c6e5205a59fa499c333080d246615a92ec92270c949ef441d883a102c9134903856a465247ad205279a16648aa920b25520a9c16d48e594da4f0c4e448d983162b5a468c2ad1af121ceb7b80511a79210e38392d09073156c4d642af855e57423fcc7412e051fae2c9858a8ee319b434780228e37077c3fc46339e4a453c15b80d70f5d0d862ff94a9009e0d82203c675208d0fce2a4844c85530aa420383f28c0b118406c45ff9f8e53b2297c04f122514562b095ca8a07157c4b344ff972e2e1c2ae898c89cf2bf49bf8afe863b19e4064831d06065dac16e84970d851396372866289435b949dc40f58896114426080f4892713c4134446997760ff45cb443589ce3d521f9c67f237e0aa4b8d82a509ea4d821dcc30d28890d261a489bc87174f246044389ab462ea21c3c3fb23990dee5378b870112282a1bcc2ab02b50da613486bc86cf2f0c2ae8bee86bb199433385f508dd0d6e0178fbb020a154a132d6f7009a34f2130c4550876141212fca451b8105366978664827f00bc2369056827b134c8b24139a51a04f478640cfafe2192c3248b6a80f315845f940138772004c09f967b0271004e0678079002605341bd973f2b9a04fc746937a84b3167c70f414d8792004c09f807906f6033c0a68b070686096469696d484b304e409f866d203e0534067807906f627d45b78013160e2df409f81391d1a2dd44758b5d0b260d0c37f8733254216a428388d8829b04e4009813f019e05345b8967b0df63a347fe8b76829b04fc09c967b019e04fc00981391d1a05343368023049f1a04b58414d9602510c581413980f20dec067801306f2053409f81392daa0a6c03c837b019e004c1278259164a3c345b34259849e04fc09c96d50536033c009825904be3c34593425f819e004c09f81392daa0a6c1278259234a3c3409c8013027e01e41bc89670abe097c589425996d25a1c57f424f80f20dec009824f027e04e4b6a829b019e0f2412c425f829245d487897c084b32df4b438b06849f04e409f96d500f2033c0098379049e3c4c1e4813f00f20de4067897522ea0d6cbe0424f85360ca412785610ab613cc360865f20e225d44cd93b312c5093e1e491a5070e0e24584413980f20dec067801306f204e40a6c14d029f053c1d48e04829b5cfc7938440827301e41bd814d019e004c297813f1d1a093c5fe8b2516ce2fbc5fa8a7d0bca1bfc398962310e604e2127c3c916fa2c1c37f94bb16ba1ccc2cc85a9071505362978079002604fc1bc8e8d0df63c4c8ba92d8827b0a6c0c490668273187430041358a2e4d0a009c3690de6004c09f866d2386033cad6807906f20d142f881350bea10dc2a88e591cbe3fd43314135802604e427f40138772093c09f8693026a033c1a2942f056a04fc03c813d00260a2c14391b52cbe1c8c249923503425b9209ac259002604d409f866d00f20a1c823823f019e05341bc837b04c104d603c837b019e04fc336825900260a1c823825f047e093c1a28693285e197432f82b50d0205341bc86f309e642943918747093e0fec20380c72402458c43c92ed022a1bac37a813525b20994c0841358e2204d413f94ae84b304fc336807906f244342978919208e13f414697f508a9093e1dc814d019e01e41bc813f06f619b40118259047e0d7c127825f050e5b3c36084f304c23a4c29c426184c21c6c21a836707fa09fc884982484b301e4067813f068a0de4009813d04b201dc8f495ed088e21e4b03839a827b033c03c8379068a17c409e835c86cf18141b34259802605341a2807906f2517c6c78293061a443409f837b019e0964bfa813f0cda008c067807906f60de41a2814d0026517c6c78293061a0964a9f85f10de6115426a84ed07e61ae472c85a71ea65c6c33183a308ae098438d84a106ce0ff423d436787922d12130d7d31e25096608c866d004617c4279975b08aa1af4af6815307f61c8c43c839b021611a472c83a30aa61bd410a87eb30220f1cac88732842b5f4c388414d827e052634782b0827f0ee40a680cf00f20dec10a813f2e7e052412c867306ce18cc2ff92ab16ea4524583413f84c208540a6807906f6033c27282590ce604fc3b88503107214549b48b2b2ace60349464839944a2cc45b99567251a062c5ef47718df622cc37d93fb0ee24b2ca278b288ee347045b544e5829a1bec067807906f6139445992ab0a2b5fc41de44e5819e01e41bd814d042a4fe4524850309ca0f245b945038df622ca272d2cb0ee1098610a814d019e01e41bd84e504b219cc13085030a2a2cec319d44f16f91456b9f8673277a2de4a278b368a0719cc5ba944f1665098603c837b029a1bec459814d0df601e41bd837904c20dec1bc870f247e47243674261a7f609841de44e580f20dec10a814d019e13940a4d73f247a5cfc28a81490dfa1cc49de8a8f16f22cdcb1188730c3a240a272c07906f6053406783790df618cc459438786862c22130c26111ca48fa130c64b135e504c5df4215868a0da410a82611072464c204841b049e4652130c14d00f20dec47a82610d2e303c5e88c090bca18041c3884284c30da406788f500f20dec0a6851504c223440a4cb751816))) (q (ReplayFast.packedGroup 6 0x2b32528c8e515be5ebcab64a3d8df617ec5d4821318162f7a516c05313f343340a8474d9452239451645fbb0120dc22b8c6f10a1e597cb7f8707046249540174371802604749ca85fb157a0dc49ca85fb023a2d044fc857117222e8493c8b8125064bbc08c85ad23022e2a2b8c013023a4e542fd8abd272a17ec08e89f925060464094927f170112063aa807084830d2c59341b988ae0a6c334411d8026090408e81b904ca17ec9ca837108b106e608e85fb272a06e424092ab150d120604492ab037a04648da872909024d4c6034481a39a46d41fd872328ee120222cd5cd079109069ca85fb023a06e4120833d25160de69558bc484834aac57641b9a556288a093d269159104760098abf147a0dc49ca85fb17ae2d8408e82651602049c33982650a1e16548c088591f2e5a2409b8379233d049e5ab954716e104769ca85fb06e22f5c5b08abf13e22ab451e8a5117fe4a0c556833d0df602240b588a90232049c08e91cd23020fec5ab94571236116426d917f16da06e412081490ae21d3430c8b6a97ff0ef45b84bd7a72a0dc42fd8aad147a2e1693f811925052afe1b893950bf627c4556928712f528f6009939506e217ec4f88b4d142b4f0c5564a09adca46aa4f9caa72d4e29324e6c6630da715b42ab45fb86e217ec36992890c962d0c9558baa8da70dc44e685fb00264a243258a1f13e61b4ca3492ab15220994955864b07920e9459c46d386e2192c50f8a150df61c243698d212306282250ac64b25562fea4f9c3710026192c9ca8a1f019e2d944f985ef0df60cf493c928516a225fc50a8595248a143ca7b90611fe9287e3258bbe8bf74a243238371139a4e544fd85fb143e17ec323946902921c2454683c92e7a43e250fc37102922dda2fdd1a5250604648bf85fb20ba149495594690df6191c0a48709169e2d8c52991812e7a2d6487c94ba93f7191c00989fb0c8e004c0a48af293f74aac0a48aae939b27340098a1f2512192c55f864b13f64f0c5ff8b84943f287c00992890df60dc451e859b142a2f5a5ffc59b0df628525ebc64b06e22efe5588a89a5562bda51ec64b0df628f436993f7179d1b4e32591a50da64aac5a846d387fa1b4c29293650bf645fa51ecab105622bdc34083a91f45287e00993950e124a2432591c52d2a1bec9e186cf0b36285619e949b0a0e5c248bf49cda5121dc450a8647143e28f4b9e89cc947b285432383710cda411c5bb8a491f1d287e0098af2942b1dc432383710cda1cf427e8023208e1a04348830d209a1bdc8d2872f0b5222bc0ff83cb2f6d280e372858a92630e8ca5d470b933e26a2357c5e514050dc600993950e121abc385928906e22bb4511833d250a26d41be8bd72f3a1a5a1b8c3710ce6606c5df9157087a42821b8d289234a1bdc5ff93950e161abc0098a3d12620df450a807d052a09b419e928306e20464b684a1586fa004c9ca979d238924c64d38a1f142a1584b718987128624c4af492b2947b469437b8bff272a1c2c357801317ae19b48e986810a1e269c50a85610e5e526c2d697b4942b26949438a14934f255c2b08adc8e174a24323864b0e1628044d38a3d11ca552a51ec647139b51a4546470b8e16269e35789cd0ce60df44cf8bbe8e173c4c94486af0e165f844cfc50f20be5e9c08795c08e17191c3258013272a1c2c8e2873ba8d22a22385c70b00262ffc1e28bd70cda474c340872f0b522a0c39d85612d22267a39dc0130e76269c9438ade940709143004a0180262bdc57988e58cda4a3a357c01317fe4e543848a0306fa3444357928911ca5f1c500807d0c920a649419383023253fc158973502bd239647291a528c927361928673289523960098add15d254d455e46af9a22280c1be86af139a192c03e8299064a51a447249cd939a280c4d6c37d135927364e686ae935b0c9495146af9a22280c1be8013272a1abc8e2864b25462b3455f832507fa5e5c51e46af802634445ff8a0306fa349495f8013135a4a8c18693ef0d5e1a0c26a965b236134965728d1d95a233bc5614d1194062f5e1be83332545280e5ff93951a225f545eb8bff1a22004c9ca8a031a3a192cbf54d1d93523c4a688cbff272a34445eb8bff272a280c688c66d23a61a3cbdd8f1299d71a94b1c4bff8026084c5d4939525122ffc605c59b236a5fbc08c928323892ffe1098bf317524e549448a052506255c56491c513ae1c1c9e78ad3087a16dca374bf384262ea4944864b0df610cc9418bdf8c965f9c5664a3d93b62afc48d8a3c939b5a9c1de93ed14e204a44e64bd780260ef449b93ec9407004c1de895f14062b4250fc9b1143e4a1c5744bbf864a4f1c91d82da97530ccc3369046974b4a0c5644b278bee445a032c01f00c918b63378b268a2717d431640638a26018a448cf7b11212e8e2cd968a972f143cbb64b2b80265a7a594c0c72f0522ae00990bc8e970bdc93e46378b4a1d2a1cac39111550186026806086eb0e5431b8374964f035cabb4b0981964d2a2d7c4090b5d12e607184b895f703b497f4a838b2a4c1c8c049ad935a2afa500ca0117d92a0693c8bc494b719cc9a68d3d279a02744e490fb27a21b9c110819b2379099615696f710e6099400e8021103228943739431237928963ba93d108dd280650f92791781174e37885d293930ab4437839d2c3e133476949ad95c2) (q (ReplayFast.packedGroup 6 0x51f489580571f3e570c391873f1e520a7456a85ea826751f41168133083a490c70286c0826719d4116947d225638e409986910bfe1c8c75b86c68bff19d4377864103ce422a099c6bd0d821c8c39f85ff0266079c89e43698cda197c1b44f9f845a0adc92186931f2f19b435f4919845a004c1354871a37a1b9c3ba40998b3219c4233891910e25efc36d86e50bae0262316d0e50c5a49027c9c5ad0e5d152e21e87072269150e2a1854b046115062a3854104613e3e7bd956108b53df606f93149ef712b42398fdc9ebf00d48b44f5581ce3eb481282b908e258027a2cfcd0f9212ecb8a93549e570b642ff4f1f890a55e2788d58b02864f2c34e4e97854e0b7a506d597141a05cc0b78cfc9a473a5c0e94cff9a4605bc0b98cfe9ddb4b4c2374eeb898e1a72769d6db12913b1e014801d04d53b1673d84bb1d053afe26585c4928b10644a2860a9d630f44754d7912ed53a5e0f1913c8847029400e804f084535966b289489d1b19bcac14d65931a0554b1680ab1aca24d2731d6e51b811fd633a88950fea57fcbb34e5f8bd202d2717c04f2915381632e865f2b6915ce28485728b9716b42e54577899215da6f1c26b275a525a6e9d5dd1ebd37063368d2f0d7936ee5e48129144d363e5378129139529160038a450582374a6bcc5f5033608844fb809d1a79352e4e5811f1291350e1f28fca970334b45c04d3f8b46052ca85967e9a5b052c20d967e9a4b466c8ca4d2180ae0a52688caf50c8a2bc267dcbad07fa2f42606c14307e1302e029826a97ff021c0de4bf3883647325efd51b24292f5e336814c9743605433484cd0c552e46155829c971734bc2504b81ae224aea5b0cf9f2d0a4c8a56ac01d033a04cca7649e393c613cc56a89e3019e0ca4957868d16b3197c3604ad593c613cc56a4b4181ee4eea56ac0cf13c62b54338802380461a4c348908295ab43c456a440d8ce210342329732966317dc90a4b27a03a406256acad513c617e49448f1302925eea56ac9e300f219c406785a503ee080cb0191cb1a5e11849b884a5013e34bc1e0874d2df52a262d2809f2789278e87889e315123c4c06781fb04164a2450b8ad49627169404f93c095ab192c38485f924de157c3674abf8556242a544c0cf040e278a514c26b045a430a50bd51b05611a2617b8688813319c47aa8663222202644094a0783360e7a09ec13d0cc5278e944864b140e278c7894a1188ca00ba503c5f9019e4a2432594d12fd23c4a4f2d00b2a99276e0cd98148ecf2464372876684a745442328252853b1664974829c907320e4a714079819e083403c470bac4208240fc8d2e80f3033c03c873f0cda0ccc8e992350d2607e4b724079a512191c32585f913b63c4c3858079247d278e87889a893b708140674601a58e18024ecd5d30aa527264e48fa88c0b546c302491988ce55ba46cd8030abe158456346058ce2485433182b30c091d9e2d284671a8a21c40cf97bf0ecd1456ac090fa8a0714542818b1290d3168c28794cf2d1210243a6c74d244d1cee2d1819f10d2052ca858818882f574c0b4834d0735062e0c5926c85db04a41ab40cf80264a2420b82ed019e17ec39d88d91232514c52849198c964aacaa548d98e764a24325841715111cee9448417019e191c32582ed0bf62ac45b9946914aa04e61568a5102721a6a20bc149019e4a2432382ed0bf61cec20b88d91c0624649558bf724f243c45e5491994522844a1a8a1691b32bcc56a8e0327a62b7a20bc4f30ce2165c23383752d763df424f8417019248048a08919285d1cee32385fb155e13ccb01946914a60ab4528885d0273144c54f40cf93c6236494482ed0c9617ec4ec80cf0bde04e44ed864b25562ce209ccb0516f623ac1d68b5b24ca1daa067c2ed13c64a24323864b0bf617e40678b3102721cea4f1c14905da17ec94485f913b2236438490f90792191c5818b7711d62d642339071169e51d493c8a532cf62d8a4ecc8d9251217e432585fb13b25a544f289db8c965f6c87884331ed9276632389d91c0605245148a1113c6551c50b49d98c8e119ca3990711452281c8d2855b2c32285a46cc5fb05da4a24325864713b223642fc89db0c8e380c0a4870921f22bcc56a942515bd276e323864b11b2119ca39907115e64694b0c91b093b3276c0a489d8953f0d344fb48d995622a7c09c88d925192946156934d1a7a144c0509141255a0c1c57d485d855a50ba3a6c2b525590bb600986fb0bf643c4176473b8c96191c42e8c0c85db17ec944864b05da1cec3a68a510c9617ec38897db13512946323864b2ef11d3615c8671078a11c42e3859d0e82174c10984f10e5605542198c5b064a313c07383172c6e138a39dc73f065a4292176c5fb157e43c494486470c9617ec39d874d28f60bb239dd2890c9617ec5288b272fb6191c325873b2ae10bb61768bfa964f26a48d24abf8bf619c45f984132e723f3c67d4a51a8f617ea066c67f0b2e119c06686db0db216248b68d4503de1a4c69790210135287e3a08f1f10350dd6233877510de1b941ba45fb8bf217ea34dc2ad107e1a6ca174a018d1e58822fdc0130bf527ee1a983590da204641c386028bf70dc4a298a01078a17ec4fd8a1e9403280451ed45306e128062fd864b140227ec5584a018bf628f4323864b14022944ab88ae1234a1c2c2ad837d2f3a) (ReplayFast.packedGroup 6 0x5932123c6e50dce045a068c0d104be0f3c0098423048e2abcbfb8aee848f004c21182470c8a149a11ac273046a50ba293d2ab1561108e5798af70c8a2bb212fd46704be03440098af900264aac55943cf84fa4e521b7d233127109b66888aea84bf004c12f8af30df209f438793952f95097e009870901a20a0413e83bd272a0e0c12f8ae7019e081c7c397e284bf004c9ca97c9238a19b4323904715ba097ca3586c084bf13cc1b88f87024d091e556933f15d1034613e80d100f24e544d340d19e160dfc1be828104fa09b40098af10e020f3c5218a3f04be03446a395d3073a2a8456a836e81a3004c1bf83cf1e1609b4068837f048e004c1408a4301d60f6480984230a4d097e13e828505023c2c1be837f002625745218a3f02ba0f3c12383d91022097c13680d12026383c293d0a51a22269a068caf903820e745508343075a034212fc527148a097a408c01312ba057451f8f0b1f9e20421b7c34306dd2b561d68af8848f004c1bf8a43147e0f3c1be8f0b05020a1413e8d051e1628fc216895d078a3f3c56a816d048e2be256acdc91bae0aec6ed4247966a2d041238ea115aa384a5a0ceb915aa386a59ace6b1c122b561d695d3073a2a82521cf0b050209f485349ffadca48d24d3c37f00262bac37d870f002601e41be8281238a19b48238aed134e4692344c64700f22dcc34483c893bf1c2403c83829323020c8824947ae4a1f2a468c3e508b921ce35084de9073363c51f46b5842a395a2a3c13d0b1110d639f8f9687ef4d4421a8f6a87d719f42f48611055a438c468876b10e50b2e2ae91de826708fc9ca41118e6e1afa068c6ff06dd01ce33a814d0b760fdc039846f28fa4e5406580d5099a251c6e086c1059604cc39f976480e719d40a686b50d82196c306868f00e608acb084073829a1ad4360865b261a1064039867507ee053435a86c10cbe196c306930d00ae4ab41fd84cd0d261a3c8f187370d0222dc2dd845710722cd406891cb275e0fac0888a4287d719d40a686b50d82196c30688b7099a0fdc32f91e30e464c34347869300e6015c2dd86810e6e08fc9568839166a472c9d783fb08ae1bbcbbb851f0b163e142a386eb06760fac4ff835313210fae35a814d0d82196c33a83f700e619d430691e30e461b0434097770a3e0fac2c540d1829a16ec35a88b70d821a0433a83f70cbe478c39b865b261a1334347860d047e015c956869300e620e459a83fb0e46115c9d782512eee4ff456a858b0b52034439a89ff1322277c7898a9293bf515c730499193be515c52040d19636290c0688990966b0e0c59a8ecb14923b9474086231dae0a5a59ac7eb0dfe140c39848398cea1834986805723c61c8c72d8de104ae162c6e1854729e20362039c14d0d6a1b0433a83f7099a478c32d860d261a16ec9b9865f00ae4ab4349872308ae20e4974968103460434697801301b603f444a8675261a0fec8f18737116e1a7c8548ea9043603c40b5807314862c6c4c8811101a34eaca2b80d1158504464c8959f28ae27fa039cb3500e6044468f8e8b1b2e40ac74f411182222d02039ce151a1e38640394b4199e235340ef807282232d046da8cfd1c4a00ec0884b4180b6077c0b080730f0e346c68584b11ef92cd66ca8eb51c4e3bbc74e8ef100fe0b940ef9736907319d4bbb860c8d6b4e5435a857f1072490c37786b11e4920e69ca86b50afe16ec9b9867507ee20e2597c92712720b244a74839a88e5dda35ac6750bd218342f4814d0dde2cd43588e910d69140e1d685032ea22cba3f5c83930211ad60a68b350d6a19d41fb96930dde4bac2dd87eb261a015c89f852f047e0c3400993af05120a1c5a08a431322519c68a82c913ff27fc5d64d15859203425a0c69f0e1b34547668d831d921c347654b358cea0fdc2f4947d0cca015c89f92428fd7170c265904c8b77053433a873d23c61af480784cd0cb64c3430687af00ae2d042dd87eb04a24ff20a6c4c10bd24e54a3e87af07d2015c59a8e05029a51f49ca80570bd234da702ce5b1bc134de69b9141069d34de377825128010d3e117834e829b51f459a814d0982340c3d74b358bd251f49ca814d04a2110c37084c10f5e4cb459a858b0e465b4cb7281670aa12cd60868550965f27041d6896e829b2cbc9ca85e90cea13f428096e51a5e0534b6992b70e7e04cc10e4b2f898251f42e187ae960703aca2a45ff80be021425a876e89cf15542a885171ed50da674a87072bc608cc1b489e31a6d0da62888b8086c30cbc9dd4215826619dc2798a8923222462099c1331232012402b96550266246402b94cf06c20acc1b4946704290da639f81f90412398a10ac13312320d84159804900ae08543918fc703c65b9422a421582662464029804f06c24754010836928e617fc159804900ae4dac37d84e7052e0cd410a91cb03ee28262768dc08bff0d8415981331232015c2ff84e78026139c1c145ff82662464029804f06c20acc8ea804900ae008411f829b09ce562c237947326420c3416183cb14ad139e0fb8a0886c33e7c39181331232014c00e83611f8e1cdca4c81890e7a1cfc14d84e7071f0d0c1c744e78bfe052437d84e71c0a2cbc9b48b3489cf2c0c580864709cd38161e4959f1e2517fe58392ab167504ce3778675238608b4a3e8133088617fc159841d2c0e5b922ffc133045a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x55cb0d80d503d256f47a68d12862f176ca134157843e26a47a7961a8093001473c829716ea05ac73a8e850d4e0a44740804b0026135464381e50092372c0ab86090c0e09449d784192ee2043418b8401043e3d3c45b84339352586a200c4150b3e53b218bc16b0432101c562415783ca001473c829716ea05ac2228e7b095e39d474286a70522012c6b580e102ae086410b85c7078a3eac3f187b92b1e0c5c73982b91231055e643816b000a39e40098297052201240d98d6b000a39e473a8b7502d60a5c74286a7088a39ec2578dcb0076023c238829122d639f41f4972b14b246d2047c0e1200a0232024c445009604145ce8157284e150c2d740059ad60014024830d1a0e016423c803f01c205ac125868721261d543ae87570b8e1d843f290dd1016137c0d982b90d3e40d488f81d51cee5e0446e82c2809300146838e751ad62b9c23c87630fb21f844059029057a3a1c739865f234239f2002cd6b08f200fc0028049008e39546e58e850bfa023c73a92d726c61d8c00b8400811f11e401f824b011e1f1420285291d01023e23c80e102d61d8c3f090dd09ba06cc0da85c719d238ca002cd6b08f200fc0708e85000a0a2472a85fd011e3a1c35088730fc21f143fd84050ca2157c740408f9d0a00141258d6b051239540478e330bfa01a423c803f24623a0c219879b0f8a4dd4b1a80171cfa092432f9812886711e407087630fc2437426e81b50b9205d2125c4b309623a1c9188e82811f2dd40f1808f095612cc79f904d209e0fc4743408f83c63a142fe8479007e03840b5808f181e43742e38763206a1e6c3e281bf26ea10146e58017024a092a047c1e300260fec26a816b16ea06cc10c85c7174613749d487e11b961f140908404800b3a140098d6b08f200fc1fd80e109aa05ac5ba8e7505221a9c0028e3303c633f426f87df0ec2437404781b305720af410c82171ce62e8c3a089192752478c2198dca99fb13540b58b75096612bc25684b11d0e39ec73e8e8307de097c7ae865309510016353847901c205ac5ba8cfd1e6e40a427184df1cfa3a1c2e384ab096218ac7418e771a2e3e9418281b3000a39ca67ec479007e03843f087df0f8a1d8486e808f036606d415c82bd1b9639cc0aa89190a4217e42024b9197221f0200cc2892496395473980430bfa089c00c4cf181023a1473a82910d4e3d5426f82e905ca1f7c73b8e730f1e08b416790bf1efd0bde23c90b8856f004c0aa408b80fe0adc32f82b91d0e022c17b8fe298d7004c0ab4c5f82e63a02607c4792a86437222dcf750ada161422d8e7c980360740b987a31b952fd62568e7c97c3111473d4bc989ba3ce4b174b918f9258ba439c4b310e52dd607880f7052d1eae3d5876296e739f45a0c3e508ea5c9a59acfe126712cce3508e8495e3341cbba8e5495cf1d5caa64ad5888a341a564c1731b95299e93582bd14c3197c739468d98be1caa28fc0a324a6147c233867f1a8a423433386e50dce1b6436f82a714c21a348fe83cc923b24740e9486d833e0ab44364a4580262b22521c3a50791147e0ce851f14c1289e0f4913c937319cc17090a7013a2e4208bced5204e4eec35d8116934f4efc57a468d8b4a1a3478b858887730f2c1dc81bc90db59944364343a322573a18dc9a706360d0c5ba49a786360f245ba467d8e42025cb7344a19fda08fc1e390d1061a0a6c53343438752303a18dc31b06862ccc33e83b5076e2914250867d181e1bfcbca4933865a34c4b1084c721f603bc7d4467d948a0c6cb10867d148a0c6c1a18b33055a1a4c916467d863634c4522431b86862ccc522867d0636461c156961f10de144c1ce84cd1e6a49ea18dca4506862ccc33e831b0ce60ab4b0f886f099a050c79a976a863719f41a18b33148a24cc152831b073a070483a49338cfa0d0c5998a450ce6461c15686e7016919f61a18b33148a0ed44998c010cfa0ab472f493386862ccc1da8a450ce60ab44d380b50dca178c37385f70bea0e7c6bc801315e20cf4513860307f64a1c1ab89b927ae36ea09fc1a7027d0d0e522834317c2004c57889331372303caa38bf50ba654845e44933981e0d0c5f0954704262fd21a1c3431792558c60743439266303c56a835106860814b5a43438686290c5224ad58a420d0c5228dbb181e290e1ab8a432d0d2a2e3778e8c918716b495888c30e5d2916545801315e2291400987bf15e1245634089152d0d2916a348c0094870a6c4d3c23f064a429a499c01315e1226644c8fa2902328144f1962c8e1b5cfc4f195cc8a4f0c24211cf0b01690f3e2a785510a36421219ac01304e71cf42f08273042207fc39490470642108a139c73d0bc2167c970827306e2164c39488af02aa0f3c38690472cf60cd419083330896115480993bb0aae0a3438e962d1b7a34346ef85271bc91c36268844a8a4f15bc5c643cf8e7a17842cf88af02aa4b8413983710e52411c19a8333042e07940f383cf08a60a0c146871d2c5a372c6ee836d1b650f3e39e85e10b3e1ca482383350666085c0f2967b25c222bc0aa827306e211144028d65070631aa139c73d0bc2167c45792e10d3e09cc17f8fe901ee0f3c02b852702aa0a2422984d107ce4eecb958933050e085c0f281e718d644fc220870c8a4f07fc13980f705fe108e8288f84879f3874139c73d0bc21ca4823425f8b0a) (ReplayFast.packedGroup 6 0x112473c81bf088e13c40098e331cf6076cb1894cf0f96508ca0b878f01fa5a041348543031d00660028e7f02d6112473c80191ad6321c0138dcb008e111c0098e851cf60f8404580bd036606fc71994cf284603f40828e0b03ae05b42b692e9031e17ac83587910f2a0f1418f8fe10f7239d421795bb1db205be1828e7282db001473f8551098a3d8205ec15502a2042c29b408b80261ca40e6909704363da40aa81e716c251fc29e40279d02001473f84491cf22dd408c816f1c1607947a494b52e92009c39185a5011639f47e984c12ed20c8cc11408b9d0200646b5816b08ee2dfc7a084fe804f05ac08c8e8102de382c7a480192ba6074a00cc0051cfe009c0e58dcb003211c424484951cfa39e41f1808b1a0e111c7408e7b096a4e1c98187c08117009c0e5808a809314bc14a4019804e072c6e584130092009c0e08e330102072c6e58101039e001473f816b16ea01142249601088e39e4ba48e811d0a39ec294816f00be0f84705801903ca524473a92030a0a055c26386a31d0d012601381cb1b96073c0e080051cfe321c2ef90811e663a0479581731a0e011448b8290804f001473f816b16ea009c683804904323a040b98dcb09e23c6a024c0271a0e01640028e7f1eb239e40b581d503c607a40f381e51c663a0c73b8e0b010205b46e5913b1e3639d4238848901c60ba473e83e3096e1db47ed4027800a39fc0b5804522ae004c2788e8116c205547a48dcb02de382a002c16b16ea00140d78049004e341c8ab87a50b3a3d74192821a804f01240d7800502d62dd401382190b3a3a0478c8ac8804f01240d7800502d6079c0f280271c16086c0b690732266372a024c1af009239ec257800502d62dd431e85c7004e085c16980b30b6a05ac5ba81af0c7a009c10b82d3016602f43a083c5190e001432682b926ce0b6416b8e7520362bc2013c1af000a05ac01391570f4a1c7487893eb002620440aa8dca804f079401342d38c7a171c0d780491cf612bc002816b16ea321c100864d1a0e039416985b5a026522c238805109ba39e489487e085a7321c5ba816b000a06bc31e82010c9a341c0728741078a012473d84af00be0b649b38e5505a60b5c2da464da2ae603c3d2463d835e012473d805f000a05ac5ba8219043607540f181e903ce0f147198e831cee020431e87a520ca0ae4c008e748c7b012473d8b7502d606bc10c81e51c16078c719808103ce39dc0ea8f6904363e94257805f000a341c072816d1b963c6c7e7913308e230c473a8a7905d23a1c3b7869d1fc25e1a0d7c0050396372c0d784128c13133473e45b59cea3ebc73941af800a072c6e585b5035e382c0b78e808b6b001402281cf0092321c24e912707b6428c48b449d9d0a0f1473d84af00be135473a80e70d4e12747438ed90d8218f47b787b30f761ff43ff864d0d12193a24ece75038238cc04081cf03961a9c24e83d51cee07641748f54893b0a4473a80e71b9638cc08081b3190e0f747958f5708e23a0c0ed8cf0835f00140b594b50e3a171c0f280130396372c0e08e33039e012473d84af09aa3a048da94a31d0a112c24e8fe10fc23eac73a8289035e04942af8ad90b5e52cc76c831a8b5f48c42da8e830a8715bc73e449d9cf658ac2188e7d1ad23b620d7ce8516ea321c9ca81690cae387c83681af014630347434049800a05ac5ba8049008a11140098e791d0201846e5816f0a52382c24e81c1039e5d2471981010a8652d438e85c71c6606cc74284d516ea321caa4854d087615142a48437232e1aec74185e109621fc439e856f1cfa3b0498c919d035e22aca5e8e868a8700145ba816b0092004c0308dcb1d0205bc705849d038238cc04084452e92079473c85291d0a083421d85490d76413c74182e31cea12c40ed85c90d4e232c7aa449d83ca004c0229157014a2d848a393eb1021012600284131b963f3c02681cb1e36341c024816b16ea009c0f2910b1e8e287c10c441398be341a200ceb7052d01260028b75190e0124045cc5f1b9501260b58f1b0396126c24e936703ca6072002c08b000a009ec0e8d06800b10040f38e7703d23a0c0f18e3301aa022c705805b0092001473c8d6b01c201fc0b582891d023a140098e55088a05bc73d85431b96009c0aa841311f21ebc73e84751b11009e01e80e1036645ac0138a611cf910060458e0b0092001473c8d6b1d0260746838e85088a16bc2008e768b5f39ec125805b01c201fc0ee85af1d0648c47438ed9166a5e3a2d7ce7b01c201fc2e485430b6a2dca2a1ce871db21a843a5440185fa1e22045c1e5000a39e40b590ad1b96022c740817315a9022e6b581e502d642b46e5803b2ba638cc0da80490496038473d805f011645ac73e408b83ca05ac8568dcb0076574c71981b502d203f4015801d00520c5c73b81d91f8a39cc17c913f01150c5e1e883071d6d012e17f84cd0d75012673a80051cf235ac070807f02d62dd46438013052e012c7408e8505221a9c2228e7b00be12bc0248e0b02de372caf8831702a20554014810714b210647198de303ae0ae44068fad1ce60ba41688e7703ce4d9a18bc0051cf23a040b78dcb088a39ec257805f16ea05ac74286a7002635ac64381b3037e38cc0eb880d1ce608b42d79417062e36342388f51011d0c5e0e680132be2182430393af082a1cac10a83171352)) (q (ReplayFast.packedGroup 6 0x145ba803f01c2037406f8e7f1a0e39d410381fb051213ac7428e55207217f4c098f3f272a250a01fc413018200fc0d98005029a1f3c3b28141011a39ec23884771cfa155c2b681bf1c66075c3d0414d800a05b20a0d62f2c6239fc2ec8e82818300140a080c1029a39e40ee82a903660fcc23884891ad600fc2158d07088e05e473d8e0b08b602343b1875f0f0e3d148558e8326e638ca22dc0c1000a0aa40d983f308e207742448d6b029a39e401f842b1a0e111c73d814102f2382c05b90ef0f9e05b60df8f6502d910ae88380dd22310fce06081dd09822dd428282a91d0a07341f98447284e07a409543f389822dd42828c87263d0aa60ee80c116ea0aa42448f188553050415482d79a0e0ade03e82b6855335ac00291070ea63f3415482af820a041c16b42a9828221ec121c013271907761218d6b028207741488243038d0a4608280132e51090e742814103ba05e40a68d071cf239f41f180052236037423b81b3261617f472a80531e8d077673e814d1cf23a140ee804d008e014c6b58d071caa17f498441dd9c1639f4060800503ba111c73d962b0f9e3d948558e33037e001406084471cf658ac3e78f65215638cc0a081812bd907767058e7d029a39e40608141000a2dd468384510072130c0ee82190ea63f348558e332752078c7ba9143274e297c39f90fb0a0a0aa43a342199a0e001403841dd829a39e400281b32236071e0e58d6a829b03040a0800500aa11242218d071cf6071c705814d1cfa0064b158d6b0f9e3d647b281c502d905366838e7b04862dd41f484c10a0a053421341c78282041402a81c6818305041488e7900aa030408281c782ee31aa060ce0b1d02077473f82911cf2071c06083f31d0607a40a0800516ea3a1422981810432087c00988f3039606fcaf88d6b1c66417c0708fc11a320b8c76c84d301b1077673f82911cf2071c15780c1800a030405b84b3095e12b426b84d904963a1c73d8e7d1cea111468390b50eb61ee4533831320fa35aa0e3c2911cf239fc3d18e0b038e12bc73d844504960a5a0e3c3f31d060a4473c80551cfe05045ba8c87055e39ec21581dd03ae39dc7198107037e3dd48a193a7038e4d749d4856d1ec6556c73e908f207611d46b542af87e63a0c0f482911cf2015473f800516ea0f9c22284cf1a0e039406c82e31f8238cc08381bf22864e9c157802e88573a0473f8005000205843a987e70ad210ac9078d0688570fcc74181e9052239e4740814116ea321c0c08e850432087c00981cd2be2152c4b3977c82c31f247e6842b002a0582217c471091639f42568f0287e70fcc209c7a31c150fce73f84b11d0217242178d0708260fca217c15d0b520a4473c84450aa10fce00283f28827077c0028fcd0fde42ac2d88e330ada3dd21f9c0e521810a4673f83f31d0612c474085c9000a2dd41488e0b0826077c71981bf1eea078c2b682190b6206043f98d070eae5b12209c3f31d063a0473f82911c1617241fd8141000a42ac3c58f650fda1d642b496c51a0e0604742954928fa5eea148c14116ea05dc0f2817904320a4468343f387f639fc0a0800503d20fcc705841303025a8c0d981cb037e35ac71990dd22c242aa209c14107f60fcc7058e7f000a341cb6287531f9a1f5422d816c87e70fcc0bcc105008e05e4635431fad5e58ba16ccb7508e211e478c8d6a85af05b47054291800a06cc0e5911d1ad5090e0028495090635ac00c8e7c82833a041488e7f0a4200145ba8243028243c478c8d6b1f0a10dc9ac82d70f861d6488381811a0d0b5e0028c870aca159c2e483710a823a0a121c29121e20b5c20484190a6a14cc02a8e851d0239fc290800516ea1c6418f84131cf6114c257801302a22e6c07e81071c1615449098e3305b2075c12197411cfa3b64169964d1b8634ba209cb75206635ac0028c87088a341c88387590f86159c2b280cf0b925d1c74186731e5d0c7e38c829121e20b5c20c8e851cfe001418f845329fe10ec16c8413048639f2209c71916ea155c9058e851cfe001414b96031e6a4034743431f82761c6414890f105ae102420c80551d0a39fc0028b75088a4b0c16c82431cfa0c7c902846b01b2580c16989eb136d0c7e237964d01aa42b42a8424388ea090a16cc987131a191c4c442d79d0239fc0028e7908aa216422585571cfa11cc4c285c91d0607a4a6796a285a70b4cb7089b285a7191c966429185220b4c73e8e7907c61484002912503a235ac01f847707fe1f043e387c90eba58ac8838e7b088e341a169d0f109820a4442c846f07ea155c0108537190e11440c0808a852343c45ba853308863a141488f290982141409581e911f207ac796412b8d3e39ec5ba80d91a5e0b8c7438ed9097a04aa148c4491a0e43c42218e7b1cfa001400c82439e3635aa0d7c2430acd05b68558e32817b006468340279f82382a00cc3e5096a4c148834005800a341c6008e80800b001473f816b089200642ee802702da14fc0238013017905b601380051cfe00642ec8e831d02112473c844709fa1c747428e7b07c258c43e58799002605ac0aa8dcb158a5c34325962c804f3a040028e7f089239e40138dcb0a520064b9c81fb0bb23a0c2e38b75088e13f47428e7b07c258c43e587cf0f321f0cb86856326d2192c32b8bc6804f06cc0028e7f0032176474185dd02d6) (q (ReplayFast.packedGroup 6 0x3b14afe85b11d0e07848448e76802b1d14036400b82ae0a5c0ab812d0572341c00a816d00ae00446e5808f020238cc07f8e0b001603f40958e7f01c200ec0028b750856441c23884750eae39f41f4919f04be08b47418e730962012c88f8e871cee07844c841578022372c04780ff1c16040471980fd03d6055a0b6c0111b96023c07f8e0b020238cc0f580fd052a055e03e8168825b341c0028f72811f023c22980111b9600ec002801502da023c68391070eaa3ee40968351025e14843a9878d1ee60ae4215847107d213242ab82950d2a181c14b866f0ada00446e58b752bba03640ea97770b06068c719408f802a111473f80151d0205b40088dcb00760014047847102ae04bc3bb87810f1a1fb40b78e83030317242b2416f87d200446e5825f2cc638cc2b6858303b20fb473b41579cfe0384095816d002a0fa473d84af011e11c429081571d0a36340088dcb1d0214940b786a71cea0a249ca416f9cfe39ec257816d01c200446e5803b000a2dd427087e10fbe3f843bd8fe70862203c0968ed90c2e187c00b84cd0cbe18ac36a8e731cee0cfc17782a282af14842388e81000a2dd42e385c909b63a0c68b81e904be0b8c0ab8e3302fa009a047ce7f1cf612bc740816d01c200446e5803b16ea023404787630ed23f843f284dd0b923a0c2188d171d0a1a9c76c82ff1ce905b600a80050022372c01d8e7f1cfa11d42158d0722d62f8200ace7f1cf200140088dcb1d0243743b1877b01c214a4864801505ed04ae73f80e10022372c01d80051d0204ac73c852921ba0bdc3b180150fa104ae34f8e7f0022372c01d812b1cfa11d4256808e825704ac740869f1cfe00446e5803b000a05b474185c90962481c56a416d82560f9c56a81598022372c01d8005220e10ac238855704be15b401f8e32825739fc34f8e811cf612bc0088dcb0076023c23a8e7d08e2038400281591d0615442e492071a0e05f409541598d3e39ec25780111b9600ec04784751cfa132c0f48158825739fc7408e7b095e05b434f800516ea519c742812b1d06172427087e11fc21fa421885651db2148426683352d4234bc497969d2b7904ae26581f3025505b62a884cb2cc6170c0acc12b1d09054e2458b75206600449a78b7509161f3402883e92b0e109a0a6d6a10c65042e03f80111b9600145ba80ff03be3efc17193ba807f00446e581b502021d4c3aa878d0ec2063c0088dcb036a2dd40ed81d91d0639dc26590f71d6e00fa081c56d1e51037e07f85b326a903060088dcb020212ec00287f10ada3ca473c80bdac62543c864405b96ea13847d586a11cea09c47434055ad8a40747bd40118826015473c80050022041c719805b1a0e00e486b821880b7004406080550216206c0b6401180b638cc74080110182171c00290ab0f163d943f687590aca148416b80551cf20044060800516ea5b148838e7f1ad6177c7d38f191ba25ca202dc05b00aa39e400881031d06077c7ba914310b2037c0c08d07017a39fc258814c817b00448a180551eea216406f81811a0e030410983850ada078c05e8e7b0b8e00145ba8c8709864eec171815321663ccc6b5807f220e03743a99257268a39f425f86531d0d054e17180c10b8e001402680531ad6395403f910701ba1d4c9a28ff1097e47ec0b78e868207015400880c103de4d7479093851eee39f440d856d01be015473c80c10b8e17640c08e7f1f1e341a06fc15502a6014c7b140bd818202f402a963a817b004405e8d6b01be0a4470540df82ba037c5ba8011017a35ac7d3867f0852015473c80c1000a321c2a885b70b7e117c2eb8e33063e39fa05ec0df018202f42788e7e81bf2dd40088f191ad602f473f842901821e8c70580df0bb23b1206fc0111d02015473c80c10b8e001487787cf1eca1f0c85585691c660dc40838242817b015473c80110182171c25782d901c22f22031c005003101560088005020639ec0318e7f1eb235ac02a8e7d017a018c06f405580c639fc2248d0707d2120c0088f591ad6015400291070ea61d647e687c3037e14842139395055e095c0ac41bf9d0203042e380050ac9018e08184d508a6040c031816d80220ada031ce7b095e004406085c716ea05b41f480631cfa40cc6b580e1168105b62908e7b1d0212bc06085c7000a15943f387e90f921f84b158e7d284e16dc265964d243611c46b580e109b9040e56a8103088639fa081c1031ad600cc034816d0182171c00291070eba1f940df847108ea39f42648557038e481c34f81dd16663a1a0eec3e70b8e2dd47428fab1cea0bfc06c820107e227dc14a41c7896216dc74141bf800a441c3ae87e501ba03042e384dd096612b47438e7d14ce092c73a4103802200147ac8e7f088a341c0728b27020505b600880c10b8e2dd40b68d6b1e323d640df8e7e820700447ac8e7f16ea3c6406085c701ca040a0dfc005088a341c072842e82db041470581071c66001422290d91a0d053600880c10b8e001416c96c5203a3f72008c011038d05062248d06820711c42458bf509b900fe73992171ce9004600881bf1c66104c08181d7000a416468380050ea6441a008c03f1cf206cc06080050282053473f81bf1c6611147428e7b095e1e8c70581d702060044000974105c645ac76c86092105053601f84491cf1050607080df889239fa01fc0870182) (ReplayFast.packedGroup 6 0x1ddc3bf87810efa3fc43c687b90f8e1d6468b840507fe5b1417185f9002e341c06f8289123239d47398e8501ce3f5c35383c90629037e008803b1ad600c4245966d1cf22dd46e5803f1c66040423884891cfe02fc05281b3000a3a0486480410a521e043e384051caa17f474240bf8022372c740852900820014022804f1a0e3954b6287550f323ee49c38405273239ec122893f015715240c34031899600446e5803f1c66040401d8d6b1d0200145ba80bf1cf200c405580a92c0206cc0108d0721923f7c2378777016615b486f40318022372c05f8e79008200fc7198101010200ec6b5800516ea0ae40188045009e341c72a80591a2e0b8c1538e73044e0a7c3d687570e925b1403683e11cfe012473d4031817e39e401880111b9600fc7198101007635ac740800516ea029c0d990c90eee073c0d98e3316ea321c0338d17054e39cc87f903f1ced02fe01d81531ad500c601f803b1ad63a040088dcb16ea037c2c0857b006202fc2948e7909161f3402881128063037c2bd8581007e00ec6b580111b962dd401880411cf2122c3e6811394ba599205fc0111b9600fc7198101007635ac0028b75017e1e443ab877b022604bc73c81b31329044e0f48b751a2e037c26580111b9600fc7198101007635ac7408005219206cc0898d072d8a39fc24495b70bb2440c1918504822701143d29157054a118c085d141073d02fe0f48b751a2e037c2b683850022372c01f8e33020200ec6b580050326064405f81d703b206cc7058e7720a60bf41da8e871cea56dc7ad821d1cfe341c2e386a5240d037e5ba80df1a2d040e5c8938681bf00446e58e81007635ac265921b1cf214a402095d5070a00fc7198101000a2dd417182b31ce6037c09787771fe243fc08182a11cee088c11382b920a63954792939a81bf00ec6b58b750366037c05380212c99037e01f803b1ad606cc23280df0dce45046c08045009e0a3a06fc2b3074246f417e8e2f0f4a0a3a058c01d069a46f4052403f807635ac5ba803f1cfe02c474184cb0b0a07bc06c82e301be06cc9ae81ad003a044c05380a5230e11c415c905305fa3a1c73a84b319d5037e01f8e7f1d0200ec6b580b11d06132c2c2921b1cf200446e58529008207bc5ba80d9000a037c70580ff21921ddc3c08ff10f921f1cb178e7b0aae11c41ff801702060704b38410385c60e1415982a31ce5037e0588e83007635ac0e09628816300ec6b581c1016200ec6b58457007e39fc0478e810022372c0029157091639e4b36852900fa24aa058c03b1ad6115c01f8e7f011e3a042e484b10022372c00281b322ae11c42458e79008214a405884dd0fc21f143f48405019e15aa058c03f1cfe3a0401d8d6b0366115c0479157091639e40088dcb008211c43d285c90962062400280b1015e039c73a812b059a3fa47058e731caa089c38d850b0af1023e68380e5009500fe01d8d6b08ae2dd46438489007e3a0c047857f01be06cc8ab90431a0e012c0718e750ce6449c79993a681bf023c2bf80112302321c5ba803b1ad600fc741848909823a0422b8dcb01be455c8218f5928aa341c0258e7906e2038c2948a0b1cea19cca07970124b5037e01d81c11ad5023e01d8d6b03824d0201fc4890b0a07bc12f802b004217d40d880a90ce6462c2eb8ff480773a040088dcb000a00ec68380dd220e023c71981b51fbe00fc00581031cf1023e01d8d07000a3a0406f8e7b220e1d643e187550f321d4c3e48457011e3a0c0088dcb0b0a042c7948e790a520f848b3856726d25c32085c4570076023c74185851a0e3a0406f8e7b0996037473f800b036658a47b0812d1c15037e22b803b011e3a0c0f48b751a2e132c683801107de037c71985850216002c0d98f15035606b4b14801d02260acc0c395d1022d042e2ec937281bf0fbc0088dcb036a056201dc03b088e00ec22284c9010e00446e58e7f001606cc0da8e3303c604ac70580df1d061b142c28f430b89037e07084b1021500ee73d8e810022372c00280df09aa112473c8e850a5200ec705817d02623a0cb1887cb1f724d1cae98e32826305f42ec85eb1e923d3cba4899900f251f44c9403b9cf60f840088dcb0a52017c01d807f000a2dd407f81571d0607a40b690ef22ce02fc76c813121aa204c1a08e73044e0d4a0b6c5290f9e1f0c2e7856482af53547b3963081bf39ec74080111b96001473f800b01c206cc0da8e330256382c09693731d06172406f412d8022372c0028c870b8e037c74185850bb64d742ea802b2146593206fc0ff095e077c7a2974101be1f743f384e127f615a2095c1e32c523d6c7a4810d2d1e471a047cd0701ba012a024c489088e341c07180491ce9012e73e804b00b7341c7408e7f0022372c002803500da1d4c7e694d51c1607943ae87e50b9212c4229805b1d09012e74080111b96341c01a80050096023c03687531f9a1ffca6a8e0b09822dd4282869f16ea1aec17186931d0e12fc345872d080239da047c4c10022372c01a800516ea321c2388489090a121c6b5806d08561d4c0d981b50f7a3f3471994d527764e9c70582e3078a449caad91531cea39dc1c28a6703c20ecc3968e868097171c74080111b96341c01a800500da1d4c3ac8fcd0fde1f0ca6a8e0b0096483473c404b8b8e341c794856d0b5200446e58035000a2dd474284431cf6)))) (q (q (ReplayFast.packedGroup 6 0x2a49a884e909f640e440986be81531b6c2cb85892f3e02a427484fb2072204c33b86be81531b6cab783750b2e19dc811849e814b10f4383964b2f4d023ea8d883e80db58b4bc440638026257a02fcaf7177e469400d8acd2fb2157c109895a80b717a43ba825504ce5be4236802e80ab0feca3e401b8036033c44f8ae88037006ca6d8ae88037006c5708f8712b6158438985f92f5a471200dc01b15d243c402a8f870bf50156bf78054803701549ca85e72c7649fc3838411003501565dc870915de1be4018870e809b013408381c502a1012e4ad830f1ffe257a024d15108ca094c1af8abf00490106a468bc4807f1694051891d121500ee016802104d500c68e2826c804f027416e40178b3a503a00ac015002e4aac5de401597762ef400a8bb500f24aac5a54015802a561c535401983ce5a8a00bc8f3169500560098ac728d21efc5da400b86365cfc005401189a2131c225400bacf23b3a002c0c905fe271a000c001000a3a0a000c0151cf200042218e7f0016341c072805a800b004423880151cf200042218e7f002e39f423a8d6b00a200140058d0701ca4c5c71984ad16ea07a426780d90a920b8c0134011800a002c68380111b9600d400080151cf2110c73f80e500da1d743f280171cfa12b47428e8109ba137c2e48e8303d200c200ac0111b96002c6838035000a12040088dcb1d0214a4002800b1a0e005c73e83e3006a3a147f78e5516ea1e647dc83ff08e211dc6b594550366070401f90c8801700042228e81001639fc00b8e7d0022372c73c804107c611cc29483ff0f821f54ad7400b888e000600b8e7d0022372c0028e7b096a000400a81b3001600642248e791d0243bc3e58fb9219203f483f40199a0e00446e58035002e39f473d800511ad002e73d80171cfa00446e580051cfe58ac3e9875d00164844683400b802e39f473d962b1fc21f843e787c30f961e643eb80150032171c0088dcb0366002c6b581c1039e39fc00083e5096a00143ce8e810076159473c85211d0a3eac73a907f051211749ca802b261d00660088dcb002a06cc0058d6b038238cc08081cf1cfe00040f28e7b002e39f40028c872c561f2c3c7801901660394073818f1a0e39d40be879d296a16bc89383db066652cc7438917100a3a1433d900c8033005c73e8e7b2c561f4c3ae80150366002c6b581cf038239fc00080111b9600145ba91ff1a0e1e74a5a801908e202a4192849c8033000400b8e7d1cf658ac00a81b3001635ac7f087e10f961f5c0e08e331cfe079425a960909be3a0c0188e84802b000473d80171cfa00446e58005003239fc0248f491a0e00d407280148093006473f800103ca39ec00b8e7d16ea321c2e3804902fa012c6b580e108ea3cea025d1570c9a126c83d4049803239fc00b8e7d1cf612d40248d068033000473d80171cfa00446e580050096171c2ec85dd1d023a0c02a817d1a0e00646b5962b1eb21f3c73c87c3241901560f280171cfa00446e5800502d2574c8da9145021e38cc1b1856f1259012e00080171cfa39ec1f280111b9600145ba8f491a0e00d474080191ad658ac8048f590f9e1e6473c87c3270e14a4238856728aa0472024c0171cfa00446e58005006a039402a806d1cf21d743f284dd08e211d498d8d6a8003000400b8e7d1cf658ac00b8e7d07ca12d44a340018022372c70580171cfa39ec25a800508e2000473c84771ad60124683804121de1f3c3e98f650eba23f49ab40498022372c07f80171cfa12d4002804522ae4c5c0d98e331d02075c86481610eed000670580011cfe39ec0248d6b0282005c0318e7c8093382c0008e7f08e2005c73e8e7b096a00446e58005190e3d640e08e3303ae012473a84491a0e00d4071806d02c21d4a024cf59039e014485791270d723ccca8b8449030d000623880111b9603fc00b8e7d1cf60f9402f8085000a2dd423a84731ad639e4028931b0f9a4c5c0d98e3303ae01240738e75059a0b547398e550002089c86a404983ae00446e580ff1cf6005c73e80490f0a1e1c3c785ff031e0b8c2b78e8303d242a42698e8705d60bc473a82cd1ce501260eb80111b9600149ab403f820238ca01dc473270d00c65ba86a70d4239d4b348e86802f00c40248017088a39e200bc04b036601241f784c9007e38cc00b8e8303b600446e58101007635ac74080050a5243243bb87810f1a1fb40c7856d08de12240c08e7e809700ec6b58031008a005c7418e810022372c0028b75014e12242458e7f1cf2172429485650b9212c40228b75014e11c40088dcb0fce1fa47e687e129aa137470580e7226e39d2024c03b1ad600c40228e810022372c5ba8e7b0092029c2388489091639fc0818e788093005c7418e811cf600446e5803f1c66040401d8d6b000a06cc05e81531cf100c600b8e83007e38cc01d8d6b1d02115c5ba8c871a0e012c04780e31cfe39d42608489009214bc73d80310366073c06086b92d8d00c60088dcb000a3d641b88e790a5206bcb1840178022372c01d8d6b1d0200145ba8c87006211c4244848b091a123c73f8e79002e028c0528d072d8a1d543cc93871cf607a40559366814b00c401d8d6b002e028c247848d16ea321c0f4807d26cd005e0088dcb1d0200ec6b58031091639e42948041091239fcb368471007e38cc080800516ea02fc05281b32192) (q (ReplayFast.packedGroup 6 0xa8c11f91cd02320d648e6850f01d20a8c02992db020a533c9d88d2911e60bc4959963b10b2449487886f100620984839801900c2022c0b78ff71b0a1bd407a42618516098407c845481eb1c3c07a42f1864a0bbea6780e92c76086a151c0e9299e58ec10d83250545098613084508547449439494cf21e247341709157054508b6941818e81eb27f45609287131903a607a8329045a47348788859056e3abc4a99515086e44943948f8705de197c83a976b03a203a2177c22d01ea5b3c89242b7805a0b9207ac22d10b243c428780f505ca4f5a07ac22d2c7643c421b91cd1d5e03d4a8a422d8a1e49547c390f1081208b4177859b0b2a0b9415b82f12eca3d8217bc70f22fe4712178c50f28e20bc417785950ce610248788f530aa20aa42ab843b054e1a7433142f18812143c92a90f105de1654172802f02c614d42cd8723045a19cc7c397651db61ebc17882ad05ee198cb548f2d2eaa48d41b0960485ef3d4ca44824685e319cc870835d1d5248c47a942e58ce617dc17242ef8ce6102428792551f0e43c4bc582ab049a056a116c22d1f0e43c4339931b03ce0f447588fa9054e0f0a116c6730812143c92a8f8721e21bc498d82ef236a449c09b907505c208b401742ef8e4645ea172c2ab05510b6688482d685a719e416942d797de2f6c60482d5aa8e2cb2169c32d1d510ade0b1802e855f1cfc94c42a98cca59ac33442a586a604fa151c1d108a90a86222964a81d303a4226429f8dd2534a00cc01920e50a56628872a85231c1c21f428fa69e5c82117c22f045a50c47bc42899e425a24a0e853884e743ec1cd4271821e3a3a136c0112299099e28083372469097e009818e84af004c09f42558496004c018812504a6047c08c8255269e5a5212ad34f2d7e2882129c6cf2d9a5b0a125c2d3136e26bc121c64b0635087628791348433015c45542018e52524a0f5c0131595077617282272441076e0cd8513044219c495681ed0cc903f607e81c11da9076639f811c83af06bc0eb89611f061c140d741d783ae4bbc4b841d7835e1c1438b872303ae040c4b885a90b5a259468195d3232d075e8fb81ae838f071c4b69467035d071e0dc89690c8a25c40d7896b273a4aac4b041c580260e0a0dfc62d272906be0d789690373004c0dac7bf009506be4b781af300a25ba0d7c6470c9625ac0a4896c835b0f1c7f6830d047e499416d41a38b5a1cd20c9d1b50e463e720a9c68f02a503f60f180fc832319cc74b406b81de01aa04cc0990ecd01960148064831f017c57a405d8d3201720c3c30b0639060633690f282df58ec5cb416daea60d9a0b0d2e7298505668da87231009055e11f83b8829f24cc8c34141855a1b74af3885c827f0504571813f0256561c03c8adc828304ac0a08add027e0c9474c825d2c8d050609f8079029d04ae0a08ae102562b7c0988aab267e2b92098c13115c60dfc0988f4f15c5053e4798ae2825704c4571812b029e054e38187372e3219b4a30414f829e2aac5728a3709f22b82095c14f0d0204ac555414f82624e7457141418262519c571413182622b7403c813f95564aac5724131a8fa0fec51b866f0bd204c44ea841515764e5411f812e826304c420a8aba826311c409f81311e4a5a84340939500ae2b9437b825123760a72098c13f08ae4e5411f8a37157617a41fd8ae5053608b435a8ae1058611ec35281312d0e040a09fd3950bd219bc872866304a2605c340813195ca1bdc9fa841c825f51640dc9456825b143c5c0412ba80e2b9208ec66d0dde17a435a92eb0685016e02d83ea8227015429841038226040c44f8b1e8207040c08980131532033c94185a32971044e089810382062c92089c0131532044c3df8b1e8227044c59180150c96278c4678b0a8227044c58f9467164a05249b48b2082274e5411f80130225045e11f8370822745fc54c410391e6053c1e48afe82030ebc35540ffac5a033c50240fd83825b5a072c929139d038611f82451c1e2f6a060cad9250e284a05fc5e9112902f68bf804b809603fc4ad80fd12ba03944ab80bd1772536c060404b8096255c07280fd12b9012e08180bf129e03fc4ad804b022603849ca947d047e097454583fb020224e2089c94d01fe256c4af83a906de25344af80ff12b6585499f8958809703fc4ad895f009625643418113129a541cac389388227257c02589590dfa23cc387895c81c325444aa88f32741012e4af804b129a4e74070404bac2a24e407f804a8207561c49c963301fe256c4af88f309f22532080c927165e1a9c48d40bf817e03f607e895e817f11c407f895b12ba039405f895681ff519c4ae80e512ae02a407f889f11b103fea33963281fb1c147c192ab129903964af92cb12b60ef4323814912b103861de895c81bf102c96840c1a8fa253c4aa84db124e0fec060864912b2585448d8938818325544a78d3b0d0254044ac868312bd02fe4a780bda7e6256437c870f0c92192c4ac93f312ad02ceaec860c815302a43778d388153004c20385bb229e1a4435b904d0b7e09ca04ac0950a2e229204ac37501521cf43b3809500a2522a04ac5970cee119c04a97bf094a0acc81040a981520252055c72b0dba0e6204ac6770b2e119c8338d412222199c09f81a50dca1a4c69790210b1202541fb40a988ce19dc2cb872b0cee165c36d979f0b12) (ReplayFast.packedGroup 6 0xcdc16c82f1114d0bbe17788fe866f070404b809d237a19cc15686e7069a2e841ce431f8102021447b8921235a239a137c1c1063e166419b8361124222c4040808310da09ba1b0c0a30102020c436833506c20d9c71d8e49059e0b3418195f913710d9e040808309b6231c8ec888886c3028c1b084db06c7231c1d3888886c3020404280831c9638ec166865f1c8639441a0c6a31c9d0cde8f79076866b0204041888720020c8e0098864863f21b418ec8ff05fb229c040808305e3476408142efa2fa231a172c08101064762139c081010609ca16cc08101060b4c45188ed23b22232169c081010a020c8d68579234e226a15bc2210ee90abe7d885570dda1c1499e85591dda03549bc42a3812e0274051886d032e066c156934d011e0adc1108dd284e722c4490826fa3b2224a117c0af001a01fc0418ced1aee1de46b941819aa6358c30e8d6082b7056cabe818082430484025418182de0d4423e822f02b61d0404080850e561fe42cd818111d108be39286f111b608bc420815b0e820204042807f231a45cc44188e90de65c0a133d3d104af19cc1568514845f08340ad422d90a205ba0c0d17311b5056e0c0815b11e6074647491af1249060647988fa82b723cc0ad4167810a01fc86d8d6c82b7004c0ad884111f6059c04c88c508fa06048be891e8303067c2cc8081010a01fc041873f0c82517436e8c6918da30cc26582730cbe03b4077937c82cf004c0b3888282b7056c0b7c0131105056e040807f02de217c8c688db0376056cbf2416fa856236c47d808500fe3ed448f9179118a020404183752002225a0b3c851112d056e1fd808500fe020c8f3890d28ae107c4624151855a19cc437887103da199a07ac0f502a2056c9b48167029205bc37b82b10d0250120b7c16f28062f3a0b7c3fd120a192c24894e882cf056c0a880f502ce0ff49558bca82cf4aac5e597b129d1056e0a880cf01160064bd6936925562a320a8c079019e022c0a880192f5a4da4529415181ea01e40a88b6916aa33bc323864b16ee05245bd415180f205440ad92cb16a1056e03c81510292510c5a7415180f24da48db8b6302924b2c5b240f580f2278c04580f5168e2cfc5258019236e2cf207ac9e3011603d400c8f3081eb03d44f1815102b64da45d3415b93c646dc9b48b8282a3052407a89e3002605441de91a50c960dca0a8cac3171252342ad898f080653a2084c64b04bd03d64f18b9901ea05249658b9481eb278c9b48b92814b094c944408b93c617ec052808b26d203d40848f871e4e26ea084d7ad011503d69b4808b014a2fdc1b48bfb0c965a9c12b40a580f203d40528109002603d437b808b28d2558c1d6813f29762aa2084d46900262a5207ac0cf014a022c1de91a52766040c2b08f87038d0296067808b014a00b409640a5811602940a5813b2282240c3a68221285e0c1caa8830b245102969a7808b81ea022c4f1864b2d4e004c052813e81eb05244f1801328d204fc05286472fc502961de8d1c8117004ca34805e80a74504137404d98b6313c3528c608033013407497a700520294087801908361bc4b98404d802600641fd86f10116013407a80790636014c8da811912ce0422029c1510116013407a80790636006420c841b08120fec2cd859502b608fc029802f045e0b620adc729009a054400c841b21e2056c78583252891014e00c85350b2a166c39481510116013407a80790636106420483fb21e2143c11f832505b20ab451281a12ed6014c065835c82a30134157804d0032004c04580f500f20c6c287955f02320fec084d2b90c8a08b207ac04d0032102487880f5025a0b9412688f481eb01342e980190832004c04583fb01d243c407a859515063ed4144907708ae07445f78b9f100e301207ac04d0ba6006420d840901d243c428780f5055a289495686e70dbe0edc1cf95d32a3d03d602685d30116006420c80e901ea26944da81af2a8e267207ac0190832004c02685d30ce6022c20490f10a1e03d41b881d10e7e34c48e989f704ce13b469781671ec23cb207acaeb14422f6c596816f1f29013607a8109009a0602084c0f501160134067810906350136339883b24fe004c00c841b081203a4878813b044204b4155908d05ca19a42668f352946013483a4109a4fe004c07480190836054408380cf0212166c1fd86f11c3e46f49f29100830303d493f801301d2006420d8151020e042420c808b0b3643c43788e1f237a06040e8c6fb06e208fc17b418195d626cc5108d2b165903d607a90f10302074415b812c83a303a410d418181d2086c8c085950032106c378812d0276481433c82ab211a06043588f8081eb022c37880f503a2033c2d1874300cd074607a808b0026006420c83fb01d20c6c0e892b904c3095494141d1a7ca063a07ac08b01d2006420c80130a1e03d457589b3067a0d540b7c119023e557c51040f581ea1bec5f6922f17d503d637d87110ac2092c387408ba1e2143c3788705100a1c8439191b5011609349308f1b05bd022e07480190812106c47991f7232a086a029c6df1fea0b4c2a7814308764aa4bb5401985de004c9d888f3224a1ca417891cd0546533c0748f71047e0464287963b10b21bc400c8d3123a6074434092810cba1bac37a805306b204fc57c8f9315b1014e03c8359027e2bb47c98ad28033))) (q (ReplayFast.packedGroup 6 0x46f48c3857f07464a54333400d804a000c042807f001e0dd4417800d22f220f2006d46700190096339800d0dda056c01288a70e725c0a012c673001a000c012837500b6014c45e88ef106a0204042807f08fe06ec1fd83fd0232206400a40538b26503a012c673001a000c172882b02061ce42c9927110c6020403f918d111606ec08c9180801f000c0ad8081010620ac8ec882c801b000c8bb88408007000c007885f001a056c45a807f0106463c48f80a9121a479c0b7400f804a056c4368003001e23a2012c003112e000c116400f8006020404291730032236a006c00302de000c47d800d10be000c428889702b621b40e8400d800645fca34823f272a2432001c15b23ee02ec012800f001a1bb407580030e0a0e048d480150b46143ca6791b52d1244d409d83e700a5000e001800f004a004c0758081010a026423e8737226246bc17e40eba55623b205dc025001e02ec4768f4d20920ddc99f88e68177003c001807f0106412404c8855231e23da04cc07f010646bc430918f12410096009800d00060264007847d2c9e009447f885509f223da012c47d2c9e0094427917d10b502be0cf83470a221cec69f92051dc5009623e964f00fe020c8c792ab1241003e00688a7001e228c04c889d002611f4b27917d1161003e4538081010a46b445c400d801a000c040808500fe020c1dd8335001e212444d83a91c8e3a6c6c881c923e6224c1878eb305f21f6a006c081004a00347fd8886801b00342d492ef0049003e007808101060e32007c0af0049003600681c1001e009403f8083015e0eec6b840af87520eb4443402591360204041813d0719003e00681c10cbe1964012800f28c60034a0d807f1b2e36c46d480af0d4236ba012c6610006197c433800d004a02ec0758111063a0664139818106ee1a0c0e941818e0618ea088d3790cc2197c37681111a8a48249ed4111a6f2198437697690e0a0e5a075c6590006197c39b86bf0982576c01686ca8177196432f9463017600943308003001a1bb407595db1d5a08e49bc93da81d7000c18e941b00fe03ac2e48d7f1b2a1a9405740eb80fe35f46c9872d015e22e41878860817707040064025801a070418e865f00fe003c6d585c91b59003e00687050cc2196432f81c324ea078c8f5976926f235147d88552801b003432f800d0006020403f86590cc2003c6af8e53004a3934a3188151c8a1a9413940258cc247bc05c87372da65312007c00d0cb2000c433808100fe009400795db05f203ec00f833902a60ddc0c080b989124782007c00f022247ba007c00f017602e4040807f1aa6358c6b08d5721ce18748754025801a198432c8003010201fc0128d5d1ca2518c13988150682390a012c00d0cc2196400180eb063a009435e827281d71cdc18e8273004b136c01291d7117222742d68d451145009642788611a8a16b4429400d8102020ca1b8e3f004a03ac71d8e3d0b920032075d1ef09121304336835d0cca166450140258102020ca1b8003099a196c012873723de38ec39b8721286e020404188151c6a03ac3158e411c6e1a9c0574025a86e1bb432990fc801b00344534003832a09bc0128d5b00fe02140418d750322000c6c895b30af9000e042802500fe09bc0ce8da7000606440c68da30e5a0b620cec1950006064413780251ab63ec40c6808500fe42746c88551010a01fc6ad8fb11a9e020c6ba819d28ce45320cec08500fe18d41b68d6c832b000c0c8826f004a0634339807f010a020c6ba8d5b01aa06c408a92090dda065432e93da832b356c7d88f530cc500960c681910006009406b80d5099a0efc0ce8461055d00960c68191000609bc01294370556242c9578f3f032a08ba155c2af286d08be23289f683a70b4c47640258e0a0644001865f0dda00948d1819d24124de497b419d831a0644137808100fe357c6b18d590e5a04f645c83a5113500960c681910cbe09bc040807f211a06742d293712bee078c6af8d6303a6356439680250279067600183f50aae4f840c6c1e9000606441378ebf0e0a1bb46ad9209031a1bac2e2807f010a134c26785ef1b4e366c1bb861b1b4906461378191055a4f446bc943683233ea41569437032e3cfa001c86d000504f644d88511109000e001826f027a066433f808500fe020c233851f25364b046ba413d88ce356a057c13d1161000e2cc970104de020403f8083066a02bc0018d552bee356409e917d06c504f649083a71125000e8a18003032102be0408083001b0bc447f40038b0a01fc042808304de35d415391b9055616648aa86ed00ce19cc0ce81992e0206cc00180070cfa472ca8b93b51b3e33cc0068d9900ae0884017813d07ce18549118d9a801b02bc006808500fe1de46d041918a2e1c140ce819900321664b80826f0dda06cc03f95a908da0cdc905831f03220a9c95b941f1f1a5cac1178006866f56a423685990dda019c0ce89f70cf90c7e339808500fe020ca8d831f1aea19742a3431f8ce611ac32f8f3505b90bbe447885110e909be0518081010a09bc39b86792532593c17794290c220c7c45e91ad11750c7e18f8081010a0cdc470917300290cde042807f235e4774464431f810223bc471926d11990bf68b988de85df09bc33c964f05de0b6616c88fe85df09bc33c964f05b20bf2137c0a30102020c137831f05de) (q (ReplayFast.packedGroup 6 0x2dc15f82c1192102de63982bd18e901ae6b7904b057e3972029c4ab019a04040888053017612dc0358ebd016e03ae0f292c0816f0ae48728ea5057a0aec6d08e6f009e5a343388013145101ae05b82b900d6329432f8c950f520af46408141188501ae25d84b7021e196c075806b0cbe01a415c811d02fe362a075c3090c6a1dccb9d406b8cbe12ec25b810f0b5201ac0758d8a80d70ae403584890aae574cad540538222040425b84bb097e12ac15c85a91e02338c0298ee71dfa3b0c0a7813d02b636b415e8ea70cb207941ec872b1e3e425c2cc855682b701ac106843523dd053e25f817f1dcd04f677380f9027a1aec8fc95f51dea177c84283ef00520074974922704d23ca488788050e1904760a0829280a712fc25d8efd097e040408885a9096e3c040668ee7023a0a1c738939500a61c84402817f07ae0712029cf0907ae0ae411e85ef0cc2110c7538ef7057e17f46d68b6b16da12248f786490aae014c5b7411d81f612ac19086ba822312fc71884b71c5612ec714810109560ae4088811d029e385a08ec6b71e69044608080b70c2a18d408880351c1a01bc3a98fc91fca0472088ce21057236e4b418d510222385c15e811d8cbe3842088c2b907ae0eaa085d01706be52da080c4b11c5a12ec2588edf1df615142a684b119b612dc77f84bf02023c1a066c4b1097e033478380cd021612fc77383c501f205fc0f2821f0bbe0442085c0cd097e38c2066c4b705720334085811d1c2e38ac0a7c65f1c220af415d8d510282381a08ec10b019a12dc08e82b91dba197c6c58e650283013c05c411d8216033425b84ab023a3af40a08ea5060a03e435d414199aa0f1415c82bd0576368473780ef2d1a12640bf81e5216103ae32d80eb2e7504f607c817f2241047625d84b7021e16a41f7865f078a196c08e876b02fe03e40f28493043d04761e2855702fe03e40f2821725d205a2088c8050389043e77c8ebb021e367415e865f1d45043e15c80b9009e197c73682bb1d45042e25b84bb096238b477d85451dfe153476f8cdb02034b3c075c10f2109033615c83c5075612c471684ab01770bfc99940ad849610ccbdd816d0c8a0c6a04cc2d11231021e09f833d0549021617d8f0b285d020e04181b91365020e4e080130096020c33985f91da645fa041c003010626f42fc80850026012c41080870bde0c6c125834925ea4ef491286af0201021e04381d7122a5ac2043c0130bf202144c080ad047e399c76940838026012c04389490132020a043c087010a2604009804b01761b9c7f6814f035d02ee0428981010e1cfc009804b1a625b4cb108fed035e0ab4499922c813317a49d78099010a260492e80bf0e7e004c08e8d64810f08fc9ca823f0cda02144c0873f0026012c4d98ed3065a4d34a65958903ae021c14d80bb133244c4b49893527fe268205dc085130202644c68e231a61026604c89ab010a260439f8013015a08fc0dc8ed3065a03349a68c21110226844e081d7126a062c4cc40ad802602f204cc08517522602042d2ab1381020ea3489b2807f046401f40818cea067c1a385e901661ad408540258bde1daa006cac113ba022451f40038102009404c80850006003437d870f0c920ddc325808310ae20fca35890e813300348eb8085801a02141d483c900190216001808506ee4da448780258f7e0092042c921010634cc430802528d21efc48740838102226c0418f0d00190206955800c80ff04ec8a09763005d00360428003001a01e4487800d00fe0214040800300f2238c33691d317521a04b4888ee80ff01fc001800d010a01e448340858266004c03f808522fe21f2042c081001a497c8319587272a51f44728f2908863f441bb884d02cd01fe001800d010a01e4388870f0c920ddc0098099015a02ec1be807d00fe215c10988ef0ab623342b889ac80ff01fc041917f047e4a5cbcc40bb8006205c793855f11de5fbc46640ad80060214387864906ee19bc37785ef1a6a1c1c21e88c08133026443a40858df6000a040c003001a01e405d8081120e19bc00180bb01021bec0068079120e1bbc3fc88f71e4e1c4440f855b0bda2352040c00301024fe41bb40818006020400680790a2e1c1c0759615272a179c1319381081e539c13e808500fe0d1c23680ad1b0d03ae001890f28e253cc15840818026020404180eb071e218a04cd395047e097404c884681d7004c001800d00f21efc17740bb801a51ec006800300f202ec5d488e511de5ebc79388168177561c2f481d90dde19d439f872b010201fc041881d0176525407582a90afe3552075c0bb0cbe418a05dc1d9103a4e542f4867528e6198c1bb884d02ce5c2c92f400d864600343df88a8801b000c37d800d238222c2006c0bb015222a4009886528d2212c05d801310ca1cf4006882d0b3e020404180670282400444340bb800602ec09980ea8177000c05d80eb81ea22a205dc3230cda000c453800d105a251449188a0801b00340d98003019e4644454409980fe020c163400d800606cc00688a70152033c454400d8006003442580191142156c009943d10c9003600181b306e208fc44e808328b1000e8bb8003002620a4006882722fe08fc1229395106d00368bb800d000620cc040808522e60064418400da2ee00340018844804b004c442400da2ee0032007c2ad0ce6) (ReplayFast.packedGroup 6 0x7c600280e301ba30e2091c005052502e626280bd000a048c05c8ccb185a32a464180e301f241ac2ec850508e201bc3aa87610f324b5c62291ef19ae0f8c1ff80050e4e1c7c39286f319c214a434681cb00c23b6c0c183dc817302e46118043182d048e05e8005185a32a464180e3006e41ac2ec976900de11c424a8755188a1d8496b40bd817a048c11f86ef0dda1bcc0f8917f0061048e13e812283e31b6480a41ef8c460c6a0d8cc570c46312a0b2cf6d165902f6091823f0e4e1c7c37887250de630b467081650d1a060c80b810518ce05c405e4165823633820afc6ef0de20fa424184268247057c00286ef0e4a1bcc60f8caf036208ac65c93ad088632c4091861b197607bcb59816483df307c0028c9901c61b643928cb30cd20b3c61d81e380663ef2091ccaf088632c40028c9901c61c9c377871f0de21c9437981232e560fa46598f5f2cae0a543e994170eba05ac85a4123800a32640718caf0906048c9398cb28363001414b415f82be001439386ef0e3e1bb437887250de6326460f8cbb05d600e414b8cb904561a8c8af893d0ea60ae43e4939b18165cb461d829519620af42618c93196e0c04294817317822f344cb91cb019d057e0af83fb08a106be002871f243d059632f82dc82bf001439386ef0e3e1c9437982970c6a08ac0af8c3b1932307c65c915f2b321d543b08cb70a520a5460582b920ea456432f8cb282bf08ac37786f32736093490c4123995e125461d40b9807200dc63c4045808a02e207fc33f2afd03ee1fe827e81e703540658a08810b131492c4071848a5bd201ec36d18a50016042800506620a0403880f3206208bc0fc803c81e71b5c39294de810b1b6480a8070807b1c9c377871f0dda1bc439286f302aa03fa002c0710292021475680710c2a1b6407d8005067203cc076843d202a0a0413d8cb5183e30ec63b8cb1007a488a002c6d90dae001207dcead0db21b5c07d815f2b720ce2042c071010a048c0f881f5087a4d6a091c3190781021604280710db20a0480a408580e20c6465686ef0dba02148c3822d2b9902163768cad0dba1a6cb9f400581ae0012038c1e30de61bbc3768085006201c41178260810b01c41eb8cb880e3078c36c8725010a32e410c828d185a00dcaee80711e6a3bac26884cd19ba334c6a18cd680e31b640f1872503620214aee80b5043232e41468c2d006e048c376831b19ce198c0f781af02d632e40f187270db21b5c38f87250db645940388ce10ea6046c7e6868d02f6319c2a990ab26e631ba042c1230dda06c418d81e30dde1b5c36e86db0d2e02141408287051a42dc9b68f3503fe3cfc0b285531cb2170c9c795a51912187466241ff8dda0c6c37786970dfa1bcc0188ee103fe18743418c71048a30120ffcc85048a085a042c6ed06361b740ff9569195a5cfc04280010c3a188c65d8cb109a23cd20ffc6ed06361b6439280d301aa3cd465d861d08460002091c1ff0db21bb437887250de60714b7581552bba048a0ffc1e30db21c9403e81ff04224db481c8f350cc908be03e81fd26da413a0d8d2890db21c94aee81e30dde1bcc8e29599067a06c4091928b2d2906c637786f103c606c20f7c4c919a618947858c8e83c707bc0f180f30db21c7c39283211a5e37047e9866281ff03fc14a422d81ea048c06741ef83de078c14680d5000208b4631836d1d6e32b2116c6f102f25baa10ccc83050e32e210bc6ef0dda2dbca028c0883df0a0c0f1d6df26da41320e9c2a72bba41d20e8c3a7035907264b194df08dd055e0ab83588387095c2f793d083834fa4a5d40df819e5eca059c6ef0166037c30541bb84c64e520dcc34b2ec500ae0158d34836303d437d8711014b1c2405293830c922fb2052c7090ab602920d7c1c5197106765968245154101ae6b7806b094635ea0ccc3332f250656bd782f683231ad41a14073877601ccae1418d8bd25be4994415383222d340c68b5302a6500c5a8418d831a2d3c8fa80150e06004c5538b550dfe54b421e819503322bf4aa38f6d0e662d249ec892883331c0c14f85f124264c942a8851727ba39647fa41958e060e8c58d829f0be20e6c1cc93250aa2139c0f7881327b906365aa815316a22d3432293e507f60654214818c832b054c5a88683169a19142f287010c4d063622584d52449054ea338b53031a054c0c8c0130f7e2a9a0c6d46716a60634ac380f516990636b3d80a902a647dc5a9415380262d340a98b4f0c8e27ca0a9c771002619b474a94730bde054c5a9818d1a660ad4526808b169a1bbca4a80b31085063657e8aa716a603d45a696bd29e9062e5f8808b14fd0606b95837082df1bc41188219181614ea0b4c707252610f42f993ac82cf004ca298ace8007000c31740c38006030a0adc0031f65053e00196448283000c400413d8006143208ed6ad0635044628c843727c1043e60482d517dd040600c8bb0819b4f0c5d840bb819a006453b80bb17d203344488bdd002654da066c0bb17d203345d980132a422b6a05dc10f01761efc5ee40bb817629dc04596a70c96191c5f3877117c502ee05d958717b902ee384807916be02ec00c8bb2817702ec5f4936902922f8a05dc01302022fa45f3864b15b602ecb5392c514ee08fc48283fd1ace2e3a080c101021f004c56d4101a5060494066d52f134502ee0678be8816f))))) (q (q (q (ReplayFast.packedGroup 6 0x1b6c2a98003000a1c9438f803d0d7e110c27e850100b2014434f90890072329c6648cc101c60ba48af875b0f720c541e2817f293d00e6001869f007a014402c850109fa001422184ed007232f464d80e322be05fc0f2961d0eb6087c97e87b9078a0b8c18a403980061a7c01e805100b2140427e80050e4a1c7c35f815d03c2024401c808d194a038c174893d00a6056a046c003000a1c9438f803d0d7e13f428080590dba1bb4378808c8123110c36e86ed0de2331c046c17f03ca03ac10f87eb25aa140a02cc003007a5adc02c81e501f213f410f81772dd50166002871f0e4a06bc35f40518dae1b6c2a9803d00a230ac0028c1d00061bb437887250de6046c60a81052a3a487460982e1182e0b0427e894080a3307c0bd971d185500f60018035800a4b8a001c6d70db6039c001817f0aa6039c001817f03060df40918051011a02e401a811b19b6323463286a519c60db48628cbe806b0014625804d188e431401e403396e25d3c8d2400381ce024404680b900a21bb437886f30006322c01a8c5b02aa00cc0d981cb18fe1e0c6204035817a014400186ef0dda095466e4033800a2edc37786f10de6055408581b303960ae40198c40800702e436c9015011a048c35286a701ce00140288091176e02e414987270e3e1bc439286f3191e339c00187532a9a01bc622803503c61a32001c2e700b2057c67284b1000627a40a08cc318de077c7e18c6682bf1c9c38f872503d243a42698cc302be1a3401a806f0eb61ee417386ef0dda1bcc0e283c506220ae4763911306da319a0afc0050dde1bb437887250de6055408581cb05ba0c1497e81c48247001405c88f10dda1bcc8bf818e806700cc84a40e7800a02e414b409180a211540288c29011a02443538c2c81230234091805702be304c0f880b918320b9c0288c2901ce1bbc37883130f6a1eec3b087e5012209340fa847108ea41b49968c2683eb0014392815f00a230a404680e70246304c02b81f10172306417383130f6a1d843dd87e501220b74b1c9029095a30bc32f8c2681231bb4379818f0dde1bc434a8a6d151e11c4048927909c507c637782b9057a246460d415f985a057c0288c292d66309c2568123011a02e460c82e701ce1bbc37886a72c720c4c23887b72e563f841f38c2502e7188cb2b415fad66048c02b86ef0e4a1bcc15c8a28824702e4091408d80a200146518c1d176e02e4046815f1932060c37680050dde1b6465490150495057e0028c4f02363292046c15f0eaa1d84002808d189e05cc652408d82d6001437786f10de6505c0aa81b303e230e401990dd011a327423897f483e305ac37886f303c7072c0aa415f800a1bbc37886f30d0e327485d954d00de406463a8c39006a05ac6278c990216505c0aa80a32fe902e605c80bda9fe014605e800505260144228843d01731b6439285271fa901c6322824280a302e405e8443042e08bc0288c2b02be01c466a415f800a329464086ef0de21c941f496b30906057cbfa82e118860dc4131407180a230ac0028ca5017a320401b915d0ea61f242218cd1042e02e41f2939323da18541188ce280a3110c116805100e2078c10c81f483c702f40f184432142014411680e303e200dc7de81cb2e3d07c6071844318f63ef401a81cb1891078e0388051045a02f422181f103ea078c0f88725000a0b8437786f120da1bb4379803722ba1d543b08fbd187a0b0483781b32e460dc441c8c5683eb02f400281f480e3014411680bd08860014238849503e201c40facc9f1c0231d2038c1f100e2078e63d81e3186901c601b915d0ea61d543ea876125ae30f425a88d080a308b405e800500a211c4241849518fa32840ff8c3e80a308b405e80b90886085c11780050dde1bc403880ef21425acc0288ccf18fa3284213803722ba0f7c3a987c923da3364263826880e31bbc378906d045a02f42218217045e001437687250de60b8411e972306e209840fa8c751872313c1bd800d00e220e20fac0bd0e4a001417082170dae09bc61a81f525ca3c2a137c0b9017a0dc4b9782638dde1b5c37686f10de612e416088391dc24b9462642618e4a001417086ed0de21bcc63e8ca1187e31641608838847b07c400281b302be31f46508c3f2176402c837415f8e4e08f40af422d817a085c1178727045a309cb59848302be098411ed2752a1508be184822e845b08f4221822d04c603bc8508269a1061412131c23d0886309405e8c17000a3074609826103661eac8374261982e001460e8c1305821c9417086ef0de241b437686f32e460dc441c8c14847b110c61283e5096a02f460b8005183a11c424a8c1325ae1d7c3ea845c816f001405b8c39186a0aec61b423186123baa117c6d90e4a0c043324217817a048a05cc6d70db602e42618216817330b405c80bd000a32a4641822f01f243da116c6d70db6085e262854e817302f46418c2d042e334c01b80b9042e185400286d90dae32a4661863f290e038c174830900de08b407c875319ca1f2468b965719ad08b60f0822c80c3060c0304217887a02e605c80bd19ca330c0f08c2d190600dc0028ca905d2038c1168cd30886085c136822f8972325a116c4bb02b5086600280e303e23c6c08d8c4e842f00146168ca91906330c6728ce701c600dc17481e1097e056a0ffc9e525ad07d660984b9186d) (ReplayFast.packedGroup 6 0x11e12782b0803b02ec01e801d00a219fc95e9319047e13543548069054e33d408c80490c022b6200ec01d163a01940238a7480cb007458e803d0f26004c0328ad8803b00f400e808b011a028c53a83fb262202460098ad8811b022c0468061007a1a7c04892b5013e0acc06c81f90871027e05d80610e4234f453a80690d560c34216409180c21a7c01e820904161d0a046c0bb09aa3ca435488030d02002418d408b807a4af403dca75002651a456c40698d021a0c08e401d80c21c8401e80bb0b4a01a400f801d1512027c7e3805709aa18dc0cb84a70d523f4c340868305660472034c0610e4200f42fc80bb00d22464289874d22820e8c1cf819b302a1a04a72406980c21c8401e80a3055a3ea4289830d22821aac8de868113b5019601f8f6c80c30004b1f803c80b3004c554952302a500f602c8061007a004c03280531551019601e833d00a64a0c9458119023e054c4bb83810325018601e801300a62aa45ae87bf0069016601e89ed00a74aac05d404d80023c72023c0132d4a2b6201ec01311e6011c56c803d17b652c400c804c80a3004c56c891114e9013602388f30026013456c403d91e6011c01e8b8d00a229d40098ad9067a284c07087f705da2ec201ec04711e6014453a8a1300262b6401e805317aa4a1c041837d250e020c26d833d12360fec02c860f176101660948357047e01f4a6180650351014e479804700260304109808280a323cc02380130182020c1be8912808f0144023805304ba0dc2029d19d008d014601e8051008e004c944947d272a19bc2f483fb082a102c11f82a905360b0c8bf86a713a6246c55c40518026014451a89c5278629a2028c89f008f033c0098ad3141e0cf49458baf21e2004c51e8ad2807b23cc023803d17ca033c5ec404d819a284a01ec047007a01340678a0f067a4a144ce88e52f5d0136023803d11e62f6c026801311e60304a6c8082809b23cca5840478f7e00f600988f315ae2b640678ad3007a464400080a90cea169c320403d802602a409f8f270fea012a01ac0cf007a0dc411f8035002645fc55640458bee00a415a834b03721daca18403d819e00d44f890f102a6004c50a4035a556033c01e92ab006a185437d8045019e288c701801321e22fc45408aec808b1c244594035a556033c01a8a23008a004c57692872fb626d2022c0cf255600f61b8823f002645fc576403980262bb201ac0cf1805004632490d110125382002c6f70e623fb478692ef097e089c3d8400397d6022c53d40018db61c9437886ed0e3e1b5c3938003000200d403e8005088e521c008400580021b64a7b80030002001438f87250d8601f401c80350dde1bb401e8cab199a337c6738cbb0d4e28741458c050bfa321201ec6f100060004002871f0e4a1b0c03e80350dde1bb401e8433015a011201ec6d70de2000c01e81790db6154c01c844b0de601f4393815500021c9436c85b7039612a42ab8662808b32a43528cdc807b000c01c803500020014393871f0e4a046cb758c6118aa013414582851892312c99d868c8073000c0008445290e00d439386d70e3e1bb437887250db601f4008c555023605e46308c570d1a287400840358002001438f87250d7e00d400080030dde1b6436b86ed0de2338403e8179196e3174142863b04a900d600080050e3e1c9435f86d70db61554b5b81e9000603c43768ce100d21bbc26780d9006a01f4029403580021b6436b96128023186c18d40018006000414580110236338401c8001000600f402282850069011608d8010807b004401c8003088e111408d80050e3e1c9436386ef0dda329401e8c80802300e40008003000a1bbc38f86ed0e4a00441428ca51902338401a8447088a1b1c01eccdb198e1a9c2fe8c04806b323467086d90dae1bb4668863f03dd004601a8011007a000c37986f100f60004a11802902aa505c0238725000a0b8436b86ed06b65b7c40980b7216e08344a0403d8e4a001400882e1006a00e400080030e4e1bbc36c871f0dda1bc4346803d12820a1482390151dc100463768039006a020c0008003000a1bbc36c86f10e4a0a14028801100b202340308c49189e17f40b69047180a4054353826d22ca316c16d804480c300043798060811b0004393871f0e4a1bcc030868c80a3000c39386d70e3e1bc439286f300a21a34a1181790541016600086f300c23152028c00300020a1401c86d90dae1bb437984450c7e0c6c03081b0807b00146248c4f0582001a01cc0010006061401c80510de2000c03486ef0de6277c01e8bc5136a2bb4092817480a709540ba824a80a3469401c80010006061401ec0030e4e1bbc36b86f10de61b6c4ef90b72e423edc8e340398d0216a498e80010006061437886ef0de600e44ef97b880730014392800100060a2c07881e910260b6c0c286ef0de632946408c950576277c54340018002000c03e8cb71972000c00286ef0dae1bb437886f30db65baca1181050aaa417c22392e3015900d603e8002800332e40028c99000232d4353803500061c9c38f86ed0e4a5b2c65b85e101e2204c82983dd195a02acb6e807d2a362872000c0030db21b5c3768447197232dc6588039000218fc311831b00fa287201cc3092dbe3c3a01ac4fd0069000e01e8003000a1c9438f86bf0a0200e40f48d2e80731b6c36b854f0dae)) (q (ReplayFast.packedGroup 6 0x1e409380cf01ea03fc0a880f1018601ec37393d10f5e289437185570e124da4944864b0df61c44228807d087e1d3a07fc17f0306233c067812701ea03c408486fb1eda03fc29287108307033c09380f501e201e40a992890c964aac5e7417f819e049c07a80f102fe500c58b417f87fa2414067812701ea03c403c864b16724aac582417d8b4250420bcc51313ed05de2c4801c824f01e4093414191f20072097ca31154a2a5cb0b8ac282131c24084412781ea500c00980cf0b3e0334384818f28d22a44955946914a901ce9ca806100e5020655b89d1025e28ca030c08100c1043e103901f0095035e38480d70d2d03a6009803081af17bc80a40338066035c109803481af00cc06b80dfa1e20dc411f80e90df600d445681690329035e01980cf0026037c0938033006a033ca3286f7041e07f450b80a5af5e0292019c013040a1c2410380330b4a05043a1807589e65944b0191ca806701d437385f70bea035c10380f51f0e0814ae683c90065035e102820701ea3e1caa8807b23b600cc08791cb0566426a03ac0d7040a1c2410181f700ea05245eb91cb1e1640e41538215165501d610380f51f0e035c03a82030a0a05dc82f843d02fa114a0bbc2070df6029638880a50e1d035e102820701ea3e1c183803301ae0f24ae6874d27a200b401d8203087607dc03e8a17010a57bc0d440d78042081c7c3820501ea080c06b920b0066043c5128458821f007c102820301ae10ec0fb8a172872550413c96e51e7a53aa03ac205040e03d47c3820303ee1b84374851900660f241d195cd10f21d341cc82b3277610ec03a820303ee285c04295411e160f3c69040898d92180a03fc07f032602241068b6e811305e4044819900fd02260c1808280ff022403f810f003a2884596817902ee0596a0c918080ff02240c98b6f00fe0b5a044c1650112020c0098aeb02fe060e9438a2082ff004c5758089010605fca90833d28122f0a0bfc089010630245f7971703063e2404ac3a310d10226009808903265892044c19316de0074604819901125c5c0d7815b0b4e05fc04a41af978614246028aeb067a302437f86d50e5e178c340868329ee0c6a0ccc19304262dba0c9d2ab181105de009817715d505eea6081bc82cb004c575928302f601fc5b78c0902ca0e2c1e4416580fe2dbc8cc819280ff08340b2820500fd0596009820501062bac00c8bc3024a030c0b2407f97de166404181830a2206645968767033e34fca76834700fd06665f78c090dfe0eb42e383851ff60b5c39981890b3257820c9c0130dfe0ea45f794bb07520f1400e92ef0b32145c2d4858b17de2dbc5758189032200740cf95c9165906462d68575297506162cf80cc83072f0c009953315d5030e0cf8599055a21b41ce8209161243ea044cc092e2e2fbc00e86ff29761cbc1d18f871442006454290f1173e143c92a8909011247341fd840912364ab414d92ef0762030c16240899f0e288400c8a8521e22e7c0448119037905fe5b78c090dfe0ed41db83a30e621a040cc40959812380c04a801d29562f0c5f782cb14c626ca0bdca21023204a48c08bc282f3004c5754177a7862f0a0bacaf90a42049477493a482db1674056415f81460ab469e8fa90a26096c18c914110b900fe7f68f6d047e00fa000c00103910576000827080cf0004033415b8002259a0a6c0010ff1050600090a282470004b98411f800237c208ec001265d046e0008e8e8217000499841058002560a080c001115503c6000936e81d70004bb040e7800258fa070c00107a503360008e1e8183000435840bd8002161a05dc0011a0102e6000953c816f000479140ad80024b22055c001046d027e000872a81230004375408d8b2e0072045d0070576564a02dc9b52a422f1202cc0012b09014e1ba805a803b007447980530116006402c408b803a23cc0298a4f003a014c479808b16ae004ca348aa881170074479805311220166a97805880f70ab43398399285e0c1c185835c80a319fc09c93d12316074c34e403d874e128200ec0bb007a01ec028801d0572018404592ab16ad0076000808b003a01ec01e808d26de02445e98019236e2eba048d587011b022c03d803d00c229ca045c001003a01ec01e825901e901ee03d805101764aac5ad407b803a4a2400e807b0c9601440298b5680f7004c028807b0f7e2aa203dc0bb002601ec3df8ad680f70ea4ac380130f7e48cc51a4051803a014405d91a500f200f41068bd30ac208144ce405180261efc00e803d151604fc05d889f2aad01262f493952eba06fca3e82510299007605d801d25562d7200ec04900a22f6c11f807b064a00742fe9799010601ec0098ad9104a040200ec04900f600745c6805117b6022c1fe8100811708fc03d803d0116296c58e408b817601445ed92b9008e0c6a03dc01315b200745c6805117b629d4122835306b21b4408c860307f60ff48e68bb080cb09148f240618bd2064200ec061163a00745218b5c803b000400e8be52a7a00f2030c01d17ca00f48c88bdb2e1e01ea00ec01d17b601460998049a2fe024200ec0bb003a01c40248047163901260248a75003a01c401e85ef00a208240fc860480a30184390869f007a2d743a1830f078e13c41fc83a316261d32024c01315b200f402494531215012600e807100920ab458e40498176) (q (ReplayFast.packedGroup 6 0x55920d7c0011a9506ae0008d8e835300049df41a1800241120ccc00108d10656000838883270004b16418b8002349a0c2c0012e7d060e0008a188303000443f417f800219420b2c001160d058e0008b6682bb00045bc415180022e1a0a6c00114c904c60008ac0825f00045a2412b800227f2093c0011435046e0008a2a822f00044e5410f80022aca084c001154103fe0008ace81f7000432740eb800229ba074c001151d037e0008a7c81af000452b40af80022a4a052c00117f102660008b7c812b0004608408180022eb203dc001167501e60008bfc80e700045e8406380022c4202fc001148d016e0008b3680ab000458c404980022be2020c00113e900ee00089e6806b00045174033800228fa015c00113b9006e0008a0a800b00045e640038aba03ea000c0050002000c01a40118a220072002c0110032000400180050036004c0158033003a52b400885a3294e0042019c001015e0042015c001000600140158459160100ae00880030b460044a7e80050002004c54d8aad276600e200dc185005600440028013000600cc01d8a9b003600e400280132c2e28e201dcb85002100ce0008011000a2c049af8005002600047b68aac8057004400080050026000c2d1802b294e2ab2015c0030022168c066800500564aac019830f150d00ce0018005180d00ae0088095078d00060018011005625d406f8011003200cc015801112ea3e94a558371002628b402080130002004401594ab12ea0dc401d83330e7e246495683b713fd01065f98010806700cc008402b8056010400890f106e208fc8bf801121e20014020804900260dc411f805525120074098801b147200e455e89d72d221a8c1644055802243c41b894990026460406f89f88093004c020801121e20dc4763803b00021d042cd809f2fa2026413592ad0372084c1db8289150606aa020c20d040a001400980412c7a00149418119051e3c4a020c005002604ac0c5833d234a0d5408c828e800300440008bb900671d04878802b002649fca1693a32f1a16f4827820d06e209ac11589f906fa3e6a000c0010007227c008400180020014015803303165b0437b8333000500ce00080330022143c37d80410022143c878949b1fda168c08b4033866600140098a9b00720eb437b80038e621a0421a4001800a00ac00980110006000454d80392a8e558c00e40018006004428786fb000200cc020c7110e1e526c2b081c70b46037a000c6fb0022143c878870900261c3ca4d86970e5216542f78707000203aa019c0112a8e059400e40038022143c00290f10026062c5f693fb00065eb482f8371069e5702015c01900230124ac3805b00be0014008897b255626d2008c0410056523402a805f00920ae401580050066018c58a974b251259ec0088bc080c7167c024810b0092017c02d87092512094c0af886d00f61c1c21e829e808300ac002804080b70124ac38062809301243df802a80930124002805b06f22d3202dc05b000a01245e286f7002601ccb90807d014a07f40b48a1706620df414c4073800a01248d28bc480b701241068033800a004c0198a05174901260248055041a015402480730b3e00ac0028709019a01e402d86fb0e1e1a5c06b965b2f7a09dc787407980920154103802b000a012402a859f2a420334beb897b021e26c2039c00500be57340318f130abe0f244bd40638092081c02a405f8092083402acf13000a00ccb904049806600ac0028013140a4a0a015c013000a015437b8049148a00ac8e4804a805701548d2807d0056015437b8049000a291402f80630026156c09584fd235655d4701818080c7004c384870f239203a402597db02d20dc202fc02b0026001402489d7148a0154339803501fe004c0a68213003a4f3c0254049ab0e004c024813f005646741b8823f0cde17a402a947d07f646dc0404049805646741b8823f0bd219bc02a86f7002602a4388947d07f634d420580810abe012c109804900be007415493e30566046410881a12ca5017e0d394a280931bdc009870f28fa0fec02f864904a206ec024862d025e4ff422b847b0d424c747d185a928e2292202acf13000a00e42f4866f00262b442ad8d352b0e04ac28d807901521bec579922f00bd00ae009802b15a20154789855f040e018a02ac01300562b44084801300aa04fa015c1092b0e004c039805f024e0544337802b077a469432488d91a6a012428b81eb02c6417a015c109002601cc093805f0cde17a40dd802b22824fec0f5811b2c1500ae337802a82a3004c039805f0212561c0938a33151613e40a94127821201cc07f8127151619bcac38d350092066c1a681fb10f1049e07f81090b6e06ec14e8251272904260028a45024e0014084412780e608340028013155a00e402f83a9021f22641de4073800a01cc0548039148a19b4a09810e80e7004c039820511b2049cac381d8824f00148d2803880e700140398a45021300e407fc013236e04fa039d58700e501562ad805481a717bc06480d305662f7a07ac32b255243ec0d2839c819f434c00e405580aa53a2039c5e922e201ca03cc15d20bd00160028019024d00164f18127057217e4384807901ea033c07880ff03064a24325864702122c3c5d58b432a4217bc4c5807d000a2c3406181512316155cb508450800b0ea400240ff93c6) (ReplayFast.packedGroup 6 0x3640c881970dd20e6c1cf83032105065e0a785db003906460a781e103fd03660a7809f01f203640f681f703ea134c27240f985660e7c1ce86e72ab903660a781670e8603640fb81e920f103660b3814f01b203dc07c80c707822d641ce40d981b2345c0f3943b0039059e0fc92fc81c3059c0f581f48147035c0ae9539021d01e605280df2a7204fa013c02700b201e40cb819b01464614339956921160382051c0a3230d03c603992ab02a5028e013834500a60cec03c805901e2513433982a31a7901e611c802700b2082c03c8879060e1b9c1c8862b10ed01e60fd8027804e053c0c082ad10e2019c1ce81ed001e095c3a1402780f2009c05182ad237a0e7437383a3001e462c05286810345028e03c80270ce60ab48de839d00d21b9c1d18267034608da013c191064a028c33982ad1f52009c98b4191832208da11ec5ad1f1600120c8c07903120644b0f86812cdd064603c8189074606420e1c13503b2007204bc01300a501e604b80790ce60ab48de839d06760d141d181c30396527404c409780f2065c15685ef011e4f4404b8f3f20e901e611e818100f2003c11cc2ad073901e630880a3010201e404a82390d2e0ab40e386730d5243b4340830d01c3009c6a440a3855a19cc05185a501ce5c3c957874301c2272211ec61100fe00640dd85e500e61424009908700a507660d381d901b108e604a84db00f107de0c0814f03ed08de03c92ab02c5032e06a80cb0aed08d60a69337026108c60749337031d08b604a8099030a48ca00dc20d2afa006c009821725060852056c0132afa08b4029401b80361d042ea80668037006c545816d002655f4116800d003655f4009866f103a02b42cd806c8037004cabe85a900360e8c11a801b074655f403f85a9042e4cac99b80ae803708c4009957d00fe05b410b820d0baa08bc11b8189051206dc00d9483025508de8d9839a846355f4009821704624a0c02483ad021108c6abe80130b52085c11882348013002439742359f120122118cf6d265601ea117c02b001a06f2116c2172505089e0249505031d088602481290069085e009820d26be55f410b421f81fe54e400242199fda01520bbc14302ed06be01981af030d08460158211001a06f408c927f042f084c0c94215841e043c0b68053042a410c006820f021e00ac0de8119042649fc0364215841e043c02982150b3a471a10ac741115e0034109901300d90846107810f02db19c40b6420fa5560122004c049031e1a0434181bb03de0022101c08d03ff04d400e41fd8ada171200ec58b003907de2c6801c83eb163c00e41f18b2200720f7c467003907b6235801c834b069400e41eb88da00720f1c57f003907862dc801c83b3170400e41a78b8600720cfc1a7003906060cf801c82cf147400e414f8b3200720a1c595003904d628b801c823b08cc11a40f5823233fa077d46702cd0246b2d81ba80a7014c0c780910d0203bc007961e81df0124029818f000603b4087409180a6063c0018135021d014e07786730092024407a80530212053c07a809101de014c0a140f58092024407a83750239053e034829b2d0d050e08496b1009102460248673012201a414d82ad2d0e042209ad4070091024600c801d009203fc2848091023b5ac408440f580921a043419697037503be024958700fe0ae40c081bb00e21bf42f28683244a18a49de92f50d560bcc0f09407029d014ebf6805281db4ecc08440c38b5216b4067402582120094aa3801c804b0ae401281bb026a4bd2012c4670bde009445f801f005208e408e40bd89b604c2048c673055a01a404884570af206241ce83a329c902463ba886f0bde0e8c9de81ba80a7024469e8673269a03b4156805327a25774a1980d880a70c34029807f055a19cc37385ef230e01c457d846b2992199a048c2ad018602f4a4c80910dce076411040918d3e19cc06180bd2d261d0ca4c82ad23161dd49e8846d2ba245040488142817b078c339869f00a60ab48c5877508da5cac07a976b20ea024c0a180ef22ae450405e8631089d078e15686e70bea0e7c0d389f681eb19cc156877527a211b407a8743013e15fc54f91bc83bf01c4876813e82f704c4095817b025d024628b8707012107660d3839e83a7456c0dd419983a200ea0c6c073075a01520c3d283006505f609882450299003e00c800e81635154132404d808a0284245802f02fa041c058400f855a19e4a288187055a01341d1818d1d2a06ec03f85e5047e003c0d98602801f01fc74a81bb0dfa179411f86030e661cc40cc85a90d0259f48c5801d0dce17d4007944713ed072e1a98048838f0d34503418780062944156851300062a7c279839f065207b4360410b8792054a043c3c9025d0136194804d0cf2008c39e810b030e13bc363404d86521cf402682ad1651000e00981c703960a9c5c581f91402072c78580032996056c1968d31092e5f0a001c23f2b0e01fc5d4947b29b2020c385808703a63ed40c983590262000c07f41d397521c2ca3d815b0032169a0e5c1c702b60cb439f867920ea42940e7976a8393091c11041c7865a1cfc33c96b880030004a40407f800201fa0bac00102e901a6000806882cf00040b3419d80020672006c0010019020e000808280170004005406d800201b20dfc001134d06ee000831a8367000467d41b18002)))) (q (q (ReplayFast.packedGroup 6 0x473c8e6807f07f6004c06f81bb01c3179430193e50361037e8da81430a1e49fc82f924503e6267c04281fc815702ac0ac40d583d207f2055c7052a5a519c00c801311221c142878805043a152c3908723087605bc8929689088a035409d812d24c602ac1498f353029036602581d708823fe206ac8f323ee086a05ec24513f502e6b52807e804b063c0198049004a585c087402580660e14024818f02da009409f40b7ad0e5ac414d80688147084c00d409f803e19bc0114089807604a402a4075817a04fa030c1850791008e0308105005a008c06a4061803e17a406c802302ea018403a86ff1186058c009810f2a42081c0414075a556018600f80130f7e0122016c02700c2007a011c01f004608fc8c44023802643c400f80230b46027c06c85e90336168c28788232bfe037a011c02322fe0122011d131003e10943a180b924fe04641ac814c803f00b400f814b269d007e009801f01b2008c05c807f02ea047405180890c06091403a40898da2068c04440a3803e05d400980b7036601fc0d083fd01d1007e00980b900fe06cc05b802d003e009c336812d03b61c1c21e80e706760382016c0a30bde00b408f82752029039e2f7863f0c7209dc32a942e805b06cc19d8013005a19b405c807f01c30644044c049048a072a016c0270366004c01180a30bde02dc05c807f01b2039c19d86e3228203840918743226205d403a802d023a0ff412280891185048e2f794730d1e0fbc31c40e7816e036401481230147004c051823f00fe06ec2f280b7004e09ac0dc818100524e7c30187290cda0fec8928194814706ec05b807f0026028c33680d90052039c0ba8509005a1bf4950811d24da0cec0e0411d804601fc05c9469027d00b60d9807f009207b404c4029805200b42fb80de81cf008c03f80b9023a039c09f411d9d265552073c1b301b201240b3967c814706cc00980e70146047412040e7804602dc0d9807f0172009c3a1913103b5028e01381b3002606ec01180b7017201fc39481df1d26028c03c81e1273e039c0be41e1aa56063a0efc013004e01fc0dd85e5016e077c0d881950c05077e0d981bb004602dc03f80b900e21abc0878131061e077a0edc1bb0146076c187939f00e2091411341db831e0654a3640e7861e01c487640b7804602dc0d9802301ce19c43a1850f03c21acc0ed41e1a3364dc46928903166102f605e818e8367008c0d990f1016d06ce0d981e107f6533a0f0c1e1004606cc4ba85a3040a004c03f813f0262063c26d804910065eac0dd41b3836608140418023017201fc33681752a4a01d20d9c013040a020c011807f017207e41048a170376087c0d9946d019a04fc0989535031d06ce03f81a1024a06ca0f0c07f00ca02e20d9c0b900fe4cdc0d040b78ce202da066c13f274203fa011c20d0026167c01180cd017201fc0c8d469029b05340c741678752043a011c013009201fc05c8245004619c48f2835907f65f740d94023817201fc011801328d20122011c01300fe008c05c816728d213e40c7418b8d0606ea0b3c10500fe02e4a34810e829b13e408740e983da04ba070c13102fa0d4a06fc02f056a605433484cd0d09034e009810e8173009c05780270022078202ed39500fd0046106802703ee037c05c814d002203ac030807f07fa034c02e40df81d2009c07080af00ba004407581f701be062c2d2819081d3009c057805d0022037c2e58941040a07da070c02700220174338814d0cde01fc07583fd01a707dc98982051281017601380d90cde01fc00880eb0ce205341fe81f7029e056c0c58181026a24040fa4011804e017400881f712ea03a4bd680e1037500460c080111a7e034a070c02701be52fc05740d38b46060407081b92c8653b202ec02703ee25d407480df0ce2036405794bf0376034c02e816683b7108420691951206076c0dc41f7804e035c01381d283db009ca3481d3a55602ba0d1c5e30d92230a0bac02701d6004c07f81d302ea06ec00980ff28a64c9a0bac1a3000a01cc37e8175020a4cfc0a941a3804e03ac00980ff00e603640118061002a01fc2d681a32ab2549a0bac01501b201cc2d692f281ab02dc06c80d502ea01cc00292dd02a105d606a807501b249dc0cb40d582ea01d205bc5a501aa027c0138075016e079e05781e1a556035a05bc027016e1d0c03081d3a8d201fa0d1c02701b203ac039952706761b34498839a81ab02dc03a802701b2062406a874300c201fc0d181d301d601cca9385ad1f31074e01380b70e86018403f80d928d249b405741a381be0054122850923ca15e41fd845709e65cca06ac07501aa05d600a9521032d035600980d500e605d40cbc2050105035605c818901b208f406c85ad03121bfc39791ad0d021a0c22b81d280eb004c06c804901fe04fc03a80d50b4a02dc3a18191aa1a027a06cc18101b103560098049027e16b406a8013027e01242d68075031e04c494f8013027e03fc10293a080eb004c09f80ff009201d407cc18924da060203ac02700c201fc0098049027e03fc06c85ad0a1201d40d080d5040a4e8429540d580264bbc0874075802604fc02485ad01fe15cc03a93a081971cc404a409f81f2027c0c880d507aa08141cd84170dd21b8c37380cb207a198a0c8c0d50992132c1ea82050736105c99e40f981f2059a06cc14f013e) (q (ReplayFast.packedGroup 6 0x3c3398061033200d2030c04d008219cc09483b880830104016802f26a603aa020c055008201ca026c0d30026083a020d3b302a5008e33880228067027c078802d00660104026818500c24aac11680ae80c3057404c80d70dfe014c097803d8dfe00f40c5873080a71cc4340868321a206ec14d85ef1e4a19ac03f845707fa234c988404d830a00b4020803300c2057404c86ff0e621a0434190d12cb206ea020c06702c900ce019809f00260422019c013006500f637f87310d025a1c14d953a8067014c087802d031e0e949198032805b004c020820f005a0e140c283c9008100b6020803d005a019a01ec04d001200f403d8054809b0104007804d00cd01eea1f803a80cf4aac03d404d8082003c33c81850359010602680a900fe004c087804102ca026401e818521a20a6c03390990c05019e054807f047e0914ad080d6809b004c0a98099008205940b1803d075a551c8678f91026a06242d481f1003a115c046814f010e060ca2d847a8083003c004403d802600f4087804101ae003c0b2804d007a010406b8153011e02440974041807a004c08783fb008200b40b280851fd90106009803d021e0ae40a9804127e200240b2403d87f6004c033802d0102015407f803d011603aa01ec03d00e5022e02a80b90cea03bc309408180ce0204009802d01da0122040c067005a022c33c808f010202461fd83fd2bca01fa047c3fb291d020604081d100c5022e0e983fb22fe021611f824529de01fa033c085011e02441fd81e70026024c107953301060024c03806702524f9c0bd4067806a00ec033833f0115024604780a900fe0ff404280130122064c04d80a900fe1cf41ac84f702f9026e39e813128164292049c013027e00047b68009020502461fd980a811f021403993b300120152042c00f0026014c33c80850112055c01d40858026014c7b6801300a619e40e8800c80fb01ccaa3801480f33fec4758189040501c606781a7011a13d40f780cf01360762036c23f00cf3fb4044835880a34fc408d404d83063db2022c03b27860152018c1bf28290086733800f805e003c01382ad10de587c8c3839d069a008401880c702f219e4194976a8063587c3488d2f206e01c47d440218d220ab48538a511a7a0cbc060802103c500be013804d00a20e8c017870103761a6c1a2806d021500be03c80512402009c156867300624d34bb5804f008a144c8a0802f237a217408a810d0616199c90a848d0dbe019c3a185db0aa500c603c8051060e0e8c013804d055a004c57d80530dce21dc34080310e624f0c039407980a20c5c7d44051804e0ab4437961f07320e7432d84cd00a201d6156839906960d34b0f886f099a0e740388075034a00840508a108043029c010868480eb0ab41cc834d2c3e21bc266839d0ce6023cb2e8f3503de5daa038c2ad07320d341ce807d10dd0136156867300e21b9c1a6866900f20e7403a804d00fb031c049965d03d6450203ac2ad0dce21dc9e880519a7a3ea413d8f35064e014437382ad0ce619a40478075034901e615680710dce21dc9e886730cd248041c98395218e05040268d3d1f5209ec02880758da64e5a026c04d016101c6156867310ba461cb8980c92ad20c2cbb58fa90cce0136232804c80db009c02993c30061002604f800900160cf403681ab2a4e1efc03f406da5060022035c50903461b5202ec183250500c601a92ab0081006e1be801a80530d6411f824500b900660a881290255003611080728013004c0048079001a1a044e1400d80921bfc3978731074616a4004804900f2002c10a813f018600348098a6300d9002603c8211001600ac03c8049027e006409a80090b5200a40c980cd036e17440c48075011a0072014c13f0012012401485d1018601d2014c5a9026a01240c785c928e206ec3418fa1244a1ab41d18031061a0df468490731a6a067c00e40098092063c97c81310dfe002200cc13f0016063c07f91df0b5a3d2c9d092f509aa0242005c071017e002c0a48070801702ac0dd807f0032004c005806b00f200a405e80ae805302ac03890f10e02004c03c8085030a00a42d4872f0d0219b406f872302865b3c079904d03e6396437389cd2bf500a603880ab002643c43808079010a06141d1850f2cc208dc06f87290e46050c2d6821b0e5e495403e86810052597c35e93d72c823cb206fc0ab003201fc89291b507f60464a368186810b02ac03f801900e21c0428787330e6216a43409661046e19b4a5d8143028205dc8929689236a0624083906907f63fe4c0a946d056a017a03cc20f021d01ae055800b0032004c03890f12f5e1cfc19981af00d604c4015800d037a04648da83870e52510448d406b815602f403f400b80e2168c0ad850f2abe04eca6784091a5a02ac03f8019002643c408c8f87005e007c2d181c5030a002c1868187078e54ac087400b877601ac115800b088a0a5a035c01316560a64119960100d6061a038c019015601c4b1d8bb907f601fc03c81bb0026038203cc50f01be152c09b97ad00e20d94a16843d0e0e166c2f9924c80e301c4383843d00f210640b0407981be143c038854b028e5eb482f8b9b028a4454922801921e2596c0b48085047501c644f80130156006403f81bb01be04648788079046206ec03f8071046a34ec34180af0d5e012206fc0ab0032) (ReplayFast.packedGroup 6 0xf24028405b80a6016c02c801100c20244044c059008e1c8c0444091887a022a047c03507522bda037c06101a9002649b83a900de00240908050811701542aa855101aa04d2044c7a300d900860318020803f007cb138030810f014c02d400980120392042c00902bd020e00481388003044400040818012348a03fc00901f9005e00b800080fb0024a8b407b80123c4203cc009227901ce004885c80df0024494406d801251e2035c009088101a60048b1a80cf531c000406380124802030c0092b15017e00495a680bb47d4000405b8e2e000202cc7390001015e38a800080ab1c1400040538e060002028c00902a501360048aa4809300241dd40478012086a022c00912e5010e004897a808300244bf403d801225e201dc009130500de0048aae806b0024558403380122ab2018c009156900be004897c805b002449d402b900a0002014c009144d009e0008019004e0a2c6e382851b9e08946fe802b1bb2519c014802d1bea111421e8df3008617f412487971fe23f2499a8dff04da47c46ea402d8056376400c8027050a373c173828b1b8e37f431189e10f3e1e9c7f387d30862595c25e8df71bfe47c432f8dd480530064013828b1b8e0a146e78dfd0056376415c82c1000e580401487a70fa600b4222848b1bea05cc6fb402d8012000401487a70ffa00640138285070220148fb8723057200ac6ec828b1b8e0b0400387a528f248e415d8dd528ce37f46f9826d0bfa37fc351817e805300240008019004e0a141c0880523ee1c8c15c802b1bb20a2c6e382c1000e1e94a3c923905763754a338dcf044a37f497d93351bea37fc222826c804f00046fe870500563764009801908a6009c22a802904fa015c6e7802f0ea600b47e482b9275a040411185070a8a5bb46db86190c420dac36a402f800200246fc8453087600ac6ec8cf901c647dc00c8381203201bc0b88f051b6e0794afa90a8805b00040158dd9003200a413e8dcf05ce114c21d843d28ce33e40718dfd0ea61d6c7f887b906261a8c6ff914d04523752014c453087a00ac6ec8cf901c637f46e38293006e01bc3a98ff1005100ae00091f7000200646fe82811b9e0a1c6e3828d070200ac3a98fc9266a37fc22984d1004636dc1b68eb71bcd00ae015800100320a046e7838101b6008c0108db706da379a015c019050e371c14690bb19f100a600c827d1b8e03447858f6d03ba3752013c00100320e0438280272ba636fc22985490a8a115438b81111bf610ec20a8723003a1a142b78df6804f376467c80e31b6e000400491f70e0a00641c0801319f237e438b81710e42406469a87531f9a42ac6df80d90336086a012c009060d008e00480f7293d00860049138803f00241d4886a803700241d4815280331c64000401585ea04f2008d52f0001003e8fb8000801b519c000400991e60002002c61d25be5c1c07d40038ce60ab469e961f269a296c1ce820101820a8a000c00b00260014004800d0002000c34f807f000a002408480250092068407080470375003600980010212000c024866f016d001604b800180360004006805f001e001401d8089003e08fc5ff981a801b0044002800d002a4f0c093400d800a00241a880030d3e0ab43399283001a01a437f872f0e62030c1d1801900ea136c9338fa880370ae4004801a803f000402a8005276e00ea00dc001000a0112008c0a3001d000619f801106aa001400782170001004600283510022064c7b64011800a0d44008800d1ed900462e383850036063403e8ff9026a3e440c485a900221ca400e401b8006001400d93f1022e1bfc1d6802900a600f400c401b800a0e1403689ad001d00160029587001e065c03f8005004e006c02a801f00c60ff4007805902061574980401f800a009c00d8055001e0c94610823f040a54c4041401b800a00fcb5e8005001e0c9400180590ce6606c85382a7279a0a6c8008189040a073c0418ed100e600540a892dd0385004600180b700e500160028133013e0042002c01f000a004600880832a620862008c205001d001600f807f048a017c075800f1da2065a001c00f000a000c008809f0036008407580551fda08fc122937700fd008600d80230022003c09281968037006c008809f0026042409f800f000a00840244023800a004c00d8011013e003c9418049027e0424010d547029e056a008c013001e004401080230026003c002800300124a0c084804900563e442d480788047004c007801100420014007800300264a0c117402186fa064a00dc0110036003a008c005001e0ccc321815a800b001400480110046008411f80130062063a002c25f00b60014028805b002200b401f825e805b00b403f805b0026063c0d88fec805b004402d8013031e5d347f64011801e004c002818f005a02b405283250ce60ae404a833d0dfe01ac09a802f00b60044010823f006100be7fd96871f22062414d85a9003a429c83a814f160500b6009818f0012016c19f802d00fe06c41a9402d8012016c04a86ff075a5a1c06280ca801f00b4007825f006a00cc016800f03523db4017805a806b00b4019800f04be06a47b6800900b5003e0268351006601740078041009a00cc95593b70069003e0208033009a08fc0078009047e0d4403093f1287e017c1fd90e30339018601a803b2c2e045a007c04d0066))) (q (ReplayFast.packedGroup 5 0x4c0008003000a4aac005804b00a200ec021804507fa003c01e84db100600bc00380650059001e029843d0be60a4401587230e42017437286e90a36405408f89f7012e02741704005800226fc95580408007003c02340018026002c0038001024a00140b5893700120e8c034917f001608fc0078007024a04640b5802b0e421c8c0368015033634d45e28245000629c2004c00b001100160058005001300040038125012100160058001000e049400d4001800a023c0058005002e007c0b5800700120e8c007813f0aba04640b5802b0e421c8c036801501f2066c69a85cd007216a42a88001087a1d3457980770c8a03d200ac39b00be27ba002c05b02d6001c08c800f00560084030807b0112022c50684470132024c00c80151de63aac77a8e69000a3a2200ac015027d005e005801b15a1001e9418013002e012400f800f027e001c6f4801580161574048400782d60074003800f002a002cac38013282e5fd478d807d079a024c22a4015a506004c00b8049003e003c00a8007003a19cc0b58c21255e02ec12d824d054e015c02d807b01124dc4038806f01260d6c506401582d6011a003c00b00264a0c00b801f0092007415c816b01320c6404b8095000e016403381551b8a33dc6f68dcd24921e5c3a88fc90eaa4cd4bba8def004e021c7754007803a0c9c04a8097063202640099283002e19cc0b58023059a04fc00f804900b601e40148061008e4eec03d81d5000e073400a81c32cfa2a8ca278030802b016c579803727662a72003cdc519ee37b46e68081000e37ac6f78225029e03742d5861d0029008e04a801d063219cc0b5804712160b7c04e805b004601fc78d81c90169005e00e8673055a005c18c80730dce016c05a4017803a0ab43398fa9004a005c033976b00c601d2012c01d269a024c7d4804f055a00cc01281c713ee0adc1f483ef20a900967d482ad0ce601d403180252ed6020c863403382d60084b0f401d806a004c0058055250600cc00e805126a628ca019c03314720c3c1e58032803b4a0c00e8645009a028409f809b00b600da02ec54b00da417a026c05d15e6027c01b401d801e4a0c050813f0aba05ac91b852d0a46141c955804d2aa6023400e40a194824d4c0184055802600d49418055001e04fc050809b801605ac9a98a3325de157404d40a180164a0c007813f00a21574089409f9ffe0c3c99f8a3a80ab4a0c01a8a4100620c3c018866f0bd25294b558aa300aa02ca01ac01325062bdc95580348137477c2d4813500561c8c00ec05513b2007200cc2850031015e02b801881330a3400c40978502006204ac2870031024e14580188123) (q (ReplayFast.packedGroup 2 0x440008013036a0004009804b000e010c00194690059000e00080050006004c0258009007e075a003c001000e01ac1e44007800e002600180850009001e00080130096001c95594691369001e955894a800b003c00980010096000c0028009136a263c005899b07fa001c9f289ba800f001ca34894a8013) (ReplayFast.packedGroup 0 0x1a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37818 : (runProg 6 (evenMask 217) (s37818,get4 s37818 0) p37818).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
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
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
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
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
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
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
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
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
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
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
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
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h27 h28 h30 h46 h54 h58 h61 h64 h69 h80 h84 h91 h94 h100 h107 h108 h116 h117 h127
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u20 := (R u84 Z970 84)
  have u36 := (R u100 Z1818 100)
  have u43 := (R u107 Z2189 107)
  have u53 := (R u117 Z2719 117)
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
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3433 u208 208)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s37818 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3818,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u80 Z794 80),Z5013,(R u80 Z794 80),(R u80 Z794 80)⟩,⟨(R Z1735 u36 36),Z5855,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R Z7168 u108 108) u116 116),(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R (R Z2582 u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4306,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z1001 84),Z5298,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R (R (R Z1950 u46 46) u54 54) u166 166),(R Z6386 u108 108),(R (R (R Z1950 u46 46) u54 54) u166 166),(R (R (R Z1950 u46 46) u54 54) u166 166)⟩,⟨Z2825,(R (R Z7593 u28 28) u108 108),Z2825,Z2825⟩⟩,⟨⟨(R u1 Z392 1),Z4674,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u71 Z1167 71),Z5515,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u100 Z2075 100),Z6794,(R u100 Z2075 100),(R u100 Z2075 100)⟩,⟨(R u57 (R u27 Z3033 27) 57),(R Z7837 u108 108),(R u57 (R u27 Z3033 27) 57),(R u57 (R u27 Z3033 27) 57)⟩⟩,⟨⟨(R u80 Z583 80),Z4836,(R u80 Z583 80),(R u80 Z583 80)⟩,⟨(R u84 Z1440 84),Z5711,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨Z2332,(R Z6990 u116 116),Z2332,Z2332⟩,Z3420⟩⟩,⟨⟨⟨(R u65 Z23 65),Z4041,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u80 Z810 80),Z5045,(R u80 Z810 80),(R u80 Z810 80)⟩,⟨Z1756,Z5994,Z1756,Z1756⟩,⟨Z2622,(R (R Z7253 u28 28) u108 108),Z2622,Z2622⟩⟩,⟨⟨Z292,Z4431,Z292,Z292⟩,⟨(R Z1047 u53 53),Z5338,(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨Z1972,Z6510,Z1972,Z1972⟩,⟨Z2884,(R Z7658 u116 116),Z2884,Z2884⟩⟩,⟨⟨Z453,(R Z4727 u127 127),Z453,Z453⟩,⟨(R u84 Z1215 84),Z5567,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2136,(R Z6876 u116 116),Z2136,Z2136⟩,(R u126 Z3201 126)⟩,⟨⟨Z637,Z4881,Z637,Z637⟩,⟨(R Z1499 u125 125),(R Z5742 u127 127),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u126 Z2391 126),(R Z7023 u108 108),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3501⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4115,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z869,(R Z5207 u127 127),Z869,Z869⟩,⟨(R u107 Z1808 107),Z6082,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R Z2664 u116 116),(R Z7341 u116 116),(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨(R u7 Z316 7),Z4535,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1088,Z5371,Z1088,Z1088⟩,⟨(R u71 Z2007 71),Z6590,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R Z2927 u116 116),(R (R Z7728 u108 108) u116 116),(R Z2927 u116 116),(R Z2927 u116 116)⟩⟩,⟨⟨Z479,Z4777,Z479,Z479⟩,⟨(R u57 Z1244 57),Z5602,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u107 Z2226 107),Z6898,(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R u126 Z3306 126)⟩,⟨⟨(R u80 Z680 80),(R Z4903 u127 127),(R u80 Z680 80),(R u80 Z680 80)⟩,⟨(R (R Z1604 u91 91) u127 127),Z5776,(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,⟨(R u107 Z2438 107),Z7083,(R u107 Z2438 107),(R u107 Z2438 107)⟩,Z3632⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4251 u127 127),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z905 84),Z5263,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u117 Z1900 117),Z6166,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2764 117),(R Z7520 u116 116),(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨(R u7 Z338 7),Z4623,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1128 u94 94),Z5400,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R Z2055 u36 36),(R (R Z6694 u108 108) u116 116),(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R u121 Z2956 121),(R (R Z7761 u28 28) u116 116),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R Z515 u43 43),Z4813,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R Z1336 u94 94),Z5632,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2261,(R Z6930 u116 116),Z2261,Z2261⟩,Z3373⟩,⟨⟨(R u7 Z725 7),Z4966,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u1 Z1663 1),Z5830,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2501 u108 108),(R Z7132 u28 28),(R Z2501 u108 108),(R Z2501 u108 108)⟩,Z3691⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3854,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u80 Z798 80),Z5018,(R u80 Z798 80),(R u80 Z798 80)⟩,⟨(R u100 Z1740 100),(R Z5862 u127 127),(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨Z2605,(R Z7213 u116 116),Z2605,Z2605⟩⟩,⟨⟨Z267,Z4379,Z267,Z267⟩,⟨(R u84 Z1008 84),Z5304,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1954,Z6414,Z1954,Z1954⟩,⟨(R Z2848 u53 53),(R Z7601 u108 108),(R Z2848 u53 53),(R Z2848 u53 53)⟩⟩,⟨⟨(R u65 Z421 65),Z4685,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u71 Z1174 71),(R Z5520 u127 127),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u57 Z2089 57),Z6818,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3071,(R (R Z7851 u108 108) u116 116),Z3071,Z3071⟩⟩,⟨⟨Z599,Z4854,Z599,Z599⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),(R Z5716 u127 127),(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨(R Z2342 u125 125),(R Z6996 u28 28),(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3427⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4059,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u1 Z823 1),(R Z5050 u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1765,Z6010,Z1765,Z1765⟩,⟨(R Z2635 u179 179),(R Z7274 u108 108),(R Z2635 u179 179),(R Z2635 u179 179)⟩⟩,⟨⟨(R Z296 u69 69),Z4447,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1054,Z5344,Z1054,Z1054⟩,⟨Z1976,(R Z6526 u116 116),Z1976,Z1976⟩,⟨(R (R (R Z2899 u54 54) u64 64) u184 184),(R Z7688 u28 28),(R (R (R Z2899 u54 54) u64 64) u184 184),(R (R (R Z2899 u54 54) u64 64) u184 184)⟩⟩,⟨⟨Z459,Z4738,Z459,Z459⟩,⟨(R u84 Z1221 84),Z5572,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2151,Z6885,Z2151,Z2151⟩,(R u126 Z3207 126)⟩,⟨⟨(R Z646 u69 69),Z4886,(R Z646 u69 69),(R Z646 u69 69)⟩,⟨(R u27 Z1560 27),Z5750,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2401,Z7028,Z2401,Z2401⟩,Z3517⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4199,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z887 u20 20),(R Z5234 u127 127),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u100 Z1857 100),Z6114,(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨Z2671,Z7365,Z2671,Z2671⟩⟩,⟨⟨(R u71 Z321 71),Z4559,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),Z5376,(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨(R u71 Z2016 71),Z6618,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z2939 57),(R Z7736 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z483,Z4782,Z483,Z483⟩,⟨(R u121 Z1271 121),Z5609,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u107 Z2233 107),Z6905,(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3321⟩,⟨⟨Z687,Z4934,Z687,Z687⟩,⟨(R (R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64) u160 160),Z5781,(R (R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64) u160 160),(R (R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2459,(R Z7093 u116 116),Z2459,Z2459⟩,Z3642⟩⟩,⟨⟨⟨Z141,Z4274,Z141,Z141⟩,⟨Z910,Z5269,Z910,Z910⟩,⟨(R u117 Z1909 117),Z6246,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R (R u117 Z2770 117) u125 125),(R Z7535 u108 108),(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩⟩,⟨⟨(R u71 Z361 71),Z4643,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u7 Z1137 7),Z5405,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2059,Z6713,Z2059,Z2059⟩,⟨(R u121 Z2963 121),(R (R Z7768 u28 28) u116 116),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R Z540 u91 91),Z4820,(R Z540 u91 91),(R Z540 u91 91)⟩,⟨(R Z1340 u94 94),(R Z5637 u127 127),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R (R Z2267 u36 36) u43 43),(R Z6957 u116 116),(R (R Z2267 u36 36) u43 43),(R (R Z2267 u36 36) u43 43)⟩,Z3380⟩,⟨⟨(R u80 (R u71 Z740 71) 80),(R Z4978 u127 127),(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨(R u65 Z1692 65),(R Z5837 u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z7141 u108 108),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3727⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4010,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u80 Z802 80),Z5031,(R u80 Z802 80),(R u80 Z802 80)⟩,⟨Z1746,(R Z5872 u127 127),Z1746,Z1746⟩,⟨Z2611,(R Z7234 u108 108),Z2611,Z2611⟩⟩,⟨⟨Z271,Z4403,Z271,Z271⟩,⟨(R (R u84 Z1018 84) u116 116),(R Z5311 u127 127),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z1961,Z6450,Z1961,Z1961⟩,⟨(R u117 Z2854 117),(R Z7641 u116 116),(R u117 Z2854 117),(R u117 Z2854 117)⟩⟩,⟨⟨(R u65 Z428 65),Z4698,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1203 u20 20),Z5540,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u121 Z2115 121),Z6834,(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩,⟨⟨Z624,Z4860,Z624,Z624⟩,⟨Z1484,Z5732,Z1484,Z1484⟩,⟨(R Z2347 u125 125),Z7003,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3445⟩⟩,⟨⟨⟨Z35,Z4083,Z35,Z35⟩,⟨(R u65 Z847 65),Z5197,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R Z1790 u36 36) u43 43),Z6030,(R (R Z1790 u36 36) u43 43),(R (R Z1790 u36 36) u43 43)⟩,⟨Z2656,(R Z7289 u108 108),Z2656,Z2656⟩⟩,⟨⟨(R u7 Z303 7),Z4459,(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R u117 Z1062 117),Z5349,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u7 Z1986 7),(R Z6542 u28 28),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2908,(R Z7696 u28 28),Z2908,Z2908⟩⟩,⟨⟨Z464,Z4745,Z464,Z464⟩,⟨(R u84 Z1225 84),Z5578,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),Z6890,(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,(R (R (R Z3233 u61 61) u64 64) u191 191)⟩,⟨⟨(R Z651 u69 69),Z4891,(R Z651 u69 69),(R Z651 u69 69)⟩,⟨(R u27 Z1572 27),Z5766,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R Z2423 u43 43),Z7035,(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z3525⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4215,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z894 84),Z5241,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R (R (R u100 Z1868 100) u108 108) u116 116),(R Z6130 u28 28),(R (R (R u100 Z1868 100) u108 108) u116 116),(R (R (R u100 Z1868 100) u108 108) u116 116)⟩,⟨(R (R Z2692 u20 20) u36 36),Z7391,(R (R Z2692 u20 20) u36 36),(R (R Z2692 u20 20) u36 36)⟩⟩,⟨⟨(R u71 Z329 71),Z4571,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1109,(R Z5381 u127 127),Z1109,Z1109⟩,⟨(R u71 Z2022 71),(R Z6638 u108 108),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z2946 57),(R Z7740 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z487,Z4789,Z487,Z487⟩,⟨Z1288,Z5614,Z1288,Z1288⟩,⟨(R (R u107 Z2237 107) u108 108),(R Z6913 u108 108),(R (R u107 Z2237 107) u108 108),(R (R u107 Z2237 107) u108 108)⟩,Z3327⟩,⟨⟨Z696,Z4942,Z696,Z696⟩,⟨(R u80 Z1640 80),(R Z5788 u127 127),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R (R (R (R Z2480 u16 16) u46 46) u64 64) u176 176),(R Z7103 u108 108),(R (R (R (R Z2480 u16 16) u46 46) u64 64) u176 176),(R (R (R (R Z2480 u16 16) u46 46) u64 64) u176 176)⟩,Z3649⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z4287,(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨(R Z940 u20 20),(R Z5276 u127 127),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1924,Z6350,Z1924,Z1924⟩,⟨(R u126 (R u117 Z2806 117) 126),(R Z7563 u108 108),(R u126 (R u117 Z2806 117) 126),(R u126 (R u117 Z2806 117) 126)⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),Z4654,(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨(R u7 Z1145 7),Z5410,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u100 Z2067 100),Z6722,(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7791 u108 108),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z555,(R Z4825 u127 127),Z555,Z555⟩,⟨(R (R (R u27 Z1365 27) u28 28) u155 155),(R Z5642 u127 127),(R (R (R u27 Z1365 27) u28 28) u155 155),(R (R (R u27 Z1365 27) u28 28) u155 155)⟩,⟨Z2313,Z6973,Z2313,Z2313⟩,Z3386⟩,⟨⟨(R u71 Z748 71),Z4985,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1700 65),(R Z5842 u127 127),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 Z2547 121),Z7146,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3752⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4030,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u80 Z806 80),Z5039,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u100 Z1752 100),Z5978,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨Z2617,Z7245,Z2617,Z2617⟩⟩,⟨⟨Z288,(R Z4418 u127 127),Z288,Z288⟩,⟨(R (R u84 Z1022 84) u116 116),Z5333,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨Z1966,(R Z6494 u28 28),Z1966,Z1966⟩,⟨(R u117 Z2863 117),(R Z7651 u28 28),(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨Z440,(R Z4706 u127 127),Z440,Z440⟩,⟨(R u84 Z1209 84),Z5549,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u121 (R u107 Z2123 107) 121),(R (R Z6844 u28 28) u108 108),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,(R Z3120 u108 108)⟩,⟨⟨Z629,Z4866,Z629,Z629⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z5737 u127 127),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R u126 Z2384 126),Z7010,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3489⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4102,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u65 Z854 65),Z5202,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u100 Z1794 100),Z6058,(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨(R Z2660 u116 116),Z7337,(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4467 u127 127),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1076,Z5365,Z1076,Z1076⟩,⟨(R u7 Z1993 7),(R (R Z6562 u28 28) u116 116),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2920,(R Z7703 u116 116),Z2920,Z2920⟩⟩,⟨⟨Z472,Z4768,Z472,Z472⟩,⟨Z1232,(R Z5585 u127 127),Z1232,Z1232⟩,⟨(R Z2185 u108 108),Z6894,(R Z2185 u108 108),(R Z2185 u108 108)⟩,(R u126 Z3302 126)⟩,⟨⟨(R (R (R (R Z676 u16 16) u30 30) u46 46) u142 142),Z4896,(R (R (R (R Z676 u16 16) u30 30) u46 46) u142 142),(R (R (R (R Z676 u16 16) u30 30) u46 46) u142 142)⟩,⟨(R Z1600 u91 91),Z5771,(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨Z2429,(R Z7049 u108 108),Z2429,Z2429⟩,Z3550⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4235,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z901 84),(R Z5246 u127 127),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1876,Z6146,Z1876,Z1876⟩,⟨(R u117 Z2755 117),(R Z7508 u108 108),(R u117 Z2755 117),(R u117 Z2755 117)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4582,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨Z1121,Z5395,Z1121,Z1121⟩,⟨Z2038,Z6670,Z2038,Z2038⟩,⟨(R u121 Z2951 121),(R Z7753 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z491,Z4794,Z491,Z491⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z5627,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u107 Z2241 107),Z6923,(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3355⟩,⟨⟨(R u7 Z719 7),Z4947,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u80 Z1651 80),Z5825,(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R u80 Z2489 80),Z7123,(R u80 Z2489 80),(R u80 Z2489 80)⟩,Z3665⟩⟩,⟨⟨⟨(R u84 Z184 84),Z4295,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R Z969 u91 91),Z5292,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1937,Z6370,Z1937,Z1937⟩,⟨(R u126 Z2813 126),(R Z7589 u28 28),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),Z4666,(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨(R u71 Z1158 71),(R Z5417 u127 127),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2071,Z6743,Z2071,Z2071⟩,⟨(R u57 Z3020 57),(R Z7819 u108 108),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z574,Z4831,Z574,Z574⟩,⟨(R u84 Z1434 84),Z5650,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),(R Z6980 u116 116),(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,Z3413⟩,⟨⟨(R u80 Z787 80),Z5006,(R u80 Z787 80),(R u80 Z787 80)⟩,⟨Z1706,Z5850,Z1706,Z1706⟩,⟨Z2560,(R Z7163 u108 108),Z2560,Z2560⟩,Z3757⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3823,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u80 Z795 80),Z5014,(R u80 Z795 80),(R u80 Z795 80)⟩,⟨(R Z1736 u36 36),(R Z5856 u127 127),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),Z7203,(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4307,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z1002 84),Z5300,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1951,(R Z6394 u116 116),Z1951,Z1951⟩,⟨Z2830,(R Z7594 u28 28),Z2830,Z2830⟩⟩,⟨⟨(R u1 Z398 1),Z4675,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u71 Z1169 71),Z5516,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2076,Z6795,Z2076,Z2076⟩,⟨(R u121 Z3046 121),(R Z7839 u108 108),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u80 Z584 80),(R Z4837 u127 127),(R u80 Z584 80),(R u80 Z584 80)⟩,⟨(R Z1443 u91 91),Z5712,(R Z1443 u91 91),(R Z1443 u91 91)⟩,⟨Z2334,(R Z6992 u28 28),Z2334,Z2334⟩,Z3422⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4042,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z811,(R Z5046 u127 127),Z811,Z811⟩,⟨Z1757,Z5998,Z1757,Z1757⟩,⟨Z2623,(R (R Z7255 u28 28) u116 116),Z2623,Z2623⟩⟩,⟨⟨Z293,Z4439,Z293,Z293⟩,⟨(R Z1049 u53 53),(R Z5339 u127 127),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z1973,Z6514,Z1973,Z1973⟩,⟨Z2885,(R Z7669 u108 108),Z2885,Z2885⟩⟩,⟨⟨Z454,(R Z4730 u127 127),Z454,Z454⟩,⟨Z1217,Z5569,Z1217,Z1217⟩,⟨Z2138,(R (R Z6879 u108 108) u116 116),Z2138,Z2138⟩,(R u126 Z3202 126)⟩,⟨⟨Z638,(R Z4882 u127 127),Z638,Z638⟩,⟨Z1553,Z5744,Z1553,Z1553⟩,⟨(R u126 Z2393 126),Z7024,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3503⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4118 u127 127),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z873,Z5222,Z873,Z873⟩,⟨(R u100 Z1845 100),(R Z6086 u108 108),(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨Z2665,Z7348,Z2665,Z2665⟩⟩,⟨⟨(R u7 Z317 7),Z4546,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),(R Z5372 u127 127),(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨(R u71 Z2010 71),(R Z6594 u116 116),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2928,(R Z7729 u108 108),Z2928,Z2928⟩⟩,⟨⟨Z480,Z4778,Z480,Z480⟩,⟨(R u57 (R u27 Z1248 27) 57),Z5605,(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,⟨(R u107 Z2228 107),(R Z6899 u116 116),(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R Z3315 u127 127)⟩,⟨⟨(R u80 Z682 80),Z4926,(R u80 Z682 80),(R u80 Z682 80)⟩,⟨(R (R Z1605 u91 91) u127 127),Z5777,(R (R Z1605 u91 91) u127 127),(R (R Z1605 u91 91) u127 127)⟩,⟨(R u107 Z2440 107),Z7084,(R u107 Z2440 107),(R u107 Z2440 107)⟩,Z3633⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4259,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z906 84),Z5265,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1902,(R Z6194 u28 28),Z1902,Z1902⟩,⟨(R (R u117 Z2766 117) u125 125),(R Z7522 u28 28),(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩⟩,⟨⟨(R u7 Z340 7),Z4627,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1129,Z5401,Z1129,Z1129⟩,⟨(R Z2056 u36 36),(R Z6698 u108 108),(R Z2056 u36 36),(R Z2056 u36 36)⟩,⟨(R u121 Z2957 121),(R Z7762 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u107 Z523 107),Z4816,(R u107 Z523 107),(R u107 Z523 107)⟩,⟨(R Z1337 u94 94),Z5633,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R (R Z2263 u36 36) u43 43),Z6931,(R (R Z2263 u36 36) u43 43),(R (R Z2263 u36 36) u43 43)⟩,Z3375⟩,⟨⟨(R u80 (R u71 Z733 71) 80),Z4974,(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨(R u1 Z1666 1),(R Z5831 u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2507,(R (R Z7133 u28 28) u108 108),Z2507,Z2507⟩,Z3694⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3866,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u80 Z799 80),Z5019,(R u80 Z799 80),(R u80 Z799 80)⟩,⟨(R u100 Z1741 100),Z5866,(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨(R Z2607 u116 116),(R Z7217 u28 28),(R Z2607 u116 116),(R Z2607 u116 116)⟩⟩,⟨⟨Z268,Z4383,Z268,Z268⟩,⟨(R u84 Z1010 84),Z5305,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1957,Z6430,Z1957,Z1957⟩,⟨(R Z2849 u53 53),Z7602,(R Z2849 u53 53),(R Z2849 u53 53)⟩⟩,⟨⟨(R u65 Z422 65),Z4686,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u71 Z1175 71),Z5535,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u57 Z2100 57),Z6820,(R u57 Z2100 57),(R u57 Z2100 57)⟩,Z3079⟩,⟨⟨Z609,Z4856,Z609,Z609⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),Z5726,(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨(R Z2344 u125 125),(R (R Z6997 u28 28) u108 108),(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3430⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4067,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u65 Z840 65),Z5054,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z1787 u36 36) u43 43),(R Z6014 u108 108),(R (R Z1787 u36 36) u43 43),(R (R Z1787 u36 36) u43 43)⟩,⟨Z2651,(R Z7279 u108 108),Z2651,Z2651⟩⟩,⟨⟨(R Z297 u69 69),Z4450,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u117 Z1056 117),Z5345,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1977,Z6530,Z1977,Z1977⟩,⟨(R (R (R Z2900 u54 54) u64 64) u184 184),(R Z7692 u28 28),(R (R (R Z2900 u54 54) u64 64) u184 184),(R (R (R Z2900 u54 54) u64 64) u184 184)⟩⟩,⟨⟨Z460,Z4741,Z460,Z460⟩,⟨Z1222,Z5574,Z1222,Z1222⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),Z6887,(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,(R u126 (R (R Z3210 u94 94) u125 125) 126)⟩,⟨⟨(R Z647 u69 69),Z4887,(R Z647 u69 69),(R Z647 u69 69)⟩,⟨Z1563,(R Z5751 u127 127),Z1563,Z1563⟩,⟨Z2403,Z7030,Z2403,Z2403⟩,Z3519⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4203,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z888 u20 20),Z5236,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R (R (R u100 Z1865 100) u108 108) u116 116),Z6118,(R (R (R u100 Z1865 100) u108 108) u116 116),(R (R (R u100 Z1865 100) u108 108) u116 116)⟩,⟨Z2677,Z7383,Z2677,Z2677⟩⟩,⟨⟨(R u71 Z322 71),Z4561,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1103,Z5377,Z1103,Z1103⟩,⟨(R u71 Z2018 71),(R Z6622 u116 116),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z2940 57),(R (R Z7737 u28 28) u108 108),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z484,(R Z4783 u127 127),Z484,Z484⟩,⟨(R u121 Z1279 121),Z5610,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u107 Z2234 107),Z6906,(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3322⟩,⟨⟨(R u80 Z689 80),Z4935,(R u80 Z689 80),(R u80 Z689 80)⟩,⟨(R (R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64) u160 160),(R Z5782 u127 127),(R (R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64) u160 160),(R (R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64) u160 160)⟩,⟨(R (R (R Z2475 u46 46) u64 64) u176 176),(R Z7097 u28 28),(R (R (R Z2475 u46 46) u64 64) u176 176),(R (R (R Z2475 u46 46) u64 64) u176 176)⟩,Z3644⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4275,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z915,Z5270,Z915,Z915⟩,⟨(R u117 Z1911 117),(R Z6254 u28 28),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R (R u117 Z2771 117) u125 125),(R Z7537 u116 116),(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R Z4646 u127 127),(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨(R u7 Z1139 7),Z5406,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u100 Z2061 100),Z6717,(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z7778 u108 108),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z546,Z4821,Z546,Z546⟩,⟨(R u27 Z1355 27),Z5638,(R u27 Z1355 27),(R u27 Z1355 27)⟩,⟨(R Z2268 u36 36),(R Z6961 u28 28),(R Z2268 u36 36),(R Z2268 u36 36)⟩,Z3382⟩,⟨⟨(R u71 Z742 71),Z4981,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1694 65),Z5838,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2541 121),Z7142,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3729⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4011,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u80 Z803 80),Z5034,(R u80 Z803 80),(R u80 Z803 80)⟩,⟨(R u100 Z1749 100),Z5954,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R Z2612 u116 116),(R Z7236 u116 116),(R Z2612 u116 116),(R Z2612 u116 116)⟩⟩,⟨⟨Z285,Z4411,Z285,Z285⟩,⟨(R (R u84 Z1019 84) u116 116),(R Z5312 u127 127),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1962,(R Z6454 u28 28),Z1962,Z1962⟩,⟨(R u117 Z2855 117),(R Z7647 u28 28),(R u117 Z2855 117),(R u117 Z2855 117)⟩⟩,⟨⟨(R u65 Z430 65),Z4699,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1205 u20 20),Z5544,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u121 Z2117 121),(R Z6837 u116 116),(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188)⟩,⟨⟨Z625,Z4862,Z625,Z625⟩,⟨Z1485,Z5733,Z1485,Z1485⟩,⟨(R u126 Z2377 126),Z7004,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3446⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4091,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u65 Z849 65),Z5198,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1791 u43 43),Z6038,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2657,(R Z7322 u28 28),Z2657,Z2657⟩⟩,⟨⟨(R u7 Z304 7),Z4462,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u117 Z1064 117),Z5350,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u7 Z1987 7),(R Z6546 u28 28),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2912,Z7699,Z2912,Z2912⟩⟩,⟨⟨Z467,Z4748,Z467,Z467⟩,⟨(R u84 Z1226 84),Z5579,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2171,(R Z6891 u28 28),Z2171,Z2171⟩,(R (R (R Z3234 u61 61) u64 64) u191 191)⟩,⟨⟨Z652,Z4892,Z652,Z652⟩,⟨Z1577,(R Z5767 u127 127),Z1577,Z1577⟩,⟨(R Z2426 u43 43),(R Z7043 u28 28),(R Z2426 u43 43),(R Z2426 u43 43)⟩,Z3545⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4223,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z895,Z5242,Z895,Z895⟩,⟨(R (R (R u100 Z1869 100) u108 108) u116 116),Z6134,(R (R (R u100 Z1869 100) u108 108) u116 116),(R (R (R u100 Z1869 100) u108 108) u116 116)⟩,⟨(R u117 Z2748 117),Z7396,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u71 Z330 71),Z4578,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1112,Z5391,Z1112,Z1112⟩,⟨(R u71 Z2023 71),(R Z6646 u116 116),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z2947 57),(R Z7742 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z488,Z4791,Z488,Z488⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z5615,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R (R u107 Z2238 107) u108 108),Z6919,(R (R u107 Z2238 107) u108 108),(R (R u107 Z2238 107) u108 108)⟩,Z3351⟩,⟨⟨(R Z703 u94 94),Z4944,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1641,Z5817,Z1641,Z1641⟩,⟨Z2482,Z7107,Z2482,Z2482⟩,Z3651⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z4290,(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨(R u84 Z944 84),Z5286,(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1925,Z6354,Z1925,Z1925⟩,⟨(R u126 (R u117 Z2807 117) 126),(R Z7568 u28 28),(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩⟩,⟨⟨(R u71 Z366 71),Z4655,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u7 Z1146 7),(R Z5411 u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u100 Z2068 100),Z6725,(R u100 Z2068 100),(R u100 Z2068 100)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R (R Z7792 u108 108) u116 116),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z561,Z4827,Z561,Z561⟩,⟨(R u84 Z1431 84),Z5644,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),Z6974,(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,Z3388⟩,⟨⟨(R u71 Z749 71),Z4988,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1701 65),Z5844,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 Z2548 121),Z7147,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3753⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4031,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u80 Z807 80),Z5040,(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R u100 Z1753 100),Z5982,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨Z2619,(R Z7246 u116 116),Z2619,Z2619⟩⟩,⟨⟨Z289,(R Z4419 u127 127),Z289,Z289⟩,⟨Z1023,Z5334,Z1023,Z1023⟩,⟨Z1968,Z6498,Z1968,Z1968⟩,⟨(R u117 Z2864 117),Z7654,(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨Z443,(R Z4707 u127 127),Z443,Z443⟩,⟨Z1210,(R Z5550 u127 127),Z1210,Z1210⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6851,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,(R (R Z3121 u108 108) u116 116)⟩,⟨⟨Z631,(R Z4867 u127 127),Z631,Z631⟩,⟨(R (R Z1496 u94 94) u125 125),Z5738,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R u126 Z2386 126),Z7016,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3491⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4103,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u65 Z856 65),Z5203,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u107 (R u100 Z1796 100) 107),(R Z6062 u28 28),(R u107 (R u100 Z1796 100) 107),(R u107 (R u100 Z1796 100) 107)⟩,⟨(R Z2661 u116 116),Z7338,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u7 Z310 7),Z4523,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1077,Z5366,Z1077,Z1077⟩,⟨(R u7 Z1995 7),(R Z6566 u28 28),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2924,(R Z7714 u108 108),Z2924,Z2924⟩⟩,⟨⟨Z473,Z4771,Z473,Z473⟩,⟨Z1235,(R Z5586 u127 127),Z1235,Z1235⟩,⟨(R Z2186 u108 108),Z6895,(R Z2186 u108 108),(R Z2186 u108 108)⟩,(R u126 Z3303 126)⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),(R Z4897 u127 127),(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨(R (R Z1601 u91 91) u127 127),Z5772,(R (R Z1601 u91 91) u127 127),(R (R Z1601 u91 91) u127 127)⟩,⟨Z2431,(R Z7051 u116 116),Z2431,Z2431⟩,Z3551⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4243,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z902 84),Z5258,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1893,Z6150,Z1893,Z1893⟩,⟨(R u117 Z2757 117),(R Z7510 u116 116),(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨Z334,Z4583,Z334,Z334⟩,⟨(R Z1124 u94 94),(R Z5396 u127 127),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2044,(R Z6674 u108 108),Z2044,Z2044⟩,⟨(R u121 Z2952 121),(R Z7754 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z492,Z4796,Z492,Z492⟩,⟨Z1317,Z5629,Z1317,Z1317⟩,⟨Z2254,Z6926,Z2254,Z2254⟩,Z3357⟩,⟨⟨(R u7 Z720 7),Z4949,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u80 Z1652 80),Z5826,(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨(R u80 Z2490 80),(R Z7126 u116 116),(R u80 Z2490 80),(R u80 Z2490 80)⟩,Z3670⟩⟩,⟨⟨⟨(R u100 (R u84 Z186 84) 100),Z4302,(R u100 (R u84 Z186 84) 100),(R u100 (R u84 Z186 84) 100)⟩,⟨(R u84 Z997 84),Z5293,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R (R (R Z1945 u46 46) u54 54) u166 166),Z6374,(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R (R Z1945 u46 46) u54 54) u166 166)⟩,⟨(R u126 Z2815 126),(R Z7590 u28 28),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u71 Z370 71),Z4667,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u71 Z1161 71),Z5510,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2072,(R Z6754 u28 28),Z2072,Z2072⟩,⟨(R u57 (R u27 Z3022 27) 57),(R Z7823 u108 108),(R u57 (R u27 Z3022 27) 57),(R u57 (R u27 Z3022 27) 57)⟩⟩,⟨⟨Z575,Z4832,Z575,Z575⟩,⟨(R u84 Z1435 84),(R Z5651 u127 127),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2323,(R Z6982 u28 28),Z2323,Z2323⟩,Z3415⟩,⟨⟨(R u80 Z788 80),Z5009,(R u80 Z788 80),(R u80 Z788 80)⟩,⟨Z1712,(R Z5851 u127 127),Z1712,Z1712⟩,⟨Z2564,Z7164,Z2564,Z2564⟩,Z3795⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3824,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u80 Z796 80),Z5015,(R u80 Z796 80),(R u80 Z796 80)⟩,⟨(R Z1738 u36 36),Z5860,(R Z1738 u36 36),(R Z1738 u36 36)⟩,⟨(R (R (R Z2586 u54 54) u58 58) u178 178),Z7204,(R (R (R Z2586 u54 54) u58 58) u178 178),(R (R (R Z2586 u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4311 u127 127),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z1004 84),Z5301,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1952,Z6398,Z1952,Z1952⟩,⟨Z2834,(R (R Z7595 u28 28) u116 116),Z2834,Z2834⟩⟩,⟨⟨(R u65 Z415 65),Z4682,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u71 Z1171 71),Z5518,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2080,(R Z6804 u116 116),Z2080,Z2080⟩,⟨(R u121 (R u107 Z3047 107) 121),(R (R Z7844 u108 108) u116 116),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R u80 Z589 80),Z4852,(R u80 Z589 80),(R u80 Z589 80)⟩,⟨Z1447,Z5714,Z1447,Z1447⟩,⟨Z2336,(R Z6993 u28 28),Z2336,Z2336⟩,Z3424⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4046 u127 127),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u1 Z814 1),Z5048,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1758,Z6002,Z1758,Z1758⟩,⟨Z2632,Z7260,Z2632,Z2632⟩⟩,⟨⟨(R Z294 u69 69),Z4442,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1051,Z5341,Z1051,Z1051⟩,⟨Z1974,(R Z6518 u108 108),Z1974,Z1974⟩,⟨Z2888,(R Z7674 u108 108),Z2888,Z2888⟩⟩,⟨⟨Z456,(R Z4731 u127 127),Z456,Z456⟩,⟨(R u84 Z1219 84),Z5570,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2140,(R Z6883 u116 116),Z2140,Z2140⟩,(R u126 Z3204 126)⟩,⟨⟨Z641,Z4883,Z641,Z641⟩,⟨(R u27 Z1554 27),Z5745,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u126 Z2394 126),(R Z7025 u116 116),(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3505⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4119 u127 127),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z882,Z5232,Z882,Z882⟩,⟨(R u100 Z1848 100),(R Z6094 u116 116),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2667,Z7350,Z2667,Z2667⟩⟩,⟨⟨(R u71 Z319 71),Z4547,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),Z5374,(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨(R u71 Z2012 71),Z6598,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R Z2929 u116 116),(R Z7734 u28 28),(R Z2929 u116 116),(R Z2929 u116 116)⟩⟩,⟨⟨Z481,Z4779,Z481,Z481⟩,⟨(R u121 Z1268 121),Z5606,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u107 Z2230 107),Z6900,(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3317⟩,⟨⟨Z683,Z4929,Z683,Z683⟩,⟨Z1606,(R Z5778 u127 127),Z1606,Z1606⟩,⟨(R Z2451 u127 127),Z7086,(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3635⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4263,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z907,Z5266,Z907,Z907⟩,⟨(R u117 Z1903 117),(R Z6218 u108 108),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R (R u117 Z2767 117) u125 125),(R (R Z7527 u28 28) u108 108),(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩⟩,⟨⟨(R u7 Z341 7),Z4631,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u7 Z1132 7),(R Z5402 u127 127),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u100 Z2057 100),(R Z6702 u116 116),(R u100 Z2057 100),(R u100 Z2057 100)⟩,⟨(R u121 Z2961 121),(R (R (R Z7764 u28 28) u108 108) u116 116),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u107 Z526 107),Z4818,(R u107 Z526 107),(R u107 Z526 107)⟩,⟨Z1338,Z5635,Z1338,Z1338⟩,⟨(R (R Z2264 u36 36) u43 43),(R Z6949 u28 28),(R (R Z2264 u36 36) u43 43),(R (R Z2264 u36 36) u43 43)⟩,Z3376⟩,⟨⟨(R u80 (R u71 Z736 71) 80),Z4976,(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨(R u1 Z1672 1),Z5835,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u57 Z2509 57),(R Z7134 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3696⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3868,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u80 Z800 80),(R Z5020 u127 127),(R u80 Z800 80),(R u80 Z800 80)⟩,⟨Z1743,(R Z5867 u127 127),Z1743,Z1743⟩,⟨(R Z2608 u116 116),(R Z7223 u108 108),(R Z2608 u116 116),(R Z2608 u116 116)⟩⟩,⟨⟨Z269,Z4391,Z269,Z269⟩,⟨(R u84 Z1013 84),(R Z5306 u127 127),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1959,(R Z6434 u108 108),Z1959,Z1959⟩,⟨Z2850,(R Z7633 u28 28),Z2850,Z2850⟩⟩,⟨⟨(R u65 Z424 65),Z4687,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1182,Z5536,Z1182,Z1182⟩,⟨(R u57 Z2102 57),(R Z6827 u116 116),(R u57 Z2102 57),(R u57 Z2102 57)⟩,(R (R (R Z3092 u58 58) u64 64) u188 188)⟩,⟨⟨Z620,Z4857,Z620,Z620⟩,⟨(R (R (R Z1471 u30 30) u61 61) u157 157),Z5730,(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z1471 u30 30) u61 61) u157 157)⟩,⟨(R Z2345 u125 125),(R (R Z6999 u28 28) u116 116),(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3441⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4071,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u65 Z843 65),(R Z5055 u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1788 u36 36),(R Z6022 u116 116),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2652,(R Z7283 u108 108),Z2652,Z2652⟩⟩,⟨⟨(R Z298 u69 69),Z4451,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u117 Z1058 117),Z5346,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u7 Z1981 7),(R Z6534 u28 28),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R (R Z2902 u54 54) u64 64) u184 184),(R (R Z7693 u28 28) u108 108),(R (R (R Z2902 u54 54) u64 64) u184 184),(R (R (R Z2902 u54 54) u64 64) u184 184)⟩⟩,⟨⟨Z461,Z4743,Z461,Z461⟩,⟨Z1223,Z5575,Z1223,Z1223⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),Z6888,(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,Z3231⟩,⟨⟨(R Z649 u69 69),(R Z4888 u127 127),(R Z649 u69 69),(R Z649 u69 69)⟩,⟨(R u27 Z1566 27),(R Z5752 u127 127),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2404,(R Z7033 u108 108),Z2404,Z2404⟩,Z3521⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4210,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z891 84),Z5237,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R (R u100 Z1866 100) u108 108),Z6122,(R (R u100 Z1866 100) u108 108),(R (R u100 Z1866 100) u108 108)⟩,⟨(R (R Z2689 u20 20) u36 36),Z7389,(R (R Z2689 u20 20) u36 36),(R (R Z2689 u20 20) u36 36)⟩⟩,⟨⟨(R u71 Z327 71),Z4567,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1105,Z5379,Z1105,Z1105⟩,⟨(R u71 Z2019 71),Z6626,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z2941 57),(R Z7738 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z485,Z4786,Z485,Z485⟩,⟨(R u121 Z1280 121),Z5611,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u107 Z2235 107),Z6908,(R u107 Z2235 107),(R u107 Z2235 107)⟩,Z3323⟩,⟨⟨(R u80 Z691 80),(R Z4936 u127 127),(R u80 Z691 80),(R u80 Z691 80)⟩,⟨Z1637,Z5786,Z1637,Z1637⟩,⟨(R (R (R (R Z2477 u16 16) u46 46) u64 64) u176 176),Z7098,(R (R (R (R Z2477 u16 16) u46 46) u64 64) u176 176),(R (R (R (R Z2477 u16 16) u46 46) u64 64) u176 176)⟩,Z3645⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4283,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z917,Z5274,Z917,Z917⟩,⟨(R u117 Z1914 117),Z6270,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u126 (R u117 Z2800 117) 126),(R Z7548 u108 108),(R u126 (R u117 Z2800 117) 126),(R u126 (R u117 Z2800 117) 126)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4647 u127 127),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u7 Z1141 7),(R Z5407 u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u100 Z2062 100),Z6719,(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7783 u108 108),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z548,Z4823,Z548,Z548⟩,⟨(R u27 Z1358 27),Z5640,(R u27 Z1358 27),(R u27 Z1358 27)⟩,⟨Z2295,Z6965,Z2295,Z2295⟩,Z3384⟩,⟨⟨(R u71 Z745 71),Z4983,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1695 65),Z5840,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2542 121),(R Z7143 u116 116),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3732⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4026,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u80 Z804 80),Z5036,(R u80 Z804 80),(R u80 Z804 80)⟩,⟨(R u100 Z1750 100),Z5958,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨Z2613,Z7239,Z2613,Z2613⟩⟩,⟨⟨Z286,Z4414,Z286,Z286⟩,⟨(R (R u84 Z1020 84) u116 116),Z5327,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z1963,(R Z6478 u108 108),Z1963,Z1963⟩,⟨Z2857,(R (R Z7648 u28 28) u108 108),Z2857,Z2857⟩⟩,⟨⟨(R u65 Z431 65),Z4702,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1207 u20 20),Z5545,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u121 Z2119 121),(R Z6839 u28 28),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3104⟩,⟨⟨Z626,Z4863,Z626,Z626⟩,⟨Z1487,Z5735,Z1487,Z1487⟩,⟨(R u126 Z2380 126),(R Z7005 u108 108),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3447⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4095,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u65 Z851 65),Z5200,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u100 Z1792 100),Z6046,(R u100 Z1792 100),(R u100 Z1792 100)⟩,⟨Z2658,Z7332,Z2658,Z2658⟩⟩,⟨⟨(R u7 Z305 7),Z4463,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u117 Z1067 117),(R Z5351 u127 127),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u7 Z1990 7),(R Z6550 u28 28),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2913,(R Z7701 u108 108),Z2913,Z2913⟩⟩,⟨⟨Z469,Z4749,Z469,Z469⟩,⟨(R u84 Z1227 84),(R Z5580 u127 127),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2180,Z6892,Z2180,Z2180⟩,(R (R (R Z3235 u61 61) u64 64) u191 191)⟩,⟨⟨Z657,(R Z4893 u127 127),Z657,Z657⟩,⟨Z1581,Z5768,Z1581,Z1581⟩,⟨(R Z2427 u43 43),Z7044,(R Z2427 u43 43),(R Z2427 u43 43)⟩,Z3546⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4227,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z897,Z5244,Z897,Z897⟩,⟨(R (R (R u100 Z1870 100) u108 108) u116 116),Z6138,(R (R (R u100 Z1870 100) u108 108) u116 116),(R (R (R u100 Z1870 100) u108 108) u116 116)⟩,⟨(R u117 Z2749 117),(R Z7491 u28 28),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u71 Z331 71),Z4579,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1114,Z5392,Z1114,Z1114⟩,⟨Z2030,(R Z6658 u108 108),Z2030,Z2030⟩,⟨(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R Z7743 u28 28),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩⟩,⟨⟨Z489,Z4792,Z489,Z489⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R Z5616 u127 127),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R (R u107 Z2239 107) u108 108),Z6920,(R (R u107 Z2239 107) u108 108),(R (R u107 Z2239 107) u108 108)⟩,Z3352⟩,⟨⟨Z705,Z4945,Z705,Z705⟩,⟨(R u80 Z1642 80),Z5821,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u80 Z2484 80),Z7113,(R u80 Z2484 80),(R u80 Z2484 80)⟩,Z3661⟩⟩,⟨⟨⟨(R u100 Z182 100),Z4291,(R u100 Z182 100),(R u100 Z182 100)⟩,⟨(R u84 Z947 84),Z5290,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1928,Z6358,Z1928,Z1928⟩,⟨(R u126 Z2809 126),(R Z7578 u28 28),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u71 Z367 71),Z4662,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u7 Z1148 7),Z5415,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u100 Z2069 100),(R Z6738 u28 28),(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨Z3018,(R Z7793 u108 108),Z3018,Z3018⟩⟩,⟨⟨(R (R (R Z572 u16 16) u28 28) u140 140),Z4828,(R (R (R Z572 u16 16) u28 28) u140 140),(R (R (R Z572 u16 16) u28 28) u140 140)⟩,⟨Z1432,Z5645,Z1432,Z1432⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),Z6976,(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,Z3390⟩,⟨⟨(R u71 Z751 71),Z4989,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1703 65),Z5845,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7153,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3754⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4038,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u80 Z808 80),Z5042,(R u80 Z808 80),(R u80 Z808 80)⟩,⟨(R u100 Z1754 100),Z5986,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨Z2620,(R Z7248 u28 28),Z2620,Z2620⟩⟩,⟨⟨Z290,Z4427,Z290,Z290⟩,⟨Z1044,Z5335,Z1044,Z1044⟩,⟨Z1969,Z6502,Z1969,Z1969⟩,⟨(R Z2876 u127 127),(R Z7656 u108 108),(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨Z446,Z4722,Z446,Z446⟩,⟨Z1212,Z5564,Z1212,Z1212⟩,⟨(R u121 Z2126 121),(R Z6852 u108 108),(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R (R Z3123 u108 108) u116 116)⟩,⟨⟨Z632,Z4877,Z632,Z632⟩,⟨(R (R Z1497 u94 94) u125 125),Z5740,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R u126 Z2388 126),(R Z7018 u108 108),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3498⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4111,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z859,Z5205,Z859,Z859⟩,⟨(R u107 (R u100 Z1799 100) 107),Z6074,(R u107 (R u100 Z1799 100) 107),(R u107 (R u100 Z1799 100) 107)⟩,⟨(R Z2662 u116 116),(R Z7339 u108 108),(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R u7 Z314 7),Z4527,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1079,Z5367,Z1079,Z1079⟩,⟨(R u7 Z1996 7),Z6570,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R Z2925 u116 116),(R Z7719 u108 108),(R Z2925 u116 116),(R Z2925 u116 116)⟩⟩,⟨⟨Z476,Z4773,Z476,Z476⟩,⟨(R u57 (R u27 Z1239 27) 57),Z5598,(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩,⟨Z2187,Z6896,Z2187,Z2187⟩,(R u126 Z3304 126)⟩,⟨⟨(R (R (R (R Z678 u16 16) u30 30) u46 46) u142 142),Z4901,(R (R (R (R Z678 u16 16) u30 30) u46 46) u142 142),(R (R (R (R Z678 u16 16) u30 30) u46 46) u142 142)⟩,⟨(R (R Z1602 u91 91) u127 127),(R Z5773 u127 127),(R (R Z1602 u91 91) u127 127),(R (R Z1602 u91 91) u127 127)⟩,⟨(R u107 Z2432 107),(R Z7058 u28 28),(R u107 Z2432 107),(R u107 Z2432 107)⟩,Z3606⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4246,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z903 84),Z5261,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R Z1894 u53 53),(R Z6154 u108 108),(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R u117 Z2758 117),(R Z7512 u28 28),(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4586 u127 127),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1126 u94 94),Z5397,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R Z2052 u36 36),(R Z6682 u116 116),(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R u121 Z2953 121),(R (R Z7755 u28 28) u108 108),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z493,Z4797,Z493,Z493⟩,⟨Z1322,Z5630,Z1322,Z1322⟩,⟨Z2255,Z6927,Z2255,Z2255⟩,Z3359⟩,⟨⟨(R u7 Z722 7),Z4950,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1654 u94 94),(R Z5827 u127 127),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R u80 Z2495 80),(R Z7128 u28 28),(R u80 Z2495 80),(R u80 Z2495 80)⟩,Z3689⟩⟩,⟨⟨⟨(R u100 (R u84 Z187 84) 100),Z4303,(R u100 (R u84 Z187 84) 100),(R u100 (R u84 Z187 84) 100)⟩,⟨(R u84 Z998 84),Z5296,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R (R (R Z1948 u46 46) u54 54) u166 166),Z6378,(R (R (R Z1948 u46 46) u54 54) u166 166),(R (R (R Z1948 u46 46) u54 54) u166 166)⟩,⟨(R u126 Z2816 126),(R Z7591 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z387,(R Z4670 u127 127),Z387,Z387⟩,⟨(R u71 Z1163 71),Z5511,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u100 Z2073 100),Z6755,(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨(R u57 Z3029 57),(R Z7829 u108 108),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u80 Z577 80),Z4833,(R u80 Z577 80),(R u80 Z577 80)⟩,⟨(R u84 Z1437 84),(R Z5652 u127 127),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨Z2325,Z6987,Z2325,Z2325⟩,Z3417⟩,⟨⟨(R u80 Z790 80),Z5010,(R u80 Z790 80),(R u80 Z790 80)⟩,⟨Z1729,(R Z5852 u127 127),Z1729,Z1729⟩,⟨Z2576,(R Z7165 u116 116),Z2576,Z2576⟩,Z3799⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3825,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u80 Z797 80),Z5016,(R u80 Z797 80),(R u80 Z797 80)⟩,⟨(R u100 Z1739 100),(R Z5861 u127 127),(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨Z2596,(R Z7211 u108 108),Z2596,Z2596⟩⟩,⟨⟨Z247,Z4371,Z247,Z247⟩,⟨(R u84 Z1007 84),(R Z5302 u127 127),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1953,(R Z6410 u28 28),Z1953,Z1953⟩,⟨(R Z2847 u53 53),(R Z7596 u28 28),(R Z2847 u53 53),(R Z2847 u53 53)⟩⟩,⟨⟨(R u65 Z418 65),Z4683,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u71 Z1172 71),Z5519,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2083,(R Z6808 u28 28),Z2083,Z2083⟩,⟨(R u121 (R u107 Z3058 107) 121),(R Z7845 u108 108),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R Z596 u108 108),Z4853,(R Z596 u108 108),(R Z596 u108 108)⟩,⟨Z1461,Z5715,Z1461,Z1461⟩,⟨Z2339,(R Z6995 u28 28),Z2339,Z2339⟩,Z3425⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4055,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u1 Z817 1),Z5049,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1763,Z6006,Z1763,Z1763⟩,⟨(R Z2634 u179 179),(R Z7261 u108 108),(R Z2634 u179 179),(R Z2634 u179 179)⟩⟩,⟨⟨(R Z295 u69 69),Z4443,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u117 Z1053 117),Z5342,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1975,Z6522,Z1975,Z1975⟩,⟨Z2897,(R Z7684 u108 108),Z2897,Z2897⟩⟩,⟨⟨Z457,Z4735,Z457,Z457⟩,⟨(R u84 Z1220 84),(R Z5571 u127 127),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2145,Z6884,Z2145,Z2145⟩,(R u126 Z3205 126)⟩,⟨⟨Z644,Z4884,Z644,Z644⟩,⟨Z1557,(R Z5746 u127 127),Z1557,Z1557⟩,⟨Z2396,Z7026,Z2396,Z2396⟩,Z3506⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4191,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z885 u20 20),Z5233,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u100 Z1851 100),Z6102,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨Z2668,Z7364,Z2668,Z2668⟩⟩,⟨⟨(R u71 Z320 71),(R Z4551 u127 127),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),Z5375,(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨(R u71 Z2013 71),(R Z6614 u108 108),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R Z2930 u116 116),(R Z7735 u28 28),(R Z2930 u116 116),(R Z2930 u116 116)⟩⟩,⟨⟨Z482,Z4781,Z482,Z482⟩,⟨(R u121 Z1270 121),(R Z5607 u127 127),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u107 Z2232 107),Z6903,(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3318⟩,⟨⟨Z685,Z4930,Z685,Z685⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z5780,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2454,Z7090,Z2454,Z2454⟩,Z3641⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4271,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z909,(R Z5267 u127 127),Z909,Z909⟩,⟨(R u117 Z1905 117),(R Z6226 u116 116),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R (R u117 Z2769 117) u125 125),(R (R Z7529 u28 28) u116 116),(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩⟩,⟨⟨(R u7 Z344 7),Z4639,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u7 Z1135 7),Z5403,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2058,(R Z6710 u116 116),Z2058,Z2058⟩,⟨(R u121 Z2962 121),(R (R Z7765 u28 28) u108 108),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u107 Z532 107),Z4819,(R u107 Z532 107),(R u107 Z532 107)⟩,⟨(R Z1339 u94 94),Z5636,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R (R Z2266 u36 36) u43 43),(R Z6955 u108 108),(R (R Z2266 u36 36) u43 43),(R (R Z2266 u36 36) u43 43)⟩,Z3378⟩,⟨⟨(R u80 (R u71 Z739 71) 80),Z4977,(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨(R u65 Z1689 65),(R Z5836 u127 127),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 Z2535 121),Z7140,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3725⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3998,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u80 Z801 80),Z5030,(R u80 Z801 80),(R u80 Z801 80)⟩,⟨Z1744,(R Z5868 u127 127),Z1744,Z1744⟩,⟨(R Z2610 u116 116),Z7227,(R Z2610 u116 116),(R Z2610 u116 116)⟩⟩,⟨⟨Z270,Z4399,Z270,Z270⟩,⟨(R u84 Z1017 84),Z5310,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1960,(R Z6442 u116 116),Z1960,Z1960⟩,⟨(R u117 Z2852 117),(R Z7639 u108 108),(R u117 Z2852 117),(R u117 Z2852 117)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4691 u127 127),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1197,Z5539,Z1197,Z1197⟩,⟨(R u121 (R u107 Z2112 107) 121),Z6830,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188)⟩,⟨⟨Z621,(R Z4858 u127 127),Z621,Z621⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),(R Z5731 u127 127),(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨(R Z2346 u125 125),(R Z7000 u28 28),(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3443⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4079,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u65 Z845 65),(R Z5056 u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R Z1789 u36 36) u43 43),Z6026,(R (R Z1789 u36 36) u43 43),(R (R Z1789 u36 36) u43 43)⟩,⟨Z2655,(R (R Z7288 u108 108) u116 116),Z2655,Z2655⟩⟩,⟨⟨(R u7 Z302 7),Z4458,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1060,Z5347,Z1060,Z1060⟩,⟨(R u7 Z1984 7),(R Z6538 u28 28),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R (R Z2904 u54 54) u64 64) u184 184),(R (R Z7695 u28 28) u116 116),(R (R (R Z2904 u54 54) u64 64) u184 184),(R (R (R Z2904 u54 54) u64 64) u184 184)⟩⟩,⟨⟨Z462,Z4744,Z462,Z462⟩,⟨Z1224,(R Z5576 u127 127),Z1224,Z1224⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),Z6889,(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,(R (R (R Z3232 u61 61) u64 64) u191 191)⟩,⟨⟨(R Z650 u69 69),Z4889,(R Z650 u69 69),(R Z650 u69 69)⟩,⟨(R u27 Z1571 27),Z5762,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2411,(R Z7034 u116 116),Z2411,Z2411⟩,Z3524⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4211,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z892 84),Z5239,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R (R u100 Z1867 100) u116 116),Z6126,(R (R u100 Z1867 100) u116 116),(R (R u100 Z1867 100) u116 116)⟩,⟨(R (R Z2691 u20 20) u36 36),(R Z7390 u116 116),(R (R Z2691 u20 20) u36 36),(R (R Z2691 u20 20) u36 36)⟩⟩,⟨⟨(R u71 Z328 71),Z4570,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1108,Z5380,Z1108,Z1108⟩,⟨(R u71 Z2021 71),Z6630,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z2945 57),(R (R Z7739 u28 28) u116 116),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z486,Z4788,Z486,Z486⟩,⟨(R Z1282 u91 91),Z5612,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R (R u107 Z2236 107) u108 108),Z6911,(R (R u107 Z2236 107) u108 108),(R (R u107 Z2236 107) u108 108)⟩,Z3326⟩,⟨⟨(R u80 Z693 80),Z4939,(R u80 Z693 80),(R u80 Z693 80)⟩,⟨(R u80 Z1638 80),(R Z5787 u127 127),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R (R (R (R Z2478 u16 16) u46 46) u64 64) u176 176),Z7102,(R (R (R (R Z2478 u16 16) u46 46) u64 64) u176 176),(R (R (R (R Z2478 u16 16) u46 46) u64 64) u176 176)⟩,Z3647⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z4286,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R u27 Z935 27),Z5275,(R u27 Z935 27),(R u27 Z935 27)⟩,⟨(R Z1919 u69 69),(R Z6286 u116 116),(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨(R u126 (R u117 Z2803 117) 126),(R Z7553 u108 108),(R u126 (R u117 Z2803 117) 126),(R u126 (R u117 Z2803 117) 126)⟩⟩,⟨⟨(R u71 Z364 71),Z4651,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u7 Z1143 7),Z5409,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2064,Z6720,Z2064,Z2064⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7787 u108 108),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z550,Z4824,Z550,Z550⟩,⟨(R (R (R u27 Z1363 27) u28 28) u155 155),Z5641,(R (R (R u27 Z1363 27) u28 28) u155 155),(R (R (R u27 Z1363 27) u28 28) u155 155)⟩,⟨Z2310,(R Z6972 u28 28),Z2310,Z2310⟩,Z3385⟩,⟨⟨(R u71 Z746 71),Z4984,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1698 65),Z5841,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7144,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3750⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4027,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u80 Z805 80),Z5037,(R u80 Z805 80),(R u80 Z805 80)⟩,⟨(R u100 Z1751 100),Z5974,(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨Z2616,(R Z7244 u108 108),Z2616,Z2616⟩⟩,⟨⟨Z287,Z4415,Z287,Z287⟩,⟨(R (R u84 Z1021 84) u116 116),Z5329,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z1965,(R Z6486 u116 116),Z1965,Z1965⟩,⟨Z2858,(R (R Z7650 u28 28) u116 116),Z2858,Z2858⟩⟩,⟨⟨Z436,Z4703,Z436,Z436⟩,⟨(R Z1208 u20 20),Z5548,(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z6843 u28 28),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,(R (R Z3118 u108 108) u116 116)⟩,⟨⟨Z628,Z4865,Z628,Z628⟩,⟨Z1490,Z5736,Z1490,Z1490⟩,⟨(R u126 Z2382 126),Z7006,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3488⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4099,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u65 Z853 65),Z5201,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u107 (R u100 Z1793 100) 107),Z6054,(R u107 (R u100 Z1793 100) 107),(R u107 (R u100 Z1793 100) 107)⟩,⟨Z2659,Z7334,Z2659,Z2659⟩⟩,⟨⟨(R u7 Z306 7),(R Z4466 u127 127),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z1070 u69 69),Z5363,(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨(R u7 Z1992 7),(R (R Z6554 u28 28) u108 108),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2914,Z7702,Z2914,Z2914⟩⟩,⟨⟨Z470,(R Z4750 u127 127),Z470,Z470⟩,⟨Z1228,Z5584,Z1228,Z1228⟩,⟨(R Z2183 u108 108),Z6893,(R Z2183 u108 108),(R Z2183 u108 108)⟩,(R u126 Z3301 126)⟩,⟨⟨(R (R (R (R Z675 u16 16) u30 30) u46 46) u142 142),Z4895,(R (R (R (R Z675 u16 16) u30 30) u46 46) u142 142),(R (R (R (R Z675 u16 16) u30 30) u46 46) u142 142)⟩,⟨Z1582,Z5769,Z1582,Z1582⟩,⟨(R u107 Z2428 107),Z7048,(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z3547⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4231,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z899,Z5245,Z899,Z899⟩,⟨Z1871,Z6142,Z1871,Z1871⟩,⟨(R u117 Z2751 117),(R Z7502 u28 28),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u71 Z332 71),Z4581,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1118,Z5394,Z1118,Z1118⟩,⟨Z2032,(R Z6666 u116 116),Z2032,Z2032⟩,⟨(R u121 Z2949 121),(R (R Z7750 u28 28) u108 108),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z490,Z4793,Z490,Z490⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z5626,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨(R (R u107 Z2240 107) u108 108),Z6921,(R (R u107 Z2240 107) u108 108),(R (R u107 Z2240 107) u108 108)⟩,Z3353⟩,⟨⟨(R u7 Z716 7),Z4946,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u80 Z1649 80),Z5823,(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨Z2488,(R Z7116 u116 116),Z2488,Z2488⟩,Z3663⟩⟩,⟨⟨⟨(R u100 (R u84 Z183 84) 100),Z4294,(R u100 (R u84 Z183 84) 100),(R u100 (R u84 Z183 84) 100)⟩,⟨(R u84 Z950 84),(R Z5291 u127 127),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1931,(R Z6362 u28 28),Z1931,Z1931⟩,⟨(R u126 Z2812 126),(R Z7588 u28 28),(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),Z4663,(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨(R u7 Z1149 7),(R Z5416 u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2070,Z6739,Z2070,Z2070⟩,⟨(R u57 Z3019 57),(R Z7814 u108 108),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u80 Z573 80),Z4830,(R u80 Z573 80),(R u80 Z573 80)⟩,⟨Z1433,(R Z5646 u127 127),Z1433,Z1433⟩,⟨(R (R (R Z2319 u46 46) u61 61) u173 173),(R Z6978 u108 108),(R (R (R Z2319 u46 46) u61 61) u173 173),(R (R (R Z2319 u46 46) u61 61) u173 173)⟩,Z3412⟩,⟨⟨(R u80 Z785 80),(R Z4990 u127 127),(R u80 Z785 80),(R u80 Z785 80)⟩,⟨(R u65 Z1704 65),(R Z5846 u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7158,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4039,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u80 Z809 80),Z5044,(R u80 Z809 80),(R u80 Z809 80)⟩,⟨Z1755,(R Z5990 u28 28),Z1755,Z1755⟩,⟨Z2621,(R Z7252 u28 28),Z2621,Z2621⟩⟩,⟨⟨Z291,Z4430,Z291,Z291⟩,⟨(R Z1046 u53 53),Z5337,(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1971,Z6506,Z1971,Z1971⟩,⟨Z2878,Z7657,Z2878,Z2878⟩⟩,⟨⟨Z452,Z4723,Z452,Z452⟩,⟨(R u84 Z1213 84),Z5566,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u121 Z2128 121),Z6853,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u126 Z3200 126)⟩,⟨⟨Z635,Z4878,Z635,Z635⟩,⟨(R (R Z1498 u94 94) u125 125),Z5741,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u126 Z2390 126),Z7022,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3500⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4114,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z864,Z5206,Z864,Z864⟩,⟨(R u107 Z1805 107),Z6078,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R Z2663 u116 116),Z7340,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u7 Z315 7),Z4531,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1082,Z5370,Z1082,Z1082⟩,⟨(R u7 Z1997 7),(R Z6586 u108 108),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R Z2926 u116 116),(R Z7723 u108 108),(R Z2926 u116 116),(R Z2926 u116 116)⟩⟩,⟨⟨Z478,Z4774,Z478,Z478⟩,⟨(R u57 Z1242 57),Z5601,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2188 u108 108),(R Z6897 u108 108),(R Z2188 u108 108),(R Z2188 u108 108)⟩,(R u126 Z3305 126)⟩,⟨⟨(R u80 Z679 80),(R Z4902 u127 127),(R u80 Z679 80),(R u80 Z679 80)⟩,⟨(R Z1603 u127 127),Z5774,(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R u107 Z2434 107),Z7063,(R u107 Z2434 107),(R u107 Z2434 107)⟩,Z3613⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4247,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z904 84),Z5262,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R Z1897 u53 53),(R Z6162 u116 116),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u117 Z2761 117),(R Z7518 u108 108),(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4587 u127 127),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1127 u94 94),Z5398,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R Z2053 u36 36),Z6686,(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R u121 Z2955 121),(R (R Z7759 u28 28) u108 108),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u27 Z499 27),(R Z4798 u127 127),(R u27 Z499 27),(R u27 Z499 27)⟩,⟨Z1328,(R Z5631 u127 127),Z1328,Z1328⟩,⟨Z2258,Z6929,Z2258,Z2258⟩,Z3372⟩,⟨⟨(R u7 Z723 7),(R Z4951 u127 127),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1659,Z5829,Z1659,Z1659⟩,⟨(R u80 Z2500 80),(R Z7131 u28 28),(R u80 Z2500 80),(R u80 Z2500 80)⟩,Z3690⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4305,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z999 84),(R Z5297 u127 127),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),Z6382,(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,⟨(R u126 Z2818 126),(R Z7592 u28 28),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4671 u127 127),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u71 Z1165 71),Z5514,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u100 Z2074 100),(R Z6762 u116 116),(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨(R u57 (R u27 Z3031 27) 57),(R Z7833 u108 108),(R u57 (R u27 Z3031 27) 57),(R u57 (R u27 Z3031 27) 57)⟩⟩,⟨⟨(R u80 Z578 80),Z4835,(R u80 Z578 80),(R u80 Z578 80)⟩,⟨(R u84 Z1438 84),Z5710,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2330,(R Z6988 u108 108),Z2330,Z2330⟩,Z3418⟩,⟨⟨(R u80 Z791 80),(R Z5011 u127 127),(R u80 Z791 80),(R u80 Z791 80)⟩,⟨(R Z1734 u36 36),Z5854,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R (R (R Z2581 u54 54) u58 58) u178 178),Z7166,(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R (R Z2581 u54 54) u58 58) u178 178)⟩,Z3800⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37818 ok37818)
