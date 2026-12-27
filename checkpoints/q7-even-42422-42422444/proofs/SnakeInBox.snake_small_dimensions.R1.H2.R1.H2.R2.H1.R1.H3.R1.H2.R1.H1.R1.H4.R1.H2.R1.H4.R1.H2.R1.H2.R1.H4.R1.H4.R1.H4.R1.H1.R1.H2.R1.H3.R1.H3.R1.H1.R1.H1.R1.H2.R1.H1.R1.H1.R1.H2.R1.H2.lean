import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s28572 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 7896017206044386557996) (lf 155653) (lf 155653)) (node (lf 3288670245) (lf 8486529212276024311894) (lf 3288670245) (lf 3288670245)) (node (lf 48933972254741) (lf 891795196571336726) (lf 48933972254741) (lf 48933972254741)) (lf 7919747134)) (node (node (lf 112161729912964) (lf 9150404814656219037748) (lf 112161729912964) (lf 112161729912964)) (node (lf 132503030833321) (lf 1130485979237498892) (lf 132503030833321) (lf 132503030833321)) (node (lf 15101305045) (lf 909823887121399856) (lf 15101305045) (lf 15101305045)) (lf 3178821)) (node (node (lf 10134659209) (lf 8412634131997808754742) (lf 10134659209) (lf 10134659209)) (node (lf 516145) (lf 1130496975964553252) (lf 516145) (lf 516145)) (lf 61029808365639) (lf 126450683035659)) (node (node (lf 2886000675) (lf 8265096220299510841420) (lf 2886000675) (lf 2886000675)) (node (lf 1663051) (lf 1130534361910591562) (lf 1663051) (lf 1663051)) (lf 974931) (lf 810740297943646248))) (node (node (node (lf 1597603) (lf 7527109346167288709164) (lf 1597603) (lf 1597603)) (node (lf 96768365985928) (lf 1080989262411497562) (lf 96768365985928) (lf 96768365985928)) (node (lf 52232641372183) (lf 792721502327144480) (lf 52232641372183) (lf 52232641372183)) (lf 3178761)) (node (node (lf 3288604689) (lf 8265096207105371308084) (lf 3288604689) (lf 3288604689)) (node (lf 134152566636692) (lf 1130485979774369812) (lf 134152566636692) (lf 134152566636692)) (node (lf 1835231) (lf 7969903271426765963326) (lf 1835231) (lf 1835231)) (lf 3228009)) (node (node (lf 50031738724379) (lf 8486466144289054965814) (lf 50031738724379) (lf 50031738724379)) (node (lf 14161600707) (lf 1130534359494672422) (lf 14161600707) (lf 14161600707)) (lf 57731273498665) (lf 8855193845887406506012)) (node (node (lf 88253503491431971867082756) (lf 9150593979034708475980) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 44535388921869) (lf 8781623031379431981064) (lf 44535388921869) (lf 44535388921869)) (lf 1126035163149254866) (lf 8855256902879259574312))) (node (node (node (lf 10000375941) (lf 8486466138791496826924) (lf 10000375941) (lf 10000375941)) (node (lf 26391299309580) (lf 1117015860944126048) (lf 26391299309580) (lf 26391299309580)) (node (lf 53332287348821) (lf 792723699739787300) (lf 53332287348821) (lf 53332287348821)) (lf 3178773)) (node (node (lf 46732801122323) (lf 98963160776756) (lf 46732801122323) (lf 46732801122323)) (node (lf 450613) (lf 1130494776001740822) (lf 450613) (lf 450613)) (node (lf 1153045214564941984) (lf 111057654382666) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 1008898681950502923)) (node (node (lf 15944730714125) (lf 1026920777712959542) (lf 15944730714125) (lf 15944730714125)) (node (lf 125908377182403) (lf 1130514568956166192) (lf 125908377182403) (lf 125908377182403)) (lf 58830449360938) (lf 9150404801462079504412)) (node (node (lf 125906229502117) (lf 1008922871206723668) (lf 125906229502117) (lf 125906229502117)) (node (lf 5436465223) (lf 7231862348601457147924) (lf 5436465223) (lf 5436465223)) (lf 16712130791) (lf 9150539916047970631720))) (node (node (node (lf 1384585) (lf 1035922479409578028) (lf 1384585) (lf 1384585)) (node (lf 1400999) (lf 1130491476527284232) (lf 1400999) (lf 1400999)) (node (lf 15101272277) (lf 891806191687614506) (lf 15101272277) (lf 15101272277)) (lf 3211559)) (node (node (lf 117108525670533) (lf 1116991671688314932) (lf 117108525670533) (lf 117108525670533)) (node (lf 34088820293658) (lf 1130512368456482842) (lf 34088820293658) (lf 34088820293658)) (lf 57731139018789) (lf 100061598367755)) (node (node (lf 4228128799) (lf 9150548933142830039098) (lf 4228128799) (lf 4228128799)) (node (lf 98531217821735768159698950) (lf 138001863278660) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 1974385) (lf 8855464061865049227292)) (node (node (lf 12282306727) (lf 8855473099850629562452) (lf 12282306727) (lf 12282306727)) (node (lf 12396716473473078771728) (lf 720658410730946582) (lf 12396716473473078771728) (lf 12396716473473078771728)) (lf 2056379) (lf 1008898682622050344)))) (node (node (node (node (lf 155659) (lf 8486313016404165951532) (lf 155659) (lf 155659)) (node (lf 7046832169) (lf 1035945569153761366) (lf 7046832169) (lf 7046832169)) (node (lf 48384216432660) (lf 1071939182068891670) (lf 48384216432660) (lf 48384216432660)) (lf 17249018081)) (node (node (lf 253969) (lf 9150422829054728552500) (lf 253969) (lf 253969)) (node (lf 3557187619) (lf 1130496974353940492) (lf 3557187619) (lf 3557187619)) (node (lf 14832803997) (lf 972874282441506864) (lf 14832803997) (lf 14832803997)) (lf 3227975)) (node (node (lf 14563860617) (lf 9150503894947532996662) (lf 14563860617) (lf 14563860617)) (node (lf 4161142816) (lf 134701180911652) (lf 4161142816) (lf 4161142816)) (lf 4353927054535982596134) (lf 136347495645195)) (node (node (lf 6644129827) (lf 8265105227498765598796) (lf 6644129827) (lf 6644129827)) (node (lf 99739700883462732043010058) (lf 16845176912) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 679987) (lf 810740299017388072))) (node (node (node (lf 1409359877) (lf 7896125292435443646508) (lf 1409359877) (lf 1409359877)) (node (lf 10994520700901422022666) (lf 1117019159478976602) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 122610110881991) (lf 8191210140623480274976) (lf 122610110881991) (lf 122610110881991)) (lf 3326217)) (node (node (lf 1543675923) (lf 8855392017465150701620) (lf 1543675923) (lf 1543675923)) (node (lf 4228309015) (lf 1130496974890811412) (lf 4228309015) (lf 4228309015)) (node (lf 53332690018385) (lf 1071961172301447230) (lf 53332690018385) (lf 53332690018385)) (lf 3309935)) (node (node (lf 85232590957989897477251082) (lf 1008906378532306998) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1613893) (lf 1130512369530224682) (lf 1613893) (lf 1613893)) (lf 66528037642341) (lf 8412526031313100505116)) (node (node (lf 99517145063587) (lf 1035940071595622476) (lf 99517145063587) (lf 99517145063587)) (node (lf 42336164282380) (lf 6493974566855176880140) (lf 42336164282380) (lf 42336164282380)) (lf 2007221) (lf 8486340035802906968104))) (node (node (node (lf 13221666949) (lf 1026915279752085548) (lf 13221666949) (lf 13221666949)) (node (lf 97318390292621) (lf 9150621013826612281444) (lf 97318390292621) (lf 97318390292621)) (node (lf 123709622509781) (lf 8781623046772594769956) (lf 123709622509781) (lf 123709622509781)) (lf 3211543)) (node (node (lf 12147925139) (lf 8486511179185817124916) (lf 12147925139) (lf 12147925139)) (node (lf 991287) (lf 1130512368188047382) (lf 991287) (lf 991287)) (node (lf 6913040483) (lf 1071967769371410506) (lf 6913040483) (lf 6913040483)) (lf 819749693805658123)) (node (node (lf 15944663597068) (lf 8855473083357955145782) (lf 15944663597068) (lf 15944663597068)) (node (lf 15369674949) (lf 134701986414640) (lf 15369674949) (lf 15369674949)) (lf 15906676941) (lf 9150422815860589019164)) (node (node (lf 8412526040113757855906) (lf 1080980466318393428) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 6375989323) (lf 765693307493105684) (lf 6375989323) (lf 6375989323)) (lf 16577781943) (lf 8486466136592473571368))) (node (node (node (lf 614411) (lf 1116987273641803820) (lf 614411) (lf 614411)) (node (lf 1958055) (lf 1103478674856214536) (lf 1958055) (lf 1958055)) (node (lf 16711950553) (lf 972870984980430890) (lf 16711950553) (lf 16711950553)) (lf 3162411)) (node (node (lf 1237015) (lf 7896044233139708969014) (lf 1237015) (lf 1237015)) (node (lf 137451705688218) (lf 1130525562596212762) (lf 137451705688218) (lf 137451705688218)) (lf 57181383196708) (lf 102261695397895)) (node (node (lf 6375596059) (lf 1080966172667232314) (lf 6375596059) (lf 6375596059)) (node (lf 127008023044291) (lf 1130514570432561222) (lf 127008023044291) (lf 127008023044291)) (lf 62129454063665) (lf 9150620974244193681436)) (node (node (lf 127005875298467) (lf 9150666041026793046100) (lf 127005875298467) (lf 127005875298467)) (node (lf 6107603027) (lf 765694405394120726) (lf 6107603027) (lf 6107603027)) (lf 2105589) (lf 1026913081131565096)))) (node (node (node (node (lf 548883) (lf 7527091331768779194412) (lf 548883) (lf 548883)) (node (lf 97318121824421) (lf 1117010363385987158) (lf 97318121824421) (lf 97318121824421)) (node (lf 9003002018649834406084) (lf 7010483408616565243930) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3187075)) (node (node (lf 647199) (lf 8265060178308352278580) (lf 647199) (lf 647199)) (node (lf 92484965266054652776169490) (lf 1130512367516958732) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 6510338139) (lf 8191327243009885143088) (lf 6510338139) (lf 6510338139)) (lf 3195211)) (node (node (lf 87970997764232) (lf 8412670160794827784246) (lf 87970997764232) (lf 87970997764232)) (node (lf 5570601027) (lf 1130500274633703462) (lf 5570601027) (lf 5570601027)) (lf 1108016365720846534) (lf 126450951569419)) (node (node (lf 15235080355) (lf 9150548943038434689100) (lf 15235080355) (lf 15235080355)) (node (lf 13691871426) (lf 138003608305758) (lf 13691871426) (lf 13691871426)) (lf 2007267) (lf 7527091329569755938856))) (node (node (node (lf 2483134469) (lf 9150503889449974857772) (lf 2483134469) (lf 2483134469)) (node (lf 102815948431523) (lf 8486529217773582450784) (lf 102815948431523) (lf 102815948431523)) (node (lf 135804116066455) (lf 972865486348484640) (lf 135804116066455) (lf 135804116066455)) (lf 3293453)) (node (node (lf 10134659219) (lf 8412679166894570913844) (lf 10134659219) (lf 10134659219)) (node (lf 65425170161703) (lf 137998642053140) (lf 65425170161703) (lf 65425170161703)) (node (lf 53332622901280) (lf 1071961172301643838) (lf 53332622901280) (lf 53332622901280)) (lf 810733698323546123)) (node (node (lf 102265051635858) (lf 1080963973643976758) (lf 102265051635858) (lf 102265051635858)) (node (lf 55531042021381) (lf 1130525563669954602) (lf 55531042021381) (lf 55531042021381)) (lf 13282196222757368004648) (lf 9150395794262824747036)) (node (node (lf 125906229436579) (lf 9150666036628746534988) (lf 125906229436579) (lf 125906229436579)) (node (lf 121509793800333) (lf 765688909446594572) (lf 121509793800333) (lf 121509793800333)) (lf 8121147479) (lf 8412634124301227360296))) (node (node (node (lf 319495) (lf 1116987273641672748) (lf 319495) (lf 319495)) (node (lf 1062946280693907620) (lf 1080990361923174502) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 15101272279) (lf 855775195645329446) (lf 15101272279) (lf 15101272279)) (lf 3326231)) (node (node (lf 117110136283283) (lf 8486529193584326639668) (lf 117110136283283) (lf 117110136283283)) (node (lf 8120606761) (lf 1130534358420930582) (lf 8120606761) (lf 8120606761)) (node (lf 15504023779) (lf 999917871512141912) (lf 15504023779) (lf 15504023779)) (lf 1008905279020367879)) (node (node (lf 86322065875085) (lf 9150666024534118629430) (lf 86322065875085) (lf 86322065875085)) (node (lf 117111747289221) (lf 1130512370872401982) (lf 117111747289221) (lf 117111747289221)) (lf 62129856929895) (lf 9150539909450900865052)) (node (node (lf 8412526040113757855876) (lf 1008922871877861460) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 7449862223) (lf 891794097059708948) (lf 7449862223) (lf 7449862223)) (lf 8121147481) (lf 1008898681950912552))) (node (node (node (lf 80999653353768227677749252) (lf 7822239241346715402292) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 62125695672361) (lf 1130514566271811592) (lf 62125695672361) (lf 62125695672361)) (node (lf 52232909905947) (lf 7969849220534656024624) (lf 52232909905947) (lf 52232909905947)) (lf 3309867)) (node (node (lf 10256777044239291965446) (lf 8486340043499488362550) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 4228341815) (lf 1130496975696117792) (lf 4228341815) (lf 4228341815)) (lf 1099008066820260004) (lf 116555346771979)) (node (node (lf 1318945) (lf 8855464078357723643962) (lf 1318945) (lf 1318945)) (node (lf 14564253833) (lf 134703462809670) (lf 14564253833) (lf 14564253833)) (lf 62129386946608) (lf 8412490009113151242280)) (node (node (lf 2751782949) (lf 117654858448982) (lf 2751782949) (lf 2751782949)) (node (lf 14430150867) (lf 792716004769005590) (lf 14430150867) (lf 14430150867)) (lf 2007261) (lf 8855473075661373751336)))) (node (node (node (node (lf 1335429) (lf 8412535047308448284716) (lf 1335429) (lf 1335429)) (node (lf 96768366002340) (lf 123152416637018) (lf 96768366002340) (lf 96768366002340)) (node (lf 9003002018649834291348) (lf 7010510433512864399392) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3260675)) (node (node (lf 5435957261) (lf 8855355988668131672116) (lf 5435957261) (lf 5435957261)) (node (lf 3557072917) (lf 1130525561656688652) (lf 3557072917) (lf 3557072917)) (node (lf 6376087631) (lf 8781650074967428808752) (lf 6376087631) (lf 6376087631)) (lf 3244369)) (node (node (lf 118757994446984) (lf 9150539923744552026166) (lf 118757994446984) (lf 118757994446984)) (node (lf 13624713411) (lf 1130514568285077542) (lf 13624713411) (lf 13624713411)) (lf 1108016365720617126) (lf 136347495776267)) (node (node (lf 29140078370853) (lf 1080976068271882316) (lf 29140078370853) (lf 29140078370853)) (node (lf 13691871426) (lf 6494001586253917896712) (lf 13691871426) (lf 13691871426)) (lf 2023635) (lf 8264961092519480180776))) (node (node (node (lf 4630814725) (lf 9150539918246993887276) (lf 4630814725) (lf 4630814725)) (node (lf 26941055131661) (lf 1035951066711900256) (lf 26941055131661) (lf 26941055131661)) (node (lf 9076770979996205891734) (lf 8781623044573571514400) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3244303)) (node (node (lf 14161207443) (lf 9150548929844295155764) (lf 14161207443) (lf 14161207443)) (node (lf 135252682399910) (lf 1130534358286712852) (lf 135252682399910) (lf 135252682399910)) (node (lf 123709890961569) (lf 1071965570347958342) (lf 123709890961569) (lf 123709890961569)) (lf 1008892084880637963)) (node (node (lf 12483518610) (lf 1008906379203444790) (lf 12483518610) (lf 12483518610)) (node (lf 14295802051) (lf 1130507971886301232) (lf 14295802051) (lf 14295802051)) (lf 58830516477995) (lf 819740900128636956)) (node (node (lf 99517145063557) (lf 8486466160781729382484) (lf 99517145063557) (lf 99517145063557)) (node (lf 1062970472097464460) (lf 8781623033578455236620) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 974903) (lf 8412670153098246389800))) (node (node (node (lf 1188959098322862084) (lf 8486529189186280128556) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 1450155) (lf 1130480481410842632) (lf 1450155) (lf 1450155)) (node (lf 1777879) (lf 792726999885283370) (lf 1777879) (lf 1777879)) (lf 3178789)) (node (node (lf 12147925125) (lf 1035926877456089140) (lf 12147925125) (lf 12147925125)) (node (lf 34638576115755) (lf 1130496975293464602) (lf 34638576115755) (lf 34638576115755)) (lf 15504007331) (lf 1080962874132037643)) (node (node (lf 990878240020267148) (lf 954865382698156090) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1630279) (lf 138001460822078) (lf 1630279) (lf 1630279)) (lf 7449960527) (lf 1116978477548650524)) (node (node (lf 10847144912192706764806) (lf 1026937270387376212) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 62128917192721) (lf 5903651740395191353366) (lf 62128917192721) (lf 62128917192721)) (lf 140754200477940) (lf 1080956277062582312))) (node (node (node (lf 112711552835717) (lf 8412535051706494795828) (lf 112711552835717) (lf 112711552835717)) (node (lf 11216124826914660876304) (lf 1130525561388253192) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 51683154083866) (lf 7969876242132420296752) (lf 51683154083866) (lf 51683154083866)) (lf 3309873)) (node (node (lf 14429905047) (lf 7822338321638029361206) (lf 14429905047) (lf 14429905047)) (node (lf 4228341815) (lf 137999447359520) (lf 4228341815) (lf 4228341815)) (lf 1892455) (lf 1035945568885194763)) (node (node (lf 1335331) (lf 9150620990736868098106) (lf 1335331) (lf 1335331)) (node (lf 13289160840) (lf 138002265931850) (lf 13289160840) (lf 13289160840)) (lf 1153054011731837104) (lf 6715425583125804515368)) (node (node (lf 26940786663433) (lf 8486511197877514797142) (lf 26940786663433) (lf 26940786663433)) (node (lf 14430134419) (lf 855766399552307222) (lf 14430134419) (lf 14430134419)) (lf 7986864191) (lf 9150666016837537234984))))) (node (node (node (node (node (lf 286725) (lf 810742496966901804) (lf 286725) (lf 286725)) (node (lf 26940786647049) (lf 1026938369899003990) (lf 26940786647049) (lf 26940786647049)) (node (lf 48384216547396) (lf 7969903249436533407766) (lf 48384216547396) (lf 48384216547396)) (lf 7919616062)) (node (node (lf 112161730035853) (lf 8412553066105004310580) (lf 112161730035853) (lf 112161730035853)) (node (lf 131953275011240) (lf 1130491476795719692) (lf 131953275011240) (lf 131953275011240)) (node (lf 15101305037) (lf 7969903263730184568880) (lf 15101305037) (lf 15101305037)) (lf 3195205)) (node (node (lf 14563860629) (lf 8486421108292781178934) (lf 14563860629) (lf 14563860629)) (node (lf 516129) (lf 1130507971080994852) (lf 516129) (lf 516129)) (lf 61029808365607) (lf 7114276875)) (node (node (lf 3422871587) (lf 8486457149184428113996) (lf 3422871587) (lf 3422871587)) (node (lf 58829979623499) (lf 138003205521488) (lf 58829979623499) (lf 58829979623499)) (lf 974899) (lf 8264952085320225423400))) (node (node (node (lf 106663500726404) (lf 837764094731173932) (lf 106663500726404) (lf 106663500726404)) (node (lf 1400875) (lf 1117018059967332442) (lf 1400875) (lf 1400875)) (node (lf 4353854988144777773126) (lf 8781442900588476366880) (lf 4353854988144777773126) (lf 4353854988144777773126)) (lf 3211529)) (node (node (lf 5436088337) (lf 8412670159695316156468) (lf 5436088337) (lf 5436088337)) (node (lf 134152566636692) (lf 1130488178797658132) (lf 134152566636692) (lf 134152566636692)) (node (lf 15034212566) (lf 909831585313407038) (lf 15034212566) (lf 15034212566)) (lf 3309929)) (node (node (lf 50031738740763) (lf 963870382929657910) (lf 50031738740763) (lf 50031738740763)) (node (lf 15235342531) (lf 1130500274902138922) (lf 15235342531) (lf 15235342531)) (lf 66528037642343) (lf 9150341751067296202780)) (node (node (lf 88255274378863047984037892) (lf 8486529206778466173004) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 42336231399437) (lf 7969660049559096819724) (lf 42336231399437) (lf 42336231399437)) (lf 2040053) (lf 9150404808059149271080))) (node (node (node (lf 11074117765) (lf 963864885371519020) (lf 11074117765) (lf 11074117765)) (node (lf 24741830492172) (lf 9150666047623862812768) (lf 24741830492172) (lf 24741830492172)) (node (lf 66526426882133) (lf 792723701350400036) (lf 66526426882133) (lf 66526426882133)) (lf 3195157)) (node (node (lf 46732801187861) (lf 1080962874132348980) (lf 46732801187861) (lf 46732801187861)) (node (lf 3691421737) (lf 1130496975025029142) (lf 3691421737) (lf 3691421737)) (node (lf 1153045214564909216) (lf 1071967769371213898) (lf 1153045214564909216) (lf 1153045214564909216)) (lf 1035920280117379083)) (node (node (lf 18143888187405) (lf 8855464076158700388406) (lf 18143888187405) (lf 18143888187405)) (node (lf 14295867589) (lf 134701986218032) (lf 14295867589) (lf 14295867589)) (lf 16175177957) (lf 7527109337371195686940)) (node (node (lf 125905692565637) (lf 1026937269984641108) (lf 125905692565637) (lf 125905692565637)) (node (lf 6376005711) (lf 7305649324896429572116) (lf 6376005711) (lf 6376005711)) (lf 16712130775) (lf 963862685274521640))) (node (node (node (lf 106507) (lf 8855473077860397006892) (lf 106507) (lf 106507)) (node (lf 1564843) (lf 1130493675550572552) (lf 1564843) (lf 1564843)) (node (lf 16711885013) (lf 7969903260431649685546) (lf 16711885013) (lf 16711885013)) (lf 3227943)) (node (node (lf 117110136348821) (lf 9150666023434607001652) (lf 117110136348821) (lf 117110136348821)) (node (lf 34088820228122) (lf 1130514567479771162) (lf 34088820228122) (lf 34088820228122)) (lf 57181383442500) (lf 1008906378532012043)) (node (node (lf 6375612447) (lf 1008908577555562554) (lf 6375612447) (lf 6375612447)) (node (lf 14430036163) (lf 1130525565414785092) (lf 14430036163) (lf 14430036163)) (lf 62129856913489) (lf 9150611967044938924060)) (node (node (lf 15503532199) (lf 9150621005030519259220) (lf 15503532199) (lf 15503532199)) (node (lf 12396716473473078755344) (lf 8781370837496880168982) (lf 12396716473473078755344) (lf 12396716473473078755344)) (lf 2105595) (lf 8855446054063609479208)))) (node (node (node (node (lf 286731) (lf 810742498040643628) (lf 286731) (lf 286731)) (node (lf 57727649128457) (lf 8855473100950141190230) (lf 57727649128457) (lf 57727649128457)) (node (lf 119311307530437) (lf 972859989864153110) (lf 119311307530437) (lf 119311307530437)) (lf 17248952545)) (node (node (lf 647185) (lf 7822338320538517733428) (lf 647185) (lf 647185)) (node (lf 3557187603) (lf 1103478675124649996) (lf 3557187603) (lf 3557187603)) (node (lf 14832738461) (lf 999895880608383024) (lf 14832738461) (lf 14832738461)) (lf 3260743)) (node (node (lf 10805747849) (lf 7896161326730020814902) (lf 10805747849) (lf 10805747849)) (node (lf 1597507) (lf 134701181108260) (lf 1597507) (lf 1597507)) (lf 127008828350631) (lf 1035951066443415563)) (node (node (lf 11208532131) (lf 8412679180088710447180) (lf 11208532131) (lf 11208532131)) (node (lf 99740291179273090748661770) (lf 134706147213392) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 64877763379250) (lf 8855247895680004816936))) (node (node (node (lf 2483101701) (lf 918828888023990316) (lf 2483101701) (lf 2483101701)) (node (lf 10994736873683535806474) (lf 131948912394330) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 122610110881943) (lf 855771897110446112) (lf 122610110881943) (lf 122610110881943)) (lf 3178765)) (node (node (lf 1812111379) (lf 9150539922645040398388) (lf 1812111379) (lf 1812111379)) (node (lf 3691307031) (lf 1130500273425743892) (lf 3691307031) (lf 3691307031)) (node (lf 53332689952801) (lf 8191327250706466537534) (lf 53332689952801) (lf 53332689952801)) (lf 3252619)) (node (node (lf 85232590957988797898440714) (lf 1026920777310224438) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 46734412128323) (lf 1130514568553513002) (lf 46734412128323) (lf 46734412128323)) (lf 62129454227497) (lf 8486313007608072929308)) (node (node (lf 125905424130211) (lf 8855473095452583051340) (lf 125905424130211) (lf 125905424130211)) (node (lf 43985633050636) (lf 7969714092754625363980) (lf 43985633050636) (lf 43985633050636)) (lf 2023543) (lf 837761896781660200))) (node (node (node (lf 13221798021) (lf 1035922479141044268) (lf 13221798021) (lf 13221798021)) (node (lf 95119232770189) (lf 1080989262411546724) (lf 95119232770189) (lf 95119232770189)) (node (lf 14564384981) (lf 7010555472807673069606) (lf 14564384981) (lf 14564384981)) (lf 3227927)) (node (node (lf 14295408787) (lf 1008905279691817012) (lf 14295408787) (lf 14295408787)) (node (lf 8120623145) (lf 1130514567211335702) (lf 8120623145) (lf 8120623145)) (node (lf 7181475939) (lf 118754235842640) (lf 7181475939) (lf 7181475939)) (lf 94564040146951)) (node (node (lf 17594132365324) (lf 9150620988537844842550) (lf 17594132365324) (lf 17594132365324)) (node (lf 14295801989) (lf 138000521297968) (lf 14295801989) (lf 14295801989)) (lf 15906676909) (lf 8412670146501176623132)) (node (node (lf 8412490009117514285188) (lf 1117009263874228308) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 7449731147) (lf 792714903646765076) (lf 7449731147) (lf 7449731147)) (lf 16577650871) (lf 963862686348263464))) (node (node (node (lf 1155085) (lf 9150666019036560490540) (lf 1155085) (lf 1155085)) (node (lf 1958079) (lf 1130500272620437512) (lf 1958079) (lf 1958079)) (node (lf 1843417) (lf 8781623050071129653290) (lf 1843417) (lf 1843417)) (lf 3195179)) (node (node (lf 10256632915856606773254) (lf 837769592289312822) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1126004372998013082) (lf 137999044902938) (lf 1126004372998013082) (lf 1126004372998013082)) (lf 125909316706469) (lf 1035940071326973963)) (node (node (lf 4228112407) (lf 1008908578226700346) (lf 4228112407) (lf 4228112407)) (node (lf 126458200121538) (lf 134703462613062) (lf 126458200121538) (lf 126458200121538)) (lf 62129789796432) (lf 1116978477548781596)) (node (node (lf 15503646887) (lf 1008923970718351446) (lf 15503646887) (lf 15503646887)) (node (lf 6107619411) (lf 765694407004733462) (lf 6107619411) (lf 6107619411)) (lf 2105581) (lf 8855464068462118993960)))) (node (node (node (node (lf 548899) (lf 7896026213243641315372) (lf 548899) (lf 548899)) (node (lf 92919941079177) (lf 9150666042126304673878) (lf 92919941079177) (lf 92919941079177)) (node (lf 9003002018649834406036) (lf 7969714100451206758426) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3195139)) (node (node (lf 9961593097067841011718) (lf 8412634130898297126964) (lf 9961593097067841011718) (lf 9961593097067841011718)) (node (lf 1482805) (lf 1130514566540247052) (lf 1482805) (lf 1482805)) (node (lf 6510338135) (lf 972874283515314224) (lf 6510338135) (lf 6510338135)) (lf 3260747)) (node (node (lf 972865490509791368) (lf 8486457137089800208438) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 5033746499) (lf 1130507971215212582) (lf 5033746499) (lf 5033746499)) (lf 1108016365720846502) (lf 1080990361923141643)) (node (node (lf 15235113123) (lf 1008918473160212556) (lf 15235113123) (lf 15235113123)) (node (lf 13691871426) (lf 1130534363252768862) (lf 13691871426) (lf 13691871426)) (lf 2007251) (lf 7822239234749645635624))) (node (node (node (lf 4630618117) (lf 7896161321232462676012) (lf 4630618117) (lf 4630618117)) (node (lf 102266125508770) (lf 1026943867457142880) (lf 102266125508770) (lf 102266125508770)) (node (lf 9076798002144061571270) (lf 87967910199328) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3326221)) (node (node (lf 10403094675) (lf 8486466143189543338036) (lf 10403094675) (lf 10403094675)) (node (lf 105015642742935) (lf 1130525562193559572) (lf 105015642742935) (lf 105015642742935)) (node (lf 53332622835744) (lf 8781623064364780814404) (lf 53332622835744) (lf 53332622835744)) (lf 954848888546885643)) (node (node (lf 10470252690) (lf 1116992771199811638) (lf 10470252690) (lf 10470252690)) (node (lf 11953868503918561476612) (lf 134701583761450) (lf 11953868503918561476612) (lf 11953868503918561476612)) (lf 13282196226605860044840) (lf 6863008536317934354460)) (node (node (lf 99517413531813) (lf 963886874530332756) (lf 99517413531813) (lf 99517413531813)) (node (lf 1062970472097464516) (lf 792710507210866700) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 8121147447) (lf 9150503887250951602216))) (node (node (node (lf 581639) (lf 8412724198492798189612) (lf 581639) (lf 581639)) (node (lf 1062946280693907596) (lf 1117019159479009382) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 136904298930391) (lf 8781505954281794551846) (lf 136904298930391) (lf 136904298930391)) (lf 3195163)) (node (node (lf 10537312389) (lf 1026919678201331764) (lf 10537312389) (lf 10537312389)) (node (lf 991273) (lf 1130491477735243802) (lf 991273) (lf 991273)) (node (lf 15369789635) (lf 1071975465952804952) (lf 15369789635) (lf 15369789635)) (lf 1008905279020367883)) (node (node (lf 88521223348365) (lf 918836584605384762) (lf 88521223348365) (lf 88521223348365)) (node (lf 125907840311429) (lf 1130514569895690302) (lf 125907840311429) (lf 125907840311429)) (lf 7584211051) (lf 963856089278496796)) (node (node (lf 56628540153895) (lf 8855446078252865290324) (lf 56628540153895) (lf 56628540153895)) (node (lf 62128917192783) (lf 81370840432660) (lf 62128917192783) (lf 62128917192783)) (lf 8121032793) (lf 1026913080728829992))) (node (node (node (lf 81000833945388945089052676) (lf 7896026217641687826484) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 7583703085) (lf 134699301863432) (lf 7583703085) (lf 7583703085)) (node (lf 52232909840411) (lf 8191210149419573297200) (lf 52232909840411) (lf 52232909840411)) (lf 3178801)) (node (node (lf 84023517546408279781031942) (lf 837769593363054646) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 4228341791) (lf 1130500274231050272) (lf 4228341791) (lf 4228341791)) (lf 1099004218327990436) (lf 1080980466318344203)) (node (node (lf 6509830173) (lf 9150611983537613340730) (lf 6509830173) (lf 6509830173)) (node (lf 14564237449) (lf 138001997692998) (lf 14564237449) (lf 14564237449)) (lf 140753663541484) (lf 774711501998358568)) (node (node (lf 22542605918217) (lf 1080981565830021206) (lf 22542605918217) (lf 22542605918217)) (node (lf 14295916739) (lf 8781442895090918227990) (lf 14295916739) (lf 14295916739)) (lf 1941725) (lf 9150620980841263448104)))) (node (node (node (node (lf 1597573) (lf 8486322023603420708908) (lf 1597573) (lf 1597573)) (node (lf 792726454291169416) (lf 1080987063388209242) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 1761367) (lf 792721500716531744) (lf 1761367) (lf 1761367)) (lf 3285391)) (node (node (lf 2214731785) (lf 9150503893848021368884) (lf 2214731785) (lf 2214731785)) (node (lf 29140413874196) (lf 134699570495500) (lf 29140413874196) (lf 29140413874196)) (node (lf 6376087583) (lf 1071953475720249392) (lf 6376087583) (lf 6376087583)) (lf 3342673)) (node (node (lf 118757994430600) (lf 963870381855916086) (lf 118757994430600) (lf 118757994430600)) (node (lf 14161584323) (lf 137999850012710) (lf 14161584323) (lf 14161584323)) (lf 9076870067985174806694) (lf 6715371533333206204444)) (node (node (lf 55528357437477) (lf 1117004865827717196) (lf 55528357437477) (lf 55528357437477)) (node (lf 1663170) (lf 747672311913824264) (lf 1663170) (lf 1663170)) (lf 2056419) (lf 8412535045109425029160))) (node (node (node (lf 9463472261) (lf 963864884297777196) (lf 9463472261) (lf 9463472261)) (node (lf 24741897609229) (lf 8855473106447699329120) (lf 24741897609229) (lf 24741897609229)) (node (lf 9076798002144061472918) (lf 1071944679627227168) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3260687)) (node (node (lf 14161240211) (lf 1008905279020679220) (lf 14161240211) (lf 14161240211)) (node (lf 135252682399894) (lf 1130488178931875862) (lf 135252682399894) (lf 135252682399894)) (node (lf 1153045214564942040) (lf 8781623065464292442182) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 1035913683047514123)) (node (node (lf 1286173) (lf 8855446061760190873654) (lf 1286173) (lf 1286173)) (node (lf 15369543875) (lf 1103490772168654896) (lf 15369543875) (lf 15369543875)) (lf 60480320979018) (lf 8264961085922410414108)) (node (node (lf 125906229469349) (lf 963886875604074580) (lf 125906229469349) (lf 125906229469349)) (node (lf 8707854107422429315212) (lf 1071933684510949388) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 7986798679) (lf 8486457129393218813992))) (node (node (node (lf 9740061023700435124228) (lf 1026915280154820652) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1450151) (lf 1130484879457419272) (lf 1450151) (lf 1450151)) (node (lf 16711885015) (lf 855777393057972266) (lf 16711885015) (lf 16711885015)) (lf 3195173)) (node (node (lf 14295408773) (lf 8855473082258443518004) (lf 14295408773) (lf 14295408773)) (node (lf 34638576115739) (lf 1130500273828397082) (lf 34638576115739) (lf 34638576115739)) (lf 1035953273856082082) (lf 1116991671687872519)) (node (node (lf 990879889489035404) (lf 8855392020763685584954) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 12027664488512300269574) (lf 1103512763341062206) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 13503521126143666995278) (lf 1008892085552283676)) (node (node (lf 10847144912192639614982) (lf 8855464092651374805076) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 12396644407632502292496) (lf 7010456384819777716246) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 1153058410315284696) (lf 1116985074618417192))) (node (node (node (lf 112711552966797) (lf 8486322028001467220020) (lf 112711552966797) (lf 112711552966797)) (node (lf 11879686313) (lf 134699302060040) (lf 11879686313) (lf 11879686313)) (node (lf 51683154018330) (lf 891809488611885104) (lf 51683154018330) (lf 51683154018330)) (lf 3277107)) (node (node (lf 118209782145171) (lf 7896125297933001785398) (lf 118209782145171) (lf 118209782145171)) (node (lf 4228341791) (lf 1130525562998865952) (lf 4228341791) (lf 4228341791)) (lf 61029942616135) (lf 117654858416139)) (node (node (lf 2617548835) (lf 1080966172667363386) (lf 2617548835) (lf 2617548835)) (node (lf 118760544960648) (lf 1130525565817438282) (lf 118760544960648) (lf 118760544960648)) (lf 140753663541424) (lf 7527082322370501181480)) (node (node (lf 2751782921) (lf 1008923971389489238) (lf 2751782921) (lf 2751782921)) (node (lf 963886882651390098) (lf 8781505945485701529622) (lf 963886882651390098) (lf 963886882651390098)) (lf 7986733119) (lf 6715425585324827770924))))) (node (node (node (node (node (lf 548869) (lf 8264952087519248678956) (lf 548869) (lf 548869)) (node (lf 7046766629) (lf 8855464093750886432854) (lf 7046766629) (lf 7046766629)) (node (lf 48384216547348) (lf 909809595080851478) (lf 48384216547348) (lf 48384216547348)) (lf 7382745150)) (node (node (lf 918828892453707908) (lf 837768493851426868) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 3691421747) (lf 1130493675819008012) (lf 3691421747) (lf 3691421747)) (node (lf 15101304989) (lf 909823888732012592) (lf 15101304989) (lf 15101304989)) (lf 3162439)) (node (node (lf 10805764233) (lf 918834386655871030) (lf 10805764233) (lf 10805764233)) (node (lf 4228259873) (lf 1130512369127571492) (lf 4228259873) (lf 4228259873)) (lf 65428391780391) (lf 131948912263179)) (node (node (lf 6644097059) (lf 9150539935839179931724) (lf 6644097059) (lf 6644097059)) (node (lf 58829979639883) (lf 138003608223824) (lf 58829979639883) (lf 58829979639883)) (lf 811091) (lf 8412526037910170271784))) (node (node (node (lf 1089541) (lf 837764095804915756) (lf 1089541) (lf 1089541)) (node (lf 58827831877675) (lf 126450951569498) (lf 58827831877675) (lf 58827831877675)) (node (lf 4353854988144777773078) (lf 855771895499833376) (lf 4353854988144777773078) (lf 4353854988144777773078)) (lf 3227913)) (node (node (lf 5436219409) (lf 8486457135990288580660) (lf 5436219409) (lf 5436219409)) (node (lf 1499191) (lf 1130491477332590612) (lf 1499191) (lf 1499191)) (node (lf 1827030) (lf 972881979022901310) (lf 1827030) (lf 1827030)) (lf 3244399)) (node (node (lf 85231410240267290920763402) (lf 8855401025763917086774) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 14161633475) (lf 1130507971483648042) (lf 14161633475) (lf 14161633475)) (lf 62129454243881) (lf 6715425576528734748700)) (node (node (lf 88255274414891845003001860) (lf 8855464088253328293964) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 44535388872717) (lf 6272586616372495335436) (lf 44535388872717) (lf 44535388872717)) (lf 2007269) (lf 837761895707918376))) (node (node (node (lf 13221601413) (lf 9150548925446248644652) (lf 13221601413) (lf 13221601413)) (node (lf 26391299260428) (lf 1035953265735155812) (lf 26391299260428) (lf 26391299260428)) (node (lf 66526963769431) (lf 7969903257133114802212) (lf 66526963769431) (lf 66526963769431)) (lf 3227925)) (node (node (lf 10182836931262867980292) (lf 1116991671688183860) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 8120623157) (lf 1130500273559961622) (lf 8120623157) (lf 8120623157)) (node (lf 1153045214430691488) (lf 8191327257303536304202) (lf 1153045214430691488) (lf 1153045214430691488)) (lf 1116985074618007563)) (node (node (lf 17594132414484) (lf 9150611981338590085174) (lf 17594132414484) (lf 17594132414484)) (node (lf 15369609413) (lf 138000521101360) (lf 15369609413) (lf 15369609413)) (lf 16175177933) (lf 837755298638151708)) (node (node (lf 125906229436549) (lf 1035944469373599828) (lf 125906229436549) (lf 125906229436549)) (node (lf 7449747535) (lf 738671708118220820) (lf 7449747535) (lf 7449747535)) (lf 16712130743) (lf 8265105207707556298792))) (node (node (node (lf 221195) (lf 9150620983040286703660) (lf 221195) (lf 221195)) (node (lf 1958059) (lf 1130494775062216712) (lf 1958059) (lf 1958059)) (node (lf 1777877) (lf 909820590197129258) (lf 1777877) (lf 1777877)) (lf 3260711)) (node (node (lf 117110136283269) (lf 7527109351664846848054) (lf 117110136283269) (lf 117110136283269)) (node (lf 32438948806682) (lf 137999044706330) (lf 32438948806682) (lf 32438948806682)) (lf 57181383442468) (lf 1080963973643681803)) (node (node (lf 2080595991) (lf 1035930175722438714) (lf 2080595991) (lf 2080595991)) (node (lf 15503777987) (lf 134703328591940) (lf 15503777987) (lf 15503777987)) (lf 62129856913457) (lf 1035913683316555804)) (node (node (lf 127005875314855) (lf 1080980466318524500) (lf 127005875314855) (lf 127005875314855)) (node (lf 1728595) (lf 7969741119849947774998) (lf 1728595) (lf 1728595)) (lf 2056429) (lf 9150593959243499175976)))) (node (node (node (node (lf 548875) (lf 8855247897879028072492) (lf 548875) (lf 548875)) (node (lf 7046766601) (lf 9150621006130030886998) (lf 7046766601) (lf 7046766601)) (node (lf 117112149942421) (lf 8781623039076013375510) (lf 117112149942421) (lf 117112149942421)) (lf 141303889133792)) (node (node (lf 253963) (lf 7896125296833490157620) (lf 253963) (lf 253963)) (node (lf 3959873587) (lf 1130500272888872972) (lf 3959873587) (lf 3959873587)) (node (lf 1826911) (lf 96764003221552) (lf 1826911) (lf 1826911)) (lf 3293511)) (node (node (lf 14563844233) (lf 954863182601158710) (lf 14563844233) (lf 14563844233)) (node (lf 4765294659) (lf 1130534359360454692) (lf 4765294659) (lf 4765294659)) (lf 131407143297191) (lf 1035953265466703879)) (node (node (lf 11476967587) (lf 963882477557563468) (lf 11476967587) (lf 11476967587)) (node (lf 99740291233317385855918090) (lf 138004682096720) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 2023669) (lf 9150395800859894513704))) (node (node (node (lf 4630585349) (lf 8486421102795223040044) (lf 4630585349) (lf 4630585349)) (node (lf 10994736881380117200906) (lf 136347495776346) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 122609976631495) (lf 7969885240535582031904) (lf 122609976631495) (lf 122609976631495)) (lf 3195149)) (node (node (lf 3422724115) (lf 963869282344288308) (lf 3422724115) (lf 3422724115)) (node (lf 34638307680295) (lf 1130507970007253012) (lf 34638307680295) (lf 34638307680295)) (node (lf 53332287299617) (lf 972881980096708670) (lf 53332287299617) (lf 53332287299617)) (lf 3187075)) (node (node (lf 85232590957989897410068490) (lf 1035927976699183158) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 55531042086981) (lf 138000118448170) (lf 55531042086981) (lf 55531042086981)) (lf 66527500738601) (lf 810733701947621404)) (node (node (lf 99517413499043) (lf 9150621000632472748108) (lf 99517413499043) (lf 99517413499043)) (node (lf 130305886871749) (lf 7010501415318493364236) (lf 130305886871749) (lf 130305886871749)) (lf 991351) (lf 8855274917277769089064))) (node (node (node (lf 73735) (lf 94565114265644) (lf 73735) (lf 73735)) (node (lf 97318390243469) (lf 1117018059967381604) (lf 97318390243469) (lf 97318390243469)) (node (lf 136903762043093) (lf 792724800862027814) (lf 136903762043093) (lf 136903762043093)) (lf 3277079)) (node (node (lf 99516339626131) (lf 8855446060660679245876) (lf 99516339626131) (lf 99516339626131)) (node (lf 434217) (lf 137998776270870) (lf 434217) (lf 434217)) (node (lf 7181492323) (lf 1071975465952673872) (lf 7181492323) (lf 7181492323)) (lf 819754091852234763)) (node (node (lf 88521223397525) (lf 1080963973644107830) (lf 88521223397525) (lf 88521223397525)) (node (lf 15369543813) (lf 1103512762401538096) (lf 15369543813) (lf 15369543813)) (lf 15906480301) (lf 8486457122796149047324)) (node (node (lf 8412526037914533249156) (lf 8412724220483030745172) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 6375989319) (lf 792714905257377812) (lf 6375989319) (lf 6375989319)) (lf 2039929) (lf 8855401018067335692328))) (node (node (node (lf 24740152582149) (lf 6863008549512073887796) (lf 24740152582149) (lf 24740152582149)) (node (lf 1450033) (lf 1130507969201946632) (lf 1450033) (lf 1450033)) (node (lf 16711950553) (lf 1071950177185366058) (lf 16711950553) (lf 16711950553)) (lf 3244331)) (node (node (lf 10256777031044682629126) (lf 8264979114614571089974) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 137451504222362) (lf 1130534358689366042) (lf 137451504222362) (lf 137451504222362)) (lf 130307497435301) (lf 1026937269984591883)) (node (node (lf 6375596055) (lf 9150593969139103825978) (lf 6375596055) (lf 6375596055)) (node (lf 14564253893) (lf 138001997496390) (lf 14564253893) (lf 14564253893)) (lf 62129789796400) (lf 9150666010240467468316)) (node (node (lf 1035927981128999074) (lf 1026938369496268886) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 5839151123) (lf 7010555464011580047382) (lf 5839151123) (lf 5839151123)) (lf 2105565) (lf 9150611973642008690728)))) (node (node (node (node (lf 77978150488493595035746308) (lf 819749696221659180) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 97318121808009) (lf 1026943867054456922) (lf 97318121808009) (lf 97318121808009)) (node (lf 9002984002601856041108) (lf 792718202181648410) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3219847)) (node (node (lf 1140957193) (lf 8486421107193269551156) (lf 1140957193) (lf 1140957193)) (node (lf 3557187621) (lf 134699570298892) (lf 3557187621) (lf 3557187621)) (node (lf 6510338127) (lf 8781623053369664536624) (lf 6510338127) (lf 6510338127)) (lf 3178833)) (node (node (lf 118757994446996) (lf 954863183674900534) (lf 118757994446996) (lf 118757994446996)) (node (lf 5570617411) (lf 1130511269750145062) (lf 5570617411) (lf 5570617411)) (lf 1071983720075411622) (lf 1117019159478976523)) (node (node (lf 1017906985415508131) (lf 1035940071327088716) (lf 1017906985415508131) (lf 1017906985415508131)) (node (lf 13691871426) (lf 134706147213416) (lf 13691871426) (lf 13691871426)) (lf 2056439) (lf 7896026211044618059816))) (node (node (node (lf 2483200005) (lf 8265096202707324796972) (lf 2483200005) (lf 2483200005)) (node (lf 1417261) (lf 8855464099248444571744) (lf 1417261) (lf 1417261)) (node (lf 8191327264458147414166) (lf 1071944679627030560) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3162383)) (node (node (lf 14161191059) (lf 963869283418030132) (lf 14161191059) (lf 14161191059)) (node (lf 135802505322647) (lf 134700107366420) (lf 135802505322647) (lf 135802505322647)) (node (lf 53332220182560) (lf 7969903275824812474438) (lf 53332220182560) (lf 53332220182560)) (lf 963856087935844363)) (node (node (lf 12483526811) (lf 8412724203990356328502) (lf 12483526811) (lf 12483526811)) (node (lf 11953940561512599404548) (lf 138000118644778) (lf 11953940561512599404548) (lf 11953940561512599404548)) (lf 61030076801099) (lf 7527091322972686172188)) (node (node (lf 95119098552453) (lf 8265105231896812109908) (lf 95119098552453) (lf 95119098552453)) (node (lf 990904631520952460) (lf 8781442889593360089100) (lf 990904631520952460) (lf 990904631520952460)) (lf 974951) (lf 7896161319033439420456))) (node (node (node (lf 1122313) (lf 1008900881645305900) (lf 1122313) (lf 1122313)) (node (lf 1062944631225090188) (lf 9150666050922397696102) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 15101272279) (lf 8781559997477323096102) (lf 15101272279) (lf 15101272279)) (lf 3244315)) (node (node (lf 12147990677) (lf 8855464075059188760628) (lf 12147990677) (lf 12147990677)) (node (lf 1405189058061565992) (lf 1130493676758532122) (lf 1405189058061565992) (lf 1405189058061565992)) (node (lf 15369789603) (lf 1071978764487688286) (lf 15369789603) (lf 15369789603)) (lf 1035926877187244043)) (node (node (lf 990879889489084564) (lf 8412670162993851039802) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 125908377182341) (lf 138001460625470) (lf 125908377182341) (lf 125908377182341)) (lf 7584211047) (lf 9150548916650155622428)) (node (node (lf 10846928731713944436742) (lf 9150593983432754987092) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 62128917192781) (lf 1071938082557263892) (lf 62128917192781) (lf 62128917192781)) (lf 66528373178456) (lf 1035920280117788712))) (node (node (node (lf 81000834017446539126980612) (lf 819754094268170292) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 7583703081) (lf 137997836746760) (lf 7583703081) (lf 7583703081)) (node (lf 50033349713947) (lf 855780693203468336) (lf 50033349713947) (lf 50033349713947)) (lf 3211569)) (node (node (lf 12282159251) (lf 8855274924974350483510) (lf 12282159251) (lf 12282159251)) (node (lf 516155) (lf 1130507970812559392) (lf 516155) (lf 516155)) (lf 9003074083391570215076) (lf 1117009263874179079)) (node (node (lf 15100813469) (lf 1035930175990972474) (lf 15100813469) (lf 15100813469)) (node (lf 14497136836) (lf 1130534361642156102) (lf 14497136836) (lf 14497136836)) (lf 1153054011731837104) (lf 8855211866882985787432)) (node (node (lf 57727112241189) (lf 1117010363385856086) (lf 57727112241189) (lf 57727112241189)) (node (lf 14295916691) (lf 855766397941694486) (lf 14295916691) (lf 14295916691)) (lf 1153058959936815324) (lf 1080956277062713384)))) (node (node (node (node (lf 1335443) (lf 819749697295401004) (lf 1335443) (lf 1335443)) (node (lf 92919873962120) (lf 1117015860944044122) (lf 92919873962120) (lf 92919873962120)) (node (lf 52232775721031) (lf 7969786161343779700768) (lf 52232775721031) (lf 52232775721031)) (lf 3318163)) (node (node (lf 3288473609) (lf 7896161325630509187124) (lf 3288473609) (lf 3288473609)) (node (lf 16376045732) (lf 137998105378828) (lf 16376045732) (lf 16376045732)) (node (lf 15034212566) (lf 891817185193279550) (lf 15034212566) (lf 15034212566)) (lf 3318163)) (node (node (lf 1269787) (lf 8265105215404137693238) (lf 1269787) (lf 1269787)) (node (lf 15235326147) (lf 1130525563401519142) (lf 15235326147) (lf 15235326147)) (lf 62129454243941) (lf 7895963154052764991516)) (node (node (lf 55528894308389) (lf 8486511192379956658252) (lf 55528894308389) (lf 55528894308389)) (node (lf 1679437) (lf 8191147077034557440008) (lf 1679437) (lf 1679437)) (lf 2056403) (lf 8486322021404397453352))) (node (node (node (lf 10000343173) (lf 8265105209906579554348) (lf 10000343173) (lf 10000343173)) (node (lf 26941055082509) (lf 9150621011627589025888) (lf 26941055082509) (lf 26941055082509)) (node (lf 9076798001593970114710) (lf 7969759141945038684196) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3293455)) (node (node (lf 945840594210685075) (lf 1026919677798596660) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 135252212498582) (lf 1130491477466808342) (lf 135252212498582) (lf 135252212498582)) (node (lf 1013431976714764448) (lf 1071965570348154950) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 774711497837576203)) (node (node (lf 18143888236565) (lf 9150593966940080570422) (lf 18143888236565) (lf 18143888236565)) (node (lf 117111747289283) (lf 1130512369932877872) (lf 117111747289283) (lf 117111747289283)) (lf 60480320978986) (lf 8486322014807327686684)) (node (node (lf 125905424130181) (lf 8855401042256591503444) (lf 125905424130181) (lf 125905424130181)) (node (lf 1062970472097415308) (lf 7969687075554907602964) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 7986798647) (lf 954855487093506088))) (node (node (node (lf 1188972292932182022) (lf 8855464070661142249516) (lf 1188972292932182022) (lf 1188972292932182022)) (node (lf 1564849) (lf 1130485978969063432) (lf 1564849) (lf 1564849)) (node (lf 15101272277) (lf 7969849217236121141290) (lf 15101272277) (lf 15101272277)) (lf 3309861)) (node (node (lf 14295670933) (lf 9150620987438333214772) (lf 14295670933) (lf 14295670933)) (node (lf 34638576050203) (lf 1130507970409906202) (lf 34638576050203) (lf 34638576050203)) (lf 1876069) (lf 1116991671687872523)) (node (node (lf 2214846491) (lf 9150539925943575281722) (lf 2214846491) (lf 2214846491)) (node (lf 12027736546106338197510) (lf 1130534361105285182) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 16175194343) (lf 8486529180390187106332)) (node (node (lf 100616656707747) (lf 9150611997831264501844) (lf 100616656707747) (lf 100616656707747)) (node (lf 12396716465226540220432) (lf 7010483406417541988374) (lf 12396716465226540220432) (lf 12396716465226540220432)) (lf 136905708437720) (lf 8412724196293774934056))) (node (node (node (lf 94568470126724) (lf 819754095341912116) (lf 94568470126724) (lf 94568470126724)) (node (lf 16174686381) (lf 137997836943368) (lf 16174686381) (lf 16174686381)) (node (lf 50033282596890) (lf 891809490222497840) (lf 50033282596890) (lf 50033282596890)) (lf 3178809)) (node (node (lf 117659959222418) (lf 918834385582129206) (lf 117659959222418) (lf 117659959222418)) (node (lf 12819325111) (lf 1130534359092019232) (lf 12819325111) (lf 12819325111)) (lf 61029942616103) (lf 123151745499147)) (node (node (lf 2885984291) (lf 1116994970223198266) (lf 2885984291) (lf 2885984291)) (node (lf 14497136776) (lf 134703731245130) (lf 14497136776) (lf 14497136776)) (lf 140753663525040) (lf 7822230227550390878248)) (node (node (lf 7046766631) (lf 8855446079352376918102) (lf 7046766631) (lf 7046766631)) (node (lf 48933972369477) (lf 891795194960723990) (lf 48933972369477) (lf 48933972369477)) (lf 7449862207) (lf 6862999537914772619308))))) (node (node (node (node (node (lf 548871) (lf 8412526040109193527340) (lf 548871) (lf 548871)) (node (lf 3288670217) (lf 9150611998930776129622) (lf 3288670217) (lf 3288670217)) (node (lf 46734747664404) (lf 82470352060438) (lf 46734747664404) (lf 46734747664404)) (lf 17249018097)) (node (node (lf 139271) (lf 8855274923874838855732) (lf 139271) (lf 139271)) (node (lf 3959857203) (lf 1130494775330652172) (lf 3959857203) (lf 3959857203)) (node (lf 14832804045) (lf 8781560002974881234992) (lf 14832804045) (lf 14832804045)) (lf 3211591)) (node (node (lf 14563942551) (lf 8855355989767643299894) (lf 14563942551) (lf 14563942551)) (node (lf 401441) (lf 1130514568150859812) (lf 401441) (lf 401441)) (lf 61029808136231) (lf 136347495645191)) (node (node (lf 3422904355) (lf 963882476483821644) (lf 3422904355) (lf 3422904355)) (node (lf 58829979607107) (lf 16442523728) (lf 58829979607107) (lf 58829979607107)) (lf 811059) (lf 8486313014205142695976))) (node (node (node (lf 872488965) (lf 9150422824656682041388) (lf 872488965) (lf 872488965)) (node (lf 58827831861283) (lf 1080990361923141722) (lf 58827831861283) (lf 58827831861283)) (node (lf 4353827965996922093590) (lf 7969849211738563002400) (lf 4353827965996922093590) (lf 4353827965996922093590)) (lf 3293449)) (node (node (lf 1204243) (lf 954862084163272756) (lf 1204243) (lf 1204243)) (node (lf 4228309031) (lf 1130494775867523092) (lf 4228309031) (lf 4228309031)) (node (lf 1843297) (lf 104460584615998) (lf 1843297) (lf 1843297)) (lf 3285391)) (node (node (lf 85232590831888008332066826) (lf 9150548930943806783542) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 15235375299) (lf 1130511270018580522) (lf 15235375299) (lf 15235375299)) (lf 66527500754985) (lf 8264952078723155656732)) (node (node (lf 95119098552483) (lf 9150611993433217990732) (lf 95119098552483) (lf 95119098552483)) (node (lf 43985633099844) (lf 7969687071156861091852) (lf 43985633099844) (lf 43985633099844)) (lf 2007253) (lf 8412553059507934543912))) (node (node (node (lf 11074183301) (lf 1008900880974168108) (lf 11074183301) (lf 11074183301)) (node (lf 97318390292645) (lf 8855473108646722584676) (lf 97318390292645) (lf 97318390292645)) (node (lf 66526963769429) (lf 8191264186018032074788) (lf 66526963769429) (lf 66526963769429)) (lf 3162391)) (node (node (lf 10537312403) (lf 8412724202890844700724) (lf 10537312403) (lf 10537312403)) (node (lf 450601) (lf 1130507970141470742) (lf 450601) (lf 450601)) (node (lf 1859683) (lf 8781623067663315697738) (lf 1859683) (lf 1859683)) (lf 810742494416699403)) (node (node (lf 17594132414476) (lf 1035927976967716918) (lf 17594132414476) (lf 17594132414476)) (node (lf 13758931077) (lf 1130525564072607792) (lf 13758931077) (lf 13758931077)) (lf 16175177901) (lf 837755299711893532)) (node (node (lf 6641602578041397330052) (lf 116555346821204) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 5302214727) (lf 8191093040436098662420) (lf 5302214727) (lf 5302214727)) (lf 16577781975) (lf 8412679160297501147176))) (node (node (node (lf 352267) (lf 1080958476085968940) (lf 352267) (lf 352267)) (node (lf 1564839) (lf 1130496974085505032) (lf 1564839) (lf 1564839)) (node (lf 16711885013) (lf 8781559999676346351658) (lf 16711885013) (lf 16711885013)) (lf 3309863)) (node (node (lf 7822230220957683957892) (lf 7822257256844736544822) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 137451705688234) (lf 1130522264061280282) (lf 137451705688234) (lf 137451705688234)) (lf 55531914428452) (lf 1116992771199516683)) (node (node (lf 4228112411) (lf 102261695660090) (lf 4228112411) (lf 4228112411)) (node (lf 15503909063) (lf 1130534361507938372) (lf 15503909063) (lf 15503909063)) (lf 62129856716849) (lf 8855473069064303984668)) (node (node (lf 12282290339) (lf 1117009263874359380) (lf 12282290339) (lf 12282290339)) (node (lf 5839167571) (lf 747680008495218710) (lf 5839167571) (lf 5839167571)) (lf 2056413) (lf 8486529186987256873000)))) (node (node (node (node (lf 286739) (lf 9150395803058917769260) (lf 286739) (lf 286739)) (node (lf 3837138962656239321096) (lf 1080981565830152278) (lf 3837138962656239321096) (lf 3837138962656239321096)) (node (lf 119311307415701) (lf 1071939182069088278) (lf 119311307415701) (lf 119311307415701)) (lf 3162371)) (node (node (lf 253959) (lf 918833286070501428) (lf 253959) (lf 253959)) (node (lf 3959840787) (lf 1130507969470382092) (lf 3959840787) (lf 3959840787)) (node (lf 53332690034775) (lf 1071953475720052784) (lf 53332690034775) (lf 53332690034775)) (lf 3342663)) (node (node (lf 14563942537) (lf 8265096208204882935862) (lf 14563942537) (lf 14563942537)) (node (lf 5033730115) (lf 1130496976098770982) (lf 5033730115) (lf 5033730115)) (lf 135805189808295) (lf 1035953265466703883)) (node (node (lf 15235063971) (lf 8855401037858544992332) (lf 15235063971) (lf 15235063971)) (node (lf 99740291233317385788735498) (lf 1130534362850115672) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 2056437) (lf 6863008542915004121128))) (node (node (node (lf 1409392645) (lf 8855355984270085161004) (lf 1409392645) (lf 1409392645)) (node (lf 12550774955) (lf 1117024657037197402) (lf 12550774955) (lf 12550774955)) (node (lf 122609976533143) (lf 7969903254934091546656) (lf 122609976533143) (lf 122609976533143)) (lf 3244301)) (node (node (lf 1812127763) (lf 8265105214304626065460) (lf 1812127763) (lf 1812127763)) (node (lf 34638307581975) (lf 1130514567077117972) (lf 34638307581975) (lf 34638307581975)) (node (lf 53332622901328) (lf 8781623061066245931070) (lf 53332622901328) (lf 53332622901328)) (lf 3219847)) (node (node (lf 102814874558611) (lf 100062672404534) (lf 102814874558611) (lf 102814874558611)) (node (lf 46734412128261) (lf 1130522265135022122) (lf 46734412128261) (lf 46734412128261)) (lf 66528037642281) (lf 8855247889082935050268)) (node (node (lf 125905692565667) (lf 1117004865827848268) (lf 125905692565667) (lf 125905692565667)) (node (lf 112713566560397) (lf 738667311682322444) (lf 112713566560397) (lf 112713566560397)) (lf 8121147495) (lf 9150422822457658785832))) (node (node (node (lf 188423) (lf 1080958476085837868) (lf 188423) (lf 188423)) (node (lf 792728653582860428) (lf 9150666049822886068324) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14564384981) (lf 7969849215037097885734) (lf 14564384981) (lf 14564384981)) (lf 3293463)) (node (node (lf 117108525670547) (lf 9150593965840568942644) (lf 117108525670547) (lf 117108525670547)) (node (lf 991285) (lf 1130525562327777302) (lf 991285) (lf 991285)) (node (lf 7181459491) (lf 130849266532432) (lf 7181459491) (lf 7181459491)) (lf 98962086723595)) (node (node (lf 88521223397517) (lf 1116992771199942710) (lf 88521223397517) (lf 88521223397517)) (node (lf 125908377247941) (lf 1130534360165761072) (lf 125908377247941) (lf 125908377247941)) (lf 1957999) (lf 954848890023739420)) (node (node (lf 8412526040113556504708) (lf 8486511196778003169364) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 7449731143) (lf 855765300040679444) (lf 7449731143) (lf 7449731143)) (lf 8121147497) (lf 9150548923247225389096))) (node (node (node (lf 42334217805837) (lf 7527091336166825705524) (lf 42334217805837) (lf 42334217805837)) (node (lf 3288703017) (lf 1130512367248523272) (lf 3288703017) (lf 3288703017)) (node (lf 2040025) (lf 855780691592855600) (lf 2040025) (lf 2040025)) (lf 3260715)) (node (node (lf 10256777044238822162438) (lf 8412553067204515938358) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 1564735) (lf 1130494776672829472) (lf 1564735) (lf 1564735)) (lf 1099008066820260036) (lf 1035944469373550603)) (node (node (lf 6375858207) (lf 8486529196882861523002) (lf 6375858207) (lf 6375858207)) (node (lf 13356277897) (lf 1130525565549002822) (lf 13356277897) (lf 13356277897)) (lf 62129789599792) (lf 6715389554328785485864)) (node (node (lf 1384489) (lf 1035945568885227606) (lf 1384489) (lf 1384489)) (node (lf 6107586579) (lf 792716003158392854) (lf 6107586579) (lf 6107586579)) (lf 2007277) (lf 1035920280386322472)))) (node (node (node (node (lf 1204357) (lf 8264961094718503436332) (lf 1204357) (lf 1204357)) (node (lf 792726454291169416) (lf 1035951066443415642) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 9003002017000365523092) (lf 972862187813601306) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3252619)) (node (node (lf 3288473613) (lf 918833287144243252) (lf 3288473613) (lf 3288473613)) (node (lf 3557187605) (lf 137998105182220) (lf 3557187605) (lf 3557187605)) (node (lf 6376087639) (lf 999895881279586352) (lf 6376087639) (lf 6376087639)) (lf 3211601)) (node (node (lf 118757323341960) (lf 8855392018564662329398) (lf 118757323341960) (lf 118757323341960)) (node (lf 13356277955) (lf 1130512369261789222) (lf 13356277955) (lf 13356277955)) (lf 1108012517094375590) (lf 131948912394247)) (node (node (lf 1351717) (lf 112157300310092) (lf 1351717) (lf 1351717)) (node (lf 1671371) (lf 138004682096744) (lf 1671371) (lf 1671371)) (lf 2023651) (lf 819747497198403624))) (node (node (node (lf 4630683653) (lf 8855392013067104190508) (lf 4630683653) (lf 4630683653)) (node (lf 26941055131685) (lf 9150612004428334268512) (lf 26941055131685) (lf 26941055131685)) (node (lf 9076798002144061571222) (lf 8191327234213792120864) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3211535)) (node (node (lf 10403111059) (lf 8855401024664405458996) (lf 10403111059) (lf 10403111059)) (node (lf 104465886920854) (lf 137998642249748) (lf 104465886920854) (lf 104465886920854)) (node (lf 123710025179297) (lf 108858631127110) (lf 123710025179297) (lf 123710025179297)) (lf 85767946993675)) (node (node (lf 102265051635858) (lf 8486511180285328752694) (lf 102265051635858) (lf 102265051635858)) (node (lf 13758931139) (lf 1130534359763107882) (lf 13758931139) (lf 13758931139)) (lf 61030076604459) (lf 7822239228152575868956)) (node (node (lf 125905692598437) (lf 8412679184486756958292) (lf 125905692598437) (lf 125905692598437)) (node (lf 1062962225558880396) (lf 882782499758440460) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 974935) (lf 8265096200508301541416))) (node (node (node (lf 9740061023700435124228) (lf 9150593961442522431532) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1062946280693858444) (lf 1117024657037197418) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 16711885015) (lf 7969786166841337839658) (lf 16711885015) (lf 16711885015)) (lf 3277083)) (node (node (lf 14295474325) (lf 9150611980239078457396) (lf 14295474325) (lf 14295474325)) (node (lf 1531963) (lf 1130494776270176282) (lf 1531963) (lf 1531963)) (lf 15504007363) (lf 1080962874132037639)) (node (node (lf 990879889489084556) (lf 8486457139288823463994) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 8412670172895966150788) (lf 1130525565012131902) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 7449960551) (lf 85769021243420)) (node (node (lf 10847144904496058220550) (lf 8486529211176512684116) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 62127843418129) (lf 972858890352525332) (lf 62127843418129) (lf 62127843418129)) (lf 1153058410315284696) (lf 92366091010088))) (node (node (node (lf 112710479093893) (lf 8264961099116549947444) (lf 112710479093893) (lf 112710479093893)) (node (lf 7583703057) (lf 1130522262853320712) (lf 7583703057) (lf 7583703057)) (node (lf 51683154083914) (lf 8781505959779352690736) (lf 51683154083914) (lf 51683154083914)) (lf 3244337)) (node (node (lf 14429642899) (lf 9150422830154240180278) (lf 14429642899) (lf 14429642899)) (node (lf 516151) (lf 1130514567882424352) (lf 516151) (lf 516151)) (lf 1099008066820014244) (lf 1008923970718318603)) (node (node (lf 15033704604) (lf 8855473085556978401338) (lf 15033704604) (lf 15033704604)) (node (lf 118760544960648) (lf 134703731048522) (lf 118760544960648) (lf 118760544960648)) (lf 132507124990128) (lf 9150359772062875484200)) (node (node (lf 3288670247) (lf 8412724221582542372950) (lf 3288670247) (lf 3288670247)) (node (lf 14430134467) (lf 7969849206241004863510) (lf 14430134467) (lf 14430134467)) (lf 7986864223) (lf 1116985074618548264)))) (node (node (node (node (lf 1597587) (lf 9150404810258172526636) (lf 1597587) (lf 1597587)) (node (lf 96768366002312) (lf 125351439925338) (lf 96768366002312) (lf 96768366002312)) (node (lf 48934106488855) (lf 8191147090228696973344) (lf 48934106488855) (lf 48934106488855)) (lf 3350935)) (node (node (lf 5435957257) (lf 954862083089530932) (lf 5435957257) (lf 5435957257)) (node (lf 16376045716) (lf 1130534357749841932) (lf 16376045716) (lf 16376045716)) (node (lf 15034212566) (lf 891817186803892286) (lf 15034212566) (lf 15034212566)) (lf 3211625)) (node (node (lf 50029725442067) (lf 8412679167994082541622) (lf 50029725442067) (lf 50029725442067)) (node (lf 13624729795) (lf 137999850209318) (lf 13624729795) (lf 13624729795)) (lf 66527500755045) (lf 8412471988117571960860)) (node (node (lf 55528894341157) (lf 1008918473831350348) (lf 55528894341157) (lf 55528894341157)) (node (lf 44535388921925) (lf 792708308187611144) (lf 44535388921925) (lf 44535388921925)) (lf 1859795) (lf 819747498272145448))) (node (node (node (lf 11074084997) (lf 8412679162496524402732) (lf 11074084997) (lf 11074084997)) (node (lf 26391299309604) (lf 1080987063388291168) (lf 26391299309604) (lf 26391299309604)) (node (lf 1777753) (lf 765702103586127908) (lf 1777753) (lf 1777753)) (lf 3326223)) (node (node (lf 1220629) (lf 1035926877187555380) (lf 1220629) (lf 1220629)) (node (lf 1107989974220062870) (lf 1130493676490096662) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 9445746397716005191840) (lf 972888576092667978) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 819747494782369803)) (node (node (lf 18143888236557) (lf 8486529194683838267446) (lf 18143888236557) (lf 18143888236557)) (node (lf 125907840311491) (lf 1103492971191943216) (lf 125907840311491) (lf 125907840311491)) (lf 60480320782378) (lf 819740901202378780)) (node (node (lf 99517413499013) (lf 9150548947436481200212) (lf 99517413499013) (lf 99517413499013)) (node (lf 5436465227) (lf 7969714097152671875092) (lf 5436465227) (lf 5436465227)) (lf 7986667575) (lf 8855392010868080934952))) (node (node (node (lf 1122437) (lf 9150611975841031946284) (lf 1122437) (lf 1122437)) (node (lf 1958065) (lf 1130488177992351752) (lf 1958065) (lf 1958065)) (node (lf 136904298930389) (lf 7969885246033140170794) (lf 136904298930389) (lf 136904298930389)) (lf 3162407)) (node (node (lf 99516339626117) (lf 1080962874132480052) (lf 99516339626117) (lf 99516339626117)) (node (lf 34088820293674) (lf 1130511268944838682) (lf 34088820293674) (lf 34088820293674)) (lf 57731139264549) (lf 837769590141796359)) (node (node (lf 2214846487) (lf 963872581952913466) (lf 2214846487) (lf 2214846487)) (node (lf 12027736550504854511622) (lf 1130512371275055172) (lf 12027736550504854511622) (lf 12027736550504854511622)) (lf 16108085478) (lf 1026906484061798428)) (node (node (lf 127004935774371) (lf 1035944469642133588) (lf 127004935774371) (lf 127004935774371)) (node (lf 101553901350691461298487312) (lf 7969714098252183502870) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 140754200461528) (lf 8486511172588747358248))) (node (node (node (lf 112160656171140) (lf 8855256909476329340980) (lf 112160656171140) (lf 112160656171140)) (node (lf 16174686377) (lf 1130534357481406472) (lf 16174686377) (lf 16174686377)) (node (lf 423388398255423514) (lf 8781541988576371720240) (lf 423388398255423514) (lf 423388398255423514)) (lf 3350935)) (node (node (lf 10805764245) (lf 8265060179407863906358) (lf 10805764245) (lf 10805764245)) (node (lf 12819316918) (lf 1130494776941264932) (lf 12819316918) (lf 12819316918)) (lf 57731273252903) (lf 125351037190155)) (node (node (lf 3422855203) (lf 9150666026733141884986) (lf 3422855203) (lf 3422855203)) (node (lf 14497120392) (lf 138002266128458) (lf 14497120392) (lf 14497120392)) (lf 974947) (lf 7896017203845363302440)) (node (node (lf 57727112241161) (lf 9150593984532266614870) (lf 57727112241161) (lf 57727112241161)) (node (lf 46734814781461) (lf 7969885235038023893014) (lf 46734814781461) (lf 46734814781461)) (lf 7919747166) (lf 7822230229749414133804))))))
set_option maxRecDepth 524288 in
private def p28572 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1e6ad81d1000e1794136826304a1192602885e1012618e430b82ff0cc60a940ea449d854a0bfa0e8c49d000e09345a7864914fe081c24e81d115fa1a4c5768d3f054a192453f804d000e092c59b86570c22191c32f8d5516420acc5688d4902ca03aa32bcd3f093a001c1268b4f0c9229fc04e81d115fa165431086570ff91a4e0a786ca8caf013407f805700522ae2324c5e105fe074457e82670b2a041415e41d1893a001c12681d0893b001c093c25d011f17941318252800f098c59b8d5d04ba2d3c0478239153e08dc586804300fa053c576813b011e098c59b8d5d04ba2d3c11c8a9f046e2c34021807d02a62ae40408067015620fc0038ad1009e05946af80eb0c92192c30a86170ca618e40938093093a2e0430dc3bf1719001e41f808f04c62cdc6ae825d169e08e454f8237161a010c03e8081073a019c003849d170211cc5c98b8d094a106c30d842f16e9186e1df831300a60d6c34286110d2a0f742b48b96893b0e744d283af16ea2d9c5c6805307820c340958b9309421294253841b19f90e26356868482570f040298169012618d431c86110c2e1a5434483db091e0d6a003cb4f04722a7c0a98ab90156019c0038b81134a0ebc5ba8b8d00a60f040958b9302d2049c04986530d5e18da095c9a5094212dc1ba4007969e08e454f8153157202ac1ce80670bca178c5c68579077e001c6a98b9307121a4c30d8657025608941398a2a8713019c1c4831316ea05d424e4007824e194c32b86150c3618dc3498093000e0e2241fc25d107e2d3a6afc2ab04ce2c826aecafd060e356e12e8b4e9ab316543fe46cb8bc204d2322c6110c42015a113c0eb00ae191c3568620811f023c133825d164207dc5a7408f811e098c59b80670bc21914365884d1046089c17f82a504ce09745908b4f03aa198c30b8639105a356407c883a9ab31b2c20d84a51ab120b62f0826710920bfa322c82d011e178417782ff054a0acc12e826316422d3c59b80510302075403386630c2e18e43224d599726216c6ac4645964201443228d59812620fe0528b8c905b023c568882d1726098c2528b37083620fc6a4c0a7015e3522416cad1011e178424b882d08e62bb409c8263014e2cdc41fc04f0bc20bfc152826701e62c84327818103aa1874333482d892e1234416883f0b3a16545c089a5087a210c6abc4cb0a75354609c801f07351ff613382bc8c8b216c30242a18cce024c30e863c83a30c1c5a741c98bc2353a047c08f1aa22bf43228aed02ca2b44416883f01fe07bc2c782a1053e00660e4801903a10a862f0858f161a0a840ce880302461ff2322cd5115fa0234044882d107e178409a8139029a04ec0a78017003a029c55c8a9f005e01c431786170c8a023c0f781cb161a06740624d518bc205740af8d509aab06040ea408f811e178413382631aa62c8459b8b930302129420d82ff054a0754332861b0c9a35545768139014e02dc0778ad09aab059407c8ad09aa717840b681691aa32b445768d4f816e04e26a6c0930ce6351e35686349a8b028c5c64d43808201f242dc3cd0792213e5ba89a5170120b641685e30b2a163c2ec482f8b5a1802416c85b0bca178c2cd858f09de35144168573105d20b65cb858f0bca166c27785950a4620b41b68510905f219c42783450676350c417482d90c2212c1a2833b1a8620b26a2c59b0b1e17946a284ee90b7216c6a34d4b803600840e34d4990a62bb26a3c5e50bc6166c2ca858f09de175c6a2c345067621a442888311a870e641c18b80971f179c2ce858f171d35061a283b2971f0d2420848538bc204e241fc853107e217c235885b971e174c5cb48498b2a0af241fc85305de181442485e30b2a163c24b883f08a6176a429c84910a6124442d8b929a7f178417f4d3d8b9603e415d4d3b8b4e0d0c24384109a73169c22685da832306442d04d3780c2087a69ac0f9057934ce09081449a6316b43014d2981aa34962d4829e8bbb168c22b85dc90b70bbc2468d290c0616b442f845b1a4a2064177848d0c0616b442f86051a52172c697885d0aa6216a697c5a30c0e175a403c2cf100d34b62d185dc9a57343c0114d2985de123441f8d278b6e180a692c48d05de348e2dc86029a4303542d1829e9a3f035c0aa4d1d8b4e0fc4227848901ae104a68dc5a701ba0a7a307c5a30b8217621f7c5a30bad0ba62f082e886670bbc302431188ee138c2728581062200e4284817b07d20fbc19980150d021ab43074d198b4a13bc2f984109a2f063417649ab85d2098c17649a5863e0e6a4d1c9a3134a147429489ac934b26c428f89aa9347269c4d285231345177e30485de9a2b09e432f86ad0ce50bb62f082ec893b10bc24e4d138d163446353864c9a1f063c2d04d0d8ae6097c2be4d0b816a0fea684c4830771341e2e085dc9a0b0efc1ef4d0386360c742d04d0189060ef267fc5a30bbd33f61ad83db19f71a1467cc6ad0d2910ee06481ad004510d621d8599086933de538847314f133d62d481bb09ed164e1fb83f90b260a74679c1c50362008a678c48b0be933be1c1847699db120c2fa4ceb8b32079415e4ce9870611f205dc0bb0265339e2cf85990a2e3396134851099c7338c4e9844313f9338e2228447137933861f983f50045337e14682f105bd33762478cdb87d611da66cc2c905a61e8266bc273047d) (q (ReplayFast.packedGroup 6 0x16dc6d7c4930c0536b611c8a8f060e1a4c57a4da98bc236a26d5c5d911c136a6119801d10a536960bc8232806b0bd401a4643816604e2320c02d00b50a3e1808ada806b0b84171828f051a0a1c3218d9f046a2b745368da7151e07245638863029e2bd40af8137155a013c07586470c9a1ab435386410cca36946aa80351626084c5814da7847608e458182151671190e6cf8add1b4e2bd43498a8f012a190a6d3c09b0c87368c02680570c42188c35686af0cbe190c6aa8b131b4a2a3c11d82391606084459c4da58bc204dc55680c5027604d209bc5e1026d368e2f0802700522a3c55681378166054409b4da1879a0f241e18a8515c5367e135825d010d366e14682f905c1365632186af0c451dce1368d9504d6001c6cd87730aa6358c3ba4d9d95b214dc5714d9b84ce07dc1048b1e99ef33dc52f4d9983ee2c726cbc12309362ba26cac26d04d6021a6c1c3cd0792360a57fc20315fd364e05988529b232bdc0af8aca9b1f2bc40ae815f15b207245614d878d5a19a2424cd8710922a226c6c3cf07960f145428b789b172cac4d28b288c9306043244d898d56198a6c3c23d04722c026c2c6ab0c49185602881f90c29360e58c89a5162d357e02780931ac203ca6a6c41b0842129458e4d47814a024a54ec2ab128d2a164d28b6c94a317942f1859b0b2a15d4289827314a213f454e869315d5212611b8a84905b25342aa8946810f021c41646158052015a043c263010d127658c850716d1021e04382670c2a12744248b1897071abc3164b739a9a09e2424c267000e26946a3449d800e099c0438615093a21240f78b83000e141c27e8b728c2f2b5c5718507134a2b8230ac1c9010e099c003861515ae13f45754615800e127429b808704ce185c30a8b1d1ae6351e58b84fb163d185e003808705de141430b86029a2b2db46b98b8495232a446b98a988c2f021c003849d0a6e18562f285e308e615542ba8a2a893b07246a48087000e21240f782670bc22c3c56c80510a0e2ca44d28d731a2a2cac59883cb02d211cc04986370c72185430b86910cc6351c24e81d49a8f141c59489a516560f2c0098557071d1a96021807c810f0724003884903de099c04389a51ae61a941318b0f16622b6459583d100d234540288d73166217840b480930c72185c17f8663054a076268ac0a516591a960438d730392001c42481ef04ce1a945c185371a8e2b5c68a8b1c9a8f019c02881811aea198611586610d5e19aa68ac00704ce07bc4248087170614dc2cd859508e6144c5124b8380ce35cc4d281c915c62c645bd816903020f445c186488d4b09cc35247179abe198a352cd73039207bc68a83cb0a6e156c35286170cc61c5c58e80511ae91c5e0f785e50bc615d438b8a2b1aea11cc56b4d1580ce35cc4d281c915c62c645bd80511aea0f440b486630c2e18e40498b83814a2de2593cb1914e235d404e8d1490c700ec03e46798bc2154c4ba408b8aa6218a043c267039221240f78007010e2c9c6a3808a8c3f0f2c1e78b688c3b1a3c049861f0c7d184632f86670c221874310868d0cf12c9e1338263170616542cd851b0392001c42481ef164d354e30b8b2f8c72024a593c5e50bc615e46a385e11a922b645948b2d14ce0f3c2b38a2712ee048c389c0930c6a18e430886170c421a2433ccd5300b5021e1338b830b2a166c28d81c9000e21240f785e50bc61784043808b0af219e43898a51144e25dc2ac8b2f06e6098c56c8b29164e048c1868d8181260d7431c8b898d561a22597c5e30b2a163c2eb8a5504c62cd42e98b2e8cf3159c2b28b888117019c5c185950b36146c2f285e30af2022c33c8d750cbe198c30886170ce618e46c0856716da2b945c283cf02d2024a6c0c5e114a225dc11282788cf3019c2f08b1b15ae2c741e2856702d229444bb8093044a18f433c8278970701440298b168117019c2f0808b078a159c5288a2712ee089413c86730c2218d432f80931aea048c56b408b96362db46ba83cf1b01021e133884903de021c04580a5170635ec58d8b6d1aea3606333861d0d1a0d7c6bec41b09492e0e05281ef170635ee1318b2c970702945c280a5010e2e0c58d8d758302075a5c1c0a50116021c333861d0d1a2db41ae835f061a10745b08373170521261338849105a087c5a280a3020a2bca6b8c31306b935b6189842106c1212642482671622001c6be8263164635b46ba8d7a9adb060402881ef1ada075c27e8b4a9adb072456d8d7100a2198c33386170c3a18e4346809302d22d1c6b68b449aff141c1ae4d7d80ce35e26bdcac51ae201440f780930c72185c33182ab00a235546bcc263164535d66ba8d3f1aef1a4c57948498bc2212417f4d7582ba057c56d81c9158935ce21784a49093099c0038849168935c61e583cf1adf2d044d28b3c90932c441318b23030207bc02882a503aa198c30b8639151a018c04c83c5012621240e48adb02d22d1c333861d0d1a35b61e28051094a106c2178b3d0a0e0d7a6b5c9a516dd35a602b800101d5359e6b080929abb35740494d658d56192a6b1c5e50bc615d26b0c64b1abf1aac31c4ad3860e2b4a6aec63b1a2203aa33cc61d0cf1356e1038a5e9aa700141ae4d4980ca019c56c4d47814a027453a4d3f95b605945624cfd82a6350a430c057107f024c32bcd470c410746433855510c1) (ReplayFast.packedGroup 6 0x1922238cb8104c617f45a9412b88e204ac4d2839b16de0c645b1802d0a722e12430cd850cd914e6032804d013e0f0412f826904d62d1c58e8b5703f2059c430412b88e22dec23a812b00ca01345c2809f077e097c134826b04ca2d1c58e8b57166207e40c08167012618dc31c86af0d5619ac331822d1aaa14e46f94d71877e01346b84dc3809a0d726a9c04d079a354c6e14e3d813a02545464dc3809a370a6ffc09d079a13fc6ff447184d611cc2388e1d16a62d541cb839b073a0c2c71d447184d2097c238847302d204ac032804d1c7a390c4d2839707360e7418583191c8e13e42af85611c922c6c5a28b6d16c207e404e83cd005a2182724c16900ca013404f83c3012618d4356869507b9391e0b480651c8e2c6c5a28b6d03f202741e687129c8f05a4032804d013e0f0c71d8b17167a0604722c1f90541390e0268b7916822c6404f83c3030207e404982a10c6e18e435786ab0cd6198c11681d5099a37ca720c25d168138fe1828af69c7b11cc1328e3d1b1504ae095826b1c822d5a095ce3f00ca390c1cb839b073a0c2c1358b5502563872721ce3f08e609ac5a94e4185ba09945984e3f85ba38fc1328e1a9c7f0b7471ec4731c720e5c1cd839d061638ec1328b2c9c770194095c09f025538e61328b2a9c6f2e4c2108ad09c6b2e342fe8b849c4f389c5c04e33878a2a12718cac71596380c1c74e2f809a001402c4ddf8bfa377a716ce15164938ae2fe8b369c5318fc0494e278bfa2dea712c2dd031314dc0c44e23959e11cc5654e21972611cc4274e1f96ea17f45b74e1d96a22d5c4d2847316a5386e6c584731661386600080589c2f10840764d599a92385c09680af1ab1385e6e882dd1c1d38567078b369c270e741cb4d9d806a3674576438f8a6e0e3a708c4730bfa2e02707c5fd166138361e783c11719382e20d8e09815e03b2703c4ab1b9d381618583131b75062611685f908ea06240c3858a9c070b740088013025a0e1c1164e0186062bca6ffc20b0e2701343894dfd934a2dea30fc61f16ea0f1c5c04dfb8c6a024a6fcc04d00b937de6a48ad903020a826b5cd6b16f537d61828af09be70ac4156c2ad0b1537c629b896685430a840eb463180e218c43334def85ea1e3a6f6c69507b537ae17b88e89bb30bdc6ec4de9809a07cc6f3c02b00ad37966c28676907f20fc02e4de3894e127a586cb37048e2c326f0c04d00b1377e29b8b7a954f009c0148a87026e2a9a6eec02d00b1376e2f185e50af935a61818abc844f013442d869d0cce07540078003044d216e02686270c9e35a21e8c3d110b51c5e38b81d89bb3178417a88ea9baf07fc5ac4dd58792024a6e9cb39055e2b12338c69d0ce137466e88aec848f06341234dd185ba2cda347c67f0d1d36560498d9507b5373e04983e11b2b33e431a40c59b2a03126e6cb2305ba2ce26e5c33b19e5091e2f08247046537260238dc78316071a6e2c04d012a01c402c8dbf9b0a18ba6d5c3eb091e11e26adc06704512b4e2f185e50ae52a8e2f28a5f84ae096412a4035806a072409385950ffb1ff415d403594be2b6c6d58aa3006a2b4c0858d5a95a7297c5698ada94bf36ac55181270b2a297c080825d0575297e6df8a5e9b871a241ae4dc18b2a0ae2319c69b0cfe18ca6dfcdbf15d518c634e86309b7f083401a4dab806a0b346d54dbd849a1a926dac25d15b536ae05f858f053e00d46d582d311c136ae460858f0b2a178c2ed845b08da22d424f849715d1356656785fd15a1294604986578cae01624a6c6890cc30c4c1ad41279b5a00d42f082ff0b1e16542f182d3058e253c49785db08b611b4491849f092e2d5a01ac58f0bc200d433081390166049c3cf82c1053e1e22093c12701d2165415d812701d23562330c0350bc21eac17a894d15ba097417f8adb054a098c133826b15b22b5c0038661047229426cfc63d0125049e01a81270f12163c14f80bf129a03fc6cf4ae795ba07245634127852625342f080350f562b9c55d86930272007400b80b315420a6455f81c705ea049c5634ae78392253401a85e70b1e16542f1859d020e03fc2ed8ae708261fdc3de82c508861e7c07c87ca929b178401a87ab05ea00d44a64d9f9576364c550494d8fae179c2f1894d0fee34c42468491092e1f843e58455097d25362c785950bc6176c22d846d0f9636c43f04675850e0b8201ac035129a367c6d58db50cea36de6db8af49b770e6c5a94db7860e2ce233acdb503922ce42f08139026a1a4c059813b151e2ab40318097005e01c431686af0cea36dc132827916ba159c5aa4db78b1e16542f2825305760a7c40e82c1101536d60e48595057636b62f082f51b7919860288ad91a9206043308d549b5736d44a6c0351b3e253456e82f51b5925360e48595057636b44a68281103a0bd46d58ac6929b36b417a8595057636b42c785e3158e36ac40e8db7036e17645ac8941129e14a44a64db78b1e0a74581887d052a0b826d5c58f0b2a178c15582c105922c4c108829d1b5536b62f0827b104900d66cf8dad006a36dc6dd4dbd85ee23ca6ddcadd0b1e16542f185e105ee23cc15c8211053a17644428db9859e25f26dbc58f0b2a178c2f081c9057623cc16485d912f936b601a8d9f1b6a08d46d481c90b2a178415d88f305ee2ce46d68b249b6b367c147c28f15b936ce17b8d549b63))) (q (q (ReplayFast.packedGroup 6 0xabc11682270ab207e45c0825f168111c609581850a0a0f2c1df838508e209a45c6447185de16546cc8b6c830b05e40b3812b00ca013404986370c721abc355866b0c9611c4682818916d235cc0c28aca9a0b11c40328167009a024c31c86ab0c9604ac252841b1be609a46f38d05055a2da46b98aca9be7129420d804d1c1237ca682c12b0942129c252841b02f201940b3804d012618e4355864b0c6e1abc33586350d5a1a5416e848d1bce06041168383055a37cc12f8e1b0abe15846828e2b9a2a2b3270dc04d09f20a840fc8e1183fe2d2a6f9cb751ae62b42156c16700ca0ab2238c17900ca059c02680930c6e1abc3358471031201940b3804d012618e435586890c6a1ab43108e2f1be6370a0c4c2dd00ca0622320c043010911c6320847104d22e02320c64102f201940b3804d012618e4355866308e22c645a08e0d83f236ca705c4a707c11906238825f170111c60bc806502ce013404986390d561a2431b86af0cd6194c0958e031aa505e60b3812b00ca05e41c084710c8209947068d979c66213a320c3811b160f045964471894a106c1cd831906162694026847104c2099412c80930c6a18e435686ab0c421a243208b0d1c362c5a586c04d06b511c625084a707360c2c1cb839d0702362c6a986850d5a1a541ed8b2c82f311c40bc83c507962de20bcc47102ce04ac032804d012618e435586890c9605e41308b2b161a2ca46b9818515852c361308b2d1c2235c20bcc47100ca059c02680930c721aac325812b1afa09645868de702f22da46b98d97159505e6095816700ca013404986390d56192c6f3847502f1379e0268b171ae62b040c2ce0b0949060e20d80ec82f3013404986390d56192c31a86ad0ce60bbc2ca85e1094a106c70d8d73057e38940fc8179046608d413c8dad0aa20a840c1818482f318e435586630c6a1ab4310804d02f206340ea82af1bce2afa712c04d1ba603c45624e1b8c6a1ab433986210bc22cf40fc8e1b046a08cc0c68de91609386e13c856716d92c360328167009a024c31c86ab0cc618d4356862106b22c3458c849d168207e40eb800300ad2c36032804d012618e4355868906262c326bec06502ce013404986390d561a245958b0f1afa2ca46b98d97158535f62838d71165911c6095847105de165459b8b8104c235f430f83851b3335cc15f8dac9afb2cdc1308b2102ce019402680930c721aac3448d7d16ea35cc5688d97894a02bc157841b1abd35f61898d53809a2c366be835a8e2718d43568621166e09845908de9161911c6134816704be11c43898d7304ca2c3c5918ac3172307e43d4c2af044d1c4e2828b69077e2db2282c3c707822de2238c16700ca013404986390d561a2423885050cc3129420d816700ca35cc1328b0f055a2b0a282c265165111c6252841b009a198471c42ad815e0abc6af412b8b3616542f0812b08e22e4c15689a516de1c4c6a98b9116ae1414091825d168e099c0438d99163a146c28387a88a0b2e4c28283cf00ca01340c0825d0a0e365c1504b919aa601940b382dd172125ee2f185e50bc2159c2bc855712f52e464d28b9316de0f3c02680930c6a1ab431c86ab0d1218dc357866b0d2a2e1470d8dc309f62e4270dc30b00260e64116839d0aa60f72389c12b08e22e4c15689a516de0f3c0328b3104c22c742838e1b04c62d5c0b387129c3711c4598809d04b22d1a389c261163a26945b782590e26365e0fc8b46855b11c41568d53813e2e1258acb1d1726166c2ca85e116de1eae28d85038a0e25d2156c12b08e22e4c5bd83cb055a2d5c1318b310a6e140c282c2671639140e095847104c62cc4032811d0bc209745a3808703f219246cb87aa855b04ac2388b93079601940268167012618dc357866b055a09847128b30855b04ac2388b93079601940b3804d012618dc357866b163a0ab4598853705ba060411642ad88e22c740958b93079601940b3804d08ea09645a381f9055a15945c842ad812618e435586630bc22dcc11a823302f20a840ea85050a060ab2238c12b08e22c547158d53013e35fe1338b549aa704ac2388b151c560f440b48065009a024c31a86390d5a1aac34a868904ce387470d8b5496cf0c045a74b1588e204ac7158e41025611c45b38e2b16ba0e6c18c830b134a0f440b48065009a024c31a86390d5a1aac31086891afe097471d8d530a0e2c4458a802d040e016a6bfc12b16ba013470e8d7f1625390604e809f16aa09745a24e3b96a22c5c29c8b3c9c5705a403285fd1c56027c5c64e2b87a2013404986350c721ab435586950d1226945ba83d1171a386e026849709220d6c1ed830b073a0e625b3cb671c3609841338b249c3704ac5b38b5d07a205a40328e1b04c6096470e8b131672141c04e81f90e252d760038b5c9c37386c238839707360e741858e2a96cf11c41cb839b073a0c2c5b382611c3638ae71d8b2c96cf38ac12c8b67013a027c5a24b67825611c41cd831907a205a4032804d012618d435686210bfa19060268b21169e2d9c0fc86409c5704ac7154e1189f62cd25b1c02700e911c6239812b07a205a40328471165638445a9826704ba39045b14e1182563842238c12b08e611c2158c4fd16fd061604986390d56198c15081d9030a0ac42c54e41813a3902721c301168137ce27d8b7e96c72c645a0853983f2) (ReplayFast.packedGroup 6 0x2ca42178e0915850f8e2f08b6f16622e4c4d282dd1be22dea1c7c313071d0166014805882d3059c0b48b5682f309740bc43918e2e024a0bcc17907222d521edcb5d1626166c2ca85e106b2141c28d8a2512ca154c12c8a27164a09f4112884a872305e4095859507220f6c12f862507c62db2312c3cf17190f6e12f83d117260f3c1e58dfd1c3d0e460b38065009a0f6c12f80930c721aac344864b072219a46f383db02f2059c032804d04be024c31c86ab0d12192c1c88669094a106c24682ad1c550f8e6b982bf1bb10e46252841b009a0e446f943db82f2097c71a417987c60f6c58981790256019402684a50942097c20d84a716ba18942cd859506b22c34283851b0d0a2894356855312f52da6357869087b70f6c1f1c3c1078a0efc12f884e87b7059c0bc812b00ca0134252841b04be024c31b86390d5e1aac329866b0d221a243258b0d07b637cc6f389a51ae60ab471882591af90f6e252841b04be01940b3804d012618e43558689161a18dc35786910cd6194c31a86ad0d2a188425084a7162e2dd41ed839d07c60e5c5b443e3825601941f1838f04b22ca2586c04d07211c4e70c812c82f304ac032804d02f22a143898b5716262d440b489a516a6097c5ae80930c6a18dc35686af0c421a4468a8d52950b0f0c1df8d6a8e27097c586806502ce013404986370d5e194c31a86ad0c42059c0958065009a1c4c16e812d00022a12389c7130bfa34126acc04d012618d4356862100b6000c1504d53871e34fe12c8b249a2b01340028dd700b5341612c8b30961b2c742fe8b20960b011403f4a8583f6016a1f1c16700ca01340028e0300b62ca40f98247160905e60958065009a166c2ca83590782097c28d817916ae2c4c5ae81690a0e024c51286350c72154c35686ab0d2a1a241f08493072105e612f83c10256019408e804d0b2a059c04986370c721abc35586530d120e4420d83e30736007c12c81791ab10f8e31c86ab0d1218dc357869106b20f04095806507c6370c542849d0a0e0e3c5864a858c721aac34483c107c6370c324cb210c7f13fc5cb43e38626389a1c8c35906b60d7c1858313073612745c04179857203f2095c1791c8204ac133863e82570f8c1c8812b091a2a1431f8d0500ca2c6c5a28b6d1c5607e44d2816516f20f2c3248d7a9a0b097431f4a8582f22d74135863f82f22d541f1c17907c609a45ae83c504ce18fa41fc45108710f8e1c8812b0942129c252841b02f2178c2f285e107c62d741e2863f04ba15e404386991ae620fc2b38a8502ca048c56081f90f592a162b383c500ca01346e7497b8d2a0f8241fc065023a2c4469f8ac5015e0aac6af46998bc617942bc859b0b2a2c5c59e851b03f2159c282463f872204ac252841b02f20194026862596a235cc56380af02ca11c60498d6101d90f8e0bc825f072209ac5a883e3134a0efc5a943e3872204ac0bc8065009a2c4c5a88b3903f235cc5638165107d0e460bc83911afe0e4431281790256019402683e316ba0f3c33486890d5618e404981230b2a0d642cd851b0bc6179458d85790a0e06121f1c39102f209ac5aa43918c4a04ac25084a7094a106c0bc8065009a0f041c8826916ba099c59c856707c21a6434d86ab0cfe1a2431f835f0126048c4bd43918782189409584a1094e129420d817900ca013467d8b5d07c6048c049847107210f8e2ca83590b36146c1f18a8499f70f04026826b04ca2c945898b39030207e45b08e0506b52d86342868d0d5a1a7434a866707c2075c2b084f90abd2d7e22884c48c4b096c31247ab89f21eaa312c1790c4a09745aa4669879e0d64252841b009a19a41858313073612741af4669879e354a312c17904be2d74312850704ba2c4a312c04d0256129420d84a1094e05e41ac825f16ba18941c883cf0b2a166c28d80650cd22a12586c259161d2a161e786790f570d7c67d83e087230f3c1ac86350c721ab435586950d120f6c1ad835f073a0c2c1c8849c8c4b05e41ac825f16ba0f3c2ca859b0a3604ac25084a7094a106c032804d06260d6c34286890d5a1aac34a863907c21894334c123012518962b08555030914163f885570fe911c631c86ab0d1218d43568695009a0c4c6b8835b0a0e106c588849f0ace382a1f1c50712f62c420c2c5e10cf225da0bcc12b02f2027404f8b45045a0b740c2825b150a0bbc24685950bc22de468a8e2b16360afc157825f11e614dc5c64185825605e404d8095013e2a5c04e8b45045a0b7402a83590942096c0c2839715f20ebc25b8376830b097c5bc8b8d0a6e0612116c259165906263358188830b0d642cd85950bc21eac58d417982f20b740c28381134a11c4282822d16da0c461e28269109d08b6095839b063226945af84a1094e0c2c1cb839d070212340328b17161a153c12f8b3d150a07e40c0802d009a016c31086230c4a1ab435786ab0cbe19a4341869903ae08b419a83e3099a14741884b0d8702365a282c471030a05e41e783c1171a09a41cd831904be013458d8b4516c207e4016805b0c421ab432f8db288e30614095839b09420e5c1ce830b094a106c0328167009a024c31a86ad0d2a18e43558689161a129c1ed8a84830b05e416e8167025601940268185094a106c282847116d235cc56580af01da1934353866f1a0a09a45c083c516f134165658b190302)) (q (ReplayFast.packedGroup 6 0x2b745ae8139003e091c29b8dba848f34fc0f9c25b000217840f98247134a0ac61cd8ae1003e04e2123c1f304be000401a804d0bc2091c0e48139014e096434084a508361a3434c853716322b2c0c082af01de193435386650562076a34cc1c916562b0c0b584fe8d1b01345688b37164205ac15789690c9a1a9c3328d5503fe2e5a340c259000204ac1e884ff0c4b17f46b544ff8bc204e405381c9000200d40268069079614dc5878ac3055e03ac32686a70c76024c04d809515e21a4c54443d1800204ac2f08139014e07240268b37172625a403383d10c9a1a9c31d86990125091e12c897a83e7097c000804d09fe129420d824707020e5c1cd839d003e0c2c18c885315be2bb456b8617005a0f3c1b086850d1a1ab434e86810cce0cd412c8001006a132c0268ad91aea07fc0f984e4848f13fc252841b09420d6412f85950b3a091c0e4883e848f0d6430f8001009a2bb456b8ae312f6141c189824706c22b54346817b03e61a7433381d689ff097c00086250736007c42984fe8c4b097c1ac8001006a187c31282591c2a019c6ef8a518bc204e405381c9000204ac5688e3716420abc6af86998136025434c497b800236724b4c04d15a21c4c590484f955e019c0148a508f5705ac5688acb0f4b14dc5614713855e03aa34ccafd0d262a7a348cb370a0e2c3a312c00109ff2bb42fe8ae887c713fc575438f8002026c04a809f15f22a5c3498ae4845b0d6c0bcc3890c4104ae0b5816f159e072457440018002027404f8b4504ba04ac000809d013e05e4116438d96262d742cd85950a362d442838a24845b166c2ca85e1168a2d545c6822d05ba259c29b855716f225944d2825b0a3505e6000809f013a097c5a2405d88d612ea02acb4107922d1a007cdc11bb100060bc812b001e01741c6800704ce021c0008207009a01542cd85950bc21e943eb8557044a14dc2a987d5164e269428d400180ba00046bd438d84d601760008b5500ba0e34000817902560b742f089670bc617942bc8d0517190176007805d04c20c04592438d84d201720eac04d012618e435586631c190176000812b0b2a2d5415c8dd8801f00040bc8b44800305e42f185e500020f041e283bf109e0c44135857d078a0f041df884f150a04ac2ca85e104ca362c00789a51ae62d4c58c82bf15960b7415788ea801f0efc1e083c5109e157c2cd85950a2d00060bc812b0bc617940008579001e001c043897b00ba05e4000800f04ce001c0438699162235e44d28b41025614dc70887d6801f05e42f185e5000215e402e812b00ca01342f0838f03aa09843898167012618e4355864b001e159c2fe896907c60b7431284a4801f00040ea826100ca0134095805d02f2178c2f28579071e1c4c0b380930c6e1abc33586530c6a1ab4310811d001d07561c781790bc61794000857900ba04ac34881d502ce05941c6816883ab00041c781790bc617942bc805d0256019402685e103aa2d7458987130ace35c40fc84f916e60a8411a8da483ab00041c781790bc617942bc812b0bc207542b382f512d107560008065009a024c31a86ad0c420e3c59081f900b6000c0ea471396ba2d445928567134a354a007cb371ba2003a0eac065009a024c31c86ab0cc604ac0fc81d5054a3762348c59b0b2a2dd428d8d70871f05e42f185e5000215e402e812b00ca013459c8b3d169e34540b3826101262c4431c86ab0c9633ec252842f08363892000c26b04d20174000816702ca05a45a8838d9ae62b1a000c05d071e05e40958065009a00045a88b13134a09940fc8b53164a024c0c086371c361abc2af86530d2215845b98235047208dc5478b030086020403e839d02760e34112812880030e3c032804d012618d431b86ad0d5e1884329866b00020b74389438f82f201942f185e51672059c132826916462c440c08e1b025b15f42af405d82f204ac2cd85950bc617941ac812d0af2017413380070a3635c45b68b110a0e154c512405d82f2178c2f2812d0af204ac026805d04c234541c7816702d22d7425284a10ace35c420d84a70f550e3e096805d04c204ac0bc85e30bca15e468a8065009a024c31a86370d5a1abc34a8691161a2d745928567071e0f747098b52961b04b402e826100ca013404986370d5e19ac32986350d5a1a54310812b02f2178c2f285791a2a2c3416e800e961b2cdc2b383e10bfa129c2508b3080bb05e42f185e5025a15e41ac812b00ca01342cd85950a360174049816716ba35c459c405d86b216542cd851b0bc617942bc86350c721ab435586210d122c3420d84a51ac201746b8c56716d90176026805d1641358659c8b4f19f717f45a3412d84d605e4134812d02ce05a425284a10836129c67d412d80ca013400080930c6a18dc35686af0c42194c335812d0e260b74589805d83f20172389c1790bc617942be800e825b01940268179012618dc35786530c6a1ab431082230256373438940019ac20994032804d012618e435586630c6e1abc32986350d5a18840958b0f164a07e402d8001000604b417881d49ac305e41328b229aa72d4c29b8a2a801f04ac032804d0bc204b44b48001001e016c13882289a2b17846e68b4f12ce34162a9896896df2d1c2108ac496db28ac2ab8a2692f7159c10387d882f3096c0bc47178a6a162a334c4a5107e1282312c41b009a) (ReplayFast.packedGroup 6 0x60e04e800b000236d2046c08d0016000401a812b0ab2001a095c26b001502360058263011a019c0348b2a811b000401a8055001601c4131826b025a001c02680930c6a1ab431086990a6e14e458c40718016098c135897a80ab0974005c0010bc2002c56e8139003e36ec000800b006a0154589805b84c22c9429b826916b90156034800100162b9c56e85e1027202cc55686cb027607cc04d8da31672185431186af0c5a01540af8af516aa1a4c54783a100e501560f9800b167200045738add0bc204e40598aad0136185431086ad0c8e18d403480a7009a024c07683c9083612945ab400b83e600040268055134a002c130826900b60224048812b094a0e6c1cb8aab08360c2c1ce81c915b62b84576835b15ca1a1467c808c80b7269400085e10562178402d8d5100e102362b383dc80e300040268adb15763524576809d079e024c31c86ab0d120e6c185835b083610842528ae880b7000402681c915b63524576809d079e024c31a86ad0c420e6c18c8ddd15bd002e02a89a503e60004026800b0112024409584a507362aac20d830b0632072456f8adb15c22b5c01681f9045a016a005c1f300aa26941c08001001635bc5708b17013a07240fc885a801707cc02a85e11aa201641c08001009a2bb456d8ad70c2e0f3c04e81f91ab2184400581d680b32694000804d04ca0e6c00f831910a62b7c56d8ae115ae2b64016809d03f2016c31086ad0cbe0f8c6ba4055800200d402a807104c225ec0e487ab00aa01c4130897b0bc204e405981f3013602340268059155e2cac01480670306024c1888b788307013432b405980aa01c4130897b0bc204e405981f301360134034805902f6024a02cc001006a098402686350d5a188402c8537048d016631a86ad0c42013402c8ab880e3023402a81f30002060c0e486cb00e205ac0b0812b157a05d4250407183e601540468183013607240388aeb1add01c602a81f3011a060c0e48595057e0754038817b8796186a038cda9046a01a42f08139014e1b2c09d809b0392013404986350c721ab4355862b0c42192c4b4822702f62a9c0388a8700ae092c57f417b80d2013404986390d56198c31a86ad0ce618ac11a8001006a07e413c85511bb20a840ec8383000605ec1578075157e092c5404227809a2b143898b1083ab178409c80a7039213fc346418380022bb44bd8adb15c62b8456b80690796060c0b5812b1ae62aea0c1c09d009a024c31a86ad0c4219cc0fc809d000217840c1801d046608d413c856715c9060e000804d1bd2015c56a8025005a0634011831715bd023602a81f3000200d4046826112f6072404d87ab12f6178409c80b306b2187c02681d50306213c59541838bc204e405381c9000200d4026806903fe024c31c86ab0c96060c25241d592f6178409c80a703920d6430f8001006a01340ea8069012618e4355864b03fe089c29b8e3701d9089e0268e17166107fe3d28ad083ab01345958acb16f6019c2108470825b2d045918537169d02361ac805503e602340e48aab03e60154046859503920d642ce866900aa07cc04681c90136178409c80a706b2187c0268227012618e4355864b150a01540f9808d0392089c2f08139014e026c1ac861f025a07546d4823503fd089e2ce859506b210f42cd851b00d22e045658b7b093a108437c41ff83f20d642ca859b0a3601345288b730a0e19e4178839083ab2d046e98ac516de01a46af412d811a026c1ac861f009a20fc70a83d11682019c0c0849d1c8902361ac85950b36146c30f80010bc617945768ae315ae141c046857905f60612046c50700d2000456d81f9013a0134153839080ab09a434081f30bc207540e486cb027204ec059826500aa02340b58161158a2a845618abd00521a4c54082391b8901560f9868103aa072404d85e102720994053804d00aa129420d812d161e2b0458c806701da1934353863b044e024a096c1f30bc617940968055094a106c0f9868103aa072404d85e102720994053804d09f207fc0fc8b0d1aea019c0c086671c361a74327822715960abc07942278b2a0afc0008035070a37620ffc1f31ba62b145a581ff044d01560f9868103aa026c132804d00aa2c445878aa7163a019c6c18093163e18d4105864480ab07cc34081d50392026c2f0813904ca029c00f805503f22c34567842f0f522b2a567cddb0abd216e3d48ac8885f0604033804d09f2386c6ba83c90cce2b3c34e82af10b501560f98b41167a374c562805500d2357c217841b06d52c363d48ac2885f2c8c02a81811c3507560008adb15c62b8456b809d03f20754252842f157605ac3d441d58002099456c806915b602740958ae91b420752340c26906b21a040e48aab03e6026c132883f16822bae58c8b9115952aae00085950b3a05ac0b0812b157a129425084b70871026e04d809d1aee38f241fc313078e01a42f08139014e072402680930c6a18dc31c86ad0d5e1aac31086130c96198c34c883f150b2b046a680ec907f178409c80b3014e07240268181002a00a45558aa103f20abc6aa46998bc204e40598b2315521854587468180022b8c1348313078e07cc0008adb013a2b5c0fc826515b2060434084a1094e129420d8001009a0d6c5b08ae48d03000456b806902562ba46ff8aea848f016455441f3800200d42f0825f03e6)))) (q (q (q (ReplayFast.packedGroup 6 0x178c2f2808d03ee03140b28ac71ae60492062c4a1094e2d5405283bf000229b40c486350d5a1a540628b7307be05d411a83a10259023659c808d162505a649882c9145d02365ab8169000229b4028806516aa02340ebc6390d56192c0828ac7015e0aac07541d58016001c6db41838b72162a096c863151d03162b48b588017002c0038b670602178c2f285790b2a178458882b9054e36b417a80c481130bd40444035806a2522062c55311e902ae0968dac8017099400540919c7e2d02005c0070016390a046c0a50786024a007c30515f5002e003800b06022c42005c007018a0144046800b094212dc048800f0156060a0c4c3bf1a8d060e01d85e70b3616542f185e501020ecc1b781258afa145c2af40ab83020b7402880650b1e16542f185e1046a08a433682b90bb61aac15386631aaa0b4c47b400f894a106c0b3806516462cb4052800e8123129420d84a1094e123402885e70bca178412983b901220b740558b45152e08e4412882307062082055c05102ce01941df80ab151a029404982ad0c722a04355894d152102ae1df805102ce019404c83a11b290246252841b02ce01945918a89165a025c007c3bf0126198431c8b290d562532005c05102ce024400782dd0302002c5c283bf00ca2d1c05280930c6e1abc329866b045208d44318cfd02762acc05581248123179c2f285e104a60ee404882dd0312060c5a28b85047211cc411418980162a620c1c5e1074220844a9823908e62d1a048c5950bc22a245988b2d08e60e844a982f9057223f2046c007018a179c2f1808d012204a62508b5f09490246028816700ca04ac16e8181030618dc35786530cd608a411a8863012204ec0948125015e388a0c1c183168a2be45c280a11ba9060e1df8093014a028c57940918bce218c0808154811b178c00385e70b2a17941dc81570122128425284c508560afc04640918bca094c2f385e30bc2130409582dd012211cc3a2895312c6208c0378173150504ae6fa8b22818b059c032800114ca29d45338a6b00a202941df82dd0302024c31b86af0ca619ac1148235047208dc52c8a630086031467e8a5b00fa02ac09d8124818b00041828a6080b311cc2fe8058813711ac262408d8bce17942f083b902ae026c16e8089018a0abc58d8aef011a2a1a062c5e1157a2b340468a8081372cb45788b0f15122b0c1d0813f055e1cd2048c5e115322bec5c2808d827e0e843a140898bc223cc475838311c9021e0fa82a080ab0bd4478400784b2001a01ac557105900961f58cee800f166c2ca85e1000e097c6ce816702ca05a45a98b13164a2d745638d730a6e146c5a8838d0a0e048c4ba40079a92165400382bf04be367401a8055004a2d4c5898b5d158e14dc15580af030201441ac892f1c3a129420d80f30c9a1a9c33281db09fa2d62012c595057e178416e802516322b2c5c08051030202bc15788f30bfa155c5bd81db094a199c20d869d0c9e03ca012c595057e0094036c2a7010d009616e85e10dbe23ac479838508e607fc29b8387015e2c845c98181094a106c15680f30c9a192c35386ab0c3219bc32a801504520494012806d046a04ec03e8a9e80ab00d412f8595000e0afc2cd851b00aa2d4c5898b5116ba2b1c2838537153901562ca825f0b36146c01a8d9d000e0afc2f082dd00aa2c645658b81093a0abc4784055806a097c6ce8595000e0afc02a407185ee1cca02ac2dd00aa16542cd851b00e2021e1548ac080e317841578ac915a207fc28140558b2a166c28d85e111e623c429b8b210c7e2dd201ac25f1b3a165400382bf164a2cac5878ac3166e0abc1e580351c1e129420d82ad094a10a4250800114ce179c2f185e5165a131404c8a8900aa0dbc1d94055807605d403f4035966e166c2ca85e11652146c34888f1125a251c16d84750bf21c5a003c00704be367401a8105000e097c6ce80551ae60d640388b531c3a2d7429b8b5715ea179c2f184c116aa12ac50c40719ae60d646ce8d4900e2189416e8d7306b203a42f083cb0a6e1ba44b3847303122bec35786370126028c71540719ae60d6471080599726179c2f1805880ab00d408285e70bc601545a98b5107b611cc0388b5680ab179c2f18055170217f40388b7a80ab179c2f1805500e31284252842b0989015616e80550a6e17f458a40558b2a166c28d8b75172611cc02a405989822e342f082dd0bfa258c2558afc80ab178416e85fd0c92259201ac0010b3616542f08a6514da29c453f82dd0a6e259c67b8d730a36140c537402996f2028c57b40078002299c0828006801f2cc4005c473001d001e595825f166e0f2c58780511a922bc40038b3707962c3c02886390d561a247168d73094a2ca420d83130d220d82003c09301462cb2000c00b04ce17840148d5100160004003826315b1001e02a800115b62b5c0fc8029134a2b841c0805901220224005804d0256001c30b86111ae900a600582630bc201c409c8017003a072402a800b000200d40958007010e04b40468693011e1dcc42481c7052600a429b8239152500a62f08139014e1b2c09d8d9300aa01640448aa90d3200a4062408d80b2000401a8d8f0a6e364202cc00b071e099c04685e11aa2023402a89a5001600040268ad715c22b6c0fc8059000e0f3c28382631bed02360058267001602340c1825d0135) (ReplayFast.packedGroup 6 0x1a430d870b08be14e2333c59907dd199630385f48cc7150c2be46618b860fba32fc60907dd05260a487108cbb124c6d8865b860612c227fc329075105260a484fe88ff125c23f465780f60ef232ac5cb0575194e1a4864f87e2075a0a4c14905a60b3c361864b0da919361a481d88c9706ec0c446498c1617d2323c60b0989191624685fe8c870fc410a463f891a34c231ec45d03a918ee1a781f28bf3070409541498e0202fc032806900c613c40a485f90ddd18e621f84ba8c6f110c20246358aa614fa171c2f505c518c617782e88c5b1164315c06106fd18962e580f9089e10da30fc3491a3117e62fc86ba8c3701940348619892211ea2efc06500d20f942ef461780ca01a427846158606180a2fcc0e30bf1184e07081c88c23135426980228bf30b3c36a45df88fa1c022edc0d70429176613982408baf030c0a4458f837604aa2bcc45d09751566032806909021c0429cc4f10ddd141e14382e48a07118c69744ff8e1e13f6034806709e513de032806309eb05cc0a344f389961502278c3e908f913be00b81c689870e5c1cd83191a0112f618984b785ce05e4026449d890a056a23ac03b00fd10ee05b8130885f15341dd442b855203aa214c46b0833130c2f684bc882f1684687802309a6073a20acd250031104e22884ba882312242fa432386460c842d043e3804e0e946f08dbf00e50f7e26484e687b7121c2fa43d19a4a07321e5c44b07e234ea1c8c30d05610e3e05880fc856b0ad42d0438d850e0b7a1c5c3a500e50e1e18b836a870b0d140ff4361803a34940e7435f863a008a1aec86100990d6e3038cfe8623036421d42fb879235b2178c5e113550bae1e08dc280af018c5b1404d809a015a03ac06300e908ae033822a85cf014c1ae42dd80d20e2a158c05306b5076e029835e80a301440ed40f3809e03ca076c04f01d903be02780ee81e3013c07840eb809e03aa039c06300e500d62d18034855f1aac35042ad8d5a37ea151c67f0d350a8634e86a8853f1a74351429d8d3a1972126c6a70499091e357824685231abc341428f8d5e196a126c67b0521005630c8014848f184c00a42338b8634e2116c5a30bbd08a62d18d06844f169427842158b4e104a0ffc5a509dd07e62d284f683eb169427941f38b4a13d20ecc5a70831075e2d3841483ab169c20841c98b4e105a0c4c5a9054506162d185d882f7178417541378bc20b9a005c381001504b62e08d2e825716a414e4001800229e2093c00114ed043e0008a74818b00045384093800229ba048c00114d502360008a668113000452e408780022962036c00114d9016e0008a7c806b115c2e185d6805f15341d9400f892620ea005c25d000f002c0038e4316a5001e003811d0b2a072415d8127001e016c00380870d26003c54786cb029a2ab4017811d15ce013c0058b39027601a42ca81c90576166c2f185e516260aac0fb806d164a09945ae85750a262d642b2803480db025c6aa82390c61003e00381c90016021c349859505760224036800e81130c045624087801636dc00583011c0101b62f385e50771002e12d800a8053007c1ab400b800e072408e80010b1e165415f80290d261b2c0a6825900da002c5738a6d16262a3c5568b25042a369c14f8b0315460aac043400b8bc204e412c800a810f0a643fd406d800e00a4349811d0392165415f85e70bca01b45738b5316262a3c1558b5507720e845ac81fd0f2101b62f081390017029c349811d024e0724036825f0016179c2f283b9010e2cac5c08acb16f22a4c033816b01d60f1404c8d668053001c0148b5304b204740e48595057e049c592853704be2d72014c259005207bc046402984b2001c0e48595057e097c08e81270112178c2f28573039217941418255026e00a2044c5e30bca15cc2f086430189021e0ff8091011100a6005809316323644595802917022c1c5bf818100ce363427e80868127002c03481ff02f605ac0878537157204b40548092821f05ac5878af1166e2cb45808b35055e028c27e81f5072103162f38283049a056c3654093801601a40ff817b012618e4355864b01d602461578b0f0a6e2c82046c0070392165415f80c51bb20724005811d024e179c2f28069070a02346b4816b055202241dc8137021e3554333869d0121043e1818aee812318f4327809301d602a455280a31561003e15480888017013c0288ac0800f002c003826104d23672005c00704c2002c5a98b2504b6003c1348b5d0a6e024202cc803059e2142007c00b000e003c12d8261164a2d4c0008a6d0b2a041415d826916ba14dc5ae85e316720004536858f0b2a358c0878b550bb6159c66c8a568017002c007800704c216540958105057609a402c412b801600041808a6a825300841ab409196ba09845928b39000229b42f185e5042615d45ac8b0304a2159411b8866801f003c0058db6801f002c00780908157062c0e54059860202aa007c0070016178c1308185001e179c094400f825601640078b46830b09a4003412d9a8a2bf2092c3670871048e1898d80818b0c0c57b408d86062bc2005c25b000f002c003828e8017001c00085e30bca01940058a6d16a62c4c59c805103aa03140468b550af2048c0eb818882472d74589859b0b2a05945638d730a362d446b8850702460612062cb1316720144032859b0b2a)) (q (ReplayFast.packedGroup 6 0x17ee1cd8319096d141e1a284b6871b0ca425b42e5845e088c1c082e50e960e342838b3509e618d44ed8761165a25c2283c22307022cd4279863514410e3611782e504ca09844d2822307020e34283874f07d22cd43a382870ebe2b1c17c873f08ee125c2fd87530b16172c26384c90a361d92283c9a504460e04283895907d2030c202840715de11dc21f832912d6125c58c895e871b08bc1728223071a259a3a5c22307022cd454984f315b22a5c4aa85070e952a5e59a8a930702088c2798ad904ca09844d28a97150614543ae4a978702088c2798b2d152e2b2a56cca9715b107c60f8850895272cd41118b37152625643a785078242141a549cb35166e2a5c5498381165a36e254bc607152d2cde13089670eae271c50f80c3050e0a6c0cb819d0fae0a0410c447d88fa1502172c22f05ca2cd61cd8aa1864e0c640ff4a9784b22a82172c22307020b9454b4b318b920ae2172cb3109e60b9444188bd02421ca2598c88511821cb4596c12109e12cae1fc80229653148c4334b278b8e1442592c34510492c8e05b813296430bdc43e4b1f8b12101258ec2c910ed2c6e164887e963310d420c810506ed2c5e2288432962b2bbc5164b138af60e6a588c5850a812c3e08e82e8961b05cc0a54b07899214742714b03836e07e2580c3e9080d2bfe2da85550bfd2bf62e0851095f7154c2ab8a3a95f3124424989b295ef154c2ab88da95eb0bdc6d84af387f21682578c8c111962bbe1f4882095db1e0c16988ce95d70b3c5164ae985822442573c2c112292b96061814a95c70b044934ae1859a0b3c3fb4adf85a61e1256dc39b003e04ca332c5a30cc92b661678a228983182c26046a787d21a9a547ca8f11c129be537811895af0bd416f4ad585ea25ca568c54f0bfd2b3e4588acd85ea36c2565c2cf12e50e3617a838c9593030c339446988d212ea563c38d0e8d2b16294882c95870b3c160894495830b044a74abf9b62284255ec1c303e52aee1a2837895730b3c5274ab38eda030c4f44ab185a61e2a557c55503f50d4e1a983bc955b0b3c5204aab8aaa195a554c17309692a9e16789dc954b047454c4111822a0dcc0884aa385921c92550c2650ae92a7e164887c953b21fc16488e2953305cc0a24a97914613cc4534a93859e1daa172c5410b0e132c17288829523111c22088b8951f0b4c3c4436181620d820a0c5b1028120fe2a9883e90c3169c430438b81320e2a23fc3eb08fd2a36305857c951315142be43e381320f8a17dc05305f518f6240863c94e3084c53844b7891612da543c51d0cf1114e3048452950b010c0e7447d8b0a11f2541c4cd0a812a060cf824294ff11bc67f46af833a1aba53ec45f07dd29e62db85fe94ef112c0ea4a7588b210d20f6c18b03d929c601f8dc694df0e3c08d405183020142536c04701cd25be294852312dd291629485231489109e19686948283110c1f38426827b04f40a08c1294d7120410a49a98cf2139426589a894cf125c0124a658b92134428847b185a61ec2531c9e3065a26b2216c42d094929860c681ca94bb16846818a5b89b2008a52cc4470ba90316242860b01892946142858a9357121c0e4497b829e01fa338c3e90805050e6ad86710d3504f60a1813d174d25d62cf81c892d3155417b81fa80af0e7402b40c58a8e17d2005c00b018900263458b891a222cbc00480ec92cb134411349638b3e165c21c45198992138a28ac5190b2e145232bc5ad0bfd12de2a6865680270bd469840038026000c25b43358a8607fa148c3350522188a4a9c3e7080525366f2827891eb134428b48f38b3e06521c9c319072523c60a7807c885705ac054842a8af70fdc19385a08aef15dc2f5857a90cf16bc2ea486187e2216e2e585a090a7118c69d484f8996138a424c485098120fe41085850a7520b62d685d487ff16141ff84e6904b13440ff43ab80de0eaa411c5cb0865208624884768f57153403d82528f530cec1a680228053005c01447a5833609bc1224791808a02123a2c06104411d0e2de84cd0b151cd614682f90d391cce264858a8e2f0f54257471588d20fba229c4530cc11c4e2c28189017e101a388c5430be91c3e03081168e17122c1dc470188ca085237cc54f0c011bbe030845906ce0dea375c06102311ba605f81588dbf171c09246d58902112432146c38996139235dc3830a751abe29584e48d5b0e0c2a046ab844a0b9225ec3c709791aa6112853c8d4f124423c46a387d210120a0c14117551a862ab81fa8d3b089416f41938326168234dc0671b3d0f2603483c905591a6606c8188840f092404041fb8b6a18020fbc1f7173e07ec62641f7841207dc1038b9a8d2b132c2734471809e11c2349c04b00451a4626b868d8b921682115c17d046e08aa27dc3cf09f60b9a344c0b701f91a1629e868385de1a0611181368cff19fc340878d0a56235a340c52f0a521e1233fc8e30f1614b446a446d88da08b233dc2a917c919e626484e48ce70f9c22084048cdf0bdc691466b8a5a17522efc48103a915662e285398c0e061227fc5530c0105260a4871509fe1824335870a89ff13fc35d806500c6051c0b885390cd61c2c2ac84c489ff19ac38584850a721c04032806900c613c437785df1a76075427f86ea8cdb0ca4201466b80d2019430c87008cd307542cf81fe8a731c040a4871500ca) (ReplayFast.packedGroup 6 0x115c1144d8188de08a26bfc5c31a5935de18c8345073135a609b892f04c2171415c4d5f877a218c1bc4d558aaa3456139856e978b271c5e289de9a0b13c467dc11d05e133c62f08a5c978f16d42aa8d76978b124457f4bc387d62c625e0c0d703b12cde2a38b36973f150c0fc4b9b8bc22182565c49115952e4e2c3829a96ff05cc1844b5185ee24ca5a3cd5f026d2d16248866e9683172426c85a09673125c24889fe966b0b4c3bf4b3196a202cc1764b15917a231c5a2887895df01841bc43278b120c9a574c11d15cf0bbc0bd44c189021302193c29b064e139a553c4d50356089a550c543104923c61188254835f13540d78226913f0b0440f463186521a522bcc5c70b4113063058578864f0ca405f81c885cb0474318428985120b94453889f07360c9419384c0913f0a2417289e705ca0a2416788a6898310f457342e5872e151459a84c1072e0b94144839b064a0c9c21e8381113e153c6ab8ae8913f151468a44c185120b9445189a507020e6c19384c116822bf2260c289114622941c08b92887b168c2f085c50b410b9614482e5087a13041c0889f059e34644f1489f8a8613440ff833f073513062a18aa1073110f6260843d0c160e5c2a28381173d10f614482e50982132c4d28381059e272c4ea84911a3215046ab89e30446153c66e8619104219bc4df811d07ca246421e817a89eb0b0448744c185122a9c172c289115613d41cb85450906130417288f089eb13d414488a1113e124445585ad0702228c30184f305de088c5a3817a85cb0a242a382e505022a5a575c2c1125d1d6e1f4875787ce27d227ac54316690a261448545072d0a261448aeb0bc22dfa144c4f515d6181c2d1828907022c543ad8aef0ead2c562fd839695d70a2427a8aeb0c162c54424876a962b182c167872d109305d44244af1973617fa570cae1151d2bae27a838115e22bac5778aac95b70b3c46944f589ea181c68645fb8bc233c227ac5fb09ea0e5c24184c111e30e6c261801b11e20bc22fdc3970bf62b6a411c171083113d659a84f48d0f155c2da85fe8c73079459844f5934a0e0427a86390d0d1d9614b858a8c730b3c31c8d7e8d0f26941c082cf1afe355c20e854f0aae28a4160851503ca24ca27ac4f515de231c31cc4cb0a82088c3b244f5917a22ec4628447105a355c28f852d0592153c45f87810e7e21d2172cadb05ca1eaa20ec2cd0fb5104e030837c87230b4c3c0428b80d6088c12a4289966a04ec27a8381167236042f084130c720e6c010801f0036073c073839b06320c9418585cd018626941c08b7f162a208c0cf8bc517862f045e383c300a60cc414d858905160a242028247083a1a1c1c84823909a215466e82c11086207422b882296ff2dfc1cb4b159ad2355231cc0c307020b3c4348a4d145a33ec1f48b15135e2904202860b090618e2209c381118234141f48aef08ee232c24b860b0906104c45a4d8182762b6c1cb4d7b823a05ea330c447126913d659a8d7b072e13d406185e1070219843058483097610fc5bf8b9f0d46288a5bfc4830cc9198606183811b022e7c1c08d7f1a3215cc2a7853b0b0a101421f8661025a2dfa6c0c0c30c0e35fc279822305da0474278814502e628726bfca3715de288a6bec19f0d8535ee16784f4962f16342c885108ecb1d9417644f582760e0458b839715b613cc6ab854f0ae6182c6bd822305da04dc08e82ef09e213d445d4d7b90062bbc4024b1787022c5c59a88bd07d22bbc23b88c7092e120c305841311612c5e4d2838107320c9455088bd11260fa46778aef1a32125c46388d11162171c58b4d798a9e15da6bbc4930bfd35d616787409ae7088c2a042af855e2cba6b8c3290c552e9e5d385769adf172415e4d6d832e089a6b5c06b048935a62ac8a4c963f2c7c14d4d678b9603e421b4d638b8e0d9c2194d618b9206126afc261057113d60b984f504720c226acc0f903ca172c15e4d55858225020c1c2850305354e2a787529aa30cb427983a90476109a6a6c11d05d9352628a8d4784b615da6a2c5c5030934fe221844713ed34e616487fa9a3313342ab853a9a2b181c2b94d07850a0a6a682c80b11a6225c67dc32d00de0ea267cc04300fd33de3a58b5d96ba22aa3a5c2cf0e95304e609829a96af0b3c5ab4b59858224f2576caed059e2d62626cb3d0e61304e2c4840697cb0bbc5d3c26d06112e7e6ab8b9b8a9e15ca21ec5c9087a0acc28a4b978a3e20b25c9c5571aad2a7e1678a9e97230b044844b8d844211d412b4b85859a1eca3bdc2d30ef52e063d481fe96ff28c42208a0096f70f9c2024b7982e611045b34b7587ce2dbe196840296db17843484b67892612c25b1c2c1059e24625b0c26b0ae52d76160891896b30b343f24b5785821d025aac2c112652d4e3c682c711012d4609982ec969f0a145a5c3eb0b152d1e08e847a968b124417b8d309683153c6ab4adb85ca2b6c1764b3d859a1c8a369c4910c051ac635884f70da52ce6032870309e21bc259bc5e10be92cb626381fe9633125c23b4ad98b6e125c3014acb892627b2309c48706a2184a563c2cd0ff12a5e169877c9527006c0e6496b859225024b3c2ef0c05257e1fb802292b31024201829907fd255607c8a7485cb17ec1724765823a13c23a9c5b905ee18023a7c8ab0e970b244384747859221d239fc1e50a29))) (q (q (ReplayFast.packedGroup 6 0x11e41f2858108ce17fc2a989ba9c0b34842458e050cde35a66b489f11236154c199c3331b2535a62db8db10bfe0bbc2a98d689c0b09cc2498df113e2067c2a982450d2a355c035832907020ed26f2c5c508de34b2409cdab1086154c33786051b32204a40ecd931039259e4b38d929bc3124424989f29ba72b2c6e9860305ee17fc2a989429ba716dc2dc891e9b9716dc2984dc58aa61422007c491001d090e0cf824288cf035c23382148ccb1514332408b8aae022a6ddc5991a591426265853c83a7074c2844db9868637026d9c11d1b55365e0cb812a900722f44568b75111d183e2df858a8bef0c8c1b54495865a19c221ec0bf087e10121c2c4a1086d0a261948334848f0fdc67940c1818217346d940c18bee030412388cb1a422902123c385018236cc2fb82470c0e150c01a8d970c1e22d2123c5f71a4237f444b88df07aa17dc46f880b1a2a155446c866f087a21f2060c5f7048e030445d8d21143903061c28247092a03044cd88510512365c51744958bee348444784951186181c2a180350c1e22b224ac55307aa34544014247870a125412380c11342365c6ca8a42848f37fc2fb8d21048d12561c284951b6734a406044958bee37fc69084949b2f23e46f0854305e20cd4113812f1b9535561fb85a09aa70fa422389829a83185425849838e86101247cc0df038a06223a1c0bf1a4917de14985f68c1f16dc2498af08bef17dc6ff87430c1e260c21e8b2511f235042a98753102a371447e4d41858224c247cccfb11f1260e30787430bee0e144c14d05944e24b45e2c5530ea5260e6ff82f1023a260c70e8685144e0a2442549839b2e124435383830d0e260a307c0c10c0e183c2f080c11b72122c3a185f71bfe1564178811d11f20b04342892c91f3365c3538491070619bc47c47438bee03046ff8bc5087a134467d8d051a821a9c1b3892f1aa62c9a21ec0c10b8213446ff843d05e204bc3a14bc59b6637fc1c282f1023a2f1435389971456289442683d51aa936ce6ff85590c0e0bc408e80351a833414353892f15ea27c2682c9c7168a24524e9c2730ad926761c18d18930315542b645f785e204bc08e80c11bfe17841c28d05130217dc2e2899d0d0a285c70687439b7620943a1833b07f526762e283e919d211e424b8685131226746dd874389a2209411387a906ce062c28b45f79b6e0fa42788ce908f2374c6d985f70e8526064e0898119d236541f589d30f0226d2682c9d114320fa423c8a19092e27ec528c5c30bb91e0630380348e8714d4528470784d604da1c2c0771bc215241c2465b8a9235022b7c5530b7217fa298c5530bfd0a2613983d50aa615ba060c0c10512231445d88c1059221d4157c68505a622fc3c085c903ca0ae469a82ef1be234c2144cdff01820abc4558289113623841c18d04855f0a240608dff055e10d46ff82890182125670b8de9111510d64538dfd088e0eee32d8d30855f37fc123c8a107d233ec6f240c185120b3c1dd899b143a37fc4e580c1087e11044fa8b55145a03e43428a2906ce128421a40c190a228b42d285e1055e24cc06083e507ce27d4123832f89a215e2123ca2d10a20abc5a88e04818316e414287090e0e137420184050e86162c194832f0656030451484cf1542091c517869f07aa154c2b7856b04e214c2157c7090e0e13742f08685145238341f2840306522a8451783d50aa612d4257856f0ad6058c24a80a104e20abc2984e1386ce0df21ddce131c2e37fc67d83ba9c3f172c17682611a69384e6ff8e129c3b1a144ca4e1b832e386626881f487430e842b743a98b920ea2588c54312c90ea61b38516874f0e0c1d383a9095208ec58884769c2f33ec3534e1587d211e21ddc9a1077628746748a409c27272c4ea89e71bd22612708c3e919d1383e2c084029c1b1694268868c9c1706f40fc4de189aa134c6f0477985920b4c3bc43538b6616bc48940778916152403b83529c1309c411f4e05945a1a845144bc5978a2792161c91905861f02701c2d1058a1e4a144cd9d0c1a0d1414443bb943a0fa44ea428985e237fc250812f091615242d285e105120eec03b81ff03f2167c2cb84169c030a241d94dff869237026fec491118137ee45d88af1122299c4654df7892e33ba5e0c489178137d60718d249be717ac0ff4df1892612444564de98706365a6f3c3650a29379645d889119d2232a6f0c0231bbf04bc1784ddd90a236ac4224ddb891e33ba6ecc54903fd375e1678dd585820b343d14dd3925233a447f4dd18aa6195a41fc383107d36362448d8c94ef0fc453b4dcd9a3a27d26e3c49314f137161ea8d148d0b13342ab86850d4135ee2c082ef0a7a11e41118d7a978310fc5e04dc39b560b946d84dc18912035c23281d89b7f17240f284d10a2536ee2f581849b73150c332440b8b32102c1f74db7858224a26dac49714f136ce3a988fe9b5b17142338d2c9b2b0e0c31a82231b2a04da6d4c3e503a9369e3018d99127136961f8844d03a9368e2aa85230ad536861678b58964b15245924d9d8b4a15242fd4d9985de364a6cbc4910c32208408e85850b0215043018ae784462b9a6c7c6351b16088c1778d7b1b1d36561778d8a9b2717145a34d918aa616dc3004d8f85ee24a423f891c9b1b119c5e04d8b8aa614ec2bf86008dd30bbc31c42438536090c03586e89b07) (ReplayFast.packedGroup 6 0x213a401cd2904862014450832711760fa44828671055e224419488cd09161a7a400c1dd083510d61948da8874f0cf40e443278486003c4678df5012d090e1938242855f154c47f4243848634a44fb8445088e0e9c15784351a3a22d21d3c8011a3a1ffa157c24313ee0abc69488031a3a132c2228bc11b720ca444683a709cd200e12189f7088e0abc694800f133e16b4248884304c21a1c2ff880311490cc61988d3093ef0abc12189f189220eea4cfc4451522227220dc06104390abe1578327859e090a157c327048634a415788c0864f090c69487468487025c68e841b012e12240078d29133e12444218223048604746ee8479033e0f942c2832684870ba41778ad90c0621142c18242933f370c45c441b812e003c4cf841b1b99267e4f8800f13ea124c2db8a2d0c061a1c177899f145127c6694800f108d27b6225864293d7098415f49d1835206e401149b38b92079426b83650a2d264e164879690270b243c9469f8a8a38041d9848d070211da198c2ef168d04b613582670a29025e060800f012e28dc4ee8e171445025e007869f10ae34a4467819f1482264c09d8a1d025a1b0c213848b0d0a1a541948331012e088c176811d1025267e2e48b468d3f264c007869f1c2e214234fc00f132634a434f88e1145a0b04353894f023a0ba470f82ef157d1a7e00789931a52267c342813b05e2047435388c51452067c6be869506520cc404b8223026e0bbc6d889f508b2119e1b38374812f067c2338a8119ae08fc299809700e62e0c34f499f9bd2109c0cf88c49333172c69a481389e20e044098a430a8a0eca2bcc3f709ae15e24cbc553132b14ac0c04993801e27544f389cb1b8626fc4218685044609844f185091007153c401498f9a52263616788c693170b2443cc2cf10f1262616788a2930f365c361496796b2233a483c2cf1a7123fe29481808e8f0b3c3a348fd80c20dea47dc89f101d223e56088e090ab2e4444d484796aa231241ec3e9130520761968427103a102241dc2ed106b088c28445dd82a20ed20c0c6c30ada08dc28441438302050a22dc0a50ace2dca096ca41143a215c48289a0801f003c060812d142a116c49a85c50bba04b400780c1107a27da22dc12d001e030469082c1118d04b6007812d10aa3484465819f1076267c160893908b6274424488351b4a2e6c19484c709cd20f66c9860f85de2b6222dca19058224e42e283e9065a116c201860f147d20ee007812d10aa348446585e10916199451f845b13a20f2c41ac00f025a34844658a1913f616dc24b82c11b4d116e50c819f07d20b0449c8a8719ae28e4111813705da0bbc08e8ad908f227ec166848d08b61f82401c3670a29116e22d80f919d6359a281c8131aad04b6528812c887b349421e8d2c89eb14ac361412d89ea003c69088030b8a364c1778685025a2b6441e88af1312067c6ca842713fa140c4da412d9176211c4c9888f142e067c213812d08c62702401c00f1a4213d440188fb058223fc533891c900722ec43b882b115d13d60078d21091613d46d685e10cca132c4018805108e20f43eb88169007200c41d8d8e8faf16dc5a744f59a42132c27a800f108e20d441e84970fae16dc4b344f5801e34842458de509e9223e4f58d91143513d62f0866509ea200c47d82f1023a223a47dcdb71175223e278883b9026067c5e288769057125c337480392760b0446647d7900a211c40b883d07d214e227ac4f51141183e21f8d2e8a730a14307440b8aaa3122199c48d0c05003e52880c10666003c2058acb0a7237a4501866f1c4236c229cc98b0b6e180c17782f71b262402205c9ed159616dc30182ef05ee364c495400f801e0ccc3eb8a51081612446f4866f1b86248c2ac8a0e88cf067c137823e881712443378dc311f617143378539131e20ac483400f94a234843eb80c10666102c007883b0b6e180c17782f71b262052205c88f1c0a181c47e866f081627c4415892e8817200c4c384891b1a102c2334803884e067c45684411005261e4d9882b121923f62498df113e2067c213869513660ca46c6488f911e266430382c11a8a23f2482c3831aa121363038d6085cb0b94301484b87d6376a40ec0bf032e06223ebc3331a421f5c528881c9087124409b82ed05de0474301858108f12076248884b1af6210c2db860305de0bdc40e484b892209cc6bd866f15fe212c1ea84af087e21340cf823f044624141148a08920b36ac5748db0909b08a446c484b931a2414415cd991b611f5e1998d21130e1f5c415884d07aa154c2b5851d1b06212a3ebc273132a265c46083d5033e34542b882c1150e153c295892f144a1f5c1b3873e932b09cc2a98d150ada0f5428e8457045226524c3c3331a4238744c38553118227c424982c11ad1261e68a875307aa35a42498986896b0f5425a4d7b8922132c2a986051af617fa6e5c2750a5615b2409c38104e60914035869506520ed2199ca5105e204742f0848b0cca03044098333144236ac502433390261784245866505e204746e580c1159636ac50185530666374a6e5c0c11b9538861778d931281372e5658a1f1b9627b2409c2f1023a17842458665102637847028dab0d4e11e44de83e508cd38166f08d21118627cc2db82c112ce24c2409ce05001e204c70ec00f1076372c4264e05891638142488dab0d4e)) (q (ReplayFast.packedGroup 6 0x25c0b4800f087e12143184169830234a44838d2903022a7c0078175085212341628cfb0b9a0abc70a8168858b199c2e682c50e9d199e6e88916830714b43ba4181812e34a438a88fb087e003c0a9888f0996003c2428b5d0302067c5aa83e9030621d44a844db801e102e21f865e87330d8c1be4097812e0e644f9840b001d0e6626d82cf073118c668e80d702ea285c344815489b727dc1cc8843012e136c3188ac511bd18c6318800f090a132c34f864303b2199c194852909c51a7e2658ddf0b4e003c24285e101c21a7c1f885cb03aa0ca452e84e310a3147c29488da8d3f18c45628667918622dc53388988c63003c0a9c485068634ec0ec83f302a617ac1cd83b289b70e644218ac51635054e24284c502a60e6c1da4417844627c21ccc00f073227dc205c175001e182c24284c4873327dc42180970b4e003c24285e10cce28546ef86310daa0fc42e5886101c207541788d0319e2136c0a68151082e157c0c9857b07321a7c43488e114ae294c0cf840a8d3f266c50c8995033e21446ca886a8c63199c4db8097143e199c42189f7001e121450c869f144a18c40ec4a2581ae025a50fcdb9012d286647188c51b2a226a50ac09713ee34740078485142a347c3448a1781ae045250ac175001d199e00780970c1212144fb82f1098a05343338a6a941316d450649f7812e27ce22e800e93e30e042a049eb90ca067c46e469f833e211434f885093b3067c0ce8776939305d4262499b987a311429b8c48932b20c40cf889a908737d404bc097001e20763058243890a090a04bc097001e34a440e8495059e230c2d6869f116e1754338851f0652265446d481d958a025a406c2cf10192016167880a8c8f17242894495859e22a2233c9d10255114623586468303238c5e28880812f025c0c088051392114451683e91085114604b8181100a27240078451103a125433883290d0a119c4d6481d90a2266c213819f103a23124e4c097030220144c289e713960e0c2658d570a82155c11189e3026e0d9c0964181812e20140c044f590d6067c4714181801e140c0c08a2d0ce20ca422882f107d2121408e847909e212341c08419029e0ed20c0c181001e1994007848508a2191c0a782f08303140c007818110a20fa4201832908a21a1423388648303140c27a800f090a17741f4840306521a140c08a55132b114423341818aa606022eec8c5145e0b0449985cb04e623140cf800f08a235ac2ee483d8652119a2eec00f090a17840ba857b898a17ac2f48b131a1113d66ef800f090a17842d4857b10a221ac2a9883b023a13c41c0883d0b9613d43bb8d25025605444ec89d089eb14ac27a884f032e0ca42ee8188907b1d4c40f457b939220f42e585a91bbe003c24285e1145e154c4ca857b0fb5276668183b49393003c24289c907d2100c19482f1023a13c41c083b3076a17ac0a78b5e93932d444998a2f0b7213fa281c00f0a0626bc4f449c38a8a3432281c83913ce003c2428553138622ac0cf8502938720e44f38553132a1f046ef800f090a17842d48bc51232172c2bdcd2502560bc44e881510af60cdc1da480588a6003a04bc0970e2a270c40284950d3e26424e3c5990579270e4df869f13951c56236800e812f025c38a49bd80c226ee235837e8e2b1c544dbca110d3e28b238ac00f0e2a26be2a2899f8c16343238ac00f090a1c544cf80c1135e1a7c50949af8aa636d40c08844933f27d451788358b6e154c30082ef106a04da0c0c503080613840c048338b6e16e44934715937e27a42db89cb0a63125c29846658a8a11a62618d08887b170438a4097887a025c00784690d3e26ea04bc00f087a025c234c3e90c121214234848d05e2047423c40978bc2003c2428665012e1a7c4de4097933e17042a98db51066025c4dc499f8e2a003a21ec00f087a17162e28714902b093400a47158c121c5221ec5e1001e1214332843d0b8220544978a2b12d2289240ac6851a0910f621e8aeb1a52230221ec00f0bc21214332899f087a0b0440a8931033e21d62a98502887b26bc48d887507ce10f24d7c00f0bc2121433289af0b020f9c4f982f709fd26be00785e1090a199420280bf1a4a2f14461499f801e182424285e10cca35144e489c7178a2432421c9e716de26ba402c9f516ea266a121c175013503061f483eb137d025e28e85510301003e12180c1012e003c4c78a368e03122410a469f892e267a04bc0c1001e090c04b8a4d15b637d4060800f0486025c52689d9143e354c56d40978d3e347434f80970486030469487010b96201422389c30b5a124407c860310860bbc4f54805859e27c445e4701859e2c5234fc0970486030434f82cf0e021114458469f9bea025c12180c10d3e2b2c1dd47019162124c1dd469f9a7e184e22289b6812f090c00780c1012e169c2f08ddf144612446f4899f134e281c342866f07e229243098944864f035c3804243864e090c0078aad0d3e201468e89f69407171c2d089fd89ae296a4fdc54506860eca4fbc00f0486201450e89ff07d62ce46778db91341267e1f58ad905de2416587847891ff13640ef8516900b025c34fc2cf064f1a7c12183271a3a36e46fd46138c262db4401cb4100451a7e6fa832784860c9c69488ca864f090c694880511420c9c40188bb07d224141578891119a122c34f83290ba6) (ReplayFast.packedGroup 6 0xf7631983dc802311c400480110561358617a82f711d930ce6538303186535760b98d32952f0d1454b4b6f8a860d240fc4ae580de2b9251cc3e7147104f609e8b6e9aab0d2453b4d53890211743264d1185ea1802345c1e5043d0bee5c482e681db1a3c5cc40af82ca02bc21082fb0d1634440764d51819603dc227811692eb121c1a789750c7535161188136957b152c1aa8abc9a7301fc12a4d358a4615b22b9c4bb0be615ca697c32d109d1df63be88aa9a4716942d4885111a2148c46a4d0985de0c22419c2cf10651df6196889a8587168c2d385a90efa0b0c455477d8b4e380c2d385a910e20b2c3be4d05813e02745a14cfb84b6144a67ac0a901dd2a261408a8899e30ebc1ab4ceb8186226a47dc16b11f5334616788ae9957276c28f89e0992309fc0f0821e98e717a42f78d0c98e30b3446b46ab850e1aaa0e9c5bd03a52afe1368abe8823169c2084c49844a335a622c19b0d850c96192839a987b0cc40114c378a9607044b24c2b836e152c1134c29890e0d3c0ea4c1f8cce008a5edc3f10b9603e421c4bc18922195a5dfc46103b100ee01d8080977b216c18c80068c4b0fc43124ba58daa1204224804903a92e8e2a9853c952f15240fc43a389120722187c59905710a4661083011855025620f8a96809b00b418783a3052202540264b9982c2028c7144b9183ca08625c2c48703b129f63048a7c96e714a44274b6f97462ef409f8bbe96bf1f9c5af87ed0ff214743f94b6d8fda1e340cf87768fe306640cd88d68fcf2db43f887eb0a461f9a3f8c51f0a521fc25b6c5270a5a14bc5234b5f96be293c2928a4896bf14842958a5496bb082c6fc4b5982c22f6a1e3c313078e0b9a5aac0b901f90b8614682e096a7019c0328ba496a300fc0e681c70a9607fa124cdbd0492065218fc31f06d52d3e16482cf10dd2d1e07c8118968303740c4494d813a25340264129809604a40e74b35877e0f72596c04b039d2c7658d802294d70184535463787ce18da58dc0c91a492c562ea857f09c92c4e06e846503ad0c762a181bb154e33d41138189063a012406480228d2316a434843f987f210e255fc4cb157e1392587c04b120d2be625785630bfd2bce4a582c111b90056187803900292bae1e3831305612ba604e804c95b70d242a5882487db02a41f684248bb712242ed4acb824236aa193c489064d2b161f3842295830d2419a4abf8a12065c1118250955b0ca41bc418180f606024fdc48713f518ee2a4863a835f152c0d743b7809e3572004c04f00110ed61db85f307692a5e0af88fa950300fc6954995932a003a535c36708b20df20d9c2810366088252ec1ff154e1ea252dc46114d5248e0d9812a922b24542218922947f018407c8459022d28e62028403052e0ca4596858a945712446914a2581ea0af250fc27f143315742bb4a178b3202f21a0c4d3068207fa281c50318e20c1c6134a159b422c72108c2b70422089c504c5970575223e2d6888e93ef172428b469f96721a7c50e49f58b9635524f9c27d04ad27c624984ae93831a7450849b7970a226a4dac41d1189266e0e3818b13310b8e11282e2811b089411f40878122023404349958bc219223b9c5c715e5033609780cd02b10e2e17a82e0811b098c3b98239011900ce019838a89df007427749078632008a47dc0a901d91de63bc880e90b70e6c00342478b4a216c2d28667048d23ae3f982cd11b9223e2db8a0890eb03e4430c99904ce19523abcc3719560c1464840c181821d5c4e54107825e02f408381548eeb1dd4679484385ee37ba41ec8b910670b343e7480d859e2a5a402c2f512b91f0e17a86a08ef3222411288e08eeb0334692474f844e134c26a81890e2b0334011411381ea044a2feccd3195a17f4668470b859e2cd234fc49313e9136e57c84da8ccf172c57946318c0218c42ff465f8912338401180cf0429192624286488c631d4c17a88ed092223aa2eec07b0e1515ee06a81888a630bd46f5441982ea1062281c3010606307226dc9b5092e2702217c49309221f0a205c40b06020c1c614440b98e60c0c60f43b98f820b3445541fd85ee0bd447b41f783ee083410481fd17310cc605a85a0858b16b44194181891610ba0a9c2f5155d05460a68dd516a5053e47182750f1905361678778812f025c21f800f090a053430589c8829b025c21f800f02a6025c0a781810b9605440a682c51a522012162c43f001e197c434414d812e053c0c085cb029a10fc007817508321234198414d812e10fc0a781510302172c007814d0cbe295a0a6c00f012e10fc0a781810b9605440a684850bc209cc16288e1033e335c122822300d604dc177830902e215ea162c4db012d05460a78181012e0ee40a88d29101a172c2d68b47055f0bbc27f4151887e003c1628d29055e0b3c461817502a10b1669482c48773053c0c08097001e0ee4205886b0aa6142411182fd026d102e2e5840a87730ee404b814f029a132c0c085cb087e003c20585dd0a06238c342819f14aa20f427345038b96003c1398b4705de0c240b8815182a210621dcc097029e06042e5843f001e197c28142c5855e12520c0c097087e003c0ba84a5083105a62db853082a3123467d8e14829b10fc00784851a4a0bc40a68151098a17ac234414f812e10fc007848502d2182c2a284c505e2053c26183b882d3))))) (q (q (q (ReplayFast.packedGroup 6 0x271a392cd750e4901c617a80709643069c0da802295bf0fc42ef4ad195a2306c2b28c3495a315a42b18c2295730b3c56f4aab958e238a547cc710fd91dee167877a91270b3c4494855969e215253fcab911a929e617a867493e70be46d848e18592247a46fc0cb01b6008a092c5c702490f361e68dbc8013028c004409789ba025a43ec46510f90da62e38368874f00fc6cc408f890e0e9a043c08f010d23662278bda8ca7112c32948d380c62d4a2cac5950b36157c28b89a504d6001a465c54713e5116e1e2845a86c3005c1b0409b8906026a423c747108d196e68e81328a2b011c69540e181c2033c4fe40bb8906196a02ec05d119637f428a80bb11c123067078a588f031194326428987ca167c14484028a2b1e0453f86070a2922d600785fb8a9a17ea453c4891a3d1c462d287108f03294445a40bb8b5a02ea1afc37f070e0df205dc05d11960d7c05d8781087e11141ad88e0912f181c53f47818c060c0c02e84b1119502ee46f88a70a2a23843c080bb112d145628a88de914f237c02e88cb088a145447040bb9652175405d88d88f03237c02e87171195145602e88cb178e360446c435f916a0d7c3c0851511c121f606d834b03ad145645a82c910fa381c698435f916a0d7c4698a5111c2237c46084b38b8e12be1b3845789a2339447a435f91be22d41af852914a223821afc8b511be2bfc46c835f114e017446583cb112e0f542598571060a180a1afcad111be0d7c25784570baa238222bc36708ae334c28a856704b6324a257c05d095e232a1afc05d11960d7c257c4471b0223821afc05d095e232a02ec05d08da238202ec35f11be173402e848d14f222d457082c910fa35645474a79859221f42e68ae106be237c02e848d14f2349c2aa8d40951f2bfc46c48c195562362442c33903a9212606b811a904711ac08d480b85762c8c1744789824211e202ec05d0c12238440582c9060221f41af88df101609d43c4882303ca09b469b482391be2abc46c480b80ba182447082c910fa2b841af88df10160bbc31c88d91ba22602405c46b10460c22396c3010ad9156e0db8a9688670d9c2e383f1086502ee2948b2511a5017602e80ba897317041f740bb86be237c46080bb15b22abc45a88d9097221f41648e28897317146ac8a8e81770d7c46f82ef1642171447082d31b46202c3c4405d86be237c424872d085205c402e84b91182156c45a8e27110a38ac1778b211ace02ec1744e2b86122abc2b3827511b21d4c3c48d5910f9389e17a83091a6604841708275017e21f451f87888ab711ac25d8481114e230424b8ad91c2a0bbc17a811d05d22212150c2a10ab50d7e23688e106be267a6a0c2ef101718e446c466b8692354c31e80db019633840d58de086bf151c4058545112e150c46985f30b5a0d7c4658e270cd62e5c3c488d91a820b24249887d1ab222d2713c43f088e111445388b514ee190c68e8329017e1cb403783ab095a052a1afc5f30bd601744cf85f3091a389c460866f10fa0d7c6988e2988a623821afc5cb05de0bd4442813705d2098408e82bf1c2a02dc1af88a69c4f22d424688c107d62b6417782f5120a22123f0c7e105a62902712c26704c204da711c0c302892a76139808a83a32a7416082cf12a1022e04581d09c43388452a855714ad38862a9855514a5387e2e384389c3b2c7406c8d249c2f01bc1224ba5868a0cd25cdc48703a90d7e2d385e10b960fc42248b9b174a07540c9835e9c170a1c14d4e0785de34f2702c0d50235380e1668776933703e461f899a9c03349409580d9015537ee1e1851287370e6c1da4def865a101a4afc0b512bd200e24080dd042a0fcc1fa89d103111c1e13287068d231a444014deb86c6172c1f885a706960dbc02d8d51133206440114a15816604ca03fc04100fd049622c812492cf28544b34de9803a005c0e54de18c2207d26efc3d50ad523f622c88fc99db15143058cec975f037c5d74a5d94ba2a9c30887a91c1537762f683bc9bb71604202436989ae0da42884c3f808e00fc08b4bb1804603241e84baf837e062211bcc3f17662ebc11b8bb0992f158c2b38c969437378450d4dd58b320aea6e9c38308f5374646c852311bd37361f88c28970b0d0c5c24da98b2e166430f4d898a5a1f125bac44316e923c60d688f08823178420845dd8a9a177262cc69f0bfd0f0e2cb82b8855b152c0db896482df0f0c0b782ac965f02845974c3f987e316411d8c42987f08f411c8c3e9b0b172415d40519b12014217dc18b0d25004618982fa801b099428a40098782057c20f8009001a0042004c15f083e00221e4cd851bf1058e0b183c88b43142c28785a081e703cc6898aea8563058c6d4400980120ac25aec09d16b9370e328868f03b503c668980f09b7b10840ed4db782d6369a173c31305cd36a61e18e0682f3083417381791bf1369e0338b2e8d27340c349461d82d618726d2c18b07a1366610980aa8dd711643754d9585ee0bd4477405585ee01526c9c48b07650c3618684fa9b2311641b54d8f8b4a16a40c581cc9b1b298c5244d8388820ee21dbc0a9076d35f603383b69af70f9c221840299e30b3c3c24b6980960d5a59ac04101cd1a5e02285a50b4e33c216ec39f166a14dc34b8b6905b933c618c8cf0966b0e7c59a4d6b859e1e1a6b4c0f5022d18ce506852d0f91) (q (ReplayFast.packedGroup 6 0x2eaa150c5471519076e22e848103b1057e4fa8c1e820b041416482c70f9d04163ca82d3124d03be0048213031603ba079c0090426062c079810101de0404109818b007e07b407a83d10c220412079c21301da03cc12d81ed04ce09a46f281db021604340af8be3060e2fca0afc15f1c42174c28141db842603cc0f6818b04ce048e004812282bf2f845fc830517e1048e50481059a4a2d42079c0090426062c02983bf001203cc1ba818b0426099c01f80f31b1e143c285836510b630f408a40f38316084c0048053021a3492077cd2500a503b61348d46817b237c0eb40b786060c1c5f640af824a0fdc59540ab81562514169879a81570b2416387ec8153111c3df40a7814e0b1c1698740814f1c6c164872280a700fc0e684d116a100462a68d00801302ac109818b020a004412d81ed04ce09a42bb8de516be1ea4004810b08160aea004c18b0156084c00881ed1bca09a412d857716be1ea4053803f09d6363c1338bbd0cce09841a48d77054a04141b9836f0152057400480af00a60b2c61840af95a2333405780b7062603cc07740b79986159464040af98f6159465c4009977a199c6f2857706e60dbc004847102ca140a054c0b30229028622184470f89004601f821306de004405085c9020a09ac15d40a18b92062c5328511039a025626b8e1c80230dbc01f818b04d2025458789fd15fa004204ac21301da062c091401186de062c109826901da057c1308267007e0734082837319ce387c12d84f901560044050802306160252050c105019202dc05e409584b6084c133818b007e0734130813704d215dc08280ab06e60dbc0118339012a035409884710946076c56880ef0142322c6408c15015e31ea050c305079d025612d826704d215dc130810501560dcc1b780b708e2128c0ed8ad101de02545e5856517a9025604a80a9060a02820edc1650eae32fc60b84731435004601f857706de0dcc6738e1f09f2048c01183390021057e109803f02163692008c00900a60042091c03f039a007c58e40ed86de062c13484eb0f520eb4288405388e20592008c011187230bc6138c1d185a2f7c1e2806905ce0294029861c8023048c1e2801118062fdc5ff806905ce014c0764011878a028c027815f002232d462f869b0a6e0a82008c15f009e028c0ed8ca118ba00446d341db809e0ac40ed8c628563057c02780a300ce369c1588b9917120a8c17383e11bc63312091c0a3195e30346358cbb198e058402780670782048a004cad10ad2158c0048c94875b041420580c90759102e05b8a16801315a42b18bf3001231fa082c0ab06e60dbc109818b007e04141338101083e10ac12d81ed04d236942758b270a0611c425185d30d3e102a238c4a5085110ae1e880f50f51107e1148de503d90f3e1838c24875f2ec40e642cb994a0c1412d8c88816f062c109803f1a4a07341a284ed059602dc1b9811512f6096c1308252875b084c1b981ed045205421d3c7f904e61dda1cacc89191e174c71042cb83160e9c538803f05230cec58e409597de322463d8c8f012a107c57540a197ea31bc64e8ca918b632940af80a1079e019c20f847081df2ff45f48bef17ea302402984fb00ce05841e78b89165d02de109818b007e02da055c0ef01560a4460340b7816e1ea41e84291820a12b2055c26904b602ac077829106e6084c01f8d8f031615dc165826104ce2ef41e88de509d60d243d4866701ea302c6028bf1181e2fac29b856714ae283c22189e485970a4410981ed06e608a4692815083b701a407682e68157084c01f831904c235dc0558395075e0eb4129416b878a159c1f040ef85220dcc1b7821301d203bc130825b04ce07b467382691c3e076c65b8bd1197a31f46308c9f01520f14052816b055235f20edc57709f2013c5e983c10ca210ac20f81db17120b2c5e48bcd17b22f3a165ccf511f632c463a85670452284c16587cc88572f5c2158cac8ca30f043288d650d1e300420f81da97a72f4c6658ca7199e107c47d8aeb879e370a077c29106e60dbc109803f03160a940778bd3199632dc20f8cf507a2194419d83450d1e2bac1ca8cc081df0a94148837306de084c0c5803f04b60984133826907a20cec1a287a9072a029c0778cbd18fa318464f83c5014a05ac6be40ef982203bc075841f02d632b2608c3c1009e19446b2868f1802107c5758c65190a2f646514c01809e324c6348cad17b302946db44ad84ce30ca148c29106e60dbc130825b04ce04041348bd9181e301c6008bf9095a2fc45f583c50146159c029816100ce373a5eccbd918fa0c1464f4bd997b20c14646800919252f66653800919590a46085825b04ce0a42079c41f01e529b61338a6c96b330ec1818cb094db32c45368303187529b653883bf8216349205ac0b514d90ec62068d0a82cf0ec4582416599c6290c509844113d105760ae816502be05ac608415d877e05740b38bdc877f2d645ec4163877e028c0b18dec8a77125c457439f873e14ea1edc5a707b512b660584ad180d34ae1558bf8987b00f461e4ccd999a15946444d1f85e20bfa672c7990f46111c3c949c98be617ac4e44bdb8a962f6c0d787a899a7066c2724c299852167c31d4c7188ca2e12375c0f90dd530d60908d9a98370d9c46c4bdb83fe18440e181f8970306bc5c04b5382420b82594cdd504ce) (ReplayFast.packedGroup 6 0x136e26d86568c3b34fc22184471b1115ce305846b0aba15ca307c9fd037e062402088ca812b136404a40d181ca03422bac4870a2208540ea833d11bd144624383f319c2237c1a881d88a1f136428740e18912167c07082148a1f167c26b88df04290c161828d2489f717cc2f6857486c314540e4421985020a82091c0130063018464840138b9a0d845af801300620b3c4288d2301f21164030850b0432143c1b1812286c3133c009414186ce12844aa4013806214a4009851f0b9a2d7c1b0814113c212a427d435982ea21220a0c0310a3e14a40098a0b07ce110c1b085cd08d62d7c6b88402802717341e980310a5214b43e68361059e19fc0098d1b0f7d004e294852d0b5211ac2e480130f5a17840958d2501b203244fe814105f600241bf41418b920af44fb80e981d20d640a040138a5214b43ec849700250d86018851f0a520d8451d8a0b0a221d9c22281730962123c513453b863e0de2288cd2909f70b3c428436186c200c429685290b9a0f4c3f187cd16f21efc1678d1b0cfd0d86018852d0a5213ec1b0872089f726cc0f285c9006214a40308a25043a274427d82cf0e5d13ee018852903ca01842e48a2513660874590800f00c2079410e85c9144a26cc4e882cf119a221c56688b68063173401884fb16be07860f0899889f700c4267c0f9024a0d9c2cf843b83d627da10cc0610a1e142c10c84cf00450eee0308a25043a1a4c011832306f500c61dd8031087617345af8a05059e235425483e113b5133e064870e81a30344011443b87760f4c32843bb8a460eec50085d30b9a2d7c0188523059e234425489d707b30f9c4c143bb8a5e0eec1e987c687770eec1e9852f0fa6183c3e984971b0a2c8c69382e905ea1e9a09fc13f04810f4e0f280610d16172412e825f1bf50eee1dd83d31a5217f21e9c5231a5213aa1ddc3bb06c317346948360877700c40ba81e50b9211ac030811b01a6031c4fe81a5857209ac2894031834a263c01841a5834a34a401842f383d227da0d2c5fd006234a42e6836105e6148c27581a51ab20b3c56742f38b9a0d84291803109d617240f289b300c20af410e80f51642003a14ec2cf116100c6018829d146a14bc3ee852314620bcc4c6429d8ba60a7428883ba853b00c42978523053a1c7c3ae82f306e30b3c394429d80620a743f383710256349402385a90ba614bc2f08d1b01921ee434883e513050dc62e68361859e19fa14ec29d1a4a02fc55282f085e704ac0dc89230b5217842e481e5057a0d8423389fd064627da14ec52309d618e417780610d1609b45bf40318ba61874297803109f61f743d38173155215a409ec2f5061100c601881e50b9226cc09e82cf0c8e1ca209ec031027a187210cc0610a16187a0d2c2cf110504f62e9813d034a263209ec9b303ca172449182b9057a10ec0bb825d04d61a2c10c873f10c60dc44e880b1027906960f2853b0786018412e868a80631874291852f0ba62914518870d02921d744b784eb059e05cc55489230ad2158c1e983d910b20c24112808d05e6090429e8d9f0062133c14e81a48c3b25c430e865185a61faa30ec61d0b9207944d982cf11aa191e030850b057a187e28780f5004518765258a47099a155c30e89230bf9187652586a910b917f616788d48ad70484353453b8a46173c27583a9059e220c45882f51b5d0ea60f283a88a231244510450f83ba06a410e450b83721a62188cd25062204aa27dc7610a5e1c7a275c2cf11a112ee2f981d487ef0fdc50144ad8aa6377a17cc2f9145512a6230880288eb120423a44a388922b7a23ac4490975116e2a3828104a110ae2a983ce82ab12140ba81551a9e0452210c32909d1107e244821507ea04e609c8158881b0ca40ae40fd81fa045a205c133142a37a40c443ef8b5233b21f0c3e70886260a1e8c32d14b215fc27142558a9a01ec12a43cf957e15b21e6c19718910efe167805c875b0324233439f966a008c6708395867a2e6a182c0df0e290b9e0f4864685bb02fc20242cb9b2e19e2158c2ab18950aa615482a717cd084e6958c5082db0dbc28b41638692118c1f785eb0bda19a20aec48903b104c61cf856a821b165c2cc84630c3d03ce2d38331081a1452078c69f01df0b3c04540ed84c20942045cdf10a7622ea029c48107f5013e2a48964807f05b421080f107990026077810d0426042c07980e9009e00240c5841f00a6096c0f6826704d228245a880dd01aa21d40768375063e11c4251803f10c611d40e0839d16be0b9c6678cc9187633542558162807f03bc109805303da03cc074818b0012099c5048b510192389406a813110ea04341ba831f021609a413080ed007e008c185825b083e234c0ae83050596022c71083950ba60f142b18c8318ae31e415882dc860b084c07980ef0216043420f80530316096c1338269001207b40748a0916a2037406a88750192389409880ed04c211c4469815d094629b4173cc330bfa059464b84a915f61f820aec0e902ba013c11a81c116be2d646198e2105ce31d41818c2085cf0b4c22d42cb85960c1c61c85d304120e9a165cc770606308a029c03f042603bc0c5800900a60324086802302bf0d941ba410d821a03ba045ca9d011609bc28241238b9610e44b1859d02bd03be0c5821301de07b413380f301d2048a15dc26f04ea21aa158c0990146))) (q (q (ReplayFast.packedGroup 6 0x1b6444c84050b1614f420186a1006e0b640c380ad0656205215ec1bb0a1606240648de0856f163c46d41c181760d140dec31f15dd06ae2fb8378824700fc0098dbf04d618e401f40f183c200fa042c4d1075101360de81ab004500fe009803f009a354c1a4845d097636a41bf800902020af2026c089064203c401f801309ba04ac694846b0382071443a836d0a9213b4692808505060b4c2af8123056e32cc64a8bb9060e30e4085837b17420c7c0268cc686db03c4009812b038a06c438a801f1c390c8600985c901e204ac0d881c506da17947068b1d0642115a1b6c0f10026134409581c50362172401f81ff08d61c5409380c91ad10d564d2837481e30b4c07842b789f6154c28240f1811203c437c41238206148c3dd84430f91040e3df84430f9903c6091801301e213b425789bb007d03c6091803f08d6004c26885c90b4a040c5c085d301e1040e412804b09a2040c0e3424792ca17cc2f58e1906aa1312091c01312ca17942688e190b4a1a3408187a901ea2ca2081c5c903d20eec173403f802600fc1a4861f06d902a608089c6807f1684009836d007e022415b852f0a4e278451d8103001202a4123812314150ade1b68d250026022401f836d0b42040c004824702020adc177870d0a050db6044803f06da00fc04486f9859e1c3a2d0c12b011200fc05482a50b420db437c470f8f0e148c3c545a18b42040c1b780f91a7a29d4177848d0b9e180a2d0c01303ea165c08187fd00be03d46f04103811200fc0098103087e02a41a4837e897707d40fc859f097502a638780a90a4616843ef40a981521f8a387c52f0a4e28ec22389e08d370d2430fc61f036207146708b128c3f07d40c484db89a6135406843a38a962e02081c01302060d241b0410381120e8c30f84db0206004c0e0828303ed091e0e281b10b960af407d82470bca1c52081c03f10ea16b404482a502060bbc34d45038fc636c43e641038c3e136c00981c10746022415b8d2501fe040c141850289f713ec3fa469b8d361c3629187df1b621f220e1c1c30e1e07fa37cc5ad0d36148c3ef87bb01d61f2234dc7e30f7e03ac3e6461f8256136a27dc5230fdd136e1d182a513321c721d1c3a30316004c26d833b0f5203d4390877501921c7a26dc3a303160dfc1bc84db011200fc43a8d25017e0b4c27d85230fc614145e087d889f713ec3dd44db807e004c6c8801f0036352c2a58714874704ac13382a51a7a1c721b6c52f0a4e0b3c46d403f802600fc1a484af06c311941bf403f8112004c1b080a107460ca426885c90b4a00fc1b7812714ca089c2a785e50d1a0f9426d40a199c614bc049c0a10c3d00fe009803f0b9213440d2403f80260e8c1a6833b09a217242d281e9004603d404983a306da07a400983a3069a0cec01185a509a20a941b0849f09f203d401f868d07ca29942a7832909b7100c26d43a3802612bc1bf843f074512be26881f50b9200240d243bb84d60ae21d1c01309a207d41b082a506f20d94386871c86c31724257435586da115a044c0130a86267c0444291802e0d5434d83410b4a07fc2cf859b0b2e0d82067c0cf07450846225838482130a040db874481df06dc58282568113004c2a1829114ba03d418e8875011216b42a182110aee153c07785fe8017297400b8aa70212169441285c916220794093839311ea0db400583ba85231be400985430e3607140d8870f05220cd238dc2270d321c3a38ac7a90c2207fa37cc0130a861be4351c34908ca1a8a37cc6f90e4221d43978715088a1c6a397c447088627e429387c48e4321d4152871c8e3f05dc088471d8b5a17344068aed01d61c2a38dc9cf0a4e1eda38ac9b90a4e1ed2387c69301ea1842386cb1b19e51be600984d10d51002e2f1800b0cc5044e06381128d5317242ae81eb0a25049e1b7800911e903c607a82bd0012024e0938331022d022617785cd0b5a03c4301403f8112024c01f800082132e9426985970b36167c1a28a970b4a04241bf8009144a2a02084cba5152e1a4c22c8ba509aa134c592834501ea042401186a79576010c18f83b484a733e412946a3868207fc2cf84d501791a6e0fc822706aa1842349c5970ff9091e67984d3048d1a3e2278dcc8cd3354401146678f2200ec1bf43ef8bc20fba32bc2f515b11946235838788260e1c315461d80120dea309c31f1abd0c3616788b282470a9418640498b9603e422c8a3f13320774315804912be0e12009c12300250c362d680ea857f35e4300401385a6174c00982bf0c26349468d8875017e1ee45bd830c857f004c28f852d0c26349468d8875017e1eec31b82be8c27184c275852719e1184e28f852d1ad5168622387ba8397008400d81ca89f71a8c1f089ee861b1f1c2938a00857f173428f8632812b034469240138026025415f830d09f5143e0b9871c89f711942e481eb04ba144c27d850e857f004c2ae82be8847048467442bf812a07ac2e485130b3e0afc43e80f513f90fb61a5837f007a076204ac095099e129204ac1eb01290c3617785ad0df1025618685ad0b920ae404a82ef0df102562e480950a250c360098123101a133c38586130b5a004c2b981230b9a2bb415280eb8926180c25881611b8e18dc1f3895307da108c21280eb1a260c321fdc36507f61682309c5730c3a187c29686131399187e3da84450f6d) (ReplayFast.packedGroup 6 0x204c2c780130b9a0f64082439b836204aa1b4c055042a0c5e2c780170026336210ac0130b9a07d429480ab14d607d400b815b0a52015400982c9126a247c3a1867283eb005c0fa82c9062d07d600b815b00aa29ac164801700260f84492415b8592085202ac055002607d4291830480ab056c1b48055059e19ac00989bd14d60ca416488711af621ca1b4c1f50a46004c182836903ea0b3c00985d315460b24009887710de0f545544399868a18aa0d9c3990366243a1ccc447088a242a1b4cb2500a90d56452844311650cfe1398e168643004c4a1851f12910c762238443115d07d6009801703e90c5e00989430a5a1e8215fc93b088a2492057c5c706ce23f447f8337068e008c07b80ae85432444221891e852316c42d989248233046c0588118842b004c48b85291221015600b80130b9a0744294898a802f005c02a8215025606b40df8ce1163a0ce4589427d8696011c0ec421582b6085402a8465067d0856009805501fa005c14085470afa17b402a8b8d036a069c067cce108ca0854232888511bd015600b80cf0522141c13e805505021eac132857685230a4469480ce8523056c00b8109002e0a0414887448367110c48e40ef86fa0dfc1b28356819f005c06781b30ab603ba148c197002617344c58cf7169e109c54f41b3802e033c03081b3063a09f606785d300c2005c1408013036615dc2e68cf70e8e087c338850d155903b6076821a819f004c00b80cf0bf20532117c22f026d033e00b80cf035709f415040cf819e005c0e3854f0356004c2e68dc70209071e13e85768357004c2e680ab0a5a0b243cc40cf82b6005c2fc801702b6033c02a4125837e1a62067c36719ce049407b855d0c1e2c9a02ac01300a901c62a1848915820d24148859f019e184200bc2bf002e150c03888f90e9e06c438a801f0ee901de3d4833480e301dc0098071060a2a7c3a3899d169d01de15f801700e2169454b834500ee2e942cd859709aa06ac69481c6835718ac030845903550afe00b8d29064100a622c8398802f005c305802901d7150c6864029802e0c8401484a901ba10540c44029802e26bc19080eb08d618ac2098029062e274434c835681d701c400982c9057e03aa190c0710639005e00b812300e20c8400b84fb063b004c18e434d8a8a0f2c24383430c2627ea190c01706422b041a4859f00262c4c0a64321802601c402ac5cd00a9005e00b80710026094c1828685153d0c764c5851f060b0b24167887a857f004c0a682539a4a06a650a82f080ab02ac009851f0a5a094a00bc5d30352004c038830500aa0b242a18aa714ba004c00f8017059e0afc0fd8557163a017215fc2f5063a21b202ac2bf00aa0b24554873c860b0c1400980710b5a0d3419080558b5a015415f86030c0212ac2a78ba6869b004c2d6834d0a3e365430085570ebe2aa4519434d85b20b2449f881b12260eac39e430583520c142a28a5d152e0d1400f832b8d4a0e6a182c0130b5a0c14190c51f1b2a18042ab896a860b004c03885ad00aa0afc36982c912590afe1648936835301c400982c901d70b4c12988430d421e7a038c07101d637d407580710026056c07ec0611a3a035c232832707ea03f2075c071103a03aa09fc0611c0903ae15f8071001e173c075813f002604ac0d4830506ca35242a786010a62371c6b042bf80e203ac1b3813f0b8e23fc15f854f001e173c0098630857f0da418240eb81d604fe038800f02b604fc5508b1106761dd209fc4ed027d03ae2e680130ba6173c67b896714d60b2400980eb030d04fe164832106aa1294195869d0b12174c4c1407187b601c45888aa106760d340d88b1c80e3140c09f85ad095e0f6c00982c9057e1cec03886d30e7104fe09f8503895e0f6c00982c9057e12a45358503135e365429882f511ca2dd4473413f895e0f6c09f82bf8256349417880b30aba078c6f389d0827f14142e984af002604fc18082be8a0b09fc25744fb80c20374171c46502ee046a09fc2c909f60c240b988ed1272205c1718225027d13ee18182f51ac22d9c53588e887570cb41d544af802617340538a1907b613ec28284ae89db004c27688428a0b004c2e680ab0a5a210c281c63f0ae513ee0958d25008e298412e8136895f09b425744ed8a5a3652257c0130b9a02ac2968843059214b40098b7f0f311296009878f0a5a23ba00dc01b00f90afe2d682be88af161427343db943e056a1d4c4c10daa12921b6cc3f039d0d86009874a86ab004c40c852d0edd0cfe1a1835513f50cae00989110a5a1e4a190c013128214b43cf42d98592240a044c1970111094e164879c81df151c14080ef160509461298250857b0fd467942b78a9a0f6a0fac5cd03a1072646f89ec83830484355412d825a04da0c3c2cf10e5056e009814c8247150c35140438076056a01fc33f1bb100de021804702b5004e009803f006e03c61a480ad80c20d82044c1f503f2167c26984d50be6237c0e44037859e00fc0448013024600dc05685230b1e2292056c58f115100de009803f0b1e00fc1678123006e148c07885ad054a22cc22183e701d6232433689bc806f00dc0448013007e0b3c07883290b1e35ec45b40378026022401f82cf01e20af445b8443059e017404480f1116e0f9c0918af7002600fc15b85ad054a00dc0e080eb119900de02e84cd0dae)) (q (ReplayFast.packedGroup 6 0x2704422451792e61a7442f45058aee153c0fd412d99c204b2276c69f09d9140e09982f089f70964130821e89e71b0c27489a90cf20cb44ef44ed858a180a26dc3651a06187428b44af8a3a14a43b4894b145230d44bc4433863e0dd21b0c361129d10b62e389fd0a350f6e0ea85f303e50ec62688e0d0bca07fa153c3b105560a9c5fb43b18cf6313a1b0c76b12fa2d4c51642dd8f660e0c3ed42cb8bbe130421683748073376c2ea401785ba005c164803906c1005e01c82c905ba250400b82d30f3e0034165894686c30b4c2c7879e86a716c42ea42dd80722a7a0bec5530aae252201cc03906a605f400b858f05ba33621a9c039002e17340e882dd8b5a06862a9872d09fd00e60be8417007105f60be82c90b9a0684055800d127e13342ab853d0d42088c17781371b29075e39b88e7121a04841c541a187b605f20c3c5b108cd05f64c580390b9a054400b884f011f0ca44de403980720b240c3817d011e068422383b105a61e620d0c08f0072061c0be82c9002e0b4c2ea85810b5e101405f864b164a1e72047c039030e05f4164808f002e0d4c16981d70ba905f60c382c9002e17340d0817d109e0ca416982dd087e18ac67242dd830e06840be801705ba061c00b81a1059205f4427832905a6075c3c985d5060b10fc31542dd8d8617540cb858105ba06220d0c187095200e20c3c039002e17340d0818712ce10cc67b85d506c216bc194830509a237620c3c1a10592005c2e6898b12ce054467b884f14b20ca42d785b1060a1bbc0c344ab86521bba0d0c0390592005c2e681a10d1e259c0c384358b620f4622285d4834300e416485cd12ce0f4422281a087a3262c01c82c9002e213c2ea83290b6210d40c341a18796061a01cc0390592068406f843306a71734169858f19c9075e1648793001a0d4a0d0c039002e346c2e68151105a10fc1a4862a807300e40d081d702fb0b2400b85cd015605f40068867127d075e1ed80388343346c01c417d8cc2244201cc01707a20b2425580170b9a00e439282cf12ce05445a7898b02e61fec427806f0652052c2328061017e193c0eb8b55022d00e616484ab002e173411a8725059e0b4c4b38b4f131605cc361884f00720ca42328747070613cc66e817d10e606843278659017e361c6998d5a8957005c25583d18b9a259c5a7898b07a233da255c5cd01fb03f40a8408f81ba023a254c0dd18e112962718585080d119e22185d4889f10fc6b84435889e0fc45cd44338b9a259c2238cf686ef15242358b25068a02ec680831f10c60dda18ec31d113a111445044178a86267a1acc31f06ed0af626584e3086a162a047c34f06b2023c15e89aa87c308c4598413f83b604fc0d6818887b7005c4c342a1807e0a821ecc4b7120e17721e6c4811aa90ec60dd8a968753338411888f286b318ec26d897482d711841ac40a5814a05aa173c4d905cd0c6e18d83b0807f134c01f408f87e6023a1b0c44711810c862d48690802b01a400a42bf860a2bca150c7750255060612a841703010a463058b36842b0eac030846b06ca0cdc1bd416d80c203ba006c9230b1e06cc006816d042a182c030846b1376104c1b2850b13860d5a10ac0dd075104b609f863c81bf005c416400d836600340968a6b054212a414880170baa037c221821485430a4400b85d505920afa06fc0df122d078e135851a825b04b40d9c5c903ca26cc323400d801a0eb2096c16d025a005c4de8a6b065216b42ea82c905422dcc48a416d825a005c53585ad0baa0b240d9412d9bea05b2006c365025a078c006416d895213ea09fc34b06720344050cce114b501561f980d0806f176c6e080e10b3205b200bc013002e148c29782c9027e00dc3ce858f060900de0098055064204fc2e680a1006e054402a813f0642028418bc46b062d015600b8523002601541e6830480ab0f34009814d00260c84164813f079a015453581b3055a003c00b8361153e004c16782ad0ff621cc4368953044a0ca470d8cd6879b0c8400b85230a5e04fc16480130b1e1e743cf8c370142003c3b7878f079a04aa190c13f1bfe1a8c1908054827f0b2400b852f0a4614a4009893f0f360f6c23583d9014205d409f898a87b30f6c16480170a5e004c294879b12820f64254891f00aa36e4193890112560f946fb43db8592005c00985290a4624fc49a83db014234a44c543db87c2005c00982c90a522504291893f07b6247c43c80dd18e224ac425890087c30b2400b85290026111c222891107b2247a1edc3f10796112c6b18901091a1c5a1eccd1d1a3601521b4c5531b8d0c8623280dd0be6193218bc369018e07d64e48a5c806f12140ba80d5093a00dc5928c370101005e00b80130b9a0744694801705920c5c1908d1b03e90c5e00b80130b9a0c5c0e843ab963a0074233402980c218ac0148356873311ac1cc436980c205d441140df93ca20dc39a895a806f00dc06f818882b70fac24b878881d3112c21940a180aa028425980e90a5e174c1d540e98026005c02a80a10b1e3362050c013014217340fa8529015502860508a6b06d211ac00b8a6b02b614a403080130ba603a44704369814211ac1b443ad875a34921b4c0610ba6005c009821502b603a631b8953017e0ca408b80e906f50856164892481430854259801700aa08542c780a106d214bc1d5c58f0026) (ReplayFast.packedGroup 6 0x540c3880d090209f4067818b01520ca400a819709d102a631e81db01520dfa0dacb9b015207620d3c1a7040e26f419482fd0026144441641a7802a06d40d38207075216ce24080ce8b43163c3a2420790ea081a2c7c25d1a79081e10385898b9a15fe576870b088a0d6229dc015032e2c52124c31d06b1081e103830d0026107a103c2491b72081a124c2490a7515f6169852e868f0b4c3de407980f20d1c00845738b5a142c2ea452d85de0c3a1aac11f06aa155469a8301105d047e167811e8a23004c167851906a9107e18e85d48753003400a81970026139427484c9059e14b218ec2cf0639081e0308dc108ca0c9c1a583390b3e0fd432f8b2103ba065410b83a9040e107a124c54d090e0d0c030846518e207540b180cb0b3e144459081dd042e09241de453b802a065c00985178d860efa223c06102d5107e23280d7083d0fde29d8d92864b04bc17642d197261392049c09305a20c72010c02115250bf61a189bc8117022c39942cb8d860a5415e4189868602b2098c4830686117431e81db098a0c9467e83b4823f22a422188b6803f007c1fb401587fe005408f8131001a1ec2098c3ff002a224c08fc11f001a04c400a83ff05a606243e380bf168205fe31b87b8823f04c400a83ff023e05fc1678013116210d4463411f87fe00540bf8131059e0b4c08f8784849b15543968aae826304ac1678017026200541ff805d05a61e143128d59091a1a1c275417f87fe00544c54131802e00541ff82cf0e52228c02e88bd07d2108c17e888280ff07744cc403980fe297a00ac12b002a1dec00b813100720e541678891111a22542228b968073005c07c85cb0262084400a80170ef628fc05f813100260b3c4458891088e00e2098c0150ae61dea08fc3950ca1037e167889511321554396882e81170a542724015825604c400b8013059e145c06f8015088a1c2c1ca88b3087e35c428c40158ba20b3c00982a50b9a2bb43938395119222bc36884c90a3219e445d808b02b60fac23b84790b16047c0bf824d002904c6095857d090216b400b80130b9a20b421f857f15c2132c42786c3057a04c4194829505962ac22bfc017072a005c2be865100260e7a2bec017002615cc2be42fd85fa34f22bec5cd101a34bc5704573802e0e542ae8016873f0e7c251455d90ea19422adc06f0f49106e16782c910e50fce194851883e313240f88678872b079420d416387e60e52086c10d02c50fee1b383fa806f119401b421187e208421cfcdeb11b10106020839e8a631dec4db440d887e1032297c7cb0c6e1ef2098c553026114b644a832d1149060e2968529030514b63b8852f10b9149e5c8825f1b7d103e194840e8a470c342ea451b859e2292076c28101d90ffe28d83ff01bd147e70785d4861b16c42d7830c8a3704ac06f8517051a13b228bc875002d0a36030828c8a170b4c04944ed901a110c385440f901a254c38541078912197c6708023081e041a05ec46501790ffe21f83fe838f1c1c0e344c3930a01bc41c43a7838a085215dc2bb074d12be2578525136201bc43544af935a01bc432440b8e461ecc03787768813032406c8022875b003420582ec870f25b44ae844112c10d363fb852b14ad07b6163894a827f1ebc4bf852b12e504b600681ed0255025609f812d004202520d9c1b31341025609581ad01290ac65088a410882279a10ac1b100ed06ee04987e50f9e11043e040778c2201da0d9c441132100a62928768801b00340d980288273275419689a0808b011409c400d881234a41298d29005207841a681bb124600341588d25017e26bc1c384af042a0bd42028b7b0b12146a1a6c923069a06ee1d6800d0256065c0dd8e210986223c688434d869a0ac2261c97912e62a1c4bf44bb937e272c56589d4895f25744b0867312d908564028214856334a415844099bca00a2158c253075a0ac21ffc34909750ac60148de5001a346c095819703760ac46c686510d3e223c343860305ea25f21fecacd14210ac61bd82b0879f28344f1844114790dee27386950992294a006c00d06f60eb60f0802886f70dec1c3c43f070d0c1e2ea85810b5e0c1a1d5c2fd05d103ee07d886086f70d6401443618aaa274a1acc01310590c1e202874d138a255c6ae89ce85b30d641d94045808a0202158ca4d134e29244ce8a2284f71dac54c8a40843709ec10d412d81ca04b210ac9e70d42278a040c081027102de05b83070561075e5ee82ab183106e64f3855713c505b628e83ce80db10241ff8402805334a401483ad003e140a014c923037211b42c781d703720bfc2d4802919da15140038017098607f4431806c8053142c0dc8d1b02da11ac014865083af06e416c81d70372142c10a41d78b1e06e4236816d03ae36541b08973149e054c5244361859224fc557894285b311b400b8e2103fa07ec28b41d782da06e468d846d0256065c0eb84af13460b6419684e709921d9c4bb8a27186a252216cccab13d1075e27484e50cf215fc2c38a630baa075c1fe832d06c21ccc16c8a6286c316b453185bd121105b61b08d1b0a1605b21b0c46b037306e41afc0611b0211bc528835e851b088412d821c837304ac0cb81bb0372018400b81fd051a0d84276869508b20ca41bd83630755145e00b8e210ea6252a146c973128a2934146851683af0b240eb451b92c2)))) (q (q (q (ReplayFast.packedGroup 6 0x4f60008de5006e06f43c6880f033604f20eccacd0f5d06f601b80011bca27643618ae0827b1b0c02e40db93c6030c3b440518502014409e8001006e37940a788e3119e06f42b881d907aa065c44d80db04aa07741308998837b053c47188cf0ae20f546dc889a827b000401b8de500a2053c46782810e6204f444481bd115605cc6f28037036622e46848d3c837b379401b80010562238a09ecde5006e0144467873102e600040a7813c80a337940008051050200dc10782cd0f82006c194832d096e1eca028cde5000200dc563820f037a2bb459e805105322a6408e82ed15c2088c6e241bd8002379401b8b3d037a2b1a107c0011bca2bb401b8ac70502083c158c5e115da183415b8531095a2b82107c2cd1bca000401b87af049a2b343f98c1b106506f6107819d0d5e0b442c280c313aa25740de89ca841f1f943e087db0ad61eba028c2d107720b340618722806709c47048571048a00cc1f1862f00a2083a140cde5006e137400080190492238c3c6880f04e209fe0cd8283188509266f2803709ba00040f8c01913b20a0c15d8c4283b3076427440db9156036c0ecc329096e1df20dec4910f1106ce220865c832b0cb400d41398a5616d42aa81f081b7100c2c284e2816b0484462408b824219d2036c3e9092216d43698e1505b61cca000c00107a6157200dc4e905321292000c001001a006c2e580f900fe28fc22c80810b1e1d1405a83848037022c2ac8001006e006c14081a70e8a065c0ca806d01b60ca40d9813881b70f7c51e406d80da0ca419680db03672a242f681bd005d01b61408745032e01b41ef83ce832b26fc4ea85b7092606e42ff401b81161564000800d006e065400d88cf13fe215c0cf85b713fe00344678a410562132c194830503cd006e01b8001011600342ac81950366006c0ec81dd0cba22e200dc0610ab20ca419682490a8a0fdc577831f076a006c1b54249806e036a0ecc00d049213240ec84e68367022c030827f0d15036e0d980da85631a54158806c832b00dc4df88ab13aa20e424985b7033e180c177880506021a0411f408b9bca0654194862d00020f4c006803705c60cdc19388cf147a27fc28e83e70b761324045432785c60c9c01b830e866f00dc4ea89bf178e278a0ecc19f05320762193c51d04990c3e50682fb879e1972171c0371486284c13ec1650cb9079e1f3876516f506566f2800d0002079c1e98875032909264f583cf00d9079e000800d10ea00dc4f48165006e25644714195960e00dc1e7819483bb233c54888aa832b0774583819483bb238c4ac89e883b319cc422419593c6256446e40db8cba2642000c00103b2036c03085b303ba087c000803703b2036c2d981dd07a6171412e830f0786096431e81950652065c1bd41d988c212040ec8a5b00c20d2c05081dd03cd01e624383b2800336b401b807904920004030846504fa119440088df067218aa13ec19706fe0ca41bd40018196036c03084650b92306c1ca89b313fa127c34f800101e60dfa124c06105c5085e46788b9159a222203cc217064e0fd42ce859901ae1224232806100f2079e0f3830e842f0c9c10b8ce10696370210bc1dd11e6098c187420787fa25f20edc3670859073e0f28d6e8253067c16840df808e073a069c999012b0034700408181f2172c51f8459018e034c011895f06c610e201bc875006e0204006801305a60d6409581970d860d1c22187ca810300dc2548080806f025401b8013030d02561e986510129026e167851b0ffe0d8424a4095802600dc18e83d30a4500de01b80950102004c2e680df0e1616c42328c7106860dfc431810b0baa1114576809b0bd6340206fc0810026119403085751a760774187825d040e085a04acdb90103004c04080951a52003400a8197162a1b0c274857d08020d1a04ac0370102025400984dd030e037c00a81291379037e0098081030e025426e80df103a20b4167835481bf26cc1ca8b69137902560098249001a34a4285853a8103346c040848108c200dc26e8043002a006413e85b3031e02543548650812b020426e803700860054009809503b602fc00a819701be13942c384c905362024395833f11b5010e240817501ae010c0b541db802a065c21081da8103346c0404207832e145a04ac3d30031020601b8095032e020204ac037012a02020f3c25d043d0256009803709ba0064030846508420dfa040c01501ae12246e0832706960fd40078080806f081c01b812b1a4a011c2d4801301920c4443a80950153120c23583370152079a04ac013006e34940958311019202541038197008e16a423584f3015317244fe836509b602a44fb42e788d60dd204ac207012a00da159c5c909b5081e01b800d1a4a037400988750ae502a6004805a80f3169c17d81d8806f02a426783a9040e02a4009846b006e120c03c80cf030f13b441640cf8686033c1bf81e9036900de1d4846b040e1c2c054801309ba061c4068481004200540ba8dc101ae05ac08a834b02aa028401b82b31a8900862e4802104fa0ebc17381e907750ea62c482078152069e2e481e5144a26cc5908394815321d40d3870b0152062c0098187101a0fcc6e041a78ca2081a0c5c2cf05a61e1a054c1a7040e11ac0c58483015213b420781e7886600ba054c07908d60d0c2d981e70151062e235870b0026) (ReplayFast.packedGroup 6 0x28406980370d0a2842069cdc7036606e205ccde50002281c2db849301721ba430140b9800237945248a07092616dc2ff8557149901b6024806c810302040bb40a98b9226cc0f2852709a236fc026c1cf057201342ca80b9056901b603680a91bca034c5098a0d0b6a155462c40d380da03c46f2865d079e033e5e3827c815317241ca89b303ca2894026406d9bca00045278a070002124c2db8bc70c061ba4524406b859e2ac202fc4cd0a7900de50689610f862842019ce03101d00be2d885af13f100864ff85b70d3e316457f854f1b7e28f200cc5250031006e0198402803309c44c0400190ea006400d80010622135c1b2843a8003006c00c800100be13740e580951c3a063c2e481a48037006c01081ab1bca00dc00c80010036017c0108d2501ba03240df8311032e16a426e8b5f015213745af802e8043017c00c8d2900363794000803709ba072c03580d901ba00846a184dd0cca0d5c1b582e6805f13a427284c914c500865af82bb0506014200dc875003200bc09581971a4a02fc6f285a9000200dc00d85c91a520c4406e84d7019e01b424f869f0d86083410480210bc22cc4191825913ee00245ce40218996030427383290042101421f815e803700646928de5000200dc00d80dd029e033a050c30f147901b64f38a1103662902017c01909ba034c00c813d0b52000426e813f0b92017c0cb8de90396056c01785e101423492017cde5006e000403680e1005e0234104814482b7346c00c413f9bca00dc00c813d0002137402f81cb1a3604fc70e818d019e04dc29082ef0c6636c451e414f8a4218cc17d8a3c828b1f940ec87ce827f033c290802f0c662b3451e413d8032137406984dd0002017c0e581971bca00dc00c8d290d8601b46928e1d017e345c08e827a80db379401b800100d9038642b8845159a209a067c7e5037619743e7401b803204ac0cb8d251bca00dc06e80bf003501462af80508143342c28a406d840e1f82035cd250031017e095801880a3388464d402f92da0e1c32e896080431d4425d895c803713942c284c913c60f3c202401980423794000803709ba006c3c6802f103a19fc471813911ba0064028818100b90146235816b01ae3704070805f06de0bcc05040198f1a20740a784dd0cfe006413f880e805f379401b801b0e620004010802f0f1a01440d5880e80a3066c1378e17135e226a017cde5006e006c39880010f1a238c09c88dd099e22e446283eb15b2056c24b82ef120a222200dc0211bca000401b84dd003620740178b5f099e20cc067806b00da0ee429883e700a2109c1a640cf89ba006440e828313b20aec5638c410ac636d420e402f9bca000401b8021003600bc03583b900da0654298406d8a9a01ec234406b82ea36e468e88a70a6220cc08e841d15c2125c6e9402f9bca000401b8021103a13740f8401b804201b40d5801b004201b401b80011bca2cf426e8b5f099e20cc01783b901860f9c2038def0652138429880111c1601ac09f85d7023a0eaa017c0011bca008400d84dd16be133c419803700da00bc298841d092e0fac677834c8037008403680370002379459e80cf07720654298854d0036267c563401b81863794000803700360b44194819d1a0201ac126814b0fe605c418184cf085220cc2468d26819f0084240846b000237941cf88330b6e0b2c570402f890211ac1a183cb1a7600bc20e883307ca0e0458c406d806e00046f28b3d0042137400c89d91c0601b423589af0cce14c40378e1704da0c042bb826b175901b601b80011bca380c4ec84dd00322cf40108ac705060aec70b8531090611ac620824916be14ac2b1806d077208fc11180cf099e1f3a067c0c30b6e180417a8303028a35343d7406d87da033a028c19d05321f046f787b280433794036803700a200043c6852111ba050445c88cf040200046f2803700a201b43c682050a4223740a084dd027a2b8445c88cf092612246dc8dc108ca00842988393118a127c1c18c46827b00dc6f2805100da00043c6852111ba050410b88b9119e124c2db85c90c060bbc405406d90ea00046f28aed10660a040008de515da04f401b820f1a3a0b343e087af02821fcc036841c827b37940008037167a06f416680011bca2bb401b80f90caa0bbc26e8051027a05cc184826d028214143f941bd837a00046f28aed04aa20ca0dec2cd0002379401b8b3d0f5e29e4090841c827b05045af40519bca01440008aed006e04f443a88b915c206f4100c1b3115506f606b84cb0cba1034271418189961b0c4278197065206043be413d8002379401b80510f1a2bb43988173037a080469e82ef0279080657688b90b6e124c30182ef05d236cc46241bd80023794576803700a21cc40b9878d11120bd409ecae10d8608041844051827a00046f28aed006e014457081bd050220cc69e82ef083a1244301858110420e041c185dd0a610a066f2800104ab00dc6d882ef05d204746d5841c837b00046f28ae1099600dc0de88331a3a0ee400d81950d860ca42988197030106f601b8de5000206f4576420f800237945768037106606f616681d880a300046f28051027a151c5768037167a06f457086c3032e0a6454c8b0d02e6047403582e917ca095a0dec0011bca2bb401b8b3d00a204f42a38ae10d86065c0ce8299052a1ebc586828b15ad)) (q (ReplayFast.packedGroup 6 0x340008de50062006c69280bf006e00bc1698a070182288c24b806b07de269c6778a4c80d72b5456c40598256002a01bc001006e0b4c50389dd036628da01bc7c70fba06cc3dc40339a4a002a018c00b1bca00340008d25017e037401782d3001600345af800114920934527402f8f8e05fc3f6401b9a36002e43a801b005e17140058531006e006c01785c50066299c570400b803600bc2e2800100b2002c1a2803080b32ae454740318a96070c0fc402f90ea006c01780310ab2048c0358059006e002c5ed80f50d260cd41948952806f1c2c41e4031801600bc0d7800b005e152c2d2801b006217242688de515b62c944b2882515da00dc29881410746049c1ea806b01ea043c198811102e212d202cc80d077100ce01989b4806321d400d8de500620164035caed0126360c41e405980363794018805906b22bb4067883c806300bc005854b00620d241a080bc80b3062c475403780d62aaa018c59f157a3382017c01b00022ae46f2801b00022a3a00dc1e1001600c410c80370016006c0db83fe803700dc00080310ab200bc0098435003500de018800b043200dc0188109001500de00581a7006215640008a37140e01640d9803680b300042ac8a49031201364d38a23133a2932018c00b0062152c15681b71bca29741ff8c2b01ea2824177888f007b38843004031801600c40d38650806f26244ee40318002379400581a700620004017801b178e29fa018c4eb149100be14e8a068037263451b400b8002002c00d8031005e2ae2018c1e10037002c018801b0e16004c0c3800115720ffc23584810f020d246e480330bbe14b456c4033859e0e42018c031003611ac0308037006605d408981f48067002c00d8037009a00cc009866b08d60c342e685d5023e199c030809b0886157c27d83bf0aa615b46368bbb047220a402c899d108100de019801b0016004c000829d0b6200dc2238467131100de0058001112600540cb800100160dc4403833f0bf900ce00d800b002600041cc829d137a0ca41a189890886147a005c033006e002c00d807f08a6115407c899b02ea34745a389b5022a0ee401e83e9017e031c20383291bc101fe019800b0036171441e808300860ee41f389b5092e01fc23b4083803600dc2358b2501760d142194081890a035c1a78bbe80ff2b8429882dd07060b34462403380fe133c00d8037082e01fc2e4800b003600dc2e28c4d00660aec04180810a62091c0cb8e168107002c00d85c500660aec1418c4d02e20204298808300de385c0a582990f1a08145d9408180360ddc01b407f90ea002c00d80370b8a0204305803300fe0212040c01b010211c2042c2bb0506223c62683770a6201bc23584290cce123430a8ba8810300dc00d800b0b8a03ac03fc2bb15560ddc0198171189a14c40378e1702960a643c688dd040a0932024c86b0eda385c4d840378036002c00085c5151d002e0f0800a8043295451789b1133a295a005c021006e150c0058651003500de01085a5015207bc152803705aa19f400d80210b8a238c46e88b90b76203c36d86dd0aaa0e6444d86010bfe34541eb816e806f012400d80210b8a11ac0308037142616dc03f848502ea046452e85eb097e3884322407f93d2284c1f38ab300fd00de00d80210b8a0124030846b062e00dc06d8a0d0102278a01bc46b010a26fc3aa875b006d02162db8399010a0f9c2358555006e36d43ac408590721d444c284c304e6155470b860105320c0c0a5408187ce01fe203832906fd01b61818ae480930084335801a804307840104037818635c420340218002006c2368031149e0f4c5038a490b7615542ff84971445006e010801b1bca000455c857f005f11644cd83fe803721d40108de500022bb40198a8f0036048c1dc802f0a6200dc62680490f1a22e40ee895304de0ca45cf819715c2003c04688888093150c419844112a628e414483290b760ec416687f2806f0004547812307722bb403780370f1a22e40ee895304de0ca41228197173d00de5648832805f16945928345152e2e9401f84ef0b3e166c2cb861115021a9a00dcde500422aac57680370772006c298804907aa20cc22089f08037000454782a5164a0ee4576802f003601260d988b8806f379401080330576000454783491bfe00dc62685310112385a01bc465069215246148c71090e2c946e481b505b1006e447801b14aa27a4509816503ce124c6e385011589006e00d88450032283200dc88f09262f1c43289e3079e06641f38b7b01862be400d402f8ff21f3c5e387f2804300040108037005e0124050898c8093008401b8001131a03c418e8cd100260d4a017c049004201b401b80f1009a004c18e802f0ba901b601b80210002263201bc03700fe150c553808100d901fe01085ad00da00dc009804d14b2026c6aa85f301f62972036c021006e16b400980f1083d01362d285c9136607942688dbf009a0ffa01bc02110ea00042d68013059e0f4445840219bca000401b8a370042150c55380811bca000401b8a370042150c52e89ff01ea073c51e8a410aae36d450e40219bca00dc0008a37148600840428a3d148216d41578d3c804300dc6f28001146e00845214037806e01b403f80a18a862a9c040c0810dd501fe01b807f01f211641b685a0806f01b46f280b90a86297407880f5039e) (ReplayFast.packedGroup 6 0xd60268035009a0b0436e800d01b21b12026c46d0002348404480011a42186c02640898dc20b04367404d8dc600f6160810a8073001c05e403580021b9a011c00d027500860d98086803b02240a088d6802b02d44444007800e02b41f8800714ee17b4589803500b5001e011801d01962d046a283cb1a3a112c011801506920ca400083f1007200f436f80070b86026c0ae805b160e0184010854701d9001e22583f1007a1b7c68e83cb0196008c00a887d000e169c21b8193091a34e42f585470466026c57f8020807b347422583cb0196008c1f8887d000e169c01e8193032234e42f585f313da0404119821d00b500f62e184310826016a01cc03d0daa34741e5802301fe00e42f580ea807b1b5468e844b01960f2c011801506920ca400383f10b4e1b7c01e8439007206441b785eb0a8e08cc10d8b5f009900f61e58015000216ac2e181fd00b6086401e40cb867207240118d1d0be6059c52f4023803a08bc003833907e221f422585a70196343c01188df01ee056c08b40cb9a3a057c07b80cb026a285a0afc5c306720fc443e8023164206b402d415d928a28dc51182f912e5007668e83cb02ba007419c834907e221f468e83cb02be27b42f9816114ea03dc5908d25039a063412e825082c31b54250415f889635fc19c80cb01ba2c8402d401d86de0ce4000815f003a196c68f415f87e221f4334415d84ba2c14131824e800f0f2c00085e10bce29dc1c9800682b70dbc1b983f882a313242908cd2829f0034082414d8a52026a026c09b0a32013208fc4910c09046600087a102321fe408f87e314a22bd43e6414b80021c9206cc2cd01b10276101809c80a301444b2410580020412053c001014d05160008da082830004561413f89b20bca09ec0011bad04ee06788e28263000416141278002211a05bc303016d048e2518210823f11b43fc811980023362089c22319ad044617b8936821f133435d410b8216233c6c0810f119a2324000896910ed043e0858897119d042e2e681038002259a07dc0fb00021e64160878281f7000416382cd10ed03e60638293001a03643fc4053868604c46a18052805b018402d4027804e00b45db40f59c16000447b401b8036207a078c53700b903be261806f19d503ae240844909890236046888081cf134c0f940e18002215206cc2c7003d00c62d2832e8037006c4a240298b4616a402d401f8002220400f8945005200044408d2904a500a600085f9103e23dc692812b01b203240d8803100ee254200fc001110216a43d186e701c2207c01488f70bc204ac68d8311024a065c48c894f0996109c27289090a4214ac04d8951003e0fbc49380a3127900a6000802912a2000413a852b0ada154c4a74029800200a448480e700020cb40698205084e253a014c2d700020bfc0fe8d290e8216a468d891901d624f40148cec81d700042b5893281c300043d180e1041203ac694874081d7000400d823509ba04ec11f8223129e08941d688f681c3000407087a281cf346c48c40e1800231144a740db889a35fa051c5b709260f9c2208b6716f627c42ff860302c2028c1e283b70849034e27484e3032e1c4a067c5cd018d01f603e83bc818f00040e8409d813a08ac015835c81831e1c160879c817b000448782c1058e228400687b68177097c67d409999e6039a039c09907ba01ca05ccab7156a17d2055c2650a2500ce17a803281530e0c6c540a18b021b4a04dc001057e026c00687f2813700040f64095800202aa049c7eb0fba1f1c1b487e88123000467b408d8e82030c48c40898002262a043c00108362b8c45c40858552084a041c29f0a6501fe5b6807f0fe22764407407f8fda1fc442f406b8002053202dc00102a101663bf82c10f29015617a87ae80a717ac6ee4051824e2092022c4890e0205741fa80448093000400b403780020afa019c5531b1618142398a788063253c0198031121100ce4a782250aa614f428484cd128a2c944a54031844a18d41c18932805f15440b640298d9624cc0908adc8037067c0cd8881001a1e8a003c2ff000d004e0cf83de801735b411f400988ba2e12000c875003600040048aa10016178c5de825d0cc5002e00d8009001600045508e0d06363492004c01b0002172400485e50bc600a45b082b88013002c006801b000221342d4803301b2032406e89fd064200dc235812b19da0acc077805302161142000c0330016003400085f90506006c2e48d29005e178c0c2812b0062002404882bb0026016a018c5c91ade0ae40808d43010d00be01980010036172400585a90736102468183231c3223d400485c909a216a40f48e0d0662015418d83fb06f1000600580330192006c06c89fd0b920004188802905720d940f1402983d6006a000c00b0066037405f801b001a00041418031005e01240148d6e8093025400540319b02006e0058d29001600c40198059038a012400d4029820207da00dc00b006600a400d800d0b5a004c05f85d505a6040c0d0852e8053002c0188059038a00cc014804981920852014c00b006217e402c806b0c82065c6f2800d05060aec2af8e2100a22ed4024840b095e00a2035c033001600c405f85f9001a006c035801306ee142c0d4830680d700c4019800b00b207146f285f9001a03241bb821505060aec2af8e21093e1a7c64c40318016))) (q (q (ReplayFast.packedGroup 6 0x1f3a067c049101d032e0248776818b012439840bb80921e3205cc0490f45029602487f6813f01243aa409d80921d0204bc0490f81025602489e880fb012437a4079812e367400e4065809221ac2a98868807f00fc09d4061867a01e2011c023023100f64a8894f107e242201bc46b0526018409e803d090a019406381750832123457f803714d601f2041c001113d018601e801d08d60a4c01dc06102ea127408d80970075018600280d7012202fc1f48def012e038201ec293000204f4121860b03fa031c235803d0122055405f8061000a2abc58084ab006d0186000846b027a05d4030407d800201860308a6e803b0254006801c80f30d440834075829e021a001c0030af101ce001877280cb000c148405780060312029c0031169010600185fa8057000c67640178006280a00ac003132900460018648801300242318dbb10a500260048db9002200140008343090e0f2c2328c7101ba075405f83e5002a15242a68049002e0104015805305360a1407a40538036067c26f8539108900ae16881290056006c2df88448083042c3988889159622e2015c2d10252006c43482850579005e52688d70ec625cc0e0885e802b01240088c7101ba36e40008015090e0d0c23281d518e20374004807907020f9400283cb020611dc2478064802b1cc44448881002a366a004c00901ba0bf402d40119b720d0c00b845d001200ac31e81630a9a00441f083f500a6010200bc001002e0f2c34f8001058a00141a1848708ca07541f282e508f1014e072848701a20f8403e404b80c6210a01fc55300b900f606b8154800b00f4002846d024d00f601f8897000a012c01e803f000a014c461800514a236044568bc7117d014e160804b807e0004494892f12620da4528891a807f0014093402981860a6c0cb828c804f0cb422b8dee800b00140008027087a003401485b900c61f4417b860314a210ba013c005112e018c000800d02321e5c4b487d4800b00340138004805b2a5c1a2803f065500ae02980088053018c3cb4027800200340318992800b018c3ed40038006168c2d4802c800731cc01480bb043e000400185a304d2099c71280170195000e0258a7b017634140018235005201d40258b87004e2e542868b7106f207bc27c8df90c42188c1c48b83078e0bac5be830b000a1a5c02b8a9a804f07bc2b38279079219da001c02903be07bc03a804b0be216942f485a30b4e17bc2d48083000614345c38b95078a159c0158b0b165a2a1406f802716ca2a6c1de80b9129a0e9403980cf01dd00ae01585a30b52159c09d85a50b4e2534069819f0c52293c4ed82a30b5a296405240038176020c682802903be07bc03a804b09f216942d48b8716e22c5c1bc83c10a9e2cb40018b0b0056034c310862307120a3c1e38b7d0d2e09845998237013a355c0d14083809629ea03fc0cf09e901d602580bb1691012e07580bb00962d0c2b18b4d0a1a02ec0258a6916860df421f837906522cec1e0809f09f2018c0bc8df90616001418983150c462cfc5c186971516015c201813080af02ec2d285a70b52077c1108b2d16d208d41ce8074809713e405d85a50b4e16a40788d05010615942b48b8b0a1a2dac1bc804b03be0884596823516ba1884311838917060f1c5bb83190d2e2da402b8a94809701fc0258d8e80ff082c05d8d050b4a168c2f785a9161200ac25e8b770d2e2a5412b823d030601fa041c0f109f2082c2d48b5d019e020c31340f194e615a407540ed8a3a0532069c20315d102f60248e208177163405d825d04b602f205dcc730b2216342d1825d04be096c12c80bb01a503ae2d185a9018d036602481fc81a70ae409b80cb83fa38845ad40bd8572005a05ac2f5092211dc369811f0b0603c416f40ad8bf20222051c973033e222204cc54b1a1a181c044c10900b501ae044800d00d622ca044c0630f9101ae00082c1124101a61a088df09aa07fc079822680cf00340484035806a028a032c293010d018e16382cd03de018c169801e80c701940318d1b00022944237846d06b624ec48b81b312490196031800100ca019c6c08903027214942aa890113a617e4408406780ce11bc034406780023604033806b049a24fa035c0010ac2360409c8dcb02fa251a034c3451bb2165c69640658002018c0328d1b1b02019c034824d127e0cb406940698002093448940678a56149449f406580c60434237812b19fe34b40e285eb0b2e349469481ff01920cec04c4063859a000403188811b0211bc43d835b10fe1554528846d10e6371c085406383de01aa026c241074214fa01ac001009a00d416782d30d9a003435f404d859200d60348035009a0004364404d806a01a402686c7001a0b1c35e404d80d200d400082c10d9100d603180670bb202d4032800d006a1ac400082c1009a225c3724065815a02240328173016a1b02032c0ad00ca018c0a3408980c6019c137824080d3022405a80cb017a019437e806908fe001c37b40cb8c2e1bf205ac04d0c1201940348067019618d454180b50292105c25c870508be13c437940cb80ca01a438184f108fe11ec37886fb091a11d205ac06500d2019c27e8a830dfe052427885c114fa1bb2056c089006a1ae40268609006a1adc032806909e211fc35982330d69022601a84f70c361ada026c06500d2019c384847d0e31) (ReplayFast.packedGroup 6 0x2c44268807319e5005e01f848d0159004e34a8048800f112c00b80070692194c5608b6f1b5213540238123016201da003c00701d2058400383f108961b7c0808e12800f001c00981971681004e00380db003a026c26483f109ce0ca4589400780d2036c04d80db000e12343438048800f005c00080db001a16d402084c11b42001c2f985ed000a1244578400781b6001c00e8a770652004c0414041816a0ccc01f4017800e036c02084a3079a0ca400e809d0136005c00680a28083010404eca6b002f005c06e806981b6016a020c0db000e000404d804100d22d7c2da801d0992139400d8005013a06142aa8151020d02760e985ff09220422034c04101b6026c00b80bf0896001c004800107e21a6c1a48d550be601a4038819707b6039c26a88de80ff03ac0cc80b880e30a6c0318285017101a6038813b0176033c29282710ae1010600b844b008235545c785f31b5201a2020c00d01b6001c00e809b002e02fc00480010082027403f813b1a0e039204ec09b003a03b40a085551bbd005e06d80070896194c327801d0652027400680170136028e26484e7160e01fa04ec44b01b6193c1948653002e007404d8b5f0a31005e22586430bce193c1a583f10dbe03dc00b405f8136017c02440818526031a03ec0a90009019e06786030b06028c0244053813a03c4046806f1619014602885f300160014033800101b2014a038c07d0215019e694848b01c1014e301858100850146242800509220144006816480a312140578004808733bc0244019801a05f2005c03b000a010c030801500020124029806700e2154c5e2800b04460c94028809b0032297405c405189a2171c0ff83290ce210fc0288e1280e3039416382c10045014e02980e510560552029c16900a5005601c801480bf02f402f4043882200ec01c80710c1a010c208803b00e2020430640af8922040a01dc03b00ad025603180b880fb062409d403b80fa34a400e803908aa00ea03ec0011a52001403e8037016901f656c808680cf00e4033800d02dd01e62f5803900f1019e01c806301950186033811680af00e4007404181e603fc085819f150d00f60a387d7026900e6024803d0072010413182ef000a04742f080570002097413582670f560e5c030807d000e0b1427f407d846a0b5c05085530706374c2788c8718ce315424d849900fa09dc0a14061807a00e40208263000209743d582670bc2015c13582ef025e0014072813100c20e0c1608d190022026c5d781da80c32b640aa4041812a04dc01c80050bc2015c087801d0446012426580410462153403d80611a01025609b8223021e00742f0803900ae00f400280950092047467484cb0a8214241c085dd015d025602483e91b8a0252050c0af0ea6051a029cbc5029d00f601c81750079010629e86ad015d00f601c848502ae043c01c82ed049604ac01b8010807300140e3810f003a0124265813d007a00e409883831ae60bb201ec0390092154c087883b003900e601e81c70c1a0104094811d007100f60e3810f003a000406680110092132c01e860d00a500f60248491007a16e4142856f0b1602841f48155000e0252066c001038e03345a2803c807301241c186191786384401c814c827b014c0e3860c821f17e40e3804900220014283813d018e0384156809b0aa2043a066c54d091601ec5d780cd11e20f620a0c13102822a1a0c2c55502310346068899702a9013e0cb804f003501be075806f028d009e013801c8117027404580ee815f154c09840a3803a132c273869d01450226044879d129214ac49f40898112149429089428113046428e879a807f00fc0578185011102be057817108510226184800104da047c6bc8752807f00fc04440af800a02bc0854185800202d617b811e815f1244056c66f030902862db8b4a805f225c056402b801a0462008c02f0276071c0938049000a0bd456c81490022042c05080b4802302242a7802f0276151c003811b07d22b4c008802b018a108c09c408980021d4c08f402f809202240028561003a154c6ab81690706052409c854d005e10ac04d80af0cfd063e6da8148830f16dc0c1408981120ab40b640898112054e0248685013502260938089082e04ec17a8aaf01360ab402d4089824e042c044813b159a05240a981868317022400e400b84e614f4263800a83130f5409c41878966026a0c2c001023d060e5d1868309fd0606062800d014d05fe160814a82fb018c06b41798582051a0b7c083019d05b603180ba82d7105c01b41418272067c0a0416780c6034a0b2c0630211058e16080b8822f018c04b40a5858203ba024c0010092045a02ec2ad0135012603182c1014a003402e403d809200f201bc049006d020e024808281470124051408d8092023200dc049003503d602480f481f3012407c401f8092007a04dc04901350156024805482bf01243bc415d80920aea0adc049167105560248a12829f0124493414d809227fa0a4c0491171051e02489088283012441841398092226a09ac049132104c602489b0825301244d041278092222208fc0491101046e02488aa822f01244a7410d80922462084c0490fc9041e024886a81ff012442b40f38092290a078c049127903be02488f681d7012440f40e58092254206fc0490e91035e02487ae81a701243d940d18092)) (q (ReplayFast.packedGroup 6 0x35fc001401186b6000a007c22d00050036031800100b1002e1af8002800f00040018a51000d00262378002800f002c003838f1a49001e00180071b0204b2003c0030012003c00a8003002605c4007800d00c6346c0048007087e004408a80d5112e360401580170fbe155405b825f17f500562378bf6801f004c001800d00c600240038171001e0aac00a843f022a035444b8d810056005c3ef8555016e097c6294015802a000a00bc00d1b62143a007c063001d004e003800d00c6002400780030026005623782a6802734a400680631a360024003801103ae001c0bb40118f2a1e642208792801f1e646d887948017000c17f8d2505e23484064813280130004006804b000611bc001812b1a4a011c1778137031a0ba405980090f5218446f98cfe8013000c177812b026e0d6c0cb826105d2001c6bf868900120214031800d0f3e1b0c049400980060bbc1748d7f0d1208a409b800d06b609840038089054e018c01580930a3a003403581110882346c3dd400788da000a002c2290007003c00280110006001c0048013082e127c01f800b0006001c008841702b636d400a8cda8027002400180070026005c0c780090026005c0018007058236d400f40178aa60122009c003000e05540098130802b000c0038049004a14d4000803c80270fac24b80428023001400a8011002600ec32b805280230044009803b0012000c07184650089004e002801305de00541f5849708f2047400b800d05d2018c02a401780260bdc0088009000205bc0a580e10602006c70b401580260bdc0018007003d004e0028003000e2b6403a40118022000400a82c1005a004c00240158006000469480fc8023003c008401381b2022a007cd1b0005002e0018007010d00260048003802603e4030800b0006003c0c080030092154c3a9805d05ea18042c1838b02420012007c049001e154c01780c305260004018805a801f012406f80330009000e0248013001e00a400c800d0026008c0248015003a000c41a8086802b0064006800b00c2004c011800306ee005400b401f8002053a00cc013003e003c00c8166803f008c0018049003a0194265818701a100665928152801f01840248553001e00643a9805c8033004c02480230006006427f80010589006602480130aa6008c3a982ef0032003409b815d044609840a98ba3009a131c07585c90155006600b80130046002c041806d02fd003e02482f500f9002e0008019001e002c03c8039000601241608147029e299c0024019802600640078081000a00cc0244019814a003e00f800f0032049a007cd290236003c002401f9a52004408f8cdf05ae057a009c01f002e007c010828705ae004c00080d900be05ba010c013004e007c0278003012200560108144802700b4027801f002a0a1c56b822300b6026422d801d032e004a013c01f0122005400f8027006a049c17a8011082e019c246803e806b00440678417003a00ec00180c5007e052424685b70082180c17789af0272156c05d86390ca1009e00a801f02d6009c5808004805f000406c4015803e02440178329006e007c0b6801f00a20054093881d0c5a042c0a489f3006900de017801f006e0e34070832d031500de00f802f00ae007c01b8417020500de01780370289015e0b784a700ae0ca40348197033e2e7c00e4069858203d4000829701b203bc02fc69d009100be00f805b005e01a4194801f00be01bc31680710366027a038c0c30ce6021a037c0c5007e05cc24684b100c610fc31580ba80d3023c00f805a80bf007c081402f803e0242013c0c302fd00562f08015007617ac388401f801a018c04b801f01a604ac6928197017e03241d38026803f00bc00f82a101aa15ec0068414803f0034031802f0526007c053806f01ae000c1f7810503761974084402f801a018c04b8293003e0bdc0168547005e035c00e805f00d2029c037cc35000901a6245807b01aa056408e82e080bf003409280d3065a337c1118013032e15ec69c405d800203ba029c127009f0004052402d838e008e000804901f200b40038023003a132c1628182805b000407c8023003a012426580390aa62e8c111802d00222d5c3578b630186058c01882ef02f604741818e22806307ec300809b0b020b142558406805b00340c185b90129008e01185f90021008e149804900b61a1402e400f8076002c2a180490a92008c007802980020282007c3e919d2047400740238076002c2a180f8801f0e0c0548ae70c69000e001800b001e11544e44003804600a44d780230052105c00e800100060a4c003817905820234086801b065a0a6c2c384e6805300040018293000e00a4029800700060a4c0008029011a016c016810d00362c7c2278c1280530b0400140238046020400140238002000c041800700060a4c011810316ae0b04046810d04e600c4027839900de091414a8028809f00c4003810d003a006c5438c130956026a018c07f00e1008e5ab84a700460a1414980910052016a011c56105260234139817315320c2408e82ef00a62c34011829b0476013c02f4023852a044c0bd400382a6005c2f080030b2600c2001c5e1002e000c034800d003a01240118065132e2f141b380b9027e3872032c0cb00ca372a011c063004501a600b812b0bc2005c0a98069001a37a428140698006) (ReplayFast.packedGroup 1 0x9000a003c00080110006002c0038063001a004c07d8bc70231004e03180c08007))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28572 : (runProg 6 (evenMask 217) (s28572,get4 s28572 0) p28572).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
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
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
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
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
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
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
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
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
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
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4673 := (m.poolC true [49, 50] [2] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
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
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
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
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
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
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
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
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h32 h46 h54 h58 h63 h64 h69 h76 h87 h89 h94 h96 h100 h104 h109 h116 h117 h127
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u87 (R u71 Z321 71) 87)
  have u67 := (R u87 (R u71 Z328 71) 87)
  have u79 := (R u87 (R u71 Z330 71) 87)
  have u103 := (R u87 (R u71 Z332 71) 87)
  have u12 := (R u76 Z546 76)
  have u23 := (R u87 Z1129 87)
  have u92 := (R u28 Z1394 28)
  have u36 := (R u100 Z1818 100)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u214 := (R u190 Z3878 190)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3882 u208 208)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u142 := (R Z3456 u213 213)
  have u148 := (R Z3509 u208 208)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s28572 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z5199,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u28 Z981 28),Z5802,(R u28 Z981 28),(R u28 Z981 28)⟩,⟨Z2151,(R Z7276 u116 116),Z2151,Z2151⟩,(R (R (R u63 (R Z3233 u61 61) 63) u64 64) u191 191)⟩,⟨⟨(R (R Z296 u69 69) u72 72),Z5325,(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨Z1221,Z6036,Z1221,Z1221⟩,⟨(R u126 Z2386 126),(R Z7718 u104 104),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3632⟩,⟨⟨(R u76 Z574 76),Z5458,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u32 (R u28 Z1611 28) 32),Z6356,(R u32 (R u28 Z1611 28) 32),(R u32 (R u28 Z1611 28) 32)⟩,Z2625,(R Z4631 u109 109)⟩,⟨⟨(R u1 Z823 1),Z5710,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1871,Z6672,Z1871,Z1871⟩,(R u57 Z2940 57),(R Z5080 u109 109)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z5224,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z1022 u92 92) u116 116),(R Z5825 u109 109),(R (R Z1022 u92 92) u116 116),(R (R Z1022 u92 92) u116 116)⟩,⟨Z2207,(R Z7442 u116 116),Z2207,Z2207⟩,Z3351⟩,⟨⟨(R u7 Z342 7),Z5375,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R Z1339 u89 89) u94 94),Z6104,(R (R Z1339 u89 89) u94 94),(R (R Z1339 u89 89) u94 94)⟩,⟨(R (R (R (R Z2451 u79 79) u103 103) u109 109) u127 127),Z7783,(R (R (R (R Z2451 u79 79) u103 103) u109 109) u127 127),(R (R (R (R Z2451 u79 79) u103 103) u109 109) u127 127)⟩,Z3795⟩,⟨⟨Z609,Z5476,Z609,Z609⟩,⟨(R u65 Z1700 65),Z6448,(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2670,Z4918⟩,⟨⟨Z885,Z5736,Z885,Z885⟩,⟨Z1928,Z6880,Z1928,Z1928⟩,(R u121 (R Z2964 u89 89) 121),Z5099⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5280,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),(R Z5848 u117 117),(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨Z2243,(R Z7517 u104 104),Z2243,Z2243⟩,Z3412⟩,⟨⟨Z450,(R (R Z5393 u109 109) u117 117),Z450,Z450⟩,⟨(R u32 (R u28 Z1395 28) 32),Z6184,(R u32 (R u28 Z1395 28) 32),(R u32 (R u28 Z1395 28) 32)⟩,⟨(R Z2504 u104 104),(R (R Z7835 u104 104) u116 116),(R Z2504 u104 104),(R Z2504 u104 104)⟩,Z4163⟩,⟨⟨Z657,(R Z5495 u117 117),Z657,Z657⟩,⟨Z1746,Z6512,Z1746,Z1746⟩,(R (R (R Z2744 u54 54) u61 61) u181 181),Z4964⟩,⟨⟨Z908,(R Z5761 u109 109),Z908,Z908⟩,⟨(R u7 Z1984 7),Z7087,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u121 Z3046 121),Z5155⟩⟩,⟨⟨⟨(R u100 (R u76 Z187 76) 100),(R Z5303 u117 117),(R u100 (R u76 Z187 76) 100),(R u100 (R u76 Z187 76) 100)⟩,⟨(R u87 (R u71 Z1167 71) 87),Z5972,(R u87 (R u71 Z1167 71) 87),(R u87 (R u71 Z1167 71) 87)⟩,⟨(R u76 Z2281 76),(R Z7671 u116 116),(R u76 Z2281 76),(R u76 Z2281 76)⟩,Z3500⟩,⟨⟨Z484,(R Z5413 u117 117),Z484,Z484⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),Z6268,(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,Z2576,(R Z4339 u109 109)⟩,⟨⟨(R u7 Z713 7),Z5557,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1791,(R Z6612 u104 104),Z1791,Z1791⟩,Z2878,Z5044⟩,⟨⟨(R u87 Z948 87),Z5780,(R u87 Z948 87),(R u87 Z948 87)⟩,⟨(R Z2055 u36 36),(R Z7200 u116 116),(R Z2055 u36 36),(R Z2055 u36 36)⟩,(R u126 (R u121 Z3157 121) 126),(R Z5174 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z5203,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u28 Z988 28),(R Z5807 u117 117),(R u28 Z988 28),(R u28 Z988 28)⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),(R Z7286 u104 104),(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,(R u126 Z3302 126)⟩,⟨⟨(R u7 Z304 7),Z5338,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u57 Z1244 57),Z6056,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u126 Z2393 126),(R Z7723 u104 104),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3645⟩,⟨⟨(R u76 Z581 76),Z5462,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R (R (R u32 (R Z1630 u30 30) 32) u64 64) u160 160),(R Z6382 u104 104),(R (R (R u32 (R Z1630 u30 30) 32) u64 64) u160 160),(R (R (R u32 (R Z1630 u30 30) 32) u64 64) u160 160)⟩,(R Z2635 u179 179),(R Z4643 u109 109)⟩,⟨⟨(R u1 Z830 1),Z5718,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1893,(R (R Z6684 u104 104) u116 116),Z1893,Z1893⟩,(R u57 Z2947 57),(R Z5084 u117 117)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z5259,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1044 u23 23),(R Z5830 u109 109),(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨Z2220,Z7458,Z2220,Z2220⟩,Z3359⟩,⟨⟨(R u1 Z389 1),Z5379,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u28 Z1347 28),Z6124,(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2459,(R Z7790 u104 104),Z2459,Z2459⟩,Z3824⟩,⟨⟨Z623,(R Z5481 u109 109),Z623,Z623⟩,⟨Z1712,Z6468,Z1712,Z1712⟩,Z2677,Z4946⟩,⟨⟨Z892,(R Z5743 u117 117),Z892,Z892⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),Z6935,(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,(R u126 (R u121 Z2998 121) 126),Z5110⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5286 u109 109),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1105,Z5855,Z1105,Z1105⟩,⟨Z2269,Z7563,Z2269,Z2269⟩,Z3424⟩,⟨⟨(R u76 Z469 76),Z5398,(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R u32 (R u28 Z1401 28) 32),Z6208,(R u32 (R u28 Z1401 28) 32),(R u32 (R u28 Z1401 28) 32)⟩,⟨(R u57 Z2509 57),(R Z7842 u116 116),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z4195⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),Z5500,(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨(R u100 Z1752 100),(R Z6526 u116 116),(R u100 Z1752 100),(R u100 Z1752 100)⟩,(R u126 Z2815 126),Z4977⟩,⟨⟨Z912,(R Z5765 u109 109),Z912,Z912⟩,⟨(R u7 Z1992 7),(R Z7116 u116 116),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u121 Z3059 121),Z5160⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5308 u117 117),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u87 (R u71 Z1174 71) 87),Z5986,(R u87 (R u71 Z1174 71) 87),(R u87 (R u71 Z1174 71) 87)⟩,⟨(R u100 Z2285 100),(R Z7683 u116 116),(R u100 Z2285 100),(R u100 Z2285 100)⟩,Z3517⟩,⟨⟨Z493,Z5422,Z493,Z493⟩,⟨(R (R Z1496 u89 89) u94 94),Z6284,(R (R Z1496 u89 89) u94 94),(R (R Z1496 u89 89) u94 94)⟩,(R (R (R Z2586 u54 54) u58 58) u178 178),(R Z4405 u117 117)⟩,⟨⟨(R u7 Z720 7),(R Z5563 u109 109),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1805,Z6632,Z1805,Z1805⟩,Z2897,Z5049⟩,⟨⟨Z958,Z5786,Z958,Z958⟩,⟨(R u57 Z2089 57),(R Z7233 u104 104),(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u126 Z3200 126),(R Z5179 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z5211,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z997,(R Z5812 u117 117),Z997,Z997⟩,⟨Z2183,Z7298,Z2183,Z2183⟩,Z3318⟩,⟨⟨(R u7 Z315 7),Z5366,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1256,Z6076,Z1256,Z1256⟩,⟨(R u63 Z2404 63),Z7727,(R u63 Z2404 63),(R u63 Z2404 63)⟩,Z3663⟩,⟨⟨(R (R u76 Z593 76) u92 92),Z5467,(R (R u76 Z593 76) u92 92),(R (R u76 Z593 76) u92 92)⟩,⟨(R u1 Z1668 1),Z6408,(R u1 Z1668 1),(R u1 Z1668 1)⟩,(R Z2660 u116 116),(R Z4695 u117 117)⟩,⟨⟨(R u65 Z853 65),Z5723,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R (R Z1918 u103 103) u109 109) u117 117),(R Z6704 u116 116),(R (R (R Z1918 u103 103) u109 109) u117 117),(R (R (R Z1918 u103 103) u109 109) u117 117)⟩,(R u121 Z2951 121),Z5091⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5266,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1054,Z5838,Z1054,Z1054⟩,⟨Z2235,(R Z7479 u104 104),Z2235,Z2235⟩,Z3378⟩,⟨⟨(R u65 Z415 65),Z5384,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1359,(R Z6152 u104 104),Z1359,Z1359⟩,⟨(R (R (R Z2477 u46 46) u64 64) u176 176),(R Z7796 u116 116),(R (R (R Z2477 u46 46) u64 64) u176 176),(R (R (R Z2477 u46 46) u64 64) u176 176)⟩,Z4059⟩,⟨⟨(R (R Z646 u69 69) u79 79),(R Z5485 u109 109),(R (R Z646 u69 69) u79 79),(R (R Z646 u69 69) u79 79)⟩,⟨Z1732,Z6484,Z1732,Z1732⟩,(R Z2690 u36 36),Z4950⟩,⟨⟨Z899,Z5750,Z899,Z899⟩,⟨Z1968,(R Z6980 u116 116),Z1968,Z1968⟩,(R u57 Z3021 57),Z5142⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5290 u109 109),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1124 u94 94),(R Z5863 u117 117),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u100 Z2273 100),(R Z7603 u116 116),(R u100 Z2273 100),(R u100 Z2273 100)⟩,Z3430⟩,⟨⟨Z476,Z5403,Z476,Z476⟩,⟨(R u28 Z1409 28),Z6232,(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨(R u121 Z2535 121),(R Z7849 u116 116),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z4285⟩,⟨⟨Z683,Z5506,Z683,Z683⟩,⟨Z1756,Z6576,Z1756,Z1756⟩,Z2826,Z5019⟩,⟨⟨Z916,(R Z5770 u117 117),Z916,Z916⟩,⟨(R u7 Z1997 7),(R Z7156 u116 116),(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u28 Z3081 28),(R Z5165 u109 109)⟩⟩,⟨⟨⟨Z268,Z5317,Z268,Z268⟩,⟨Z1195,Z6008,Z1195,Z1195⟩,⟨Z2308,Z7701,Z2308,Z2308⟩,Z3524⟩,⟨⟨(R Z518 u12 12),Z5426,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R u32 Z1554 32),Z6304,(R u32 Z1554 32),(R u32 Z1554 32)⟩,(R Z2608 u116 116),(R Z4575 u117 117)⟩,⟨⟨Z758,Z5574,Z758,Z758⟩,⟨(R u100 Z1853 100),(R Z6646 u116 116),(R u100 Z1853 100),(R u100 Z1853 100)⟩,(R (R (R Z2904 u54 54) u64 64) u184 184),Z5067⟩,⟨⟨(R u28 Z972 28),(R (R Z5792 u109 109) u117 117),(R u28 Z972 28),(R u28 Z972 28)⟩,⟨(R u121 Z2112 121),(R Z7246 u116 116),(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u126 Z3205 126),Z5184⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5216,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z1018 u92 92) u116 116),(R (R Z5819 u109 109) u117 117),(R (R Z1018 u92 92) u116 116),(R (R Z1018 u92 92) u116 116)⟩,⟨Z2188,Z7414,Z2188,Z2188⟩,Z3323⟩,⟨⟨(R u7 Z338 7),Z5370,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u28 Z1302 28),Z6092,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨(R u63 Z2415 63),Z7731,(R u63 Z2415 63),(R u63 Z2415 63)⟩,Z3691⟩,⟨⟨(R (R u76 Z597 76) u92 92),Z5471,(R (R u76 Z597 76) u92 92),(R (R u76 Z597 76) u92 92)⟩,⟨(R u65 Z1692 65),Z6428,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R Z2664 u116 116),(R Z4715 u117 117)⟩,⟨⟨Z875,(R Z5729 u109 109),Z875,Z875⟩,⟨(R (R (R Z1922 u69 69) u109 109) u117 117),Z6807,(R (R (R Z1922 u69 69) u109 109) u117 117),(R (R (R Z1922 u69 69) u109 109) u117 117)⟩,(R u121 Z2956 121),Z5095⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5275,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1079,(R Z5843 u117 117),Z1079,Z1079⟩,⟨Z2239,Z7485,Z2239,Z2239⟩,Z3385⟩,⟨⟨(R u65 Z428 65),Z5388,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1389 u89 89) u92 92),Z6168,(R (R Z1389 u89 89) u92 92),(R (R Z1389 u89 89) u92 92)⟩,⟨Z2493,(R Z7826 u104 104),Z2493,Z2493⟩,Z4095⟩,⟨⟨(R (R (R Z651 u69 69) u79 79) u109 109),(R Z5490 u117 117),(R (R (R Z651 u69 69) u79 79) u109 109),(R (R (R Z651 u69 69) u79 79) u109 109)⟩,⟨(R u100 Z1740 100),Z6500,(R u100 Z1740 100),(R u100 Z1740 100)⟩,Z2738,(R Z4958 u109 109)⟩,⟨⟨Z904,Z5756,Z904,Z904⟩,⟨(R Z1974 u104 104),Z7033,(R Z1974 u104 104),(R Z1974 u104 104)⟩,(R u63 (R u57 Z3031 57) 63),Z5151⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z5298,(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨(R u87 (R u71 Z1158 71) 87),Z5956,(R u87 (R u71 Z1158 71) 87),(R u87 (R u71 Z1158 71) 87)⟩,⟨(R u100 (R u76 Z2277 76) 100),(R Z7641 u116 116),(R u100 (R u76 Z2277 76) 100),(R u100 (R u76 Z2277 76) 100)⟩,Z3488⟩,⟨⟨(R u76 Z480 76),(R Z5408 u117 117),(R u76 Z480 76),(R u76 Z480 76)⟩,⟨Z1458,Z6248,Z1458,Z1458⟩,(R u121 Z2548 121),Z4303⟩,⟨⟨(R Z703 u94 94),(R Z5547 u117 117),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1765,(R Z6596 u116 116),Z1765,Z1765⟩,(R u63 Z2839 63),(R Z5034 u109 109)⟩,⟨⟨(R Z942 u23 23),(R Z5775 u117 117),(R Z942 u23 23),(R Z942 u23 23)⟩,⟨Z2050,Z7173,Z2050,Z2050⟩,(R (R Z3119 u92 92) u116 116),(R Z5169 u109 109)⟩⟩,⟨⟨⟨Z292,Z5321,Z292,Z292⟩,⟨(R Z1205 u23 23),Z6020,(R Z1205 u23 23),(R Z1205 u23 23)⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),Z7708,(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,Z3550⟩,⟨⟨(R u76 Z529 76),Z5454,(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R u63 Z1566 63),(R Z6332 u104 104),(R u63 Z1566 63),(R u63 Z1566 63)⟩,Z2613,Z4603⟩,⟨⟨Z811,Z5579,Z811,Z811⟩,⟨(R (R (R u100 Z1867 100) u104 104) u116 116),(R Z6656 u104 104),(R (R (R u100 Z1867 100) u104 104) u116 116),(R (R (R u100 Z1867 100) u104 104) u116 116)⟩,(R Z2928 u104 104),Z5073⟩,⟨⟨Z976,Z5797,Z976,Z976⟩,⟨(R u121 Z2125 121),(R Z7263 u116 116),(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u63 Z3229 63),Z5190⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z5200 u109 109),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z982,(R Z5803 u117 117),Z982,Z982⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),Z7279,(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,(R (R (R u63 (R Z3234 u61 61) 63) u64 64) u191 191)⟩,⟨⟨(R (R Z297 u69 69) u72 72),Z5334,(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,⟨(R (R Z1234 u72 72) u96 96),Z6044,(R (R Z1234 u72 72) u96 96),(R (R Z1234 u72 72) u96 96)⟩,⟨(R u126 Z2388 126),Z7719,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3633⟩,⟨⟨(R u76 Z576 76),Z5459,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R u32 (R u28 Z1612 28) 32),Z6368,(R u32 (R u28 Z1612 28) 32),(R u32 (R u28 Z1612 28) 32)⟩,Z2626,(R (R Z4635 u109 109) u117 117)⟩,⟨⟨(R u1 Z825 1),Z5712,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1879,(R Z6676 u104 104),Z1879,Z1879⟩,(R u57 Z2941 57),Z5081⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R Z5227 u109 109),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z1023,(R Z5826 u109 109),Z1023,Z1023⟩,⟨(R Z2210 u171 171),Z7443,(R Z2210 u171 171),(R Z2210 u171 171)⟩,Z3352⟩,⟨⟨(R u7 Z343 7),Z5376,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R Z1340 u92 92) u94 94),Z6108,(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨(R (R (R Z2452 u79 79) u103 103) u127 127),(R Z7785 u116 116),(R (R (R Z2452 u79 79) u103 103) u127 127),(R (R (R Z2452 u79 79) u103 103) u127 127)⟩,Z3799⟩,⟨⟨Z615,(R Z5477 u117 117),Z615,Z615⟩,⟨(R u65 Z1701 65),Z6452,(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2671,Z4919⟩,⟨⟨Z887,Z5738,Z887,Z887⟩,⟨Z1931,Z6897,Z1931,Z1931⟩,(R u126 (R u121 Z2992 121) 126),Z5100⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5281 u117 117),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),Z5850,(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨Z2245,(R Z7520 u116 116),Z2245,Z2245⟩,Z3413⟩,⟨⟨Z459,(R Z5394 u109 109),Z459,Z459⟩,⟨(R u28 Z1396 28),Z6188,(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨(R Z2505 u104 104),(R Z7836 u104 104),(R Z2505 u104 104),(R Z2505 u104 104)⟩,Z4171⟩,⟨⟨Z663,Z5496,Z663,Z663⟩,⟨(R u100 Z1749 100),(R Z6514 u104 104),(R u100 Z1749 100),(R u100 Z1749 100)⟩,(R u126 Z2809 126),Z4968⟩,⟨⟨Z909,(R Z5762 u109 109),Z909,Z909⟩,⟨(R u7 Z1986 7),Z7088,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u121 Z3047 121),(R Z5157 u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z5304,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u87 (R u71 Z1169 71) 87),Z5976,(R u87 (R u71 Z1169 71) 87),(R u87 (R u71 Z1169 71) 87)⟩,⟨(R u100 Z2282 100),Z7674,(R u100 Z2282 100),(R u100 Z2282 100)⟩,Z3501⟩,⟨⟨Z485,Z5415,Z485,Z485⟩,⟨(R (R (R Z1471 u30 30) u61 61) u157 157),Z6272,(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z1471 u30 30) u61 61) u157 157)⟩,(R (R (R Z2581 u54 54) u58 58) u178 178),Z4343⟩,⟨⟨(R u7 Z714 7),(R Z5559 u109 109),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u100 Z1793 100),Z6620,(R u100 Z1793 100),(R u100 Z1793 100)⟩,Z2884,Z5045⟩,⟨⟨(R u87 Z950 87),Z5781,(R u87 Z950 87),(R u87 Z950 87)⟩,⟨(R Z2056 u36 36),Z7201,(R Z2056 u36 36),(R Z2056 u36 36)⟩,(R u126 Z3195 126),Z5175⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z5204 u117 117),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z989,Z5808,Z989,Z989⟩,⟨Z2164,(R Z7288 u116 116),Z2164,Z2164⟩,(R u126 Z3304 126)⟩,⟨⟨(R u7 Z306 7),Z5363,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u57 Z1245 57),Z6058,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u126 Z2394 126),(R Z7724 u104 104),(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3647⟩,⟨⟨(R u76 Z583 76),Z5464,(R u76 Z583 76),(R u76 Z583 76)⟩,⟨Z1659,(R Z6394 u116 116),Z1659,Z1659⟩,Z2655,Z4655⟩,⟨⟨(R u65 Z840 65),Z5719,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1894,(R Z6686 u104 104),Z1894,Z1894⟩,(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),Z5085⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5260 u109 109),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1046 u23 23),(R (R Z5832 u109 109) u117 117),(R Z1046 u23 23),(R Z1046 u23 23)⟩,⟨Z2222,(R Z7459 u116 116),Z2222,Z2222⟩,Z3372⟩,⟨⟨(R u1 Z392 1),Z5380,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u28 Z1349 28),Z6128,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2463,Z7791,Z2463,Z2463⟩,Z3854⟩,⟨⟨Z624,(R Z5482 u109 109),Z624,Z624⟩,⟨Z1717,Z6472,Z1717,Z1717⟩,Z2679,Z4947⟩,⟨⟨Z894,Z5744,Z894,Z894⟩,⟨(R (R (R Z1950 u46 46) u54 54) u166 166),Z6942,(R (R (R Z1950 u46 46) u54 54) u166 166),(R (R (R Z1950 u46 46) u54 54) u166 166)⟩,Z3018,(R Z5111 u117 117)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5287 u109 109),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1108,(R Z5857 u117 117),Z1108,Z1108⟩,⟨(R u100 Z2270 100),Z7579,(R u100 Z2270 100),(R u100 Z2270 100)⟩,Z3425⟩,⟨⟨(R u76 Z470 76),(R Z5399 u117 117),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u28 Z1403 28),Z6212,(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨(R u57 Z2512 57),(R (R Z7844 u104 104) u116 116),(R u57 Z2512 57),(R u57 Z2512 57)⟩,(R Z4221 u109 109)⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),Z5501,(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨(R u100 Z1753 100),(R Z6528 u116 116),(R u100 Z1753 100),(R u100 Z1753 100)⟩,(R u126 Z2816 126),Z5015⟩,⟨⟨Z913,(R Z5766 u109 109),Z913,Z913⟩,⟨(R u7 Z1993 7),(R Z7123 u104 104),(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u121 Z3060 121),(R Z5161 u117 117)⟩⟩,⟨⟨⟨Z247,Z5310,Z247,Z247⟩,⟨(R u87 (R u71 Z1175 71) 87),Z5988,(R u87 (R u71 Z1175 71) 87),(R u87 (R u71 Z1175 71) 87)⟩,⟨(R u100 (R u76 Z2286 76) 100),Z7684,(R u100 (R u76 Z2286 76) 100),(R u100 (R u76 Z2286 76) 100)⟩,Z3519⟩,⟨⟨(R Z514 u12 12),(R Z5423 u109 109),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R Z1497 u94 94),(R Z6288 u116 116),(R Z1497 u94 94),(R Z1497 u94 94)⟩,Z2596,Z4535⟩,⟨⟨(R u7 Z722 7),(R Z5568 u117 117),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R Z1817 u67 67) u103 103),(R Z6634 u104 104),(R (R Z1817 u67 67) u103 103),(R (R Z1817 u67 67) u103 103)⟩,(R (R (R Z2899 u54 54) u64 64) u184 184),(R Z5052 u117 117)⟩,⟨⟨(R u87 Z961 87),(R Z5789 u109 109),(R u87 Z961 87),(R u87 Z961 87)⟩,⟨(R u57 Z2095 57),(R Z7236 u116 116),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u126 Z3201 126),Z5180⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z5213,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z999,Z5814,Z999,Z999⟩,⟨Z2185,Z7303,Z2185,Z2185⟩,Z3319⟩,⟨⟨(R (R u7 Z317 7) u23 23),Z5367,(R (R u7 Z317 7) u23 23),(R (R u7 Z317 7) u23 23)⟩,⟨Z1288,Z6080,Z1288,Z1288⟩,⟨(R u63 Z2407 63),(R Z7728 u116 116),(R u63 Z2407 63),(R u63 Z2407 63)⟩,Z3666⟩,⟨⟨(R u76 Z594 76),Z5468,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u1 Z1672 1),Z6416,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R Z2661 u116 116),Z4699⟩,⟨⟨(R u65 Z856 65),(R Z5725 u109 109),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R (R Z1919 u69 69) u103 103) u109 109),Z6708,(R (R (R Z1919 u69 69) u103 103) u109 109),(R (R (R Z1919 u69 69) u103 103) u109 109)⟩,(R u121 Z2952 121),Z5092⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5268,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z1074 u69 69) u117 117),(R Z5839 u117 117),(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,⟨Z2236,(R (R Z7481 u104 104) u116 116),Z2236,Z2236⟩,Z3380⟩,⟨⟨(R u65 Z418 65),Z5385,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1384,Z6160,Z1384,Z1384⟩,⟨(R (R (R Z2478 u46 46) u64 64) u176 176),Z7814,(R (R (R Z2478 u46 46) u64 64) u176 176),(R (R (R Z2478 u46 46) u64 64) u176 176)⟩,Z4083⟩,⟨⟨(R (R (R Z647 u69 69) u79 79) u109 109),(R Z5486 u109 109),(R (R (R Z647 u69 69) u79 79) u109 109),(R (R (R Z647 u69 69) u79 79) u109 109)⟩,⟨(R Z1734 u36 36),(R Z6486 u116 116),(R Z1734 u36 36),(R Z1734 u36 36)⟩,(R Z2691 u36 36),Z4952⟩,⟨⟨Z901,(R Z5753 u109 109),Z901,Z901⟩,⟨(R Z1971 u104 104),(R Z6990 u116 116),(R Z1971 u104 104),(R Z1971 u104 104)⟩,(R u57 Z3022 57),Z5146⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z5292,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1126 u94 94),(R Z5864 u117 117),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2274,Z7604,Z2274,Z2274⟩,Z3443⟩,⟨⟨(R u76 Z477 76),(R Z5404 u117 117),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u32 (R u28 Z1412 28) 32),Z6236,(R u32 (R u28 Z1412 28) 32),(R u32 (R u28 Z1412 28) 32)⟩,⟨(R u121 Z2541 121),(R Z7851 u116 116),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z4287⟩,⟨⟨Z689,(R Z5534 u109 109),Z689,Z689⟩,⟨Z1757,Z6580,Z1757,Z1757⟩,(R u63 Z2827 63),(R Z5025 u117 117)⟩,⟨⟨Z926,Z5771,Z926,Z926⟩,⟨Z2038,(R (R Z7165 u104 104) u116 116),Z2038,Z2038⟩,(R u28 Z3091 28),(R Z5166 u109 109)⟩⟩,⟨⟨⟨Z269,Z5318,Z269,Z269⟩,⟨(R u32 Z1197 32),(R Z6010 u104 104),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2310,Z7702,Z2310,Z2310⟩,Z3545⟩,⟨⟨Z519,(R Z5427 u117 117),Z519,Z519⟩,⟨(R u32 Z1556 32),Z6308,(R u32 Z1556 32),(R u32 Z1556 32)⟩,(R Z2610 u116 116),Z4579⟩,⟨⟨(R u32 Z774 32),Z5575,(R u32 Z774 32),(R u32 Z774 32)⟩,⟨(R u100 Z1859 100),(R Z6648 u116 116),(R u100 Z1859 100),(R u100 Z1859 100)⟩,(R (R Z2925 u104 104) u116 116),(R Z5069 u117 117)⟩,⟨⟨Z973,(R Z5793 u109 109),Z973,Z973⟩,⟨(R u121 Z2117 121),Z7247,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u126 Z3207 126),Z5185⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5217,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1019 u116 116),(R Z5820 u109 109),(R Z1019 u116 116),(R Z1019 u116 116)⟩,⟨Z2189,(R Z7439 u104 104),Z2189,Z2189⟩,Z3324⟩,⟨⟨(R u7 Z339 7),Z5371,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R (R Z1313 u30 30) u58 58) u154 154),(R Z6094 u116 116),(R (R (R Z1313 u30 30) u58 58) u154 154),(R (R (R Z1313 u30 30) u58 58) u154 154)⟩,⟨(R u63 Z2417 63),(R Z7732 u116 116),(R u63 Z2417 63),(R u63 Z2417 63)⟩,Z3696⟩,⟨⟨(R (R u76 Z598 76) u92 92),(R Z5473 u109 109),(R (R u76 Z598 76) u92 92),(R (R u76 Z598 76) u92 92)⟩,⟨(R u65 Z1694 65),(R Z6432 u104 104),(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2665,Z4906⟩,⟨⟨Z877,(R Z5730 u109 109),Z877,Z877⟩,⟨(R (R (R (R Z1923 u69 69) u103 103) u109 109) u117 117),(R Z6816 u116 116),(R (R (R (R Z1923 u69 69) u103 103) u109 109) u117 117),(R (R (R (R Z1923 u69 69) u103 103) u109 109) u117 117)⟩,(R u121 Z2958 121),Z5096⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5277 u109 109),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1082,Z5844,Z1082,Z1082⟩,⟨Z2240,(R Z7488 u116 116),Z2240,Z2240⟩,Z3386⟩,⟨⟨(R u65 Z431 65),(R Z5390 u109 109),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1390 u89 89) u92 92),Z6172,(R (R Z1390 u89 89) u92 92),(R (R Z1390 u89 89) u92 92)⟩,⟨(R Z2501 u104 104),Z7829,(R Z2501 u104 104),(R Z2501 u104 104)⟩,Z4103⟩,⟨⟨Z652,Z5491,Z652,Z652⟩,⟨(R u100 Z1741 100),Z6506,(R u100 Z1741 100),(R u100 Z1741 100)⟩,(R (R (R Z2740 u54 54) u61 61) u181 181),Z4959⟩,⟨⟨Z905,(R Z5757 u117 117),Z905,Z905⟩,⟨Z1975,(R Z7036 u116 116),Z1975,Z1975⟩,(R u57 Z3032 57),Z5152⟩⟩,⟨⟨⟨(R Z164 u36 36),(R Z5299 u117 117),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R u87 (R u71 Z1161 71) 87),Z5960,(R u87 (R u71 Z1161 71) 87),(R u87 (R u71 Z1161 71) 87)⟩,⟨(R u76 Z2278 76),(R Z7655 u104 104),(R u76 Z2278 76),(R u76 Z2278 76)⟩,Z3489⟩,⟨⟨(R u76 Z481 76),Z5409,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1459,Z6252,Z1459,Z1459⟩,(R Z2556 u117 117),Z4305⟩,⟨⟨(R Z704 u94 94),Z5548,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R Z1787 u36 36),Z6598,(R Z1787 u36 36),(R Z1787 u36 36)⟩,(R Z2848 u23 23),(R Z5038 u117 117)⟩,⟨⟨(R Z943 u23 23),Z5776,(R Z943 u23 23),(R Z943 u23 23)⟩,⟨(R Z2052 u36 36),Z7179,(R Z2052 u36 36),(R Z2052 u36 36)⟩,(R Z3120 u92 92),(R Z5170 u109 109)⟩⟩,⟨⟨⟨Z293,Z5322,Z293,Z293⟩,⟨(R u87 Z1209 87),(R Z6022 u116 116),(R u87 Z1209 87),(R u87 Z1209 87)⟩,⟨(R (R (R Z2319 u46 46) u61 61) u173 173),(R Z7713 u104 104),(R (R (R Z2319 u46 46) u61 61) u173 173),(R (R (R Z2319 u46 46) u61 61) u173 173)⟩,Z3559⟩,⟨⟨Z535,Z5455,Z535,Z535⟩,⟨(R u63 Z1569 63),Z6340,(R u63 Z1569 63),(R u63 Z1569 63)⟩,Z2619,(R Z4607 u117 117)⟩,⟨⟨(R u1 Z814 1),(R Z5581 u117 117),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R u100 Z1868 100) u116 116),Z6664,(R (R u100 Z1868 100) u116 116),(R (R u100 Z1868 100) u116 116)⟩,(R (R Z2929 u104 104) u116 116),Z5077⟩,⟨⟨(R u28 Z978 28),(R Z5798 u117 117),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R Z2131 u109 109),Z7264,(R Z2131 u109 109),(R Z2131 u109 109)⟩,(R u63 Z3230 63),Z5193⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z5201,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u28 Z985 28),Z5804,(R u28 Z985 28),(R u28 Z985 28)⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),(R Z7281 u116 116),(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191)⟩,⟨⟨(R Z298 u69 69),(R Z5336 u117 117),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u57 Z1239 57),Z6048,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u126 Z2390 126),(R Z7721 u116 116),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3642⟩,⟨⟨(R u76 Z577 76),(R Z5460 u117 117),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R u32 Z1614 32),Z6376,(R u32 Z1614 32),(R u32 Z1614 32)⟩,Z2631,(R Z4639 u109 109)⟩,⟨⟨(R u1 Z827 1),Z5715,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1885,(R Z6680 u104 104),Z1885,Z1885⟩,(R u57 Z2945 57),Z5082⟩⟩,⟨⟨⟨Z35,(R Z5231 u117 117),Z35,Z35⟩,⟨Z1032,(R (R Z5828 u109 109) u117 117),Z1032,Z1032⟩,⟨(R Z2212 u171 171),(R Z7456 u104 104),(R Z2212 u171 171),(R Z2212 u171 171)⟩,Z3353⟩,⟨⟨(R u7 Z344 7),Z5377,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1341,Z6112,Z1341,Z1341⟩,⟨(R (R (R (R Z2453 u79 79) u103 103) u109 109) u127 127),(R Z7787 u104 104),(R (R (R (R Z2453 u79 79) u103 103) u109 109) u127 127),(R (R (R (R Z2453 u79 79) u103 103) u109 109) u127 127)⟩,Z3821⟩,⟨⟨Z620,Z5478,Z620,Z620⟩,⟨(R u65 Z1703 65),Z6460,(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2673,Z4937⟩,⟨⟨Z888,Z5740,Z888,Z888⟩,⟨Z1937,Z6920,Z1937,Z1937⟩,(R u126 (R u121 Z2996 121) 126),(R Z5107 u109 109)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5283,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),(R Z5853 u117 117),(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨Z2248,Z7553,Z2248,Z2248⟩,Z3415⟩,⟨⟨(R Z461 u12 12),(R Z5395 u109 109),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u28 Z1398 28),Z6192,(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨(R Z2506 u104 104),Z7837,(R Z2506 u104 104),(R Z2506 u104 104)⟩,Z4183⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),Z5497,(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨(R u100 Z1750 100),(R Z6516 u104 104),(R u100 Z1750 100),(R u100 Z1750 100)⟩,(R u126 Z2812 126),(R Z4971 u109 109)⟩,⟨⟨Z910,(R Z5763 u109 109),Z910,Z910⟩,⟨(R u7 Z1987 7),(R Z7090 u104 104),(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u121 Z3048 121),Z5158⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z5305,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u87 (R u71 Z1171 71) 87),Z5980,(R u87 (R u71 Z1171 71) 87),(R u87 (R u71 Z1171 71) 87)⟩,⟨(R u100 (R u76 Z2283 76) 100),(R Z7676 u116 116),(R u100 (R u76 Z2283 76) 100),(R u100 (R u76 Z2283 76) 100)⟩,Z3503⟩,⟨⟨Z486,Z5420,Z486,Z486⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),(R Z6276 u104 104),(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,(R (R (R Z2582 u54 54) u58 58) u178 178),Z4359⟩,⟨⟨(R u7 Z716 7),(R Z5561 u109 109),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u100 Z1794 100),(R Z6622 u116 116),(R u100 Z1794 100),(R u100 Z1794 100)⟩,Z2885,(R Z5047 u117 117)⟩,⟨⟨Z952,(R Z5783 u117 117),Z952,Z952⟩,⟨Z2083,Z7223,Z2083,Z2083⟩,(R u126 Z3197 126),Z5176⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z5205,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u28 Z990 28),Z5809,(R u28 Z990 28),(R u28 Z990 28)⟩,⟨Z2171,Z7289,Z2171,Z2171⟩,(R (R Z3315 u96 96) u127 127)⟩,⟨⟨(R u7 Z308 7),Z5364,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u57 Z1248 57),Z6060,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2401,(R (R Z7725 u104 104) u116 116),Z2401,Z2401⟩,Z3649⟩,⟨⟨(R u76 Z587 76),(R Z5465 u109 109),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R u1 Z1663 1),Z6400,(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2658,Z4673⟩,⟨⟨(R u65 Z843 65),(R Z5721 u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1895,(R Z6688 u104 104),Z1895,Z1895⟩,(R u121 Z2949 121),Z5086⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5263,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1049 u23 23),(R (R Z5833 u109 109) u117 117),(R Z1049 u23 23),(R Z1049 u23 23)⟩,⟨Z2226,Z7470,Z2226,Z2226⟩,Z3373⟩,⟨⟨(R u1 Z395 1),(R Z5382 u109 109),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1352,Z6136,Z1352,Z1352⟩,⟨Z2472,(R Z7792 u116 116),Z2472,Z2472⟩,Z3866⟩,⟨⟨Z625,(R Z5483 u109 109),Z625,Z625⟩,⟨Z1729,(R Z6476 u104 104),Z1729,Z1729⟩,Z2681,(R Z4948 u117 117)⟩,⟨⟨Z895,Z5745,Z895,Z895⟩,⟨Z1956,Z6950,Z1956,Z1956⟩,(R u63 (R u57 Z3019 57) 63),Z5112⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z5288 u109 109) u117 117),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1114,(R Z5858 u117 117),Z1114,Z1114⟩,⟨Z2271,(R Z7586 u116 116),Z2271,Z2271⟩,Z3427⟩,⟨⟨Z472,Z5400,Z472,Z472⟩,⟨(R u32 (R u28 Z1405 28) 32),(R Z6216 u104 104),(R u32 (R u28 Z1405 28) 32),(R u32 (R u28 Z1405 28) 32)⟩,⟨(R u57 Z2518 57),(R Z7845 u104 104),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z4255⟩,⟨⟨Z679,(R Z5503 u117 117),Z679,Z679⟩,⟨(R u100 Z1754 100),Z6530,(R u100 Z1754 100),(R u100 Z1754 100)⟩,(R u126 Z2818 126),Z5016⟩,⟨⟨Z914,Z5768,Z914,Z914⟩,⟨(R u7 Z1995 7),(R Z7126 u116 116),(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3071,Z5162⟩⟩,⟨⟨⟨Z259,Z5313,Z259,Z259⟩,⟨Z1182,Z5996,Z1182,Z1182⟩,⟨(R u76 Z2287 76),(R Z7687 u116 116),(R u76 Z2287 76),(R u76 Z2287 76)⟩,Z3521⟩,⟨⟨(R Z515 u12 12),Z5424,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R (R Z1498 u89 89) u94 94),Z6292,(R (R Z1498 u89 89) u94 94),(R (R Z1498 u89 89) u94 94)⟩,Z2605,Z4567⟩,⟨⟨(R u7 Z723 7),Z5570,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u100 Z1846 100),(R Z6636 u104 104),(R u100 Z1846 100),(R u100 Z1846 100)⟩,(R (R (R Z2900 u54 54) u64 64) u184 184),Z5054⟩,⟨⟨(R Z967 u67 67),(R Z5790 u109 109),(R Z967 u67 67),(R Z967 u67 67)⟩,⟨(R u57 Z2099 57),Z7239,(R u57 Z2099 57),(R u57 Z2099 57)⟩,(R u126 Z3202 126),Z5181⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5214 u109 109),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1008,(R Z5817 u109 109),Z1008,Z1008⟩,⟨Z2186,(R Z7348 u104 104),Z2186,Z2186⟩,Z3320⟩,⟨⟨(R u7 Z335 7),Z5368,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u28 Z1290 28),(R Z6082 u104 104),(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨(R u63 Z2409 63),Z7729,(R u63 Z2409 63),(R u63 Z2409 63)⟩,Z3689⟩,⟨⟨(R (R u76 Z595 76) u92 92),(R Z5469 u117 117),(R (R u76 Z595 76) u92 92),(R (R u76 Z595 76) u92 92)⟩,⟨(R u1 Z1674 1),Z6420,(R u1 Z1674 1),(R u1 Z1674 1)⟩,(R Z2662 u116 116),Z4703⟩,⟨⟨(R Z859 u89 89),(R Z5727 u109 109),(R Z859 u89 89),(R Z859 u89 89)⟩,⟨(R (R (R Z1920 u69 69) u103 103) u117 117),(R Z6710 u116 116),(R (R (R Z1920 u69 69) u103 103) u117 117),(R (R (R Z1920 u69 69) u103 103) u117 117)⟩,(R u121 Z2954 121),Z5093⟩⟩,⟨⟨⟨(R u1 Z43 1),Z5270,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1076,Z5840,Z1076,Z1076⟩,⟨Z2237,(R Z7482 u104 104),Z2237,Z2237⟩,Z3382⟩,⟨⟨(R u65 Z422 65),(R Z5386 u117 117),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1386,(R Z6162 u116 116),Z1386,Z1386⟩,⟨(R (R (R Z2480 u46 46) u64 64) u176 176),Z7819,(R (R (R Z2480 u46 46) u64 64) u176 176),(R (R (R Z2480 u46 46) u64 64) u176 176)⟩,Z4087⟩,⟨⟨(R (R (R Z649 u69 69) u79 79) u109 109),Z5488,(R (R (R Z649 u69 69) u79 79) u109 109),(R (R (R Z649 u69 69) u79 79) u109 109)⟩,⟨(R Z1735 u36 36),(R Z6488 u116 116),(R Z1735 u36 36),(R Z1735 u36 36)⟩,Z2731,Z4955⟩,⟨⟨Z902,Z5754,Z902,Z902⟩,⟨(R Z1972 u104 104),Z6991,(R Z1972 u104 104),(R Z1972 u104 104)⟩,(R u63 (R u57 Z3029 57) 63),Z5148⟩⟩,⟨⟨⟨Z141,(R Z5294 u117 117),Z141,Z141⟩,⟨(R Z1127 u94 94),Z5866,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u76 Z2275 76),Z7622,(R u76 Z2275 76),(R u76 Z2275 76)⟩,Z3445⟩,⟨⟨(R u76 Z478 76),Z5405,(R u76 Z478 76),(R u76 Z478 76)⟩,⟨(R u28 (R Z1418 u12 12) 28),Z6240,(R u28 (R Z1418 u12 12) 28),(R u28 (R Z1418 u12 12) 28)⟩,⟨(R u121 Z2542 121),(R Z7852 u116 116),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z4295⟩,⟨⟨(R Z701 u94 94),Z5545,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1758,(R Z6584 u104 104),Z1758,Z1758⟩,(R u63 Z2830 63),Z5027⟩,⟨⟨(R Z938 u23 23),Z5772,(R Z938 u23 23),(R Z938 u23 23)⟩,⟨Z2044,(R Z7166 u104 104),Z2044,Z2044⟩,(R (R (R Z3092 u58 58) u64 64) u188 188),(R Z5167 u109 109)⟩⟩,⟨⟨⟨Z270,(R Z5319 u109 109),Z270,Z270⟩,⟨(R u32 Z1200 32),(R Z6012 u104 104),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2313,(R Z7703 u116 116),Z2313,Z2313⟩,Z3546⟩,⟨⟨(R u76 Z522 76),Z5428,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u63 (R u32 Z1557 32) 63),Z6316,(R u63 (R u32 Z1557 32) 63),(R u63 (R u32 Z1557 32) 63)⟩,Z2611,Z4581⟩,⟨⟨(R u76 Z797 76),(R Z5577 u117 117),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R (R (R u100 Z1865 100) u104 104) u116 116),Z6652,(R (R (R u100 Z1865 100) u104 104) u116 116),(R (R (R u100 Z1865 100) u104 104) u116 116)⟩,(R Z2926 u116 116),Z5070⟩,⟨⟨Z974,(R Z5794 u109 109),Z974,Z974⟩,⟨(R u121 Z2119 121),(R Z7260 u104 104),(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u126 (R Z3210 u94 94) 126),(R Z5187 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z5218 u117 117),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z1020 u92 92) u116 116),(R Z5821 u109 109),(R (R Z1020 u92 92) u116 116),(R (R Z1020 u92 92) u116 116)⟩,⟨Z2194,Z7440,Z2194,Z2194⟩,Z3326⟩,⟨⟨(R u7 Z340 7),Z5373,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R (R Z1336 u89 89) u92 92) u94 94),(R Z6096 u116 116),(R (R (R Z1336 u89 89) u92 92) u94 94),(R (R (R Z1336 u89 89) u92 92) u94 94)⟩,⟨(R (R (R Z2449 u79 79) u103 103) u109 109),(R Z7777 u104 104),(R (R (R Z2449 u79 79) u103 103) u109 109),(R (R (R Z2449 u79 79) u103 103) u109 109)⟩,Z3756⟩,⟨⟨Z599,Z5474,Z599,Z599⟩,⟨(R u65 Z1695 65),Z6440,(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2667,Z4912⟩,⟨⟨Z879,Z5733,Z879,Z879⟩,⟨Z1924,Z6836,Z1924,Z1924⟩,(R u121 Z2959 121),Z5097⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5278,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1088,Z5845,Z1088,Z1088⟩,⟨Z2241,Z7508,Z2241,Z2241⟩,Z3388⟩,⟨⟨(R Z436 u89 89),(R Z5391 u109 109),(R Z436 u89 89),(R Z436 u89 89)⟩,⟨(R (R Z1391 u89 89) u92 92),Z6176,(R (R Z1391 u89 89) u92 92),(R (R Z1391 u89 89) u92 92)⟩,⟨(R Z2502 u104 104),(R Z7832 u116 116),(R Z2502 u104 104),(R Z2502 u104 104)⟩,Z4123⟩,⟨⟨Z653,Z5492,Z653,Z653⟩,⟨Z1743,Z6508,Z1743,Z1743⟩,(R (R (R Z2741 u54 54) u61 61) u181 181),Z4961⟩,⟨⟨Z906,Z5758,Z906,Z906⟩,⟨(R Z1976 u104 104),Z7064,(R Z1976 u104 104),(R Z1976 u104 104)⟩,(R u57 Z3033 57),(R Z5153 u117 117)⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u36 36),Z5300,(R (R Z166 u12 12) u36 36),(R (R Z166 u12 12) u36 36)⟩,⟨(R u87 (R u71 Z1163 71) 87),Z5964,(R u87 (R u71 Z1163 71) 87),(R u87 (R u71 Z1163 71) 87)⟩,⟨(R u100 Z2279 100),Z7656,(R u100 Z2279 100),(R u100 Z2279 100)⟩,Z3495⟩,⟨⟨(R u76 Z482 76),Z5410,(R u76 Z482 76),(R u76 Z482 76)⟩,⟨Z1461,Z6260,Z1461,Z1461⟩,Z2560,Z4307⟩,⟨⟨(R u7 Z707 7),Z5549,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1788 u36 36),Z6600,(R Z1788 u36 36),(R Z1788 u36 36)⟩,(R u87 Z2858 87),Z5042⟩,⟨⟨Z945,Z5777,Z945,Z945⟩,⟨(R Z2053 u36 36),Z7193,(R Z2053 u36 36),(R Z2053 u36 36)⟩,(R (R Z3121 u92 92) u116 116),Z5172⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),(R Z5323 u117 117),(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨(R u87 Z1212 87),(R Z6024 u116 116),(R u87 Z1212 87),(R u87 Z1212 87)⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),(R Z7716 u116 116),(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,Z3581⟩,⟨⟨(R (R Z545 u67 67) u79 79),(R Z5456 u109 109),(R (R Z545 u67 67) u79 79),(R (R Z545 u67 67) u79 79)⟩,⟨(R u87 Z1590 87),Z6348,(R u87 Z1590 87),(R u87 Z1590 87)⟩,Z2620,(R Z4623 u109 109)⟩,⟨⟨(R u1 Z817 1),(R Z5582 u117 117),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R (R u100 Z1869 100) u104 104) u116 116),(R Z6666 u116 116),(R (R (R u100 Z1869 100) u104 104) u116 116),(R (R (R u100 Z1869 100) u104 104) u116 116)⟩,(R (R Z2930 u104 104) u116 116),Z5078⟩,⟨⟨(R u28 Z979 28),Z5799,(R u28 Z979 28),(R u28 Z979 28)⟩,⟨Z2138,(R Z7273 u104 104),Z2138,Z2138⟩,(R u63 Z3231 63),Z5194⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z5202,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u28 Z987 28),Z5805,(R u28 Z987 28),(R u28 Z987 28)⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R Z7285 u104 104) u116 116),(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,(R u126 Z3301 126)⟩,⟨⟨(R u7 Z303 7),Z5337,(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R u57 Z1242 57),Z6052,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u126 Z2391 126),Z7722,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3644⟩,⟨⟨(R u76 Z579 76),Z5461,(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R u32 (R u28 Z1623 28) 32),Z6380,(R u32 (R u28 Z1623 28) 32),(R u32 (R u28 Z1623 28) 32)⟩,Z2632,(R Z4641 u109 109)⟩,⟨⟨(R u1 Z828 1),(R Z5717 u109 109),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1888,(R (R Z6682 u104 104) u116 116),Z1888,Z1888⟩,(R u57 Z2946 57),Z5083⟩⟩,⟨⟨⟨(R u1 Z36 1),Z5233,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1041,(R Z5829 u109 109),Z1041,Z1041⟩,⟨(R Z2213 u171 171),Z7457,(R Z2213 u171 171),(R Z2213 u171 171)⟩,Z3357⟩,⟨⟨Z387,(R Z5378 u117 117),Z387,Z387⟩,⟨(R u28 Z1346 28),Z6120,(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2454,(R (R Z7789 u104 104) u116 116),Z2454,Z2454⟩,Z3823⟩,⟨⟨Z621,Z5479,Z621,Z621⟩,⟨(R u65 Z1704 65),Z6464,(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2675,Z4945⟩,⟨⟨Z891,Z5741,Z891,Z891⟩,⟨(R (R (R Z1945 u46 46) u54 54) u166 166),Z6928,(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R (R Z1945 u46 46) u54 54) u166 166)⟩,(R u126 (R u121 Z2997 121) 126),Z5109⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5285 u109 109),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1103,Z5854,Z1103,Z1103⟩,⟨Z2254,Z7554,Z2254,Z2254⟩,Z3422⟩,⟨⟨(R u76 Z467 76),Z5397,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u32 (R u28 Z1399 28) 32),Z6200,(R u32 (R u28 Z1399 28) 32),(R u32 (R u28 Z1399 28) 32)⟩,⟨Z2507,Z7839,Z2507,Z2507⟩,Z4191⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),(R Z5499 u117 117),(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨(R u100 Z1751 100),Z6524,(R u100 Z1751 100),(R u100 Z1751 100)⟩,(R u126 Z2813 126),(R Z4975 u117 117)⟩,⟨⟨Z911,(R (R Z5764 u109 109) u117 117),Z911,Z911⟩,⟨(R u7 Z1990 7),Z7092,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u121 Z3058 121),Z5159⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5307 u117 117),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u87 (R u71 Z1172 71) 87),Z5984,(R u87 (R u71 Z1172 71) 87),(R u87 (R u71 Z1172 71) 87)⟩,⟨(R u76 Z2284 76),Z7677,(R u76 Z2284 76),(R u76 Z2284 76)⟩,Z3505⟩,⟨⟨Z491,Z5421,Z491,Z491⟩,⟨(R (R Z1495 u89 89) u94 94),Z6280,(R (R Z1495 u89 89) u94 94),(R (R Z1495 u89 89) u94 94)⟩,(R (R (R Z2585 u54 54) u58 58) u178 178),Z4363⟩,⟨⟨(R u7 Z719 7),(R (R Z5562 u109 109) u117 117),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u100 Z1799 100),Z6628,(R u100 Z1799 100),(R u100 Z1799 100)⟩,Z2888,Z5048⟩,⟨⟨(R u87 Z954 87),(R Z5784 u117 117),(R u87 Z954 87),(R u87 Z954 87)⟩,⟨(R u57 Z2086 57),(R Z7225 u116 116),(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u126 Z3198 126),Z5178⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z5206,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z993 u148 148),(R Z5811 u117 117),(R Z993 u148 148),(R Z993 u148 148)⟩,⟨Z2177,(R Z7292 u116 116),Z2177,Z2177⟩,Z3317⟩,⟨⟨(R u7 Z311 7),(R Z5365 u109 109),(R u7 Z311 7),(R u7 Z311 7)⟩,⟨(R u57 Z1254 57),Z6068,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2402,(R Z7726 u104 104),Z2402,Z2402⟩,Z3651⟩,⟨⟨(R u76 Z590 76),Z5466,(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R u1 Z1666 1),Z6404,(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2659,Z4675⟩,⟨⟨(R u65 Z847 65),Z5722,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1897,Z6700,Z1897,Z1897⟩,(R u121 Z2950 121),Z5088⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5265,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u87 Z1051 87),(R Z5835 u109 109),(R u87 Z1051 87),(R u87 Z1051 87)⟩,⟨Z2233,Z7475,Z2233,Z2233⟩,Z3375⟩,⟨⟨(R u1 Z398 1),Z5383,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1358,Z6148,Z1358,Z1358⟩,⟨(R (R (R Z2475 u46 46) u64 64) u176 176),Z7793,(R (R (R Z2475 u46 46) u64 64) u176 176),(R (R (R Z2475 u46 46) u64 64) u176 176)⟩,Z3868⟩,⟨⟨Z631,(R (R Z5484 u109 109) u117 117),Z631,Z631⟩,⟨Z1730,Z6480,Z1730,Z1730⟩,Z2684,Z4949⟩,⟨⟨Z897,(R Z5748 u117 117),Z897,Z897⟩,⟨Z1957,(R Z6957 u116 116),Z1957,Z1957⟩,(R u57 Z3020 57),Z5113⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5289 u109 109),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1123 u94 94),Z5860,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u76 Z2272 76),Z7601,(R u76 Z2272 76),(R u76 Z2272 76)⟩,Z3428⟩,⟨⟨Z473,Z5401,Z473,Z473⟩,⟨(R u32 (R u28 Z1407 28) 32),Z6224,(R u32 (R u28 Z1407 28) 32),(R u32 (R u28 Z1407 28) 32)⟩,⟨(R u57 Z2525 57),(R (R Z7848 u104 104) u116 116),(R u57 Z2525 57),(R u57 Z2525 57)⟩,(R Z4283 u109 109)⟩,⟨⟨Z680,(R Z5504 u117 117),Z680,Z680⟩,⟨Z1755,Z6532,Z1755,Z1755⟩,Z2825,(R Z5017 u117 117)⟩,⟨⟨Z915,Z5769,Z915,Z915⟩,⟨(R u7 Z1996 7),(R Z7143 u116 116),(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u28 Z3080 28),Z5163⟩⟩,⟨⟨⟨Z267,Z5316,Z267,Z267⟩,⟨(R u32 Z1193 32),Z6004,(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨(R u100 (R u76 Z2288 76) 100),(R Z7700 u104 104),(R u100 (R u76 Z2288 76) 100),(R u100 (R u76 Z2288 76) 100)⟩,Z3522⟩,⟨⟨(R Z517 u12 12),Z5425,(R Z517 u12 12),(R Z517 u12 12)⟩,⟨Z1553,Z6300,Z1553,Z1553⟩,(R Z2607 u116 116),Z4571⟩,⟨⟨(R u7 Z725 7),Z5572,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u100 Z1848 100),Z6644,(R u100 Z1848 100),(R u100 Z1848 100)⟩,(R (R (R Z2902 u54 54) u64 64) u184 184),Z5058⟩,⟨⟨Z970,(R Z5791 u109 109),Z970,Z970⟩,⟨(R u57 Z2102 57),(R Z7243 u104 104),(R u57 Z2102 57),(R u57 Z2102 57)⟩,(R u126 Z3204 126),(R Z5183 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5215,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1017 u92 92),(R Z5818 u109 109),(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨Z2187,(R Z7388 u104 104),Z2187,Z2187⟩,Z3322⟩,⟨⟨(R u7 Z337 7),(R Z5369 u117 117),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u28 Z1291 28),(R Z6084 u104 104),(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨(R u63 Z2413 63),(R Z7730 u116 116),(R u63 Z2413 63),(R u63 Z2413 63)⟩,Z3690⟩,⟨⟨(R (R u76 Z596 76) u92 92),Z5470,(R (R u76 Z596 76) u92 92),(R (R u76 Z596 76) u92 92)⟩,⟨(R u65 Z1689 65),Z6424,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R Z2663 u116 116),(R Z4709 u117 117)⟩,⟨⟨Z864,(R (R Z5728 u109 109) u117 117),Z864,Z864⟩,⟨(R (R (R (R Z1921 u69 69) u103 103) u109 109) u117 117),(R Z6712 u116 116),(R (R (R (R Z1921 u69 69) u103 103) u109 109) u117 117),(R (R (R (R Z1921 u69 69) u103 103) u109 109) u117 117)⟩,(R u121 Z2955 121),(R Z5094 u109 109)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5274,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1077,Z5841,Z1077,Z1077⟩,⟨Z2238,Z7483,Z2238,Z2238⟩,Z3384⟩,⟨⟨(R u65 Z424 65),Z5387,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1388 u89 89) u92 92),(R Z6164 u116 116),(R (R Z1388 u89 89) u92 92),(R (R Z1388 u89 89) u92 92)⟩,⟨Z2487,(R (R Z7825 u104 104) u116 116),Z2487,Z2487⟩,(R Z4091 u109 109)⟩,⟨⟨(R (R Z650 u69 69) u109 109),Z5489,(R (R Z650 u69 69) u109 109),(R (R Z650 u69 69) u109 109)⟩,⟨(R u100 Z1739 100),Z6492,(R u100 Z1739 100),(R u100 Z1739 100)⟩,Z2735,Z4956⟩,⟨⟨Z903,Z5755,Z903,Z903⟩,⟨(R Z1973 u104 104),(R Z7014 u116 116),(R Z1973 u104 104),(R Z1973 u104 104)⟩,(R u63 (R u57 Z3030 57) 63),Z5150⟩⟩,⟨⟨⟨(R Z162 u12 12),Z5296,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R Z1128 u94 94),(R Z5869 u117 117),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u100 Z2276 100),Z7639,(R u100 Z2276 100),(R u100 Z2276 100)⟩,Z3446⟩,⟨⟨(R u76 Z479 76),Z5406,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1447,Z6244,Z1447,Z1447⟩,(R u121 Z2547 121),Z4301⟩,⟨⟨(R Z702 u94 94),Z5546,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1763,Z6592,Z1763,Z1763⟩,(R u63 Z2836 63),(R (R Z5032 u109 109) u117 117)⟩,⟨⟨(R Z940 u23 23),Z5774,(R Z940 u23 23),(R Z940 u23 23)⟩,⟨Z2046,(R Z7168 u116 116),Z2046,Z2046⟩,(R Z3118 u116 116),(R (R Z5168 u109 109) u117 117)⟩⟩,⟨⟨⟨Z291,Z5320,Z291,Z291⟩,⟨(R u32 Z1202 32),Z6016,(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),Z7704,(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,Z3547⟩,⟨⟨(R u76 Z523 76),Z5429,(R u76 Z523 76),(R u76 Z523 76)⟩,⟨(R u63 (R u32 Z1560 32) 63),Z6328,(R u63 (R u32 Z1560 32) 63),(R u63 (R u32 Z1560 32) 63)⟩,(R Z2612 u116 116),Z4595⟩,⟨⟨(R (R (R Z808 u72 72) u79 79) u96 96),Z5578,(R (R (R Z808 u72 72) u79 79) u96 96),(R (R (R Z808 u72 72) u79 79) u96 96)⟩,⟨(R (R u100 Z1866 100) u104 104),(R Z6654 u104 104),(R (R u100 Z1866 100) u104 104),(R (R u100 Z1866 100) u104 104)⟩,(R (R Z2927 u104 104) u116 116),Z5071⟩,⟨⟨(R u28 Z975 28),Z5796,(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R u121 Z2123 121),Z7261,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u63 Z3228 63),(R Z5188 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z5220,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z1021 u92 92) u116 116),(R (R Z5824 u109 109) u117 117),(R (R Z1021 u92 92) u116 116),(R (R Z1021 u92 92) u116 116)⟩,⟨Z2198,Z7441,Z2198,Z2198⟩,Z3328⟩,⟨⟨(R u7 Z341 7),(R Z5374 u109 109),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R (R Z1337 u89 89) u92 92) u94 94),Z6100,(R (R (R Z1337 u89 89) u92 92) u94 94),(R (R (R Z1337 u89 89) u92 92) u94 94)⟩,⟨(R (R (R Z2450 u79 79) u109 109) u127 127),(R Z7780 u116 116),(R (R (R Z2450 u79 79) u109 109) u127 127),(R (R (R Z2450 u79 79) u109 109) u127 127)⟩,Z3794⟩,⟨⟨Z606,Z5475,Z606,Z606⟩,⟨(R u65 Z1698 65),(R Z6444 u116 116),(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2668,Z4915⟩,⟨⟨Z882,(R Z5734 u117 117),Z882,Z882⟩,⟨Z1925,(R Z6837 u116 116),Z1925,Z1925⟩,(R u121 Z2961 121),(R Z5098 u117 117)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5279,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),(R Z5847 u117 117),(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨Z2242,(R Z7510 u116 116),Z2242,Z2242⟩,Z3390⟩,⟨⟨Z440,(R Z5392 u109 109),Z440,Z440⟩,⟨(R Z1393 u89 89),Z6180,(R Z1393 u89 89),(R Z1393 u89 89)⟩,⟨Z2503,(R Z7833 u104 104),Z2503,Z2503⟩,Z4131⟩,⟨⟨Z654,Z5494,Z654,Z654⟩,⟨Z1744,Z6510,Z1744,Z1744⟩,(R (R (R Z2743 u54 54) u61 61) u181 181),(R Z4962 u117 117)⟩,⟨⟨Z907,Z5759,Z907,Z907⟩,⟨(R u7 Z1981 7),Z7078,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u57 Z3034 57),Z5154⟩⟩,⟨⟨⟨(R u100 (R u76 Z182 76) 100),Z5301,(R u100 (R u76 Z182 76) 100),(R u100 (R u76 Z182 76) 100)⟩,⟨(R u87 (R u71 Z1165 71) 87),Z5968,(R u87 (R u71 Z1165 71) 87),(R u87 (R u71 Z1165 71) 87)⟩,⟨Z2280,Z7669,Z2280,Z2280⟩,Z3498⟩,⟨⟨Z483,(R Z5412 u117 117),Z483,Z483⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),Z6264,(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,Z2564,Z4313⟩,⟨⟨(R u7 Z710 7),(R Z5555 u117 117),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1790 u36 36),Z6604,(R Z1790 u36 36),(R Z1790 u36 36)⟩,(R (R (R Z2872 u103 103) u117 117) u127 127),(R Z5043 u117 117)⟩,⟨⟨Z947,(R Z5779 u117 117),Z947,Z947⟩,⟨Z2054,Z7198,Z2054,Z2054⟩,(R (R Z3123 u92 92) u116 116),Z5173⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u72 72),Z5324,(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨(R u87 Z1215 87),Z6028,(R u87 Z1215 87),(R u87 Z1215 87)⟩,⟨(R (R Z2321 u61 61) u173 173),Z7717,(R (R Z2321 u61 61) u173 173),(R (R Z2321 u61 61) u173 173)⟩,Z3613⟩,⟨⟨(R u76 Z573 76),Z5457,(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R (R (R Z1602 u79 79) u96 96) u127 127),Z6352,(R (R (R Z1602 u79 79) u96 96) u127 127),(R (R (R Z1602 u79 79) u96 96) u127 127)⟩,Z2623,(R Z4627 u109 109)⟩,⟨⟨(R u1 Z819 1),Z5584,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R (R (R u100 Z1870 100) u104 104) u116 116),(R Z6668 u116 116),(R (R (R u100 Z1870 100) u104 104) u116 116),(R (R (R u100 Z1870 100) u104 104) u116 116)⟩,(R u57 Z2939 57),Z5079⟩,⟨⟨Z980,Z5800,Z980,Z980⟩,⟨Z2145,Z7274,Z2145,Z2145⟩,(R (R (R u63 (R Z3232 u61 61) 63) u64 64) u191 191),Z5198⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28572 ok28572)
