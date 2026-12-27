import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1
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
private def s36874 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1035913683047514123) (lf 57349) (lf 57349)) (node (lf 990879889489035404) (lf 9150503893848021368884) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 12819308721) (lf 138001058627616) (lf 12819308721) (lf 12819308721)) (node (lf 9445746397716005191840) (lf 8191264178321450680342) (lf 9445746397716005191840) (lf 9445746397716005191840))) (node (node (lf 614411) (lf 1035953265466703883) (lf 614411) (lf 614411)) (node (lf 12013887651) (lf 8412724216084984234060) (lf 12013887651) (lf 12013887651)) (node (lf 50032947060803) (lf 1130507971886301232) (lf 50032947060803) (lf 50032947060803)) (node (lf 1080994217999302828) (lf 882809992917844030) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 10134659219) (lf 8412724187497681911832) (lf 10134659219) (lf 10134659219)) (node (lf 102266259734699) (lf 9150666050922397696102) (lf 102266259734699) (lf 102266259734699)) (node (lf 1843345) (lf 138004682096744) (lf 1843345) (lf 1843345)) (lf 1153058410180837560)) (node (node (lf 84122774184073) (lf 1035913683316555804) (lf 84122774184073) (lf 84122774184073)) (node (lf 1450129) (lf 1103473178103300116) (lf 1450129) (lf 1450129)) (node (lf 136904298930389) (lf 7969786150348663422988) (lf 136904298930389) (lf 136904298930389)) (lf 3277089))) (node (node (node (lf 1597573) (lf 98965107064884) (lf 1597573) (lf 1597573)) (node (lf 10671579287) (lf 1008905279691817012) (lf 10671579287) (lf 10671579287)) (node (lf 4765294659) (lf 1103478676735262756) (lf 4765294659) (lf 4765294659)) (node (lf 57731139018789) (lf 101165808025632) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 918820095555379332) (lf 6346382606463792283672) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 125906229436579) (lf 8855419056655101018196) (lf 125906229436579) (lf 125906229436579)) (node (lf 119860459299010) (lf 16443179078) (lf 119860459299010) (lf 119860459299010)) (node (lf 1974385) (lf 1071975465952673862) (lf 1974385) (lf 1974385))) (node (node (lf 29138736029701) (lf 7527046286976412385308) (lf 29138736029701) (lf 29138736029701)) (node (lf 130304007577765) (lf 1103478674856214536) (lf 130304007577765) (lf 130304007577765)) (node (lf 1728659) (lf 7969669054559328321544) (lf 1728659) (lf 1728659)) (lf 770110)) (node (node (lf 7969822190145161576584) (lf 9150422824656682041388) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 3557179428) (lf 1130534358286712852) (lf 3557179428) (lf 3557179428)) (node (lf 121510733373595) (lf 7969714097152671875092) (lf 121510733373595) (lf 121510733373595)) (lf 3178801))) (node (node (node (lf 4630683653) (lf 981901273039798279) (lf 4630683653) (lf 4630683653)) (node (lf 88521357631641) (lf 8265096210403906191418) (lf 88521357631641) (lf 88521357631641)) (node (lf 11953868503918561476612) (lf 138001058676774) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 61029808365607) (lf 1071957877390688292) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 1695889) (lf 774702705905336344) (lf 1695889) (lf 1695889)) (node (lf 1035923583015338118) (lf 9150666041026793046100) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 15906480325) (lf 1130525565012131902) (lf 15906480325) (lf 15906480325)) (lf 2056437)) (node (node (lf 117108257235077) (lf 9150395794262824747036) (lf 117108257235077) (lf 117108257235077)) (node (lf 4228243495) (lf 1130534357481406472) (lf 4228243495) (lf 4228243495)) (node (lf 9002984002601856041108) (lf 882806691161735176) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3293443)) (node (node (lf 120407060603027) (lf 8486484153190006341676) (lf 120407060603027) (lf 120407060603027)) (node (lf 1515701) (lf 1103492969447112726) (lf 1515701) (lf 1515701)) (node (lf 14832804045) (lf 1071957876316946452) (lf 14832804045) (lf 14832804045)) (lf 3227993))) (node (node (node (lf 581639) (lf 1035947770123173978) (lf 581639) (lf 581639)) (node (lf 2617548835) (lf 8855464078357723643962) (lf 2617548835) (lf 2617548835)) (node (lf 125907840311429) (lf 134702523826218) (lf 125907840311429) (lf 125907840311429)) (node (lf 1621357445551800420) (lf 855785095679164458) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 10805715085) (lf 8855274908481676066840) (lf 10805715085) (lf 10805715085)) (node (lf 101166882259080) (lf 8855464099248444571744) (lf 101166882259080) (lf 101166882259080)) (node (lf 1958095) (lf 16442523718) (lf 1958095) (lf 1958095)) (lf 2007269)) (node (node (lf 10268893331) (lf 8855392004271011168284) (lf 10268893331) (lf 10268893331)) (node (lf 11216124826914795126800) (lf 138001058463756) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 66526426865689) (lf 7010429357724455305228) (lf 66526426865689) (lf 66526426865689)) (lf 3244303)) (node (node (lf 17594132414484) (lf 9150666019036560490540) (lf 17594132414484) (lf 17594132414484)) (node (lf 105015911276715) (lf 1130507970409906202) (lf 105015911276715) (lf 105015911276715)) (node (lf 1008928926708908190) (lf 765694404723032086) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 954846692946640920)))) (node (node (node (node (lf 548869) (lf 918828891043889196) (lf 548869) (lf 548869)) (node (lf 4228128799) (lf 8486457135990288580660) (lf 4228128799) (lf 4228128799)) (node (lf 17248542897) (lf 1130511269347491872) (lf 17248542897) (lf 17248542897)) (node (lf 7181492323) (lf 909811792090808346) (lf 7181492323) (lf 7181492323))) (node (node (lf 42334217805837) (lf 1117018059967332363) (lf 42334217805837) (lf 42334217805837)) (node (lf 29140078338083) (lf 8486529206778466173004) (lf 29140078338083) (lf 29140078338083)) (node (lf 58829979607107) (lf 138000521019440) (lf 58829979607107) (lf 58829979607107)) (node (lf 7584211047) (lf 12348883014) (lf 7584211047) (lf 7584211047))) (node (node (lf 10403111059) (lf 9150593950447406153752) (lf 10403111059) (lf 10403111059)) (node (lf 26941055131685) (lf 1103463281693196296) (lf 26941055131685) (lf 26941055131685)) (node (lf 1728595) (lf 828743704423596040) (lf 1728595) (lf 1728595)) (lf 2056429)) (node (node (lf 101715631349911) (lf 1116978477548781596) (lf 101715631349911) (lf 101715631349911)) (node (lf 1466419) (lf 1130500273425743892) (lf 1466419) (lf 1466419)) (node (lf 15101272217) (lf 909828289194442764) (lf 15101272217) (lf 15101272217)) (lf 3227941))) (node (node (node (lf 1335443) (lf 981886982408585274) (lf 1335443) (lf 1335443)) (node (lf 14966579351) (lf 1026919678201331764) (lf 14966579351) (lf 14966579351)) (node (lf 5570650179) (lf 1103489671851704356) (lf 5570650179) (lf 5570650179)) (node (lf 57181383196708) (lf 1071944679627227168) (lf 57181383196708) (lf 57181383196708))) (node (node (lf 139275) (lf 8412417942723020161048) (lf 139275) (lf 139275)) (node (lf 12148056197) (lf 1008922871877861460) (lf 12148056197) (lf 12148056197)) (node (lf 5167988804) (lf 134704671424600) (lf 5167988804) (lf 5167988804)) (node (lf 7584202800) (lf 1071975465952804952) (lf 7584202800) (lf 7584202800))) (node (node (lf 46732801122309) (lf 8486276978811053899804) (lf 46732801122309) (lf 46732801122309)) (node (lf 1062946280693907620) (lf 1103486371437723656) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 48933972369429) (lf 693629114103578632) (lf 48933972369429) (lf 48933972369429)) (lf 2105593)) (node (node (lf 32437539397651) (lf 8486421102795223040044) (lf 32437539397651) (lf 32437539397651)) (node (lf 99517816152213) (lf 1130493676490096662) (lf 99517816152213) (lf 99517816152213)) (node (lf 9224371956933029675210) (lf 7453223277486374420500) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3309873))) (node (node (node (lf 11074084997) (lf 1008922873824018516) (lf 11074084997) (lf 11074084997)) (node (lf 15100813471) (lf 9150539925943575281722) (lf 15100813471) (lf 15100813471)) (node (lf 14295802051) (lf 134701315047462) (lf 14295802051) (lf 14295802051)) (node (lf 131407143526567) (lf 8191327236412815376420) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 1433759) (lf 7822230218754297856024) (lf 1433759) (lf 1433759)) (node (lf 12416589991) (lf 8486529214475047567450) (lf 12416589991) (lf 12416589991)) (node (lf 121509793800333) (lf 134703328313412) (lf 121509793800333) (lf 121509793800333)) (lf 2056439)) (node (node (lf 117110136348821) (lf 837755299711893532) (lf 117110136348821) (lf 117110136348821)) (node (lf 11879702695) (lf 1103466580496564236) (lf 11879702695) (lf 11879702695)) (node (lf 16577716441) (lf 972852292208869384) (lf 16577716441) (lf 16577716441)) (lf 3211529)) (node (node (lf 120409073901723) (lf 8486511174787770613804) (lf 120409073901723) (lf 120409073901723)) (node (lf 136901614280857) (lf 134700241584150) (lf 136901614280857) (lf 136901614280857)) (node (lf 1826911) (lf 81370840350740) (lf 1826911) (lf 1826911)) (lf 3309923))) (node (node (node (lf 1122313) (lf 1117012563415990362) (lf 1122313) (lf 1122313)) (node (lf 2886000675) (lf 9150620990736868098106) (lf 2886000675) (lf 2886000675)) (node (lf 12027736546106338197510) (lf 134701583482922) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 61030076604459) (lf 1071957877793341482) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 11879456905) (lf 9150503878454858579992) (lf 11879456905) (lf 11879456905)) (node (lf 58826892337187) (lf 9150621011627589025888) (lf 58826892337187) (lf 58826892337187)) (node (lf 1695949) (lf 1130522267282505802) (lf 1695949) (lf 1695949)) (lf 2040055)) (node (node (lf 1253401) (lf 981870487788011548) (lf 1253401) (lf 1253401)) (node (lf 11879702701) (lf 134699570216972) (lf 11879702701) (lf 11879702701)) (node (lf 12691900407449987481624) (lf 7969660049559096819724) (lf 12691900407449987481624) (lf 12691900407449987481624)) (lf 3178773)) (node (node (lf 88521223397525) (lf 8264979113515059462196) (lf 88521223397525) (lf 88521223397525)) (node (lf 1126004372998078634) (lf 1130514567479771162) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 53332622901280) (lf 855785094336987158) (lf 53332622901280) (lf 53332622901280)) (lf 1026904284635267083)))) (node (node (node (node (lf 548875) (lf 1035922481355735084) (lf 548875) (lf 548875)) (node (lf 6375596059) (lf 8265123228703135580212) (lf 6375596059) (lf 6375596059)) (node (lf 17248493729) (lf 1130525562998865952) (lf 17248493729) (lf 17248493729)) (node (lf 15504023779) (lf 7969732118148251156512) (lf 15504023779) (lf 15504023779))) (node (node (lf 95117487743109) (lf 1117019160485757030) (lf 95117487743109) (lf 95117487743109)) (node (lf 55528894275589) (lf 8855473095452583051340) (lf 55528894275589) (lf 55528894275589)) (node (lf 99740291233317385788735498) (lf 1103503966308384816) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 132507192058063) (lf 130854232637544) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 14161240211) (lf 9150611964845915668504) (lf 14161240211) (lf 14161240211)) (node (lf 26391299309580) (lf 1130488177992351752) (lf 26391299309580) (lf 26391299309580)) (node (lf 6107586627) (lf 6051207670890045292552) (lf 6107586627) (lf 6107586627)) (lf 2105565)) (node (node (lf 119307817394325) (lf 8264952087519248678956) (lf 119307817394325) (lf 119307817394325)) (node (lf 483379) (lf 1130507970007253012) (lf 483379) (lf 483379)) (node (lf 50033349713947) (lf 972854491232124940) (lf 50033349713947) (lf 50033349713947)) (lf 3260711))) (node (node (node (lf 1089541) (lf 102261695397899) (lf 1089541) (lf 1089541)) (node (lf 53328528793629) (lf 8855473082258443518004) (lf 53328528793629) (lf 53328528793629)) (node (lf 15235326147) (lf 1130525563267301412) (lf 15235326147) (lf 15235326147)) (node (lf 1099008066820260004) (lf 765702103586127908) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 647185) (lf 6641602569237720039448) (lf 647185) (lf 647185)) (node (lf 125905692565637) (lf 1026937270387376212) (lf 125905692565637) (lf 125905692565637)) (node (lf 13758980293) (lf 138004682702958) (lf 13758980293) (lf 13758980293)) (lf 16175177905)) (node (node (lf 117108257235091) (lf 6862999529118679597084) (lf 117108257235091) (lf 117108257235091)) (node (lf 1433647) (lf 137997836664840) (lf 1433647) (lf 1433647)) (node (lf 48384216547348) (lf 828752500516749320) (lf 48384216547348) (lf 48384216547348)) (lf 3162371)) (node (node (lf 50031738707987) (lf 8265096202707324796972) (lf 50031738707987) (lf 50031738707987)) (node (lf 9002839869819446395028) (lf 1130500273559961622) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 9224371956382669815962) (lf 6494019607249497178132) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3211591))) (node (node (node (lf 13221601413) (lf 116557293109332) (lf 13221601413) (lf 13221601413)) (node (lf 10805813393) (lf 981886980462428218) (lf 10805813393) (lf 10805813393)) (node (lf 14295867589) (lf 1130522264866586662) (lf 14295867589) (lf 14295867589)) (node (lf 130857387704486) (lf 909828290939273254) (lf 130857387704486) (lf 130857387704486))) (node (node (lf 1187857) (lf 8486313005409049673752) (lf 1187857) (lf 1187857)) (node (lf 11879620745) (lf 1035947768177016922) (lf 11879620745) (lf 11879620745)) (node (lf 5302214727) (lf 134703328591940) (lf 5302214727) (lf 5302214727)) (lf 2056419)) (node (node (lf 7822230220957885309074) (lf 8486421093999130017820) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 12819226795) (lf 1103472078054785036) (lf 12819226795) (lf 12819226795)) (node (lf 122060287918230) (lf 5534689831825006821388) (lf 122060287918230) (lf 122060287918230)) (lf 3326217)) (node (node (lf 981886983952629915) (lf 1026915280154820652) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 16711622809) (lf 1130491477735243802) (lf 16711622809) (lf 16711622809)) (node (lf 12913153249393756454942) (lf 7969687076654419230742) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3285391))) (node (node (node (lf 1188963496369373188) (lf 1035951066443415563) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 6644129827) (lf 8043735291414593568844) (lf 6644129827) (lf 6644129827)) (node (lf 1777861) (lf 1130525563669954602) (lf 1777861) (lf 1777861)) (node (lf 60480320782378) (lf 1071950177185087530) (lf 60480320782378) (lf 60480320782378))) (node (node (lf 1450129) (lf 8486457120597125791768) (lf 1450129) (lf 1450129)) (node (lf 90068884478223274941366282) (lf 1035953265735155812) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 16175079631) (lf 1130534361910591562) (lf 16175079631) (lf 16175079631)) (lf 991336)) (node (node (lf 18143619768329) (lf 8486511165991677591580) (lf 18143619768329) (lf 18143619768329)) (node (lf 16174686383) (lf 134699570495500) (lf 16174686383) (lf 16174686383)) (node (lf 14564368537) (lf 675616914617319436) (lf 14564368537) (lf 14564368537)) (lf 3277079)) (node (node (lf 88521223348365) (lf 8855274923874838855732) (lf 88521223348365) (lf 88521223348365)) (node (lf 1564735) (lf 137999044902938) (lf 1564735) (lf 1564735)) (node (lf 123710025212065) (lf 101165136936982) (lf 123710025212065) (lf 123710025212065)) (lf 1080947480969019399)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1008905281637974068) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10805829787) (lf 8855419039062914973748) (lf 10805829787) (lf 10805829787)) (node (lf 140750240546976) (lf 1103473179177041956) (lf 140750240546976) (lf 140750240546976)) (node (lf 15504007331) (lf 855785095008075808) (lf 15504007331) (lf 15504007331))) (node (node (lf 112710479093893) (lf 136348502524010) (lf 112710479093893) (lf 112710479093893)) (node (lf 12148056227) (lf 8265123246295321624660) (lf 12148056227) (lf 12148056227)) (node (lf 120410416439491) (lf 1103512762401538096) (lf 120410416439491) (lf 120410416439491)) (node (lf 1080995317645164718) (lf 972888576092618822) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 29139004465171) (lf 1080947480969691160) (lf 29139004465171) (lf 29139004465171)) (node (lf 97318390292621) (lf 1130493675550572552) (lf 97318390292621) (lf 97318390292621)) (node (lf 14295916739) (lf 828744803935240200) (lf 14295916739) (lf 14295916739)) (lf 1153058959936815324)) (node (node (lf 119307817394313) (lf 8855247897879028072492) (lf 119307817394313) (lf 119307817394313)) (node (lf 12550824099) (lf 1130525562193559572) (lf 12550824099) (lf 12550824099)) (node (lf 50033282596890) (lf 5903633724897170210836) (lf 50033282596890) (lf 50033282596890)) (lf 3195179))) (node (node (node (lf 4630585349) (lf 1008918475777507404) (lf 4630585349) (lf 4630585349)) (node (lf 87046200935750735069642768) (lf 9150666023434607001652) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 1613893) (lf 1130534359360454692) (lf 1613893) (lf 1613893)) (node (lf 1892455) (lf 855785095276511268) (lf 1892455) (lf 1892455))) (node (node (lf 81605370723245044590002182) (lf 8043555118842196099096) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 10847144907794593103878) (lf 8855473099850629562452) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 130305886871749) (lf 138001460543550) (lf 130305886871749) (lf 130305886871749)) (lf 811059)) (node (node (lf 86321931657349) (lf 8412526031313100505116) (lf 86321931657349) (lf 86321931657349)) (node (lf 7449485359) (lf 1103503963624030216) (lf 7449485359) (lf 7449485359)) (node (lf 119311307415701) (lf 828753600028393480) (lf 119311307415701) (lf 119311307415701)) (lf 3227907)) (node (node (lf 85232590957989897410068490) (lf 8855392013067104190508) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 4228177943) (lf 1103489670912180246) (lf 4228177943) (lf 4228177943)) (node (lf 14832853149) (lf 7453277320681902964756) (lf 14832853149) (lf 14832853149)) (lf 3342663))) (node (node (node (lf 1105927) (lf 1117009264881107028) (lf 1105927) (lf 1105927)) (node (lf 15100813465) (lf 8855446063959214129210) (lf 15100813465) (lf 15100813465)) (node (lf 14295801989) (lf 1103512761730449446) (lf 14295801989) (lf 14295801989)) (node (lf 62129454243941) (lf 909818391173873702) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 2214731785) (lf 7822257240352062128152) (lf 2214731785) (lf 2214731785)) (node (lf 101166882275492) (lf 1117012562409242714) (lf 101166882275492) (lf 101166882275492)) (node (lf 7449731143) (lf 138002265882694) (lf 7449731143) (lf 7449731143)) (lf 1859763)) (node (node (lf 1237015) (lf 8265096193911231774748) (lf 1237015) (lf 1237015)) (node (lf 16040583343) (lf 1130496974353940492) (lf 16040583343) (lf 16040583343)) (node (lf 135254830104726) (lf 6124985642184786214924) (lf 135254830104726) (lf 135254830104726)) (lf 3260685)) (node (node (lf 18143888236565) (lf 8855473077860397006892) (lf 18143888236565) (lf 18143888236565)) (node (lf 34088820293674) (lf 1103478676064174106) (lf 34088820293674) (lf 34088820293674)) (node (lf 15101321423) (lf 738672806958759958) (lf 15101321423) (lf 15101321423)) (lf 702645113813434392))) (node (node (node (lf 1253513) (lf 1080987064931844192) (lf 1253513) (lf 1253513)) (node (lf 15235063971) (lf 954875278302806092) (lf 15235063971) (lf 15235063971)) (node (lf 14497120392) (lf 1130534359763107882) (lf 14497120392) (lf 14497120392)) (node (lf 16175177901) (lf 1071957878195994672) (lf 16175177901) (lf 16175177901))) (node (node (lf 5570207763) (lf 8412697165899917639704) (lf 5570207763) (lf 5570207763)) (node (lf 102815948431523) (lf 1117018059967381604) (lf 102815948431523) (lf 102815948431523)) (node (lf 16175079629) (lf 134705073422430) (lf 16175079629) (lf 16175079629)) (lf 1153058410315284696)) (node (node (lf 48930482233365) (lf 8486529180390187106332) (lf 48930482233365) (lf 48930482233365)) (node (lf 16174686381) (lf 1130488178797658132) (lf 16174686381) (lf 16174686381)) (node (lf 2040025) (lf 828753600296828940) (lf 2040025) (lf 2040025)) (lf 3277083)) (node (node (lf 720662262378037388) (lf 8412634130898297126964) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 516127) (lf 1130494776672829472) (lf 516127) (lf 516127)) (node (lf 15101305049) (lf 909809593067552790) (lf 15101305049) (lf 15101305049)) (lf 774704906874748956))))) (node (node (node (node (node (lf 90117) (lf 1116978478555529244) (lf 90117) (lf 90117)) (node (lf 1302559) (lf 8043735278220454035508) (lf 1302559) (lf 1302559)) (node (lf 12819308705) (lf 1103486373048336416) (lf 12819308705) (lf 12819308705)) (node (lf 1859683) (lf 1071939182069088278) (lf 1859683) (lf 1859683))) (node (node (lf 1155085) (lf 125353386131556) (lf 1155085) (lf 1155085)) (node (lf 15235113123) (lf 8486511192379956658252) (lf 15235113123) (lf 15235113123)) (node (lf 58829040083011) (lf 1103489672657010736) (lf 58829040083011) (lf 58829040083011)) (node (lf 1957999) (lf 104465953243198) (lf 1957999) (lf 1957999))) (node (node (lf 10403094675) (lf 8486511163792654336024) (lf 10403094675) (lf 10403094675)) (node (lf 102266125508770) (lf 1117024657037197418) (lf 102266125508770) (lf 102266125508770)) (node (lf 1974417) (lf 5460866824533992112136) (lf 1974417) (lf 1974417)) (lf 2056411)) (node (node (lf 101715094462613) (lf 8855473069064303984668) (lf 101715094462613) (lf 101715094462613)) (node (lf 1974449) (lf 1130494775867523092) (lf 1974449) (lf 1974449)) (node (lf 123709622493337) (lf 792710507210866700) (lf 123709622493337) (lf 123709622493337)) (lf 3293473))) (node (node (node (lf 1204359) (lf 1080962875676033076) (lf 1204359) (lf 1204359)) (node (lf 12819095707) (lf 8855446060660679245876) (lf 12819095707) (lf 12819095707)) (node (lf 5033730115) (lf 1130500274499485732) (lf 5033730115) (lf 5033730115)) (node (lf 57181383442500) (lf 909815090625691680) (lf 57181383442500) (lf 57181383442500))) (node (node (lf 918828891648401540) (lf 6641530511643681980440) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 12148121765) (lf 9150566961834990714964) (lf 12148121765) (lf 12148121765)) (node (lf 119860593516738) (lf 16845832262) (lf 119860593516738) (lf 119860593516738)) (node (lf 62129856913457) (lf 1071978764487606342) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 46732801155093) (lf 7822194192156302082076) (lf 46732801155093) (lf 46732801155093)) (node (lf 130304007577741) (lf 1130500272620437512) (lf 130304007577741) (lf 130304007577741)) (node (lf 14698569923) (lf 8781325793804024987656) (lf 14698569923) (lf 14698569923)) (lf 7382745150)) (node (node (lf 7969822190145161560200) (lf 7822338316140471222316) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 3557179412) (lf 1130488178931875862) (lf 3557179412) (lf 3557179412)) (node (lf 122610245066907) (lf 6272631656766815633428) (lf 122610245066907) (lf 122610245066907)) (lf 3211569))) (node (node (node (lf 4630814725) (lf 981901276059746388) (lf 4630814725) (lf 4630814725)) (node (lf 10805829789) (lf 8412670162993851039802) (lf 10805829789) (lf 10805829789)) (node (lf 11953940561512599404548) (lf 1103486373450989606) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 56631493189671) (lf 909817289648947236) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 1302663) (lf 8855211858086892765208) (lf 1302663) (lf 1302663)) (node (lf 11879637157) (lf 8486511200076538052698) (lf 11879637157) (lf 11879637157)) (node (lf 13758931085) (lf 134702925938750) (lf 13758931085) (lf 13758931085)) (lf 2007267)) (node (node (lf 117110136316053) (lf 8043618171436002656284) (lf 117110136316053) (lf 117110136316053)) (node (lf 7449468967) (lf 1103463281961631756) (lf 7449468967) (lf 7449468967)) (node (lf 9003002017000365523092) (lf 101164197134344) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3318163)) (node (node (lf 120409073885339) (lf 981879283881033772) (lf 120409073885339) (lf 120409073885339)) (node (lf 12416622745) (lf 1130514567211335702) (lf 12416622745) (lf 12416622745)) (node (lf 14832803997) (lf 882786897804951572) (lf 14832803997) (lf 14832803997)) (lf 3277145))) (node (node (node (lf 1122439) (lf 1035947767908483083) (lf 1122439) (lf 1122439)) (node (lf 2885984291) (lf 9150611983537613340730) (lf 2885984291) (lf 2885984291)) (node (lf 125908377182341) (lf 138001058709546) (lf 125908377182341) (lf 125908377182341)) (node (lf 1621361843598311524) (lf 101166478835754) (lf 1621361843598311524) (lf 1621361843598311524))) (node (node (lf 11879456909) (lf 9150422813661565763608) (lf 11879456909) (lf 11879456909)) (node (lf 1400875) (lf 9150612004428334268512) (lf 1400875) (lf 1400875)) (node (lf 14966972619) (lf 16845176902) (lf 14966972619) (lf 14966972619)) (lf 2007253)) (node (node (lf 10671562903) (lf 9150539909450900865052) (lf 10671562903) (lf 10671562903)) (node (lf 11216124826914795126800) (lf 1130507969470382092) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 66526963769369) (lf 7231790286609372577804) (lf 66526963769369) (lf 66526963769369)) (lf 3260687)) (node (node (lf 17594132414476) (lf 7527109350565335220276) (lf 17594132414476) (lf 17594132414476)) (node (lf 105015911276699) (lf 1130511268944838682) (lf 105015911276699) (lf 105015911276699)) (node (lf 1843297) (lf 7969759134248457289750) (lf 1843297) (lf 1843297)) (lf 1008889888475185176)))) (node (node (node (node (lf 548871) (lf 954857688062918700) (lf 548871) (lf 548871)) (node (lf 6375612447) (lf 954862084163272756) (lf 6375612447) (lf 6375612447)) (node (lf 17248542881) (lf 137999447277600) (lf 17248542881) (lf 17248542881)) (node (lf 7181459523) (lf 972862187813519386) (lf 7181459523) (lf 7181459523))) (node (node (lf 80999653353768227677749252) (lf 126450951569419) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 55528894275619) (lf 8855464088253328293964) (lf 55528894275619) (lf 55528894275619)) (node (lf 99739700883462732043010058) (lf 1130514568956166192) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 62129856897103) (lf 130854232637510) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 12013723795) (lf 8486529178191163850776) (lf 12013723795) (lf 12013723795)) (node (lf 26941055131661) (lf 1130484879457419272) (lf 26941055131661) (lf 26941055131661)) (node (lf 6107603027) (lf 7969660047360073564168) (lf 6107603027) (lf 6107603027)) (lf 2056413)) (node (node (lf 119307280507017) (lf 9150666010240467468316) (lf 119307280507017) (lf 119307280507017)) (node (lf 434227) (lf 134702523645972) (lf 434227) (lf 434227)) (node (lf 136904298930329) (lf 101164465848332) (lf 136904298930329) (lf 136904298930329)) (lf 3162407))) (node (node (node (lf 1597587) (lf 1035930175722176523) (lf 1597587) (lf 1597587)) (node (lf 14966841503) (lf 8855464075059188760628) (lf 14966841503) (lf 14966841503)) (node (lf 6644392003) (lf 137999715713060) (lf 6644392003) (lf 6644392003)) (node (lf 130307497681093) (lf 828753601907441700) (lf 130307497681093) (lf 130307497681093))) (node (node (lf 139271) (lf 8486204919017992585240) (lf 139271) (lf 139271)) (node (lf 15369412773) (lf 8855446078252865290324) (lf 15369412773) (lf 15369412773)) (node (lf 5167988748) (lf 138003608961118) (lf 5167988748) (lf 5167988748)) (node (lf 7584153648) (lf 1071978764487688286) (lf 7584153648) (lf 7584153648))) (node (node (lf 83418980732527781374738436) (lf 774704904928591900) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1062946280693907596) (lf 1130507969201946632) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 46734814781461) (lf 7969687068957837836296) (lf 46734814781461) (lf 46734814781461)) (lf 17248952545)) (node (node (lf 50029725442067) (lf 8855355984270085161004) (lf 50029725442067) (lf 50029725442067)) (node (lf 101716973625493) (lf 1103473178237517846) (lf 101716973625493) (lf 101716973625493)) (node (lf 9224371956933029675162) (lf 738671709728833556) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3350935))) (node (node (node (lf 13221568645) (lf 1008922871206674443) (lf 13221568645) (lf 13221568645)) (node (lf 88521223381137) (lf 8265123232001670463546) (lf 88521223381137) (lf 88521223381137)) (node (lf 15369543875) (lf 137999849930790) (lf 15369543875) (lf 15369543875)) (node (lf 135805726941351) (lf 855785095410728998) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 1695903) (lf 8043591147639215128600) (lf 1695903) (lf 1695903)) (node (lf 11879637129) (lf 1026940568922259546) (lf 11879637129) (lf 11879637129)) (node (lf 130305886822541) (lf 1130522266879852612) (lf 130305886822541) (lf 130305886822541)) (lf 2023651)) (node (node (lf 117110136283269) (lf 9150422815860589019164) (lf 117110136283269) (lf 117110136283269)) (node (lf 12819243183) (lf 1130488178260787212) (lf 12819243183) (lf 12819243183)) (node (lf 14967054487) (lf 7969903241739952013320) (lf 14967054487) (lf 14967054487)) (lf 3227913)) (node (node (lf 120409073868947) (lf 1008900881645305900) (lf 120409073868947) (lf 120409073868947)) (node (lf 1515673) (lf 137998776467478) (lf 1515673) (lf 1515673)) (node (lf 6510338139) (lf 1071938082557460500) (lf 6510338139) (lf 6510338139)) (lf 3211625))) (node (node (node (lf 9739988966106397196292) (lf 1117012562409111563) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 3422871587) (lf 1080966172667363386) (lf 3422871587) (lf 3422871587)) (node (lf 1468229558381068294) (lf 138000118366250) (lf 1468229558381068294) (lf 1468229558381068294)) (node (lf 58830516477995) (lf 8781505956480817807402) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 1187977) (lf 8043735262827291246616) (lf 1187977) (lf 1187977)) (node (lf 58827831877675) (lf 1080987063388291168) (lf 58827831877675) (lf 58827831877675)) (node (lf 15101190349) (lf 1130525565817438282) (lf 15101190349) (lf 15101190349)) (lf 2023655)) (node (node (lf 18143619768341) (lf 8855419025868775440412) (lf 18143619768341) (lf 18143619768341)) (node (lf 11879702701) (lf 137998105100300) (lf 11879702701) (lf 11879702701)) (node (lf 15101272277) (lf 8191020978444014092300) (lf 15101272277) (lf 15101272277)) (lf 3195157)) (node (node (lf 88521223397517) (lf 8412553066105004310580) (lf 88521223397517) (lf 88521223397517)) (node (lf 1126004372998078618) (lf 1130522264061280282) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 6510329888) (lf 882806692101259286) (lf 6510329888) (lf 6510329888)) (lf 1035911486239457304)))) (node (node (node (node (lf 286739) (lf 1116987274648551468) (lf 286739) (lf 286739)) (node (lf 4228112407) (lf 8412697181293080428596) (lf 4228112407) (lf 4228112407)) (node (lf 17248428193) (lf 134700912672800) (lf 17248428193) (lf 17248428193)) (node (lf 15369789635) (lf 828753601639006240) (lf 15369789635) (lf 15369789635))) (node (node (lf 95118293082253) (lf 1117019159478976523) (lf 95118293082253) (lf 95118293082253)) (node (lf 10773132750418740527108) (lf 9150621000632472748108) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 113813212455107) (lf 1130525564072607792) (lf 113813212455107) (lf 113813212455107)) (node (lf 132507192058031) (lf 909831583300108350) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 7748434236364146507923) (lf 1035911484293300248) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 24741830492172) (lf 1103469878763061256) (lf 24741830492172) (lf 24741830492172)) (node (lf 6107586579) (lf 6124994647185017716744) (lf 6107586579) (lf 6107586579)) (lf 2007277)) (node (node (lf 101715094446217) (lf 8412526040109193527340) (lf 101715094446217) (lf 101715094446217)) (node (lf 12550840499) (lf 1103489670777962516) (lf 12550840499) (lf 12550840499)) (node (lf 51683154083914) (lf 1071933684510670860) (lf 51683154083914) (lf 51683154083914)) (lf 3309863))) (node (node (node (lf 872488965) (lf 1116994971229945914) (lf 872488965) (lf 872488965)) (node (lf 53328528777241) (lf 9150620987438333214772) (lf 53328528777241) (lf 53328528777241)) (node (lf 14161633475) (lf 134701181108260) (lf 14161633475) (lf 14161633475)) (node (lf 1099004218327990436) (lf 7010555471708161441828) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 385055) (lf 6862963498122637312024) (lf 385055) (lf 385055)) (node (lf 125906229436549) (lf 8855464092651374805076) (lf 125906229436549) (lf 125906229436549)) (node (lf 14832738507) (lf 1103489673596534846) (lf 14832738507) (lf 14832738507)) (lf 17248952497)) (node (node (lf 99516339626131) (lf 7527082315773431414812) (lf 99516339626131) (lf 99516339626131)) (node (lf 3288719403) (lf 1130514566271811592) (lf 3288719403) (lf 3288719403)) (node (lf 46734747664404) (lf 7969732104954111623176) (lf 46734747664404) (lf 46734747664404)) (lf 3187075)) (node (node (lf 85231410240267290920763402) (lf 8412670155297269645356) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1098977826827436180) (lf 138001058545686) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 15101305051) (lf 828755799856988180) (lf 15101305051) (lf 15101305051)) (lf 3227975))) (node (node (node (lf 11074183301) (lf 1080980467862077524) (lf 11074183301) (lf 11074183301)) (node (lf 123705863938193) (lf 9150566947541339553850) (lf 123705863938193) (lf 123705863938193)) (node (lf 15369609413) (lf 1130525563401519142) (lf 15369609413) (lf 15369609413)) (node (lf 135255434215590) (lf 101166210678822) (lf 135255434215590) (lf 135255434215590))) (node (node (lf 1140957193) (lf 810731502924365848) (lf 1140957193) (lf 1140957193)) (node (lf 12416491657) (lf 8855473103149164445786) (lf 12416491657) (lf 12416491657)) (node (lf 6375989323) (lf 138001863475268) (lf 6375989323) (lf 6375989323)) (lf 2056403)) (node (node (lf 7822230218758660702340) (lf 918820093004709916) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 16040452267) (lf 1130493675819008012) (lf 16040452267) (lf 16040452267)) (node (lf 1108007568621060246) (lf 5682263784414951669772) (lf 1108007568621060246) (lf 1108007568621060246)) (lf 3178765)) (node (node (lf 981886983818403986) (lf 8855464070661142249516) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 1531963) (lf 1130493676758532122) (lf 1531963) (lf 1531963)) (node (lf 15101321435) (lf 828750302432985110) (lf 15101321435) (lf 15101321435)) (lf 3252619))) (node (node (node (lf 1188963496839159814) (lf 123152416636935) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 11208532131) (lf 8265096220299510841420) (lf 11208532131) (lf 11208532131)) (node (lf 1613961) (lf 134701583761450) (lf 1613961) (lf 1613961)) (node (lf 58830449360938) (lf 101166881488944) (lf 58830449360938) (lf 58830449360938))) (node (node (lf 1204243) (lf 954846691000483864) (lf 1204243) (lf 1204243)) (node (lf 90068884532267570048622602) (lf 8855473108646722584676) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 1843405) (lf 134704670769240) (lf 1843405) (lf 1843405)) (lf 991320)) (node (node (lf 48930482233367) (lf 1008892085552283676) (lf 48930482233367) (lf 48930482233367)) (node (lf 16174686383) (lf 1130534357749841932) (lf 16174686383) (lf 16174686383)) (node (lf 1843417) (lf 7010501415318493364236) (lf 1843417) (lf 1843417)) (lf 3162395)) (node (node (lf 121506840682645) (lf 9150422829054728552500) (lf 121506840682645) (lf 121506840682645)) (node (lf 4228341807) (lf 1130534358689366042) (lf 4228341807) (lf 4228341807)) (node (lf 15101321433) (lf 855766397270605846) (lf 15101321433) (lf 15101321433)) (lf 1080947482513244184)))) (node (node (node (node (lf 1106053) (lf 1026919680147488820) (lf 1106053) (lf 1106053)) (node (lf 10805829783) (lf 9150566944242804670516) (lf 10805829783) (lf 10805829783)) (node (lf 140750240481440) (lf 1130494776941264932) (lf 140750240481440) (lf 140750240481440)) (node (lf 1035953273856082082) (lf 882806692772347936) (lf 1035953273856082082) (lf 1035953273856082082))) (node (node (lf 112711552835717) (lf 136347495776267) (lf 112711552835717) (lf 112711552835717)) (node (lf 15369281699) (lf 8412697198885266473044) (lf 15369281699) (lf 15369281699)) (node (lf 981897982156300482) (lf 1130534360165761072) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 131957436039342) (lf 999910174259494982) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 46732801122323) (lf 1116976278525526040) (lf 46732801122323) (lf 46732801122323)) (node (lf 95119232770189) (lf 1103473177297993736) (lf 95119232770189) (lf 95119232770189)) (node (lf 14295916691) (lf 7010438362724686807048) (lf 14295916691) (lf 14295916691)) (lf 7449862207)) (node (node (lf 119309428072601) (lf 9150395803058917769260) (lf 119309428072601) (lf 119309428072601)) (node (lf 12550824083) (lf 134700107366420) (lf 12550824083) (lf 12550824083)) (node (lf 122610379350219) (lf 828744804740546580) (lf 122610379350219) (lf 122610379350219)) (lf 3244331))) (node (node (node (lf 1409392645) (lf 1035940071326973963) (lf 1409392645) (lf 1409392645)) (node (lf 10625756950164884652048) (lf 918836585679126586) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 46734412128323) (lf 1130496976098770982) (lf 46734412128323) (lf 46734412128323)) (node (lf 61029942616135) (lf 101166076182564) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 1187975) (lf 8264916047727113371672) (lf 1187975) (lf 1187975)) (node (lf 11745419427) (lf 9150621005030519259220) (lf 11745419427) (lf 11745419427)) (node (lf 112713566560397) (lf 1130514569895690302) (lf 112713566560397) (lf 112713566560397)) (lf 679987)) (node (node (lf 99516339658901) (lf 8486313007608072929308) (lf 99516339658901) (lf 99516339658901)) (node (lf 3154468903) (lf 1130525561388253192) (lf 3154468903) (lf 3154468903)) (node (lf 121510330671253) (lf 828755799051681800) (lf 121510330671253) (lf 121510330671253)) (lf 3252619)) (node (node (lf 102815008792731) (lf 9150539918246993887276) (lf 102815008792731) (lf 102815008792731)) (node (lf 4161159206) (lf 1130511268676403222) (lf 4161159206) (lf 4161159206)) (node (lf 15101305045) (lf 101165002440724) (lf 15101305045) (lf 15101305045)) (lf 3195211))) (node (node (node (lf 73735) (lf 1117009263874179083) (lf 73735) (lf 73735)) (node (lf 15100813457) (lf 9150593969139103825978) (lf 15100813457) (lf 15100813457)) (node (lf 15369543813) (lf 1130534359494672422) (lf 15369543813) (lf 15369543813)) (node (lf 66527500755045) (lf 8781559997477323096102) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 3288473609) (lf 8043618169236979400728) (lf 3288473609) (lf 3288473609)) (node (lf 96768164659336) (lf 9150666044325327929434) (lf 96768164659336) (lf 96768164659336)) (node (lf 7449862223) (lf 134704670638150) (lf 7449862223) (lf 7449862223)) (lf 1728691)) (node (node (lf 1677910035) (lf 8412670146501176623132) (lf 1677910035) (lf 1677910035)) (node (lf 8781505959783715651750) (lf 1103478675124649996) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1777753) (lf 6272559594774731063308) (lf 1777753) (lf 1777753)) (lf 3293453)) (node (node (lf 18143888236557) (lf 9150620983040286703660) (lf 18143888236557) (lf 18143888236557)) (node (lf 34088820293658) (lf 1130500273828397082) (lf 34088820293658) (lf 34088820293658)) (node (lf 15101321375) (lf 7969732112650693017622) (lf 15101321375) (lf 15101321375)) (lf 774702707851493400))) (node (node (node (lf 106507) (lf 1117015861950873696) (lf 106507) (lf 106507)) (node (lf 11476983971) (lf 8855392030659290234956) (lf 11476983971) (lf 11476983971)) (node (lf 1663051) (lf 134702523875376) (lf 1663051) (lf 1663051)) (node (lf 15906676941) (lf 909823886718713904) (lf 15906676941) (lf 15906676941))) (node (node (lf 1812127763) (lf 981868288764755992) (lf 1812127763) (lf 1812127763)) (node (lf 102816082649251) (lf 9150666049822886068324) (lf 102816082649251) (lf 102816082649251)) (node (lf 15101173905) (lf 138003608305758) (lf 15101173905) (lf 15101173905)) (lf 1153058410315284664)) (node (node (lf 48929945329673) (lf 1026906484061798428) (lf 48929945329673) (lf 48929945329673)) (node (lf 11879686289) (lf 1130491477332590612) (lf 11879686289) (lf 11879686289)) (node (lf 1777817) (lf 7969759128750899150860) (lf 1777817) (lf 1777817)) (lf 3178785)) (node (node (lf 990879889489084564) (lf 8486421107193269551156) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 12819325103) (lf 1130496975696117792) (lf 12819325103) (lf 12819325103)) (node (lf 15101304993) (lf 972859988790263830) (lf 15101304993) (lf 15101304993)) (lf 810733703893778460))))) (node (node (node (node (node (lf 155653) (lf 1116978477548142603) (lf 155653) (lf 155653)) (node (lf 2214846491) (lf 8265096207105371308084) (lf 2214846491) (lf 2214846491)) (node (lf 17248542905) (lf 1130507970812559392) (lf 17248542905) (lf 17248542905)) (node (lf 6913040483) (lf 855785094605422618) (lf 6913040483) (lf 6913040483))) (node (node (lf 42334217707533) (lf 1080989263955099748) (lf 42334217707533) (lf 42334217707533)) (node (lf 8338730055520019054755) (lf 1008918473831350348) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 58829979623499) (lf 1130511270421233712) (lf 58829979623499) (lf 58829979623499)) (node (lf 62129856929895) (lf 104465953521726) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 12013707411) (lf 1008889886529028120) (lf 12013707411) (lf 12013707411)) (node (lf 102266259726498) (lf 1103458883646619656) (lf 102266259726498) (lf 102266259726498)) (node (lf 16175079569) (lf 5534689829625983565832) (lf 16175079569) (lf 16175079569)) (lf 2056379)) (node (node (lf 119307280507029) (lf 9150620974244193681436) (lf 119307280507029) (lf 119307280507029)) (node (lf 16174686353) (lf 1130496974890811412) (lf 16174686353) (lf 16174686353)) (node (lf 14564368537) (lf 855785093665898508) (lf 14564368537) (lf 14564368537)) (lf 3178789))) (node (node (node (lf 1335431) (lf 1116991672695062580) (lf 1335431) (lf 1335431)) (node (lf 14966579355) (lf 9150593965840568942644) (lf 14966579355) (lf 14966579355)) (node (lf 5570601027) (lf 138001058660388) (lf 5570601027) (lf 5570601027)) (node (lf 57181383442468) (lf 87967910117408) (lf 57181383442468) (lf 57181383442468))) (node (node (lf 918828892453732493) (lf 7526974227183351070744) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 11611185285) (lf 8412724220483030745172) (lf 11611185285) (lf 11611185285)) (node (lf 1679437) (lf 134703731900490) (lf 1679437) (lf 1679437)) (node (lf 7584202856) (lf 130849266532422) (lf 7584202856) (lf 7584202856))) (node (node (lf 29139004465157) (lf 8264916049926136627228) (lf 29139004465157) (lf 29139004465157)) (node (lf 130303739076749) (lf 134702523547656) (lf 130303739076749) (lf 130303739076749)) (node (lf 14698569875) (lf 828747002958528520) (lf 14698569875) (lf 14698569875)) (lf 17249018097)) (node (node (lf 1269787) (lf 8265060173910305767468) (lf 1269787) (lf 1269787)) (node (lf 29140413874196) (lf 1103469879702585366) (lf 29140413874196) (lf 29140413874196)) (node (lf 122610245001371) (lf 6493992585651732906004) (lf 122610245001371) (lf 122610245001371)) (lf 3244337))) (node (node (node (lf 9463472261) (lf 981901273039798283) (lf 9463472261) (lf 9463472261)) (node (lf 123705863954589) (lf 954865382698156090) (lf 123705863954589) (lf 123705863954589)) (node (lf 11953940565910645915652) (lf 1130507971215212582) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 61029808136231) (lf 972867685371658276) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1433735) (lf 9150359763266782461976) (lf 1433735) (lf 1433735)) (node (lf 12416508069) (lf 1008926170412744794) (lf 12416508069) (lf 12416508069)) (node (lf 14832738445) (lf 138001460822078) (lf 14832738445) (lf 14832738445)) (lf 2007251)) (node (node (lf 99516339626117) (lf 8264979100320919928860) (lf 99516339626117) (lf 99516339626117)) (node (lf 7449600047) (lf 1130484879725854732) (lf 7449600047) (lf 7449600047)) (node (lf 9003002018649834291348) (lf 972878683709308936) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3350935)) (node (node (lf 102815008776339) (lf 8855419034664868462636) (lf 102815008776339) (lf 102815008776339)) (node (lf 12416622745) (lf 1130522263792844822) (lf 12416622745) (lf 12416622745)) (node (lf 14832738461) (lf 8781532965983954173972) (lf 14832738461) (lf 14832738461)) (lf 3277151))) (node (node (node (lf 1237127) (lf 119855827992666) (lf 1237127) (lf 1237127)) (node (lf 3422855203) (lf 1035930175990972474) (lf 3422855203) (lf 3422855203)) (node (lf 8412670172895966150788) (lf 1130507971483648042) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1621361844068098148) (lf 972878685991010346) (lf 1621361844068098148) (lf 1621361844068098148))) (node (node (lf 1187981) (lf 8412634115505134338072) (lf 1187981) (lf 1187981)) (node (lf 32438747504683) (lf 1035951066711900256) (lf 32438747504683) (lf 32438747504683)) (node (lf 16040714443) (lf 134706147213382) (lf 16040714443) (lf 16040714443)) (lf 2007221)) (node (node (lf 10671546515) (lf 8412697168098940895260) (lf 10671546515) (lf 10671546515)) (node (lf 1369155862660497424) (lf 1103489670241091596) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 1549304248956297300) (lf 666609715362562060) (lf 1549304248956297300) (lf 1549304248956297300)) (lf 3293455)) (node (node (lf 15944663597068) (lf 7822257255745224917044) (lf 15944663597068) (lf 15944663597068)) (node (lf 105015911211163) (lf 137999044624410) (lf 105015911211163) (lf 105015911211163)) (node (lf 53332690018337) (lf 792716002487304214) (lf 53332690018337) (lf 53332690018337)) (lf 1026904284635267079)))) (node (node (node (node (lf 155659) (lf 981879282806915079) (lf 155659) (lf 155659)) (node (lf 2080595991) (lf 8855392017465150701620) (lf 2080595991) (lf 2080595991)) (node (lf 12416589985) (lf 1130514567882424352) (lf 12416589985) (lf 12416589985)) (node (lf 7181459491) (lf 1071941381092065306) (lf 7181459491) (lf 7181459491))) (node (node (lf 81000833945388945089052676) (lf 1080990363466727526) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 29140078338053) (lf 9150611993433217990732) (lf 29140078338053) (lf 29140078338053)) (node (lf 99740291179273090748661770) (lf 1103500667773452336) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7449960551) (lf 111063023288394) (lf 7449960551) (lf 7449960551))) (node (node (lf 14161207443) (lf 1026904285038542872) (lf 14161207443) (lf 14161207443)) (node (lf 24741897609229) (lf 1103464381204840456) (lf 24741897609229) (lf 24741897609229)) (node (lf 5704933443) (lf 5682272789415183171592) (lf 5704933443) (lf 5704933443)) (lf 2105589)) (node (node (lf 119309428007063) (lf 7527082324569524437036) (lf 119309428007063) (lf 119309428007063)) (node (lf 3959857203) (lf 138001058529300) (lf 3959857203) (lf 3959857203)) (node (lf 1794139) (lf 1071957875780075532) (lf 1794139) (lf 1794139)) (lf 3211559))) (node (node (node (lf 1597603) (lf 102261695397895) (lf 1597603) (lf 1597603)) (node (lf 8191210140627843104918) (lf 9150611980239078457396) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 13624713411) (lf 1130514568150859812) (lf 13624713411) (lf 13624713411)) (node (lf 130307497435301) (lf 7969741127546529169444) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 253969) (lf 8855139800492854706200) (lf 253969) (lf 253969)) (node (lf 15369281669) (lf 9150593983432754987092) (lf 15369281669) (lf 15369281669)) (node (lf 42336164282380) (lf 16443179112) (lf 42336164282380) (lf 42336164282380)) (lf 17248952559)) (node (node (lf 86321931657363) (lf 8855211860285916020764) (lf 86321931657363) (lf 86321931657363)) (node (lf 1062944631225090188) (lf 1103489669972656136) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 48933972254741) (lf 828750301493461000) (lf 48933972254741) (lf 48933972254741)) (lf 2105585)) (node (node (lf 50031738724379) (lf 9150503889449974857772) (lf 50031738724379) (lf 50031738724379)) (node (lf 1098979476296319140) (lf 1130494776001740822) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 9224371956933029609626) (lf 828753600833699860) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3178821))) (node (node (node (lf 10000375941) (lf 1026937272333533268) (lf 10000375941) (lf 10000375941)) (node (lf 10805813401) (lf 8412697184591615311930) (lf 10805813401) (lf 10805813401)) (node (lf 125907840311491) (lf 1130514568285077542) (lf 125907840311491) (lf 125907840311491)) (node (lf 135255904018658) (lf 882806693175001126) (lf 135255904018658) (lf 135255904018658))) (node (node (lf 1695919) (lf 8264952076524132401176) (lf 1695919) (lf 1695919)) (node (lf 12416508041) (lf 8855464095949909688410) (lf 12416508041) (lf 12416508041)) (node (lf 8707854107422429315212) (lf 1103503967650562116) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 2023635)) (node (node (lf 6641530511650192507012) (lf 8265060165114212745244) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 16040468655) (lf 1103469879031496716) (lf 16040468655) (lf 16040468655)) (node (lf 16577667223) (lf 972852293282758664) (lf 16577667223) (lf 16577667223)) (lf 3260681)) (node (node (lf 837756402579759250) (lf 8855446056262632734764) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 2039993) (lf 1130534358420930582) (lf 2039993) (lf 2039993)) (node (lf 6510338127) (lf 828747003898052630) (lf 6510338127) (lf 6510338127)) (lf 3309929))) (node (node (node (lf 9739988966106397196292) (lf 1026943869403299936) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 6644097059) (lf 1116994970223198266) (lf 6644097059) (lf 6644097059)) (node (lf 1468229558850871302) (lf 1130514568553513002) (lf 1468229558850871302) (lf 1468229558850871302)) (node (lf 60480320979018) (lf 909820588183830570) (lf 60480320979018) (lf 60480320979018))) (node (node (lf 11879587985) (lf 8265096191712208519192) (lf 11879587985) (lf 11879587985)) (node (lf 58827831894059) (lf 1117015860944126048) (lf 58827831894059) (lf 58827831894059)) (node (lf 1843407) (lf 134703731245130) (lf 1843407) (lf 1843407)) (lf 2039929)) (node (node (lf 13745439023113) (lf 9150566931048665137180) (lf 13745439023113) (lf 13745439023113)) (node (lf 132503030849709) (lf 1130514566540247052) (lf 132503030849709) (lf 132503030849709)) (node (lf 1777877) (lf 666609717644263436) (lf 1777877) (lf 1777877)) (lf 3162391)) (node (node (lf 121506840682651) (lf 8486340042399976734772) (lf 121506840682651) (lf 121506840682651)) (node (lf 1126004372998013082) (lf 1130525562596212762) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 6510280736) (lf 101165136658454) (lf 6510280736) (lf 6510280736)) (lf 1035911484024225803)))) (node (node (node (node (lf 548883) (lf 1116987273641295883) (lf 548883) (lf 548883)) (node (lf 6375596055) (lf 8486484157588052852788) (lf 6375596055) (lf 6375596055)) (node (lf 104465954111648) (lf 137999447556128) (lf 104465954111648) (lf 104465954111648)) (node (lf 15369789603) (lf 747685506053357600) (lf 15369789603) (lf 15369789603))) (node (node (lf 112710479126669) (lf 131950455947370) (lf 112710479126669) (lf 112710479126669)) (node (lf 10773348923200854310916) (lf 1117004865827848268) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 120410416455883) (lf 134701986414640) (lf 120410416455883) (lf 120410416455883)) (node (lf 131957436235982) (lf 909834881834991684) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 1220629) (lf 8855473066865280729112) (lf 1220629) (lf 1220629)) (node (lf 26391299260428) (lf 1130491476527284232) (lf 26391299260428) (lf 26391299260428)) (node (lf 1745107) (lf 6272568599774962565128) (lf 1745107) (lf 1745107)) (lf 2007261)) (node (node (lf 119309428007061) (lf 8486313016404165951532) (lf 119309428007061) (lf 119309428007061)) (node (lf 12148170915) (lf 134700107087892) (lf 12148170915) (lf 12148170915)) (node (lf 51683154083866) (lf 8781559983183671934988) (lf 51683154083866) (lf 51683154083866)) (lf 3326247))) (node (node (node (lf 1409359877) (lf 1116994970222805003) (lf 1409359877) (lf 1409359877)) (node (lf 53328528777233) (lf 1080962874132480052) (lf 53328528777233) (lf 53328528777233)) (node (lf 15235375299) (lf 137999715991588) (lf 15235375299) (lf 15235375299)) (node (lf 9003074083391570215076) (lf 7969786163542802956324) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 647199) (lf 7527046284777389129752) (lf 647199) (lf 647199)) (node (lf 8412526040113556504708) (lf 9150611997831264501844) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 15906480331) (lf 1130511271360757822) (lf 15906480331) (lf 15906480331)) (lf 1153054011731837104)) (node (node (lf 117108525670547) (lf 7822230220953321111580) (lf 117108525670547) (lf 117108525670547)) (node (lf 3288719399) (lf 1103500665089097736) (lf 3288719399) (lf 3288719399)) (node (lf 48384216432660) (lf 6272640657369000624136) (lf 48384216432660) (lf 48384216432660)) (lf 3195139)) (node (node (lf 85232590831888008332066826) (lf 8486457131592242069548) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1098979476296204436) (lf 1103486372377247766) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 14832853205) (lf 7453250299084138692628) (lf 14832853205) (lf 14832853205)) (lf 3260743))) (node (node (node (lf 13221666949) (lf 1080980466318344203) (lf 13221666949) (lf 13221666949)) (node (lf 15100813469) (lf 8412724206189379584058) (lf 15100813469) (lf 15100813469)) (node (lf 13758931077) (lf 134701315325990) (lf 13758931077) (lf 13758931077)) (node (lf 135255904018598) (lf 1071957877524906022) (lf 135255904018598) (lf 135255904018598))) (node (node (lf 2214731789) (lf 8855247886883911794712) (lf 2214731789) (lf 2214731789)) (node (lf 12416589961) (lf 9150621008329054142554) (lf 12416589961) (lf 12416589961)) (node (lf 7449731147) (lf 1130534361507938372) (lf 7449731147) (lf 7449731147)) (lf 2056371)) (node (node (lf 7822230220957683957892) (lf 8855355975473992138780) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12819226791) (lf 1130494775330652172) (lf 12819226791) (lf 12819226791)) (node (lf 135254427451542) (lf 5903624713299868942348) (lf 135254427451542) (lf 135254427451542)) (lf 3195149)) (node (node (lf 981886983952621714) (lf 9150611975841031946284) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 34638576050203) (lf 1130494776270176282) (lf 34638576050203) (lf 34638576050203)) (node (lf 123710025195727) (lf 7969714098252183502870) (lf 123710025195727) (lf 123710025195727)) (lf 3187075))) (node (node (node (lf 1122437) (lf 123154362876000) (lf 1122437) (lf 1122437)) (node (lf 11476967587) (lf 8412670172889455689804) (lf 11476967587) (lf 11476967587)) (node (lf 14564237449) (lf 138000118644778) (lf 14564237449) (lf 14564237449)) (node (lf 16175177957) (lf 972878686393663536) (lf 16175177957) (lf 16175177957))) (node (node (lf 1543675923) (lf 8855392002071987912728) (lf 1543675923) (lf 1543675923)) (node (lf 90068884532267569981440010) (lf 9150621013826612281444) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1974477) (lf 138003205652568) (lf 1974477) (lf 1974477)) (lf 8121024600)) (node (node (lf 48929945346057) (lf 8855446047466539712540) (lf 48929945346057) (lf 48929945346057)) (node (lf 1450157) (lf 1103464382010146836) (lf 1450157) (lf 1450157)) (node (lf 16711950553) (lf 7969732107153134878732) (lf 16711950553) (lf 16711950553)) (lf 3195163)) (node (node (lf 121506840682637) (lf 7822338320538517733428) (lf 121506840682637) (lf 121506840682637)) (node (lf 516155) (lf 1130493677161185312) (lf 516155) (lf 516155)) (node (lf 123710025179297) (lf 7969849206241004863510) (lf 123710025179297) (lf 123710025179297)) (lf 1116976278524854279)))) (node (node (node (node (lf 1204357) (lf 1035926879402246196) (lf 1204357) (lf 1204357)) (node (lf 12819112095) (lf 8412724202890844700724) (lf 12819112095) (lf 12819112095)) (node (lf 140749837828256) (lf 1103475378200330276) (lf 140749837828256) (lf 140749837828256)) (node (lf 1876069) (lf 101165807747104) (lf 1876069) (lf 1876069))) (node (node (lf 112711552966797) (lf 1117024658043895920) (lf 112711552966797) (lf 112711552966797)) (node (lf 99517413499043) (lf 8486484175180238897236) (lf 99517413499043) (lf 99517413499043)) (node (lf 113263389532354) (lf 138001461477438) (lf 113263389532354) (lf 113263389532354)) (node (lf 1080995317645164718) (lf 111057654333510) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 29139004497941) (lf 9150666008041444212760) (lf 29139004497941) (lf 29139004497941)) (node (lf 130303739125925) (lf 1130494775062216712) (lf 130303739125925) (lf 130303739125925)) (node (lf 1794259) (lf 675614715594063880) (lf 1794259) (lf 1794259)) (lf 901214)) (node (node (lf 7969714099905612644488) (lf 8043618180232095678508) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 837768498751226002) (lf 137998642249748) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 122610379350171) (lf 7969669061156398088212) (lf 122610379350171) (lf 122610379350171)) (lf 3260715))) (node (node (node (lf 2483134469) (lf 1117004866834595916) (lf 2483134469) (lf 2483134469)) (node (lf 10625756950164884619280) (lf 9150503897146556252218) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 55531042086981) (lf 1103478676869480486) (lf 55531042086981) (lf 55531042086981)) (node (lf 61029942616103) (lf 972878685588357156) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 1302673) (lf 8412490000317058220056) (lf 1302673) (lf 1302673)) (node (lf 15503515811) (lf 1080980466318524500) (lf 15503515811) (lf 15503515811)) (node (lf 130305886871693) (lf 1130522266477199422) (lf 130305886871693) (lf 130305886871693)) (lf 6577340466)) (node (node (lf 117108525703317) (lf 810733701947621404) (lf 117108525703317) (lf 117108525703317)) (node (lf 4228243499) (lf 134699302060040) (lf 4228243499) (lf 4228243499)) (node (lf 9003002018649834406084) (lf 7969786148149640167432) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3260675)) (node (node (lf 120407194837147) (lf 8265123224305089069100) (lf 120407194837147) (lf 120407194837147)) (node (lf 4161159190) (lf 134700241305622) (lf 4161159190) (lf 4161159190)) (node (lf 15101305037) (lf 972878684514615316) (lf 15101305037) (lf 15101305037)) (lf 3260747))) (node (node (node (lf 188423) (lf 1008926172358901850) (lf 188423) (lf 188423)) (node (lf 8264866511433774596240) (lf 8486529196882861523002) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 125908377247941) (lf 1103478677137915946) (lf 125908377247941) (lf 125908377247941)) (node (lf 66528037642343) (lf 7969786166841337839658) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 3288604689) (lf 8264979098121896673304) (lf 3288604689) (lf 3288604689)) (node (lf 101166211170440) (lf 8486529217773582450784) (lf 101166211170440) (lf 101166211170440)) (node (lf 1695947) (lf 138003205521478) (lf 1695947) (lf 1695947)) (lf 9224480056518695862450)) (node (node (lf 2080579607) (lf 8486457122796149047324) (lf 2080579607) (lf 2080579607)) (node (lf 1450033) (lf 1130500272888872972) (lf 1450033) (lf 1450033)) (node (lf 66526963769429) (lf 6493920523659648335884) (lf 66526963769429) (lf 66526963769429)) (lf 3162383)) (node (node (lf 15944730714125) (lf 1080958476085968940) (lf 15944730714125) (lf 15944730714125)) (node (lf 34088820228122) (lf 134702523695130) (lf 34088820228122) (lf 34088820228122)) (node (lf 14967070927) (lf 828753600967917590) (lf 14967070927) (lf 14967070927)) (lf 810731504870522904))) (node (node (node (lf 221195) (lf 1117015860944044043) (lf 221195) (lf 221195)) (node (lf 12013854883) (lf 9150539935839179931724) (lf 12013854883) (lf 12013854883)) (node (lf 50033081294923) (lf 138001058758704) (lf 50033081294923) (lf 50033081294923)) (node (lf 15906676909) (lf 972874282441424944) (lf 15906676909) (lf 15906676909))) (node (node (lf 3422773267) (lf 8855419023669752184856) (lf 3422773267) (lf 3422773267)) (node (lf 837765199746654370) (lf 1080990361923174502) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 16174915729) (lf 1130534363252768862) (lf 16174915729) (lf 16174915729)) (lf 9445854497302812229816)) (node (node (lf 48930482233353) (lf 8855464061865049227292) (lf 48930482233353) (lf 48930482233353)) (node (lf 16174686381) (lf 1103472078591655956) (lf 16174686381) (lf 16174686381)) (node (lf 16711884953) (lf 765688909446594572) (lf 16711884953) (lf 16711884953)) (lf 3211553)) (node (node (lf 990879889489084556) (lf 918833287144243252) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 12819325087) (lf 1103478676466827296) (lf 12819325087) (lf 12819325087)) (node (lf 17248821465) (lf 999881586957139990) (lf 17248821465) (lf 17248821465)) (lf 954848891969896476))))) (node (node (node (node (node (lf 286725) (lf 837764092583575559) (lf 286725) (lf 286725)) (node (lf 2214846487) (lf 8412670159695316156468) (lf 2214846487) (lf 2214846487)) (node (lf 12819243169) (lf 1103489671583268896) (lf 12819243169) (lf 12819243169)) (node (lf 7181475939) (lf 972878684917268506) (lf 7181475939) (lf 7181475939))) (node (node (lf 42333143932933) (lf 1117018060974129252) (lf 42333143932933) (lf 42333143932933)) (node (lf 1351717) (lf 9150593979034708475980) (lf 1351717) (lf 1351717)) (node (lf 58829979639883) (lf 134701986136112) (lf 58829979639883) (lf 58829979639883)) (node (lf 7584211051) (lf 111063023042630) (lf 7584211051) (lf 7584211051))) (node (node (lf 14161191059) (lf 8855446045267516456984) (lf 14161191059) (lf 14161191059)) (node (lf 1417261) (lf 1130480481410842632) (lf 1417261) (lf 1417261)) (node (lf 1080987069697327248) (lf 5903624711100845686792) (lf 1080987069697327248) (lf 1080987069697327248)) (lf 2105595)) (node (node (lf 88520954929289) (lf 1080949679992946716) (lf 88520954929289) (lf 88520954929289)) (node (lf 16174686353) (lf 1103478675661520916) (lf 16174686353) (lf 16174686353)) (node (lf 16711950553) (lf 101164465569804) (lf 16711950553) (lf 16711950553)) (lf 3195173))) (node (node (node (lf 1597575) (lf 1116991671687872523) (lf 1597575) (lf 1597575)) (node (lf 12819095703) (lf 8486529193584326639668) (lf 12819095703) (lf 12819095703)) (node (lf 5033746499) (lf 1130507971080994852) (lf 5033746499) (lf 5033746499)) (node (lf 55531914428452) (lf 1071944679626948640) (lf 55531914428452) (lf 55531914428452))) (node (node (lf 918828892453707908) (lf 8264843990133075312664) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 15369347237) (lf 8486511196778003169364) (lf 15369347237) (lf 15369347237)) (node (lf 42336231399437) (lf 138002266783818) (lf 42336231399437) (lf 42336231399437)) (node (lf 62129789796400) (lf 1071967769371410506) (lf 62129789796400) (lf 62129789796400))) (node (node (lf 46732801187861) (lf 8412490002516081475612) (lf 46732801187861) (lf 46732801187861)) (node (lf 792728653582860428) (lf 138001058430984) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1744981) (lf 7010456377123196321800) (lf 1744981) (lf 1744981)) (lf 17249018081)) (node (node (lf 50029859676187) (lf 8412634126500250615852) (lf 50029859676187) (lf 50029859676187)) (node (lf 3557064724) (lf 1130491477466808342) (lf 3557064724) (lf 3557064724)) (node (lf 120410684874907) (lf 828752501322055700) (lf 120410684874907) (lf 120410684874907)) (lf 3260721))) (node (node (node (lf 10000343173) (lf 1008922871206674439) (lf 10000343173) (lf 10000343173)) (node (lf 10805829785) (lf 8855392020763685584954) (lf 10805829785) (lf 10805829785)) (node (lf 13758931139) (lf 1130511269750145062) (lf 13758931139) (lf 13758931139)) (node (lf 495453140528414790) (lf 1071946878650204196) (lf 495453140528414790) (lf 495453140528414790))) (node (node (lf 1695879) (lf 7527082313574408159256) (lf 1695879) (lf 1695879)) (node (lf 11208532105) (lf 9150593986731289870426) (lf 11208532105) (lf 11208532105)) (node (lf 15906480269) (lf 1130534361105285182) (lf 15906480269) (lf 15906480269)) (lf 2007219)) (node (node (lf 117108525670533) (lf 8412553052910864777244) (lf 117108525670533) (lf 117108525670533)) (node (lf 11879702699) (lf 1130485979237498892) (lf 11879702699) (lf 11879702699)) (node (lf 14564352151) (lf 101164197412872) (lf 14564352151) (lf 14564352151)) (lf 3178761)) (node (node (lf 120407194820755) (lf 9150566939844758159404) (lf 120407194820755) (lf 120407194820755)) (node (lf 16711622837) (lf 1130525562327777302) (lf 16711622837) (lf 16711622837)) (node (lf 8265136760400524181660) (lf 909808493555925012) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 3318163))) (node (node (node (lf 1368199) (lf 1117012562409111559) (lf 1368199) (lf 1368199)) (node (lf 6644080675) (lf 8855473085556978401338) (lf 6644080675) (lf 6644080675)) (node (lf 1468216364241534982) (lf 1130511270018580522) (lf 1468216364241534982) (lf 1468216364241534982)) (node (lf 61030076801099) (lf 101166479114282) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 10805715081) (lf 8855355973274968883224) (lf 10805715081) (lf 10805715081)) (node (lf 58827026571307) (lf 8855473106447699329120) (lf 58827026571307) (lf 58827026571307)) (node (lf 16040845519) (lf 138004682096710) (lf 16040845519) (lf 16040845519)) (lf 16712130791)) (node (node (lf 711652314142883974) (lf 8486484144393913319452) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 1369155862660481040) (lf 1130511268005314572) (lf 1369155862660481040) (lf 1369155862660481040)) (node (lf 1549291054346960920) (lf 7453151215494289850380) (lf 1549291054346960920) (lf 1549291054346960920)) (lf 3326223)) (node (node (lf 17594132365324) (lf 8043618184630142189620) (lf 17594132365324) (lf 17594132365324)) (node (lf 102816351084699) (lf 1103492969715548186) (lf 102816351084699) (lf 102816351084699)) (node (lf 6510329944) (lf 7969786155846221561878) (lf 6510329944) (lf 6510329944)) (lf 1026904286984699928)))) (node (node (node (node (lf 286731) (lf 1008900883591462956) (lf 286731) (lf 286731)) (node (lf 4228112411) (lf 9150539922645040398388) (lf 4228112411) (lf 4228112411)) (node (lf 17248493745) (lf 1130522264463933472) (lf 17248493745) (lf 17248493745)) (node (lf 106993846205060452603936802) (lf 828752502127362080) (lf 106993846205060452603936802) (lf 106993846205060452603936802))) (node (node (lf 81000834017446539126980612) (lf 1080990361923141643) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 55528894341157) (lf 1035940071595622476) (lf 55528894341157) (lf 55528894341157)) (node (lf 99740291233317385855918090) (lf 1130522265537675312) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 7449960527) (lf 1071975470918910040) (lf 7449960527) (lf 7449960527))) (node (node (lf 12013756563) (lf 8855464059666025971736) (lf 12013756563) (lf 12013756563)) (node (lf 26941055082509) (lf 1130485978969063432) (lf 26941055082509) (lf 26941055082509)) (node (lf 5704933395) (lf 5903633718300100444168) (lf 5704933395) (lf 5704933395)) (lf 2105581)) (node (node (lf 101715631349909) (lf 7822230229749414133804) (lf 101715631349909) (lf 101715631349909)) (node (lf 3557187603) (lf 1103486372243030036) (lf 3557187603) (lf 3557187603)) (node (lf 52232909840411) (lf 909804095509413900) (lf 52232909840411) (lf 52232909840411)) (lf 3227943))) (node (node (node (lf 873787397950718084) (lf 102263641948218) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 1318945) (lf 1035926877456089140) (lf 1318945) (lf 1318945)) (node (lf 14161584323) (lf 1130522264732368932) (lf 14161584323) (lf 14161584323)) (node (lf 1099008066820260036) (lf 7969759141945038684196) (lf 1099008066820260036) (lf 1099008066820260036))) (node (node (lf 385041) (lf 9150287705672744402968) (lf 385041) (lf 385041)) (node (lf 99517413499013) (lf 8486529211176512684116) (lf 99517413499013) (lf 99517413499013)) (node (lf 5167939596) (lf 134706147819630) (lf 5167939596) (lf 5167939596)) (lf 16175194289)) (node (node (lf 99516071190675) (lf 9150359765465805717532) (lf 99516071190675) (lf 99516071190675)) (node (lf 1062946280693858444) (lf 134699301781512) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 48384216547396) (lf 7969714090555602108424) (lf 48384216547396) (lf 48384216547396)) (lf 2105569)) (node (node (lf 50031738740763) (lf 8043735273822407524396) (lf 50031738740763) (lf 50031738740763)) (node (lf 1098979476296319124) (lf 1130496975025029142) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 9224362949183415074970) (lf 747678908983590932) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3162439))) (node (node (node (lf 11074117765) (lf 1035944469373550603) (lf 11074117765) (lf 11074117765)) (node (lf 123705863938201) (lf 8486484160886587736122) (lf 123705863938201) (lf 123705863938201)) (node (lf 125908377182403) (lf 1103500667102363686) (lf 125908377182403) (lf 125908377182403)) (node (lf 1108016365720846502) (lf 101166210400294) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 927837191354318982) (lf 8412526029114077249560) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 12416589989) (lf 9150612001129799385178) (lf 12416589989) (lf 12416589989)) (node (lf 1695823) (lf 1130525565414785092) (lf 1695823) (lf 1695823)) (lf 2023603)) (node (node (lf 7822122132367603810436) (lf 8412634117704157593628) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 11745452199) (lf 1130491476795719692) (lf 11745452199) (lf 11745452199)) (node (lf 135254830153938) (lf 1071931485487693832) (lf 135254830153938) (lf 135254830153938)) (lf 3293449)) (node (node (lf 981871590655615122) (lf 9150593961442522431532) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 16711622809) (lf 1103469879971020826) (lf 16711622809) (lf 16711622809)) (node (lf 6376087631) (lf 7010456384819777716246) (lf 6376087631) (lf 6376087631)) (lf 3342697))) (node (node (node (lf 1188959098322862084) (lf 1035951068658057312) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 3422904355) (lf 9150666026733141884986) (lf 3422904355) (lf 3422904355)) (node (lf 12027736546106338197510) (lf 1130522265135022122) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 60480320978986) (lf 972870983906541610) (lf 60480320978986) (lf 60480320978986))) (node (node (lf 1319057) (lf 8412670144302153367576) (lf 1319057) (lf 1319057)) (node (lf 90067113590792198824411146) (lf 9150666047623862812768) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1974479) (lf 138002266128458) (lf 1974479) (lf 1974479)) (lf 8121024600)) (node (node (lf 48929945346069) (lf 8412724189696705167388) (lf 48929945346069) (lf 48929945346069)) (node (lf 1450159) (lf 1130525561656688652) (lf 1450159) (lf 1450159)) (node (lf 16711885013) (lf 8781316788803793485836) (lf 16711885013) (lf 16711885013)) (lf 3227927)) (node (node (lf 86322065875085) (lf 837768493851426868) (lf 86322065875085) (lf 86322065875085)) (node (lf 1126002723126591642) (lf 134700510019610) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 15101321437) (lf 972878684648833046) (lf 15101321437) (lf 15101321437)) (lf 83571944275992)))) (node (node (node (node (lf 548899) (lf 954862086109429812) (lf 548899) (lf 548899)) (node (lf 6375858207) (lf 981883681927544884) (lf 6375858207) (lf 6375858207)) (node (lf 140750240546992) (lf 1130534359092019232) (lf 140750240546992) (lf 140750240546992)) (node (lf 15504007363) (lf 828755800662294560) (lf 15504007363) (lf 15504007363))) (node (node (lf 95118293049477) (lf 136347495776263) (lf 95118293049477) (lf 95118293049477)) (node (lf 11611185315) (lf 9150666036628746534988) (lf 11611185315) (lf 11611185315)) (node (lf 120410282221763) (lf 138000521297968) (lf 120410282221763) (lf 120410282221763)) (node (lf 131957436235950) (lf 1071964470836527172) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 29138736029715) (lf 9150620972045170425880) (lf 29138736029715) (lf 29138736029715)) (node (lf 97318390292645) (lf 1103472077786349576) (lf 97318390292645) (lf 97318390292645)) (node (lf 14698586323) (lf 6493929528659879837704) (lf 14698586323) (lf 14698586323)) (lf 1941725)) (node (node (lf 101715631349897) (lf 810742498040643628) (lf 101715631349897) (lf 101715631349897)) (node (lf 12148170899) (lf 1130514567077117972) (lf 12148170899) (lf 12148170899)) (node (lf 51683154018330) (lf 8781623033578455236620) (lf 51683154018330) (lf 51683154018330)) (lf 3162411))) (node (node (node (lf 2483101701) (lf 954875280248963148) (lf 2483101701) (lf 2483101701)) (node (lf 10625473221738958618640) (lf 1116991671688314932) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 1017928978064244931) (lf 1103512761596231716) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 1099008066820014244) (lf 792723701350400036) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 647215) (lf 7822194189957278826520) (lf 647215) (lf 647215)) (node (lf 1368103) (lf 1035944469642133588) (lf 1368103) (lf 1368103)) (node (lf 13758980237) (lf 134702925660222) (lf 13758980237) (lf 13758980237)) (lf 811091)) (node (node (lf 117110136283283) (lf 8264952078723155656732) (lf 117110136283283) (lf 117110136283283)) (node (lf 4228259887) (lf 1130522262853320712) (lf 4228259887) (lf 4228259887)) (node (lf 117112149942421) (lf 6494001586253917896712) (lf 117112149942421) (lf 117112149942421)) (lf 3219847)) (node (node (lf 85232590957989897477251082) (lf 954857686116761644) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 4228276263) (lf 1130507970141470742) (lf 4228276263) (lf 4228276263)) (node (lf 14832853197) (lf 828759098391920660) (lf 14832853197) (lf 14832853197)) (lf 3293511))) (node (node (node (lf 13221798021) (lf 1117009263874179079) (lf 13221798021) (lf 13221798021)) (node (lf 10805780625) (lf 1008908578226700346) (lf 10805780625) (lf 10805780625)) (node (lf 15369674949) (lf 137999850209318) (lf 15369674949) (lf 15369674949)) (node (lf 1108016365720846502) (lf 909818389160575014) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 3288473613) (lf 9150395792063801491480) (lf 3288473613) (lf 3288473613)) (node (lf 828759099600830600) (lf 1080983764853407834) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 6375989319) (lf 134703730999366) (lf 6375989319) (lf 6375989319)) (lf 1859795)) (node (node (lf 7822230220957885309060) (lf 9150503880653881835548) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 16040452263) (lf 1103475376589717516) (lf 16040452263) (lf 16040452263)) (node (lf 135254830153878) (lf 6051198665889813790732) (lf 135254830153878) (lf 135254830153878)) (lf 3244301)) (node (node (lf 1286173) (lf 1035922479409578028) (lf 1286173) (lf 1286173)) (node (lf 32439015923739) (lf 1130496975293464602) (lf 32439015923739) (lf 32439015923739)) (node (lf 123710025195679) (lf 828752501456273430) (lf 123710025195679) (lf 123710025195679)) (lf 3219847))) (node (node (node (lf 1187977) (lf 123152416636939) (lf 1187977) (lf 1187977)) (node (lf 12013838499) (lf 8486457149184428113996) (lf 12013838499) (lf 12013838499)) (node (lf 1777801) (lf 1103512761998884906) (lf 1777801) (lf 1777801)) (node (lf 16175177933) (lf 101166881767472) (lf 16175177933) (lf 16175177933))) (node (node (lf 1812111379) (lf 9150539907251877609496) (lf 1812111379) (lf 1812111379)) (node (lf 102816082665643) (lf 1080989262411546724) (lf 102816082665643) (lf 102816082665643)) (node (lf 1679505) (lf 1103512765085892696) (lf 1679505) (lf 1679505)) (lf 141303956299993)) (node (node (lf 18143619751945) (lf 9150593952646429409308) (lf 18143619751945) (lf 18143619751945)) (node (lf 11879686289) (lf 1130485979774369812) (lf 11879686289) (lf 11879686289)) (node (lf 15101272217) (lf 738667311682322444) (lf 15101272217) (lf 15101272217)) (lf 3244315)) (node (node (lf 121506572181645) (lf 8265060178308352278580) (lf 121506572181645) (lf 121506572181645)) (node (lf 516143) (lf 1103473178908606496) (lf 516143) (lf 516143)) (node (lf 15101321377) (lf 855766399552307222) (lf 15101321377) (lf 15101321377)) (lf 1116976279532273688)))) (node (node (node (node (lf 1335429) (lf 1035926877187244043) (lf 1335429) (lf 1335429)) (node (lf 14966595743) (lf 8486511179185817124916) (lf 14966595743) (lf 14966595743)) (node (lf 1597507) (lf 1130496975964553252) (lf 1597507) (lf 1597507)) (node (lf 57731139264549) (lf 972878685319921696) (lf 57731139264549) (lf 57731139264549))) (node (node (lf 774704907479523460) (lf 1117024657037197323) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 125905692565667) (lf 981901274113589332) (lf 125905692565667) (lf 125905692565667)) (node (lf 119860593524939) (lf 134703329247300) (lf 119860593524939) (lf 119860593524939)) (node (lf 131407076245678) (lf 1071967769371164742) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 46731190542357) (lf 6641602571436743295004) (lf 46731190542357) (lf 46731190542357)) (node (lf 97318390243469) (lf 1130496974085505032) (lf 97318390243469) (lf 97318390243469)) (node (lf 1728707) (lf 7453160220494521352200) (lf 1728707) (lf 1728707)) (lf 901182)) (node (node (lf 7969822186296669536392) (lf 837764095804915756) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1482805) (lf 1103512760522489876) (lf 1482805) (lf 1482805)) (node (lf 121510733439179) (lf 828750302298767380) (lf 121510733439179) (lf 121510733439179)) (lf 3309867))) (node (node (node (lf 2483200005) (lf 1117004865827602443) (lf 2483200005) (lf 2483200005)) (node (lf 10625756950164750401552) (lf 8043735281518988918842) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 46734412128261) (lf 1130500274633703462) (lf 46734412128261) (lf 46734412128261)) (node (lf 57731273252903) (lf 101166076461092) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1433745) (lf 8486276976612030644248) (lf 1433745) (lf 1433745)) (node (lf 15503581351) (lf 1117009263874359380) (lf 15503581351) (lf 15503581351)) (node (lf 14832738501) (lf 1103503967247908926) (lf 14832738501) (lf 14832738501)) (lf 2023669)) (node (node (lf 99516071190661) (lf 8855247889082935050268) (lf 99516071190661) (lf 99516071190661)) (node (lf 7449468971) (lf 137997836943368) (lf 7449468971) (lf 7449468971)) (node (lf 9003002018649834406036) (lf 855785093397463048) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3285391)) (node (node (lf 102814874558611) (lf 8412697176895033917484) (lf 102814874558611) (lf 102814874558611)) (node (lf 3355754518) (lf 137998776188950) (lf 3355754518) (lf 3355754518)) (node (lf 15101304989) (lf 101165002719252) (lf 15101304989) (lf 15101304989)) (lf 3178841))) (node (node (node (lf 319495) (lf 1008926169741606923) (lf 319495) (lf 319495)) (node (lf 1335331) (lf 1026922976736215098) (lf 1335331) (lf 1335331)) (node (lf 117111747289221) (lf 1130500274902138922) (lf 117111747289221) (lf 117111747289221)) (node (lf 66528037642341) (lf 792726999885283370) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 9731940489) (lf 837753100688637976) (lf 9731940489) (lf 9731940489)) (node (lf 101166882275464) (lf 1026943867457142880) (lf 101166882275464) (lf 101166882275464)) (node (lf 1827023) (lf 138003608223814) (lf 1827023) (lf 1827023)) (lf 2040053)) (node (node (lf 10256524826167014998022) (lf 954848890023739420) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 1369121227842879504) (lf 134702523580428) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 53332287332377) (lf 828743704692031500) (lf 53332287332377) (lf 53332287332377)) (lf 3211535)) (node (node (lf 18143888187405) (lf 1116987273641803820) (lf 18143888187405) (lf 18143888187405)) (node (lf 32438948806682) (lf 138001058578458) (lf 32438948806682) (lf 32438948806682)) (node (lf 14967070879) (lf 7010510428015306260502) (lf 14967070879) (lf 14967070879)) (lf 918817895927611416))) (node (node (node (lf 352267) (lf 1035953267681312868) (lf 352267) (lf 352267)) (node (lf 15235080355) (lf 9150566957436944203852) (lf 15235080355) (lf 15235080355)) (node (lf 58829174317131) (lf 1103486374122078256) (lf 58829174317131) (lf 58829174317131)) (node (lf 15906480301) (lf 1071953475719970864) (lf 15906480301) (lf 15906480301))) (node (node (lf 5570256915) (lf 9150566928849641881624) (lf 5570256915) (lf 5570256915)) (node (lf 95669055742114) (lf 1117019159479009382) (lf 95669055742114) (lf 95669055742114)) (node (lf 1974497) (lf 134706147213416) (lf 1974497) (lf 1974497)) (lf 1121531563521802424)) (node (node (lf 88520954929301) (lf 9150611967044938924060) (lf 88520954929301) (lf 88520954929301)) (node (lf 132503030833297) (lf 1130493676355878932) (lf 132503030833297) (lf 132503030833297)) (node (lf 15101272277) (lf 7010555458514021908492) (lf 15101272277) (lf 15101272277)) (lf 3244321)) (node (node (lf 990878240020267148) (lf 8855355988668131672116) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 105015844126878) (lf 1130500274231050272) (lf 105015844126878) (lf 105015844126878)) (node (lf 17248821409) (lf 1071939182068809750) (lf 17248821409) (lf 17248821409)) (lf 1008892087498440732))))))
set_option maxRecDepth 524288 in
private def p36874 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1f4c3b74f9186aa3d727c7c76506c63e363a187a89f173e2c5f6821517453e2e1068211178d3e2600484689f0f0ce47a1805d00c22efa7c2c07d00fe2f5a7c1cbdb041a2ec27c0cbd7041a2eba7bfc1f11e713df63ea876c96ff075c0ec809f009a2dfa7bdc05d006e03640b88f6180d602e479fcf3f0e8d002e1aa800b00ce3d1e36886c90c9a0b024e1c21d0446089c115820318be2f5c5d78c7117f60ce403e805d09b6037405c875d0e661e8419c83650d4631d2172c7d10ef1002e0148f63005a007c38483550f7a0ca417387070e0a1c0c15e8f3307fe028c04f80cb040608ac113821d094a075c251841d059a1ad400582e517622ea45d18bc3178e0c24334858f13850b9602e8f470cd20b944ee868913ad0b9633484d50e060b941848bd3186230d42c786a315ad0b965ff8bdb1646324c0b880d905c9002e0058bae9e8f0cfc03f8c8b185a3034675830901ba136c7a1400b97f6317c5eb8c7118da037419c807d01f6136c2c7800a8f7b1c147bd42e78e121c1417387bd1e8e0d547b083291ef709ec1824f498c7211ba7a3c7bd05ce1c243828f4904063d1c60b840706523de61a883fe9e933d247b08c9a9e931ef462d82e7060e1c24382835d06520d4418280291ec62fcc03e8f791eee03747a44f798e0a0d4418280251e66133c79b80cf045633f27bbc3351e97017c7a147bd9e96080c3de82e7063631e403f831f19360ccc1158cfd1e6e089c5e6805d043a305c06e8f7581721d7439987a11ee70c1c1af4f4b8e0a3d2c7b7c35507fd3d2e3de82e7063e326c7b78b4101b60c6c63c8c5b04d2017c7a581d71ebe2fcc0278f3301420ccc03f830706be1e8439984c3096e1cc43cb8cd519e20bbc01c8423035200627b8c1eb1ebd3d2e7a48f4b1ede2d027a5c7bd05ce3d741aa8c5b018a0c7c7a58c9a9edf0b4c6584f6d8faa1e2a406c7d70ee91ef61738f610ee71c24382832b065e0d4413a83048e7f1f543d7448b8fae1d7a005c1b50eea1de439b873f0ebe1ef405c800b09150b9e4068cb085cb03ec02e807f0e0a1c0c7b480b905ca0b9c0d98a510ee6172c399877b04713da607d805d1ed13d7e382870303a120367a68c79101a018c0628b410806100460b8f6d19352036201880d0802326a406cf4d18f220341848c391ebe305c1698b411edb016c06e8f47066601fc7ae822b044e088c67e8bcd17e63cdc0b880fb1ed702e47b4c7611ecf1cec3b7815e9ec7088c7944f5f901a3d3463c80bf01920d541a58c5b19360c241858c3916e6013c04f81d70806305c7a582d316813d2e7a5816902ee05c45d08bcd1ea704040b34f4b81ba3d1c02f82370efe1cec3a580729e7b1db43ea87468ed71f5c3b5480d9ea61c141ff8f4d18f21c0c3828f5f133a270c176880d1e9601fc05f80cd0696326c79e8f489ebf3d347af8c789ec310046584f5f9ea63d2c381807f1ebe33f47ae80bf019a0cc41aa834b18b6326c02f8f609ebf01fc7af8f531e961c141ff8f370e060334198835506963d1462d8c9b17e6017c7a1858f01ae3d8c6784f65896e127a7b1c49f096e2dca7afcf5919fa2f3402e8f531e961c0c7af80bf019a0cc41a58351193631e403f8f619e7a3b1c60b4f5f9ea63d7638283fe9eb71d0c3c94f598b923d5e36986c90ab13d56303866c9ea71b4c3648f518456089c2ac4f4f8f2602e43a187649e8b1c143818f449e9b1c141a883009e973d1c7a4cc17080632c27a3c2030e0a1c0c1028207179a2fcc7a2c10903a93d0e1af80b91e831e8479fc7d50eb93cf6382870301ba0d7c3d087a70e661cfc3ae878101723cdc67e85e10bc608ec0eb8f3b03a22fca79dc1d703b2076c5d08b731e73013404f4f3789ae339a79ac705018603141ff4f338e0a3cc605e8f2f817e0ffa796c70b0da61b0422b853c9e570aac77b4f298e0a1c0c0ea4f278dc611442e0853c9e4b1b8c2b786fc84ff09f413f86dc812b171404a4f2384ae3c861c0841c9e3f01e416f4f1d845e107278dc6bb0b293c6628180ce9e2f1b7c39286f89e2b09e40174f138a161652788c6e30a2a15c42e1813d0a7d3c3e077841c9e1b1b7c37c43878e0a0fac1f6839905fd0dce1c38373019d3c2e014802b0c353c26141835305fd0256128809503f93c1e36886c31d793c161a882fc9e070d3c17f4f018dc218bc38b853c9dff09dc13a83ee9dfb0fac1f782751df70d4417f4ef98e2216ec12e821d082d3bde37283c107593bd60bf8ef382020532777ceef1de33bc432c865f15253bc654b865b15213bbe5468a8b0cba2a22380c7270e0100060038001066a0ae41b08eed8f161f543d043ef8e0a0fba775c0bd01821782774c0c101960972773c7b51dcb1f443b84ee387260eb2770c21f0bc13b7e063802e84f309dc13c86dc9dbb1ba437c4edb89ce033a76cc7290e013b5e37386fe9dab172c2f5418781ce086c0c3825c9da716347638eca9da304040a745878b0e1c02767c6df0e013b361a6869c8aaf155c36685508bff17fc2fd87189d972ccc2c78b3a9d931b9415586368be3087c12e872f0be21c62761c42d1d853b1e10f85f71d8b137c2f04ec389623b0626e849a85430acc150802e9d7f158c3794ebd8b8a1c6275dc4850b253ae613d82fc9d6f12143384eb58b7a1c62759c4850b313ac62768501019d3abe28c851b005d3ab613d834f0581) (ReplayFast.packedGroup 6 0x87439b820d042a1c0c5ef8fb719551cde0558fb51fca0d44364821d1e66310417384d5010202a419c87030da6318c7cf8b611ee22f7c07d8ec71956163c39b80db164e3fc623b85528e6f017c7bb80b9060e0c243af8c250e6e013c3ba809f03ae06d27f5c30916a531060058feb18813fbe01a806a9fdb1c0c106821517aa314c7dbcfb71ebd3fae0058feb08062fe27f5c2e7001602a40558bad00ba1354040833901ba081c05c875d0e661e8462b8fe98d460d927f2c7051f393f7e626864519b102ae0558fdf1fc93f9e3eb87549fcb002c1738c4b0c76315a7f1c0d71fc33d945aa4fdf81560b9c7eec6450c7a338a7edcbd50c7a2fc27ecc68906c93f5e0728fd5809e027a7e9c07f00be09a47c182f10f1a3f463eb87989f9f095420e4fcb80be3e0a7e0c7051f822bf27d6c20503b602e40468c6f8eba1f543a94c5181ca130c617c05101452766022809e8e871c143438a648df31c143818ad314ce06b44c140ab80163eec36486d10cae0b9c0548339185e1dcc7a680ab16b230ec63580d709b21d0c58f80790e161c2438386d30d921b0423984770d6a31d437c8c6f0a7a1a8c55c89150ac22c023a1c0331ef201bc15c8747002e1ccc3d784688157089c7a28c2f0ee63d347c2800b0d921b4432b82e701520ce438180ab18a21d0c26e849f09ea3eb418589d793ae1a1c4ec4fad9f762d545b58b071f0613647bc4c5180f23142617c00b0d921b4432b82271e8a02a41738c2f1f5a3e147e587431ecb13747b2474386721c0c7e6874301ba036c58a8b1116663b4c3348ad09f9b135426c8cd88e873eec38287030e86312c5f28cd91f0619a43c78a6515a21cec0d78fc28e873f347c187931ef21d0c59987b71f613f36382870317aa3134334842714ca2b4423481af0e8b1ee405c87450ecd3de63c587930e661d0c3a387b71ef13f2e0058fad1f760b9c0548339187631ac58f84d901b6332c0668f6518da109c23487af0f6e1ccc3a187470f2601bc00382b89f931cec7e1c76101713eb61138fbe9f1302e43ae87610e661cec3a387b31ef33e240374c2f80161b24368865705ce02a403c8fad18a230ba67ac7d30f65334e1a88c629997089c7ae4c2f80f2089c05482e70e121c1c382847308ee1ad461786a31ef231d2617c6c90e0e1b0437c870b0da614f438486d10c5e1c1448a8af315722c042b08c6f19ea332c1a883010c420c6c6174c519f761b24368865706721c2c38487070da61b0423984770d6a14f437c8cd30d4624547e18ab916021e842b0873318a21e2c7c14cd39f76338c6698c5709b210847e3cf8308d23f163c987c70f6d3f0e3828afd14ce0bac1b04fbb80be01846254fad81be002c36486d10cae0b9c05480dd1f463eb438487070e06137c76386b51eca305460686a30cd22bf27d6c22700ca1c0c26f8ec7019e0d445fd4fa985723e9e12f83049f471b4c36484770a9d123e6088403195502ae06e80ab0672123c7c18bf9080631027c1c2690571123e06e80b101561e4c3a187b708da302c2018ca28153002c1738c3f1f4e3e0c05480d11f52089c7df8c5f1f46011413482271e8a2f6c1a18fad0f1a1e4c39b8743091e1edc64984df1f4a017c7b28c8b19123ece3228fb09f5b0d0c02f8fac9f472c8c06c8bff08060b7a247cfa50f321eec7d18f65191619a42c782f1091e0c1c25280a29ecb1c0c7b24fa99f063ecc59180d91f513ece00582e71f4e3ecc7df8f8301a231f40228c3f18be1c2436886c90d820b4c3278c97184618c4194863d1f76028a7e0c2eb14cd3eee26184b7190a322c310866915e13ece5d88f8301a202a47d382e71f4a002c61f83430192032c111821d17b62ffc07d80d916463ed41698c970c7a3eca7dac70708393ece022805f0e121c14611826105721e343c987370e861cd43db8fb3005a107c18280190652010c05184c319093ece38184a3191632247d8c42708dd3e0e1738fa5001630fc1a1805f0e0a3e0c064820304462f6c03e80b90ec21cec3c78c970c7a0ae412f8269060a317a7c1cfa7001630fc1738fbb1f7e317c7d88f831f693ec6134834300be3eb47a28bdb1f4a0d0c02f87030f1e1cec3b080b91f6208447d98bfe9f7f1c147bc4fbd8c8a11a27ddc70500fa01fc5ed8c5f1e520d447dcc02906093ed67d2834300be1c1405c87610e761e3c1ff835118be09a47d64faf86a20c127c1cfb11f063eae7b88bfe9f4f0b9c7d2800b187e0d0c02f87050e061dcc5ae8f4d00f6317c7d58faf1f4e02e41ff80cd1f622ffc7da8bb11f0608547af8c931f6f09542f04fb58e063d145ed82111f673b1c6494fb1840a081c5ed8f4517613ebe134834300be1d8439d878f1f5b0ae431e8c969f572d7406a8fa997fe100c63e4fa780f6080c10e80b901aa2ffa7d2c4d919113e8e26d84dd191632247d0c669084e163c2484f7b8c8a11b2005c70506aa002c10183fe9387276434689dc80170b9c4e1800b06aa1c147bd8f9d843a0ffa7bdc707083a0cfc03f83550e0a0b1416683ff0456089c7ce8fa11f3e2d3c5a38b531ef62c1a7d0cbff18462c8c7bd8bb09f3f01fc18580d71f0d3e7626d8f9b89b2337a4e1c00b0ee63d341aa82e70e0a270c1ff4f9981e603ec7b18bd69f1f3e3c05c4f9781160d7c3aa8f958fae1e8a7c8c4dd019d002e00582c50e0e3e4410e841c9f27)) (q (ReplayFast.packedGroup 6 0x1c143818707079a0f2c20d8a6d11be08640e882551d7e295a418c707082d0d6e5ef8bdb201640a45f08705060e1c0c3839019017e0324066835b17a60c241878bd716960c0c1a9801f17e6027c38d8bed0bc220b612a841a86b7402c8148be117b640643828307058a0b4c58880db20462f540668be117b60cdc3828831105a2f5c1ad826905ea1e6c3cc87d30fae1e3c3d1902d9f0640ae31c83650d421a5280cc3370e0a402c418882d060e0c045eb830920322f4c58882c501b62f545f8826905ea1e6c3cc87d30fae1e3c3d18f830c7218f41b28bf30d421a5a814c3070e0a3d3480a80a917ae2f7c1e584031996406446f8bd1204f2e8c0b88b10a04b32ec26a8cc6a03f1c1480f502384ea0c0a810c22307fd407e181830100520324794501d87220f7a80dc03900dd30d6147865f18690f6e1c883daa0330b541698bdb06122f4a7a2c2211e89403638187052019405e3818705006600d45b18b91201b040c0f781d281534034054501586b2404e1a580aa8153088c38280a920230dbc1ff40a9844602a4807c3591eb94036111870506ba02ac1ac83fea0170e441fa83da9eff03847bf5009871a0f6a803cbd70cd22fa2802c50b0d793b2e7658b10a0071c0c763436786ce3f02800c6d10d923f8a7ffc4e1019d3fe6199833518753fce27385e09f830d7405583590e0e1c147cecf9d08390d9e7a6835d01560d642018ccb1eba032c101822304561a7c34d8f850d423fcc166873706ce1e943e9874b1ff22ebc5878ba7178e0ccc02d8fc11f1d3fe639b805d1ff22fec6088c0b0666135c7c74ff980ba3ff41998f8f1f823fe459d4ffd80ba2c7c7fcc17100e53f0626b84d316623f0466c4ff38da21b243294fef89ae312a4ecc0df13b13fb60818f629e7302f479c4b7b96f63fb45a281d916953fb60ef81db16f12dee5bd8bd103ba2d3a7f5c6d10d923d740658fe38ca61a7a7f0c065044e059a7eec35d01553f1e3ea87969eef3ddc7f58b589f8331045df803302e201aa7dac703093e3104252803301193e2e3e9878e9f0f036c06b8b069eef0c3c1858c1e95fb1dfc4ebc7d30e95270e02f8fee8e7719a4626473382e208da37cc0f301f62bf2055c73300161be462682e7015202ac4e18f77187601fc62584d90d921b4432b8fe3175a1cec38487070e0a100c5fc82071f0e1ad462b82eb0d4618ec53349c3989613645d68fb5043a3f9406683511fda30ec7cf8fe08e6702ac17380a906721c0c02f87331f6a3f9406683511386128c015841f1ec6275c5df8baf09b219147e349d798c6328c5ef84d9041a3e7c7b28b6093871ccc37c8ca68e671cec37c80ab05ce02a400587090e0e1b4436483cb0e660b4c35a864f13862f0c5998cef0d4618f448a8171080630324e1c2d31fba270c4eb8f650ee52a461c683a093873f747bb8cd30672270c351874305d631d24e1c88f1f821a3c58f8baf1ffa2a42399c73b0df202a400582e70e121c1c36886c90d6a193c3998c2d186a3ddc351863d0652307c7e089d68e671b4436087090c620b6c3998f770652270c351868518ea0c244eb49c393860c241878c6b16b231d432280df008a2bcc05186210976319a7bbc7050e063dda399c26100be0ce43848fdf19de3e2c15c89d70d461e2c194873306a21e847f2836101ba30327c5c30706123d346364cd381b6035c7b28b0695fb3d8c5ea473b8df202ac38287030e762bf45e18f77175d2bf639d86f9015602a400582e70e0a1c0c57e8cd318763dde1a88305005a128c671c0cb07fd334e7bb8cd319c53dde381805d0672100c67180cd06a2128c6358bfb0056107c26c864501ba081c7b1846f0f663e147e44ce38e0a1b4c3648c1587fe08ac2ac4afd8e0a31b4626835106020c147f28307005230347b180dd040e2fa41ff807d04563ddc26d8cea8e771be439d8ca701561cec7da8fe5019a0b9c0548703094600ac7b187031eca3b1c7c58afd1882337c26d8f9e95fb13647cf8b608e7701fc05580a900160b9c38487070da21b2420186b50c9e2bf47f98fb7182a081c06e873b09b2338a620c703093e12dc5b54afd98ae1a8c625863b15f91cde06e80db16291be6054800b05ce310439b86f90cd23fe406e8ffe9ff30b9c37c86691ff21cdc62084d5010202a4005873b040e3ffe2018c149ff70bc47c0c7970e661e841af4c158e121c1c36886c90d6a193c7db8c148e77017c19c80b90eba1d84399873b0f421e3c7ec8f828df33fe439b8c4100be0b9c26a808101520ce437c8f4d1f023fec5fd820701721d8439d878f1ffa2c7c1698c75183e18f413082b89ffb017c10380b90ec21cec3c7875d0e661d1c0b8806b000e31d431e82b89ff7100c39b4f819e9a0374548c40317f51be67fc87371882017c17384d5010202ac05483390e120c1c3b986f906520b4c63a8b1f0d46036c7c78203040e3e047b88bfa8df31dcc1838ff918820b9c26a80810152002c38487070e0a1c0c36886c906a20c147f280291ec63fec7bb80dd17a21ad43278c150d4618f456986f915fa121404e8a909ff7081c1068bd09ff3310417384d5010202ac054800b0e0a3fe45d7835106020c147f2830700522e9c7b180dd174608147bb4ff98cd23fca7fbc7991feb3e541b04ff38e121c1c36886c90d6a193c5e58fb78d4618f457e473781562ecc7da8fe5019a) (q (ReplayFast.packedGroup 6 0x1c01980392076080c06580bd01920cd41af836501720ae418386a10d16027c34d8b72a07702f45ae908119092de610180d902e208dc0eb823d20ee1c1c1178f69083a08ac82d805b20762f4c5f685e517d6057c07980f516f2014c1d58195029941de3828f6902e2036482d80c900b63d9c3a3874b0faa1f4c3b687a520762f6c19a835f060e0c241808bd6a077080c07d815e9ed308ac0b880d920b6080c02d840117be32ac07d8f69184a42147b34f69a0b62f7c03e817101b2080c065805b207240ec63182371ed20cec3c080b90fa2134c26b87591f6a329a7b3c05b20ed0fce117905b02e2036410180c900b641fc5ea8c4500fa03ec8418b5507e6075c0ec8b831e720c1c8448c3b067a0f5484590191836098c1778f670f35422e383841aa1130c1c02d9041063630fc60d8337006e0d7c035908793ae1e921f9d08316aa416c5ea817101b2080c064805b0e0a08dc83c878107e60f543e88c3b0f4e0c04820830706be30fa841d05b17aa01f40b880d90406032402d870503b608dc83c878107aa1f4461d875906020c1c019808aa0f303ec03e9078a0ff416c0b880d90406016c1dc8be101f6420c0eb907f046d420e1dc905b17c203ec0b880d90406016c841806d210b1d1c3ea876d02bd420e05e8031006600e45b1908119693f06064870504be09a47e050818986028283fcf670efd41f60b8820300b6057c3b687d50e8e05c406c907b80b601ca83cc1b31ece1dda83bc03700d541ce0199072a0eb18e434f507383b6022a838cc79207230e2837c69f193541b666c906b89ea127a834c05b1ec1419e19e83331901303e02d8c0ea0cb33f4831c66919d54036019803516aa40345c15061807201b282fc34518f1417681786a118d6322465c833d01b60d9282dc22520b33d147ab4f498196032406187031976128c7a48cb8a0af107c2334cb198720b146584f49805a107c7a482c09f4f3e9c5fd505589b63cda829cf81179941468208b46a09f135c5df504d99020ee45d8504b8e0a0d2c81050499f261dda245c0190172122c39a479f8eca0bbc3e3879ea07309d481c50478946322a822c2750655410e0808fe08f731eac3dc50418e0a0c641804c6f98de02e281fc75f017140f662f83d5190140ee0eb81db20322d8281cc705062e0c0a5e2cafd046d2cde5e28b36a06f275c3ab503580fe0bba819c6d10d921932818c347060940be3828ff4a033038c18f8fd49feb09ec1a783049e7f1e7c00c87c70e81303e79f806c978b2f145d3817d161d2f160ba817316292cde5e28c0f02e22cda7e9c18302fe10627c0c6af0d35274628585610a61237e3b280b8905f2f847a28bb68f7b15dc3004797871a0e8a1adc7030e0a0d6c46f89d1105e3d147c08c81176e01743cb8c0501ba081c7e980c9019608946608ff518ca0c143de802d188a128c19a8cbb0102134c7c786a10d3640646634ff581ba01fc1998ff5198e1a6c3508f8f204f135c65c4ff589b6409a7e9cf451f022edc3cb8c05040e0174640870b0e061c140ea81d10052008c0158103040240bc6328fd31fea331c81384cf09aa40a62518cbaa04f0ccc03f80dd204d3fd636486d31fea139c2ac4ff581ca033a7e9cc8118ca0ccc03f80dd0e0603342518cbb20520d5c6228fd304d218e417886950f321a847fa502999023194199807f01ba40a4663502f9e8a2edc10380dd00ba1c0c382901f060a0274066833106a6127c6638cbb010240a626a90279f1e40663518cc48f2f3e047a28bb700ba32043818705043207540e88f71005200ac08181d716c62e4403d80d70076022c3aa87530fae1f543af879720320c14066833106a6128c6638cbb09aa02e47638215198140665b1807b1902319419982f104d2098c6228c27058a32727f5cc810e061c1c382841b043207540e88f710052040c0eb8b63172201ec06b803b01161d543eb87a306be0cc41998fc1860a31927c0c7030da21b2438387090e0a3fac20b841b079a08640ea81d11ee200a412a832b065e0c1416282a7019a0d4c32785e107ea1c0c3828a5114da295c52f8a650b96196c67d482f86b627445f08feb11be2f6c19b87070e12105c4178bd71f0a40641948bd505a609a458882f101b63e02417c70711be27445f0841b105e0d4c7e05023871a0f7a7e0cbf30e061c6c7638bec905f27445f088df06b61c1c8118bd5105e3f0420d50238f7a40665f087091fd60ca41628bde9fd71c141fa899e905f237c4e88707082e0f341e5882e9f83086c1dc8ba299972fcc38d8bec905f332c46f8bdb13a22f8419b835b0e121c144cf882f14da0ee45d1816700520c145eb83291fa60a9c5f8865b14bd332e4e883f517c1274646f835b01522f6c4e880ab202a3faa61ac0cb200127461b390150e121ef47e082c50651237e1ad88df01520d6c46f840117bd237e46f83f5186a331436886c1059e1c243188375079a0e0c4ee89d10cbe277a61ac8df07ea327246fc70506ea267a1adcc35015230d41ad900b17be101c5e890150e0a0f2c16a8ccb204e237a61ac35b20161b0436a86d10e121c1461a8bdf059e2f4c3188a5f051e3bdc4f74c35986a1c14417870314a21c1c20c836f070208640e880cf04aa295c2e584df195530d636086d10e121c14167863114be0f341e0838314da27bc61a8a6a86b7402c814835b1062) (ReplayFast.packedGroup 6 0x40bc7cc8cb120b63e14101805b01721d743ea87a10e3631c465582c5085630c2658d05b046e40bc7c2820300b6305c63c821f19fa3cdc05c875d0faa1e84658842b86120d7a1f9c3f309b610aa7fec21f1e931c6c638442b89b2087c66f43d796f230145f08cc718ca330410d9027176e02e407d875f0fae1dd43dd8f490cd2163c2488429037210ac1eb86bc9e93080c81380b90ec21f4c3d98f489f9b08dc8178c6520b63e14065805b0e0600dc131801905e2107c334902880d31c1c117823701960324034869b0016106a7d3cfcd19ce13446784f41998208a45db40699e823e9c03483091ffa41da83ec75d01713ff611b8ffd045230c41628caaa0ef41ec03483330d421d2e3a587d30f4a0d92829cf6519753ff60b88ba9058a2eca034c2371e821a84817806918e208ac1148f99175e0d948438ffc9f4f1c2411b8f410d42416c8178f850406016c829832b1eca3e9c6388c6b18da08ac2688f991f1d3e9e3848237205e414c1958f651e821a8482d8f850406016c199907d04563e9c5f2907717d141f611b905b205e3e14101805b19be33ac83bc4d11f1d3e9e1998237205e3d04350905b1f0a016c7d383d506c61e943d187d30fae1d2c3cc82ef20e7001c0375053845e1c1c1b3841a9f4f016c6608229176e0d840b887a900e61f1c3a74f4181961c0c7a084d309ae41b27a0c6a120b608dc8178f850406016c7a0875b1f33419c19b8c649e8308dc82d902f1f0a080c02d8f4106661d6e3ad80b89e8308dc113902f0406016c0348baf1f3205c48428ffc9e77036c3578bfe846f032c0649001046d1d6e7a08364846f08dc113875b188f311c1a183451889311e62d8341198d1d6e7d382370436089c3ad905b0406032402d8705188e316c5f98c17198e33f479b807d01721d743ea87471e7631e4182827518723f9601b806e9e77416c5f9807d0406016c79b80b90ebe1f5c3cc8775019602f438183d504d20bbc1838f3b036606dc002858f19e2127c2528fad1f373d945b94c479f4e08dc113875b20b6311c6298cc117da3f9463883d51f363f94638826920b62fb403e82030196016c38180b90ebe1d843eb87d30f321ecc17a866919d6128c66f841f1f793f9682d8bed00fa080c06580c900b61c0c3828305005a09d42518c3119d600dc26a8fd4988f1c1c11b82270436106c26d8fa720b6080c065805b0e06311c1ad8fe51f0a401c05c84a30ec23f6c5f2841f0fa641463d984689fcb416c10180c900b641045a5807b00663f5605c875d0faa1d1c0374c47846e086c1138c470e363012623c4db1f4e080c02d807d0172311c3ae87d50ea608dc113871b00fa03243828c6506024104183907316c53ed638d8c64988f136c7d3820300b601f405c87610fa61e3c3d9875f0fae1eec3ae87d50ea608dc10d822701961c0c7ea849f0946129420f842d1eca3f94623905116d6076c7da4c4780fa311c5aa803903b60232828c05b207719147c14fe580b62fe47de8c0a9fab01f426d87030e0a1c6c65d858f0cd2294424883d720750ede1db86bc9f3f1c0c3828f9f18093e9e11b821b044e1d6c82d80c90e061c1406c80db01a62f446028c11182e2ffc5a790411eca2fec7cfcc0d07aa19a42c78a50846f1d6c11b905b0406032402d8ba3175a2f1c03e8f9f209e3f545d78fe5179a0d0c7d38f4f01b6034c8288bb09fcb08dc82d8ba30eb62f1c065870501923f545d78bad0602413c7cf807d0406016c34f869b0c723f947a7833506f22ec27a7cf4f05713f5611b875b178e413c5d68f9f20b62e8c03e82030196032402d833b1faa2f3434f869b0c720ae43c987c70eca02e47f2c0db0d5e2ec27eac237175a0cec3ad8bc7209e416c5d1807d0406032402d87030e0a3f545e1858f0cd2294438d83d7176e3f945d380d901721d7c3eb87bb092240ee214842b0d793f567cf905b174601f410180cb00b61c0c24f84a3177e12940158021083e10b43228bbb007211a43d787b10f661f543eb87d30f5a1cd43b08441003202e429380f701b2034c5bb8ba7168e2ecc0c781f1029d1d6e11b8229175a3e7c1158bb70682032c064805b0eb60ae431c869f179a3e9e3228bbe9f3f0324382825f04d20c145d7475b8456087c383841b045208dc10f8ba701b2416c5d1807d175a08ac5db83410406016c3c987c70eca02e43c787d30f361d6c06580c91f3e2ebc13483d505ea1a3c8294f9fa0b608a45d1807d043e2e9c06c80c90e0a0c04820830720e62d1a1f9c4d9181508de1f983b9046d1be606580c91f0108de7d38237180a0fcc0ac80c916f21be47cf8c9c9f83032c06490009f3f416c5f0807d1f82080c05e80c900b61c14121840d209a036c19a8eed198e136c7a18307060231947cf830916c63f546134eed866a032c064869f0d3618e435082b91dda0d927d3c0c9046e0fcc0658fe51f4e0cd419d834317fe2fec60b8f4d06fa1a6a7d3c0cb0192016c3828c0108022ffc06d8f69182e1a7c34d86390d420d943d287d30f1e0ae47c18fa69ed31a0c0554b79843e08ac60246f999823f94608468b97da087c5e843f3846e2fe410f81591ead08de1f982370df241f211bc17101b2016c11b877f0fa61d2c3b7806b02e2080c02d800502bd08de7b4817101b2080c02d823703ae2de43b687710faa1f443a387a10ec61e4403580310006)))) (q (q (ReplayFast.packedGroup 6 0x1f543bd8f3700d2416c101822d080230043998f3701961c0c5e3858f1786128c5bd842d17753cde1388cb10df2416c11b902f1f0a080c02d8159044e3d046328cc7067e02e43af87d70f763b9c7d08cba9dcf416c11b902f1f0a32c4101805b04e21be46638c65067e02e4065870309462dec2168cb483531b2436981a91dce086c10f85589dcf307c1158c1f044e3d5a5d9cc1f044e01a411b84011962416c8178f850406016c05c87610fa61dbc60084411765307e0eb827119621be4034905b046e40bc7c2820300b631946638c05067e07640ed80b917222d8c3af90191e721f5c61383070e6a1e647e64b9984362dfe10f8f5696db1be482d80cb0e06417c2518b7b085a2f8a5b3c4a5093d2d860b6806c891b05b40af444180b605c40af4271a0b608dc8178f851962080c02d86f9174602e43ae87d50ef609c463c8ffd17f63cdc773875d0faa1d1c0348237205e016c0eb90191fca307a138c6f90882417c82d8237205e3e14658820300b62e8c05c875f0fae1e641ea848d05de0c1c138448d8df2416c11b902f1f0a32c4101805b174602e43ae87d50e8e41ca138c2710df2110482f83d520b608dc8178f851962080c02d86f9174602e43af87d70eea1d743ea874700d202f4161806f000a00cc01b81b317ea2dfc5a942f380b62d9a138c6f90882417c1ea905b046e40bc7c28cb10406016c5d180b90ebe1f5c3dd87990eea02f410d821f04e23d646678bc719fa33ac21180fb0cd206cc179848d03ae0c1c2528089014a2dba138c21f04361be4220905f07aa416c11b902f1f0a32c4101805b174602e43af87d70eea09c402a80511eb22f1c5cc8b6f01f607740d94271843e086c37c844120be0f5482d8237205e3e14658820300b62e8c05c875f0fae1e64138825f05ea3d648324271843e086c7ac86f90882417c1ea820320b608dc8178f851962016c5d180b90ebe1f5c3ba80c304e200bc07981b303ae40a43dd879920c233ac5b7842720d509c637c844120be416c11b902f1f0a32c4101805b174602e43af87d70f761e643ba86d10da6008420f84371e920f545b6906104e2086c10f8bc719d603ec334826f037109c61ea905b046e40bc7c2820300b602e43af87d70f321c0c3828b61045209c46754b6187aa416c11b902f1f0a080c02d80b90ebe1f5c3cc87030e0a2d841388bc296c30f5482d8237205e3e14101805b01721d7c3eb87bb0f321dd407d81b303ae40a45b08b4f181a41ae33482f3011212325b0c069046e080c02d817116c141861ea8069046e080c02d8cfd043e08a460b8bcd02e22d8483c81d720512db636486d30b922db410d8558a0bf08dc817905b1f4b0d6c8038bf296db0fc41018fa503ae40a45b681db1f3e305a5b6cb6d16e6163c823c669092140a605e90809f4b0f540db858f1f131c6c6784f498da2110436984370042416c11b902f1f0a32c4101805b0df22e8c05c875d0faa1dec05e8c791ffa2fec79b84c30142075c773cf49046e40bc1018ee69e6f08dc8178bfb20b62f5c1018b5903b61c6c6388ee784521ccc5d74ba3867a417a220ccb10df2416c11b902f1f0a080c065805b0e06127c25184b11eca12942208c7918ce0d145b3cb7b0171110620f8021005632c482d8237205e3e14101805b067a02e42208b7b17c62d9c0198f591f5a086c6044b7b8eba1f543a3805b2035110682d8237205e3e14658820300b60cf405c875d0faa1d1c220821f2036333a220d05b046e40bc7c28cb10406016c19e80b90eba1f543d687470ea61c2c0fe8ba318122d3c01c8441011a01b42938b7b02d2053a5d1c33d1962416c11b902f1f0a016c5d1822917da333c79b8b6e97470cf4658905b046e40bc7c2805b1dce2eec5a38ba31e6f00e47d64ee7a0b608dc8178f851962080c02d833d01721d743ea874700d205c45b0906117c52d861ea907903b60b245b04cb18df208dc817905b0406016c26c84d71f4e2fcc63c82e719fa3d94663821f04522dcc1ea8c17179a076c64bc17120f11be637c80689863016c2364745894631b2244c40119550f5e2008bb280d308dc82d82030196032402d806917b60f5c640821d044e08ac0058bff1762324c34f817101f618e464484d702be3b9c23643d780d2032c064870307ae3e9464d869b191213448358c8a87af01a41eb8c8884e319a4528826f85ea1644138826f0d790fce19e83d5002a005c0dc848905e90f5e82d8237205e3e140348c5f067a080c02d80b90ec21f4c3d980cb0e06325c1eb8469083e109c82343d78196032431c863b20dd01a682d8237205e3e1410180cb01920f5c34f869b0c721a841f9833700d2086c10f87450856416c11b902f1f0a0cdc101805b01721d7c3eb877501962f9466f8c6b177e0f5407d81b91f1e163c1858c4119b11d1606587030e8a337c269906c8e8b032c38184d709a241ac675406987e60cdc06580c907ae1a6c11b869f0c7201a482d902f1f0a080c3818c0b085613448358c0c8857016c7c443f387ae08dc06580c90d3e18e4034905b205e3e14101805b16f210ac5fd8c0b18220ccc1f9442b80d22de41eb82370196032434f863920b640bc7c2820300b608747cc8cb919820fce26b874508d90f5e034905b046e40bc7c2820300b6002c7cc83d7046e40bc0058f9900d21c1c65883f30836087c03482370016) (ReplayFast.packedGroup 6 0x128c20f833120aa084403e805b1e7602e4069871b1f353cee38d87610fa61ecc82a805b08ce339a663cccf00d2331c6588f40998f2db42e78f3b198e3eb482a807d0422319c19f805b01721d843e9878f207602ac6224fad815632e2663ccc7199d32c63818cb09e77173c6678b6d042201f41ea871b1e76034c7cd4f3b98b609a419e870320aa016c05c875d0ebe1f543eb87470f320bbc6638c9b18ea0c2c2168b7309761282663c70300d232c626e80f11962128a618c63f1a012db6034870516da30c48178f6f18c930c62e78b6d18ce4154108807d1862331c1988351068e32e46228c810c8a3ce606d842a998f30c466787030e0a3e7a633c2e7198d30c62e78c7918760d0c79c4b6d999e173c82a821100fa016c3818c31019a0cc4251842d16da40bc1a48c6718be00e406d8fd496db333c61880cd06622db41a38f3b1e833d9479f4f3b8b9e1c0c66784a3085a4154108807d00b602e43ae87d50e8e1c6c63ac05b203633525b6c5cf18f23d040698b6c9863333c2e78fa11e7640bc635902f20aa01f4108805b174602e43b087d30f6631e4618863b18e93e86034870501a2034c5b68305004a3e4279dc5cf07e2311c3818ccf20aa084403e805b0e0a02e43ae87d50ea63cec7a08f9f860a00b47acc4dd09453d26019808e9e83173c82a807d04220fc4623805b01721d843e987b318d630ec3228c309e7701f4381870518f20c041828307005a09d42508c39094a12dc01b808f16e5333e2c78f3b199e163c2e78f889e77173c2c780690e0a3e245d94ee78c7633ba667d01519751d1632086bc8b9f01f4034805b0e061d142e78ee709ca2fd42518c71085a333c01c8f6516de034c64b8331069a0d5c6498c53061609a4177806f13ae1e6a64bc4e50e06128c0138c970d353b9e2e7807d00b633ac7738331069a0d5c1ac83531926314c6608c7101b609a41078cdf09a23d3c31f8cfa9dcf13842e78ceb00fa01a4382869b0d5e324c6048c711dce0ccc34f863919be3cde06d84d108553b9e1078ee688d3016c234476580d23d722e7c76506a60d5c1a68331019a163c108807d0e063cdc24f8f650946107c79c8f3f09ea016c34a86391e76173c6254f3b80b6135c7e48f3a9e7f036c0698b5c9e77016c8284f39842201f402d8b6d18d6034c01984d71fa93cde1ab834d0662322c6268cef19b21ea606d84d70c7e10aa2e7c2690d2a18e42e78f4e8ecb163c108807d00d2016c270869b0d421abc6048f3718da322c06d833306ca1ea43e387650172135c66c4f378e06128c0138c96994701a4270869b0d5e328c0678067200130263828305004a3022651c3f10e0e03bc20d4c978e06325c24f4c098e121c141808305019e09d46044c1f802a119a3a2c745194603141ac8c1f1981328e034870519463b9e1ff8cc099471c141ea8c1f18e200941824745835a06bc03e805b0e8a328c198834d06b20d4c5bc8c65204e32040698033061631bc0454ca389c201a4381869b1946127c25184fd1963009c0674ca38e8a163c034870517670ffc65d47458b1e1c0c38283d51766009401380c5018e0c143a24c1f80d21c2438283d518e20d4c180830504ea138460f4c9789fa033a5d9c58f07aa2ecc6358bf519b1307e34d80cf0d5e3026072832e97eb1c141a98305005a1c0c27284a297771a7c31c8f4e97670f542c781ad035e01f4034805b0e06135c5d980ef09c22e646368b6d093e034c01980cf094a02341988c6e9767135c2c7807d00b61c0c2708b9918da2fec5b6849f01b200cc2528fad06620cdc3da869a9733138436886c9205e0d4c7f1423786a60c12034c0c90196416c03480db01a608dc5ed8b4b1eca3e0482f4b7f8d361abc6444237973208da5bdcf6516dd2de66608b630b1e414a5b6cc7116b2163c7b28c6c8f6b1abc62f423780d2036c06c8bff046e1004600423780d203640698b4f1eca303411b902f17f61ed460b86690e061c146028b6d07aa108c5288c090902130c51d4b6d80d203640698b4f1eca303411b902f17f61ed460b866901b62ffc057905b1f0a30147cf83d5182208a45d380fb16da0b0c5fa4b6d80b600dc1318f3f05e91ed603480d90196032479d869a8ecf2f3466380fb07aa06e237cc71b20c506a63b380b880d306a403486f9046d1dc638d8cea8e730f54137c66904dd1be61648ca287af1f4c39c427197461ed2116c05b1fa906c638d8ce68353416c11b902f1f0a080c02d86f9196206a45f98bd716da0cfc05c41a984e21be411b902f0e061c140d881a9045a29441eb822b18ca331c773866919750f5e79b8f56845b06c40d48f3704e2080c02d83d7045a08ac5bc8c97176d08b60d88f3719621be482d8237205e3e14101805b045a0b9c5bd80b9067e1dc407d8bae96f70f5c0d88b7a87af06c479b8cb10df206ac60f822b0ee22eca0d8cf3716fd06a60d48f3704e232c437c905b046e40bc7c2820300b606c41eb80b91e723d5a1ebcf3704e201a482d8237205e3e14101875f0fae1dd40da80fb07ae2eda0d8c1a91e6e09c465886f920b608dc8178f850406016c0d88bbb01721dc479cc22b0f6b319419f8cc68ee308dc817905b0406032c02d8703045a0b9c19f8bfb175e31c42c7844118da1dc425187d1083e1ed42334bbb84e2080c3b087d30ede2dec2e4822b16f211047a04b7b8eba)) (q (ReplayFast.packedGroup 6 0x319c26c807d00d22dec02d83b7169e1ecc3e987610172069c0d782050f5e1f543a981a50e161c0c382847b17fe2dfc0418033011a12144a48ec703f92d3e26c805b169e107c2138ce91fbe11b2674c70309452dee1988c4701e22db679a80ce969f13645b64a678ec21f4c3d98b7a8e871c143a18a668f0b0ce41a18c3e83570edc38181ab01b21e141db81ab01b2034c5a780db17f62dfc1ea80d100d209bc60b8f6517fd305e0338349019d2d3e3818ec7169d2ffe38186d10d921c1423486571d8e303460b8bf90cd2333a5fdc7031d8e2ffa5bfc7031d8e2fec6638b4e947731e46638b7284df137c1db41ab84de06aa23ec357192d09be3818fa1076d06ae1db826f07e633641db81ab04de0fcc3818069099e17841ea870509aa11f42438a3b19d23e9c1ab8b7e99d3133c674846919cd33a61f88bbb8e061c1c7734b7f89f21a6a234c6d10d923eca1f9c70300d2133c2f085e3041e016c2688ec70be63034674817d00e62bf411e426f83560cf4107807d00b602e43af87d70f320fcc234826f19b111a61f981ab067a01f4107805b01721d743ea87a107e20edc2348ce717760d5c34d905d06920d745bf4bbb8e060edc0d5833d00fa083c1f88707189609a46738bbb1dcf3b1c20d4bbb869a11a4673805b177511a62738ce687e706ac19e807d041e016c05c875f0fae1e641f9826f00fa083c02d80b90ec21f4c3d9875d0faa1d1c7df8ee708d13efe02d8cef801201ba137c3d5067a01f413743f399de0fcc6788fbd86ae328a677c1ab067a01f4107805b01721d843e9878f07e631347c1863f19dd3ece1a68fe287e706ac19e807d041e016c05c87610fa61ecc3af87d70f321dd41f98b6c83570edc0d58fa98e063e8627180690e8b1784247c4f3093d06ae1db848f1f4e3e841a2820f00fa016c05c87610fa61ecc0d5902f18da2dec63541ab9f420d141078fa903563ecc66c820f00fa312c2c8834500b602e43a280c50eba1f543d0874700d21c146448fbd060e0c0c014827518560ee47b38bbf02d2059a7dec34506bd1e167638c0a8e8b1c141808305060e097c13a87610fa61e3c3ae87d50f0a0d1402d8c2b006e0a4c15c838b0e893ece1a2807d041e016c05c87610fa61e3c3d98fb3189a3f7c15c801708dd3ece03e805b0e7302e43b087d30f661ce27a4c75d0faa1d1c02d8705060a09d47f28c1a96a702e43b087d30f663ef20d5c07d00b602e438283472072331c1808305060e097c0d58b5319b12de607880ce96a71d7c3eb87350eba1f543a9807d00b630ac5b5803716f106ae03e805b01721d7c3eb87350eba1f543a98b53006e30b46268b55084e06aa616c05b1e912d4e3af87d70e6a1d743ea875300fa016c6168b53084e00cc0d5c1ab01153ea61a2807d041e016c05c87610fa61ecc6368c3b18d6016c7d94fa1876e123c6788fa718f240bc1f88c47041e01f402d80b90ec21f4c3d98ce716f7109c5b6c05b08cd1ed63ae87d50e8e31e48178c5b00d21c1483883471ece0c140b4802500520ee40b38bcc891f083c03e805b09ce123c81783570d3631ac7d08b6d0f661f4c3b080b9066e1ed2247c48f1ef62dec7d0c5cf173231aa2e7c4d10b9d3dee19b8341187d2dee273820f00fa016c05c87610fa61ecc3c78b6d18d62dec1a9907498130d4c6044b7b80b61c146258c6b06a63ea25b6c05b0b9e1ce621384668b9f2e64636448f89ce12261a68f80876f173c5b683b719be1ce45bd8c1119821224102848e891333f4244833f09b201f402d82691e9319147a74c1196f601f41078c1096f7034c5bd4c1199fa0cfc3818cdf09b2016c05c875d0faa1d4c6088c931eca13745b38b6e982333f466f84d9067e016c05c87610fa61ecc7e48cfd19be136402d8f7b18a51ce62e78b6d19fa337c26c807d18e240bc62983430c8a3d2439c8cc1041e30427a4cb6d18e20edc06d8fa1068e324a608c42b19bd0ede2e78b6d19fa1b44364870519d60edc06c80db01a630446498b6f080e33046638c710cd20f5466f864d19f63d0631d8a649e77314c67e86d10d921c1466f8657199f19145324cc7868e41021dbcb6d19d60edc6638cc08913314c244800a998f173c5b6848901551ce60348fbe876f173c5b68cfd09aa01f402d820f068a02e43af87d70f320edc817873918e10ede2e78b6d19fa135403e820f00b60d1405c875f0fae1e6462983b718e219a41ea826905e90ede5b68c530b9e33f426a807d041e016c1a280b90b22331c64983b70d4633ea320c6670d790ede1a287051f1e0c1c181825f1e9e19041db4cc78ebe1f5c39a875d0faa1d4c5b6807d00b61c141a3904106020c145b7830704be00cc5bccf49011612040d5c1ab00312db62e78069199e2db46638f411e76034c5bc83551962002a79dcb6d0b9e333c6638f4118ce0cfc82a821100fa016c38180b90eba1f543a98fcd0016320479d8b7896cf0c2c5b34fcd999e331c7e4c0691f370d246584f41842201f47e483491e823f241a4871b1f353f26033870300d2137424f8fad89ee033a7cdd055067a016c05c875d0faa1d4c64d87031f363cee18584dd16cf2d9c7a44cc7999e173c6638f3b1f5a034c5bc834b1e813eb62e78ccf198e3cec38180cd0946107c1989055042201f402d80b90ec21f4c3d990130b9e319c02d8cb91f7a311279dc703019a) (q (ReplayFast.packedGroup 6 0x1f5c3dd87030e0e106c763871b16d50ede605807d068a03f4181902f1f320d5c7de84e10d3e18e42158cb88607302c1a2807d00b61ed462380b90eba1d7c3b087d50fae1f4c3a387a10eea1e643c783b7060632e40058271188e302c03e87030e0a0f5452881b900260bbc1858c410ece1cec62d4767981601f400583d50372001407987050e0620a4034805b1f0601ac7ec816902ce1d9a181c3b718960edc605807d00b61ed462380b90eba1f543d08345169e0c0c7ec8ce6969f0edc635430381721d743ea87a10e0a3d3c12f8f7306050ede605807d00b61ed462380b90ec21f4c3c7875f0fae1e643ba875d0faa1d1c1a283b7169e0f54622903b18cd2d3e36486d10cae002c03e87030e0a29440dc81b7149e004c07b81d70d1a0bbc5d08c75060e0c2c02a8b730cd7039404f43b78d921ed43688657188e302c1a2800b00fa016c3818705076e31146328c670c8a2b447a7825f0d0e0c0c1838f8e876f1ed4605807d00b6311c05c87610fa61ecc1db8c5b187619ac5a74b798e36314a335c0cd1e910ede3da8c0b00fa016c62380b90eba1f543d0834516f219ac36486d10cae002c38183b70c8a300432143b780fa016c05c87610fa61ecc1db4b798f6a302c03e805b188e02e43af87d70f760d1438280cd09be30445bc8300982331e47da8b6a8f6b1ed4605c20f040a3cd453347b58f6a03f48338345001601f402d80b90ebe1f5c3ba8799181631141ea81b9036e004c0eb82ef060e0c2c1848b551fae306a605c7610fa61e3c3ae87d50f42138402d902c8f6b0d142708b9919de319410787b496f30c1c605434581fa0d14055826f068b03f464480fd1902083c03e805b1822326c1a280b90ec21f4c3d98c1f205e2de260fcc9b17fe137c5a74c1181fa322407e8c81041e2e645bccb7918bd302e03e805b1e8530063438ad097ff320464d871b19252de603e805b01fa419c05c87610fa61ecc3af87d70eea0b8c005903d183d1ed603e805b01721d743ea87a1187640ac7b4466b8d420d92321c70315ae1a3456942f380de1d1c3ea87af08cd03f6034864300ce0d2407e84cf16f103f6321834900d203f41078bff080e400c53340fd8c860d24034870507fe03f4321834900ce01a45bc827189be03fc65c871b19bd03fe2708ce681fb190c1a480690e0a0ffc321834901fa019c0348b7881fb190c817807d00b603f42708271017203fc26f8cc081ff1d7c3eb87bb09c2190c81784df16d503f63218349205e002c03e806900b6138413880b90ebe1f5c3dd80fd18ca319c6588b53197503f603e805b01721d7c3eb877500161c0c38287b507aa294417981b90e36335407f80fd1d863e2433586bc96d7002c03e8cfd18e230446758b53884e411a3dac71b0f69299e10782111981190e03487052022190a4e0c401080e3002321c00b00d2190c0788a67099e2702533c64301e2002c0348a671982137c4e04a678c8603c400580690422299c4e0c4891972319c62287030da21b2438286450cae21845688a4f019e1a1c1a38ad318ca0db417589c094cf190c622807d00b613742708cbb1972311c633842716a5190e32184cf14ce11a4247c703099e01a42f0848f1f4d299e533905519fa13640d84a67899e1222321c64309be083c03e805b00d211a462380b90ec21f4c3d983b7169e1d743ea877b0e8e1c0c2f085e31d8e17cc6058cdd02fa08e47b381d703b630ac80c8b6a876f016c1db8ce68c873e842448a67041e01f402d8fa10912311c32180b89f671c6c6388cbd81e23e02321c00b00d21c0c36886c90e0a195c0d886430c8a21845688a4f07aa1c6c3438c71197a2b4a321c75f0fae1dd4107800b00fa1c0c38287b507aa06e452780ff01fa190c35e4fa189c2311c0d886d10d92195c533800b0e061c147d0864507ea293a7d0c20f00fa016c05c875f0fae1dd400587030e0a33f43da84dd1f120f5452881b90cd603fc07e86bc9f371ec43eb87ba9f030d1c0674c1f983e06e265ec34719793da602d80b90eba1f543a3806f000e3d3a65ec70506020dfe1bf80ce94cf314c38d8c5a8f0b014405041b18362337a3b2cc3b198e2d521dbc46708da107c2138ce91fbe33c20d5cb63198e3192005c069076e06ac00580d101b2036c79a8bfb0696137c5b641a781e2305a005c76500163da40058069034d1d960d5800b18ce09be1ac8764801706ac0058cb8834f1c14808400b876e1c0c034826f0bc206ac03e805b034e1e145338c67001613646408cbd1e6a0ce4102817d16f702e43ae87610faa1f4c3a387b300da00242334a67876e01a40d5807d06ae1a7c5bd86392006325c5ff900f1902419c79b8cba8f0b069c13781ab076e01f402d8a6718ce13645a787850f661f4c3b080b9040a02ac79ac703035d299e1378cef14ce13441db870300d217840d5900106b2123c65d4cef8da21b241988fe2997b17cc65e4a6784de01f402d8a67176702e43ae87610faa1f4c3a387b319de119a533c1ab076e1c0c102900106b206be7638c04834f0edc034826f035601f402d8705034e3e6c1a49003035e319c7d38b7b067e2ffc05c8a6717652ffe382820507fe30125bdd02f0e0a0ffc63241af86923e020d3c26f03560edc03e806900b611a463384d916f62d3c3d987d30ec202e410281a720063034602834b1961069e0d5826f08d2) (ReplayFast.packedGroup 6 0x754067810301fd2d3e03984e10f263d144a18b4f002a2eea5a7c01509c201cc3c98f4500d23d7c43087030e0a07540118103169e0d4c7bd805b16a630ec8068bad1706314c03f816d1fde3d825a9c0730f26292e7a28a4a969f01a407f80ce94970ee45df40ff8e16292a039c4e100d21c2c381870500e63d7c0ea8023020603fc1ab80cf149703bc072820081ff13840398f4512860054430900106a603fc4144943801601a438186c90da6084c1048013174e17842fa855490c301a406c80db1f563cfa07fc42709a202047bd87030e0a01a40ea810301e63d1402d80b90eba1d7c3b087d50fae1f4c3a387350ede03fc4308bad091a2e0a430c7030e0a01a40ea810301e63d1402d8269003200d41dc8b7681ff1c0c382806903aa040c7a28b85175e03fc61d407389c20054005870317b62fa419b808100e60d5c34f86391e6e1ebe10480131d8e2f42039c42709a200540058bdb01b601a438188610bc201cc2b98bea80e71c0c005805b08ce1ebc3ea87471d8e01cc0be8bd090c3002c5ea8081066e004c5f687a917e11be68338f9918bd03fe0b689c2802b002c1ad80690e061c1407e80ff17c2319c0ea802b002a19a41a2cf591975005607f8015068e319207fc0fd00d203fc37c902f06920d144a146f981fe002c03487030e0a1be443084a317ca00ac0ea48618df203f407f800b06b601a43c98f45068a0d1c3da886118da279e7a2800b06b619a43d0479380162f9237cc0fd188e03fc005806900b61c0c38286f9094600b4015841f1e522fcc5ea8fdb09b211bc3db87c70f2640c4005805b1f062f5a37cc0ff0e0601a437c85e101fa311c36486d313ce3d1451dc5730aa9279e7d3800b00b62fcc5ea8be913821914213903908de2f4c3db82610f8e1e4c15c46f98d9203f436986f90016332a1a2c70b0e061c141a249c180163e9207fc0ff019a031c07e902f12861c0c382806903aa00a47a3494380160d6c0348bf31962401a07fc00b09be03341ad80690e061c144a180ff17ca0754014830518d619a46588cd8928703340348cb10016004c07e8c47019a01a4381870512863d140ea802911b70c1446d4943899e0334005835b0e0a2fcc5ea8be9200e020466383051696097c0698c2c91b7002c1ad87a10f6a21863348829989a1eee1dc8bc28f6b2f341dc8c5a8f4330ec1dc8bae8e8b084c5e68bc30e7719a45d746f99e8a15622e6c3411875123e31f8bf0868b3d7c0ea802302060d1406743f3806a2d821a2c0e301da08020d8c73f0e8d03f62708488802b002c03487030e0a2f846328fb903a9004e1098217178e3d145f6400b80d2004c068800b002a02ac1ac84e116d90056005801301b22702005c01301b6036400a81b101fa01a400580150e061b443648345069232c41f98c67197632e43348cc50c9a18ec56843f380d2002c0098345069232c407e80d10e061c141ea8a51182e137c37c800b002a0d1438287030d821b4436487070e120b0c16486311a02193437d8a4d149e196c529434581fa002c00980d3002a0d145b18c671eca32ec33483b7988a319c38186d10d92195c65c864515a10d163828703001603f41ea801514a21b443648657149e1a3462d8c3119cd09be6188c5a81fb004c06d801501b203f40d8cbfb17fd03f600980d3002a036451d8b7f035603f48178fb518e103f600980d30eca03645bf8015147601a400580fd03621c0c36886c90c8a195c4308fb281fb002c00a86d10d92195c0d886450e062b4434384ef0c85005600980db09c2122464484e10912004c06d806901a23cfc38287030016005464083d51052033c1ab8c3f1eca322c05880ad00fa016c3838427082e41341e5816701e6119c0dc880d0f61004e07e8013015609bc009c01301fa002c38187070e0a0d141f99055091e0f54528868f076d123e00983f320aa123c66043f3802601a41f98357192e328c65c84d119750fce1f98cb901fa1c0c3838ee70b9a0fcc66f45cd801603f400984cf068a1cec1f983d50b9a0b8c38187090e0a31047b2830b065626722e6c34507aa1c1400587030026173452584d31fde20a407e80690e0e0ee420b841b04aa09641e0904f1286236c4f38167023a04045cb43f38e760d1400984cf00d21c0c26884d707e633043a28cba87e7004c26b84d101fa002c1ea87a11f520fca3d0c2e30e061c243828ceb1eca0cac5b787678616267239dc0fd1912004c07e84d109ae322c7d48c92868b004c07e834520aa173c26c848f19bd173e3818707076f3b9c67e4345802603f4034830318d6135c2e78fa918e10c0e2678c08802b302462f401381fa004c055826f00270d1407e800b00fa016c6058303205e3e6405c875f0fae1dd43cc83b70e7600540098cb8836f0394052401384e23e64605807d0e061c141ea8a51037206dc00980f703ae0bbc183830b061231043b3866919b1005639d83b7181601f402d834501fa0c0c8178f9901721d7c3eb87bb0eba1f543a9800b0e0600546338b5319763d9426e8b6716c5005639d83b7181601f402d834501fa0c0c8178f9901721d843e987b30ebe1f5c3cc877500161c0c38283d514a206e40db8015002603dc0eb82ef060e0c2c18487670d1a11ba3b3cba116e630e4029866a8e770c0c8178c6b060640bc63283b718f2302c03e805b068a03f47cc80b90ebe))))) (q (q (q (ReplayFast.packedGroup 6 0xc041828275065e009418383031ef6083c03e818b01fe002c58e87371e95062e0058b2301ff037c7ff40059f82004c381800521163b1c0058fa3166501a636886c909fe062a002c0130e0606bc7638005032e01a407f84770e063b1c36486d30a9d03fe07787031d8e004c7bd800b163a03fc76582691062062403283d5041e01f400586c10da21c240b38029003a03cc0dc87790fa21e7417783070612028c58c84c3078218bc15a406987aa004c7bd820f00fa1c0c3848705065606d4034830b01ae2674403899f0b1e121c62980b904d21e7a0dac00b0e061c147658767160d065e1ea80ef0e063b1c00587090e0a1b4c5918c930b1e20c41698329184626741868b5d008a028c7bf847308ee3c9c5c48c85191e14b451f400581de1c0c76384e11ef6083c00586d10d921c2458f8c5f187631c402f84d30b1e20c4002804505a60ca432980a309ea1a52002c00b163e065c3818ec718e203bc03e8b5901ae02e43ae875f0ec61f543eb87d10ea61dd43e2800504ba178c2e8400581ae01f40eb81b505a600147bb808a835f004c84541ab8ec602e20c5c6530d2901a6384832b0e061c145ae8b6f0b1e26747bb82d31061004e00586c90e0a1b4c00980c9040601a45f08be916222f54040805f068203f47d28bf32072331c18084d517a62d2c183803d031606bc06a868b17a2172410d8ff08317002c58884a708e62f8a034c069001603a2034c01300d231343dd80cb08d233c4114877080d3004c0658469188e3e9c7dd807d04060324382818b0356087c3da806905c640e46638301060a0c1c12f834518962eb45fc87651836109c07d81db007a035400c826f01150d161dc8bbf174e2d1c32280d51e9d01a636486d10cae1c140348c4b1876315c1ea86691e8106ae7ab818b8026032c2348707043608a41db82d5083101a61dc834507aa2eba009c013001601a2009c01305c60f5c0d59039184e00f4622805f01fa40946338cbb00fa1c141a3830504be32e4213864503162edc07d80190e6a1f5c3d88fb08317002c59580130e0a0d1c1828025083e062a1ebc70500260d1c1828025083e3d5c3828013068e0c1401283d7083f03c41f9c4df019d0f5e07e870500260d1c182818b076f002c5a082718e362cea137c3d70ead062e01480250d921b4c0b3818b0a9d06be637808e8027002c00980e9835e2caa009c0e9105209c40098fa501d209bc26f87030d921b4c51d43458e0a0ee45df8bcd0e76333a138c0e90f423192009c0e9002506be16a8c9c81ff002c58e8b0f07722caa009c6c90da6004c2ac40e981fe03f47d28271035e03a403282f386de033a137c3d504de19a438d8f3a84df1b24368865719ce33f42c7826e84e303fc07e84df04e232ec7c48cea84e309c46608cfd07aa19a479d42718d921b4432b858f04e209bc1db866918cd09be381870507aa1c6c1378a4e835f002c36886c90e0a2c745958b3316820f543348657199e2cc207fc00b163e0b54631407380e60cf419d8c4480e71734632406996220b545ef40158b1e32aa009c4e708d1002e00590150e0a01a41ff800b801601a4381870500262f840ea802b068a002c009882f17c21c0c382806903aa040c5c8816d002a218480b808100e6311481786f901fe41a410a8207035e330207fc4d1197101ce0058013105e01cc10a82071e6a3302039c0150026002c4178be10e061c1403481d502062e440b6886113861d1c3ea876d01e6016c0af4013802a002c034870300e603fc81786f908fa0bcc104801309c617844a18f450bee2f42179c703001601a436487050da60bcc2468be485e71c0c03486c90e0a1b4c20f83f30016016c179441f8016016c7a282f397b63e145f980db09b202e43b087d30f66137482b8ce881ff01cc005805b01fe02b405a801309c633a44a1841f085a3d145f18be500720bca07fc00b01fe2f945258c4a81ff0054039870300d21b2438286d301fe12367a283f383aa00ac25184e30ab103fe7bd80ff0016016c5f98bdb17aa3f6c26c80db1ed23de400782b881ff002c034805b09ca2fd4674802b085a3ca45f18bdb17ca2f545eb803901b601bc3a387d50f16123c7c1407380160d6c039848d205e27047a2874500e6123481789c10e061c1403481d5020600544308f4500160d6c5d180ff00b60fcc6738bc3172e31b401a816d00fe303c34780b887e701cc246902f13821c0c382806903aa040c00a88611e8a2e8c02d808107e63e9c05c43f380160d6c817873b00b61d743ea87470b9e19a41f98b848b9f1d743ea874700b60fcc5d0448d81fe002c38187931e8a1234109820900263b1c5d3448d81fe1e4c7a2882900e6311c00a80ff0f2612343b784d309aa173a3b7d01f10c23d143b7808100b63dd23b7cbb1077230fa246cf4513ce1ed207fc073002a002c1ad80ff205e27047a288610e8a2e8c4e087030e0a01a40ea810301e63d147d3800b06b6016c3d7808101721d843e9876f0e76236c334848d1741236e02d848d17091cee39d8bcc8f5f016c6368bc3172e01fc0b68f6a81ff00540398c4701fe1c0c382806903aa00a43648f450da61ebc46d8a3b9476178246dc073002a311c82c80fe8f5f1c1406688da81ff3e9c005870317e62fa45ea87af0c8a02040058f3917b501ce00580690e061c142708073169e019c1ab8be51ebe) (ReplayFast.packedGroup 6 0x292e2098718947f145429e4a3b8a16164a4f3c065044e033a4e1c05302020eac4e0c18302991ace1148166868b01941a246b18d661ac438c49bf806601b24cfc3d5041e06ca4cec3fd019d250e1a5822b083d236e115880690c3053c0ab8105075920c62b685151e4d20be2108466891b089c032848c9053139c3e7480786b23b6a3ebcee50e7913161c683d8864b0c9438c41f781ca07dc26280a08fab101438c47d382660a6401747d18a5a04aa3e7c3590d391f363a3907a8f930f4c1ff47c784f20ad23e2c03700dd1f0e06d907a85e30ccc7fb82f08f8300a408583af05691eee229867b1e0e18ba3dac20503b200d403547b38e8e3df422047a386160ccc03f87a1000e1e8a3cdcf9302bd1dc6077825c885f10c421786dc85270a4c3b8879a8f5f035c01e830f0f411eae309802e8f533f1423747a386663fea3d0c07b1f2d1e7e02f8f4e8f3b017c7764197808e065a3ccc0811e6d1e4e19a87a88f1f01847bc478b866e0d923c4c6df1db91e1e2e18ef88f031c1477e4441840e11023bcc00b1d95161e36f858680df016c037407180b601c2036c05b00d906ce03e81b2811f01ec04742f180fe0bc20dcc07d037111ae030846a811701ec045446780c2119a237c06108dd11b6030846c82bf01740af408d80f6023217ac07f05e912460408490876f1b7c1db47758fa61f023b8c7d30f111dbe3ea907c8e631f54398476d8f561f3a307c7c70c1d1d9e3e387cc8ecb1f443e147638fa21e0239ac7d70e691d063eb87868c1f1f2430740198e82006239ec73d00311cd639a80188e631cc400c406b81b2016c035476180a240a23afd0151eb91d763748f248e031b7c380475b8dbe3b5a3abc6df1db118c6370863087631b941d843b38dca0eca160c06705810fae38283ea8a7f1b8c29f45ab8e0616aa2d6c7030b5916be38185ae8b531c0c2d4416780ca059a317c6e10c5d18de37086368c671b8431946358dc218d22a2c6e30a89150637185408a7b1b8c29e45438dc6150a1d7c6e5075d0ed637283b4875b1b941d646fb8dbe1bea37fc6df0dfd1bf636f86fc87db1c141f643e98e0a0fa22d8c7030b61004e23d80128eab060c82147458dce3c5a3a1c6e51dc51cee0338eac8df3002c59d46c180162cca347c00b16451a2e0058b1e8c87002c58e45d180162c622e7c00b162917360058b0e8b23002c58344a780162c42247c00b167d12361ac8ffe890f19ec38c423982fa08e223ec065043606240b3406b978a01aa234c21b00ca05fc7a943d78cfe0ca21dbc5791db90b9e19b80dd06bd0ae67ca879884e31f543b684408317087c2fa825c80e7178428e85ae802b1c4420b4013800a412c002834b0e0a0ffc06587030da21b24009801507061a6c56b864f00e60b9a00ac013002a0d6a009c00508022f7c002834b0e0a0ffc06586d10d9200541c1869b00250056002834b0e0a0ffc1158401002901ce3448ad08027193c17386870c8500160098831002600147a2800b00e62ccc65d8bc3059a0ee462640b980f6035c187803d011501ce7a28709010202e416682d300d2422c10c8f711ebe0cbc0eb81e9203e01cc138818b1eee09547f580810e06084c15c8f43099e134c2f083b918a50ae606b83b916a909c60348bad17622f2c5d48b4716ee3ddc13080d70076022c3ab87550fa61f5c3c4878f0f460a5415c865906c102e600587071656106c04082191ebe07a40eb8f711e8a002c3818b23161e3e1c5838b0b066e0174109803b04e2022c3aa87d70ebe02e42698ec7167509c600583070616407c58f41af8056119207ec225083d03a60058b268027002c074800501fa004a0cbc70b0d821b4c239815308ee14f207ecf450d921b4c23b855480d3017402f8bac802706941ad800b0e0a2ccc07e8b410cd22c7c1a3830500523ca41128270800b002c002801316220b345ef4013800a002c0348013000a40bc38481af076e065c16682c70652329c80183d50e061c1463e8cab0b1e26741848c24832f0edc1ea81af00260014817800b07ae065c1628b26832f002c59187030e121c1458c8329032d0f5e0058ed2876f0014817800b163e0b3463141af800a0b2c0d743458436033a137c02d08c906be00582c9164d01a659582cd1939004e383841b000a1c1c1648418800b1c0c0d78ec7000a002c7d18b10800b004c3818005197601a47638345045e3cd4660858f193a002c59586c10da21c241698473196a18d45cc8c2719021c0c3848c6506520c244df8621198901a6002801319763014034902518ce320406e8205188a0cd402f807d0da21b2438387090d6a193c662826f0c7a3edc2c88f4f0cce09ae13586bc868b33042c7826f98ce320436886c90e0e1c2435a864f198a1a8c3214069988a002c595806904dd0bbe1a9869e80d3139c38186c90da601a423b85e104521552137cc05040a01f466084d31732138464080dd00be0cd405c87610fa61e3c632875b066a017c35086950c723e0a002c703035e3b1c00241b58b221af2002c013000a06d45bc81b50da21b2438387090d6a193c38d8cfb0c7a0fd43a141b580163e8c5a04197861226720c5d04d187d03fe02f82b8800b004c3848705000a0d4c1808305004a09d419780ff01c23ffc07f86c90da6086c10f8ff10436002c58e83b9161d03fe009800506a630d438483530e0a)) (q (ReplayFast.packedGroup 6 0x98479ac34301fd3ca60a9814d0b8614f2792c42d0935168e2d181d49e2f163c0dc4f0d8a3e10d436e4f0783de055a77ec57318763ac277cc4e5086a1272776ceed1df222a4091895a9df3047409388ee9ddb233c49c811f140d1ff63ec87e1024e1f723fdceed0ff6048c3fe4eed823e047440b4ee58e0a1c62771c6070c453b76387882c9db708746124ed99c0a1adc3364ed78d6e14ac3134ed3879a3372767c7171d9707f40fd804d01453ab6308862e9c6718143114e058b96164a6c2c6850c1219b26bfc67f013a0caa6b9c44b08b600ba0d7c01d035d35a608a83a49a030a8c1da4cfd88ae11e267dc07905c133c630486bc99df0e44675c3f518c9339e3948cdf8af23b3a66ec7290df51606397858099b3096420e4cd5887a14ba667c6750e31332e03c857b08f1331e09183a2998b049c1d14cc18afe14f265dc38b197304741d14cb587160e8a658c717065532ae08a81fe994f1bac2aa4ca38b7615ac4154c9d861a0c246bf4c9b9ae60c2c7194c978c0e1892649c50b0abe048c2984c8f85d60f7a644c033169713445a54c8585d619ba640c7111fa531ae6358e048c1f183c00c4c7d8a16172c75d4c798dca1c6263ac5cb0b2931c628e85ae98df0d743544c6d8cbe1bba37fc6e90afa1bfa635cd8503b63862633c68d0e3d319617583d898c70a0414186dc98bf1b7414183ee89231344213846f1f36124262dc0f10a0d315e02f82610e61314e26a84270c8a11ba626c49d094616dc1bf413f878604fc1da4319809a038c18c80a29897088c1f281cc897316f425c8718988f087c0674317868e0c5c13a82fc988b362c01d8dbe9883197c3144c3f8cba1bc261dc0650aad30e62df856b16bb14545ae4c358c0e189a618c50b0a61302e3748c0a964f2c9c2334c2d9ad205d46a84c2b80a6054a605c5751815309e2858eba8fa340dc045404180821f42612c351019d308e07a80fb1aa5307e26380a30cf2141a60dc21d019d304602e8f6a8f3708343cd87770365303e131830d2069302e3938f0c85730ccc1af82b92069302626c863b08dd30161f28f04980302242574bff8cde0fc417183e886470c8c5fdc0e301452fd620c81f30e312fce2e2809d04012f6e4a1841c912709642dd8bf4911f08bc2f4488b8c0a1892438c3750839218e1e68756909f04ec1d7481f85460eb2400c1430fdb0f0c1d7458b8e521c622c0c5bb0e310f262dd853c82af040c0e6415182ae00740a8424f8d0e1c7a0f1cbdb111e078c1e484ff10e1078e03d888b100201f40f181e5049e224c2c0887104662fea1e4c07d00f6222c40081e5022a02041e48bbb109e2dfc43145819116200412788930b02162c427811f0fd91bf6229862e8793222c400824f112601f403d81e503c60454093811f0dfa207c3f686cf07920eba445c88b10e2093c449872717fe2fca445c08100fa222c5dd886297ff222c431824f11262efc2ba887097f715f43f64b638a2e14f2445c5b90e06020403f888b16c62f5c4474b63849e224c36f872516c61c625fcc0e50a0d1bf6127889304661fb439483cf0df92fd6300841d128610625f9c6e9049e3c344494bf18e4a1c625f6c28f06252fae35c862697d303940514be387160e825bfc5b50a2e14fa127c24f11152206040807b16fe1502127c24f11012f1e28b85428b331cb41c186b4849f2e2412788710b321bcc2ae884f16ef115c41dc5150a81093e2cc8b7717122f1c427883b10021bcc12785610fd92f1e22b8544849f093c5e34b9785560ed241dc4f316ee2e5c3f6883b0b322f8c2a2884f17cb15843794be3810201ec5bf4b97972e2f1a5f0c72b0e312f5603c81a297a3172438e4bc78b322eb603c8b738796068a415c5150a7d16664158863022a01f4040807b16b216640f2884f0d762eb4400482b90562f6c5b9482b8a3a2f1c43881150b6601f403d81e510022f444158bd503861c842e485aa97b7020403f8bda97bf197c3784bdb91162f5e343867097ab0fc42d9870303860fac3638bd38e5e1c625e8c07d20152f36397825508312f162dc8bc4978f2f1c4278bcb8aba1bca5e3c11500fa01ec5e381e510012f1e09e8ebf0fd92f160e185aa9787115c7804bbf80fa02045ddc5cb0b2d2ede03e808116b12ec6396838308392ebe3968718975b05241d1881e9753051c2a147ab8c2a1eaa5d3c5170b512e8e0e1837f8a3a16aa1b6c36d06fd2e8635f8718972f08bc03e807b03c52e462b5860084a7094c12280ce9713156c3794b85824e07925c1c22f03c52dfe21c84ac96f30aac1d64b7780fa02042d985bb16ed06560ca81fa96ef213c5ac886296e72d8c4474b6f86a62dae13a82fe91032dac4404b6d87821d0a5b5c08100fe2d825b3c375082d141626f8505019d2d8e040807f0cea22044458b618c0e19ca5aec1490a7d2d66285859896ab0d441f29020801f017c3db8cf51eb63f0c00780fe96a702540674b4f8b6e16ba5a5c427168f11bc5a0c1b100dd2cfe10f80ef07e52cee01c8b3381b601ba598c5bf04012cae01c846f164f06c40364b23808a028258fc5dd0a3a16a258ec2210212073258cc67f09992c5606080bf0d352c4628e85b30ba616a22a5c1670a96068a587c103043207a40e642f18612098c1784b0b881a03b47bf81f1009a0c8c18f80a110c217043718a4a960f170c38c4a4f8982) (q (ReplayFast.packedGroup 6 0x1a3455c507582ce1562834c68720d141ce29086dc9f032bb42e58ad898eb21b44b94bf18a16381244ac55b0a9d0f7e36f8bf086ef142c63a40ed87be125c24a85b7013a2e8c1bb81ff03fa16ac29280ed065e09d4029889481db41d41a380ed060a3e0400f824102a50dde5d18495092e07040de809d20e60cbc83a83771f0141d601280c5060941ce13a82a51129162e36f858a87bf16dc1ef837ea0df1a1c38e487596c221d282fc375065d225618280c5005d1316262894890eb19c43438a2a90a31184158863487bf13cc1ef47ff9316049c560461b8d121c7a27ec219019d0f7e0d282e308f612dc30d84fd07be214483990230ce621d452043df88f60b8c4f48a210ce61ae41ef44fd892a125c27e889510321ffc424886d824e32d227ec49505c611ec82f886d20de13f48368aa912e6049c83a9071850e0e9a836cb6117ae2b82831cadf15da2f7c575505f85c611ec8384b1d96c219cc552896f10eb1ae4662486d90ea2d844364a6b8d061ad2428d02314ad186e25b85a720c612c430d8b1d14d6214280ec6030ce529ae2ac86cb0c5d251e09383a690a3186c23d81a505c613d483681a505c6407442881a505c62d844a381270e52408c531855d210a14c2428c1a50e5221442ae905f204631b4535505fa046297a80ed05f203a27ba44ac2f9039641bc01780f105620cba30dc61b0962213615386368c370be40e58495092e0b8c23d861b109a41da441cb6117ae2aca30dc4f505f20f9c25885a7092a125c38182e308f613dc837806300ce186c4418b6117ae2212441c8831132225437bc55d18d9186e38690790c361b7437b8478a11328345eb8a0aa0db41ac8368b612046290a842c6b70ce5420e153832e928f408c4a34851a04629b2426c85116c22132840c81b16c2208283cc72520c21942831d06320f141fe1a986b4a0f3169c2db8703174241e283ec079033941e658e8558a0c712dc2d385b7092a125c38181cb05f21c648319077a0de00bc07882a5065d41d61bb832ea0c71afc8315073a0462512838ca1d16c22882837c2f70392033a836d023148941ae5038b61141541a63468a30a0cf14c4832c6bb0745418e0328558a0c30d4c34d505f8ce61ae430383df13d53eee2ae855f11ad152e114854a8fa70aa43e947c182021f023d0c0d70f4131362728c4c993b196c3784c9b993a326a11cc0d904711e8e06b87a2807703dc01d408f807a023a78bc05f1f753b663438ed8983f084478b479b81ca307a07dc0fb0f351ed60bb87b4a0bb03743c5505b8b763302826c5b9209940a62da90289fbf08947ef4fc9844a3f222fecca30bf93dbe1138f6ea0b319644454ba38b722e8a5cbc3c1172d1c9e38280c50186009c38180c709460ffc00246ff87260fa22d1c2250b45161e3938586879f0f3c37f41f7809a07da75cc34f1d71415e81b90530145415624f849d0a2e10b42a15053803e0084828c2ff019a1272827c6450f1d41360e185aca0970084824c4dd0939411e0e190418b5640f636d83eea07715b451f503980fa01fc8115037817e030417f802d093940d62738353019d40b63048672a05704541d3502983863fda813c08100fe2f5a812c60108d21542769c56d0a792dee3738ed2964f15ec2ab400396f6000c0088b26a0431b64329501b81b61e3a80bc39307d5404e210846aa01f0c241734b4789ca0d4c34c478f968e1e3a806c4e7200f08ac2f04a5d8cbe197452e4e8d9d1a3a443348e6695e3197c32e8af0a00710f461a5001887a30027fec5bb0a7d2a3e44586250c0e2a3a2d1c1110b45201e03180df100d2c8e06f8b229ff72484493843d12453fde28b85aa9fe308940ab4fef8dba10bc7f5c619005d3f962ae86ee9fc70fbc1ff4f0384f63c0a7efc4e30b4a17827edc1091fc13e5e3958f969fb31bac326469784e60b0234ac695019a1a5a7ebd04903713f561c586bc8fc71f8c2ae8f4b0fed3cd63228f349fa717141004fcd83d602827e5c11519453f262d281ce9f831b1435f85588bfb01942ab80c701862dfc2f040f581ea057a2fcc5fd0bf21c627dfc21502bd3ef60bb803500d7081c0354fbb80fe09a439a4fb98ba6073a01dc03b03ba04aa7dbc0671f6b1bac329408f861e023a7d9c6751d593ec620787188c8f1a243234fab80ca3ea636b86cb0ab13e9e36d86cf0ab13e962e48c3a9f4709a43cf4fa1851e0e9a7cdc33b1f953e662e98ec29f2f19e438c4f95879605327c4c173040e08f27c3c02300361b9437181528f67170451f426d8f663d9a135c26d04d53e1630886309f071b5c36585549eff1bac7a746558e5a3b92328c6550d96194270dc5c1105537ae6f581711c353dee008846e9ef3398c1858e729eef031c0138f689eeb142c2974f718db615627b5c813104a0a3c4434f698cee12725a3c017000e2d1a7b2c6750c5d367e03280631b3d3d7e33e87189ebb1ba47694f57824614d2595c42116553d4e84383609e973d2c37485791e8f031c06180651e8e17827a7c0650a2a15527a5c0650af2155a7a4c6890e393d1e28e85549e8335140b98d189b3f367c7a08d0900ca018c0b58d189e8301946cf80631a59367e6cf817102ee366a6cfcd9f02da374a3fec5b9038607ea3fdc7fb0ff93cfe2dc87189c3b01940318ded1a8605c470e4f3b8cfa18da79cc6110ca51e3e3c780fe9e6f) (ReplayFast.packedGroup 6 0x421258ec28f15cb0224189459f88f603b41719051211e2f2c376905303ae055482b8ba1024e1bcc2ad85a70b66167c2d08b1d139642342a78adf051e022436787811aad169e2ad82e30e0a11ec1bf85a72192153c35f86eb0e321cac56f8c9d15c9432658e872b0e321afc2a74ba188f60b8c5e58f030e0a431c5b08a1d0b662d843388673143a426c34186030e562e8432b5051805200ac82850c7932e28a44fe843d21870224256508fa0a641b424e908f1dbd2ebe02780a087bf0e2c85f40ed81da2ebc1ef837d218543161bc8bf0a1870ca419582a501ca0282860c9f913f642d63468f54a03b1d142ad906694d7407431a43df81da0f7c39682f914d60de485a50bf850e0e8285dc2e121732c8c1974a6b94d600ac8244a6b8c2218c431782b1085a3b7c24e43df8e5a0df485d847b01da42e453583df217e2afc53c84a907161bc431083a0a17f0b8c85ec47b16c142ee5bd90b4a17329ac1ef82e301da2ebc23d8b61216221b44a94a6b87be2ebc5358ab110da25ea535c2e314d542de2ad90b694d70df4396847b14d542de28e8a50a16b1ad426e82eea16310f42544a6b94d619c284dca29205a289a84bc127212b4194299508d952a1574542508996c2422421e8535024e1bcc4c450898de62a52840c6f315f131d6850896e87bf1c1463a83df0b3e423263ac2f7211216cc63a908103923bf2844c47b05c631b4835908917962882844c6710ce62d8434186030c123f6451350818b5640c636d83ea98eb0f941bf4c6d945a2d8451b4baf8e0a16e40e185ab0d8a2eba5f8c2a706512ea61f48223039d03b6076837d096e0caa56bc07d00f62e12568c4690aad2b2e757853d0a7e10b409a802e93a308cc2f6458b8b961c82262c6f315c5117e2e0845f17510646081814c82ff032c0b340ed81da13142e2809d0b16274452f81d503fe07f4565817f0322155a565cc2b02a60cbc00f903094bf00a40158305019a128a4e8c0c901962b424b4c1150f2d21d60d2902290cb00ac01081528b17131407684f50b160bdc04e82e308f6219484182e317ae0b8c5b08ab290cb027443a896913a211ec63646f787160e922c5c6f70b160be417b809d10ea25a44328abd153e2aa484d8ab10cbe297c47985630ddd297e04e85c5049a2fcc0fe8139025a06ec01784931f59219604e908310c9274604e908290cb027443a896908f621945f889d114bd21d6013887494bf02742e2847b120a093452f81fc90cb02744328acb15ae25a432f8fe51589162e38285c518ea42042c58abea1030bdc382809d0b8a11ec2c5889912d22fc45764f9f8a3e00ba63acad9211a147c7ac4a658a9e1b5c7ec49d182462742530c1150745297e0d28b5894af0de419749698b8a095427d81fd03763e42120c241019d1bde17b82e308f61bdc4b48a5721562f5c8168a3094af171438286e1013a11ec410909509d613ec2ff80cf149b06ec0fe49698b8a1c144a4c6e1175d21d606384a28def0b8c23d906b0dee25245b0887509f22fc450e494988f60b8c37b908105ee02742e28b5917e2069451081fd09ba094a37bca1716c2284a262c0ed0dee0b8c23d9089149a13144a4909712d12946375854e948b1bac32b496996c22f5c559897d18ea29824a4c2e308f6425c5b08bd71599131637b908905c625a4522894907ea1312522c2e308f6297c5228bf109e6295a4b4c0ed0dee25a48444a4d85c611ec84b8a5116c229345328a4314be256a532d09714a211ec1718b61149a42c47fa8a65205a19444bc4a6588f60b8c5b08c7508f62fc427c8a54949b2a6c4b290b314992946171896914a229144af8a5f835a408a528d09712d242c47fa8a5114be25ec4c486f10cb619444c04a5f88f631d45368a5f0de2196c3288a6494a31c9485886b5068e3e7a4b4ca5112d22a7c859c1270f2d42c6272835315a1425e8478305019a128c836c43520d941fe1a3907ea11f0a0c13a863098eb06b45ac4ad1860a00b425146f785ee13d484786f705c611ec5688c75212e2f5c61f90ab156d426e2e590ab1e922ada84bcbd7157d31d644182e308f62af481690af15712b4e290802e95a3422417b84f501da423c37b888305c611ec84b8ad317ae13cc8578ad10a1631d4298812712e626042e58f4898eb157463a4ad1958a2b442ae865d0ddd2b4e370847b213613cc8558ad3205a2fc4573509b8e0a426c57585bd17a5425e171847b212e2f5c4368988a15f18447ec50ad8dae1b2c2a750a987e21c7a84bc47b160640b48558b00a11313d4171847b211211ec17184f501da42a42799096a157114c756509797ae425c51150a988f613cc84a50a7844204240e750a588723ab2851c2870c69424e14384390c6941b6216862ea0c72f2c50546f7a11e13d407682e308f613cc37b488389ca1a6a37bd0a30dee220c636d06d17ae2d8484946f78dee2af455f8bdf15611bde831909b18da262437b897a98db049c852855d186231b456550a597e22b62851c875146e28a451a8a210dee282a850cb61179625fa847c4dd211d2b4e8168ad2a13f06941f5509d8c0a1964311509b97e22b5a84cc50b0a65425e5f88a18a1070dd484150959442282c5f88a168333066412e509397e22b32848c3cf04b9423e07684a30866423637485790a9d422e39d82d8a10b1b9c32650798d0e1a3457350778d0e)))) (q (q (ReplayFast.packedGroup 6 0x444e30486850cdd4446329864d057e1a6a887c5e11f5544364ff8a1921ee28d2885c0bb018e141a441c6530c9a10dc15f8882a2131064167841aa20f28444fb8eb31441441610e81faa207115c7695101a1f60faa87fd0fb005e43f60df8efaa1f70e641cd802e82ff127c0bf85589eb33d6426650f9868e0bfa87bc4851c0943d637087050732185436e4ed38a2a170c76950f3890a3b625ffc6090d1a2ffc38f50f18b8604f42c2854497d704f45f5509fa13e1652877c485067d43b6637841a9d6f1a1c2428eb7049e19b417183f10d6e0fb40d28eb2a1d742fc31947898c5e1e2431b50e9890a2f5c873c2e307d243961f8824ea1c7045483850dd819208ac1c350ab8cf642aa76bd0dd074938162e58bbb1c0a069435b86730e420b8c76b4cab874a0c4c0418caaa1c3045411781faa1bf195c4e550dd850e18ca86dc6110c653fbe382802f07323fba86cc42d0941435e1478c40a1ab19ec31750d384660782868c6791dc9433e3758feea19b0a3c61a5085851e421283fc657138d021e043907f07a1432e2b68acaa19306941c34a8195023bee1f78efb07d5431e37186770b82195235dc6bb1c09430635d9084a16f0e2c842c3a5210a189a85ac1151969428630a829b0c610a7e30a829f0c61426e2a184391869423e37586dc810f13d404385170b6a15b429e908d885a4122842c439022a150a4c9c9f90112264a83fc831010d41b62b88910a0d70cfc57450578b0a14fa80eccb50de604542ad853e9ff716d428b805700a6150a7bbc657136d3b5e1f883ec97d709341004a818d9e19324d9cbeb0741257e3828ebc92b7407450049538d1a1c72493ced70d792296143808305c60cb23a2c2ff07d11b9e35f86c30c99021e04384f507a116861c483ee87a3137424f40ed8d9e1b643264087810e03b433b867908f62e8c1e88a7912be167c4db43d187a203b45d180870b4219d44ad86790cae248a2d0c3d1010e03b433b86750b4211ec83645a18cf23ddc33a86770e2e168423d8f55210a1a0c84d45a188f641b44d943d181da19e433b8ba3010e263c4fa8935011219dc82889f4810f03b433b86750cf211ec5d1808707a225ec49e892b1ff6254a1e8c6770cea19e443690c6810f11ec49385a1203a03b433a867717461d1404389270e1e11ec19f8979114a25fc37386fb07160e8c1e88eec914b11ec83547458b4241fc49345a78ece1eda2d0c927010e03b45d185a10cea19dc4a7828f074e253c23d8123114a169c82b874512ad169e85a89508b43021c49380ed0cee19d42d0812708f60cfc2d38a80924f249c846847b2161423607686790cee2e8c043886d1241249e07686791746021c33a886d124d021e0768677174619d423d8087211a423a84dc6511e06426c0e49040a11b11ec8468f770e2e11ec7aa8b610d060b8c82086510392426e15f84dd1e31423e4fc8939011212ac4fc508da11e4074846508f8cee19d4860508d8cea0cfc5134087974603b433c847b07a619d433b891f1326021c4c650898aba287a842c9b3216a26d2823c383082d1e2636c87808afb15f43c447458afa1d12544c3f10e411686147894681db13d4076453387e20fa2149c529074503b62998b1d052603b454485a112b52a2623d904712bd03b60768293151226dc53c907f8112414623d84aa9513168414980ed08f62a24828906d8b3e195c53a50519366411e6368f549513263c2cf89f4852714cc58e80ed0526411c544895312563fec2d0897a9ff70a3c21e8ffb1312189c35b86050a5e26042ad87449ff718a432d862713021adc85b852e951316840768533163a0a4c823847b20a2411c23d8ffb151240744bf833f16f625e2544c94f1512181c1478ed71fa93fee23d89211ff612a2828cb1d20a241ae82b901d067e1bcc85b8978a0af253c1478fa10de614b461a5051963a24848588926a08f247c2d0847b127a24cc49c901d887a2d84256830d20052c762dc9046852703b4149886d163931d639283b6963b11ec2d090c6852721b41494a8988f60cfc7d08a81951a407454445a789fe049c5e583a7051e2a02149c2930b4341b4824433f8c121a3433642938a660f4c23d85a70b420fb41f783f10d9e1b64149833f010f021c5b0429398ce289c149871e8b4f03b41e9847b163a1cb477285a70d861afc043833e98db1a0c2cc433fa1823d54149c6830c99021e21e8f55067e12b48018089010e098c1498c0e963b2d842d3c9f90b3e264a299c0ed20a2423c2998b1d0b4e2e8c4af45a785c611ec39685a716c2256a58ec53301da414484782e318ea2c7478182e308f631b263ac47b01da0b8c828908f0a6641aa58ec9b714f22c745584c6d96c240b43388aaf17431a0c3284657851e2f8a2d3c5b903863b9436285aa8b3f0224255453381da414484790571e060b8c23d8c6d0b3e169c32b8989152a2be42dc81c303fe10f42d581150a1214ca32bcb610ce619c44bf86030c121a0c2dc81c30cae2bd22d3c59f01da31b4828908f1e060b8c23d8ba11746169c4bd9089193a42dc4c045a788f60b8c5b08c6d18ea428437985b30b4d2e8623d8ba1174624f25d0c6710ce62d8434186031272426c2dc81c30caf195c36685aa8b3f03b42cf9051211e0b8c23d886d174131b639284dd093a00b483f82fe974331b48638b610ce219cc84d86830c06) (q (ReplayFast.packedGroup 6 0x1b943438c5f0cb21f4c56a903f8a3e185c847502d87820eba562cf5d137640b45624cab8b72070c1c58cab0e420b8c2e49040a05b3d745568fad1546172c3728abf205a06948378ac1206e29f481ec485177540de3968a98a05b172c54490169f5b0e4c0e187811ded26f64de860714f13dd632f8c5e9d6f2cfc0d14eb39e06193a63ec2871869317e64b86a7061221125d6c2c50ca12b1632b8a0e953f1a0c4394a9d986a14b41d34a998cee257a542c02921f92a0e32b89b08ebb1ca43ae4a798a163f52539c5c90e4129c60d281fa9407172c4e5ca8907d126de0b385549107172c38e487782460e9a439c2e310891d6e2bc875a90cf10e4313485d8d0e2112427ca6103f5212e3828c5f1df5211e24b90fa8ebb0f343ae48458c0e19ba421c183031207ea420c4e91f5920e62428f548c170a3c1d044259e2226da202cf1111a50a860918cb484cf07ec0fe8085809a054a039c085038601cc133842500e602148818ba304ce070c88f85b90dc21c1437483cf0a3a177436e85af0736182a039c2a1010a0e4c0e18781202e0fbc3a186e100e50a8604281c307263bec01282a080e716e40e1870507fa10142018ee51d9e030481b8073209920de06585068f971bcc2b087ad120902167ae808507263caa3d6c3c3109d1e262e5906e8e6b138c24f46fd855618ca331c66306ed0a861c9867b225a06fc30691270c5e18c422682a08cc706941f890168c1f172c0d28f128c1b051415983b28c1712740108153226116861e68bb08a5f44c4295c05103fd11fe16286528337116c319419583360652230c6890d4d10967a5867b0f121184887426b8cce3f52133c0850dfa099c135847f1472109451b450d8796143a23fc47f2206021437e826704d62e8c2e4850c86470c8c20e443b8b9228347a4843b141114365e5850c8a1f1c3c20e450d941641bc506447f8dfa0214133826b14461094510443f810641442d743f987160fe42f5443b8bba1bac888442582362e8a1fcd0e10745099e0e185b904cd0ba6271849c84d7021437e8ba30b9209aa149c0bf019a141a135c1c30b721c841f883ed07d61b6c1c485af20a60e8c08a913084cf447c33a8f65225a116c22586db07320e6c76f849d0b5d06d62e4904c8237172483740fb85c619ba042c08501f6286c50891031796280a07dc08501f628dc37e8a01090a381451240fb8dfa021488180fb20c6046c2ae81b50db2172c7ba84391eca41bc88641b5a2061bf40429133023743dc4fa40fba20628142858a2113ee121475d85c9220e069413586f3143e156c13340858dfa03ec0da8a7f22062a8c042855b07160a4c56c8cf10d7a2b5430186eb0ca63f6478186830e3e1c741f885c9106e0fa2042c86915b21b84382811b0a12021430886eb0dba43d43298fd9073635cc1ab8fb30c661a6c15688831dbd021656c89c70236143c28686b70716448c56a83f907ee1a3419f866f08fe0ba4042852b0745021643588670a6a04a439a903f010a12ba08dc38b10d6219c30e852f0a6233c435e8439087e10ec08d8ad50c1a3ecc39a8adb0f961a1c33186a485f70af432941b5884a168417d855b0a1606d48818a87223a121475d81a520d6172413342fb95da22641bb85cb034a447c1c5872107e20e1c1f583ed05f60e6c6b990ea8b4310947ba84390b42182c0dac37718fa06d2305ca87090a3adc8358fb315dd168657684818b96179a212d103226a2ab207dc6fd01f612045e58424888b0b1c23c4425a206120453889af1082211454f81d707163afc1d183a1007e0a1c144844501f204ac3b48731084a120c254444590862a7c67886bd088a2a72240c85d158a440c54c838b0de60e8c1d08529050e33c435e8ac3088b180c24040fb8dfa03ec22244438e621eb422140fb979603ea135c609205a1af417185a084cf447c37586530a9e3c0c81e40fb84ce142c307850b1d66075c1e986f30ac203ec759807d03ae0f4c1c583bf07420e8c02f826b007e182a41bc6db0a9d183e41c838b0d7a33c41d0860315060a1c240c6330dd620da146c6751f09099e285861d150a21dc43989cb07161bc435e83a10746180c1338287051a045408d86330c62116c38b867522622bac0d2865d16b2120430745138cea18da222c513088a440c87b838b0de60e8c2ad8563022a23cc1268bac8a2711148818512906f116c2258653057a43fa289c83714f2172c38e89530d0e29dc53d8fb30cea116c22591191f09111688181d70c3a0f4c425884713622aa4539848507160e8c1d0828d0512182c35b85110a2619cc398830d0f5a1114256460b9d761af475982110c1603dc89b41b5952a38142e5838b036a199c38e50938c06424a89bc1b305ca1cf289acabf21ee29f2899c50b06ee3dd429881a50872045488f87811df618d400f871722614476543911d158e3acc576513183f607fc07080a2a25f142c759512da23e1e04318512b890a12a2894c2ad0c6d449e30a861321fd443e88f867b0c5e18c42268eff21fd1bf633d910f223e1bf2887c67b0386026488786fc8133171433d8021013211847ac51258e3a158c2e588eaa2472b646338ad4a2430e2c1dd510f837e06ec0e186150c263b7c88790fea23f1b6430a8efaa23b2b1c2858aaca23743ec1f44285804a0a1417d80cea2330a6c87f5117903243fa88ac083095d) (ReplayFast.packedGroup 6 0xfe420286db0b861f2c2ad853f028e14f419183930732112488b47cb8de63d7419184050726289436d83f90b86273c1c48a8287f30fe419187cb0cae26f44d847cb87f2195c2dc84050db6070c2d7847b0d9e181c19186d90cda0cfc341864d13910fe63038323080a0e4c1c48a0507f2401450843f9864610141c981b50f9628142b088cd0c0e1b6c0e185b90b5e093423d89270cda1a1c5114323880a0e6c1cc86db1eba0c8c1fc85c310a6156c29f853d027a051c447856308921fbc87d488f91322aa2429c6f310a60c8c7ae89df07f2170c20286db10cd214e1918405072610ee7ae84258de628da1fcc323080a0e4c0da87cb0aba3ddc5054323880a0e6c1cc86cf0db62a04655842506462a041fc85630aba195c45b89af049a172c5d04425880a0e6c1cc86cf0db610945ae83f8884b2a04202839307f2158c2ae898f1192214c12688ea87f31bcc540417f8e6a05fa191ca81080a0e6436786db038616e45d185af0bba0c8c21281470de6156c7a78aca8647070c2dc8ba30b920fe42028a8107262a742028ba315020e4c36c83230ac61574464824d124e10ea191c40507360e4c54081c30b722e8c2e486db0b5e11ec363888f049a07ec09c81fd0bba1b643678853067e0f2c70290370e5a0c8c32a4e05a22228c2447c88f04cd32ae3798b5d8b86156c7a7853f0a7a051c554c449005d2a765e5898e950b09344934a81950a2a040da840507121b6c7ae8a9d138e172c55490f713592aa6863906f13c12a762e18a82950b10141c98f5d1502286c0da8607150a2804242833f146619b434180ec950b431c3c48a38950306d42e1840507260e641c486db1eba40a40e185af0bba10940a38a810b862a0c40990ca9507181c8424a818b86209486544258b86150c0ff84bb20a9101620284250b860e2c2b68a611055232e37586dd1093185c7f5461987e2427a202c425080a437c3e581b5084a1014541861916ba09344938bdf139918661478a9c85f7186417d47cb8de606d2212c405109220643e585c30dc6109454287051502156c28a882b0a7a051c86788ca90931adc3e5c4051092288455487cb084921262128405109228144c88a810ac223341268853124e288a5b6c1c307d521262128405150a1c1454087ad078221241d64b5d9362158445d4849850e325c372865b109215843f18b5d120521263728849154e2d7681f895a95031bcc21248cb993a287a460c5c30ab62d7235bc149205910962028f5d144a10147ae81b515da05241d982870b862a02202c6b7119610145b685630aba38142e58cab084a2302702c6b716da15742b1855b080a232c2e58cab1c0a3c441268ba1a0de2e82702ca850e0a1f6c45b86e30b861454415853d028e327486788be99570a3c39083f107d60e840d28f1a9743249c4dc48fb91a63c4450548eb924e2832429c6871ee9101635b885316da158c475840520c523ae35b8b6d0ac6156c465885311d6170c78885150a7a20c421c912b118d23ae35b8b6d0aba232c42985cb14063c0c4a9871d17422822465c6b7012a23ac2e18f110a2a232c5b6855b0ac614f445c88fb08724332465c853012a23ac78888cb1d7e1ada475c0950d6e2db42b1855d11d609344938bdf15412db637986b693971cb482346b790a63d740da8b6d0a2a170c2e589cb19560694702828f0d6e1652702c9df0b9641bc4f090c7207a26b24e5c5cb1c0a0b8c4e54e058b963812433c28f074e0e8408a86b910ce150a702ca370c0e19cc83784851472431c50046b78d6e43025b6c1b51eba214c04a8a1b138e2b6414786070a2a170c85b485396da06d45e5885296db0524562c5c314f12a0628a909a94f315b4415495b85320aa401748698c2e194a429c1b50f5a214c75f88f290a706d44298ef7050e325a429c6e50e0a196c32f8ef707821e0414c82a9075e07a45d88853157240fc87f46638f0207a41d7460f86b209ae1aa8650836b3d7403981b515c62ad457c826b0db60e2436c8399050a2b3c2858e050c82220a142caf903862f142e489530e3a2bd43418a8084d701cc7ae81b5156a2be45718095159e142c3318a2d1c0a09ac44141b59eba06d44e788690cae28920dac8691eba2b140da899b13be181c14286db0d9e1b643078a79138d183e7ae89df038616e45e285af0b9211ec19f89db15120e1c1f683531d65182e04184ac850b3d7404a860f138d02560e183ef0f023bec78181c307de0a0c01683eb07fa16e45d1851d0bba16bc1428095093906d65628869036a1b1c1c486db0c163d7451b860712b6401450d495b9eba28dc0e185b9178a16bc2e4847b16da256a493c3cb176106d656288691eba06d4493860f15b1249e3038fad051e0e2c49383a49f5b3d7450d860f8c1e172c655ca8907d506d60e183eb07e206d451b828f195506d60e183ef05c60fac1f88b6108f606d43904b6da06e41bc51c4b59a0060a3c50d486987261b945628f5d10d23eb45b68781034a2d64577903722392d661c98781034a3d747d68ac715da273c43d86a10d0e2d6462f847b090a196414c82a9150e2ba487f8617088e10dc27486cd222121a67ae8ac51f5a21a433189c690d32b147d68f5d10d22b64331c5cb0cc61c82434cac5072621a45b6860f0f0121a67ae8ac51f5a0e4c816839316da0a1c3728705200629fc81b8adb10d2))) (q (ReplayFast.packedGroup 6 0x1cf621180430e7908e6268842708cd082e2f2820b047143d60848fc8a1bf086c0c4825ca0af102c38c4ff78b6a3fda6edc1711bb53ede3dd910a9f57019c3284f4b850e0b7257ec1c320611ea626c82610f5121e62e1813d20ad21be64e87e680db2bf4036481b88ae3d9240bc6e9102e206c412838b0ada29842fe481b902e1bac40d80c7018615b461d85e10b6a1b3480e481b9032031c061881d10de15c461d85e116c6115c64e881a90df3afc3ee48178dd2206443788251796205a437c879103221bc7a5806500c6437c7d581a11f6d437e03280630046006c7db824d02aa3eac0cf4fb797961f827d5cbcb07961f827a5c8191d7e21be06380c310f230ec2f086e90d9e206405d806500c621647a58fab0fee048c2af8d0b10de36f42018b6d04b93eae374838b00ca018c0ce824d198a200a7a5c06500c6008c00d815502a6093443dc3cb034121e63748b89104a21642bd82a10fed21be3cb883290333d2c43d881910f23eac61f886e9033019c0318fb721be0e0c27a82db07be206415583ab0bfa23aa86fcf4b171221ea7dbc06700c60e0c16f4fab9f6e3eac2e490dea1d70e2c1df50e98cf21cb41be86b4a1c3028419750df80ce1944341871ca1bb19d4867c4571d594336115865507fd23062dc88c090a319fc42850cb8cfa2132403c22b100d023e06b808e9eeb16cc7ba49b78b7226da14fc67d053d2d8e2da8b629d671c1475948938e5e224a863cb4108cd1ea632287a91e69001e3c8874d00da001c07f4a81950201ca860c37b06d6033a85bc2a71f09427e31790a11ae5426e0778ffea10b160c7fe50818a1614c608f8530a0e70dbc20a506b9b7a35140b68deea0c70324065869aa0a71b34367811281bf037c05150518c26113c317503f8b7240fa826c67508c644a2823c5771f05410632586dc96630954598503f942216bc58f8225019d40f63498304a06f08640ea502d840207f40818c2aa00b01540a94feb99aa00ba7d6c02f037e440221bc51f086d3dde0b081129eeb174c1bf45919c7e362c1868e6686cf1a3c1b3859095031c1454043dd85c606941ee4e5d8dd641ca717c6750c6136060ea81fc9af708ac1f54d759aea39746c0830d1c6935d66ba8309061e35ea6bacd75061638ba7a6c5c906fd26de0e089b68d170d1c17e43679e9a0d9c185868a9ec70e4c1d74f47844204240b34f1b844607526eac2eb2045368639381fd04023acc0818fed00aa00146cec42d005d342e6ea8da11a1605c46ce4edf8aba23626eacd2f1a4205dc6ea4d2f82d605b46974ba19742266a759c02d00521c0c0ea8f63019633a66748004886710cc24d4e759e8e30ea732c3590d3d33562dc8cd49c7b14840894cd58a4a070466a8e0585d216ba66ac5b9142216ac24e81c11dbd32ae0de85aa97c339d471e83091cc92e864f982eb146d2d7631886d90c2618541d98b59826600ba56fc395072e00ba565c54d0a8e1b72554c35705812a760b385569507170c757802f026a14fa540c5bf17c1000e0308002947f041408386dc8497156408586dc8483092c1204a118b7216a2501c10303f926f604981fc936f14942d5499d87f626724d7c5bf17a5198e33183ac91d7006c013806308ca11e2466c4b50e3113ae5b586fe880b01cc2df8705080a1b8c3978719119a13ac34048cd80e610142b5870500e616fc371872f0e32130451f48478aaa1acc2a7445f8db6117c0e188469193196c32f8a309183070c2d7489993b60a3c51948478db6211c2d7488f87822ec2429c439109f15cc23c44058de6101227dc95b0759101620284eb89fe01ca202c4050d8e01cc2df87050f961a0438c872f00e5101603987cb09f6213c42984eb15b2142c20244eb80e61f2c27d884f10a61cbc12a85bf0e0a15cc27f86010d02172463c84eb034a3c4c4e38b5914fd214e3e584fb00e62afc53e884f154643a427f8ac0909f174c5d1480f93c20a3c51c47cb89e601ca27dcc0b00e513ae03982550b7e3bec0fe801f17d1101655f8cd515290c8e1e08418836b19643428c5e812b13ec27580ce80e706d42ad832300e6025456f84050db60e2436786d9072628741d181150f962a943f7c5c30a7d1f2e2ad852919e22b7432985550a670adc0ac83be880b06d41918073012a3d745718405118228742e184c58a2a4072202c1b5064601cc04a8adf1eba2b8c552856112021eb450e8bff15ba1bac1c583a30a523f543018653056e3c0c2999120836b0c8c03980951eba131204ac3231eba01cc04a8af9036a15742b18ab11e2224320dac0731eba0c8c8408095812a1b3c36d81b50b8610142ad882b0a7a3d3c0a3844921f506d603980950d8e06d419187cb0de6157454d85cb21ee29d4837903715651f2e039809507260e6c36783890db606d419181c30b722e8c86e84050ab6157450389b7049a213a35bc6090cdd025635b8073012a170c0da83230a2a3c442028563203a233a35bc6b7012b02540da832300e61bcc2ae8a9b0b962ffc38e8a03155e1a0c7818650880b1bcc0da42858ac623ba0dac07306463d740da87cb0db61b641cc8405064601cc7ae82848f970c8c7ae8073036a0254202cacf0b9643dc54690c707f341bc57d4323864610141c983f921be28821fcc323080a0e6c1cc86db07f2170c3e5855b0a7e14f40a384390fde43344078aa88fdf) (q (ReplayFast.packedGroup 6 0x10640d0834b13cd27064e08d291a3a040c032814d0306224a0c8c1d702d2064478c49c18b761cbc117860109be03c42f189c106961004692810313ce06840a649c1845e10644e08d131fe23bcc6864d139a26030c11291009383349c68d81091381344e07884df182e082411e876321d60cc41a0841f00ca344a875c0610b9206ac26c871ca09b08bc651853900aa075c23985e30a4e0564826810310f60532826c20702b201540ed80d51e3201b4826823c9f133e24826c77f0eea159a79bc5271e3f1d942b34f1983b6075c0b4814d02023b240364dcf9b9e3bce08089c09daf109c268846e9d9305f40b98d0c80db03546958dd10066081c0b8806d04792f7e04488c4939f08940e642b984c60c2415c49b1805a00ac1ce842e8f4719a43d149a982d6357a4d3ce4f07723a0a4d2c67d0c5d268e1148ec4931b011c7794973808e054a4a6cadd155e157457a40118c7a3cdc3ca876d0cc1003e007846f00221e7e00b879e8ec31d842d785ab0c6610b417449458cea1662490c05d00be0efa45ac3cb06ea105c439c70f0651202633c83288faf0efc3ab805d0fad1bee1e589ca8bab175426e85a88863036c7a9806e84df015c13782b484d73d744d6826b0d961bac4d4865b0cba269c4d58f6508ae2532135cf5d135a09ac4c68809086226ac32f865d134e26a4370861105f60e2c37d870910e6045451f8d731dad21ce37d871710e629e44d148739eba26b421889ab0cba26a432f89a70c22194c4398633058e2e2423c48738df61c5c3848f5d135a10c44d5865d1352197c4d3861104d626341c582fb0dc2202422d8d730a421b740879131198a248237dcf5d135a10c44d5865d1352197c4d386110ca61b84404909f0c62148416282c701d21b740858b890aa910c67ae89ad086226a432d89a70cea1bec850826b1012251445a88731346145422b904d0aaa15040808f2890e73d744d6856110e5251603c84791ae6148449b48739eba1bcc4d646fb9eba2e244d644319eba26b440484310dae1bec348869317121d6e2a7855504523c6237dc4310dae09ac4c68651056e0afc37d855902b243aa37dc5031eba26b440484ef019e08a45c48f8288633d744d6864d0d06253428a856d17a2153a1e3c057056909ae13589ad078e10c44d386fb0e4a26ac32c875b13511bee13589ad078e337a218c3c705560eb436786d90df61c3c318426b901209ac4d4865b0cba269c4d582ab0cea3b2431884570db2268c3798561116a0f14218426b928a269c32f826b1355198e56f802f025e0eba135c809111e0f044e5821d04d61a4434983ff019e0e4c331825b10e509ae28184ef04d6033a4a6c9a30de6157427f89a4928b202415586110c66116c225845715be268c1d683c517ca22d249bc1610aa924960a185850a8110c633a82ab21423b2431883b108620154097802e8ec31b5c2d585af086a0ba23abc3bb077e084c0af45918b2222ec2ae88b68b4326ec4e7855f118916462b185611361092e1fa8a54833316443b0824b124a25dc0cc893712e906661e683830b42272c3ab82e1043a039c0cc493792e21c3c344893706ba25144a6867b12de19643534945894a1c3c4b8893706ea1a2435083cd0d0233743ab86cf0d9618cc38f83f107ea251423a83e90e760b7249bc3cd082e0fc430d4925849625c42c88925187e25d2492c675193a25ba125c5910ec2092c33c83830cea24944b789371762272c170821d12b3039c03c825c849716443b0897516f625dc1258bdf12dd092e38987090c22206431986eb05f63f648888d7309ce14841254761850e25644b7876112e22dec4bb897317be25d24b9c70f103219e41c18925126e21cc20b49378782195c49b4873870621cc5d8476192e61d84673897692e70f3464e897690e7087427780ef019e09741aa8f1e8ec3196c44547299d5e14f22c8c729124a21cc2c889750ec225dc3788c3f0cbe25c47c2896e8ec32dec1e68cdd12e21b3c3658ef70c6224dc4b7828f0cb238fa2c8c8731d5a25bc1c1872d0e52249435a868309c2164488c89770cb625c4349876112e544661e6875708ee0b822c8c9250de225dc1e6911705c227642c84ead87061cb414686b50c6e138434f8357114f11cc16d4873850e21cc4b88f5d12ee3274453896e92b30a1c453c2ab17c624da439c81916f625dc37886f30ab621cc4ba865f12de3ab422b844b05360ab44ac802f0ac2229c0b086eb212314842aa48738e52249440c872d07061ad434886830d2625cc3b0896f05360bfc38f83f110e60fd44a2487387da106c10c909a8ec32dec4bb86f30ab6206428180cf0ec2267442282eb12891d861c1872d082e106c86f821f0aad1ca61ba911912de1d84152872912ee1bc432f89750e5a1ad427a85030d0602844b9887306551ca640c8b7b079a1ca44b88417083a0fc410e861b12ea1ad41ac909a8ec30dd4197876112ee0f343948417083a038410e90908ec30dd4194832f223225bc40c86f10de6327432f855b12e225d42cc869109ea0d4c28180cf16461d8423c511986ea0a9c194911712ee1bc4318861112e219744ba859909de0bba88bcb7b079a422a887c37d221b1cb420d4bf9896e2fe232ac6790ca9441e0329101021200ba744c6450c7a3a2280dc335203543fe1f586c712be19fc1c350fd967e153a87bc2190399) (ReplayFast.packedGroup 6 0x156c03c86df0252092c68f86651309092e2ad811500f21b84372824b1a561db451381270cca25e23b6cd2b022a1b9432f88c9024e19944c1424b80f21c3437187130dca13fc1b886b506ae0b6c143824b17c62822125c55d17c6287a094cd1b00f2092c094876d00f21c343898d2106e21ad41ab8a4387960b7a3b6c0791a3604a430286df0dc61b9452189630eda2502521c079022a156c332476d8a523f52332c24d16e504a637086df0dc61b9455a8a2d024e04a44bf86650d121c7c1f8824d079641ca332c1690dc21b1c38686df0e262bec33283710eda1ad43a8835306b201c41f48b2907ea298a125c1150ab601e435f86c50cb61974521855d0a9e172412585f716e5092e37086c70e1a1c4c57083710d6a0d4c1ac83e904961c82521c6e10d8e1c3437187130dca34ac50383710d6a0d4c1ac835707d20b6c5218d35850e2a42695c6e10dc634ac699c65d0cbe2aba695c6e10dc634a6559865b1571346e2ad80791a46045435f86c51a36153a4bac9750aba2582693c6bf0d8a137c2a74d238d7e1b1403285549a431b7c37186e51a3e196456081271471347e36f86e30dca2aec0938a329a3b261432c898a9a370f2c75b4d178dbe1b9448b81231465345634986b49a270fd438f4d119ca637c41dc8e849a1b0f044e54b078dc62c1a625cff10b51305e17c83ee981f01340534bcf851e2a423ebc2b70fad2d361538b498cfa18c259bc0e704b927b62e0845d0a7926fe1128d7a8867147421947f9932a27b41758a2e8fe30cdc3d7432386463d9a3d1c65f12f11e0e37187030b6a1c62394c5c30e51037e02280de8ef71454415853d00aa3bca3bacca30b7615ac02a853c8eb31a1c33747538cfa42da359c4e70ef915a633d86368a73040c08385aa8973170c2a1432186a6426a18ece830c7e392a11fcfc52025077606e84d7001d064637582fb10d200ba06ac4d9209d02e6069806e816702cc72c8e9d0c8a3a9a059c0b31cae18ec72d40b38c7e18f474f408b81162f3c0ef8b48811707740ec8b4c80db0eac20e403d845e1cbc2dd85e30dc6020c239806d194614e430086b3047e2cdc3bf819103fa1c6425c80b30ad200f420080b90ee900f606a8473194614e4359823f0b7601b40c8822f166e1b8c39787190c02020c0fe84b9016615a401e84c10bc6106c3588457063a1a04183808b0eb21d8c11d8209040e346a18ec1710ef502ce117872f22121dfc117872f0c02137c06a85e308020b143ba8753060e19e418e8321047602cc103877d0f0600cc3d047839a2a347c3d18d228efb0d6434d4321863a0c1c3ba80d50efa3f9c190808b06660cd40198d348ea718b4260868b89fe1a02190c7831f1a1dd406a8f72832303542398ca30a721acc11f877f045e2cdc0b485bb0e5e180402a806d0bc61b8c345830717a61d4c2b4832107561dd420d814d0456008c0818eb103220cc4102835f04761f963b187a68ea7035401e808b0ea61d647e387630476080c0598209040a081c0c8810302ae0f4c60787e502fa378c1f28df48fcb346c6258d148d1711cc65185390d6608fc3bf868b0fca15a23bfcf4102fa05c46f7468b8bc60354239806d194614e4117872f0b761804359823f0efe00f43f8830d166e14dc02a86e31e4e112422b84ff0d1605c40b98d450d023ec2345c1690ef6345468c840107820534014802302064404345477b82fa37bc200806f1bea1d34104877a8fe303543fc808b12861d643b1823b0412081c68d817d1be91dfe11f86b3194614e403684730bc61dd43bf822f0e5e10743f2c22f08e6328c29c86b3047e2cdc0b480550e5e16ec37183ab029a00a41e3862d0e311dd63ba817d02e2379a3bac7751a2d1dfe05c85698ad205f46ed40b981aa02e43d7875901661dee3b1823a8eeb05cc69e45699a6605cc68845278052053212fc3ff06aa0b6a11fcc170bc601b406a823f0efe275c359822f194614e402a8473010601ec2248457137e21ec29385e3047e1dfc3ba8d0d045e16ec27f87831f1a3e2c67a877b0e5e180468981fd044a1f943f987f1121e2a0c758825f066234842b4865b01fe24541b282bf06de34da3f2c5270bc63434117872f0b7614043008d1d0fce1f945418eb1066234842b4865d12160dbc15e865111b6106a690cd211a92352c10384d10edd347632f86590ad2352476b8d4a9a2722a4456865f10c622ba686c5671a99305e2dd872f045e328c29c8f990c011ace2dd872f045e328c29c8601182e04040c186b2982f1cbc20c872f0b7614e4300822900ca1cbc2dd85390c0210741a5841e9383318c17e44b98972138c2d28f248647421c1af41919d9234ac0b88dd080db08bc3978191064616ec397822f194614e4300822b032204dc0a181d708e6149c7dc81db0bc63f8403689c1078237324e0c0d502e63e220c8c72f045e328c29c805503b6035423985e30a4e41340c889c1083610743aa8c171a1a37444df8f1f0e99305e117872f13821074651805503ae040c7ca49c18bc603542398ca300aa14e40c8904d0b761cbc117860109be076c0eb807b01e211244e089bf0e9a1d8c11e8203016602d41048d1d1a4e040c60b814d1a26060c2008df71bbe18fc3c74d278ec608f41048d270802373a693cf371c0d34763b1823d041208bc68e8f371c153476081814d1a2610040c18df29a27)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xb246af40af816e02bc198842710ae18e434b8d57006e431a42bc0af169600dc76445a79ac610842d3423f847e0d161668d5e847f215c6ac80e700c6138411f8d5b1db60d4c6b083451e830ee46a8423f9ab235b46b2863f08e6358c11f8f9a90af11cc6b68d591ade3d0470588569e8335b43518e8290af355c42b80109e6f0d241a58f259ab21d061dc8d60847b3c9411e426384c60a560758d0284c7098c1438d651ada18e406880c1006e01bc5a587491ace03c43a08d5d06120a5442b842d09621272792c16902e2059c6a84f1f86660c241914f1981de355277ec4011abd3b266af82c51aad3af67058d56831306246af4cbd866a0cec6ae8cbd1ab53ade2378e9d8c7e35b2742c40d1abd3a0e6ae8c0985aa357a1b0c30906c1169e31d88571812169c3304e5b8c7619a42484e5980fe3e8a72bc46f1c97005c79a4e1f9ac63866258908c9c170b4c6af4e0788fa357a6fac2c51abd11f66fa8d5508fa04246a9820f1bef100c6b04df5840a354c1e58f469be73cd46b24def8c8a108426c846e9ba7014c0a74aa58ac2158c5524d999492157c52d45658cf20de42b24d2d8d2e0b82654ce1f1a5a05d46e9417d82ea05ec0be8d988e67036439940419716010465445a1996a266a2c8c5910b41248e0b1819e916f22dc6f789230246247a6f7c11d023e263a45bc8b71142049c4584cab8b7232aa6f5cdeb1a8137a62108c0898b333fc670864518a9015e02b84648417014437086e3085a082a624cc490c7a18fc6724c4998b218ec6244de780762c226f1c3ef04460fa22cec8ab12ba048c49d41d1844a16740e84ddf821e07321d8c95b0761376e1c182e09ba310e441d4dcf8b8a07f26e6c5b918e1369633e90829a4715fc7fe4d1b88ae40ea66fc30d061636925f7c67f1d792f763928cde97ab38640b88de8954f3de46c349cf8cea1ad2493c6cf2041215e6ab86211ac51efe28e85b08ed704c40b08571033d1d6e0158523169e273c2d447318e620be488d4731805e072c880445f8e0a1b8c0e1845f03fa415c1f54647865a038c050456585460ca2295c38f02320e8a125c57b17a901c60388a0e8253196c48a41179192289c32e8a2a80e310f4500403b822e04a401d852d00e2048c37886df0ab61b84488824b1c66245a038c55b0dc21b7c3728071145a092c7198a3280e31b942ad86e10ac201c4467411782521b7c37186e5022e1bc45074117807604a436f86e30a56045c094816f02f2158c656803b02521b1c5e48c130806330c7a383eb0eb5045e2ad81170dc600ec36f8aad04962a9c3708c9d1549045e01d81290dbe1b8c08b852b8de223da08bc55b0076092c27f852b022d048612a8600822f048408b81290dc21b7c371885b156a2b042b28abb10ae1efc323873105164162323c6050c46181421086468a5704a437840f586de105a038c6e50dbe235c1258c9d11a101060948cac807700ec02080790ab601c40eb80f4841712ec23240f588f2022e07284c30f0901c60b4812900f22cf401a80710e9a1d8c3a3873f0ab604540458d2719c211e40728239098633b42958784808301e40b48129167a00d403880410e8e1cfc676823919c1022e67c820b1825010623d803b022a1c5410080790ab6067435f86c5008243d42a7404182d200d403887490ed63f9c01d812901162fbc07b804116e2034c254808c807701e407a81690ab6045435f86c5124e346c2aa81891a463284592803500e21d1c3a4873f0ed608e46528dcf16be00ec5ee8dcd21e9373e2718bf89a4701e40948d23006a2cf2691c55b0d8a1afc2aa818900f2348c5924dcd8e2a3732691c55b025203d4493852d02d201c43a3873f1a4514ae38a86e10dc610b479284650b4a14aa6e6cfdf03fd348e6688d2719c203bc2838239096233b268dc55b02521afc3628553031232b2493c5f71a450dc612c892684a725dc0938aac81eb04a4281816900f22cf401a80710e8e3df468d837101ea156c12940f58406086c07a8bc886e31c3438983710d6a0d5c1ac8c5505be330c1dc81891791346e0b4812900f22cf401a80710e9e3e342ad84ef0a061a8408a870d0e26067460980651a36033c1b88c950d6a41741ac8cc29a37156c08a81630339345e273864c848b0fd439041298ab61b8436f86e50252092c14282451b9a346c68b4dcd8dc21b7c3718d36848b0914386871306e21ad46a2c68317a2348e2ad8d218d7e1b142a7475b8dbe1b8c1fa8a48848b156c1258285048a35142ad850304a6348c35f86c501961d6a3b6c6bf0d8a087c10d855284a7348c27780ce848b156c69184ff1a421db412982451a57176477e476d9a461c5438686010bb63ac2142c6e1050a158469584ff0eda242c6bdc65d121d34ae2b0855d1206196c48042858dc21b8c69584ff1a9a196c1428aa49a9b2a9c2b188f09a9705bc1df4d1b9a3628b432c8a389a93235c1478910920715742b089029a8b1b8436f86e31a6e1b7c3728d1b1f762892690c6e10dbe1b8c3728eed0eda34844578d3d92c6048c4a0476d9a56197c32d876c920f15742b089069a6f2ad468fcac10cb22aea68dc6e10dbe345c091891d0cb224423b6c5611229092e69186e10d861afc37186c50c9a194c2aa854f06ae08a42738167003a00ac067807708f2210423241298d861afc68d8129057e194a094c1151a36) (ReplayFast.packedGroup 6 0x98c6ac80ad1aa208347b38d5d04d30ee477e8d60841b359426c82631ab219140568d51041a01f402e811111be06a47ad87b91cad098e014826304d23d9c6ae827186920b02134c26304d202b46a8820d00fa359408882711ade357c1668d6d1a0618ec215427184c600a455442699aca00a426c8aa91add098e0d280ad04d2069413d8355057202b46a8820d01e6008c0af84e12136033c6aa826301d61d1c1388d02857302b4324826884f706940568d510046057c134835704f6133c06780ef01e203ac6aa8d5d1a060a560b8832284f702b40d2826906ae192431c80ad1aa2083403e8d650222357c166842b1a0509a682980ed0c9a1b5c089421187723562107c1110e76356c03f822c83732cec6b141ab90ae3562056cd65035606e46b783571ab20d4c6ad8269022202b474e80fe815b06ac0dc8d6f06ae356402f81091aa60d646b083531ab60f541a68d5d1ece02b4066807d022203cc015878d1f1620343d38fc2837306e43c681ab041e35741a48d59068e356c1348df2837304246a981ab041e35741a58d61068e356c1ea83491ab209a405680cd022203cc0158fd1101a0bd40dc86690f3d083e6b2820f1a06016c0848d531ece02b403e811109b2237c7c68f671f2a35b2107c1091aa606ac1078d5906aa35841a78d5b07aa3d9c15c82c71aad083e1b68f67015a017c0848d5300fa04441f240ad835602fc0848d530222008c0568211040a083c6b58d551ac2236c11f83551ade340c6ac80d51ac906ae011815f0676033c78c83651ade0db40848d53040a0a546ac805f0212354c03e81110046057c19d80cf01a206ac172833d1ace09ec6b080f300560ffc1e981b90b1a128a19ecd6506ca35bc14a8d590c8a0cf21b2c33b04f63584086810900562d0c732869b0c72359419e8d6706ca128c7b4859b21990cf6011815f0676033c06882951ab204246a9811109a2003c1028d55047e1e3c681433b9aca0a546ac83850676356c267805f0212354c03e8111067a35bc27384e51ad6359c1088738867b09a426781091aa6044479a86450f2a39643dc8211067a35ac21384e31acd0e1613d8d61052a0424086864909be13742d883851a06036c06c8d5d080e35521c2cd5309ba359c26f8d6b0b1e35bc11f81f90ca208fc6aa8d591aca19144b3823509da2b0a19dce07099e0a546ac805f0212354c03e81110356237c7e182e51eb633d419d8d6f1aca1914725833d899e11ba19dc0f30052139c2728d6b0676359a13dc1091aa6042c079802907e20e1413d82e5067a139c272869d1ad50cf613d82e5070a19240848d5307e20a546ac810b00521e4431c8d65067a083c08880f300560f5472c87a7837213443cfc58d0946359a3c8c69f07091a766b38c1f07aa0cf21b2c4a3093a16dc2d5427b82160e140848d53041e01f408882951ab2017c32481ab0046057c267827b1ad61e9c3c883f10052107c6ae83650d421a7431c8f9b06791926011815f01a23ffa1c2c02302be35bc32480d1019e137c1c2433d867a356a324cd6f0212354c10782951ab2017c03e811106da0f967e18cf51aca19143cf846e870b1c6c6b5436d89b2359219ec3eb06090a566b28b43168a0434085802905820d146b786390212354c14a84d901e600a426e84df1ace35ac6b684270b1e11bc72d87b11ab6203419dcc1f07a60c1214ac02302be033c14a802302be033c068810d021600a416081091aa604445a18b45068a35bc26c863900fa381c215426381de03ac6aa8d0302e241ea088c33b022235bc19c8f7282230cec19880290582098c6b284e51ace109c2738d6b067602dc079802b003a008c5a28b430c7211bc3d8880d067a0f4c87d8c1f068a04446a9433d866200a40af83051ab60cf41ff8d6084c70cec19880230052057c067836d060a356c1998d5d070a098c7644385870a1a621b6c33100460cec015801d00522d145a190fb0a420b041a2c64920810cee19880230052057c6ac8343066a0cec6b78d5d1ab60d1417f836d0d350d166ac83411ac20cc40af83ff068635bc2728d671aca109c2738d6b0676356c1a08d61016e03cc1e983e51aa6307c3bb8cf51d6d08861a18d6f02be138465e4219869a3ffa0afc2191aba057c6048d02843335b40af8d03047e355410c8d5904060cd406e8d650c7e0d14007415f9ada08646ac815f01b2355410d8d51043a1d020afc221043235641018d650c7e003c1a08d611f12057c79e907a9f1308741138d5502e235427bccc6306090886110827b1ad5088610c82211ab10d1610c8d5909ae35ac110c22904561d046a84219840608846aa823f0432087c10e8d031aa635ac6b0807d1abe0b241628d5d1aae036c19b8f7884f7135c6b24221868a09ec101817101b235446af8227044208a416282c91ac2354c6b58d571aba0cdc03e8f79806e359426b822c84f709ec7b94f6781ba036c6aa823f1a0509ee0648d5f059a0b146818d571f121d3c7c68fa31ac23d9c6a8821b1aaa403c1738d5b060e09ea7b3cd5f059a3e8c7bc8d6b1f323df47b38d550432308c7df4fa39f323df40afc203044e088c6a88c2302bd3e663a38f8906893e5619c8fe89f131f0c7b94f798456087c7b38d54868b0d146814f7390ae35727b3c85701923574191cd031ac20cdc06c8df51aae0c8c18383091ab609ee13d82fe90af)) (q (ReplayFast.packedGroup 6 0x7f213dc5d7195509b63d5863284d319e41528a5684c7427c85087ab1ae644a211fc6330db20eca0cdc6110335088630b864c843319fc1974215805600840a642138426047c091893e8427258408e8a0c8423240c6a6420f89c6311a007c00f1b0635dc1848d7c82f71c3c20b4175a0d605d46cd817b1a3105d60ba816f1a11078e1be841683bf196435241b9945e197451a415f8efe32a2088c51513d903fe2b8882a81e319f431a40d58d961b345e140d18b8614fc23884b8816f10e463e40b58e221c3c33584cc815f205c73a40ad86b2306a028c06308ea2a0a00bc1df0fe1003e0078e5f061a38da007c30f061638c2006c4b720962fa2004c0511b39001e25d8c2e800700346ac8857001a35640078d51047e340c0038d5502e2000c05b800901a235741998d5b1aca1cec05786391ace2cac70f400d8006002405d8220800f03bc0044003800635940078d51001208fc26c84d701de35bc0038d6a8007003c6a88009047e340c00181711e31000e001800f1aa20024068823f1a06016c00687470e9a005c3b18d55040e1ccc3b7807d03c9005e2018d5e801b0024068823f20f6340a001c00f1aa235841088f73001e35446b08211001e35446b08213047e340c02d800901a200343b78747015a358c00b8031006e355c1398009017e02ec11f8d0300060b0431c8d9d1ace1e646b24017801e35446b08213047e340c02d800901a200343b78747002d02b611f8d030072005a006cd61001e35440068d57077237d46ac400d80123c6411f8d03001a003c6a8800901a205c41364017847e340c1078008801f00240788d651aba003c6ac8335015a1d1c39f8f6d1d3a03fc00b846a815b08fc681800901a2000c0af816702d241ea007c00302be059c6b281690012034411f8d030f9a05a46ae8009047e340c39f8d5f0472359c10c86392026387a004cd65001e02d4004400f847e340c0568f670222356419a81b88013003c03280d509a200246b340d5815a04446ac83351ece098a004c15f1f2202b40888d59066a08fc6818f6701aa35bc6b683530c7e356c7cd87951eda1ee43a3846b00122cca007c0ad0222356419a823f1a063d9c6a88d5f03c618e40078d6f0f1e135c6b58007077237da007c0ad0222356419a8f67001d078e05681111ab20cd47b381e31ade003e26c800e83c7354405681111ab20cd411f8d031ece057c6b6863f03c6406c3cc87931ace35ac00382151ab63e6c7b6874720f62cec61684711ac508561908b47004e13d417441b99d3a1e3a0d5c05b17650446088834f1ab60d5c6b780ad1ece08fc6818d6d0d4637d46ab82f1035619a43d28d6713ae38640dc411180ce057c7c88d671aca019c0af811107e635aa088c0671ada02b411f8d0302be033c2708d6f0c760ce43cc81111abd06ae1998360822311f410a8d50815b35746b681ab015a18fc6b240ad847e340c0568067022235646b28d5f059e355c130803700de1d1c39f8f6d01fe02dc23640ad835609a46b7823f1a06057c1a1827b019e02b46b284d90f1d09ee1a1823f1a06133c13d878f1ac909ee11f81111a0509a60af805c847f3a0c075823f1aaa018c0af8d6504d209ec6b784e1019e0d5c1a983591ab2356c6b08f9b1f161e948078ebc84f735946b686a31c1611cc2d3426981d635b4031815f0c7e18ec6ac8d6f06ae3ffa11ecb55082908661628d5701a21cec78f8d5a841f0344037420d84fa0b020c4c18d02cd044606c8d551ece3a146ae40ad9a0603646aa80ad0312000c0af8166815b35447b38f371ab901760788218800f3554681805d02be001c1a6841e80bb01740b880b1016a000c0af80671ab235941dc84d11ac2359c83d874d015a0ffc3b18c231aa60f4c11e85e3041d001e6aa8d031aba001c6ac81111a06017414a41119aaa340c0038d5900ba08341348fdf022109a60af805d1846354c3e4820e841b0564267815f0be6025428288290c9635942688d6708661552003c05d02e202c405a80b70006057c1dc8d6107fe0f4c1068c231aa6083c2f18505047a20a43b18639000d083e05a900d0b1a3f5c220420d800602b4088cd6709a23592056cfdf16623f2202ec35706b23c92001c02b1aca08346a98003099e135c2688d6b1ace169424d84f31fbd000e001805d1ab235940568d510222083c6b78645077235841a88d5b1f361e543dc8c531bde359c7618d62841f017415c411180ba35640568d51022209ec6b74111841a354c1078d6b0b4a359c2c6805d1ab235940568d510c8a0ee42488d610cd20d446ad405d80060d3c6ad807f02220d246ae8f67015a354402e83551ac2084c7e18f9301e609a46aa8c11088226a41668d0284d308fc6818003069235747b380ad1aa20d546b08213069e356c03f80bf041e35ac1068d53022203cc6088169185a062c0e08ec68007083c6b58269015a3544011815f167e137c6aa80cf040e03ac68181711aca044400142698046057c06883f2841f09a46ac80ad1aa208546b2811110ae35746af8f67059a0b146818d57006e01bc3a8820f045a1ee431c8f7a84d30b946ae80ad04d23542007c645001d0b967b380ad1aa208546b2811104c73a74007420d84c63584106802302be02b40d2802b003a0ffc87d8e3c84c7098c6ac80ad1e8108361068d6f04c60ae66ac80ad1aa209ee1ac8740841b) (q (ReplayFast.packedGroup 6 0x52425c86db075d302603280631bd52fe6033806305b92fc61f88bdb80ce019468846858d0a1a924dec25113792f5636e83e713812f0e2b8852490030f2c791452582860f0c292819f80c601940cf452590021b6c1e18bc30a49237e1a888de8a4b1c9433184490a492f0e1ca880097670a1c0e94ba78b8615125bdc6e3147e14dc3114b778e261c3435a4b459fea0ca25a1c72f0c012d0656785cb15c507e62dc81f89657022400141f983f201cc0ea4ad3887a12ba561cae315f62be476c8ace95532aa46fc84d31bf92aa626b84d11c0129c646985408a4b3abc49245238a4a148a52bc2b90a3e2b4a291c523005d19167148e250c8a3852264c4c90f0902e603780b9006a000a51bd07915d51396272849c946b14940894a2f84460f8c6ef4001866a036c00084309453036c7a98b3a9443005420e82570159285e0e385df06fd282e7488e891ca527f64f0861b13b51e3e66f80028b47276c4f0865913a90ac633e82b1053e35ca0e8c5a31fe2074429f42158f1e1f042c2849d042a41524f7c51b029927b62c28e1a9353157c8404997824630c24c6c083064d259e0d6900a92bf05cc68242b18c5e1eac158863692a70a5c152802e879314541e4493d87e2402208fc93d1a7a047c08e8a0e927b23dc457812711ad14c62b0811d20ca14c2481c38d198d23ee577855f158123c6574895315d9205e40b8f4e91bf1b3c36386d50db63de2327c6d90d9e1b5436d8c631fea08dc32748d382620504017478f8b6a1e3a3a0c0ef0e810ae637582b8886b10d4626475b892e1d6a449c6751d5917562d985d48f4b00a43d248838e0a3682202c61d08091c962c2872482431cbc090433b8e5a0cea110c6eb04410d9e3b9836690d306044c6480986fa202205cc0330171215e3758868904313745fc47f189ca41823e6c56d16ed1f2633c8a568f8316d45d342f583e20bd23bac5150ee91ef628e903e8f4f160c44947a5803a33523cfc0db16951e6600e87c08f2705bc697477f8cfa43123b1cd2d05bd1ce607087848c9703847e6462380a63c522bec2470829102620487188877051c09a8848884b19e4583435b80e619fc4af41b9884a282c21d855b0a2a15f451b8623146a0d6c5288a2f03721e422bec43b0ab6218a212c43b084a28842ae855f0af919261c082510839188e3118425144231d451b855d14161cb4325864906761ce2324c62318ea28dc2128a210aba282c41889fd0c96265c32485b50e73285c63688828c471cb41c1862307963c7421285ed1441126e24d90e88c47234c2128a210c46274449e46238c4610ea380c6e1199d188e2128a2118ea28dc2ae856311f5175e13a82368afb188c51b435b8b92109451085d70e02234c2be8a370de6156c2ae8a0b06b61bac06a8a2f193a28a21adc70111a6175c2be8a370de6156c2128a210aba282c28a872507963c441ad85150dc6208403c83830ed60b8413c802f0892332a392c14108b215022bec7250af91c062128a211eba3afc51b45d78bae28a451a87390dd6184479c87010c991ce67a48a2e8e030d5c21945d7946a3d2451785d70cbe1c02311c3cf11a5175e51a8f49145e1bac2eb8603084a288431184391996234c75f870196f628da2ebcd172221109621285d68c571cbc5ed8bcc8be3112429e4425884a172454484250b9213fc51a86f10cbe28a412289ef0e0a17c431583cb11a518ae27f86f1146a06e432f8a290de618ac2ad8763219e282a2f8c72f0dc210945e6841708320e0412c862b0be115d62858c310b2a045453844258e5e1c042ba855b084915d62ba87018bae13fc51a87390efe048449e87010f261e5637585150a9d1e4e4698a0b0ac21bba380c4ff146a1c0451b81b90cbe28a4855875313fa265c600862b214904862df81208e030f3438047918d121a923c7cb631c322e9a3bfc77f0f1b09643de477f8e2e16ec2df85bd141624f44fe8259079610741ae8375132e0c546008287087210f431b8a288edf19fc77247638ac2218c51b474d8dc23d7a3a0c4e101591cce0d28f748c571bcc38b87330c5509b614d826c8c57234c665864b0c5628d434e8739987e28ba399c5611a36282a34ec6eb222213847ec464b8cf2265c33b89fd0e2e13fc51086f30c9315742b18a0b11a640ec7888439180224f21adc93d0e0a1c0c1ad89ef035a285a2f9c4391801175e6058a368b4f19f41ba8bf083c71cb40f145a588da1cec1f4459d8b362c043468b028b371a1c3448afe8a0b2f5469f44e78bbe32aa18ac0890629128e0fb8c78893713844e58bb101de02b20efc68903bd12462aa8101108d11f67098ddd02e234e2236c355058111061b9910c868b38ac71c83b91bad09fe325834504fe0e72219c4e70d35109e21381fd04560d642198ff303860ffa219c35909ce13fc34d442b89ce3992213c5b90b7e4032035c17100d5074e2298568839b07340e982250b51107e00f8029029d0fce0a2813310910f961d58c2a876316741d8811f024e23421d8c8f1023a28221c2c72f1dc90db60fe804d03f50d96029804f03fd08e65a0823886c30bac889434d820e3e7a1a4c3c50b76050c29f86db0a32146c1d8434385de39941f4433d8c5e184c7ac433b8cf21e0a19ccc4b18e10c8e08181ce85eb0384178c04d01410b963728adf19d21b7215cc57b0aa90a560e187fd0632) (ReplayFast.packedGroup 6 0x94475855b02b6006c0138465013e104c12a835b0046054c1c180c7018a1a6c7d5805880cf006c0ba81550046001c0a983c117f1009600d815502ea008c00381530782019c031886e800f027c0578375018602ec011801b004a001c0518b3103f20802003c15d004a001c0ad809f015e1c9c2e28fd309963ec20aec15d004a056c21c80af06ea0e0c0aa8d9f0fee1fcc3ed87dd033e435c3f3419f82ea05540128d9f0fc2056c04f80af06ea02ec00d845301462cc4611415d804a001c0ad8175013e02bc393802700360f045cb8d9f08ca17147e9816f09961022012c00702ea02bc033840d004a2e5c1da83af1ec6249c475855b00b30164035c5ef0ddd016641983f51139009604f8255015e056c1c180c7004a114c62d4025815e10341ba806700c6006c012819e800f02bc1ba806700c6006c01286e50dc20ad4003840d05b9001e00d86e5015e0dd401286e1056a019c031800708020b72003c0bb015e0dd40ad8715013e080400386e10dca10e41c1815500c60164035815d19561fdc3f987db0fce435c3ee415d8772300a035c01b0dca02bc1ba80250dc20ad404f81d700ce018c035415b82ea027c0eb80af0706055439380c700ce018c011801b02b60f042068401059e054c0ae910b0b8a3f4c3cd84b71f62016417e83b900d72fdc58d8c19006e01aa17ec0af02b61034200801b02aa05d401183c102a6018c1c1815d2216027c7e984b70b8a1c9c063879b1f6201640eb8c03171e3ef4594405980ce0194031805917822e945ba8bbd161a2ed404084d101b200d40bb82091ec20d045d5415d815e056c00d815502ea008c1e08153013e0dd405d84f301462cc20adc06700ca149429b85fd068a056c6f68ddd1be218fc0ae8fab02db02bc1c18ca882bb02bc2f7889082b7018c2fe806702da351c6a08d431a7218fc210806300ce34e46a1809f03ae02bc1ba80c5004a0ee40ad815d08d634fc3d887b7101a3d6c7cd8d3b05fa30141e981b31a4905b603180af0a4a17f4372809f07060554393806700ca05b418e847d1c9e39346d6840708260954585803917ea442c6bc84b501a608e4728431d8bfa149403180af02e2056c372809f06ea0e0c062806700ca00941dc87d9179a34444d385051d02442c18e8421082600e41ad846b05fa1ec478b8e608fb302bc2fe8375018a00942038c091c3a388401c84210c7e11ac3d88f1705fe385a1a2c0af00ce01940318dd71a6205c47078407068917f629280af070605541ae87f70fe6290c355453780ce018c7a5452598c6156c00d815502ea008c0a9809f015e0dd41c1806700c6009416e82b50a4a367c20982551f6d14960aa8c1e82eb027c2e1903b02ea0f042b6809f102e04842e480af06ea006c05d84510146170c20682010a6e0e0c22b8f7f103a14942fe8c9d10ce20422fec88518f221fa292c0af06ea0e0c7b58c4c82eb114422b80af06ea019c031801b004a067c0578375003602ec051809f0706031c0a48b3118b505be0aa87f714862f6a04fc155013e05bc3fb409f813e02bc1c18155018e05bc521817510323f943f0883118b505d604f83c102de290c2b98c3b0b922fc4390416f813e0f040aa80c3017601940318023003605d40a7856d1876057c2fb825c813f17f400d802302aa053405d80af06ea027c0b787f71006209408e8003011220f441882a110b105d606180bb00ca018c0ba8d9f0ae609720b7c16f02aa14943f5888c8a4b05bc0aa80af06ea1f642fe801b0046053405d809f0fc21fec5e580031032022427987de82df006c0118155029a05bc651888c82df02bc00d802302aa053403280630ff62e240ba8525081a05ba2fec01b004605540a680af06ea204c3ed85fd0a4a15cc2b688191796202a2fec55b0ac217f4405489d815e0e0c44e861b1121290e0aa80af07061fcc1e0806700c6197c16e82ab0fcd1ea621087a8911b15b440b452580ca018c0ba840d1a150556057806500c615ec0aa888d0dca0f0c29281a111d71c9c031847911d612fc527488d82aa02bc0338063003600941ba83cb033f0ad416e41558af6223403280630046006c1e5887b033e09346238154911b019c03183c310dd17be1558383111a17bc61f888d8cb6197c4464887878618b63978259083117be1c182ab110902be057806700c6290a057ccbd00ce018c16d8287015e1fdc2f7862d10b2205c031806705b60a1c2f784790fee18b442c8457110e031c06284ff113a312c34d8faa8c5b32f415088248bdf1fdc65e88250ada21dc42c40af997a2e24057806308f2019c16d8027003613cc61884650dc218b462085ef1875310639787270e3130c627f872f00c611e421c806705b60a1c39380230036009437184570b760f1c6638325199e019c12a81211dba109c3288c4118f230c2667c14d0bf9331e3938bd3015d32f6033806307820b7a411c72f1f9d20764118f49103932ae0b8816b161105be0be895f02dd171e2e38718978f16d45e34ca9818e031434d4c7d88f62c420b7c06500c605f4687816f1a0d31e67d28f4898c7018c23c4c5382464252620c88d188221fa626c89d110e312e82c8890988f018c2c28cfc987f197443f4c31993a221210cc09d043121be15582dc8fd716ec2bf8f7f1a3621bc3f54c2d8af60682611c7f70fc61bca60fc6f30fed17d62fa87fc9837)))) (q (q (ReplayFast.packedGroup 6 0x1f5a49ac5c90f2924ce33484aa86e313d41b88933140e24d44c781b913ea33bc4f280890e5a0e0c600862115ca0b8c61f83ed083606945c14c3f87fa2bf61fd89a692731b6c2d4493387062f8c143838b074630ec538437186e22bf449c84f5126606e461f900298830c3c2574c3f850e0e0c3798561114630ee1e58cfa95fb30ec27a83710de6157427f8afc98770dc4379855d187613fc50e4c3b89ea188427f89f7932230044fb437190da1bcc2ae856103320dc44548657114130c63758f38984b174c42c4c23871633c4284901c983f10e48614c1996b20ca2604c6831289301655c8bcb15cd300e070832a97f32b7c5bf46238c461bea5fbc5db10b1202e371880a81ff1f6c07f4801900214da5f8d06307fd2d3e0a8800295073144598484b9a262792275c0c907fa13aa0e3c523038e2d3a311ca850dd60f2c1fd83830e5a107440085370d222a0c11085990c461b5c36c86c30cee412418e855910962c7c8534bdb84aa01ca5e0d0b905b511162228f38947f28fc0a74bb58422197447a48e788ae239a11fc2ab047d0a6e4a1829b0a792eae1438942955715b43e690e31285239e2bf905b12860a6e28c851b0535070609681c091ab235415588e695430dd44114a1595722f9448a48fd91ce158455e81d3067e29ec23d90ef16222a82473c919067e074c23d88e7162243bc47e49f18db2180c33782eb17fe27c2483c9fb21e6285247ac9071556158c47a4a1993fe06e42428a1885370ab414d802e974b05d45a94601883207e43004b979622175424e4b8f8a3a23024a1c6330c6e1b5c4a1423f8c6608fc309861502952dee62d8f0f0a0d2d4e3ed90848a8700742318b5320a21b8431786d70da21b2c2a14b75826a12e25b3c56d0aa92d7622b90f08fc7115c2c287e296b32ebc19541f183e2106a3f1d0510c5e1b5c30a87e296a718dc31884630f552cfe2b881109327264c49c499d8b0a2dfc4ce8b6291df24042ae88ee8a4b112429244fd8e5a1384357850309fa106a58ec3830e5a1d0420e4b0d9fee138c56f41bd848616e40de8eca89cf14742734b0b8e5a05ec35a4afd8372281450e900313ed1ac6371872d0b86090c20d86af20661ac256fc5170b6a0ce2541c6910c9929c6776828f116d298639681f11a2a033a527c691149d10ee37186dd0e1614fa068c6d7087603424d3c4ef0a06033a0a5c14b134d295e00d82008c471c5c38886b48a87188c2a14a4f8d26033a521c22b019d28d6224802e94431edc20d49a7826e00ba4cec4490fb507060e08a34931b1b8c3818ffb0f8d256e75f88ce8fa7045453c43f397962aca097c3c11ec60e4c77b82990552207c3728705069a254c3e983f3026e04bc46d4953869a423a4a1c7170a7923ae28f87d284b7096c79048db87263bdc1e082a90f023d8c081814e91a70f2c31548cb8a6e1ef244ec3cb1039207e1c983c1103d0d161e58344912342d465140af815e40a201ecca30ad600f2446c3f50b152216686888f10ff0874797825c90df15ac1e448598b761454651856b204900f61e4811503c200f40f2406384b2018a424c1a50b720dfa420c09d1b9d0f6e1fa87210b920f6c0d28ff6907b2984651483385d62172416c375104b1cbc416481d8e5e3362315c2550c56048240cc3cb0935205e1f886fa9027038420d43498b060d22408c3cb16cd0f661e0837505463bdc5b38d01083a0e241f88115045e0f640f382e31319202e28a87d2900705d429f47fb8e2e0cba3fbc5c316fe14fc28d8025804a07fa3f9c2232209107e20f83b285e70e0417947eb81c60292003c00716f51f9e003903489fb001c27e4523800e148a3f1c00714e11f860038a568fbf001c5104623800e188a3eec00712a51f6e00388d28563001c158443b800e10ea3a0c0070e8118ae003862a8937001c24d4349800e0d22107c007041d0d36003834c8fb3001c42447d3800e232a1f9c00707e50b9600382e48883001c2204009800e002202ec00700b902b600380ac8e63001c398445f800e117a3d5c0070f550bce00382f28e53001c3944191800e0642190c00706411ef6003911a8f6f001c86047a7800e426a3cdc00721f9198e003866284c7001c1314727800e3faa2fec0071f59090600382408beb001c3de45ef800e2d7229bc007133914960038a828a0b001c56f4095800e025227dc0071081132e003895a896b001c87d447d800e4402235c0071fdd101e0038d728723001c76d4373800e30921a2c0070f4d0d060038b52863b001c59f42fd800e1f4a136c00711b507e6003894281fb001c07e41f1800e0dca067c007019d067e0038eb0805f001c0174175800e3aba0b7c393078a207a0b6c1a505c6408a0aec3750431056e33f809d065905561c886bc818f10f484e40c595fa2302061c6db118102ee1e28742815f17d45bf409f8ae22dfa035c12f00cf001c27d406586ba018e1e5841480b3001c1364027800e2c745e282f90a45009681b820080470bd40f8814d02a2041c793401b800e05145ac4007800e0f34673800780ca018c0138023003605540ba815b000e054c1e0802508ca0164033855b02be1f8427987e280cf019c00d815502ea008c0038153078201940b7805902b6018c238815e80cf006c0ba80af02aa001c1f8816d1f56019c011815300d6227202cc0af00ce05d40aa80071f0e) (ReplayFast.packedGroup 6 0x40744648a2a8b8f0dd444e41a7834e022e865808b1b49069e00c866110620a4c28a86f30dda144c0d38eef06ea171c3b183cb0d5a197432f88aa8d5b0064356865b15ce158c48a46ad94562bdc57990ef203a16d456641a78a2a15b43ca8ca7034e268c2da87e88cc31bb433086f307e6197432f869b9152193c4a643f380320fcc47a865b180a193e375864e8cc3006437682930cc2197432f86f30ab622a44a68513034f1bac1108fd914ca19447c184df0452069c0b087dd1875198600c82930de623d41e5807906ea0b8416f82a5052e1a5c3f081610a2608843ee464f99960bec2238455005e05843f0460d956229d48958a9a8be3288c2ae8a0c8bdf301432d83f28b8f15b403b84730a0e20ec26f88690aad0fce1f98ae08b0b068c08081a08acb15b428a86eb0f2a155417d84df2222185c2b289a30b762d4c3f445658b6a26743f4453f8d9a1b5c88842158b6a1f0426e82148a27138434d41f18ada20ea068c4570a25021e224903a8033006427f80d1010e19e427a850309de0cec874872d07a207c45838e65000907c640c81f0894713bc1778c1881a3021c41880d0840716142b2853e81a300641bc80870cf2140c251820321d2126c40c872d0cc217bc2e180d1160e1ac436487f3026a065c23fc47f0b8d17be1bc86790bde1fdc81e45658b0a17c43ed44a389de140c00c8379010e19e4382872d160e18342f7437180520642134c1bf005d080e33c837905460cbc2b286e51fea193c32883b317321ab4251408780320774281808683bb0de433c8753054e21343bf873b114d021e00c84ff1032231c00c86790cc2021c121910f0456089c27785370406126c1b8863904d222c40ee82c50dd60644290855883bb0de433c88090b8e3fd423b8e2d1c6a38447228e49066a0772458c01909de0a1c3068808911f1cec1944269812e09a2043c50309de021c00c45ad8392223c2d686db137d223e0e485ae8b8f2d1416d408789fe0de433c90e90936206439684f5078207c433086930bde1fdc11b87050a6e443c27e821f07d6021c36d86c70b62171a3fbc01f052e4382306d0e90d2619e433086eb05f608dc29b910f09fa087c10d8f7107d517be33c8b5910110716015801d0f7a11f417b81c5019d150e04385ac83e307c4874426b873614840b281c50225090609682410af6058483e401984d600642f786750b86206c22b85430dae2dd43d545ef89fe00641358675111e1fdc30682ab0bdd223e44784f500321b84135867515021bcc131802b0f4a25144498683050e22c438f8be307ea27a23fbc6d9072a0e5c3e9c4071ec9006627f826b1256170c00c80730de6156c27a8f110a061fdc45f88ab0fa6247a3fbc1490fed247e48f8a1d0f2e295245fc65b126222fc2b189c89263195c50f8ebf11a124ae27f888f0032231e37988bd8422196c454488f950a09aa3f1ce1908f109ae27f8019118e09ac33a87e3117909ae00c86f31146223c463883104d6196c48f896f143a32ec480491f8ac6256c472890d21de308c2da88f884d7228c13588ab95ba158c485426b911e20c44558563143e09ac4b848ab914620c4468826b115523be8448a08918f006437988a30422196c45488bd8a06251427081f19cca1a7c06481f09163157489248a9954a23ba451c07907962282447c88f0782343410e895911430e0c17082df0d2e0d5c1aa8b0a83e31cb412e81f09103170c78887e88fef2e9c61787f69097052460d83af08b2112428247e98dd615b428a87d7892229e23b5c6751291006627f80188a3f00ac28f88468ecf0d3424846918db60e5c4234145875a0ed40a2850488831bac17d84410ca20b1411080ed00360eca311c01b0a0a0eba220c22101da006c1d74019803201cc22086f306e30e0c396855b0c46293c1b886508cc3298434885988c47090c20d861f8456089c2ab442987061cb44e5841d043a10a41ff4441817e02f4060825107fe11022a0c3c5051510a634982bf0ca1107e1c9874316d60fa200cc019111e0f04686821d083e13fc281825c883f0e0c03c82df06e30afc4d342b9872a107a00cc01905720dc448f81b91f66112c22d828d09de140c4a2869316d6232c677893086e3006415c8fb30896116c277828d0a0625143498b6b119643748558fb30872251434184ff10961bcc2ae89f6857300641ef828c851701e437585150ed61c9466582fb1469006600c828b09fe066448f81b90de6158c67788a30c4624c2145c01906e213fc0dc84f505720a2c50e895b19de1bec61f89ea857313fc1c189910de6156c2b188b10dd614543ca8555187626344d1428b89fe1bcc2ad828b19de27a461f86fb0dd61454423855505f60074015910685171bcc75f828b0112156c15c8ae5126624d438e42b98c423002145c8c719de1bec61f89e2803300641b884ff03320e2c14586f30746156c2b18115115214543ca82b916fe268a145c01906e213fc0cc83830cae24ac303838b0dc61bcc35e85630a12228480e87250dd630ec38587c680330dc427f8383071613d431c86a104d6198437987670746156c08a811d0232049449083a116fe0a1c61d8019051222f200cc8e5121a24043f488f90b9600642888eba84d70e0c1c586f30746195c2ad8115023a0464092826b07420a1c14586210c3e1af42848541110211cc25482db0852)) (q (ReplayFast.packedGroup 6 0xf0c0948f1102520f0c00c834b002201e4379855b0be203e685a8664802300441e1834b0252006409d83c50f5a1b6c36780f901da249c1ab86f300f2156c3cd81a281f30f1442585ee80230f0c0948011186242bc15e82bf1996138401fc241080d004609483c30de6156c00884530cf6171486a82630dae1b64096816120fa070408981eb0679004600c834b076204a41e18b5d0de617c41c5861d03ae05a465a8be3007e13dc55e885514f62ae43048cf101f204ac3b48f7d0eae315c00884830cd913de2ae852915d633c457343c3869604a404583c30ace150427b4567811604a45e183c300320d2c2f745338cc600a403343c382520554045434b82520d2c295808a869704a42c4872f04b2221c1e1841d069601e443d8163033d14ae2c488d289db2af44dc8cef148d0ec6094815585560c7c1e283ac825314ac27681550252170c00c87e9076114ae0aa9103025113b600c81290a66055461c85c319461fa408a8cb5022d04a629584ed02aa00640948ab30cb614fc55c412982aa13b400c8be5025214fe2b981210bb614fc1b7819e8a9708ac80844ed803213b4299c01905160554225c0190d2a15cc2df86e10e5e1eec12a81210c56176c2ec85d30a02067c1b7882501561f5429b874d1d9e3c6c00e810317d22cc218fc6d9072a0e5c20386fc85730c7c5fd419b88e204820aac19b0032055404582ab047e0ae422586f30ac223f455c444b833600640aa808b05720e7c46a891483370554045823f03350ae604581550a5608fe22b823e8337022c0aa82ab0dca18440cd90db1f0a112c38485050572254c1d9452d8b761fa2274c5150ada14b20aac08b02aa14cc1e4c57f0782328c3ba83c9026e11242744533803214cc1d8c3b11d7e04a6094890e8a67022c1e081550de6156c28a852d8dd6124434883ae87b315b43ca4155811600641e086f30ab623d439783d90ac22af4559865b0c0e2ae409786eb148e1a440aa83af0a1212421ecc08b003222b448c890f0cb6245409788e119de0f64461452b803213b647a86f2835f00641e280790b12213c375864f035e13b488887d9208e42b402a85f70a9501ae1e2806b1ec50ace045852b09ed066e159819a8a5718441e282ad0dfa2de422585048a27144c7ec44f78032022c3278ccb052604fc2328513044113a62828066827f0aa409f4215842a19743d142ad855a066a1d8cae10cb62b9a10ac9830cb625f20d3c115178d066621c8cca8117069c0cc845321aa184c30181d3050e006485584f709d2022c15682150cba2f8c0dc875905c6232c3fc4215850e2f8c4cc81b9146241a44f84199834e066429583b10cba115c00c8215037215b414583c9120e287a1d8c019034e0664295808b076226644ff893f1432167a295c5b51a350ec622b8aaa842b1bcc1c5855b04272eac1d041998332084c32e808b036e00640d38215037215cc1458695141224ec4ca906913f6093c354808907e20d746cb80630ac2234210ac2130cba022c0db8019034e0a2c3798cb507622f8c10a898112a2257449486870a5a3104354421587161a5410a428ba15e30c4144c3570a25066600c82930a26084c32e808b036e069c0cc90af11de1bca0ccc01907161bcc8578211042a25742ae8198842b33144da8a77156e41dc04483cb1b19084e00c808b034e0854109899913fe24fc04484ab08f62c4450c42138bc61bcc1c58cb517c62484109828912c225544c3852d095211ec2428b1112d50a26436852b1372215453d85670512300404487650e7a12aa10ac1b70526144c10a8a0d1796288a10ac6f312ea2f8c14386f311ea21b44dc8abd14f63004044843921b60f2c83b8d8c834f14cc41885330116069c32f828b037227e44c9906f09561724242821514250a2e299828b0b761312145c533034e197c28a901d0b6a0a2c4a7896f12f643cc4b2428b8cbe145480e85b519760a2c47c890d11ca43cc480428b8a2a40743068af107960a2a306c687049e1aa41f8835d07960052299c1a70a6613cc32f865d0dda1a6c37945338116069c32f85330c1a06e44fc8993095611ec2428b1114251836299808b034e197c3798be3196a29c403c85730fc62c44306886d0a5a253c4bd912b12c91836429860c8caf09645b945338032022c0d3865f036e0a4c28985330372287450389931d7e1a1c2ae88cf0af6365a299c0190526144c0d3865f0cba1bb4379838b0ab62534375864d0ca214cc7c141a78cae20c40d34657834e00640458657133206e44ff8a2b127e3004044862109562b9450c866917a2085232bc0190116069c3798cb50ab604545bf8dd107e6195c4ee89ab225627121f9ca8b0cc225f20d3c0190116069c27983f30de5069e356899913fe28ac0d38a0c8d5b0e2c5f186b1051e188449690971371198660089d2834f400449f408b8116069a298c5370389069e0d3857309da1cbc28086610cba197c29885150b762fdc61288590f6e17dc20e841b0ef614dc6538a5d12f2259c56445318032069c330865f0cba0dd42e3853f12162abc513853112f119860d3857309da1cbc35685150b762fdc42c87b70bee10743bd8ca70cc11ac65598cc512f91ab600c81a706ea171c29f86ad0cb6285229fc57309da1cbc28086eb0a7e29442aa85f7083614dc3be8f6f0ca11ab655986f30ac2243a330c0190b76) (q (ReplayFast.packedGroup 6 0x11dc29f8fa90c9d05c606480bd02e21a5c3758559031608ac20a417188ee0b7a043c3c1026e021c1254013853a0a8c009807302e10a2e0dd828a897f13ec3404171853a004c17e813307020dbc16881d502e211e422385070196137c54e41d589ce17c42fa4171853a0a8c00982c305fa0f040ea8170891f2b5457485cb0d390756673885706ba004437e84ec82e30a7400982fd05520f04099836f05a20ea415582a30dca123c0b880cb0a36075427d82b9097e1a045fa44bf8e22104c0fe41718ab60a741e08ce70586215c1c0836f05a20aac15186e5019e3b3412184bf02e21bd4276859d118a244462f891a897f123c2ad854d085e3c34377859d1c523a5c6a78ea71d4a03641a541719a8e38840b88df0862b071c34842af855e0eb437989d5062a25fa1d6c6590cbe261418a89da855f1bcc4c5831513c10a2e1fe9016838f196432f898515aa052e4b38a6880270a741d684cb02060f0415182ab0f320a64154814b20320dbc168835d022a0a1c372856710c611e421c8465096212fc27d84c10026071c2048a4b202e057c15785010a6a0a2c45e85ef19de238a2b3c55b0af21b342a4829d06de0b0c1e082a305560eb42658799020e194414c82a90296159c376472b887a23da376c35d0de61bb437ec59d0d511bb64c58ac115b624744d48aee8acf040c29c85670f7d1b3614e836f05860f0415182ab075a132c3cc81070ca20a64154814b0af2156c372855920320e041b782d10d9a004c7858a3e8d9b172423d84e3019e177c37985e7155a28ec56345358d9a1bcc29a8d1f0d211b3637785350c522ad2328c6eb0ca210cc2ac43ad853a0b44154802b029e112423c829d055200ac2b6814e853b0f041d6829d08ee0f22358cabf15fe031c57c46ad8bde3d54561429d8782376c1e0829d05c11a762f48ae88c4709145364493892612640bf44ed93c22c0c6778a6e853b0f041d686cf19ba0f041b7865d0e860eb41ae86d903463f642ad86830de61aa414e42af916622ec44688b8853b344c537428b85161a9c378859c85170a2c47a84ed0abe24720a2c145053a0abc311436780421b6436786db086e15647ef85e10b72125c8984013800a1b041b382c300251a6e6338af48d2325fc567896714c5198e377859d1d2106160c285588cc3138c39a85df019d19761d682dd072a0b022e6c3c105c106160c2854e8a833ba428d841489431c14412868f0a823f72102c205040e129c7a285cc82ff05fc01584a08c9f3974475802e8c7b14f438b8634827704ec3324617883a1d0420b460da1b200143b98f33175d17fe3878f9d02f514fe16f853f0ec611b439785c08be3126406745ef931229b44b38ad88b83157420a414b8a0a052a2cfc59f0c7a18fc745459f9c9e18ec72a457f8bfe1dc22b3c4b3209113de48c84f71225157605f80c904b915061ac8bf08a7f0b7c23684168a67107443f841684b71cbc12d414b82960eba294c2eb1375146e0668ce28a330eb41d780531da1140637586910aaa0eb41d785211ba513de82c890c87c316741f044e98b3a344a262c7030b721d32241c51708aa10b42d7445f8ae21eca05dc2ab017504f609e87db06470e6417c83ef1bc60c8a22ac5171c0a3fda225c3c30386099a220c753054e19f4845832887c31a5474743c98d9e1a42035c39300d50f162db875a878700ac3d243b38e16220a1d8c3e111bd0da62e0845e852b16e414a4051809601421a5c03904710ce628e833886931cac868433d865e0cb41b4830482af2b7c24e80cb02ae2c3218fc05508c90b9637585150ada211a159c3c508510ab60e0905a8537111c22a82e4851727345758cef14b1092e0a584cb0769090630b869c847f0f14282853280cf0f0436d851b0a32019a0e0c4590892052c0ba8d22837b004437841af86de10043a2412b84aa16fc5018b30825315cc09085db0bb214040cf853706de209207cc17510f1022e40f8072807f0afc00cd063086641d2008c01101f23c4428a808b0e4a24940a184490a0a1fb2008c0f90022022c2e1803f003222040954011825203e401f80110cba197c37988ab078213a2094c0f902520d24788808a8253006407c803f0b7604a43f4812b898a045a094c3c901f31bcc01f81290022197c45480790ab604ac04581af01f2281a0d7c8a90ab6157407c8a1c825306bc379855b025604a20d7c12b011600fc008865d0cbe006429f8117155e0a84485412b807e004432f8019025606bc379855b11520acc09d83c500f21104327824b12460a4c3d341af825600fc0d7812b0de6156c0d1c6eb05f61a441e08ef7075e0aa43b3412b807e004432e865f0dda2abc095894d0de504ae008803f15e2197432f86f30ac2242c12783f1110d00fe01f812b219e1c5c22b81c0822702f40de403f8032044c09581a3011608fc8558c31215e0a4c27082bd007e332a11fc6f3022604ac3a981a3011601cc376859118620adc11f82411d7e236467788f284832814476838b1a9632d211fc55d0ac2241467788dc834704ac18f82ab1f0a0ecc38482ad0c221b8461882bd12a504ae0d1808b0256115c2e181c197120a6a095c12b00f2004432e81130346022c379855b01f223ba095c019022604aa0d1c0190226055411f812b976a1bca089c0190516044a094c8d30115044e089844b0115044e18f8f2a8023) (ReplayFast.packedGroup 6 0x141a07ac687158102ee3238328816b34a4560408b85c209c416e406b98022a5201fc9a314a1006632c891c8027004c1e08019103a221c1b7858900f209640d08227033d0066009801902de0f0409f808b00d61d0c275802b07261e040e780b500f20f3c09788a1007e00442ce82932152107a01fc013079e0f0403c8019025e228405d816f027e022c035874309d600ac1c98781039e02d4143803f0b3a1a945818c9715f502d624b844709f602d41fd80f4807f0f040098bc30032022c0b780bb025e01ac1e786ef005a0e4c2d287430f0206947b18115050e00fc1f88133029e186c4a6413392ea0784390871f0bca28da01fc013003205bc1c983c100d600b403c83e921f20b7a00cc0190546052200cc013027e08fc09b801900f200fc09d8133078a218c1e081bd09da167414986a906ba1d8a0a7cc970c522a3c445843d156d0526009813f047e04dc03c803f027604cc1e2802d0a460f041da8ef70d9e153c2aa814908da152c16b414988d2320420a833906de0e043304137802604fc11f8019048104ce0098019027e08fc1208155026e0a8c1438079007e04ec43183c1199610e422382930ec60d7409984ed0d22071c3554133802204ca09bc013007e3bdc36786db07820ed40c289a30aa904ce355862907e500fe2bd8012803301e41e082b31141004e00984ff0782004c01f8019075d019e2b9862a807f04cc15582a30782004c12d86e500ce208c2df836f05a200fc14584bf070900fe074803e80cf004c099829900ce0a8c46d80130e5e0f04099813705a2105c20e821d07fe405415182ab0dca13cc340857e826f04cc009829900ce0a8c46d801302660a6403383c1026e1cbc20b82a9029e040c1d482a31e0a107410e8fe306aa0b7a09bc1330552004c14c8067029e0a8c1e083a90a320aac143836f062e04dc0d181670292057a0b3c72f0a9617dc884415f82be09240cf415f8b0e0d74015872f0832057c300851b0f9e16f476084f71d1a0044777891d075a24420a4c5b30a7104de2b9801280cf16ec0e08067198104ce00983c10dca3bdc3a186db0daa1b3c36c8395055a04cc51f80750b9a1b9477b86d900261b6c1ca83c10e860ab436786d5026628fc03a836f078215cc0d1865c8267096c4118375007f2f3441182550b7e26bc808822303fa131c76740198ae60f22009c3c1053a0a8c1548013075e3d8c282839700322ec44e588850486146c0b38429114211cc1b340198782004c1d78397053a0a8c15485050d9e1b6c7b182ab05320f2400c803f0a3604dc099901102ce06441b341338d9e1b6c7a8403f87820a7414c82a305560aa400983af1ec614141cb83c900321b3c66e855b0db20e2436d8287007e04cc06480cd06de059c20a801506ce1564117829b0a5e17240d28171002213b434e90590c4627546478a62826700fc34a8cdd0ab60b040a4838103aa04cc0128711221205c411780110b3e123a0b8c6950cc5052620a81910486094421b8493019d04ce15c8447104210da01fc653007e3f6200cc6cf19ba1b6436d813300320fc409b89270022031e2ce871e803333742ad8287018e00640088fd909da0c541e28eef055e0d7420a80150a7e43dc03b818b0b5504ce3678cdd0ab61b6436d813307e221fc5178137124e1bbc276859d0d4e0d7420e81910e2210dc23d86ad0b56172439141379ede0d5460a413399ba156c06380191fb20b0437784ed0b3a1a9c1ae8415002a064411790f7086e11ec35685ab0b9217a447840c786de1702036c56d089211e2009c3c10026272c1f88bb1043a11a414e82a30ee201cc21488a108ee006e539855680270a74151806d00e60a74036813302e2004c06384e702ce04dc00d88630aae17242ce871c803716e4273870305520a8c14c834d0292006c1d482ab07821b942bc84ed0b3a0bf46388a1103de2c3c2a48415083a10bc1f8870f13fa1334110869b08ea317a17ec7031e1a125c2a4837f161e105414983fe84431ac454a40c780da05240b880130782031c43181370442105456885c907c208442cd871c8443410c28d90070aad04de0368149053a0aac0b881370de5031e14e82a905460a641a6806d003605240b8801307520aac14383c10dca15e45c480c707e211b4821851b13fa1f3c05584ed05fa401c2ac86cb04410bf62bc859d0a361f3c23d8f0d1586152417e84758cb22bfc125ccef14d1031e2bc855b069a0a1c20a822f08d2092c365854909da11d421b8447018d11d62ce8695082a08bc2ad847b15860bf432c848e85fb3aac64b8f80818f17b45568a8715c6031c574424b9d8e1562110c437032311d416f4171853a01b417e813305320aa41a681910dd600fc110406d80260a74151817100da236a108c8fb123904de4548c9d0421021e21e8ac080db0a7414c83c1026e092c224856d010e2d8c388806d1dd23b845684171853a0aa414c801307520a8c1e085330e22021c0a7851902e214042658a170a7217242b344cb829e00ac29987110e1e150429f807713b2141c2398f5882e3004c1e08533053a0a64388808707521464154814f069a1b940b884cb0a72172429a85678a7e01dc12e8a89082914d600983c10a660a7414c8711010e0aa40a786e5075214642658103069a16bc2a081710056127423b82df057e13ea265c34d0a8214cc0b887070bc2))))) (q (q (q (ReplayFast.packedGroup 6 0x149e29384d309b63a7a293ce9b09aa3a8a1dacdbb076a047a0e7c1cf1235149634681b88a33184c31a43638fca0d8a27cc8e917be22ba274c3fd0835117e2cf8a0a88ab14dc1f4445184da1ad21f7c32f10e6026c17c802e8187030c1f744418dd60b942b69090878b1bac2ac8fc11f4e1b4c36b864e868317745d1423d823e2d3a0f7c2f707f60fb2026c04d020607bc0a6416d849a171404e81fd07960dd411e8d7e82b7171404e816d02b5045e08b834086db3d740de8aac8687087459b41818202011c0c08342803300646bd89108033196c00c43678022018a0f9c0130e2e1c440f9857f1dd2054410e83c513962dea108c8f504210d0e009815284972e745cd871883ff1b8422a416d82da07fa102c2190bae35fa0f6c7ff147102ae10285ce81470f7c0ad4063814602ac5348c3f00c6028c87480130146018c1258917221e0df451980ab14d207b465d898483db1384412824306420d0c1f686c703d9092e37d80a3802628cc5808095130a028c5498aff1976245c2ce871d0b92092c388872f15d243cc2bd8ad50a3a16a470c80ea8497004c5198063018e02544c28cbb1022245a051c095002628cc4c2838b198a2aec1d18115023a27b448b40959602031c031809506d6209457480ab14d20bdc6bf8a9307da070c56a90f315fd02560638013015629a40318095017a032c0dd824301462104283409595fe025412580c7160202ac534806315d23b6456a85b916da070c36d89bd178a1774067424b818e20b40314095818e2c040558a6908f6031457f8ad5090a2a4c04a878915d1031e1f880c6815702ac55d824b16020db403182a11032245a125c6a109d1052e30581fc815713a41e9806306fa19e419d824b07a202ac0a58ae881571b8c2c080050a363994055424b829613e4574414b80c60fd419d858b15a9018e0a5824b130a018c57489db08822a4c044801314660e2c22f891708a22bd444c83a5022a0d9c257445f823a08cc0f344518496052c220801314660e2c4ed89851526022425784391976245c28a8571038e14f408a814102621c5c1d287ab214511060a5824b130a004c51984511976117c48b414b86da092c2208cb480c7004c0318af5113228cc1c5824b130a052c28c811d068a245a28cc01314660e2c0318af511320e920a5c4410749018e0318ad5049626144ed851902962a4c04485250e2e19d414e81b715fe1a542ce8735090a3652292c06315aa1494534824b0dc2004c51983850b762aec220850b07163f541d290932131149612589671309052e0318ad50dc2092c4c285bd0cf60e140a54519849626140098a331976245a031c5b30e06004c519872f049626143808b010b3a32ec03189168497092c1b6450586de0252125c24b0a0a224455d4505849614ac15089168497276c57f8073049507b6039910f03da19521b6c0131465028e41282550e5e16fc1b681fd01c61414534882d07da028c1a390fe8a0b28cc12a85bf12d207ea214c1bd023d107e00981b88683107c5164149885205220fcc01f0a4d03f612683cb07020dbc1c180fd09be07e45e6850700f20d041148c2c884f201c213419187ea06446cc83f511c5140610081fd020625ca27bd003050e43a454f880889db0f2c43844eb8da22d32273c87518e1131e39786e1098d132e46282eb11c51246375849087c7174c2d98b42873b0f8c1ce44b3806a2d2a0bec4b3119905e6685817d09961e4c0bc8d0e899705f44af8d06898f19ec75a44c186ea0a9c10c44bf9a92231225cc7110839124e0e08ac2891f300c60c44878fba0c9a241cd2b019d11d623a88c480c71c7c1f88c6f00c511d64748151023e029459588ae88ab1714243444b9312049c55f44419576049c4c2442f9376049c497442980061e3c1878db0879324bc08e88c4828f15b41e4814708b212e220fca390cb228ca20cc439050e057a1f9c05305690f860ea8726879f0324065869e8793149439442d786523fd416b43c59e4e27bc70d420382ea080a0d0c09d0b8a2fcc0d081fc837f06fc1f743c184f200ba096c1bf025a07ea1d9c4c109860ecc4d743af85e6106a1d6c375053506860819004832306840c88a4085370f2c14d43a98816099a1cbc7551fb607ea1cac57302410dfe09383a486cf10e40e342c385862912111c22306790d36302828f0c490ce61e5837519f50c5e1e5838319f50c562dd8b9085fb16d424142f18b6a115202cc01f00b10b7628a8b6684ff004c13f42b980261f1a159d01f17a90abe38887de80470134011405188920142156c43910dd0aae1e5857c855308040818f1a854716e4225429d8e5e1e32111c04d04450a6e126841c82af2fe45bf8b63085a055a14cc5c317d50a2e12a85bf1d9509c612a85bf0256360212dc375088109461ba80aa8483307c437416382c621ea11fc225019d089e1878d86844702ec17880bf0609088605e8836839f23fc24288e8838f15c441d419d9646192c0ce41c1951a2b3c2428af88347013c15c41a18ac63b7a0c8c56111b9062e3d587d281d711e426e80ea830b157420d417188ae250a043c087152d05be21c81f082cf26ec53e808912c5057e3138c350c0a2bfa0aacab50abe2b8a0a7c02f069a04042a941498f1e368a09fc2e3222504ee48d8687123904de62d82e082672afc2948a48825f1c0c79f40eb81d6) (ReplayFast.packedGroup 6 0x29e4009802f027a116403a814d0206052402681bd0892115c21c88310dc604d432a80c708f904d60fc811500c6057c14382230cf238cc84e81170f2e29ba073c0e70e2e01d409e8459106202ec39d83751781039e09e8149009a06f420c407581ce01d409e8013029201340de80630a2a15b43f78115087238cc32c8104809b039c418804d0cf21cb41be8b070a06128c2cc404d827a115c0a4856d1062051c0268b7f02c101361ba819d028e052409e84571062058409a8013027a1164224802f10620bf4393804d03d20744387841b16aa121a0e8d045065d067609e814908ae051c418801308b21124017814d02060bc40b0c1bd0925051e418813d08ae05240098449005e15b428a8ca30b761584397902517ee17640a387b702c206460de806282c307e486c872f0d2a17dc20d846d016606f40e041478e5e2fdc651813d0892067c09a83750fba051c23982bb05b5055e00c8cb4829300bc2b685150dd20edc38887d6827b07c4017856d027a014c1ba886f2076039c371814903e612e20a4c2d308f104f61ba903b0e2e07c40fb832e805f332c22b85150e4a3c44073856d1062052401781bd10c604f40ab81610052067438b85bb01760a0440581910f921ce4887419d8292067414e82590e5e176c2ec8a20833b0f2c0ce419185c606420cec8311e221454392802f027a115c0a481bd0ada218c0ab81610052039c0f188b505c60a044058191849217bc2ce884482c3080c38b8161017504f62b68f11106200bc0a484490a2a1c9423e87bd0e62429c17c813d0406067438b905e82c31c5c19e8305017e1322017c149089214543928f110ada00bc23e87bd0e62429c13a813d03222e941358ec50aa100be07384490a2a1c942b686e302c209e449b802e82c33c442b6827702c204c482981d1164d09de22487dc84932b8c5678211911a298a0c3c02f096a305a0a4cf110ada20c430f81870422146c0a44211889215b430f81870422050c2b684490a2a1c9478888310fb60be419180bb0e1e092477a84ec8493155c2ee8800842314543928f11106229e438b80bb16aa0ec41a883ff05f23ddc017419184ee00ba0c3c449030e064459381610fb9064604f8ca30ada187c7624187889204c43ee41499e6240443c28373064d039e2b688310e1640ec0738f1106721c0c86c80050e0a158c30f901081cf15b438288310e061c2c81d90d9000a146c36485150daa1b4421d84911cca094203ac72d0849014654885328097184c21b403f823e0e9a00dc2430835003e166800f05961cb420e80e7082e0d5410e849b019e13c47748bdb0a35003e00782cb059a006c15f82bd007e1cbc20e824909f500fe01f841500ea01dc02580cb09f5012e06789e704560f1201fc03f0b02061c03a83c4807f090c27d401b801e0b3415f82bd007e0b1c0078149037a0b2c166801300360afc15e805101be218c0c88211009610a411e8db71b7a369c1878590842300541a184b88323003c15e801b05960b3400988630e5e10742fd8153009610a20a9cb8b171a1c620a4c2c705960b34009801b001e0afc15e80510d0211cc86d405180a200fc43190bb16461c5c0bd850f064e012c0738391085236dc2708dc10d46041665a856a80a3218c6df803f217610a438b804a807f18ac01f86eb0a3d00fe375807500ee0f840178521007e4242007c01b05960b34163873b00a2007c13e82bb001e0ca41eb83270e2e05ec2878b230c961fcc7f1400f837a041439d801b05960b3400982c710c6003c27a8e1b029236fc6db8db31b4e0c242d14149803214fc71f8e770612399a007c1050e76006c16582cd00260b1c43180df0292003c00c81531395003e0078d8b1cee399c62288c513360ccc08e87a082a7014415d82cd176208744d3414982921682082c0510576006c16582cd00260b1c43190a1037a05ec2878063043a039c0678171020a047c1da84e11b7e18ec6e04105843a2f6c1ff40518e76006c16582cd00260b1c23682c1082e00544e5835700961cbc4398863037a018c082853f00a104165f082110d12390473483091cf1012e2a2804b100501462c88dbc8037014416582cd082a0fc4821801a812b06f42d04051808e004c02881070a2a054a028c2cb059a004c011846900a2011c1638863020a21844b9862b0052329c39d85a5058211b41938357139614f42c88211001e06445da8c9b012a1a24735453d864e218c6ba81bd13762314150899a820b0b2c16680e70f0e11cc29e4051808e004c36d827d020a3ca4023810502a601440a6427784ee09d45d48efe8b0f14dc1f54581843e2cda10aca910afd02d6009856a803300640098117024602d408e81150b022b1410a4581958a34744bf40b5816a34cc69b40198032245448582478cbe018a061c1c30185058e12381628aff3d742bec8e300221bc447141578a2e3c9c0ab439d8b7e1d32087c10f073915e63088b4880b300a402c456b837a28e22b3c6010839158e381860c8ac314745cb4155954a0552222c44521b5157608e90d284d309a477d45538a2a1cbc651856b062a1dd40908ef50aa5153e1ba85a7054e445a2a5c3f5049d15260de8f5d1449051e28a81468a8306f47ae8a5a8173034c3e880b88a7f23144cd8123137514e6143828f03a62b3a29aca1b197625b2299cf5d037a235a294c5bd0edd)) (q (ReplayFast.packedGroup 6 0x10e4255802f1da613e2028c04d028e242448d80511222181c05388ff039e19cc1718bbb0b1606941f883d507da15f2053c051122200fc00985330b6a145c19d88671189014601f80510c06206a028c04d123619d4396803f0f06073c604866c809b20c401fc03f00a2004c299804d023e0e9c143815e807f004c299804d023e41c4028867f123600fc488837506520b8c422868321d204ea01fc051094a004c026811f115e00fc47b85330fea187403d9095074e3314211804304ca0e3c2214051802614cc026811f20e2004c299804d023e23dc84a8051118a23a447b8439087a3cec488405191d2004c02688af060e02240db823c809b00fc47b891b00260134028891d014e23a40e787030b721dac48884bf2005029e2e28051123a004c2998147009a01cc2bf838d1236231401f847b18ca0fc4002876b097e031a028c04d1236051c03984cb0afe004c299803f08f623dc81181a52226018c02885c518e223fc2c780a7045e07ec13385750202041c2ad8ca6814f004c299814712360134039857f09962424811803f08f6069402885c518e223fc2c785ea80a3004c299814712360134039857f0996408c0d2803f08f637340e7404d807e11ec009804d0982073c26285b90786169c17180a70afa070c1d480c4809b00fc23d801300a2171404e8b190342090c02682e31afe0dac27d404d809a246c4888607027619ba028c04d123a2444183803f08f623dc48d80130a6623a40e7843d0b7201440538b8f0af9029e01f847b0026139c29940518c0e075c23d82e30cd2030c2bf82ed0c4e12bc14887a10d510136488837d007e11ec47b891b09ee23a42e2809d043202dc58c403f807e014448e804d05c6246c060837d0cf21cb428182b100521ad42778531046d014602682e3007e246c5b09113027a2442026c03f11ee0134143805112220dd41eb8327020623a2028c5a7007d013601f85a7007e24441ba891b11ee004c299900311d20e9c6bf811e807f051c48d80130a662314026805109960c3401f40519236004c02880a7097e19cc33886031c5e04ea053c0130a66029c10a4051802614cc0a38287007e0a1c02840c196c22442026c8c51236013414380c109960c4a060c287014f004c2998147007f01cc01f404d828e246c05380730996030402680130a66246c462814700e6132c5f689110cee114c0ba88c4818312ac47440a7918a004c08f8151047a05740b08475014e1fac0608021093a36a41848db882c3004c08f8161097605942b484be82bb004c11e88c502ba058425e84bb02eb0c4c48d801314d612fa0b0c01302a2047c6d4815f83a612fa0aec01302a2047c23a80a7017e030400f802105fe12746da4147802605d40ae814b028e073c0af88c509f2058408f815108ea08f405f80c1014e038c24f801f1b7236a417f83091b6905860af88c502ba051c0e7814b115e0904474415f805e052c45780130a6621b447b4147828e13fc48e41478b661c0c48d872f0d0e057c3a681471221057e399814b02ba13e445780130a662e140f288f7022a145c691414b82ba05d439785bf04aa052c0af84c50786231408981610a2e17543b080130a66231448d81c30afe0e3463283f1075d058600985331236099c0d281c31baa15fa0afc14b09fe24740ae81751236073c0af8d8521b6018a0afc8ff02be23dc0ae88e91236066c2e48c2682bf239c0a5c15f055a057c48d80130a66052c28b85d504f605840d281c30afe375446287b7127a20920b0cf75029709542df815d11d2073c0a5815f04aa06940ae81cf11fe1cbc2cb85c90629057e0af81151222057447488f7087a05840ae801302be21942b04161a13223fa0afc91b04aa16fc0ae88e903f606940af802f11ee058489788fe82c309542b983e282bf16fc12a81fb034a2cc4041891b1222057447480130a6623146ea857d0ffa10140e7855b095a2a0c5d3872a82bb05d4009853302c20574462819d12221f2c0af419d82ea058412a872f0dc207fc33d86d1076618d20b0c0130a66058465a4185813a2cc20bac01307be14ca0b2c013074e14ca0b0c013022a328c08f415f979e15fa0adc3890d720536873875880a315fc0098050829304540ad414798fa3d5209ec75300c504d608a816e8207020c56940e78822295a040ca01128202244cd407f8756270c029807f02a207e40ba8f010d960b7203fc3ab08ae054203dc1bd00f501f625b8be880f701ec605889b00f613fc813889e80f701f403d8f5d177e21aa03ec07b10fa217c431856f176e0db203dcf5d0026209c081889b002601ec40285b900fa020403981c303de26f4813889f0caa150c3638be7137e138c067407b80f6004c413407b80fa01ec03f8815170a216c0f280e7034d01fe56b885b010201fc19d889f17ae226a081d0391069039e21c808100f601fc5f688892186117441f40c7874e2a444718123149101261fd8184801f003c61f89ca801f031c1c180e7093611cc7d9800f05b201241b882b4801f039c0b4800e81cf031c1c182df057e17fc2cc8b1d1395031e450838302d2031c16c800f88ee003a063cbdd03220b1c277845f1cca272a03ac9bd03de0752026cbd7123900be09e8831009a22041ec802f0a5a15b428a849116fe3bac3c282e5088205942f08ee91fe61fa4388871720be2eb4438404d81ce) (q (ReplayFast.packedGroup 6 0xcbc58b830f09fe1642021cb25031a060c6f38b34806f00442d140318cb2091a00bc0370512005a00ec0b1003a2d6c5a8830916ad005e01b803101621b0c35f87130c9a223c0188017006e1afc361864d01621b8436f80111e06168c0cd8c99186e0c2463b40378062039200bc0310162005c01b84710086334459e8c9519c22ccc3a3873f202620bc31c84d709b233e44148cfe806f33cc59e803101621c543868713192a30cc23c8ce101b600dc01d8239049633b402a8056802f2cf400b808f0c7202c436186bf01de11c43298ce10dce334464a83570842036c3e287470e9e1cfc7c6846f09ae33e418e80d7182503be0188c32802f00c46198b3d19c200dc047863901621b0c35f8479192a330c32986e701b60cdc00b835700de040c077874719f21cfc1078ed719d9040e10b81028047063c01140f581ea2afa081c4d70205058e01d8b86811f023c34a803101622cf464a8c33198633e467f80db006e0cdc10b84db0205034e05880db01a62d6a072c0b105b5023e26f80310162069c0218cd1167a325461980db01ca03bc2fb8507094a01bc3a48fe7011e2dc44108ced06963382072c0b1192a2cf40188c3301b6069c0218c1300de1d3c7c682db01af02c464a8cc3066e1b1c80782e701ae31cc1838b71069e3ae407280a707d5010e0b18b2d00862c5a0d3c03101622cf464a8c331986338406d8037002e0c742fb829300de1294261874916e23f9c0474017967a00dc0588c95066e1c54370870d0dc61c4c6098209034e1344676820b085a12c45b8831f002e092a0d3cb3d0162325406d8102806300c416286df0d7e1b0c32981bd00c61a546248c58834318fc031419d972a18fc5c041778f2e298a0a9c1bd007d015e37086e3085a12c4232403180622c940ce8cad1942015c31c863b195e13841ab869880af327c65080b118f6036c38a86e10e1a1b8c38986e502ee015c2168ca509663b5c0a987b910ca1d440b487c282ef02c463d80db193e12c40bb8c891949067605882de83371b7c2ce4031806202c463d8b25195e32b459d87470e7e37a465040b9837a2b02018c0b105be13841ab80310172066c34c40b98872213c410403186ae09cc21c80b10e2a1b8438686e30e261b940ce81a1056a2dbc1f9803118f62c945af8c6102a60c2c05c81d7199622da0d1c0b10e1a185a0d0c0b10e261fc4195419d8582066e31c80b118f62c946508ca500721e7a0bbcc9f09862d7a0b1c039006e30a2058c0b107060dbc361851282af0b8c42e40b187061b9437086df0162045c0b18156816306f438a870d0dbe1b8c38986e5195a10042068cc318260b2416a83cb18aa2cf401f83b902ee2f2412581011e8e02c20b1c57b00f2058c69382f2831318fc1b3417d8abe12020bac5b90cfe027424b84470999059608e83a682c30e341d18dd5152204540d2828706c2018c7c290db0e2e19ec297415f8ea6169c09f806282bb1cbc275839c81af035c187835e828f262409eccbb007d04ee5488a6c823f0aa40fe40fd81fa0a6a08dcc190fee08da003d0510fb6185431780070c61038e0d180e3185e18da086cbe31435042e3758ccb05f60f1a084c01307be283a03dc07b0355041e03d848a820701ec11640f380f63042063c07b0351030603d8fc2816f01ec7c7407d80f63d0a02ec3cb007d013e1088ae2809700bc551402b90da2a8a00ec01d061a0c3c62e401d983a0c2c610400b899e017401584890016040a006c70d0835002e2a684d70b92134c00e83070096013c006807d031a002c05b8357018210d42a38acb0216083413f8fe107d902de00584d709a600740258307009e003403e80b70ca62b2c08583cf031102de26b85c909a60074063804a80fb2da4634830b190d013e784835305fe3c0c01684e509ea3ed45a3404b860e39cc0258b6f001a089c71d404b9ce60c1c7318aa7061201f471d401d9d0e39ec025801d01e6042c08681091c12153466b800b060e1b747848e6d0616363c0728c510cd6123474a81d71d26267c3bb89d71675012e73d804b0ada002c73d8cd7060e151c2a680b71cda0c2c1848d8f1c86013c1e040b78a9a151c0c68fe10016335c7848353011a270415990171c12388c20d87b50e22371c058c26702a1012e00583070a8e15340258e6d1e1211c421b404b8042335c183830b0612363c7218c5100960ae2046c21b064100ae02e802b060e172426d84d70a4e00347458d931ce20c2c186811b1cfd00ae26d84d719ca172426d84d70a4e0c1c7458ea1011a00b401582ff01920622046c4db09ae00346c98033016201bc3a48fe700163a2c0c680b7099e127425284f3011a075c86f8e2703b63d1c706405d89ae136c6ff85c91552002c26b83071bf62ef46f681071bca0174357840f059e05f477c822108e217e4319868082370b3c7234107860e041c6f08b6f001a37641878d70820f0c1c18583091ae2376403ec04f00f9040e26b84d3060e3a6473e81031b220c3c1858e4516de39ba081c3070019031e21a80c1831a3d1a05bc0bf05fe0c041cc82831595029e26f823e80a303241fe81bb09d207ec0fe90ff06320fb2026c98b0d0e262201fc051123a0134474891b02761aa401f847b095212ac5eb8f550cda10e418589110c062694462403f9236014448e803f014e046c3e040a7809a23a401f81cf0952) (ReplayFast.packedGroup 6 0xe2c00583070e5e09542df85e303ae2bec000910f06fa01dc1f883d10382322c60680dd077a0eec103833506c608ea062c54b15f103061fa85e307a6402c1248721034a16e47a640b182ee28b202ec5e300ba1714058809d000600440e181ef137a2104067840b092a0312058c17d1569029e788897f106200bc4ea8a8d0112070425540a38a162be47898593034a162c38e83f10cce405c7ea8a2c80ef19e403b4099802628b2047c1c3052a0fb2046c86d1569010633f85bd0081022e1fa8a6c807b00f4816408595221e5c1438148800300047cb407b80020eca03bc001025d01be000834880c300044d7405d80020d6a02dc0010edd0166000840880af00041c24055800226c2025c00117dd011e0008a98808b0004235404380023ec2020c00117a500f600083248077000438c40399b8636bc6e48dab0f52372a01ac5b7000500ce1e5862c805706b401e4023805e0db2005c00104aa1cbc33f800b030a2fbc04e88411d663fb4884833c80073d74001401d83fa0f7419540178d0e06e2001c1bd002e000c567828700460dd400e8621187600fc01180131436314c025401d8046007453f8003159e00ac21e804a8057000c5678ee315b1008e0098a1b003a29fc0018acf138e0a3c1d083a70d7204543138439087a07c455140038006077456c815f15b5000e00180131436271c0158a5300462b6c0b08ad88057008c56d802b049e2b62015c00300e60fc45ed8bcd00561b641c98399143600cc55182a100b900ce39791090c66118c22785fc8057000c1f880730e5e16fc5ed8051104a0fa41a3819e804700040018675150200aa00ec02314a6007456d800315b200cc67789c680670df410290e88047000c00e8adb0f96004c1bc8219050e043200ec003003a2b3c260867b0132008c226802b096a4284134402b95b2271c529801314360e34675402395b21a1c001801d159e026426089c70046180c36c86130c2a09a46428a528047007486a8ace802f2f8c00b401d803a271c0118a5310662b62011c01d0f96000a00ec0131436000c05182e310ba2b6200bc013143500461218a4c80170004294400380263d740de8a1b00162b3c83f802f037a3d7400980031435002e0098f5d037a002c29a803e80173d740de801114fe002c4e3801314360e2c4b68539167e0dfc5514011837a3d7400589c712da004c50d8cbb007e0f2c65d803f0716300421c8011154615b41094011824e0e94143807921b60164045400d8be621ba005cf5d037a004c29a803f0796096a001c02b12d9000636287130dc61b7c38686bf0e2a0004001800d0ab601e43738555007606045cf8b9504960a14005400d802e33cc0018cf70dbe336c373863b06cd002e31d80628007000400882d3000211dc01980110002000c166800a800700ec01980110002000c16680170017313c67986c30d7e1b7c66d86530341000e005800d0006000438a86e50dc601dc4b9802902a2140443280470e2602c4197855b0d7e1b7c0a7876d04da1f9c00e88250b21000e38980b1001a0cbc00580330022000438a86e10d861c3436f86e30496000c2c882cd09fe3ed42d1400d8dbe00cc005803f0022000437086c30dc60b3401a8039008200345be862102aa13fc7da8694801b0004022855b00221afc37186e510ca05440118973005200340a740418002156c00887150e1a1b8c38986e50496008c0c08c1302e62f2201cc0010ab6004437186e51726008c0c08c0702e62ee201ac4730001000e0588b7d170e0c3c00140339a8a1bca00bc4770001003600080b1084e0032008c00108ee000403c80010d7e1b8c37286c5008225cc0808554801701e4000c0010016005c058870d0e26140c22840018d861afc00886530dbe000465b8c430312330a000c6c700020fac36186bf0022194c38a86df0d8a00cc2d7847b0fc6156c37980630dbe0fd419f8a6c806702c43868ee700150006000800b002e02c438687130d6a140c1a980a680031b0c35f80110ca61b7c0008b2f1636062459e40018d8e005c36186bf0022194c0058713008610ac1f482250d4202c438a86e10e1a1b8c37280330a0613d4053847106620b6c137830706563c1c01c8431006a2e04125819d000100e60588163191900ce00582250d8e005c36186bf0022194c021842b07d200cc05886df0a06029c1988055190e32540c48c3c806700d401c803317263c1c5b2405581b6005c350874b1665010e00b80b116ed004600b85030016137c058870d0e261ad41ab8011019e087c20d401186b2290a005c0430022005c35080b10e1a1c4c2818d2108e21ad40058c91199a036c59d874f1f1a3f040588c91091a1e2c65f400b81621c4c38686b508e2156c27a84ff0a061a847e08159091a002c6418c8718fe00e421084d7042e119c3d887b9101a1d4403780d901a62ff486f808d05ea075c0f58c5d170e2f641ea80f70365002e00584d700aa32cc41781b11675015626b80db042e0cdc03d400b81b6016c6648cb71676085c19b89d71452002c0604043802e02c4386871303461ad2008cfc1167202c459080170e1a1b7c389804300aa2cd4597806109ae140c27784710d6a2cf4596882f091a1ee45948337042e031c06e8b1304361e9c53083570022068458d405581622c8400b86df0dc61c4c372803b161204040428c2b160a)))) (q (q (ReplayFast.packedGroup 6 0x1060138287083e06f455f89471311007602381bd004e262400981b900822bb400e81a50aba00fc010801f0b6a03fa023c1bd004e26240098057037101060108703001a01042b0401d883e06f4013800d008e0074048837b131232ec01f8257054a143482f401d837a007400681ef004e262429b80cf202e06e465d803f06ea0aaa023c51d0bba13742d84027803a00342dc81c303de26f4013809700220d040674027803a003401380c311820be42914027837a003400e81c303de01dc01384330b9216e44de8b0309c6161c7a480ed00c500760de804d003a004c02381b8803b06f4536800d009e007400680850371013e0de800d009a16e455f8a6d152a013c12680130372014404184af15a610e4865800080a325a4100404f837a013455f8a6d007e240c20f404d837a0f6c536400d837a004c0dc89df001a00041478051027500360de805114da004c0dc800d09fe2c0c045838d0776186c68982b700c61a0c3088a44801b06f4006805114da022c0de8721201617244248f80801b06f4028801303720034023c44b0f2e29b2006c1bd009a26240288a6d13be2cfc54a8089001a12ac23d804f15be011a026c1bd13120144536801303720e340264051802606f40288aed00b226240dc805f007e0a8465a8fcb157d017e3978f11053600cc01e90a880b306f40288aed037206f402c8cbb007e0d1401e889c80b306f438f83f1197600cc01f4051883e06f42f180731312014402bc86d157d01460de838b0bc601cc4c489df0a2a32e401f8571009e04540988141074a0a1c147800102221eac54a85f30c79013e0de8571038e386c21c806a809b32e401f404b805e2afa023c1bd15da22340014043837a278434389de807b06f40098383002e03d465a8115024e048c0268029007d005e00b856a807319ec2268518805726dc001402980f215ec332402580f2162432b401d8b72001433f809d0096023c0ba804303a2039a00cc5a90005001600587050e121c1c381870b000600741ba821906520014126841b083a146c5aa9007093e07ec0c98778800b00743848375065240bc10c801905b21c0c36486d3080605fc0024019803a1c241ba801900260ca438587070e0a106c7d7875f0052065c3f94019803a1c241ba8329205e0cbc04b82190e0e0c1c34780e90ba2190c02f833504c20064055841b0e6e3f7403e879d0605006638184030c960014253849f0e6a334c5338018803b1c1c1d68707003a0b44169841d082e192412884e101590076074801d000a0dd438183d10e161c0c3828831013a35fc52f83e50049007638587030e0a0c1c201811f08020b141cb80ab0126027418d868f00d23fe47ee873704da1be400e86a107a202dc26986c0803b01a43be8019899e01f2005c15d005e007412a872f0b7e004c27f83750016128401e8825072a04a4115825e8017002c23b812080172a8416682d309fe00742df825506ea20941cb83cd00161acc115825508e6004c2b9819f0c1e0064432897320920f0c00181bd02960004031859d016600ac3228e0302e63aa2015c0311de21214581401984aa06f40a5800100c6167401580310032021c6e2402b807219140b58e02803b1cbc1d64001808e013c0158001003a1cbc0288ab517ee21bc628827080a3011c5318245009e00ac00e80030b7e02642e48121053a156c4cb803e805725fc04c808d0132015c4bf804f008e298c028802b000501464bf805113aa013c2c1804716c62fe421c84b118022a32028c5c7009f011c0288099009e015e02b803e809f011c02c804f000625fc531809900ea25a404f4059808e014600e8248808f011c009806e808f011c01f8013145a014402bccbb12fd01460098a2d008e00fc02882a1071620f455a405180e62b8c0098a2d008e00fc02c8002808f004c023897f015e000c57180a71682028c55a404780a201cc058872d008e19e402b40b196820fe457c40af8e5e15dc12c80af0796159a057ca2d0b76023203dc5930c821c7202ccc9300b101d6009808d145901be00e897f145a04f400e897f145a02340b4906d145a42d45bf405d8cee1cb401d401d8026017400e852b00f5017600e8ae3018201cc531401d80ba004c00e405d8b721c0c04e804b0cfe0174047817500ea103c0e88a5680bb0174037824d17e60454058406f94c628b4037879680eb01745318703009610442098d7f05c601d40d2808f204628b2047c175028901d6381804b082635fc171809d0cfe074410c85b900ee2bec1b285230b5e11ec5eb8af880bb19fc04e800115c6070c1b4884100ba0934488401d8b7228b4546808f0a3a007453181c3178a230403a82e8803b09342dc83750796105428783f1201200740d2843e811f147401f8a2d005e2ad4091808f02ed01de3968076811f16e40e18bc5118207bc4de820f054501ee381806100f619dc57c805115f6152c531407b945a0e2c12a872f007e044c15083a3156a045428b80af178e2cc42ea83af1e6230ba037c911024601660178ab480af093402b805909261cb488784e915f9016612685b90ffa0f0c0e1813900ea061a02bc70506fa124c2dc8059011d0146009872f04aa16fc028805700de141444e406f945a244412a82a1156a01ec4374057800216fc3458056800316fc57c800100de2bec872882c8003298c0628013145a) (q (ReplayFast.packedGroup 6 0xfc0938040811b003404686b681c72a140a940d98a923eec02c40c5814a00ea051c0110f9501d621e89b2807700440394023819e083c10e903100050046005801101de03cc0514011803600340088075009e01dc242803b0002181c35d80e28023008c00840758046004401d8001001a1a1c06c883900e9008e0d280e7018a01d4011800c818b039c1ba80c5009e00ec0008d7f02ae0032073c03b000203140098071001a181c00685cb071641bc071c6bd0a1600bc05c40c5834a13d406280750b9600bc789808a818b00342428bbb004744bc01140a383de26f407480a30005027600980708023171404e801103de13ea057d0bd0221028e07b80f9019d00ee06290cb03ba18e4046800d0c120a7c20380fb0075023e05180fd011e0bac09185410abe419a056c0511f4215aa01bcc0b014a00dc00980df0e5e046c1f8841b045e00ca052c0a5072902ae0098c0b01be01c2052c4ff0026302c2e480df0113005c38e40378026302c012835d06ea0e041b784f3015e00dc06f802d0112029400f808106220b8c0f381e5045e06940558c6b07da0f5402f40ab8456067a044c38101ce08940564067850e004c84a843921b6000421e8088806f004c60580370dd6154c057837509e60e0406f8067014a02aa057c2c9006e0dd40098c0b004a1bac17d8927035e02a665a806181b600b201bc375006e239c05484f301c602bc1ba8c0b0026047403080ab810202aa057c0a91816054c01b88e705420dd40718c0b0026098c09580af015502a6605801302a600dc473837507060d74012808d015203f406d87970d52011a07ec057005a240c02540a9981606441ba8013006e19ec1b783810152037c03e800d049e0fc41c390ef020e120a06fc025196902a60098c0b07060094082403798160dd41c1835d002600040c88025015200dc7d08116815302a4000834d08c20142054c4610ad5009600980a91f9604546058025085102a61ca811504aa16fc0fd872f044a02a42ec83ae815b176417940a98e5e03f408a82550b7e07ec0058b3101523d1c6058153015a037c2b98178815b302c39780fd02a6004c0058fcb015a131c3e5800101b60a3c091811f95220102022c0f50089026600686070c4e44ac0444095805a026404a403382360fc4038801f09e602040f38115194600cc214411b89fe046a08ec02d0e0a036a08dc0170e3d04660748018822716342f040038b56000a088c5af000504362d880028213125400141078392000a081c499000503fe24b800281f3177400140f78bbe000a07ac1cb000503ce0e1800281df16e400140ed8b6a000a074c51d000502c62a780b0816f31d405b40e780160a2a007c013001d039663885e080e301c400d856a80e31a8400b80e5000200347aa847b0c0e039c8378d130b92017c038814d0b6e24e2073c00d01ca039c2a4800300021a1c7aa848509e601f2073c0d90005015602a87dc80e300bc350801700fa0394000805900e20034073871701ca00044228f5520060b8c23d82870b5a2c7c3db9115064d039e03e8059001a039400080710d42005c4229003114a12ba072c01b0ad60376058800c81b70034677805e81b31e2400640d7996a01f2069c3f50081031e1508152811301f4147808880770e6c0df401b89ea43a4063837d0e5a19e42778e65221e006c177848e8037001401d801b03ea0c8465840c786fa1cb433c849b21d2140c2778693019e031c00d83fd091a09b437585570ab211dc36b847e818f1cb433c850321d21a4c27780cf06fa13d427f849b023614dc27484fd21be0c747d38586818b1d4c0c840c3837a094a060c1bd01e900060de8000816f06f408440b3837a0582058c1bd02bd02060de8080815f06f40b340ad837a14fa055c1bd0479029e0de81ec814706f45d0409f837a203a04cc1bd0791025e0de842e812706f43ff4071837a01c2043c1bd010d023e0de8132811b06f42ce408b837a29f2044c1bd135901f60de8a0080ef06f454b4075837a2a1a037c1bd12ad01ae0de897680d306f44c54063837a24ba02fc1bd13e501660de8a0e80af06f44dd4051837a2782027c1bd15dd01360de8a3c809706f44d04047837a29ba020c1bd149100fe0de894a805b06f44cd401f837a250200ec1bd12c500360de801d0006007c536800d12ce2622006c1bd003a000c006800b15da007c4468a6c803f06f400e8003001a01040058aed002606e400f803f1926012a00fc041001a0eb40de8041049a0074006800b1f02000c388812d003e00b40d28f13157e0a6404b80f8805b00b41f88041008e1c4412683eb03f607f41f686db0d9e0c6420a8843032a1552016c1bd00820034005801d1f021c8200fc1bd003a000c006804100162bb400f802d030e06941bb804a808f06f40068041003a000c0058aed02da00fc0be804a808306f400981b91312003465d803f0082171c5764041837a262400e80410006172c02381d90bd5010600981b9071601041d14047802632d40dc4041837a262400981b9001a047401f85c7037a004c0dc8989003a047408c812515da3e042f581bd0716000c44b8aed1f0208c411a858b0e3a0fdc5f185951776144426a810701e609841df40278c321c8200ec41f037a009c0a3800d0672007400680410b6a011c14b8202808f06f40138989002606e41438165007d) (ReplayFast.packedGroup 6 0xc2002c00f00220064020800b0a820dd40048005073e000400d804d03be064400f81530796093425c86eb0042156c03c83391996161402a40218bce172485885cb08f6046200fc001001e004400c80410036013421e800b0a82157c7ab401b801e004400c804106ea0864143816d10ee054a00cc00f010a34d4007801100320dd40eb801b0796093403c850f05ad006e006800100121a840a9890315220304010808a80330374004400f801e00dc44e835d007a1aa4004400f80760e7c00486a1001e006414381d3001a006c0a980fd011e02cc04680410246019a00dc019050e00241e5807905c20d7401e86a8803300ec00c400f818a003c00cc01902a621dc08f4019871635a4014400f818a0004147804b00121a840218d128013002400d8019001e00ec011801f00ae01045488287051e224c000401f8046009c004800f0246038a007c013001e007c013c0130012006c00a80a8803f0f2c21440198032003e013801f001e009401140278012006c00a400f8012003c07140238012006c00a801300be002400d80da803f0024007831702a5005e0318cef007d002605c8017009e007c00485cb0a16009c1c4807b0019002600f8015005e028c0018287002600242b5401f816a011c05c8023008e00bc00f80850169007e00f8001008e004c2b5809f1521007e0178047002615ac5d98a90802f005c0238013003e15aa017c077017200340178001200600cc009809e8067004c03b800d017200bc0009003050e021c2b58c5300630ce40a9402f801a00c401785a6806301446778015008d00b6632800c804b0a1c54880e7074d008e85980688043211435286a905da18843d784ae803f00943cb401d807e21b40204009814e1bda001c011000602f406583fd020e161c36d837500121c4401a80390836008410f849d021900260018107017a032c2c386db06ea0ff41f6800d05c60e6436c81c50192044423d802308361c3c197800901e22d840004003803a02fc1b582f707ae004419380a100420fec194817b0dfe033422a80190005007600b8013003a00b41ba8003806212d41cc86db002201143878717003e000c0878032808b1b6c194832f07620f9c04880030e2200ce408825d0835000e08882e9000500b61ba8021003a1b6c00880390066007c06780a1020600b4193401f80362c5400686d90d9e1b6c008801f00020114439832701c2106c517811108f60cfc3268190808b1b6c17183e7015d00e638b8711006a1fec05d80a10762204a019c01d0db619fc01a803101fe04441f38375065100c601a805b0cfe0e6c36d84b507de026c3db832d021200b61f38110803f1b6400f803910a212d200fc6d901e20e641cd86db00220dd42d38da507620f9c39c800908361c44088401d80260074008801b000e029c022401d801a00742bc80010c0e053200ec00d0022064400e80010cfa074c79d845b027e02ea00ec19100621a1200bc0ab002b00540528072802b005c27f8017002a001c01680330002007c024801d00ae0a3c65d89b30332054a024c075050e0a3c18b8052803f0e7c00f80d680671c1439687011126251427080b7018e0e0c1e582ae805b005400380170e0a017401a8cb5073e10a406185cb102e1c8200bc017000e00540498cb480330f2c01b40178032005c00640198032003200fc08b024e01ba00cc015000e0094061839f0852025c343906f0b9603a42e483cb00321c7c0c883f10dd61aa41ae8415045e22542f640198c1206d46c28fd5000211ec2848f4917fe17242e5839b00321c5c131401782b60e8c00ac013002a001c02c801f005a005c3418033009200046368677200201f2024c72d051a184416189ce806714940c84017800e0054854872d003e0e0c4e583cb083610a401b8049045e43240f04015802a007c01985490466054c117856b002e1c7c35483f100c900ce2b58015045e1cbc036811b07e21c6c876401580660052036d06f00190056003801f0a9201b400a815301b2274200ac549011217b42e480e90ad6156c52881910d121c7c3c886a907e2045c1ae83cb02f6005413180f5000501b676a854880a7004c04a4045996a01c2017c75305c60232003c56d000e00bc3e6881b01a2035430a805305ba04040c5402f800e15b428a807f194e0f64114802f194620ac07684ef022500be009807f07b214542b68ca70452001c37588810eba0004418802f09220404434872509fe01b423c84ef1c3210e429d809901ca01140e6407f8eba01fc0178013000e20c4451803702a60254056807d0a92007c040823303ce04540b78c00815b1d74077800080ff1d74017801300020644302856d0a2a03143f78115196a0034016805f0a4a3212003c02f0eba001c43788e7087200042b28191002603da003c56d000e1bac03f8457088901fe079856d0a2a001c24881431102329c43481411de60f6401788310216137c09b400781e615b401788310eba004c05684572206346c7968171181e1c5c07680d5050e003407580f900fa0204003848500fe362207cd02b01e502b6009875d005e00040798115015a064400080310f2103ce3ae802f0ada1f3441d80010872004c079819101ef1814313909d013d03ce2b6882b01da14546518ca707b208a426f811281df0a3c1d3813513650236046819081b700b41e980da81cf))) (q (ReplayFast.packedGroup 2 0x56c85f8002802f00343c48008801f0c1c00a800e8023002c0208005128e00fa007c00b000a0072005c005073e002c21487968017002c1c683d3001e015c069802c801f001400590b307a6005c006400b800a0f4c0128338800b003c0058011003215040208005054e006c24085e70b9200ac158401b8abe) (q (ReplayFast.packedGroup 1 0x6007800b0006012c0048041001a0dd405880010022217414382e3064e0f5c0418ad30099000e06f800500060db4436806a8007005c00a8009001a) (ReplayFast.packedGroup 0 0x1eba001c0098001000600540304003813a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36874 : (runProg 6 (evenMask 217) (s36874,get4 s36874 0) p36874).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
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
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2530 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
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
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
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
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4025 := (m.poolC true [11, 49] [2] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4037 := (m.poolC true [11, 55] [2] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4557 := (m.poolC true [41, 44] [2] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4657 := (m.poolC true [47, 52] [2] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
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
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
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
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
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
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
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
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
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
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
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
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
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
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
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
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h27 h28 h30 h46 h54 h58 h61 h63 h64 h69 h84 h91 h94 h96 h99 h100 h104 h107 h116 h117 h127
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u32 := (R u96 Z1606 96)
  have u36 := (R u100 Z1818 100)
  have u40 := (R u104 Z2030 104)
  have u43 := (R u107 Z2189 107)
  have u57 := Z2931
  have u121 := Z2932
  have u59 := (R u63 (R u57 (R u27 Z3031 27) 57) 63)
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
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s36874 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4103,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z704 u94 94),Z5371,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R u96 Z1637 96),(R Z6312 u28 28),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2503,Z7280,Z2503,Z2503⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4675,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u65 Z854 65),Z5732,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1876,Z6500,Z1876,Z1876⟩,⟨(R Z2821 u117 117),(R Z7733 u28 28),(R Z2821 u117 117),(R Z2821 u117 117)⟩⟩,⟨⟨(R u65 Z415 65),Z4883,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1073 u69 69) u117 117),Z5866,(R (R Z1073 u69 69) u117 117),(R (R Z1073 u69 69) u117 117)⟩,⟨(R u104 (R u100 Z2074 100) 104),(R Z6712 u116 116),(R u104 (R u100 Z2074 100) 104),(R u104 (R u100 Z2074 100) 104)⟩,(R Z3123 u116 116)⟩,⟨⟨Z574,(R Z5047 u117 117),Z574,Z574⟩,⟨(R u96 (R u84 Z1225 84) 96),Z6118,(R u96 (R u84 Z1225 84) 96),(R u96 (R u84 Z1225 84) 96)⟩,⟨Z2280,Z6988,Z2280,Z2280⟩,Z3472⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z4298 u117 117),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u71 Z742 71),(R Z5399 u117 117),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u1 Z1663 1),Z6358,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2576,(R (R Z7451 u28 28) u116 116),Z2576,Z2576⟩⟩,⟨⟨(R Z295 u69 69),Z4734,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z899,Z5765,Z899,Z899⟩,⟨(R (R Z1922 u69 69) u117 117),(R (R Z6542 u28 28) u99 99),(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,⟨Z2878,(R Z7829 u99 99),Z2878,Z2878⟩⟩,⟨⟨Z454,Z4926,Z454,Z454⟩,⟨Z1115,Z5986,Z1115,Z1115⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6760,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,(R (R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64) u191 191)⟩,⟨⟨Z597,Z5233,Z597,Z597⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z6168,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2330,Z7078,Z2330,Z2330⟩,Z3545⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4557,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z785,Z5544,Z785,Z785⟩,⟨(R Z1734 u36 36),(R Z6412 u28 28),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2626,(R Z7530 u28 28),Z2626,Z2626⟩⟩,⟨⟨(R u71 Z322 71),(R Z4780 u117 117),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z969 u91 91),Z5786,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u104 Z1962 104),Z6592,(R u104 Z1962 104),(R u104 Z1962 104)⟩,(R u121 Z2950 121)⟩,⟨⟨Z481,Z4950,Z481,Z481⟩,⟨(R u7 Z1146 7),Z6028,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2186,(R Z6840 u28 28),Z2186,Z2186⟩,Z3325⟩,⟨⟨Z632,Z5287,Z632,Z632⟩,⟨(R u96 (R u84 Z1431 84) 96),Z6210,(R u96 (R u84 Z1431 84) 96),(R u96 (R u84 Z1431 84) 96)⟩,⟨(R u126 Z2391 126),(R Z7136 u28 28),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3727⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4630,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u1 Z814 1),Z5574,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1757,(R Z6454 u28 28),Z1757,Z1757⟩,⟨(R (R Z2689 u20 20) u36 36),(R Z7643 u28 28),(R (R Z2689 u20 20) u36 36),(R (R Z2689 u20 20) u36 36)⟩⟩,⟨⟨(R u71 Z362 71),Z4823,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R u84 Z1022 84) u116 116),Z5840,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R u104 (R u71 Z2013 71) 104),(R (R Z6646 u99 99) u116 116),(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨(R u107 Z523 107),Z5018,(R u107 Z523 107),(R u107 Z523 107)⟩,⟨(R Z1205 u20 20),(R Z6064 u28 28),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2258,Z6892,Z2258,Z2258⟩,Z3385⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),Z5310,(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨Z1484,Z6260,Z1484,Z1484⟩,⟨(R Z2451 u127 127),(R Z7231 u99 99),(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z4010⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z4210,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u7 Z713 7),Z5377,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u96 Z1641 96),Z6320,(R u96 Z1641 96),(R u96 Z1641 96)⟩,⟨(R u57 Z2518 57),(R Z7377 u99 99),(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨Z267,Z4687,Z267,Z267⟩,⟨Z869,Z5738,Z869,Z869⟩,⟨Z1888,(R Z6508 u99 99),Z1888,Z1888⟩,⟨(R u63 Z2830 63),(R (R (R Z7752 u28 28) u99 99) u116 116),(R u63 Z2830 63),(R u63 Z2830 63)⟩⟩,⟨⟨(R u65 Z424 65),Z4887,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1077,Z5958,Z1077,Z1077⟩,⟨Z2083,(R Z6738 u28 28),Z2083,Z2083⟩,(R u126 Z3197 126)⟩,⟨⟨Z578,(R Z5052 u117 117),Z578,Z578⟩,⟨Z1235,Z6128,Z1235,Z1235⟩,⟨(R u100 Z2286 100),(R Z6995 u28 28),(R u100 Z2286 100),(R u100 Z2286 100)⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4390,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u71 Z749 71),(R Z5404 u117 117),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u1 Z1677 1),Z6370,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R (R (R Z2586 u54 54) u58 58) u178 178),(R Z7488 u116 116),(R (R (R Z2586 u54 54) u58 58) u178 178),(R (R (R Z2586 u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R u7 Z302 7),Z4745,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u84 Z904 84),(R Z5770 u117 117),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166),(R Z6554 u28 28),(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166)⟩,⟨(R (R (R (R Z2902 u40 40) u54 54) u64 64) u184 184),(R Z7851 u116 116),(R (R (R (R Z2902 u40 40) u54 54) u64 64) u184 184),(R (R (R (R Z2902 u40 40) u54 54) u64 64) u184 184)⟩⟩,⟨⟨Z460,Z4932,Z460,Z460⟩,⟨(R Z1124 u94 94),Z5994,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2140,(R Z6772 u99 99),Z2140,Z2140⟩,(R u126 (R u96 Z3303 96) 126)⟩,⟨⟨Z605,Z5263,Z605,Z605⟩,⟨Z1322,Z6180,Z1322,Z1322⟩,⟨Z2342,Z7089,Z2342,Z2342⟩,Z3550⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4562,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u96 Z794 96),Z5549,(R u96 Z794 96),(R u96 Z794 96)⟩,⟨(R u100 Z1740 100),(R Z6422 u99 99),(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨Z2652,Z7561,Z2652,Z2652⟩⟩,⟨⟨(R u71 Z330 71),Z4789,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u84 Z1001 84),Z5823,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1968,(R Z6602 u99 99),Z1968,Z1968⟩,(R u121 Z2954 121)⟩,⟨⟨Z485,(R Z4975 u117 117),Z485,Z485⟩,⟨(R u71 Z1161 71),Z6038,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u107 Z2221 107),(R Z6865 u99 99),(R u107 Z2221 107),(R u107 Z2221 107)⟩,Z3352⟩,⟨⟨Z641,Z5293,Z641,Z641⟩,⟨Z1436,(R Z6226 u116 116),Z1436,Z1436⟩,⟨Z2401,(R (R Z7156 u99 99) u116 116),Z2401,Z2401⟩,Z3773⟩⟩,⟨⟨⟨Z141,Z4642,Z141,Z141⟩,⟨(R u1 Z823 1),Z5579,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1788 u36 36),(R Z6466 u99 99),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2735,(R Z7651 u28 28),Z2735,Z2735⟩⟩,⟨⟨(R u71 Z366 71),Z4857,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1030,Z5845,Z1030,Z1030⟩,⟨(R u104 (R u100 Z2057 100) 104),Z6660,(R u104 (R u100 Z2057 100) 104),(R u104 (R u100 Z2057 100) 104)⟩,(R u121 (R u107 Z3047 107) 121)⟩,⟨⟨Z546,(R Z5032 u117 117),Z546,Z546⟩,⟨(R u84 Z1209 84),(R Z6074 u99 99),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R Z2268 u36 36),Z6897,(R Z2268 u36 36),(R Z2268 u36 36)⟩,Z3412⟩,⟨⟨Z679,Z5333,Z679,Z679⟩,⟨(R Z1495 u94 94),Z6272,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R (R (R Z2477 u46 46) u64 64) u176 176),(R Z7248 u28 28),(R (R (R Z2477 u46 46) u64 64) u176 176),(R (R (R Z2477 u46 46) u64 64) u176 176)⟩,Z4027⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4234,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u7 Z720 7),Z5390,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u96 Z1651 96),Z6340,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u121 Z2535 121),Z7407,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨Z285,Z4702,Z285,Z285⟩,⟨Z884,Z5744,Z884,Z884⟩,⟨Z1897,Z6522,Z1897,Z1897⟩,⟨Z2857,(R (R Z7768 u28 28) u116 116),Z2857,Z2857⟩⟩,⟨⟨(R u65 Z431 65),Z4892,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),Z5968,(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨(R u57 Z2100 57),Z6750,(R u57 Z2100 57),(R u57 Z2100 57)⟩,(R u126 Z3202 126)⟩,⟨⟨Z585,Z5201,Z585,Z585⟩,⟨(R u57 (R u27 Z1248 27) 57),Z6136,(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,⟨Z2313,(R Z7018 u99 99),Z2313,Z2313⟩,Z3503⟩⟩,⟨⟨⟨Z35,(R Z4407 u117 117),Z35,Z35⟩,⟨Z762,Z5409,Z762,Z762⟩,⟨(R u65 Z1695 65),Z6392,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2608 u116 116),(R Z7510 u116 116),(R Z2608 u116 116),(R Z2608 u116 116)⟩⟩,⟨⟨(R u7 Z306 7),Z4768,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z909,(R Z5775 u117 117),Z909,Z909⟩,⟨(R u104 Z1951 104),(R Z6568 u28 28),(R u104 Z1951 104),(R u104 Z1951 104)⟩,(R u104 Z2920 104)⟩,⟨⟨Z470,Z4938,Z470,Z470⟩,⟨Z1129,(R Z6004 u99 99),Z1129,Z1129⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),(R Z6796 u28 28),(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,Z3317⟩,⟨⟨Z618,Z5270,Z618,Z618⟩,⟨Z1338,Z6192,Z1338,Z1338⟩,⟨Z2347,Z7107,Z2347,Z2347⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4574 u117 117),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u96 Z798 96),(R Z5562 u117 117),(R u96 Z798 96),(R u96 Z798 96)⟩,⟨(R u100 Z1749 100),Z6436,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R (R Z2662 u99 99) u116 116),(R Z7591 u28 28),(R (R Z2662 u99 99) u116 116),(R (R Z2662 u99 99) u116 116)⟩⟩,⟨⟨Z334,Z4794,Z334,Z334⟩,⟨(R u84 Z1008 84),(R Z5828 u117 117),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u7 Z1990 7),(R Z6622 u116 116),(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u121 Z2958 121)⟩,⟨⟨Z489,Z5007,Z489,Z489⟩,⟨(R u71 Z1169 71),Z6046,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u107 (R Z2237 u99 99) 107),Z6884,(R u107 (R Z2237 u99 99) 107),(R u107 (R Z2237 u99 99) 107)⟩,Z3359⟩,⟨⟨(R Z649 u69 69),(R Z5299 u117 117),(R Z649 u69 69),(R Z649 u69 69)⟩,⟨(R u84 Z1440 84),Z6236,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R Z2423 u43 43),Z7184,(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z3823⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z4655,(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨(R u1 Z830 1),Z5709,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R u104 (R u100 Z1855 100) 104),Z6484,(R u104 (R u100 Z1855 100) 104),(R u104 (R u100 Z1855 100) 104)⟩,⟨(R (R (R Z2743 u54 54) u61 61) u181 181),(R Z7672 u99 99),(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R (R Z2743 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),Z4863,(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨Z1046,(R Z5853 u117 117),Z1046,Z1046⟩,⟨(R u104 Z2064 104),Z6672,(R u104 Z2064 104),(R u104 Z2064 104)⟩,(R (R (R (R (R Z3093 u28 28) u58 58) u59 59) u64 64) u188 188)⟩,⟨⟨Z551,Z5037,Z551,Z551⟩,⟨(R u84 Z1215 84),(R Z6094 u116 116),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u107 Z2272 107),(R Z6910 u99 99),(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3427⟩,⟨⟨Z689,Z5337,Z689,Z689⟩,⟨Z1553,(R Z6288 u116 116),Z1553,Z1553⟩,⟨Z2484,(R (R Z7255 u28 28) u116 116),Z2484,Z2484⟩,Z4037⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4286,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u71 Z733 71),Z5394,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u96 (R Z1655 u94 94) 96),Z6350,(R u96 (R Z1655 u94 94) 96),(R u96 (R Z1655 u94 94) 96)⟩,⟨(R u121 Z2548 121),(R Z7444 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨Z291,(R Z4714 u117 117),Z291,Z291⟩,⟨(R u84 Z892 84),Z5761,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1908,Z6530,Z1908,Z1908⟩,⟨(R Z2874 u117 117),(R Z7819 u99 99),(R Z2874 u117 117),(R Z2874 u117 117)⟩⟩,⟨⟨Z446,(R Z4898 u117 117),Z446,Z446⟩,⟨Z1105,Z5976,Z1105,Z1105⟩,⟨(R u121 Z2117 121),(R Z6754 u28 28),(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u126 (R Z3210 u94 94) 126)⟩,⟨⟨Z590,Z5205,Z590,Z590⟩,⟨(R u121 Z1279 121),Z6160,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),Z7038,(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,Z3519⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4526,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z780,Z5415,Z780,Z780⟩,⟨Z1712,Z6400,Z1712,Z1712⟩,⟨Z2613,(R Z7522 u28 28),Z2613,Z2613⟩⟩,⟨⟨(R u7 Z317 7),Z4776,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z940 u20 20),Z5780,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1956,(R Z6576 u99 99),Z1956,Z1956⟩,(R u57 Z2946 57)⟩,⟨⟨Z477,Z4946,Z477,Z477⟩,⟨(R u7 Z1139 7),Z6018,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2177,(R Z6808 u28 28),Z2177,Z2177⟩,Z3321⟩,⟨⟨Z625,Z5274,Z625,Z625⟩,⟨(R u27 Z1358 27),Z6202,(R u27 Z1358 27),(R u27 Z1358 27)⟩,⟨(R u126 Z2384 126),Z7122,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3651⟩⟩,⟨⟨⟨Z88,Z4582,Z88,Z88⟩,⟨(R u96 Z803 96),Z5569,(R u96 Z803 96),(R u96 Z803 96)⟩,⟨(R u100 Z1753 100),Z6446,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨Z2667,(R Z7621 u116 116),Z2667,Z2667⟩⟩,⟨⟨(R u7 Z339 7),Z4816,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R u84 Z1018 84) u116 116),(R Z5833 u117 117),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R u7 Z1996 7),(R Z6632 u99 99),(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u121 Z2962 121)⟩,⟨⟨Z493,Z5014,Z493,Z493⟩,⟨(R u71 Z1175 71),Z6056,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u107 (R Z2241 u99 99) 107),Z6888,(R u107 (R Z2241 u99 99) 107),(R u107 (R Z2241 u99 99) 107)⟩,Z3376⟩,⟨⟨Z653,Z5304,Z653,Z653⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),Z6250,(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨(R u107 Z2432 107),(R Z7208 u99 99),(R u107 Z2432 107),(R u107 Z2432 107)⟩,Z3974⟩⟩,⟨⟨⟨(R u100 (R u84 Z187 84) 100),Z4662,(R u100 (R u84 Z187 84) 100),(R u100 (R u84 Z187 84) 100)⟩,⟨(R u65 Z847 65),(R Z5713 u117 117),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R u100 (R Z1868 u99 99) 100) u116 116),Z6492,(R (R u100 (R Z1868 u99 99) 100) u116 116),(R (R u100 (R Z1868 u99 99) 100) u116 116)⟩,⟨(R u126 Z2813 126),(R Z7696 u28 28),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u1 Z396 1),Z4877,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1054,(R Z5858 u117 117),Z1054,Z1054⟩,⟨(R u104 Z2070 104),(R Z6702 u116 116),(R u104 Z2070 104),(R u104 Z2070 104)⟩,(R Z3118 u116 116)⟩,⟨⟨Z559,Z5042,Z559,Z559⟩,⟨(R u84 Z1221 84),Z6108,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u107 (R u100 Z2276 100) 107),(R Z6961 u28 28),(R u107 (R u100 Z2276 100) 107),(R u107 (R u100 Z2276 100) 107)⟩,Z3446⟩,⟨⟨(R Z699 u94 94),Z5367,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u63 (R u27 Z1572 27) 63),Z6300,(R u63 (R u27 Z1572 27) 63),(R u63 (R u27 Z1572 27) 63)⟩,⟨(R u104 Z2491 104),(R Z7272 u99 99),(R u104 Z2491 104),(R u104 Z2491 104)⟩,Z4054⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4114,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z705,Z5374,Z705,Z705⟩,⟨(R u96 Z1638 96),Z6314,(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2507,(R Z7292 u116 116),Z2507,Z2507⟩⟩,⟨⟨Z247,(R Z4678 u117 117),Z247,Z247⟩,⟨(R u65 Z856 65),Z5733,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1877,Z6502,Z1877,Z1877⟩,⟨Z2825,(R (R Z7734 u28 28) u99 99),Z2825,Z2825⟩⟩,⟨⟨(R u65 Z418 65),Z4884,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1074 u69 69) u117 117),(R Z5869 u117 117),(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,⟨(R u104 (R u100 Z2075 100) 104),Z6713,(R u104 (R u100 Z2075 100) 104),(R u104 (R u100 Z2075 100) 104)⟩,(R u126 (R u121 Z3156 121) 126)⟩,⟨⟨Z575,Z5048,Z575,Z575⟩,⟨(R u96 (R u84 Z1226 84) 96),Z6120,(R u96 (R u84 Z1226 84) 96),(R u96 (R u84 Z1226 84) 96)⟩,⟨Z2281,(R Z6990 u116 116),Z2281,Z2281⟩,Z3473⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4302,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u71 Z745 71),Z5400,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u1 Z1666 1),Z6360,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R (R Z2581 u54 54) u58 58) u178 178),(R Z7468 u99 99),(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R (R Z2581 u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R Z296 u69 69),Z4735,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u84 Z901 84),Z5766,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R (R Z1923 u69 69) u117 117),(R (R Z6544 u28 28) u99 99),(R (R Z1923 u69 69) u117 117),(R (R Z1923 u69 69) u117 117)⟩,⟨Z2885,(R Z7831 u99 99),Z2885,Z2885⟩⟩,⟨⟨Z456,Z4927,Z456,Z456⟩,⟨Z1118,Z5988,Z1118,Z1118⟩,⟨(R u121 Z2126 121),Z6763,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191)⟩,⟨⟨Z598,Z5258,Z598,Z598⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z6172,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2334,Z7083,Z2334,Z2334⟩,Z3546⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4558,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u96 Z787 96),Z5545,(R u96 Z787 96),(R u96 Z787 96)⟩,⟨(R Z1735 u36 36),Z6414,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2629,(R Z7546 u99 99),Z2629,Z2629⟩⟩,⟨⟨(R u71 Z327 71),Z4781,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u84 Z997 84),Z5818,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u104 Z1963 104),(R Z6594 u116 116),(R u104 Z1963 104),(R u104 Z1963 104)⟩,(R u121 Z2951 121)⟩,⟨⟨Z482,Z4971,Z482,Z482⟩,⟨(R u7 Z1148 7),Z6030,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2187,(R (R Z6841 u28 28) u99 99),Z2187,Z2187⟩,Z3326⟩,⟨⟨Z635,(R Z5288 u117 117),Z635,Z635⟩,⟨(R u96 Z1432 96),Z6212,(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨(R u126 Z2393 126),(R Z7150 u116 116),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3729⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4631,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u1 Z817 1),Z5575,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1758,(R Z6456 u28 28),Z1758,Z1758⟩,⟨(R (R Z2690 u20 20) u36 36),(R (R Z7645 u28 28) u99 99),(R (R Z2690 u20 20) u36 36),(R (R Z2690 u20 20) u36 36)⟩⟩,⟨⟨(R u71 Z363 71),Z4824,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1023,Z5841,Z1023,Z1023⟩,⟨(R u71 Z2018 71),(R (R Z6648 u99 99) u116 116),(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨(R u107 Z526 107),Z5019,(R u107 Z526 107),(R u107 Z526 107)⟩,⟨(R Z1206 u32 32),Z6068,(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨Z2261,Z6893,Z2261,Z2261⟩,Z3386⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),Z5329,(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨Z1485,Z6264,Z1485,Z1485⟩,⟨Z2454,Z7234,Z2454,Z2454⟩,Z4022⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4214,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u7 Z714 7),(R Z5378 u117 117),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u96 Z1642 96),(R Z6324 u99 99),(R u96 Z1642 96),(R u96 Z1642 96)⟩,⟨(R u57 Z2524 57),(R Z7379 u99 99),(R u57 Z2524 57),(R u57 Z2524 57)⟩⟩,⟨⟨Z268,(R Z4695 u117 117),Z268,Z268⟩,⟨Z873,Z5740,Z873,Z873⟩,⟨Z1893,Z6512,Z1893,Z1893⟩,⟨Z2831,(R (R Z7753 u28 28) u99 99),Z2831,Z2831⟩⟩,⟨⟨(R u65 Z427 65),Z4889,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1079,Z5960,Z1079,Z1079⟩,⟨(R u57 Z2089 57),Z6744,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u126 Z3198 126)⟩,⟨⟨Z581,Z5054,Z581,Z581⟩,⟨(R u57 (R u27 Z1239 27) 57),(R Z6130 u28 28),(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩,⟨Z2287,(R (R Z6999 u28 28) u116 116),Z2287,Z2287⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4403,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u71 Z751 71),Z5405,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u1 Z1678 1),(R Z6376 u99 99),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2592,(R Z7491 u28 28),Z2592,Z2592⟩⟩,⟨⟨(R u7 Z303 7),Z4746,(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R u84 Z905 84),Z5771,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166),(R Z6560 u28 28),(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166)⟩,⟨(R (R (R (R Z2904 u40 40) u54 54) u64 64) u184 184),(R Z7852 u116 116),(R (R (R (R Z2904 u40 40) u54 54) u64 64) u184 184),(R (R (R (R Z2904 u40 40) u54 54) u64 64) u184 184)⟩⟩,⟨⟨Z462,(R Z4933 u117 117),Z462,Z462⟩,⟨(R Z1126 u94 94),Z5996,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2145,Z6775,Z2145,Z2145⟩,(R u126 Z3304 126)⟩,⟨⟨Z606,Z5265,Z606,Z606⟩,⟨Z1328,Z6182,Z1328,Z1328⟩,⟨Z2344,(R Z7093 u116 116),Z2344,Z2344⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4563,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z795,Z5559,Z795,Z795⟩,⟨(R u100 Z1741 100),(R Z6424 u99 99),(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨Z2657,(R Z7588 u28 28),Z2657,Z2657⟩⟩,⟨⟨(R u71 Z331 71),Z4791,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u84 Z1002 84),(R Z5824 u117 117),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1969,Z6616,Z1969,Z1969⟩,(R u121 Z2955 121)⟩,⟨⟨Z486,Z4977,Z486,Z486⟩,⟨(R u71 Z1163 71),Z6040,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u107 Z2222 107),Z6870,(R u107 Z2222 107),(R u107 Z2222 107)⟩,Z3353⟩,⟨⟨Z644,(R Z5294 u117 117),Z644,Z644⟩,⟨(R u96 (R u84 Z1437 84) 96),(R Z6228 u116 116),(R u96 (R u84 Z1437 84) 96),(R u96 (R u84 Z1437 84) 96)⟩,⟨(R u63 Z2404 63),(R Z7172 u116 116),(R u63 Z2404 63),(R u63 Z2404 63)⟩,Z3794⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4643,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u1 Z825 1),(R Z5581 u117 117),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R (R Z1789 u36 36) u43 43),(R Z6468 u99 99),(R (R Z1789 u36 36) u43 43),(R (R Z1789 u36 36) u43 43)⟩,⟨Z2738,Z7659,Z2738,Z2738⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),Z4860,(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨Z1032,(R Z5847 u117 117),Z1032,Z1032⟩,⟨(R u104 Z2058 104),Z6664,(R u104 Z2058 104),(R u104 Z2058 104)⟩,(R u121 (R u107 Z3058 107) 121)⟩,⟨⟨Z547,Z5033,Z547,Z547⟩,⟨(R u96 Z1210 96),(R Z6076 u99 99),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R u107 Z2269 107),Z6898,(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3413⟩,⟨⟨Z680,Z5334,Z680,Z680⟩,⟨(R Z1496 u94 94),Z6280,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R (R (R (R Z2478 u40 40) u46 46) u64 64) u176 176),(R Z7249 u28 28),(R (R (R (R Z2478 u40 40) u46 46) u64 64) u176 176),(R (R (R (R Z2478 u40 40) u46 46) u64 64) u176 176)⟩,Z4030⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4246,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u7 Z722 7),Z5391,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u96 Z1652 96),(R Z6342 u116 116),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u121 Z2541 121),(R Z7413 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨Z287,Z4703,Z287,Z287⟩,⟨(R Z885 u20 20),Z5745,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1898,Z6524,Z1898,Z1898⟩,⟨Z2858,(R Z7776 u99 99),Z2858,Z2858⟩⟩,⟨⟨Z436,(R Z4894 u117 117),Z436,Z436⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),Z5970,(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨(R u57 Z2102 57),Z6751,(R u57 Z2102 57),(R u57 Z2102 57)⟩,(R u126 Z3204 126)⟩,⟨⟨Z586,Z5202,Z586,Z586⟩,⟨(R u121 Z1268 121),Z6138,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),(R Z7021 u99 99),(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,Z3505⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4414,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z771,Z5410,Z771,Z771⟩,⟨(R u65 Z1703 65),(R Z6394 u116 116),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2610 u116 116),Z7513,(R Z2610 u116 116),(R Z2610 u116 116)⟩⟩,⟨⟨(R u7 Z314 7),Z4770,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z910,Z5776,Z910,Z910⟩,⟨(R u104 Z1952 104),Z6570,(R u104 Z1952 104),(R u104 Z1952 104)⟩,(R u104 Z2924 104)⟩,⟨⟨Z472,Z4941,Z472,Z472⟩,⟨(R u7 Z1132 7),Z6008,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),Z6802,(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,Z3318⟩,⟨⟨Z620,Z5271,Z620,Z620⟩,⟨(R Z1339 u94 94),(R Z6196 u28 28),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u126 Z2377 126),(R Z7108 u28 28),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4578,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z799,Z5564,Z799,Z799⟩,⟨(R u100 Z1750 100),Z6440,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R (R Z2663 u99 99) u116 116),(R (R Z7595 u28 28) u116 116),(R (R Z2663 u99 99) u116 116),(R (R Z2663 u99 99) u116 116)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4795 u117 117),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u84 Z1010 84),Z5829,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u7 Z1992 7),(R Z6624 u116 116),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u121 Z2959 121)⟩,⟨⟨Z490,(R Z5008 u117 117),Z490,Z490⟩,⟨(R u71 Z1171 71),Z6048,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u107 Z2238 107),Z6885,(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3372⟩,⟨⟨(R Z650 u69 69),Z5300,(R Z650 u69 69),(R Z650 u69 69)⟩,⟨Z1447,Z6240,Z1447,Z1447⟩,⟨(R u107 Z2428 107),(R Z7192 u28 28),(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z3854⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),(R Z4657 u117 117),(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨(R u65 Z840 65),Z5710,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u104 (R u100 Z1857 100) 104),(R Z6486 u116 116),(R u104 (R u100 Z1857 100) 104),(R u104 (R u100 Z1857 100) 104)⟩,⟨(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R Z7690 u28 28) u99 99),(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z2744 u54 54) u61 61) u181 181)⟩⟩,⟨⟨Z387,(R Z4864 u117 117),Z387,Z387⟩,⟨Z1047,Z5854,Z1047,Z1047⟩,⟨(R u104 (R u100 Z2067 100) 104),(R Z6694 u116 116),(R u104 (R u100 Z2067 100) 104),(R u104 (R u100 Z2067 100) 104)⟩,(R (R (R (R (R Z3094 u28 28) u58 58) u59 59) u64 64) u188 188)⟩,⟨⟨Z553,(R Z5038 u117 117),Z553,Z553⟩,⟨(R u96 Z1217 96),Z6100,(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R u107 (R u100 Z2273 100) 107),Z6950,(R u107 (R u100 Z2273 100) 107),(R u107 (R u100 Z2273 100) 107)⟩,Z3441⟩,⟨⟨Z691,Z5338,Z691,Z691⟩,⟨(R u27 Z1564 27),Z6292,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u104 Z2485 104),(R Z7258 u99 99),(R u104 Z2485 104),(R u104 Z2485 104)⟩,Z4038⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4290,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u71 Z736 71),Z5395,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u96 (R Z1656 u94 94) 96),Z6352,(R u96 (R Z1656 u94 94) 96),(R u96 (R Z1656 u94 94) 96)⟩,⟨(R Z2556 u117 117),(R Z7445 u28 28),(R Z2556 u117 117),(R Z2556 u117 117)⟩⟩,⟨⟨Z292,(R Z4715 u117 117),Z292,Z292⟩,⟨(R u84 Z894 84),Z5762,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R Z1919 u69 69),Z6532,(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨(R (R Z2875 u117 117) u127 127),(R Z7820 u99 99),(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩⟩,⟨⟨Z450,(R Z4899 u117 117),Z450,Z450⟩,⟨Z1108,Z5978,Z1108,Z1108⟩,⟨(R u121 Z2119 121),Z6755,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u63 Z3231 63)⟩,⟨⟨Z591,Z5206,Z591,Z591⟩,⟨(R u121 Z1280 121),(R Z6162 u116 116),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2323,(R Z7043 u28 28),Z2323,Z2323⟩,Z3521⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4535,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z782 u32 32),(R Z5538 u117 117),(R Z782 u32 32),(R Z782 u32 32)⟩,⟨Z1717,Z6404,Z1717,Z1717⟩,⟨Z2619,(R (R Z7524 u28 28) u99 99),Z2619,Z2619⟩⟩,⟨⟨(R u71 Z319 71),Z4777,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u84 Z944 84),Z5781,(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1957,Z6580,Z1957,Z1957⟩,(R u57 Z2947 57)⟩,⟨⟨Z478,Z4947,Z478,Z478⟩,⟨(R u7 Z1141 7),Z6020,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2180,(R Z6819 u28 28),Z2180,Z2180⟩,Z3322⟩,⟨⟨Z628,Z5275,Z628,Z628⟩,⟨(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),Z6204,(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155)⟩,⟨(R u126 Z2386 126),(R (R Z7130 u28 28) u99 99),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3663⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4583,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u96 Z804 96),Z5570,(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R u100 Z1754 100),Z6448,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨Z2668,Z7622,Z2668,Z2668⟩⟩,⟨⟨(R u7 Z340 7),Z4818,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R u84 Z1019 84) u116 116),Z5835,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R u7 Z1997 7),(R Z6638 u99 99),(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u121 Z2963 121)⟩,⟨⟨(R u27 Z496 27),Z5015,(R u27 Z496 27),(R u27 Z496 27)⟩,⟨Z1177,Z6058,Z1177,Z1177⟩,⟨Z2242,Z6889,Z2242,Z2242⟩,Z3378⟩,⟨⟨Z654,Z5305,Z654,Z654⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),Z6252,(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨(R u107 Z2434 107),Z7211,(R u107 Z2434 107),(R u107 Z2434 107)⟩,Z3982⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4666,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u65 Z849 65),Z5714,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1871,(R Z6494 u28 28),Z1871,Z1871⟩,⟨(R u126 Z2815 126),(R Z7712 u99 99),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4879 u117 117),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1060,Z5860,Z1060,Z1060⟩,⟨(R u104 Z2071 104),(R Z6704 u116 116),(R u104 Z2071 104),(R u104 Z2071 104)⟩,(R Z3119 u116 116)⟩,⟨⟨Z561,(R Z5043 u117 117),Z561,Z561⟩,⟨(R u96 Z1222 96),Z6112,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R u107 (R u100 Z2277 100) 107),Z6978,(R u107 (R u100 Z2277 100) 107),(R u107 (R u100 Z2277 100) 107)⟩,Z3469⟩,⟨⟨(R Z701 u94 94),Z5368,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R u96 Z1581 96),Z6304,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R u104 Z2495 104),(R Z7274 u99 99),(R u104 Z2495 104),(R u104 Z2495 104)⟩,Z4058⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4115,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u7 Z707 7),Z5375,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u96 Z1639 96),Z6316,(R u96 Z1639 96),(R u96 Z1639 96)⟩,⟨(R u57 Z2509 57),(R Z7353 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨Z263,Z4682,Z263,Z263⟩,⟨Z859,(R Z5734 u117 117),Z859,Z859⟩,⟨Z1879,Z6504,Z1879,Z1879⟩,⟨Z2826,(R (R Z7739 u28 28) u116 116),Z2826,Z2826⟩⟩,⟨⟨(R u65 Z421 65),(R Z4885 u117 117),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1075 u69 69) u117 117),Z5954,(R (R Z1075 u69 69) u117 117),(R (R Z1075 u69 69) u117 117)⟩,⟨(R u104 Z2076 104),Z6731,(R u104 Z2076 104),(R u104 Z2076 104)⟩,(R u126 (R u121 Z3157 121) 126)⟩,⟨⟨Z576,Z5049,Z576,Z576⟩,⟨(R u84 Z1227 84),Z6124,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u100 Z2283 100),(R Z6992 u28 28),(R u100 Z2283 100),(R u100 Z2283 100)⟩,Z3488⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4306,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u71 Z746 71),Z5401,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u1 Z1668 1),(R Z6364 u28 28),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R Z7472 u99 99) u116 116),(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R (R Z2582 u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R Z297 u69 69),Z4740,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u84 Z902 84),Z5768,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1924,(R Z6546 u28 28),Z1924,Z1924⟩,⟨(R (R (R (R Z2899 u40 40) u54 54) u64 64) u184 184),(R (R Z7832 u99 99) u116 116),(R (R (R (R Z2899 u40 40) u54 54) u64 64) u184 184),(R (R (R (R Z2899 u40 40) u54 54) u64 64) u184 184)⟩⟩,⟨⟨Z457,Z4930,Z457,Z457⟩,⟨Z1121,(R Z5990 u28 28),Z1121,Z1121⟩,⟨(R u121 Z2128 121),(R Z6769 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u126 Z3301 126)⟩,⟨⟨Z599,Z5261,Z599,Z599⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z6174,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨Z2336,Z7084,Z2336,Z2336⟩,Z3547⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4559,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z788,(R Z5547 u117 117),Z788,Z788⟩,⟨(R Z1736 u36 36),Z6416,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2632,(R Z7548 u99 99),Z2632,Z2632⟩⟩,⟨⟨(R u71 Z328 71),Z4782,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u84 Z998 84),(R Z5819 u117 117),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u104 Z1965 104),(R Z6596 u116 116),(R u104 Z1965 104),(R u104 Z1965 104)⟩,(R u121 Z2952 121)⟩,⟨⟨Z483,Z4972,Z483,Z483⟩,⟨(R u7 Z1149 7),Z6032,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2188,(R Z6844 u28 28),Z2188,Z2188⟩,Z3328⟩,⟨⟨Z637,Z5289,Z637,Z637⟩,⟨(R u84 Z1434 84),Z6220,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R u126 Z2394 126),Z7151,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3754⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4634 u117 117),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u1 Z819 1),(R Z5577 u117 117),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1763,Z6460,Z1763,Z1763⟩,⟨(R (R Z2692 u20 20) u36 36),(R Z7648 u28 28),(R (R Z2692 u20 20) u36 36),(R (R Z2692 u20 20) u36 36)⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),Z4853,(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨Z1025,(R Z5843 u117 117),Z1025,Z1025⟩,⟨(R u71 Z2019 71),(R Z6650 u99 99),(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨(R u107 Z532 107),Z5030,(R u107 Z532 107),(R u107 Z532 107)⟩,⟨(R (R Z1207 u20 20) u32 32),Z6070,(R (R Z1207 u20 20) u32 32),(R (R Z1207 u20 20) u32 32)⟩,⟨(R (R Z2263 u36 36) u43 43),(R Z6894 u99 99),(R (R Z2263 u36 36) u43 43),(R (R Z2263 u36 36) u43 43)⟩,Z3388⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),Z5330,(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨Z1487,(R Z6268 u99 99),Z1487,Z1487⟩,⟨Z2461,(R Z7241 u99 99),Z2461,Z2461⟩,Z4025⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4221,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u7 Z716 7),Z5379,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u96 Z1649 96),Z6328,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u57 Z2525 57),(R Z7382 u99 99),(R u57 Z2525 57),(R u57 Z2525 57)⟩⟩,⟨⟨Z269,Z4698,Z269,Z269⟩,⟨Z881,Z5741,Z881,Z881⟩,⟨Z1894,Z6518,Z1894,Z1894⟩,⟨(R u63 Z2836 63),(R (R Z7757 u28 28) u116 116),(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4890 u117 117),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1082,Z5962,Z1082,Z1082⟩,⟨(R u57 Z2091 57),Z6748,(R u57 Z2091 57),(R u57 Z2091 57)⟩,(R u126 Z3200 126)⟩,⟨⟨Z582,Z5197,Z582,Z582⟩,⟨(R u57 Z1242 57),(R Z6132 u28 28),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2295,(R Z7000 u28 28),Z2295,Z2295⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4405 u117 117),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z754,Z5406,Z754,Z754⟩,⟨(R u65 Z1692 65),Z6380,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2605,Z7497,Z2605,Z2605⟩⟩,⟨⟨(R u7 Z304 7),Z4748,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u84 Z906 84),Z5772,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R Z6562 u28 28) u116 116),(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,(R u104 Z2912 104)⟩,⟨⟨Z467,Z4934,Z467,Z467⟩,⟨(R Z1127 u94 94),Z5998,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2151,(R Z6783 u28 28),Z2151,Z2151⟩,(R u126 (R u96 Z3305 96) 126)⟩,⟨⟨Z609,Z5266,Z609,Z609⟩,⟨(R Z1336 u94 94),Z6184,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2345,(R Z7097 u28 28),Z2345,Z2345⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4566,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u96 Z796 96),Z5560,(R u96 Z796 96),(R u96 Z796 96)⟩,⟨Z1744,Z6428,Z1744,Z1744⟩,⟨(R (R Z2660 u99 99) u116 116),(R Z7589 u28 28),(R (R Z2660 u99 99) u116 116),(R (R Z2660 u99 99) u116 116)⟩⟩,⟨⟨(R u71 Z332 71),Z4792,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u84 Z1004 84),Z5825,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1975,Z6618,Z1975,Z1975⟩,(R u121 Z2956 121)⟩,⟨⟨Z487,Z5005,Z487,Z487⟩,⟨(R u71 Z1165 71),Z6042,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u107 Z2225 107),(R Z6879 u116 116),(R u107 Z2225 107),(R u107 Z2225 107)⟩,Z3355⟩,⟨⟨(R Z646 u69 69),Z5295,(R Z646 u69 69),(R Z646 u69 69)⟩,⟨(R u96 (R u84 Z1438 84) 96),Z6232,(R u96 (R u84 Z1438 84) 96),(R u96 (R u84 Z1438 84) 96)⟩,⟨(R u63 Z2409 63),(R Z7178 u28 28),(R u63 Z2409 63),(R u63 Z2409 63)⟩,Z3799⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4650,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R u1 Z827 1),(R Z5582 u117 117),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R (R Z1790 u36 36) u43 43),Z6472,(R (R Z1790 u36 36) u43 43),(R (R Z1790 u36 36) u43 43)⟩,⟨(R (R (R Z2740 u54 54) u61 61) u181 181),(R Z7667 u99 99),(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z2740 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u71 Z368 71),Z4861,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1038,(R Z5848 u117 117),Z1038,Z1038⟩,⟨(R u104 (R u100 Z2061 100) 104),(R Z6666 u116 116),(R u104 (R u100 Z2061 100) 104),(R u104 (R u100 Z2061 100) 104)⟩,Z3071⟩,⟨⟨Z548,Z5034,Z548,Z548⟩,⟨Z1212,Z6080,Z1212,Z1212⟩,⟨(R u107 (R u100 Z2270 100) 107),(R Z6899 u116 116),(R u107 (R u100 Z2270 100) 107),(R u107 (R u100 Z2270 100) 107)⟩,Z3422⟩,⟨⟨Z682,Z5335,Z682,Z682⟩,⟨(R Z1497 u94 94),Z6284,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R (R (R (R Z2480 u40 40) u46 46) u64 64) u176 176),(R (R Z7250 u28 28) u99 99),(R (R (R (R Z2480 u40 40) u46 46) u64 64) u176 176),(R (R (R (R Z2480 u40 40) u46 46) u64 64) u176 176)⟩,Z4031⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4247,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u7 Z723 7),Z5392,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u96 (R Z1653 u94 94) 96),(R Z6344 u116 116),(R u96 (R Z1653 u94 94) 96),(R u96 (R Z1653 u94 94) 96)⟩,⟨(R u121 Z2542 121),(R Z7421 u116 116),(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨Z288,(R Z4710 u117 117),Z288,Z288⟩,⟨(R Z887 u20 20),(R Z5748 u117 117),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1899,(R Z6526 u116 116),Z1899,Z1899⟩,⟨(R (R Z2872 u117 117) u127 127),(R Z7797 u99 99),(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩⟩,⟨⟨Z440,Z4895,Z440,Z440⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),Z5972,(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z6752,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,(R u126 Z3205 126)⟩,⟨⟨Z588,Z5203,Z588,Z588⟩,⟨(R u121 Z1270 121),(R Z6142 u99 99),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),Z7026,(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,Z3506⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4415,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z773,(R Z5412 u117 117),Z773,Z773⟩,⟨(R u65 Z1704 65),(R Z6396 u116 116),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2611,Z7518,Z2611,Z2611⟩⟩,⟨⟨(R u7 Z315 7),Z4773,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z915,Z5777,Z915,Z915⟩,⟨(R u104 Z1953 104),Z6572,(R u104 Z1953 104),(R u104 Z1953 104)⟩,(R Z2926 u116 116)⟩,⟨⟨Z473,Z4942,Z473,Z473⟩,⟨(R u7 Z1135 7),Z6014,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),Z6806,(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,Z3319⟩,⟨⟨Z621,Z5272,Z621,Z621⟩,⟨(R Z1340 u94 94),Z6198,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R u126 Z2380 126),Z7112,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3647⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4579,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u96 Z800 96),Z5566,(R u96 Z800 96),(R u96 Z800 96)⟩,⟨(R u100 Z1751 100),(R Z6442 u116 116),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R (R Z2664 u99 99) u116 116),(R Z7596 u28 28),(R (R Z2664 u99 99) u116 116),(R (R Z2664 u99 99) u116 116)⟩⟩,⟨⟨(R u7 Z336 7),Z4796,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u84 Z1013 84),Z5830,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u7 Z1993 7),Z6628,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u121 Z2960 121)⟩,⟨⟨Z491,Z5009,Z491,Z491⟩,⟨(R u71 Z1172 71),Z6052,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u107 (R Z2239 u99 99) 107),Z6886,(R u107 (R Z2239 u99 99) 107),(R u107 (R Z2239 u99 99) 107)⟩,Z3373⟩,⟨⟨(R Z651 u69 69),Z5301,(R Z651 u69 69),(R Z651 u69 69)⟩,⟨Z1461,Z6244,Z1461,Z1461⟩,⟨Z2429,Z7198,Z2429,Z2429⟩,Z3866⟩⟩,⟨⟨⟨(R u100 (R u84 Z183 84) 100),(R Z4658 u117 117),(R u100 (R u84 Z183 84) 100),(R u100 (R u84 Z183 84) 100)⟩,⟨(R u65 Z843 65),Z5711,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u100 Z1859 100),(R Z6488 u116 116),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u126 Z2809 126),(R Z7693 u28 28),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u1 Z389 1),Z4865,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1049,Z5855,Z1049,Z1049⟩,⟨(R u104 (R u100 Z2068 100) 104),(R Z6696 u116 116),(R u104 (R u100 Z2068 100) 104),(R u104 (R u100 Z2068 100) 104)⟩,(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188)⟩,⟨⟨Z555,Z5039,Z555,Z555⟩,⟨(R u96 (R u84 Z1219 84) 96),Z6102,(R u96 (R u84 Z1219 84) 96),(R u96 (R u84 Z1219 84) 96)⟩,⟨(R u107 Z2274 107),Z6955,(R u107 Z2274 107),(R u107 Z2274 107)⟩,Z3443⟩,⟨⟨Z693,Z5363,Z693,Z693⟩,⟨(R u63 (R u27 Z1566 27) 63),Z6296,(R u63 (R u27 Z1566 27) 63),(R u63 (R u27 Z1566 27) 63)⟩,⟨Z2487,Z7261,Z2487,Z2487⟩,Z4041⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4294,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u71 Z739 71),Z5397,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u96 (R Z1658 u94 94) 96),Z6354,(R u96 (R Z1658 u94 94) 96),(R u96 (R Z1658 u94 94) 96)⟩,⟨Z2560,(R (R Z7446 u28 28) u99 99),Z2560,Z2560⟩⟩,⟨⟨Z293,Z4722,Z293,Z293⟩,⟨Z895,Z5763,Z895,Z895⟩,⟨(R (R Z1920 u69 69) u117 117),(R Z6536 u28 28),(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,⟨(R Z2876 u127 127),(R (R Z7821 u99 99) u116 116),(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨Z452,Z4901,Z452,Z452⟩,⟨Z1109,Z5980,Z1109,Z1109⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z6757 u99 99),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,(R (R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64) u191 191)⟩,⟨⟨Z594,Z5227,Z594,Z594⟩,⟨(R Z1282 u91 91),(R Z6164 u116 116),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2325,Z7049,Z2325,Z2325⟩,Z3522⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4546,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z783 u32 32),Z5540,(R Z783 u32 32),(R Z783 u32 32)⟩,⟨Z1729,Z6406,Z1729,Z1729⟩,⟨Z2620,(R Z7527 u28 28),Z2620,Z2620⟩⟩,⟨⟨(R u71 Z320 71),Z4778,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u84 Z947 84),(R Z5783 u117 117),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1960,Z6588,Z1960,Z1960⟩,(R (R (R (R (R u57 Z2948 57) u58 58) u59 59) u61 61) u185 185)⟩,⟨⟨Z479,(R Z4948 u117 117),Z479,Z479⟩,⟨(R u7 Z1143 7),(R Z6022 u116 116),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2183,Z6835,Z2183,Z2183⟩,Z3323⟩,⟨⟨Z629,Z5285,Z629,Z629⟩,⟨(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155),(R Z6206 u99 99),(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155),(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155)⟩,⟨(R u126 Z2388 126),(R Z7133 u28 28),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3666⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4622,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z806,Z5572,Z806,Z806⟩,⟨Z1755,Z6450,Z1755,Z1755⟩,⟨Z2671,Z7639,Z2671,Z2671⟩⟩,⟨⟨(R u7 Z342 7),Z4819,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R u84 Z1020 84) u116 116),Z5838,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R u104 (R u71 Z2007 71) 104),(R Z6640 u99 99),(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,(R u121 Z2964 121)⟩,⟨⟨(R u27 Z499 27),Z5016,(R u27 Z499 27),(R u27 Z499 27)⟩,⟨Z1182,Z6060,Z1182,Z1182⟩,⟨Z2254,Z6890,Z2254,Z2254⟩,Z3382⟩,⟨⟨Z657,(R Z5307 u117 117),Z657,Z657⟩,⟨(R (R (R Z1471 u30 30) u61 61) u157 157),(R Z6254 u28 28),(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z1471 u30 30) u61 61) u157 157)⟩,⟨(R u107 Z2438 107),(R Z7217 u28 28),(R u107 Z2438 107),(R u107 Z2438 107)⟩,Z3986⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4667,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u65 Z851 65),Z5715,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1873,(R Z6496 u28 28),Z1873,Z1873⟩,⟨(R u126 Z2816 126),(R Z7714 u99 99),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u1 Z404 1),Z4880,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R Z1070 u69 69),(R Z5863 u117 117),(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨(R u104 Z2072 104),Z6708,(R u104 Z2072 104),(R u104 Z2072 104)⟩,Z3120⟩,⟨⟨Z564,Z5044,Z564,Z564⟩,⟨(R u96 Z1223 96),Z6114,(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨(R u107 Z2278 107),(R Z6980 u116 116),(R u107 Z2278 107),(R u107 Z2278 107)⟩,Z3470⟩,⟨⟨(R Z702 u94 94),(R Z5369 u117 117),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u96 Z1582 96),Z6306,(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨(R u104 Z2497 104),(R Z7275 u99 99),(R u104 Z2497 104),(R u104 Z2497 104)⟩,Z4082⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4197,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u7 Z710 7),Z5376,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u96 Z1640 96),Z6318,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R u57 Z2512 57),(R Z7358 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨Z265,Z4686,Z265,Z265⟩,⟨Z864,Z5736,Z864,Z864⟩,⟨Z1885,(R Z6506 u99 99),Z1885,Z1885⟩,⟨(R u63 Z2827 63),(R (R Z7748 u28 28) u99 99),(R u63 Z2827 63),(R u63 Z2827 63)⟩⟩,⟨⟨(R u65 Z422 65),Z4886,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1076,Z5956,Z1076,Z1076⟩,⟨(R u104 Z2080 104),Z6733,(R u104 Z2080 104),(R u104 Z2080 104)⟩,(R u126 Z3195 126)⟩,⟨⟨Z577,(R Z5051 u117 117),Z577,Z577⟩,⟨(R u96 Z1228 96),Z6126,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R u100 Z2285 100),(R (R Z6994 u28 28) u99 99),(R u100 Z2285 100),(R u100 Z2285 100)⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4307,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u71 Z748 71),Z5403,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u1 Z1672 1),Z6368,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),(R Z7473 u99 99),(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R Z298 u69 69),Z4744,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u84 Z903 84),Z5769,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1931,(R Z6548 u28 28),Z1931,Z1931⟩,⟨(R (R (R Z2900 u54 54) u64 64) u184 184),(R Z7842 u116 116),(R (R (R Z2900 u54 54) u64 64) u184 184),(R (R (R Z2900 u54 54) u64 64) u184 184)⟩⟩,⟨⟨Z459,Z4931,Z459,Z459⟩,⟨(R Z1123 u94 94),(R Z5992 u28 28),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2136,Z6770,Z2136,Z2136⟩,(R u126 Z3302 126)⟩,⟨⟨Z603,Z5262,Z603,Z603⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z6176,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2339,(R Z7085 u28 28),Z2339,Z2339⟩,Z3548⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4561,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u96 Z790 96),Z5548,(R u96 Z790 96),(R u96 Z790 96)⟩,⟨(R u100 Z1739 100),Z6420,(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨(R (R Z2634 u59 59) u179 179),(R Z7551 u99 99),(R (R Z2634 u59 59) u179 179),(R (R Z2634 u59 59) u179 179)⟩⟩,⟨⟨(R u71 Z329 71),Z4788,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u84 Z999 84),Z5821,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u104 Z1966 104),Z6600,(R u104 Z1966 104),(R u104 Z1966 104)⟩,(R u121 Z2953 121)⟩,⟨⟨Z484,Z4973,Z484,Z484⟩,⟨(R u71 Z1158 71),Z6036,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u107 Z2219 107),(R (R Z6846 u28 28) u116 116),(R u107 Z2219 107),(R u107 Z2219 107)⟩,Z3351⟩,⟨⟨Z638,Z5290,Z638,Z638⟩,⟨(R u84 Z1435 84),Z6224,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2396,(R Z7152 u99 99),Z2396,Z2396⟩,Z3756⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4641,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u1 Z821 1),Z5578,(R u1 Z821 1),(R u1 Z821 1)⟩,⟨(R (R Z1787 u36 36) u43 43),Z6464,(R (R Z1787 u36 36) u43 43),(R (R Z1787 u36 36) u43 43)⟩,⟨Z2731,(R (R Z7650 u28 28) u116 116),Z2731,Z2731⟩⟩,⟨⟨(R u71 Z365 71),Z4856,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1027,Z5844,Z1027,Z1027⟩,⟨(R u71 Z2023 71),(R Z6652 u99 99),(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u121 Z3046 121)⟩,⟨⟨(R Z540 u91 91),Z5031,(R Z540 u91 91),(R Z540 u91 91)⟩,⟨(R (R Z1208 u20 20) u32 32),Z6072,(R (R Z1208 u20 20) u32 32),(R (R Z1208 u20 20) u32 32)⟩,⟨(R (R Z2264 u36 36) u43 43),Z6895,(R (R Z2264 u36 36) u43 43),(R (R Z2264 u36 36) u43 43)⟩,Z3390⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),Z5332,(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨Z1490,Z6270,Z1490,Z1490⟩,⟨(R (R (R (R Z2475 u40 40) u46 46) u64 64) u176 176),Z7244,(R (R (R (R Z2475 u40 40) u46 46) u64 64) u176 176),(R (R (R (R Z2475 u40 40) u46 46) u64 64) u176 176)⟩,Z4026⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4226,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u7 Z719 7),Z5380,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u96 Z1650 96),Z6336,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨Z2530,(R Z7401 u28 28),Z2530,Z2530⟩⟩,⟨⟨Z270,Z4699,Z270,Z270⟩,⟨Z882,(R Z5743 u117 117),Z882,Z882⟩,⟨Z1895,Z6520,Z1895,Z1895⟩,⟨(R u63 Z2839 63),(R Z7765 u28 28),(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨(R u65 Z430 65),Z4891,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1088,Z5964,Z1088,Z1088⟩,⟨(R u57 Z2093 57),Z6749,(R u57 Z2093 57),(R u57 Z2093 57)⟩,(R u126 Z3201 126)⟩,⟨⟨Z584,Z5198,Z584,Z584⟩,⟨(R u57 Z1245 57),Z6134,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2310,(R Z7016 u99 99),Z2310,Z2310⟩,Z3501⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4406 u117 117),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z758,(R Z5408 u117 117),Z758,Z758⟩,⟨(R u65 Z1694 65),Z6388,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2607 u116 116),Z7508,(R Z2607 u116 116),(R Z2607 u116 116)⟩⟩,⟨⟨(R u7 Z305 7),Z4749,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z907,Z5774,Z907,Z907⟩,⟨(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166),(R Z6566 u28 28),(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166)⟩,(R u104 Z2914 104)⟩,⟨⟨Z469,Z4935,Z469,Z469⟩,⟨(R Z1128 u94 94),(R Z6002 u99 99),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),Z6789,(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,(R u126 (R u96 Z3306 96) 126)⟩,⟨⟨Z615,Z5269,Z615,Z615⟩,⟨(R Z1337 u94 94),Z6188,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2346,(R Z7105 u116 116),Z2346,Z2346⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4571,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z797,Z5561,Z797,Z797⟩,⟨Z1746,Z6434,Z1746,Z1746⟩,⟨(R Z2661 u116 116),(R (R Z7590 u28 28) u99 99),(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4793,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨(R u84 Z1007 84),Z5826,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1977,Z6620,Z1977,Z1977⟩,(R u121 Z2957 121)⟩,⟨⟨Z488,Z5006,Z488,Z488⟩,⟨(R u71 Z1167 71),Z6044,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u107 (R Z2236 u99 99) 107),(R Z6883 u116 116),(R u107 (R Z2236 u99 99) 107),(R u107 (R Z2236 u99 99) 107)⟩,Z3357⟩,⟨⟨(R Z647 u69 69),Z5296,(R Z647 u69 69),(R Z647 u69 69)⟩,⟨(R u96 Z1439 96),Z6234,(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R u63 Z2415 63),Z7179,(R u63 Z2415 63),(R u63 Z2415 63)⟩,Z3800⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z4654,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R u1 Z828 1),Z5584,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R Z1791 u43 43),Z6480,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R (R (R Z2741 u54 54) u61 61) u181 181),(R Z7669 u99 99),(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R (R Z2741 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),Z4862,(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨Z1044,Z5850,Z1044,Z1044⟩,⟨(R u104 (R u100 Z2062 100) 104),(R Z6668 u116 116),(R u104 (R u100 Z2062 100) 104),(R u104 (R u100 Z2062 100) 104)⟩,(R (R (R (R Z3092 u58 58) u59 59) u64 64) u188 188)⟩,⟨⟨Z550,Z5036,Z550,Z550⟩,⟨(R u96 (R u84 Z1213 84) 96),Z6092,(R u96 (R u84 Z1213 84) 96),(R u96 (R u84 Z1213 84) 96)⟩,⟨(R u107 Z2271 107),Z6900,(R u107 Z2271 107),(R u107 Z2271 107)⟩,Z3425⟩,⟨⟨Z683,(R Z5336 u117 117),Z683,Z683⟩,⟨(R Z1498 u94 94),(R Z6286 u116 116),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R u104 Z2482 104),(R Z7253 u28 28),(R u104 Z2482 104),(R u104 Z2482 104)⟩,(R Z4034 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4274,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u7 Z725 7),(R Z5393 u117 117),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u96 (R Z1654 u94 94) 96),Z6348,(R u96 (R Z1654 u94 94) 96),(R u96 (R Z1654 u94 94) 96)⟩,⟨(R u121 Z2547 121),(R Z7424 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨Z290,(R Z4713 u117 117),Z290,Z290⟩,⟨(R u84 Z891 84),Z5750,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1902,(R Z6528 u116 116),Z1902,Z1902⟩,⟨(R (R Z2873 u117 117) u127 127),(R Z7817 u116 116),(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩⟩,⟨⟨Z443,Z4896,Z443,Z443⟩,⟨Z1103,Z5974,Z1103,Z1103⟩,⟨(R u121 Z2115 121),Z6753,(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u126 Z3207 126)⟩,⟨⟨Z589,(R Z5204 u117 117),Z589,Z589⟩,⟨(R u121 Z1271 121),Z6148,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R (R Z2319 u46 46) u61 61) u173 173),Z7033,(R (R (R Z2319 u46 46) u61 61) u173 173),(R (R (R Z2319 u46 46) u61 61) u173 173)⟩,Z3517⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4514,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z779 u32 32),(R Z5413 u117 117),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨(R Z1706 u99 99),Z6398,(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨(R Z2612 u116 116),(R Z7520 u116 116),(R Z2612 u116 116),(R Z2612 u116 116)⟩⟩,⟨⟨(R u7 Z316 7),Z4774,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z917,(R Z5779 u117 117),Z917,Z917⟩,⟨(R u104 Z1954 104),(R Z6574 u99 99),(R u104 Z1954 104),(R u104 Z1954 104)⟩,(R u57 Z2945 57)⟩,⟨⟨Z476,Z4945,Z476,Z476⟩,⟨(R u7 Z1137 7),Z6016,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2171,Z6807,Z2171,Z2171⟩,Z3320⟩,⟨⟨Z623,(R Z5273 u117 117),Z623,Z623⟩,⟨(R u27 Z1352 27),Z6200,(R u27 Z1352 27),(R u27 Z1352 27)⟩,⟨(R u126 Z2382 126),(R Z7118 u28 28),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4581,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u96 Z801 96),(R Z5568 u117 117),(R u96 Z801 96),(R u96 Z801 96)⟩,⟨(R u100 Z1752 100),(R Z6444 u116 116),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R Z2665 u99 99),(R Z7612 u99 99),(R Z2665 u99 99),(R Z2665 u99 99)⟩⟩,⟨⟨(R u7 Z337 7),Z4797,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u84 Z1017 84),(R Z5832 u117 117),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u7 Z1995 7),(R Z6630 u99 99),(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u121 Z2961 121)⟩,⟨⟨Z492,Z5010,Z492,Z492⟩,⟨(R u71 Z1174 71),Z6054,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u107 (R Z2240 u99 99) 107),Z6887,(R u107 (R Z2240 u99 99) 107),(R u107 (R Z2240 u99 99) 107)⟩,Z3375⟩,⟨⟨Z652,(R Z5303 u117 117),Z652,Z652⟩,⟨Z1464,Z6248,Z1464,Z1464⟩,⟨Z2431,(R Z7205 u28 28),Z2431,Z2431⟩,Z3868⟩⟩,⟨⟨⟨(R u100 (R u84 Z186 84) 100),(R Z4659 u117 117),(R u100 (R u84 Z186 84) 100),(R u100 (R u84 Z186 84) 100)⟩,⟨(R u65 Z845 65),Z5712,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u104 (R u100 Z1862 100) 104),Z6490,(R u104 (R u100 Z1862 100) 104),(R u104 (R u100 Z1862 100) 104)⟩,⟨(R u126 Z2812 126),(R (R Z7695 u28 28) u116 116),(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u1 Z392 1),Z4866,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1051,(R Z5857 u117 117),Z1051,Z1051⟩,⟨(R u104 (R u100 Z2069 100) 104),Z6698,(R u104 (R u100 Z2069 100) 104),(R u104 (R u100 Z2069 100) 104)⟩,Z3103⟩,⟨⟨Z557,Z5040,Z557,Z557⟩,⟨(R u84 Z1220 84),Z6104,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u107 Z2275 107),(R Z6957 u116 116),(R u107 Z2275 107),(R u107 Z2275 107)⟩,Z3445⟩,⟨⟨Z696,Z5366,Z696,Z696⟩,⟨(R u63 (R u27 Z1571 27) 63),Z6298,(R u63 (R u27 Z1571 27) 63),(R u63 (R u27 Z1571 27) 63)⟩,⟨(R u104 Z2489 104),(R Z7263 u116 116),(R u104 Z2489 104),(R u104 Z2489 104)⟩,Z4042⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4295,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u71 Z740 71),Z5398,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1659,Z6356,Z1659,Z1659⟩,⟨Z2564,(R Z7449 u28 28),Z2564,Z2564⟩⟩,⟨⟨(R Z294 u69 69),Z4723,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z897,(R Z5764 u117 117),Z897,Z897⟩,⟨(R (R Z1921 u69 69) u117 117),(R Z6538 u28 28),(R (R Z1921 u69 69) u117 117),(R (R Z1921 u69 69) u117 117)⟩,⟨(R (R Z2877 u117 117) u127 127),(R Z7822 u99 99),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨Z453,Z4921,Z453,Z453⟩,⟨Z1114,Z5984,Z1114,Z1114⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6758,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,(R (R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64) u191 191)⟩,⟨⟨Z596,(R Z5231 u117 117),Z596,Z596⟩,⟨Z1288,Z6166,Z1288,Z1288⟩,⟨Z2326,(R Z7072 u28 28),Z2326,Z2326⟩,Z3524⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4547,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z784 u32 32),Z5543,(R Z784 u32 32),(R Z784 u32 32)⟩,⟨Z1730,Z6408,Z1730,Z1730⟩,⟨Z2623,(R (R Z7529 u28 28) u116 116),Z2623,Z2623⟩⟩,⟨⟨(R u71 Z321 71),Z4779,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u84 Z950 84),(R Z5784 u117 117),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u104 Z1961 104),Z6590,(R u104 Z1961 104),(R u104 Z1961 104)⟩,(R u121 Z2949 121)⟩,⟨⟨Z480,Z4949,Z480,Z480⟩,⟨(R u7 Z1145 7),(R Z6024 u116 116),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2185,(R Z6839 u28 28),Z2185,Z2185⟩,Z3324⟩,⟨⟨Z631,Z5286,Z631,Z631⟩,⟨(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),(R Z6208 u99 99),(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155)⟩,⟨(R u126 Z2390 126),(R (R Z7135 u28 28) u116 116),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3725⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4623,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z811,(R Z5573 u117 117),Z811,Z811⟩,⟨Z1756,Z6452,Z1756,Z1756⟩,⟨Z2677,(R Z7641 u116 116),Z2677,Z2677⟩⟩,⟨⟨(R u71 Z361 71),(R Z4822 u117 117),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R u84 Z1021 84) u116 116),(R Z5839 u117 117),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R u104 (R u71 Z2012 71) 104),(R Z6644 u99 99),(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨(R Z515 u43 43),(R Z5017 u117 117),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R (R Z1203 u20 20) u32 32),(R Z6062 u28 28),(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,⟨Z2255,(R Z6891 u28 28),Z2255,Z2255⟩,Z3384⟩,⟨⟨Z663,(R Z5308 u117 117),Z663,Z663⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),(R Z6256 u28 28),(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨(R u107 Z2440 107),Z7218,(R u107 Z2440 107),(R u107 Z2440 107)⟩,Z4006⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4674,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u65 Z853 65),Z5730,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1874,Z6498,Z1874,Z1874⟩,⟨(R u126 Z2818 126),(R Z7717 u99 99),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u1 Z405 1),Z4881,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R (R Z1072 u69 69) u117 117),(R Z5864 u117 117),(R (R Z1072 u69 69) u117 117),(R (R Z1072 u69 69) u117 117)⟩,⟨(R u104 (R u100 Z2073 100) 104),(R Z6710 u116 116),(R u104 (R u100 Z2073 100) 104),(R u104 (R u100 Z2073 100) 104)⟩,(R Z3121 u116 116)⟩,⟨⟨Z573,Z5045,Z573,Z573⟩,⟨Z1224,Z6116,Z1224,Z1224⟩,⟨(R u100 Z2279 100),Z6983,(R u100 Z2279 100),(R u100 Z2279 100)⟩,Z3471⟩,⟨⟨(R Z703 u94 94),Z5370,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R (R Z1605 u91 91) u127 127),Z6308,(R (R Z1605 u91 91) u127 127),(R (R Z1605 u91 91) u127 127)⟩,⟨(R u104 Z2500 104),(R Z7277 u99 99),(R u104 Z2500 104),(R u104 Z2500 104)⟩,Z4094⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36874 ok36874)
