import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s32798 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 116557561364520) (lf 90117) (lf 90117)) (node (lf 12013887651) (lf 918828887084367916) (lf 12013887651) (lf 12013887651)) (node (lf 58829040083011) (lf 1130525561656688652) (lf 58829040083011) (lf 58829040083011)) (node (lf 2056437) (lf 891787498379329544) (lf 2056437) (lf 2056437))) (node (node (lf 79791760605869319544422404) (lf 136348502523968) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 59926672416781) (lf 8486484158687564480566) (lf 59926672416781) (lf 59926672416781)) (node (lf 14698586323) (lf 138001461280830) (lf 14698586323) (lf 14698586323)) (node (lf 3260675) (lf 747678907372978196) (lf 3260675) (lf 3260675))) (node (node (lf 792721505079361672) (lf 900803493190123544) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 65425170161703) (lf 1117009263874179136) (lf 65425170161703) (lf 65425170161703)) (node (lf 9224371956933029609626) (lf 16443179088) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3309873) (lf 130854233047150) (lf 3309873) (lf 3309873))) (node (node (lf 101715631349909) (lf 1035927976698888232) (lf 101715631349909) (lf 101715631349909)) (node (lf 15235326147) (lf 9150612001129799385178) (lf 15235326147) (lf 15235326147)) (node (lf 131407143526567) (lf 7453160220494521352200) (lf 131407143526567) (lf 131407143526567)) (lf 3359079))) (node (node (node (lf 1138823) (lf 100064886734902) (lf 1138823) (lf 1138823)) (node (lf 1368103) (lf 918828889097732140) (lf 1368103) (lf 1368103)) (node (lf 1679437) (lf 134700107169812) (lf 1679437) (lf 1679437)) (node (lf 2007269) (lf 7231790286609372577804) (lf 2007269) (lf 2007269))) (node (node (lf 1663115) (lf 981901276328181844) (lf 1663115) (lf 1663115)) (node (lf 846771849111306380) (lf 981894675969933370) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 14832803989) (lf 1103489671851704356) (lf 14832803989) (lf 14832803989)) (node (lf 3195149) (lf 891794097059708948) (lf 3195149) (lf 3195149))) (node (node (lf 7748434236364146507923) (lf 83569997774872) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9076653869361651826838) (lf 8486421118188385828936) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15101321435) (lf 1130525565414785092) (lf 15101321435) (lf 15101321435)) (node (lf 3309887) (lf 1071946878650482724) (lf 3309887) (lf 3309887))) (node (node (lf 120407194820755) (lf 126450682822696) (lf 120407194820755) (lf 120407194820755)) (node (lf 125907840311491) (lf 134700912934920) (lf 125907840311491) (lf 125907840311491)) (node (lf 66527500754985) (lf 855771899257929736) (lf 66527500754985) (lf 66527500754985)) (lf 3391859))) (node (node (node (lf 1409392645) (lf 9328656442) (lf 1409392645) (lf 1409392645)) (node (lf 57727112241189) (lf 918834384642457654) (lf 57727112241189) (lf 57727112241189)) (node (lf 112713499443340) (lf 137998776270870) (lf 112713499443340) (lf 112713499443340)) (node (lf 206716307161192) (lf 828753600296828940) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 647185) (lf 1117015862219309152) (lf 647185) (lf 647185)) (node (lf 16040468655) (lf 116555346772026) (lf 16040468655) (lf 16040468655)) (node (lf 1843413) (lf 1130507971215212582) (lf 1843413) (lf 1843413)) (node (lf 3424537) (lf 792721505682587674) (lf 3424537) (lf 3424537))) (node (node (lf 116558434312324) (lf 8412670144302153367576) (lf 116558434312324) (lf 116558434312324)) (node (lf 1548460) (lf 9150611991234194735176) (lf 1548460) (lf 1548460)) (node (lf 1859683) (lf 138003608223824) (lf 1859683) (lf 1859683)) (node (lf 3342663) (lf 101166479114282) (lf 3342663) (lf 3342663))) (node (node (lf 6375858207) (lf 981901273039798312) (lf 6375858207) (lf 6375858207)) (node (lf 8412670172896167501956) (lf 1103492968507588616) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 13355938164705535475786) (lf 828753600028393480) (lf 13355938164705535475786) (lf 13355938164705535475786)) (lf 3506557))) (node (node (node (lf 73735) (lf 7114014731) (lf 73735) (lf 73735)) (node (lf 90067113590792198824411146) (lf 7527172402059630149686) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14966972619) (lf 1130512368456482842) (lf 14966972619) (lf 14966972619)) (node (lf 1810621) (lf 738678309751390228) (lf 1810621) (lf 1810621))) (node (node (lf 1695903) (lf 1026904284635398168) (lf 1695903) (lf 1695903)) (node (lf 1466419) (lf 981894675969933376) (lf 1466419) (lf 1466419)) (node (lf 15101141145) (lf 138000118448170) (lf 15101141145) (lf 15101141145)) (node (lf 3162407) (lf 747687708834709540) (lf 3162407) (lf 3162407))) (node (node (lf 1253401) (lf 94561892663336) (lf 1253401) (lf 1253401)) (node (lf 105015575691422) (lf 8486484175180238897236) (lf 105015575691422) (lf 105015575691422)) (node (lf 13134568226422340206628) (lf 5682263782215928414216) (lf 13134568226422340206628) (lf 13134568226422340206628)) (node (lf 3359067) (lf 122058139566174) (lf 3359067) (lf 3359067))) (node (node (lf 123156108132496) (lf 1117019159478976552) (lf 123156108132496) (lf 123156108132496)) (node (lf 57729796874311) (lf 1103472078054785036) (lf 57729796874311) (lf 57729796874311)) (node (lf 16040911023) (lf 855785093397463048) (lf 16040911023) (lf 16040911023)) (lf 1026904287253135384)))) (node (node (node (node (lf 155659) (lf 126452897726504) (lf 155659) (lf 155659)) (node (lf 3020234789) (lf 94565114052652) (lf 3020234789) (lf 3020234789)) (node (lf 99739700883462732043010058) (lf 1130534357749841932) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2056439) (lf 8191264170624869285896) (lf 2056439) (lf 2056439))) (node (node (lf 7379382255801213173892) (lf 981894675969933319) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 97318390292645) (lf 1116992771199942710) (lf 97318390292645) (lf 97318390292645)) (node (lf 1728707) (lf 134703731703882) (lf 1728707) (lf 1728707)) (node (lf 3416479) (lf 792714905257377812) (lf 3416479) (lf 3416479))) (node (node (lf 1812127763) (lf 1008889885857628184) (lf 1812127763) (lf 1812127763)) (node (lf 101717107957911) (lf 119853881704512) (lf 101717107957911) (lf 101717107957911)) (node (lf 14832853205) (lf 138004682702958) (lf 14832853205) (lf 14832853205)) (node (lf 3473717) (lf 108862389223494) (lf 3473717) (lf 3473717))) (node (node (lf 12416393365) (lf 109955995090984) (lf 12416393365) (lf 12416393365)) (node (lf 15235375299) (lf 9150612004428334268512) (lf 15235375299) (lf 15235375299)) (node (lf 131407143297191) (lf 6051225685288554807304) (lf 131407143297191) (lf 131407143297191)) (lf 3342697))) (node (node (node (lf 1204363) (lf 900819990092513334) (lf 1204363) (lf 1204363)) (node (lf 88859811120682653817520134) (lf 9150539918246993887276) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 42336231399437) (lf 137999447932950) (lf 42336231399437) (lf 42336231399437)) (node (lf 8121147495) (lf 8191020978444014092300) (lf 8121147495) (lf 8121147495))) (node (node (lf 5167489029) (lf 116557293109332) (lf 5167489029) (lf 5167489029)) (node (lf 3288719399) (lf 109958276907066) (lf 3288719399) (lf 3288719399)) (node (lf 1728711) (lf 1130514568150859812) (lf 1728711) (lf 1728711)) (node (lf 3211535) (lf 7010456384819777716246) (lf 3211535) (lf 3211535))) (node (node (lf 204821) (lf 8043681219631762702360) (lf 204821) (lf 204821)) (node (lf 16644513974) (lf 8412670170690432434248) (lf 16644513974) (lf 16644513974)) (node (lf 14967070927) (lf 1130514570432561222) (lf 14967070927) (lf 14967070927)) (node (lf 3440961) (lf 882806693175001126) (lf 3440961) (lf 3440961))) (node (node (lf 981871590588432522) (lf 954873077803057192) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 112713432342661) (lf 1103473177297993736) (lf 112713432342661) (lf 112713432342661)) (node (lf 57731139051561) (lf 999887087334047752) (lf 57731139051561) (lf 57731139051561)) (lf 3424633))) (node (node (node (lf 4630814725) (lf 116553870163975) (lf 4630814725) (lf 4630814725)) (node (lf 26940786647049) (lf 1026920777309962294) (lf 26940786647049) (lf 26940786647049)) (node (lf 1695823) (lf 137999447965722) (lf 1695823) (lf 1695823)) (node (lf 17249018041) (lf 882806691430170636) (lf 17249018041) (lf 17249018041))) (node (node (lf 1187979) (lf 1117019159478976523) (lf 1187979) (lf 1187979)) (node (lf 12819226791) (lf 1035947767908483130) (lf 12819226791) (lf 12819226791)) (node (lf 1843401) (lf 137999850012710) (lf 1843401) (lf 1843401)) (node (lf 3244315) (lf 909815095994433562) (lf 3244315) (lf 3244315))) (node (node (lf 84022336846697872777953286) (lf 8412697165899917639704) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 4362592311) (lf 8412670172889455689804) (lf 4362592311) (lf 4362592311)) (node (lf 15504023779) (lf 138003608305758) (lf 15504023779) (lf 15504023779)) (node (lf 3293515) (lf 104465953521726) (lf 3293515) (lf 3293515))) (node (node (lf 14966595743) (lf 116555346772008) (lf 14966595743) (lf 14966595743)) (node (lf 12027736546106405347334) (lf 1103503963624030216) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 7315742821) (lf 747672311913824264) (lf 7315742821) (lf 7315742821)) (lf 3408255))) (node (node (node (lf 1122439) (lf 136348770959418) (lf 1122439) (lf 1122439)) (node (lf 783720904639398026) (lf 8486403093894271664182) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 16040845519) (lf 137999044902938) (lf 16040845519) (lf 16040845519)) (node (lf 7986733119) (lf 101165808386068) (lf 7986733119) (lf 7986733119))) (node (node (lf 1140957193) (lf 774702703086764056) (lf 1140957193) (lf 1140957193)) (node (lf 417811) (lf 109958276907072) (lf 417811) (lf 417811)) (node (lf 1794139) (lf 1130534359763107882) (lf 1794139) (lf 1794139)) (node (lf 3309863) (lf 101166211137574) (lf 3309863) (lf 3309863))) (node (node (lf 153933305774088) (lf 954857684640038952) (lf 153933305774088) (lf 153933305774088)) (node (lf 21475369008) (lf 8486511196778003169364) (lf 21475369008) (lf 21475369008)) (node (lf 134155788370116) (lf 6493920521460625080328) (lf 134155788370116) (lf 134155788370116)) (node (lf 3539291) (lf 107759119499332) (lf 3539291) (lf 3539291))) (node (node (lf 2617548835) (lf 7527091331768779194412) (lf 2617548835) (lf 2617548835)) (node (lf 44535120437257) (lf 1130496974353940492) (lf 44535120437257) (lf 44535120437257)) (node (lf 17181819056) (lf 101164197412872) (lf 17181819056) (lf 17181819056)) (lf 83572212711448)))) (node (node (node (node (lf 548883) (lf 136348770959400) (lf 548883) (lf 548883)) (node (lf 6778298373) (lf 8412616112101741101100) (lf 6778298373) (lf 6778298373)) (node (lf 113813212455107) (lf 1103472078591655956) (lf 113813212455107) (lf 113813212455107)) (node (lf 2056419) (lf 5682263784414951669772) (lf 2056419) (lf 2056419))) (node (node (lf 1138699) (lf 1035937872303685643) (lf 1138699) (lf 1138699)) (node (lf 95119232770189) (lf 119852807749690) (lf 95119232770189) (lf 95119232770189)) (node (lf 1744981) (lf 134705073881182) (lf 1744981) (lf 1744981)) (node (lf 3383707) (lf 999900282278887444) (lf 3383707) (lf 3383707))) (node (node (lf 10403094675) (lf 1116976278525132824) (lf 10403094675) (lf 10403094675)) (node (lf 135802102669479) (lf 1035953265466703936) (lf 135802102669479) (lf 135802102669479)) (node (lf 14832804045) (lf 138001460625470) (lf 14832804045) (lf 14832804045)) (node (lf 3408183) (lf 828753601907441700) (lf 3408183) (lf 3408183))) (node (node (lf 12416393353) (lf 123151745237032) (lf 12416393353) (lf 12416393353)) (node (lf 55530505183301) (lf 1103458883646619656) (lf 55530505183301) (lf 55530505183301)) (node (lf 1071983720075411622) (lf 7305604282303086018568) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3539307))) (node (node (node (lf 1597587) (lf 918834388870463542) (lf 1597587) (lf 1597587)) (node (lf 127005875364007) (lf 1008900881645305900) (lf 127005875364007) (lf 127005875364007)) (node (lf 59928551661581) (lf 1130500273559961622) (lf 59928551661581) (lf 59928551661581)) (node (lf 7986798647) (lf 747685508469276684) (lf 7986798647) (lf 7986798647))) (node (node (lf 112711552868493) (lf 1008926169741606923) (lf 112711552868493) (lf 112711552868493)) (node (lf 4228243499) (lf 1008918473160097850) (lf 4228243499) (lf 4228243499)) (node (lf 1826967) (lf 1130525563267301412) (lf 1826967) (lf 1826967)) (node (lf 3326223) (lf 6493992586751244533782) (lf 3326223) (lf 3326223))) (node (node (lf 696341) (lf 9150485864056349065240) (lf 696341) (lf 696341)) (node (lf 16644513944) (lf 8265123239698251857992) (lf 16644513944) (lf 16644513944)) (node (lf 193520556818512) (lf 134703462809670) (lf 193520556818512) (lf 193520556818512)) (node (lf 3359043) (lf 999900283486847014) (lf 3359043) (lf 3359043))) (node (node (lf 156132396138508) (lf 109958276907048) (lf 156132396138508) (lf 156132396138508)) (node (lf 117111747289221) (lf 1130500272620437512) (lf 117111747289221) (lf 117111747289221)) (node (lf 13282196222757367775272) (lf 7010501413119470108680) (lf 13282196222757367775272) (lf 13282196222757367775272)) (lf 3539321))) (node (node (node (lf 13221568645) (lf 119852807700491) (lf 13221568645) (lf 13221568645)) (node (lf 10920688686960707141640) (lf 900819985864589366) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 7449747535) (lf 1130496975293464602) (lf 7449747535) (lf 7449747535)) (node (lf 2105595) (lf 101164465848332) (lf 2105595) (lf 2105595))) (node (node (lf 1695889) (lf 819738698689347608) (lf 1695889) (lf 1695889)) (node (lf 35737416622121) (lf 1035951066443415610) (lf 35737416622121) (lf 35737416622121)) (node (lf 1646745) (lf 1130500274902138922) (lf 1646745) (lf 1646745)) (node (lf 3391773) (lf 8191120065332397817882) (lf 3391773) (lf 3391773))) (node (node (lf 87421443301523) (lf 8412724187497681911832) (lf 87421443301523) (lf 87421443301523)) (node (lf 4228341807) (lf 9150566957436944203852) (lf 4228341807) (lf 4228341807)) (node (lf 15504007331) (lf 5682227753418909384712) (lf 15504007331) (lf 15504007331)) (node (lf 3211601) (lf 107764488208452) (lf 3211601) (lf 3211601))) (node (node (lf 12819095703) (lf 1117012562409111592) (lf 12819095703) (lf 12819095703)) (node (lf 15503794375) (lf 1130534357481406472) (lf 15503794375) (lf 15503794375)) (node (lf 7315693613) (lf 7231889363602151653384) (lf 7315693613) (lf 7315693613)) (lf 83572212170776))) (node (node (node (lf 1122313) (lf 116557561364544) (lf 1122313) (lf 1122313)) (node (lf 1417261) (lf 8043699250522946633782) (lf 1417261) (lf 1417261)) (node (lf 101553310987325458780586000) (lf 134701315784742) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 210014640521278) (lf 909815095591780372) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 5435957257) (lf 819738698957897752) (lf 5435957257) (lf 5435957257)) (node (lf 100067571941522) (lf 1008918473160097856) (lf 100067571941522) (lf 100067571941522)) (node (lf 50033349713947) (lf 138000521101360) (lf 50033349713947) (lf 50033349713947)) (node (lf 3195179) (lf 96767761514544) (lf 3195179) (lf 3195179))) (node (node (lf 10268893333) (lf 1116987273641295912) (lf 10268893333) (lf 10268893333)) (node (lf 5033746499) (lf 1026937270387376212) (lf 5033746499) (lf 5033746499)) (node (lf 1892455) (lf 7305577260705321746440) (lf 1892455) (lf 1892455)) (node (lf 3408225) (lf 1071967769371410506) (lf 3408225) (lf 3408225))) (node (node (lf 6644129827) (lf 9150404810258172526636) (lf 6644129827) (lf 6644129827)) (node (lf 110514274869385) (lf 1103489670241091596) (lf 110514274869385) (lf 110514274869385)) (node (lf 974947) (lf 855758701360300040) (lf 974947) (lf 974947)) (lf 100059182333963)))) (node (node (node (node (lf 1138821) (lf 94567328989228) (lf 1138821) (lf 1138821)) (node (lf 94569074278532) (lf 8043699245025388494892) (lf 94569074278532) (lf 94569074278532)) (node (lf 927853687049044106) (lf 1103489670777962516) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 1859763) (lf 6272559594774731063308) (lf 1859763) (lf 1859763))) (node (node (lf 614411) (lf 1117002668079775816) (lf 614411) (lf 614411)) (node (lf 103915460010125) (lf 7114063930) (lf 103915460010125) (lf 103915460010125)) (node (lf 186922681532436) (lf 138004682506350) (lf 186922681532436) (lf 186922681532436)) (node (lf 3260681) (lf 7305793440084505690132) (lf 3260681) (lf 3260681))) (node (node (lf 12013723795) (lf 981868287690801176) (lf 12013723795) (lf 12013723795)) (node (lf 7010591510958326464662) (lf 1117019159478976576) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6510338127) (lf 1130534361105285182) (lf 6510338127) (lf 6510338127)) (node (lf 3391803) (lf 7010555471708161441828) (lf 3391803) (lf 3391803))) (node (node (lf 6107160603) (lf 109955995140136) (lf 6107160603) (lf 6107160603)) (node (lf 97926681079912863791333380) (lf 1103464381204840456) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 66527500755045) (lf 738678308946083848) (lf 66527500755045) (lf 66527500755045)) (lf 3309935))) (node (node (node (lf 872488965) (lf 1035927979182309430) (lf 872488965) (lf 872488965)) (node (lf 1035927981531652230) (lf 1035922479409578028) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 12249124497688531337228) (lf 1103490770423824406) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 2023655) (lf 855771899526365196) (lf 2023655) (lf 2023655))) (node (node (lf 7527046280383705464964) (lf 119853881704459) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 7449600047) (lf 981901273039798330) (lf 7449600047) (lf 7449600047)) (node (lf 14967005383) (lf 1130534359360454692) (lf 14967005383) (lf 14967005383)) (node (lf 3277079) (lf 8191210135125922136086) (lf 3277079) (lf 3277079))) (node (node (lf 954846693886673028) (lf 918817893981454360) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1414164371814629418) (lf 8486511190180933402696) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 15101321437) (lf 138002265931850) (lf 15101321437) (lf 15101321437)) (node (lf 3211591) (lf 909818391173873702) (lf 3211591) (lf 3211591))) (node (node (lf 4228112411) (lf 1026932871938015272) (lf 4228112411) (lf 4228112411)) (node (lf 7822338331541218279556) (lf 1103489669972656136) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 59930564976683) (lf 738665112659066888) (lf 59930564976683) (lf 59930564976683)) (lf 3391869))) (node (node (node (lf 11074183301) (lf 125353654517818) (lf 11074183301) (lf 11074183301)) (node (lf 58826892337187) (lf 1026920777310011446) (lf 58826892337187) (lf 58826892337187)) (node (lf 6375989319) (lf 1130507970409906202) (lf 6375989319) (lf 6375989319)) (node (lf 2105565) (lf 7010456383720266088468) (lf 2105565) (lf 2105565))) (node (node (lf 1302663) (lf 918817891967893528) (lf 1302663) (lf 1302663)) (node (lf 11215908654132681310224) (lf 1117018059967332410) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 15101239449) (lf 1130511270018580522) (lf 15101239449) (lf 15101239449)) (node (lf 3522845) (lf 101165405372442) (lf 3522845) (lf 3522845))) (node (node (lf 12282175639) (lf 9150611964845915668504) (lf 12282175639) (lf 12282175639)) (node (lf 105015575691422) (lf 1035940071595622476) (lf 105015575691422) (lf 105015575691422)) (node (lf 59930430971941) (lf 7010393326728413020168) (lf 59930430971941) (lf 59930430971941)) (node (lf 3391829) (lf 1071965575314260038) (lf 3391829) (lf 3391829))) (node (node (lf 123705863954585) (lf 1035953265466703912) (lf 123705863954585) (lf 123705863954585)) (node (lf 1646665) (lf 1130485979237498892) (lf 1646665) (lf 1646665)) (node (lf 7449960551) (lf 8191120055436793167880) (lf 7449960551) (lf 7449960551)) (lf 918817896196046872))) (node (node (node (lf 40134926082057) (lf 126452897726528) (lf 40134926082057) (lf 40134926082057)) (node (lf 24741897609229) (lf 8265096208204882935862) (lf 24741897609229) (lf 24741897609229)) (node (lf 12396644407632368042000) (lf 138000521756720) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 3187075) (lf 1071944682177413140) (lf 3187075) (lf 3187075))) (node (node (lf 11879456909) (lf 8412535036313332006936) (lf 11879456909) (lf 11879456909)) (node (lf 20669825044) (lf 1008922871206674496) (lf 20669825044) (lf 20669825044)) (node (lf 1558295504352788506) (lf 138001461477438) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3457325) (lf 111063023747146) (lf 3457325) (lf 3457325))) (node (node (lf 101715094462601) (lf 918834384642424872) (lf 101715094462601) (lf 101715094462601)) (node (lf 97322144410151951708749891) (lf 1117009263874359380) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 61029808136231) (lf 666607518621007880) (lf 61029808136231) (lf 61029808136231)) (lf 3539297)) (node (node (lf 15235063971) (lf 981879282807029804) (lf 15235063971) (lf 15235063971)) (node (lf 1663051) (lf 1130514566540247052) (lf 1663051) (lf 1663051)) (node (lf 811059) (lf 7453367386077380771848) (lf 811059) (lf 811059)) (lf 9328656424))))) (node (node (node (node (node (lf 155653) (lf 119856096297000) (lf 155653) (lf 155653)) (node (lf 15235113123) (lf 954857684640202796) (lf 15235113123) (lf 15235113123)) (node (lf 58829979623499) (lf 134699570495500) (lf 58829979623499) (lf 58829979623499)) (node (lf 2007267) (lf 8191246156226359771144) (lf 2007267) (lf 2007267))) (node (node (lf 79791760605869320014209030) (lf 136348770959424) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 59926403915789) (lf 8412724203990356328502) (lf 59926403915789) (lf 59926403915789)) (node (lf 14295916739) (lf 134703329050692) (lf 14295916739) (lf 14295916739)) (node (lf 3293443) (lf 747678908983590932) (lf 3293443) (lf 3293443))) (node (node (lf 1204243) (lf 918817891968040984) (lf 1204243) (lf 1204243)) (node (lf 11437512784544503578662) (lf 1008926169741606976) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 9224362949183415074970) (lf 16845832272) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3375413) (lf 909831589071503422) (lf 3375413) (lf 3375413))) (node (node (lf 10805780629) (lf 100062672109608) (lf 10805780629) (lf 10805780629)) (node (lf 13624729795) (lf 1117012562409242714) (lf 13624729795) (lf 13624729795)) (node (lf 127008828350631) (lf 675614716265152520) (lf 127008828350631) (lf 127008828350631)) (lf 3408231))) (node (node (node (lf 1204359) (lf 100064618348598) (lf 1204359) (lf 1204359)) (node (lf 56628540153895) (lf 9150503889449974857772) (lf 56628540153895) (lf 56628540153895)) (node (lf 44535388921925) (lf 137998642053140) (lf 44535388921925) (lf 44535388921925)) (node (lf 2007253) (lf 7305577262904345001996) (lf 2007253) (lf 2007253))) (node (node (lf 1155085) (lf 1026937269984591883) (lf 1155085) (lf 1155085)) (node (lf 846773498580074636) (lf 1008916274136809530) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 14295802005) (lf 1103490771363348516) (lf 14295802005) (lf 14295802005)) (node (lf 3244301) (lf 909808493958610964) (lf 3244301) (lf 3244301))) (node (node (lf 1220629) (lf 1116976278525181976) (lf 1220629) (lf 1220629)) (node (lf 9076653868811560468630) (lf 918844282260521032) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 123710025195679) (lf 134703328591940) (lf 123710025195679) (lf 123710025195679)) (node (lf 3350935) (lf 828755801064947750) (lf 3350935) (lf 3350935))) (node (node (lf 86871821664394) (lf 7114063912) (lf 86871821664394) (lf 86871821664394)) (node (lf 125908377182403) (lf 137999447818248) (lf 125908377182403) (lf 125908377182403)) (node (lf 57731273269289) (lf 882793497022201864) (lf 57731273269289) (lf 57731273269289)) (lf 3252619))) (node (node (node (lf 2483134469) (lf 109960491499578) (lf 2483134469) (lf 2483134469)) (node (lf 26940786663433) (lf 954863182198292534) (lf 26940786663433) (lf 26940786663433)) (node (lf 120960038027404) (lf 1130525562327777302) (lf 120960038027404) (lf 120960038027404)) (node (lf 206716307161192) (lf 828755799320117260) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 647199) (lf 125353654567012) (lf 647199) (lf 647199)) (node (lf 11745452199) (lf 1117009263874179130) (lf 11745452199) (lf 11745452199)) (node (lf 1745097) (lf 1130511269750145062) (lf 1745097) (lf 1745097)) (node (lf 3490073) (lf 101165808435226) (lf 3490073) (lf 3490073))) (node (node (lf 1237015) (lf 8486457120597125791768) (lf 1237015) (lf 1237015)) (node (lf 1564735) (lf 1035937872572366920) (lf 1564735) (lf 1564735)) (node (lf 6913040483) (lf 16442523728) (lf 6913040483) (lf 6913040483)) (node (lf 3162443) (lf 855785096081817648) (lf 3162443) (lf 3162443))) (node (node (lf 10805829787) (lf 1008922871206674472) (lf 10805829787) (lf 10805829787)) (node (lf 1630279) (lf 1130514566271811592) (lf 1630279) (lf 1630279)) (node (lf 13355938164705535475754) (lf 7010510420318724866056) (lf 13355938164705535475754) (lf 13355938164705535475754)) (lf 3539325))) (node (node (node (lf 188423) (lf 9329000506) (lf 188423) (lf 188423)) (node (lf 90068884478223274941366282) (lf 7822320307239519846454) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 16040714443) (lf 1130514567479771162) (lf 16040714443) (lf 16040714443)) (node (lf 1153058959936684220) (lf 747685509006147604) (lf 1153058959936684220) (lf 1153058959936684220))) (node (node (lf 1695919) (lf 1035911484024356888) (lf 1695919) (lf 1695919)) (node (lf 450611) (lf 1008916274136809536) (lf 450611) (lf 450611)) (node (lf 16711950489) (lf 1130525563669954602) (lf 16711950489) (lf 16711950489)) (node (lf 3211559) (lf 101166076919844) (lf 3211559) (lf 3211559))) (node (node (lf 13745439023113) (lf 94562295316520) (lf 13745439023113) (lf 13745439023113)) (node (lf 105015575691422) (lf 981901274113589332) (lf 105015575691422) (lf 105015575691422)) (node (lf 13134550210374361710628) (lf 720657313366704136) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3391835) (lf 130854232637544) (lf 3391835) (lf 3391835))) (node (node (lf 1008894837821472912) (lf 136347495776296) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 44535120453641) (lf 1130493675819008012) (lf 44535120453641) (lf 44535120453641)) (node (lf 131407076245678) (lf 882806691161735176) (lf 131407076245678) (lf 131407076245678)) (lf 1035911484024225799)))) (node (node (node (node (lf 286731) (lf 126453166161960) (lf 286731) (lf 286731)) (node (lf 55528357437477) (lf 1116987273641459756) (lf 55528357437477) (lf 55528357437477)) (node (lf 99740291179273090748661770) (lf 1130488178797658132) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 2023651) (lf 74773770665992) (lf 2023651) (lf 2023651))) (node (node (lf 900799099506311300) (lf 981894679258415176) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 103915728511147) (lf 109955995140154) (lf 103915728511147) (lf 103915728511147)) (node (lf 1728659) (lf 138002266587210) (lf 1728659) (lf 1728659)) (node (lf 3449251) (lf 855785094202769428) (lf 3449251) (lf 3449251))) (node (node (lf 3422773267) (lf 1026904284635545624) (lf 3422773267) (lf 3422773267)) (node (lf 105015777091751) (lf 1117012562409111616) (lf 105015777091751) (lf 105015777091751)) (node (lf 14832853197) (lf 1103490773108179006) (lf 14832853197) (lf 14832853197)) (node (lf 3506485) (lf 108862389420102) (lf 3506485) (lf 3506485))) (node (node (lf 101715631349897) (lf 112155286781992) (lf 101715631349897) (lf 101715631349897)) (node (lf 8338874188302428700867) (lf 1117015860944126048) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 135805189808295) (lf 6272586614173472079880) (lf 135805189808295) (lf 135805189808295)) (lf 3359083))) (node (node (node (lf 1335435) (lf 900819985864507403) (lf 1335435) (lf 1335435)) (node (lf 88859811120685952419553286) (lf 8412697176895033917484) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 59928551710733) (lf 1130493676490096662) (lf 59928551710733) (lf 59928551710733)) (node (lf 8121147447) (lf 666609717644263436) (lf 8121147447) (lf 8121147447))) (node (node (lf 5167751181) (lf 116555346771979) (lf 5167751181) (lf 5167751181)) (node (lf 4228259887) (lf 1117002666804314170) (lf 4228259887) (lf 4228259887)) (node (lf 1728663) (lf 134701180911652) (lf 1728663) (lf 1728663)) (node (lf 3244303) (lf 8191048005539336503318) (lf 3244303) (lf 3244303))) (node (node (lf 5704458261) (lf 8412616101106624823320) (lf 5704458261) (lf 5704458261)) (node (lf 136351858475160) (lf 8486457146985404858440) (lf 136351858475160) (lf 136351858475160)) (node (lf 14967070879) (lf 134703462613062) (lf 14967070879) (lf 14967070879)) (node (lf 3506497) (lf 891813892429758502) (lf 3506497) (lf 3506497))) (node (node (lf 1812111373) (lf 981894675969933352) (lf 1812111373) (lf 1812111373)) (node (lf 125908377215173) (lf 1130494775062216712) (lf 125908377215173) (lf 125908377215173)) (node (lf 66527500509225) (lf 87970057879560) (lf 66527500509225) (lf 66527500509225)) (lf 3449251))) (node (node (node (lf 9463472261) (lf 116553870163979) (lf 9463472261) (lf 9463472261)) (node (lf 57727649128485) (lf 1035927976698921014) (lf 57727649128485) (lf 57727649128485)) (node (lf 5436465227) (lf 1103472078994309146) (lf 5436465227) (lf 5436465227)) (node (lf 1153058410315284664) (lf 891813890684928012) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 1187975) (lf 1117019160754192486) (lf 1187975) (lf 1187975)) (node (lf 16040452263) (lf 119853881704506) (lf 16040452263) (lf 16040452263)) (node (lf 2040033) (lf 1130525563401519142) (lf 2040033) (lf 2040033)) (node (lf 3277083) (lf 87971265839130) (lf 3277083) (lf 3277083))) (node (node (lf 10256524826167014998022) (lf 8486484142194890063896) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 4362592303) (lf 954875278302806092) (lf 4362592303) (lf 4362592303)) (node (lf 15369789635) (lf 1130534363252768862) (lf 15369789635) (lf 15369789635)) (node (lf 3457357) (lf 1071961177267748926) (lf 3457357) (lf 3457357))) (node (node (lf 10671579287) (lf 1117009263874179112) (lf 10671579287) (lf 10671579287)) (node (lf 12027736546106338197510) (lf 1130525561388253192) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7315742797) (lf 8781397851398063046664) (lf 7315742797) (lf 7315742797)) (lf 3506559))) (node (node (node (lf 1237127) (lf 109960223064128) (lf 1237127) (lf 1237127)) (node (lf 95669055742090) (lf 900819988146356278) (lf 95669055742090) (lf 95669055742090)) (node (lf 1071978770998051014) (lf 1130534358689366042) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 7449862207) (lf 855771900063236116) (lf 7449862207) (lf 7449862207))) (node (node (lf 3288473613) (lf 7379472332187444281368) (lf 3288473613) (lf 3288473613)) (node (lf 3959873587) (lf 1117002666804314176) (lf 3959873587) (lf 3959873587)) (node (lf 52232909905995) (lf 1130507971886301232) (lf 52232909905995) (lf 52232909905995)) (node (lf 3326247) (lf 91270203375654) (lf 3326247) (lf 3326247))) (node (node (lf 88520954929301) (lf 1008900880973791272) (lf 88520954929301) (lf 88520954929301)) (node (lf 1597507) (lf 1008922871877861460) (lf 1597507) (lf 1597507)) (node (lf 134155788370084) (lf 828743704423596040) (lf 134155788370084) (lf 134155788370084)) (node (lf 3211615) (lf 909835983359918150) (lf 3211615) (lf 3211615))) (node (node (lf 2885984291) (lf 7822239236948668891180) (lf 2885984291) (lf 2885984291)) (node (lf 57729259970569) (lf 134702523580428) (lf 57729259970569) (lf 57729259970569)) (node (lf 1949872) (lf 7231979435594699227144) (lf 1949872) (lf 1949872)) (lf 1116976279532273688)))) (node (node (node (node (lf 548899) (lf 819749699509993516) (lf 548899) (lf 548899)) (node (lf 88255274378863047984037892) (lf 900814490588217388) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 120410416455883) (lf 1130496974890811412) (lf 120410416455883) (lf 120410416455883)) (node (lf 2056403) (lf 720657313635139596) (lf 2056403) (lf 2056403))) (node (node (lf 106507) (lf 1035937874786959432) (lf 106507) (lf 106507)) (node (lf 103915728511141) (lf 123151745286202) (lf 103915728511141) (lf 103915728511141)) (node (lf 186922681647172) (lf 138003608764510) (lf 186922681647172) (lf 186922681647172)) (node (lf 3178761) (lf 101165002719252) (lf 3178761) (lf 3178761))) (node (node (lf 12013707411) (lf 900803493190172696) (lf 12013707411) (lf 12013707411)) (node (lf 100617327796375) (lf 125351439925312) (lf 100617327796375) (lf 100617327796375)) (node (lf 1008927827197329612) (lf 1130525565012131902) (lf 1008927827197329612) (lf 1008927827197329612)) (node (lf 3424567) (lf 8781397866791225835556) (lf 3424567) (lf 3424567))) (node (node (lf 6789122479188201341064) (lf 125351036928040) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 55531042054213) (lf 1130480481410842632) (lf 55531042054213) (lf 55531042054213)) (node (lf 1108012517094375590) (lf 7453178234893030866952) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3342701))) (node (node (node (lf 1597603) (lf 954863182198259719) (lf 1597603) (lf 1597603)) (node (lf 819750800901554310) (lf 9150593961442522431532) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 12249124497688531386436) (lf 134702523662358) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 16712130791) (lf 765699906978791436) (lf 16712130791) (lf 16712130791))) (node (node (lf 112711552835717) (lf 1026940568519524363) (lf 112711552835717) (lf 112711552835717)) (node (lf 7449468971) (lf 1026932871938015290) (lf 7449468971) (lf 7449468971)) (node (lf 2023623) (lf 134701181108260) (lf 2023623) (lf 2023623)) (node (lf 3162391) (lf 828753600967917590) (lf 3162391) (lf 3162391))) (node (node (lf 117108257235091) (lf 7822338305145354944536) (lf 117108257235091) (lf 117108257235091)) (node (lf 34638576115739) (lf 8412697192288196706376) (lf 34638576115739) (lf 34638576115739)) (node (lf 23623114846) (lf 138001997692998) (lf 23623114846) (lf 23623114846)) (node (lf 3178821) (lf 101166210678822) (lf 3178821) (lf 3178821))) (node (node (lf 19059081228) (lf 1117002666804314152) (lf 19059081228) (lf 19059081228)) (node (lf 125907840311429) (lf 134702523547656) (lf 125907840311429) (lf 125907840311429)) (node (lf 13282196222757233557544) (lf 7305649318299359805448) (lf 13282196222757233557544) (lf 13282196222757233557544)) (lf 3187075))) (node (node (node (lf 10000375941) (lf 119856096297018) (lf 10000375941) (lf 10000375941)) (node (lf 10920940892388331929636) (lf 918834384642506806) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 5302214727) (lf 1130500273828397082) (lf 5302214727) (lf 5302214727)) (node (lf 2056413) (lf 5682272796012252938260) (lf 2056413) (lf 2056413))) (node (node (lf 1302667) (lf 83566776352792) (lf 1302667) (lf 1302667)) (node (lf 35737416605737) (lf 123152416636986) (lf 35737416605737) (lf 35737416605737)) (node (lf 2039961) (lf 134702523826218) (lf 2039961) (lf 2039961)) (node (lf 3440925) (lf 765696606027989018) (lf 3440925) (lf 3440925))) (node (node (lf 100615582834835) (lf 1008889886529028120) (lf 100615582834835) (lf 100615582834835)) (node (lf 4228341791) (lf 1008918473831350348) (lf 4228341791) (lf 4228341791)) (node (lf 1035953273856082082) (lf 720652915320127496) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3244369) (lf 107764488405060) (lf 3244369) (lf 3244369))) (node (node (lf 14966579351) (lf 1026943867054456872) (lf 14966579351) (lf 14966579351)) (node (lf 15503777987) (lf 1103463281961631756) (lf 15503777987) (lf 15503777987)) (node (lf 7315497005) (lf 7305676339897124077576) (lf 7315497005) (lf 7315497005)) (lf 83572212318232))) (node (node (node (lf 22541666230281) (lf 119852807749643) (lf 22541666230281) (lf 22541666230281)) (node (lf 26941055131685) (lf 8265060179407863906358) (lf 26941055131685) (lf 26941055131685)) (node (lf 12396576851988690042896) (lf 137999850668070) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 2105593) (lf 87970862989332) (lf 2105593) (lf 2105593))) (node (node (lf 5436219409) (lf 819738699360550936) (lf 5436219409) (lf 5436219409)) (node (lf 20669939748) (lf 1026932871938015296) (lf 20669939748) (lf 20669939748)) (node (lf 1558297154224275530) (lf 1130525564072607792) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3244331) (lf 104465953980478) (lf 3244331) (lf 3244331))) (node (node (lf 88520954929289) (lf 100059450884136) (lf 88520954929289) (lf 88520954929289)) (node (lf 5570617411) (lf 9150611997831264501844) (lf 5570617411) (lf 5570617411)) (node (lf 61029942616135) (lf 7453151213295266594824) (lf 61029942616135) (lf 61029942616135)) (lf 3440993)) (node (node (lf 11208532131) (lf 900814488306401324) (lf 11208532131) (lf 11208532131)) (node (lf 13490512009) (lf 1103490769752735756) (lf 13490512009) (lf 13490512009)) (node (lf 974931) (lf 8191210127429340741640) (lf 974931) (lf 974931)) (lf 100064886702120)))) (node (node (node (node (lf 1204357) (lf 1116987274916986924) (lf 1204357) (lf 1204357)) (node (lf 125355869642914) (lf 8265060173910305767468) (lf 125355869642914) (lf 125355869642914)) (node (lf 981897982156300426) (lf 1103490770289606676) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 1728691) (lf 6493920523659648335884) (lf 1728691) (lf 1728691))) (node (node (lf 1155211) (lf 981896878281670732) (lf 1155211) (lf 1155211)) (node (lf 846773498580123812) (lf 136347495432250) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 14295916741) (lf 1103473179177041956) (lf 14295916741) (lf 14295916741)) (node (lf 3293449) (lf 882786896194338836) (lf 3293449) (lf 3293449))) (node (node (lf 14161207443) (lf 1008889885857677336) (lf 14161207443) (lf 14161207443)) (node (lf 9076653869361651925158) (lf 136347495776320) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6510338079) (lf 1130512371275055172) (lf 6510338079) (lf 6510338079)) (node (lf 3440955) (lf 7305703376888051138596) (lf 3440955) (lf 3440955))) (node (node (lf 6107127827) (lf 116553870213160) (lf 6107127827) (lf 6107127827)) (node (lf 112713432342723) (lf 1130485978969063432) (lf 112713432342723) (lf 112713432342723)) (node (lf 57731273498697) (lf 747685508200841224) (lf 57731273498697) (lf 57731273498697)) (lf 3342703))) (node (node (node (lf 1409359877) (lf 100064887128118) (lf 1409359877) (lf 1409359877)) (node (lf 8486322024707295297670) (lf 1116987273641803820) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 112713566560397) (lf 1130512368188047382) (lf 112713566560397) (lf 112713566560397)) (node (lf 16577781943) (lf 891800696545394700) (lf 16577781943) (lf 16577781943))) (node (node (lf 918828891648401546) (lf 119856096428122) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 11879702699) (lf 1008922871206674490) (lf 11879702699) (lf 11879702699)) (node (lf 14161600663) (lf 1130496976098770982) (lf 14161600663) (lf 14161600663)) (node (lf 3293463) (lf 738678310154043418) (lf 3293463) (lf 3293463))) (node (node (lf 116558434312338) (lf 9150503878454858579992) (lf 116558434312338) (lf 116558434312338)) (node (lf 1414164371814629402) (lf 1008916274808094792) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 15101321377) (lf 1130525565817438282) (lf 15101321377) (lf 15101321377)) (node (lf 3227975) (lf 8781559997477323096102) (lf 3227975) (lf 3227975))) (node (node (lf 6375596059) (lf 1035940071326973992) (lf 6375596059) (lf 6375596059)) (node (lf 8412634141899923931268) (lf 1130511267736879112) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 61030076801099) (lf 8781388844198808289288) (lf 61030076801099) (lf 61030076801099)) (lf 3416479))) (node (node (node (lf 13221666949) (lf 126450682773515) (lf 13221666949) (lf 13221666949)) (node (lf 58827831877675) (lf 1035927976698970166) (lf 58827831877675) (lf 58827831877675)) (node (lf 7449731143) (lf 1103489671180615706) (lf 7449731143) (lf 7449731143)) (node (lf 2105533) (lf 7305604288900155785236) (lf 2105533) (lf 2105533))) (node (node (lf 1433735) (lf 954846689523728408) (lf 1433735) (lf 1433735)) (node (lf 11879702701) (lf 1117019159478976570) (lf 11879702701) (lf 11879702701)) (node (lf 16711852233) (lf 1103490771766001706) (lf 16711852233) (lf 16711852233)) (node (lf 3195173) (lf 7453340374375221149722) (lf 3195173) (lf 3195173))) (node (node (lf 12282159251) (lf 9150620972045170425880) (lf 12282159251) (lf 12282159251)) (node (lf 12819284142) (lf 1117004865827848268) (lf 12819284142) (lf 12819284142)) (node (lf 57731139018789) (lf 7305541231908302716936) (lf 57731139018789) (lf 57731139018789)) (node (lf 3424597) (lf 111063023091786) (lf 3424597) (lf 3424597))) (node (node (lf 88521290481808) (lf 125351439925288) (lf 88521290481808) (lf 88521290481808)) (node (lf 44535120453701) (lf 1130488178260787212) (lf 44535120453701) (lf 44535120453701)) (node (lf 7449960527) (lf 828759097586614280) (lf 7449960527) (lf 7449960527)) (lf 954846692946640920))) (node (node (node (lf 79790579942186610048679940) (lf 126453166161984) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 59926403964941) (lf 8412670160794827784246) (lf 59926403964941) (lf 59926403964941)) (node (lf 1728595) (lf 16443179168) (lf 1728595) (lf 1728595)) (node (lf 3195139) (lf 738671708118220820) (lf 3195139) (lf 3195139))) (node (node (lf 10805715081) (lf 8486322012608304431128) (lf 10805715081) (lf 10805715081)) (node (lf 1499191) (lf 1026937269984591936) (lf 1499191) (lf 1499191)) (node (lf 122610245001371) (lf 134703329247300) (lf 122610245001371) (lf 122610245001371)) (node (lf 3178801) (lf 12349341776) (lf 3178801) (lf 3178801))) (node (node (lf 10268893321) (lf 954863182198259752) (lf 10268893321) (lf 10268893321)) (node (lf 13356277955) (lf 8486511200076538052698) (lf 13356277955) (lf 13356277955)) (node (lf 108203214782563847118798918) (lf 6272568599774962565128) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3391845)) (node (node (lf 11476983971) (lf 1026915279751823404) (lf 11476983971) (lf 11476983971)) (node (lf 50033081294923) (lf 134699570298892) (lf 50033081294923) (lf 50033081294923)) (node (lf 679987) (lf 882780299124572168) (lf 679987) (lf 679987)) (lf 109960223064104))))) (node (node (node (node (node (lf 286725) (lf 125351036780555) (lf 286725) (lf 286725)) (node (lf 8338730055520019054755) (lf 981879282807078956) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 58829979639883) (lf 137998105378828) (lf 58829979639883) (lf 58829979639883)) (node (lf 2007251) (lf 891787499989942280) (lf 2007251) (lf 2007251))) (node (node (lf 110510650499205) (lf 918844284475113544) (lf 110510650499205) (lf 110510650499205)) (node (lf 11068532857727317475340) (lf 1026920777712959542) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 14295916691) (lf 138001863934020) (lf 14295916691) (lf 14295916691)) (node (lf 3318163) (lf 8191120062033862934548) (lf 3318163) (lf 3318163))) (node (node (lf 1543675923) (lf 954846689523875864) (lf 1543675923) (lf 1543675923)) (node (lf 11437512784544503578646) (lf 1026940568519524416) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 9224371956382669815962) (lf 134705074077790) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3391797) (lf 891820489096872004) (lf 3391797) (lf 3391797))) (node (node (lf 101715094446217) (lf 1116992771199516712) (lf 101715094446217) (lf 101715094446217)) (node (lf 14161600707) (lf 8486529217773582450784) (lf 14161600707) (lf 14161600707)) (node (lf 135805726941383) (lf 8191029983444245594120) (lf 135805726941383) (lf 135805726941383)) (lf 3457383))) (node (node (node (lf 1335431) (lf 100064886784054) (lf 1335431) (lf 1335431)) (node (lf 88858040197222780681601030) (lf 8412670155297269645356) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 59928820162635) (lf 1130488178931875862) (lf 59928820162635) (lf 59928820162635)) (node (lf 2023543) (lf 7453151215494289850380) (lf 2023543) (lf 2023543))) (node (node (lf 24740152582149) (lf 1035944469373550603) (lf 24740152582149) (lf 24740152582149)) (node (lf 1433647) (lf 1026930672914726970) (lf 1433647) (lf 1433647)) (node (lf 9003002017000365523092) (lf 1130512369127571492) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3326221) (lf 909808495569223700) (lf 3326221) (lf 3326221))) (node (node (lf 1677893651) (lf 7527172385566955733016) (lf 1677893651) (lf 1677893651)) (node (lf 136901614297241) (lf 9150503904843137646664) (lf 136901614297241) (lf 136901614297241)) (node (lf 15101321423) (lf 1130534361507938372) (lf 15101321423) (lf 15101321423)) (node (lf 3375425) (lf 828759099599880230) (lf 3375425) (lf 3375425))) (node (node (lf 119857371897994) (lf 136347495432232) (lf 119857371897994) (lf 119857371897994)) (node (lf 117111747322053) (lf 1103472077786349576) (lf 117111747322053) (lf 117111747322053)) (node (lf 66527500738633) (lf 891800696276959240) (lf 66527500738633) (lf 66527500738633)) (lf 3375481))) (node (node (node (lf 4630618117) (lf 112155286781963) (lf 4630618117) (lf 4630618117)) (node (lf 57727649128487) (lf 981884780365168694) (lf 57727649128487) (lf 57727649128487)) (node (lf 990904631520952460) (lf 137998776467478) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 25233924214) (lf 8191120057635816423436) (lf 25233924214) (lf 25233924214))) (node (node (lf 647215) (lf 1117018061242564708) (lf 647215) (lf 647215)) (node (lf 12819226795) (lf 1008926169741606970) (lf 12819226795) (lf 12819226795)) (node (lf 2040021) (lf 1130512369261789222) (lf 2040021) (lf 2040021)) (node (lf 3522841) (lf 855771900465889306) (lf 3522841) (lf 3522841))) (node (node (lf 30238247673875) (lf 954846691000483864) (lf 30238247673875) (lf 30238247673875)) (node (lf 35738356244535) (lf 9150620998433449492552) (lf 35738356244535) (lf 35738356244535)) (node (lf 7181475939) (lf 16845176912) (lf 7181475939) (lf 7181475939)) (node (lf 3195211) (lf 101166881767472) (lf 3195211) (lf 3195211))) (node (node (lf 10805829783) (lf 1026937269984591912) (lf 10805829783) (lf 10805829783)) (node (lf 12027628456416746422278) (lf 134699301863432) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 13355929156955920744490) (lf 7305658325498614562824) (lf 13355929156955920744490) (lf 13355929156955920744490)) (lf 3359103))) (node (node (node (lf 319495) (lf 136347495383047) (lf 319495) (lf 319495)) (node (lf 90068884532267570048622602) (lf 8265042165009354391606) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 14966972615) (lf 137999044706330) (lf 14966972615) (lf 14966972615)) (node (lf 7986864223) (lf 765699907515662356) (lf 7986864223) (lf 7986864223))) (node (node (lf 7600842271574581133446) (lf 83569997578264) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 483379) (lf 1026930672914726976) (lf 483379) (lf 483379)) (node (lf 16711753881) (lf 134701583761450) (lf 16711753881) (lf 16711753881)) (node (lf 3227943) (lf 90170691747876) (lf 3227943) (lf 3227943))) (node (node (lf 153933305790484) (lf 900814488306286632) (lf 153933305790484) (lf 153933305790484)) (node (lf 175926223028272) (lf 9150566961834990714964) (lf 175926223028272) (lf 175926223028272)) (node (lf 13134568224772871192612) (lf 6124985639985762959368) (lf 13134568224772871192612) (lf 13134568224772871192612)) (node (lf 3440987) (lf 891820483728162884) (lf 3440987) (lf 3440987))) (node (node (lf 123156108083344) (lf 819749694476828716) (lf 123156108083344) (lf 123156108083344)) (node (lf 57729259986953) (lf 1103473177566429196) (lf 57729259986953) (lf 57729259986953)) (node (lf 17248936113) (lf 891813890416492552) (lf 17248936113) (lf 17248936113)) (lf 1035911484024225803)))) (node (node (node (node (lf 548875) (lf 9329000488) (lf 548875) (lf 548875)) (node (lf 6778331173) (lf 7527172396562072010796) (lf 6778331173) (lf 6778331173)) (node (lf 99740291233317385855918090) (lf 134700913033236) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 2023635) (lf 1071931485487693832) (lf 2023635) (lf 2023635))) (node (node (lf 900803497552822404) (lf 1026930675263766600) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 97318390292621) (lf 112155286831162) (lf 97318390292621) (lf 97318390292621)) (node (lf 14698569923) (lf 16442982480) (lf 14698569923) (lf 14698569923)) (node (lf 3514795) (lf 891813891221798932) (lf 3514795) (lf 3514795))) (node (node (lf 5570256915) (lf 1035911484024504344) (lf 5570256915) (lf 5570256915)) (node (lf 105015777091735) (lf 1026943867054456896) (lf 105015777091735) (lf 105015777091735)) (node (lf 15101305045) (lf 1130512370872401982) (lf 15101305045) (lf 15101305045)) (node (lf 3522869) (lf 10738270288) (lf 3522869) (lf 3522869))) (node (node (lf 10805780617) (lf 116553870164008) (lf 10805780617) (lf 10805780617)) (node (lf 1613893) (lf 9150621013826612281444) (lf 1613893) (lf 1613893)) (node (lf 1108016365720846534) (lf 7010456377123196321800) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3391851))) (node (node (node (lf 1597579) (lf 918834384642424839) (lf 1597579) (lf 1597579)) (node (lf 88859811120685952352403462) (lf 981879283881033772) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 44535388872717) (lf 1130494776001740822) (lf 44535388872717) (lf 44535388872717)) (node (lf 974951) (lf 8781316788803793485836) (lf 974951) (lf 974951))) (node (node (lf 81000834017446539126980612) (lf 116557561544788) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 7449485359) (lf 954875276826345530) (lf 7449485359) (lf 7449485359)) (node (lf 1827015) (lf 137999715794980) (lf 1827015) (lf 1827015)) (node (lf 3260687) (lf 101165808402454) (lf 3260687) (lf 3260687))) (node (node (lf 5704458261) (lf 8486403077401597247512) (lf 5704458261) (lf 5704458261)) (node (lf 136351858475160) (lf 954873079279550536) (lf 136351858475160) (lf 136351858475160)) (node (lf 1008928926708908190) (lf 138001997496390) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3522881) (lf 909828290939273254) (lf 3522881) (lf 3522881))) (node (node (lf 19059130388) (lf 1026930672914726952) (lf 19059130388) (lf 19059130388)) (node (lf 125907571875973) (lf 1103475376321282056) (lf 125907571875973) (lf 125907571875973)) (node (lf 13282196222757368004680) (lf 6272631650169745866760) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3473785))) (node (node (node (lf 10000343173) (lf 116557561364538) (lf 10000343173) (lf 10000343173)) (node (lf 57727112224777) (lf 100062672142390) (lf 57727112224777) (lf 57727112224777)) (node (lf 5436465223) (lf 1130493676758532122) (lf 5436465223) (lf 5436465223)) (node (lf 2056411) (lf 909828289194442764) (lf 2056411) (lf 2056411))) (node (node (lf 1302673) (lf 136348502524010) (lf 1302673) (lf 1302673)) (node (lf 16040583343) (lf 1117012562409111610) (lf 16040583343) (lf 16040583343)) (node (lf 1843353) (lf 137999850209318) (lf 1843353) (lf 1843353)) (node (lf 3293467) (lf 6493992588950267789338) (lf 3293467) (lf 3293467))) (node (node (lf 10256632912558071889926) (lf 981868288764755992) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 4362592287) (lf 9150539935839179931724) (lf 4362592287) (lf 4362592287)) (node (lf 15369789603) (lf 5460866824533992112136) (lf 15369789603) (lf 15369789603)) (node (lf 3490125) (lf 891820490707484740) (lf 3490125) (lf 3490125))) (node (node (lf 12819095707) (lf 1008926169741606952) (lf 12819095707) (lf 12819095707)) (node (lf 113812943986883) (lf 134699302060040) (lf 113812943986883) (lf 113812943986883)) (node (lf 7315742765) (lf 828755799051681800) (lf 7315742765) (lf 7315742765)) (lf 3539327))) (node (node (node (lf 1368199) (lf 109960491499584) (lf 1368199) (lf 1368199)) (node (lf 94569476931722) (lf 9150485880549023481910) (lf 94569476931722) (lf 94569476931722)) (node (lf 53331750395977) (lf 134701181567012) (lf 53331750395977) (lf 53331750395977)) (node (lf 210014640652382) (lf 882793497827508244) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 5435957261) (lf 8412490000317058220056) (lf 5435957261) (lf 5435957261)) (node (lf 12282388643) (lf 954875276826345536) (lf 12282388643) (lf 12282388643)) (node (lf 52232909905947) (lf 1130512369932877872) (lf 52232909905947) (lf 52232909905947)) (node (lf 3408169) (lf 101166479573034) (lf 3408169) (lf 3408169))) (node (node (lf 84122774184073) (lf 1026915279751708712) (lf 84122774184073) (lf 84122774184073)) (node (lf 4765294659) (lf 9150593983432754987092) (lf 4765294659) (lf 4765294659)) (node (lf 1099004218327990436) (lf 7010429355525432049672) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3318163) (lf 8781560015069509140550) (lf 3318163) (lf 3318163))) (node (node (lf 2886000675) (lf 8412535047308448284716) (lf 2886000675) (lf 2886000675)) (node (lf 57729796874249) (lf 1103486371706159116) (lf 57729796874249) (lf 57729796874249)) (node (lf 17181819056) (lf 7305766411889671651336) (lf 17181819056) (lf 17181819056)) (lf 1116976279800709144)))) (node (node (node (node (lf 77978150488493595035746308) (lf 94567328596012) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 125905692565667) (lf 9150485875051465343020) (lf 125905692565667) (lf 125905692565667)) (node (lf 120410282221763) (lf 134702523645972) (lf 120410282221763) (lf 120410282221763)) (node (lf 2056371) (lf 6051198665889813790732) (lf 2056371) (lf 2056371))) (node (node (lf 221195) (lf 109960223342664) (lf 221195) (lf 221195)) (node (lf 97318390243469) (lf 125351036977210) (lf 97318390243469) (lf 97318390243469)) (node (lf 186922681647124) (lf 16442982504) (lf 186922681647124) (lf 186922681647124)) (node (lf 3211529) (lf 1071957876316946452) (lf 3211529) (lf 3211529))) (node (node (lf 14161191059) (lf 918817891968090136) (lf 14161191059) (lf 14161191059)) (node (lf 105015642742935) (lf 1117018059967332416) (lf 105015642742935) (lf 105015642742935)) (node (lf 1826911) (lf 134702925938750) (lf 1826911) (lf 1826911)) (node (lf 3522871) (lf 6494019616045590200356) (lf 3522871) (lf 3522871))) (node (node (lf 1269787) (lf 7114014760) (lf 1269787) (lf 1269787)) (node (lf 55531042086981) (lf 1103463281693196296) (lf 55531042086981) (lf 55531042086981)) (node (lf 1108016365720617126) (lf 693629114774667272) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3211631))) (node (node (node (lf 7158066364012550996100) (lf 954863182198259723) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1035923583015338118) (lf 1026915280154820652) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 12249124497688531386380) (lf 138001058545686) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 2040055) (lf 792721504743063564) (lf 2040055) (lf 2040055))) (node (node (lf 774698310208405636) (lf 1026940571136852058) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 4228243495) (lf 112157300195386) (lf 4228243495) (lf 4228243495)) (node (lf 1630359) (lf 137999715991588) (lf 1630359) (lf 1630359)) (node (lf 3211543) (lf 855785094336987158) (lf 3211543) (lf 3211543))) (node (node (lf 117108257235077) (lf 8412634115505134338072) (lf 117108257235077) (lf 117108257235077)) (node (lf 34638576050203) (lf 981894677043822664) (lf 34638576050203) (lf 34638576050203)) (node (lf 193520556818512) (lf 1130534361642156102) (lf 193520556818512) (lf 193520556818512)) (node (lf 3195205) (lf 1071957877524906022) (lf 3195205) (lf 3195205))) (node (node (lf 1302559) (lf 954875276826345512) (lf 1302559) (lf 1302559)) (node (lf 125908377182341) (lf 138001058430984) (lf 125908377182341) (lf 125908377182341)) (node (lf 61030211084363) (lf 7453223270889304653832) (lf 61030211084363) (lf 61030211084363)) (lf 3219847))) (node (node (node (lf 11074117765) (lf 123151745237003) (lf 11074117765) (lf 11074117765)) (node (lf 10920940892388331913224) (lf 954863182198341686) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 6375989323) (lf 134702523695130) (lf 6375989323) (lf 6375989323)) (node (lf 2056381) (lf 720658413683654676) (lf 2056381) (lf 2056381))) (node (node (lf 1433739) (lf 83567179005976) (lf 1433739) (lf 1433739)) (node (lf 35737416572945) (lf 1117015860944044090) (lf 35737416572945) (lf 35737416572945)) (node (lf 15101239497) (lf 138001058709546) (lf 15101239497) (lf 15101239497)) (node (lf 3473693) (lf 855785094605422618) (lf 3473693) (lf 3473693))) (node (node (lf 10268893331) (lf 9150593950447406153752) (lf 10268893331) (lf 10268893331)) (node (lf 4228309039) (lf 1026932872340865100) (lf 4228309039) (lf 4228309039)) (node (lf 1876069) (lf 6272523563778688778248) (lf 1876069) (lf 1876069)) (node (lf 3342673) (lf 108863999836230) (lf 3342673) (lf 3342673))) (node (node (lf 14966841503) (lf 1035951066443415592) (lf 14966841503) (lf 14966841503)) (node (lf 15503843527) (lf 1130484879725854732) (lf 15503843527) (lf 15503843527)) (node (lf 13429720636300764741676) (lf 7453250292487068925960) (lf 13429720636300764741676) (lf 13429720636300764741676)) (lf 83572212367384))) (node (node (node (lf 40133852274697) (lf 119856096297024) (lf 40133852274697) (lf 40133852274697)) (node (lf 26941055131661) (lf 9150503894947532996662) (lf 26941055131661) (lf 26941055131661)) (node (lf 12396644407632502292496) (lf 134701584220202) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 2105569) (lf 999887088139354132) (lf 2105569) (lf 2105569))) (node (node (lf 9731940489) (lf 7527091320773662916632) (lf 9731940489) (lf 9731940489)) (node (lf 20669939732) (lf 1117004865827602496) (lf 20669939732) (lf 20669939732)) (node (lf 1558297154224275482) (lf 1130534360165761072) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3260715) (lf 107764488863812) (lf 3260715) (lf 3260715))) (node (node (lf 101715631349911) (lf 100059853537320) (lf 101715631349911) (lf 101715631349911)) (node (lf 5570650179) (lf 1035944469642133588) (lf 5570650179) (lf 5570650179)) (node (lf 61029942616103) (lf 666607517010395144) (lf 61029942616103) (lf 61029942616103)) (lf 3490145)) (node (node (lf 11476967587) (lf 918828887084318764) (lf 11476967587) (lf 11476967587)) (node (lf 13490495625) (lf 1130512367516958732) (lf 13490495625) (lf 13490495625)) (node (lf 974899) (lf 8781505937789120135176) (lf 974899) (lf 974899)) (lf 9328607272)))) (node (node (node (node (lf 1335429) (lf 100059450884103) (lf 1335429) (lf 1335429)) (node (lf 125355399856260) (lf 8412634126500250615852) (lf 125355399856260) (lf 125355399856260)) (node (lf 981896882577490058) (lf 1130512368053829652) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 9224480056518695862450) (lf 828743704692031500) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1269899) (lf 1035940073810214988) (lf 1269899) (lf 1269899)) (node (lf 792728653582860428) (lf 918844280247222330) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 117112149942421) (lf 1103475378200330276) (lf 117112149942421) (lf 117112149942421)) (node (lf 3326217) (lf 882786897804951572) (lf 3326217) (lf 3326217))) (node (node (lf 12013756563) (lf 1026904284635594776) (lf 12013756563) (lf 12013756563)) (node (lf 9076653869361651925142) (lf 7822338331533634011208) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6376087631) (lf 134703328395332) (lf 6376087631) (lf 6376087631)) (node (lf 3506491) (lf 7453277329477995986980) (lf 3506491) (lf 3506491))) (node (node (lf 6107389979) (lf 119852807749672) (lf 6107389979) (lf 6107389979)) (node (lf 125907571876035) (lf 1103466580228128776) (lf 125907571876035) (lf 125907571876035)) (node (lf 57731273498665) (lf 792721504474628104) (lf 57731273498665) (lf 57731273498665)) (lf 3482023))) (node (node (node (lf 2483101701) (lf 1116992772475125814) (lf 2483101701) (lf 2483101701)) (node (lf 26940786663461) (lf 100059853570102) (lf 26940786663461) (lf 26940786663461)) (node (lf 121509793800333) (lf 1130514567211335702) (lf 121509793800333) (lf 121509793800333)) (node (lf 2023607) (lf 909815095054909452) (lf 2023607) (lf 2023607))) (node (node (lf 139275) (lf 1117012563684425818) (lf 139275) (lf 139275)) (node (lf 11879702695) (lf 1026937269984591930) (lf 11879702695) (lf 11879702695)) (node (lf 14966907031) (lf 134702523793446) (lf 14966907031) (lf 14966907031)) (node (lf 3326231) (lf 747685509408800794) (lf 3326231) (lf 3326231))) (node (node (lf 954846693886673028) (lf 8043735262827291246616) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1414164371814563866) (lf 8486529204579442917448) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 15101304993) (lf 138002266128458) (lf 15101304993) (lf 15101304993)) (node (lf 3260743) (lf 1071947978162110502) (lf 3260743) (lf 3260743))) (node (node (lf 4228112407) (lf 112157300195368) (lf 4228112407) (lf 4228112407)) (node (lf 8412670170696942895236) (lf 1103490769484300296) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 61030076604459) (lf 6272640657369000624136) (lf 61030076604459) (lf 61030076604459)) (lf 3441021))) (node (node (node (lf 13221798021) (lf 126453166161978) (lf 13221798021) (lf 13221798021)) (node (lf 58827831894059) (lf 100062672191542) (lf 58827831894059) (lf 58827831894059)) (node (lf 7449862223) (lf 1130511268944838682) (lf 7449862223) (lf 7449862223)) (node (lf 2007261) (lf 7453178241490100633620) (lf 2007261) (lf 2007261))) (node (node (lf 1695879) (lf 981868287690604568) (lf 1695879) (lf 1695879)) (node (lf 11879686289) (lf 136347495776314) (lf 11879686289) (lf 11879686289)) (node (lf 14295834777) (lf 1130512369530224682) (lf 14295834777) (lf 14295834777)) (node (lf 3227941) (lf 8191210137324945391642) (lf 3227941) (lf 3227941))) (node (node (lf 12282224791) (lf 1116976278525526040) (lf 12282224791) (lf 12282224791)) (node (lf 12819284126) (lf 8265123246295321624660) (lf 12819284126) (lf 12819284126)) (node (lf 59930162274341) (lf 7453115184498247565320) (lf 59930162274341) (lf 59930162274341)) (node (lf 3490133) (lf 111063023288394) (lf 3490133) (lf 3490133))) (node (node (lf 1008894837821472912) (lf 1117018059967332392) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 57729259987013) (lf 134700912967692) (lf 57729259987013) (lf 57729259987013)) (node (lf 13503516619794991923246) (lf 7010555456314998652936) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 954846693215076376))) (node (node (node (lf 79791760533807327459983364) (lf 7114063883) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 26941055082509) (lf 954863183674900534) (lf 26941055082509) (lf 26941055082509)) (node (lf 6107603027) (lf 16845832352) (lf 6107603027) (lf 6107603027)) (node (lf 3227907) (lf 6494001592850987663380) (lf 3227907) (lf 3227907))) (node (node (lf 11879456905) (lf 819738702179123224) (lf 11879456905) (lf 11879456905)) (node (lf 34638307680295) (lf 1035944469373550656) (lf 34638307680295) (lf 34638307680295)) (node (lf 9224371956933029675210) (lf 134703731900490) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3211569) (lf 122058140024926) (lf 3211569) (lf 3211569))) (node (node (lf 12416393367) (lf 981884780365135912) (lf 12416393367) (lf 12416393367)) (node (lf 13624713411) (lf 9150593986731289870426) (lf 13624713411) (lf 13624713411)) (node (lf 108203214782563847118798886) (lf 7010438362724686807048) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3424613)) (node (node (lf 12013854883) (lf 94565114003500) (lf 12013854883) (lf 12013854883)) (node (lf 58829174317131) (lf 137998105182220) (lf 58829174317131) (lf 58829174317131)) (node (lf 1666396739890462770) (lf 882780300735184904) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 109960491499560))))) (node (node (node (node (node (lf 548869) (lf 125353654517800) (lf 548869) (lf 548869)) (node (lf 1351717) (lf 1026915279751872556) (lf 1351717) (lf 1351717)) (node (lf 58829979607107) (lf 1103512759985618956) (lf 58829979607107) (lf 58829979607107)) (node (lf 2007219) (lf 8781541966586139164680) (lf 2007219) (lf 2007219))) (node (node (lf 684626317392527492) (lf 954873081494143048) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 11068532859376786243596) (lf 1035927976967716918) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 1794259) (lf 138001998151750) (lf 1794259) (lf 1794259)) (node (lf 3350935) (lf 792714903646765076) (lf 3350935) (lf 3350935))) (node (node (lf 1812111379) (lf 981868287690752024) (lf 1812111379) (lf 1812111379)) (node (lf 101717107957927) (lf 1035947767908483136) (lf 101717107957927) (lf 101717107957927)) (node (lf 15101305051) (lf 16443179112) (lf 15101305051) (lf 15101305051)) (node (lf 3424565) (lf 107762877792324) (lf 3424565) (lf 3424565))) (node (node (lf 10268876937) (lf 4295442472) (lf 10268876937) (lf 10268876937)) (node (lf 15235342531) (lf 1026943867457142880) (lf 15235342531) (lf 15235342531)) (node (lf 135805726941351) (lf 720660611901636616) (lf 135805726941351) (lf 135805726941351)) (lf 3309929))) (node (node (node (lf 1597575) (lf 900819985864507399) (lf 1597575) (lf 1597575)) (node (lf 88859811084653856798556166) (lf 954857686116761644) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 44535388921869) (lf 134700913049622) (lf 44535388921869) (lf 44535388921869)) (node (lf 991351) (lf 666609716033650700) (lf 991351) (lf 991351))) (node (node (lf 5167521805) (lf 1035944471856726100) (lf 5167521805) (lf 5167521805)) (node (lf 3288719403) (lf 1035937872303685690) (lf 3288719403) (lf 3288719403)) (node (lf 1827027) (lf 1103492970386636836) (lf 1827027) (lf 1827027)) (node (lf 3162383) (lf 81370840432660) (lf 3162383) (lf 3162383))) (node (node (lf 172051) (lf 7822320290746845429784) (lf 172051) (lf 172051)) (node (lf 12416630936) (lf 8043735289215570313288) (lf 12416630936) (lf 12416630936)) (node (lf 15101321375) (lf 1103492972668338246) (lf 15101321375) (lf 15101321375)) (node (lf 3408193) (lf 855785095410728998) (lf 3408193) (lf 3408193))) (node (node (lf 119857170497674) (lf 918844280247222312) (lf 119857170497674) (lf 119857170497674)) (node (lf 125907840344261) (lf 1130493675550572552) (lf 125907840344261) (lf 125907840344261)) (node (lf 66527500738601) (lf 87970057682952) (lf 66527500738601) (lf 66527500738601)) (lf 3408249))) (node (node (node (lf 2483200005) (lf 112159514787898) (lf 2483200005) (lf 2483200005)) (node (lf 57727112241161) (lf 1008906378532044854) (lf 57727112241161) (lf 57727112241161)) (node (lf 120960037978252) (lf 1130534358420930582) (lf 120960037978252) (lf 120960037978252)) (node (lf 25233924200) (lf 855785093665898508) (lf 25233924200) (lf 25233924200))) (node (node (lf 81605370723245044590002182) (lf 126453166194790) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 16040452267) (lf 1026940568519524410) (lf 16040452267) (lf 16040452267)) (node (lf 1745049) (lf 1130514568285077542) (lf 1745049) (lf 1745049)) (node (lf 3195163) (lf 891800697484918810) (lf 3195163) (lf 3195163))) (node (node (lf 30238650343447) (lf 9150539907251877609496) (lf 30238650343447) (lf 30238650343447)) (node (lf 4362592315) (lf 1117002666804592712) (lf 4362592315) (lf 4362592315)) (node (lf 7181492323) (lf 138004682096720) (lf 7181492323) (lf 7181492323)) (node (lf 3244363) (lf 891817192172601406) (lf 3244363) (lf 3244363))) (node (node (lf 12819112095) (lf 1035944469373550632) (lf 12819112095) (lf 12819112095)) (node (lf 98531217785703672605851654) (lf 137997836746760) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 13355938164155175485482) (lf 7453232278088559411208) (lf 13355938164155175485482) (lf 13355938164155175485482)) (lf 3383707))) (node (node (node (lf 581639) (lf 136347495383051) (lf 581639) (lf 581639)) (node (lf 90068884532267569981440010) (lf 8412616117599299239990) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 16040714439) (lf 1130525562596212762) (lf 16040714439) (lf 16040714439)) (node (lf 7986864191) (lf 792721505279934484) (lf 7986864191) (lf 7986864191))) (node (node (lf 1187857) (lf 1116976278524985368) (lf 1187857) (lf 1187857)) (node (lf 417827) (lf 1035937872303685696) (lf 417827) (lf 417827)) (node (lf 1117015867118911640) (lf 138000118644778) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 3260711) (lf 792724804620124198) (lf 3260711) (lf 3260711))) (node (node (lf 153933305790472) (lf 918828887084204072) (lf 153933305790472) (lf 153933305790472)) (node (lf 21475369022) (lf 8412724220483030745172) (lf 21475369022) (lf 21475369022)) (node (lf 125909316706469) (lf 6272559592575707807752) (lf 125909316706469) (lf 125909316706469)) (node (lf 3490139) (lf 891820485338775620) (lf 3490139) (lf 3490139))) (node (node (lf 1335331) (lf 7379517379178834346028) (lf 1335331) (lf 1335331)) (node (lf 57729796874309) (lf 1130494775330652172) (lf 57729796874309) (lf 57729796874309)) (node (lf 2097390) (lf 101164197216264) (lf 2097390) (lf 2097390)) (lf 1035911486507892760)))) (node (node (node (node (lf 286739) (lf 136348502523944) (lf 286739) (lf 286739)) (node (lf 6778363941) (lf 7822320301741961707564) (lf 6778363941) (lf 6778363941)) (node (lf 99740291233317385788735498) (lf 137999447916564) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2023603) (lf 5534689831825006821388) (lf 2023603) (lf 2023603))) (node (node (lf 900803498022609030) (lf 1035937874518523976) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 103915460059301) (lf 116553870213178) (lf 103915460059301) (lf 103915460059301)) (node (lf 14698569875) (lf 16845635664) (lf 14698569875) (lf 14698569875)) (node (lf 3547567) (lf 909828289731313684) (lf 3547567) (lf 3547567))) (node (node (lf 10134659219) (lf 83569997725720) (lf 10134659219) (lf 10134659219)) (node (lf 101717107859607) (lf 1117015860944044096) (lf 101717107859607) (lf 101717107859607)) (node (lf 15101305037) (lf 1130514569895690302) (lf 15101305037) (lf 15101305037)) (node (lf 3359031) (lf 6494001601647080685604) (lf 3359031) (lf 3359031))) (node (node (lf 12416458905) (lf 119852807700520) (lf 12416458905) (lf 12416458905)) (node (lf 46734412161093) (lf 1117018059967381604) (lf 46734412161093) (lf 46734412161093)) (node (lf 1108016365720846502) (lf 7231817306008113594376) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3457387))) (node (node (node (lf 1335443) (lf 918834384642424843) (lf 1335443) (lf 1335443)) (node (lf 127005875298467) (lf 8412724198492798189612) (lf 127005875298467) (lf 127005875298467)) (node (lf 59928820162573) (lf 1130496975025029142) (lf 59928820162573) (lf 59928820162573)) (node (lf 974903) (lf 738678309214519308) (lf 974903) (lf 974903))) (node (node (lf 95117487743109) (lf 1117009265149542484) (lf 95117487743109) (lf 95117487743109)) (node (lf 3154468903) (lf 981896874993221690) (lf 3154468903) (lf 3154468903)) (node (lf 2023647) (lf 1103503965503078436) (lf 2023647) (lf 2023647)) (node (lf 3293455) (lf 87970997207062) (lf 3293455) (lf 3293455))) (node (node (lf 172037) (lf 900803495471939608) (lf 172037) (lf 172037)) (node (lf 136351858475160) (lf 9150539933640156676168) (lf 136351858475160) (lf 136351858475160)) (node (lf 1843297) (lf 1130525565549002822) (lf 1843297) (lf 1843297)) (node (lf 3547567) (lf 101166210482214) (lf 3547567) (lf 3547567))) (node (node (lf 19059130380) (lf 1035937872303685672) (lf 19059130380) (lf 19059130380)) (node (lf 125908377247941) (lf 1130496974085505032) (lf 125908377247941) (lf 125908377247941)) (node (lf 13282128667113555558440) (lf 828752500516749320) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3506553))) (node (node (node (lf 11074084997) (lf 119855827861562) (lf 11074084997) (lf 11074084997)) (node (lf 57727649128457) (lf 1116992771199549494) (lf 57727649128457) (lf 57727649128457)) (node (lf 6376005711) (lf 1130494776270176282) (lf 6376005711) (lf 6376005711)) (node (lf 3113068) (lf 101164465651724) (lf 3113068) (lf 3113068))) (node (node (lf 1433745) (lf 136348770959466) (lf 1433745) (lf 1433745)) (node (lf 1450033) (lf 1026943867054456890) (lf 1450033) (lf 1450033)) (node (lf 2040009) (lf 1130534359494672422) (lf 2040009) (lf 2040009)) (node (lf 3375389) (lf 828753601236353050) (lf 3375389) (lf 3375389))) (node (node (lf 10256632915856606773254) (lf 9150566928849641881624) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 4228341815) (lf 981896876067078220) (lf 4228341815) (lf 4228341815)) (node (lf 15504007363) (lf 5534653800828964536328) (lf 15504007363) (lf 15504007363)) (node (lf 3178833) (lf 909834889216999492) (lf 3178833) (lf 3178833))) (node (node (lf 14966579355) (lf 1035947767908483112) (lf 14966579355) (lf 14966579355)) (node (lf 127007486189767) (lf 137997836943368) (lf 127007486189767) (lf 127007486189767)) (node (lf 7315693645) (lf 7010528434717234380808) (lf 7315693645) (lf 7315693645)) (lf 9328607239))) (node (node (node (lf 1630343) (lf 112159514787904) (lf 1630343) (lf 1630343)) (node (lf 95668988559498) (lf 7822338321638029361206) (lf 95668988559498) (lf 95668988559498)) (node (lf 53331750363153) (lf 137999716450340) (lf 53331750363153) (lf 53331750363153)) (node (lf 210014640652350) (lf 891800697082265620) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 3288473609) (lf 9150359763266782461976) (lf 3288473609) (lf 3288473609)) (node (lf 12282388627) (lf 981896874993221696) (lf 12282388627) (lf 12282388627)) (node (lf 52232909840411) (lf 1130514568956166192) (lf 52232909840411) (lf 52232909840411)) (node (lf 3457321) (lf 101166882226224) (lf 3457321) (lf 3457321))) (node (node (lf 101715094462613) (lf 94565113888808) (lf 101715094462613) (lf 101715094462613)) (node (lf 5033730115) (lf 8486529211176512684116) (lf 5033730115) (lf 5033730115)) (node (lf 134155788124324) (lf 7231790284410349322248) (lf 134155788124324) (lf 134155788124324)) (node (lf 3375457) (lf 108858631127110) (lf 3375457) (lf 3375457))) (node (node (lf 3422904355) (lf 819749697295401004) (lf 3422904355) (lf 3422904355)) (node (lf 13490512069) (lf 1130507969470382092) (lf 13490512069) (lf 13490512069)) (node (lf 2097328) (lf 7453340364479616499720) (lf 2097328) (lf 2097328)) (lf 94567328481320)))) (node (node (node (node (lf 1106053) (lf 1026915282369413164) (lf 1106053) (lf 1106053)) (node (lf 125905692565637) (lf 7822338316140471222316) (lf 125905692565637) (lf 125905692565637)) (node (lf 8043708269824413548682) (lf 1130507970007253012) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1859795) (lf 6124985642184786214924) (lf 1859795) (lf 1859795))) (node (node (lf 352267) (lf 1117002667811340360) (lf 352267) (lf 352267)) (node (lf 103915728511117) (lf 126450682822714) (lf 103915728511117) (lf 103915728511117)) (node (lf 1531270608053633044) (lf 16845635688) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3227913) (lf 855765300040679444) (lf 3227913) (lf 3227913))) (node (node (lf 10403111059) (lf 954846689523925016) (lf 10403111059) (lf 10403111059)) (node (lf 135801968320663) (lf 126450951569472) (lf 135801968320663) (lf 135801968320663)) (node (lf 6510338139) (lf 138001460822078) (lf 6510338139) (lf 6510338139)) (node (lf 3359035) (lf 828759099465662500) (lf 3359035) (lf 3359035))) (node (node (lf 3959676955) (lf 136347495383080) (lf 3959676955) (lf 3959676955)) (node (lf 97926090784102505085681668) (lf 1130484879457419272) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 9076870067985174806694) (lf 8191047997842755108872) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3285391))) (node (node (node (lf 1089541) (lf 981884783653765174) (lf 1089541) (lf 1089541)) (node (lf 1035927981061849222) (lf 9150611975841031946284) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 12249124496039062568972) (lf 1130507970141470742) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 16712130743) (lf 101165808320524) (lf 16712130743) (lf 16712130743))) (node (node (lf 918813498284261508) (lf 1035947770391609434) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 7449468967) (lf 1117004865827602490) (lf 7449468967) (lf 7449468967)) (node (lf 2023575) (lf 1103512761596231716) (lf 2023575) (lf 2023575)) (node (lf 3227927) (lf 101165136936982) (lf 3227927) (lf 3227927))) (node (node (lf 83572884127876) (lf 8486421091800106762264) (lf 83572884127876) (lf 83572884127876)) (node (lf 32439015923739) (lf 9150566955237920948296) (lf 32439015923739) (lf 32439015923739)) (node (lf 23623114832) (lf 134703731048522) (lf 23623114832) (lf 23623114832)) (node (lf 3162439) (lf 7453376409769309945894) (lf 3162439) (lf 3162439))) (node (node (lf 2080595991) (lf 981896874993221672) (lf 2080595991) (lf 2080595991)) (node (lf 8412670172896167502018) (lf 1130507969201946632) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 61030211084331) (lf 8191093033839028895752) (lf 61030211084331) (lf 61030211084331)) (lf 3375485))) (node (node (node (lf 13221601413) (lf 125351036928011) (lf 13221601413) (lf 13221601413)) (node (lf 1400875) (lf 981884780365217846) (lf 1400875) (lf 1400875)) (node (lf 7449731147) (lf 138001058578458) (lf 7449731147) (lf 7449731147)) (node (lf 2105589) (lf 720660612706942996) (lf 2105589) (lf 2105589))) (node (node (lf 1695883) (lf 900803493189976088) (lf 1695883) (lf 1695883)) (node (lf 11215841098488869093392) (lf 125351439925306) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 16711950549) (lf 1130507971483648042) (lf 16711950549) (lf 16711950549)) (node (lf 3490077) (lf 891813891624452122) (lf 3490077) (lf 3490077))) (node (node (lf 10671562903) (lf 8486529178191163850776) (lf 10671562903) (lf 10671562903)) (node (lf 96111964126363120197550110) (lf 9150611993433217990732) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 59930430971973) (lf 828739306377019400) (lf 59930430971973) (lf 59930430971973)) (node (lf 3375445) (lf 108864000032838) (lf 3375445) (lf 3375445))) (node (node (lf 8191210140627843104918) (lf 1117015860944044072) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 8486430125394151096454) (lf 1103464381473275916) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1957999) (lf 765686708812726280) (lf 1957999) (lf 1957999)) (lf 900803497686532120))) (node (node (node (lf 40134926016521) (lf 125353654517824) (lf 40134926016521) (lf 40134926016521)) (node (lf 59926672416811) (lf 8043735279319965663286) (lf 59926672416811) (lf 59926672416811)) (node (lf 12396644407632502259728) (lf 138000119103530) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 3162371) (lf 87970863185940) (lf 3162371) (lf 3162371))) (node (node (lf 10805715085) (lf 7822239225953552613400) (lf 10805715085) (lf 10805715085)) (node (lf 169328146415636) (lf 981901273039798336) (lf 169328146415636) (lf 169328146415636)) (node (lf 1558297154224209946) (lf 134702926594110) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3309867) (lf 108864000491590) (lf 3309867) (lf 3309867))) (node (node (lf 10805780631) (lf 900819985864507432) (lf 10805780631) (lf 10805780631)) (node (lf 6644392003) (lf 9150621005030519259220) (lf 6644392003) (lf 6644392003)) (node (lf 57731273252903) (lf 8191020976244990836744) (lf 57731273252903) (lf 57731273252903)) (lf 3514795)) (node (node (lf 12013838499) (lf 954857684640153644) (lf 12013838499) (lf 12013838499)) (node (lf 110514207752328) (lf 1103492968776024076) (lf 110514207752328) (lf 110514207752328)) (node (lf 811091) (lf 7305793433487435923464) (lf 811091) (lf 811091)) (lf 9060220968)))) (node (node (node (node (lf 1597573) (lf 100059450884107) (lf 1597573) (lf 1597573)) (node (lf 125355869642884) (lf 8486421102795223040044) (lf 125355869642884) (lf 125355869642884)) (node (lf 981897982089117834) (lf 1130514567077117972) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 2040053) (lf 7010429357724455305228) (lf 2040053) (lf 2040053))) (node (node (lf 1400971) (lf 1117004867103031372) (lf 1400971) (lf 1400971)) (node (lf 846773498580123788) (lf 954873077803057210) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 14832804037) (lf 134702523777060) (lf 14832804037) (lf 14832804037)) (node (lf 3178765) (lf 891794095449096212) (lf 3178765) (lf 3178765))) (node (node (lf 14161240211) (lf 1035911484024553496) (lf 14161240211) (lf 14161240211)) (node (lf 9076626847213796245654) (lf 8412634141893413404744) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 12913153249393756454942) (lf 138001863278660) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3522875) (lf 101166076461092) (lf 3522875) (lf 3522875))) (node (node (lf 85232590957989897410068490) (lf 125351036977192) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 117111747289283) (lf 1130488177992351752) (lf 117111747289283) (lf 117111747289283)) (node (lf 66527500755017) (lf 101165808287752) (lf 66527500755017) (lf 66527500755017)) (lf 3359091))) (node (node (node (lf 4630585349) (lf 4295442443) (lf 4630585349) (lf 4630585349)) (node (lf 22542605918217) (lf 900819985864540214) (lf 22542605918217) (lf 22542605918217)) (node (lf 120960038027460) (lf 134700241387542) (lf 120960038027460) (lf 120960038027460)) (node (lf 2039929) (lf 6493992581253686394892) (lf 2039929) (lf 2039929))) (node (node (lf 253969) (lf 1035951066443415563) (lf 253969) (lf 253969)) (node (lf 12819243183) (lf 1035944469373550650) (lf 12819243183) (lf 12819243183)) (node (lf 1108007568218308758) (lf 138001058676774) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 3408153) (lf 765699907918315546) (lf 3408153) (lf 3408153))) (node (node (lf 116558232961156) (lf 8265096191712208519192) (lf 116558232961156) (lf 116558232961156)) (node (lf 1414162721943142426) (lf 1026930673317609544) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1153045214564941984) (lf 1130534361910591562) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3293511) (lf 891813892698193962) (lf 3293511) (lf 3293511))) (node (node (lf 6375596055) (lf 1117004865827602472) (lf 6375596055) (lf 6375596055)) (node (lf 8412670172895966150788) (lf 1130512367248523272) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 58830516477995) (lf 6494001586253917896712) (lf 58830516477995) (lf 58830516477995)) (lf 3473789))) (node (node (node (lf 7231862348606289805445) (lf 7114014727) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 58827831861283) (lf 1116992771199598646) (lf 58827831861283) (lf 58827831861283)) (node (lf 13893198023) (lf 1103490770692259866) (lf 13893198023) (lf 13893198023)) (node (lf 2007229) (lf 693635711844433940) (lf 2007229) (lf 2007229))) (node (node (lf 1433759) (lf 1008889885857480728) (lf 1433759) (lf 1433759)) (node (lf 97318457409680) (lf 954873077803057216) (lf 97318457409680) (lf 97318457409680)) (node (lf 16711950537) (lf 1130514568553513002) (lf 16711950537) (lf 16711950537)) (node (lf 3309861) (lf 8191264180520473935898) (lf 3309861) (lf 3309861))) (node (node (lf 6715326495144419672198) (lf 819749693805658152) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12819218590) (lf 8412697198885266473044) (lf 12819218590) (lf 12819218590)) (node (lf 13134568226422340206660) (lf 8190984947447971807240) (lf 13134568226422340206660) (lf 13134568226422340206660)) (node (lf 3539285) (lf 12348883024) (lf 3539285) (lf 3539285))) (node (node (lf 123156108132504) (lf 126450951569448) (lf 123156108132504) (lf 123156108132504)) (node (lf 40136939708425) (lf 137999447851020) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040911055) (lf 7305703361494888349704) (lf 16040911055) (lf 16040911055)) (lf 981868290979348504))) (node (node (node (lf 79791760605864921497911300) (lf 9329000512) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 59926672416805) (lf 8265123229802647207990) (lf 59926672416805) (lf 59926672416805)) (node (lf 1745107) (lf 134702926397502) (lf 1745107) (lf 1745107)) (node (lf 3252619) (lf 828753600833699860) (lf 3252619) (lf 3252619))) (node (node (lf 11879587985) (lf 83567179153432) (lf 11879587985) (lf 11879587985)) (node (lf 34638307581975) (lf 116555346772032) (lf 34638307581975) (lf 34638307581975)) (node (lf 9224371956933029675162) (lf 138002266783818) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3244337) (lf 12349341800) (lf 3244337) (lf 3244337))) (node (node (lf 88520954912905) (lf 1026920777309929512) (lf 88520954912905) (lf 88520954912905)) (node (lf 14161584323) (lf 1026940568922259546) (lf 14161584323) (lf 14161584323)) (node (lf 131407143526599) (lf 7305586267904576503816) (lf 131407143526599) (lf 131407143526599)) (lf 3457381)) (node (node (lf 15235080355) (lf 1116987273641410604) (lf 15235080355) (lf 15235080355)) (node (lf 50032947060803) (lf 1103503963892465676) (lf 50032947060803) (lf 50032947060803)) (node (lf 2023669) (lf 7453376393276635529224) (lf 2023669) (lf 2023669)) (lf 112159514787880))))))
set_option maxRecDepth 524288 in
private def p32798 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x14ca344c68906b631643268863034a1c960e18c808d131c943448a5c8ec7189c321468985d61a241038fdc8e2f1eec3b146898c5e0bac877868906761c5c38d871f0f8e1eac39787030e261f341798303041a08fc5c388cd171e19c487e832d19f22ed48089007010d2e1e7f486010c2215ac3268b7f0a2e132c5c346898c5e43bc1758688a1fb19345c18517099a2e2a4a9c64d129a145c2658952a1f741bc37950f9859e175c2f4472586b643bc172833b0e2e1f1c381872505e60d941258d169fcf3f9c38b50ef932a268c1a3836721de1c9a87bc7ab0f5143d635780c6a1e71eec3ac50ef8f761c6487750f185ca0bd2877d0d71329439e1378cd6a1cb439c87250eda1ce2a62875c065204208948418c50a1d3313c62c86150c12309419182ff149a439e1a7834714b93fae1b28feb0e2d43961a48a4ca1c70b9417950e19a1e115c68c50df839a0d8a86ec1c32049087e0e5821ea1b702743268111034d4366175834f0675435e172833a8f8b1f1c3e28ff2a1ab31442de8c62a1a703ec0b980869f1b3e345cf50d188d214b2867c1d1061a0d8a866d03d1891432e0888ff8a19307cc10c50c7849e325a862c24f18d1406606680d32031430e16790c18ca217ba85fc06b03a20c340af50bd85ca3f7284fd09f185142ee06390430de142e61679074a16f03d404350b58c9a337c7de8cdca1671e8c37250b197be303c0d58c48a15f05e404350ad8f461a5a855c64d17863ef45df50a980c6052a833c06320cd3f761798fdd0675429e3e38716a14b19347de8d2ca1470bcc850cff10c85427e0db8c488dfb1bc437e82d6a13b331c2bc8d288d431ed4350509ba03a0b5a7c3c5fd0c9e3e1c3cf46918d2219c284cc6911fe5425e69684bd1a81425637190938f6a1bc2835d06b0dc942460329080a11f1a9c3d9869ea11b015c05c506581d609f416b506181364182343c45708b634a2342c741018e1a1c35846798dc21ba433c86850d261cfc832508b8d56031a33fc0c70d4e1aac33c867f0d261cec832d06500fd422606383c70d56421e3d1873aa10b01940338cc4a107079c137508183da089a83fc57920fb0dc41e5507b805e09ba10fc09d043d41e67de8d2ea0ef01ec0018148a0eb19442f650738d421bf63da86fca0e3071c63e506da0da031a834d069018d41be3d186b6a0db1adc835c7a30d5541a63568fb30291419e06386ab0cfe1adc0a747018d0a1c02832c007078d418e04a809718a11ace3d986b2a0c3012c05a501b818e406c349505f859201b418582328d971e5c365505d83f609ba82dc30b06b54166162835ea05f40bc3705057836e052282ac2c9063d414e3d986e0a0a301a4043504f8f6a1b1a826c2a303ea09ba825c7b30e6d412622680670376411e06386ab0cfe1cec1e25045818e1b1c821c7b50d5141060e3903f857e0d7a809c6150c1201ac036831f202540f60e3835ea077031c355867f0d6e052a7fcc1cd1ff140e602a80b4821f043c0af50378d7240d63cb86e6a067052403d90318d6640be3d986929f5302847d4502d8d0a1ba2815cfbd097d40a602580868f1b1f243dd878ca03f1ba406386850d5d087e326901e8437086c00e821ea04f0c341ad50258c9a408e04e81a4a04307b4112501f822e06a280ec0c70df6406e3d986a6a033014c05a50178c9a116422a90159a6a3ef469f501381b2036c1b15011819a033c1b1500f83e608ca806c0690119402e03682c903e608d2804c0cd019e0d7a803c6110c02013c028856ca00b3de432050038ca2179a800c01f1fff00cc10c4ffd8cde1a463e286910f6f1edc3274ffb81f6021a7fcc64d1efb02740d4435d8c4e3df21adc35d01be0d6a38ac2cd0bc61c46070835e8d1f1a3c38a468986761c5c38c86910d121c0c3d2871105e6190c12083029fbb3f7438b41fd83fa07fc30e4ff782b20c7a7fac19d03593fce31386709fa73f4c38b4ff18f4e3fbe3dd87048d171ea4345872906c93f8632785351fc21ee27f6cfab00693fae34887248d1b1a343ba85329fd318bc3384fe78d221c941b34fe586ce0c147f1c7250e1f1f1c3874fe18f761dc2383c70706ce1a2c3944fdf8f8a3f763e387029fb70bd47d6c64f1f5a1c1a7ecc50b0cc53f5e369875b8f561d6a7eac1690d871a3436147618f8e1d827e9c7c70f493f4607f82de9f9f1a2c38983049f9b1b4c7e5c7ab0e0d3f262988fc78f521eac3b94fc58c5e0d241814fc3803600c41dc44b9897a12e40904fc180d203f40434fbf822604da7dec0a108be0e0c20f4fbb821e04da7dcc137005e08727dbc2d70dc21ecc37d4fb58e7a3ece3cb86b89f63035c06e80349f5f193c3be8fad8f561ef27d5c1f703f218727d4c461083d06060c081369f4f03ec0e28fa582e6076a7d1c5e70bde0b047d0c46901c93e7e28784429f3b112c23a4f9b81f607140b981dc9f3303ec034818b010d3e5e07d8069031a0fd40444f958306139a0f2c50f088d077e0f280cd03bd3e4e06f81e09f2301a407e808a9f1f1cdc3d9874e9f1b2f0c2778bca9f17193c1b287b90f761c9a7c4c4f30c9e1d847c3c7c70f6d3e1632185610f4e1dee3dd877a8df3193c37c879d0f7d3e0e28786629f03100c27c4f7f8b123dca7bec6431ef719bc7bcc7a51eef1f1c3e246478b56191a7bac62b0c891216241848500693dce0fd82c30475) (ReplayFast.packedGroup 6 0x184329864d207a0d6c17d9035191613bc83582a9055e31e463b910517be323c2218427136d41ae0308109036a41ac8a4c6e90eda1aec0a75035836a038406f80d30c9a107c019826f029e31dc35c82af206a40828a0cd13207a324a897d02b02861c9430a860906860bfc191912f226245048a38973868e25ca8a3c2471a91450617f82b5228145160f68335228709c41305141839204240da8061029e1ae43cb86e720d644fe1238c96a263319c0e48c48a25f0bfc15a81430e4a038406f86090c261454897866b068e31ac2f184bf07a231a451f83ed18c944be1a181430e4a14540eb912f033a07660848095036a147428b9067148e076426488f100ea28fa815c1430e4a037c32686150c12184c6278c73207a07241918cc1199644c4815913d869244ba898cc730392332c06f8143207a330430a860906461c9462780e101a619348988cbb04de00cc20f8cc709de295e3268a57069e2a42898cc730392332c06f8143207a33043928c4f0c9a18243098335152240ae277902b198d442e02c90e7831204da03dc061047e00f403d501781be034c0f381ed21cd32e62568d0c981733a482e8cb892fb442c629472592fa070c0e7821f01c2037c85e913d18161c9422e8459202e448689885e2981719343048613012e02648158cde8e4b42f40e18c770386087c605913f0e4a44840e681b501c2037c06c80d300c219340d3802f0062040c20f81490d721e5c356873d018e0ac415982351a1e34642b8858920fa343289fc1c3226944f60e181cf19251c960e181cf0e4a324a89dc0e101be114c22b8d2f1a9644e62c485e2a26716f469d47258e4a25f64be81c318e541de030803f07d601f2392c0e101be034c326872508aa117422c90170bc6162483b8d288e4b1c9485e81c3226631da89bc2b919d144ce899873b0f461aac0e181b500c2025c15880c7226b03c46475133a2660bec0e180e101be0364069864d046600cc20f8c8aa26742f40ca8253038644cc2de8c76a267070c07080df1932178c030857120fa44c62c48c86a2370f7c1e350838ae208d283bc41f0062069a835c0df01a64084112908318ed40ce030906b0eda1ba4112800f000a40ca4bec1c3039e25f4649506b80c21a6c35d907694cb117480b497d8e4a29944be422ba0d608aa532d11b043e073430a860904420c8c0e181cf01c2037c32986110ca219ac28b8c990bc6325c2c98c8f0a7e0fb41e88a6492fb44c488d821f039a18543048221064619344be5131848e070c64b512f8c9a0d1c522512d99163ef4643512ba0ba339a894cc7720ba31ba88dd11b2241449e1238d16a24b031c35387b30df60b62891c27105bd448610f81c31851447e8828bd8a23b193422a8459187a3ef461d511b8386073417f8c808e4b0734392511999d60bfc61850e5a1ca2a62821c015018e410c33d51178eda1bda888c2c10bc541760fa905c830301640c0510f83ea0a7a883c7230e81441604d828d04d543fe21080b6a11f423c063429180aa0a440fa8218a1df1aa406350c78582179a85ec09f21f9417e8808368a0bb027c144826c9ff707cc82f4ff983562fba4a9d0ad0d451ea619a82608eb301b45c34705839a40fa377c09704c1094e30a86090d12023410f8253064607347fd4253a1de1a2482e808d217a3fe486e8953218e3f1c10e86010c2215a4313822104a616ac32287a70f521eec3d587050eb21ca487f8365071a0d1c55482f3075617ec2498ac084a71d8c12986ef0f5943fe8718a98a1d3177c80150bd811a437482e8c6e834b027432682bd05be03340d24ff9843e1854304802f03e63fe41914fc7813a19347e3505da17a4172862c34706c9417604690dd12a53fae15d826e92a71a244a9808d00e2417419290ef16362b741a38feaa17b43bc12687630f521eac394820d0492081c3008611217a0d941a3856b15ad42f630086110ad62c4a7f5c2e5217a0cec1248feaa0bb087c30a86090326432c18e4ffba04a023238cc7bb0e31254e04690ef1ff643fc490895306ca09248824953921e1c9c394872d0f761eac39787190f521f3419d85f50ce2254c322895c9ff7087c605cc2902c6436c607408d989243a40468c0b20ba2e7c034804d1ff5417682e8c53218a43ba874d0ef011a302c82e8c5321d243145cf50e9830a315a82ec08d18164174034804d01fa061c043505d973e43bc82e91070d120c3c62b505da1de4444887807302c2316403090e9057a312407f82df04e241740ed51158eaa444e39186a4a0bb30940de86090c26034c0e4905d18ce314483182b1097e1a2417d864d1f7a318c22a80c70d521aac3da87a30de21adc131800f029d44468208c48a21f023460586890c2a182462c90ff031205c418e510d807200f45ed910b989a442607c829505bd02360468c57031e312281cc09b01f20a5481c5101a1ee1ca2046cc57066244040468b9ea203440434490ef220a058c612830f220f313c1238c68a20b243c4909103868e42f2880c68921de315c198808d173e08fc627905b061e3164612816321ff243c1a38920811b048c32986010c2601a487684a509b6014404650fd83f60b0c13750ed825204c44a2500f857a08ca321c643200f193c3d387bb0f711bbe3ce86ee9fbb18243098177097d3f1e00d81a68d131a2487290ec970f0af480748cd9f8e)) (q (ReplayFast.packedGroup 6 0x1abc0ec9071a0b631f2357cc8103b241c439290bd20c6446c0da8061223e031c88e90790d5d447688d907103b21c9407080df01b2034c3269127083e44741be8c5ca033108420d46af8d5e1c940ec90bd20c6446c0da806120e2447c06386a90f6a1bc43638c85066a067c0079130990b0764607d0bd18ed1abe0ec90bd0e4a418c838911f223606d403080c70d521ed4378819d0d561e8c89b8c8503361adc35781d3203230a4607814b82c6052a80cc72503b242f48318bdf18ee31bc80c81eb2285321663b8c6f03d609e413046af833a076485e9071223e0d0c88d90c10e4a418c0da80e1019a037c06c80d30c9a326463b8c9322461abc642837d083d44de0ec83c301be0364308860903e644da898c26104e244c289bc58d046944c6860912f819a037c16f512380c2031c35587a30e761aa43da86f107be0db41e38571046a079c8918260a24f076485e872504a6435686a8c6aa24b16f4207511f856244da88ec6ab0f461cec1b5803300c20f7c84183c6a23741c422d84591a96072464c5071878643040ec90bd0e4a038406980710ca61804326861120e21164229844d1a8233846328d451a7207541f2841b083e34441be833507ee15a468f8447154a156c81c8caca0e3038406f85e30ae2076439290bd20c606d406980610c9a41c488e8ce71a8a0ac41f180c722361aac23987a308421cec20d83c706e234f288ed07101c2037c2f185710e4a076485e806107ca0f2483181b50e761cf43d187970d561ae406382b118ee31440e28c2f02120d540a7511b8c9a1d4c3aa87a30e461cec35883c7018e0dac1b882b1083e337a838c1d90e4a41c462c905b18ad41c68388d17038e325a838c0e101be178c2b881b500c20f948388c811a22071461b810907921cdc39e87b30f2e1d3c35c8477029614bc88cc16103bd41c60ec905b20e107c6856875283df07c40f790eb8ba63e1a866c2b1066a0044009819f080e099a83cc3c30c12184c81ac1c5039212fa33fc0610cfd407e22b864d206a117480f502b839219ac671501f88b607246754c799f7a34ea343c6871a6a114c69f49b78d4e031a0ecc1d9038a31cc0ec81c518f226dc649501781c2037c2f1864d0c2218242c98d411f7a112c69d49b783b2071439289b7189130c68318c5103da1ba24dbd0171862038406f89b70bc615c40ec81c5036a01843268095203e44d4374845508b244b280fc0df01a6079c0f690cca02f07640e2913e988b0f8c23b4c3183b207140e88c31056a3202618c1d9038a31ca4dbc1d903a226dc616cc2d056e0ae46604c2d999e0ad468c49b783b2071464c89b703b2074463c87250c9a30b46658d1318ce30c46718335188a115c22d8ceba0f234ea622cc3119c607b43928c67012a06d407080d300c2193406386a90d561ed43d186f10e76099c2de8d3b1f7a107c697836b06fa15e488d8d2098631c946338095036a038406f80d901a60184326826f0066079c0fa841f196234ec11f803d08ae1ba406385710af21a9c69787b30d26452a616c1d9038a07443358c80860319ac66b42fd86020bf47c346af8c9a1abc6404c2b8b7a2b2a4dbc1d9038a44d2357cc8b066a16f42778aca83b331e40ec8725036a037c0698061184a30b46218095136e44743578c2f04de07d4615823f19d6311c15b8c450dd203bc074911f186131162ba8c4499d707643928c2518f2310c06980e101be1abc617826f185a07d4615823f223a26dc04a81b500c2178c2b890eb0dd20ad480b46e9a03e089a357c1d918f2310c88e8c2d136e1c946128095036a038406f8061055e40ac62385e30ae233ac11386e90eda1abc06390eb81e23102815c1d918f2310c06f866b202f30dc81e8c2899d7091c6224c7983b2074c0e48c28936f037c06981e703da09bc61741d98c2a18240a1902b136e31e41a1832305fe076480b8ceaa06b193422b845b2259405e52b819d147933ae15a872501be034c89890eb0dd21db4357869b0e4a06d40308c6518d203c422783ed018e000403f41d98e4a091c6348247192e0bfc15a81c9228e07640ce8a5683b319340ec8a4498f340ac63c91270e4a31e462c902b02861854304832301be41ac8a089b719d6405c68c80e101be178c32686110c1244bc2c950178e4a316404a9017028606d406f80610c9a0adc22e91252232453411386e90eda1abc39f80c7206a03a46878bef09de441458485bd19ad453632685791a1a44be7de8d0f09de2672892c2b700c203bc8924c7981be41ac8a0902b0e4a40f4624913f18f143361378c76936f1c9406f912f20d626dc8668c58a0d707240ea8c80936f44bc81580df136e091c68b903d192d26de06f8143225e450481580e101a6194c32686150c1231e41918ceb20d60aa4157911919ae09bc882803317de107c68884431a1e109c27789b6a0d7405c0848095036a038406f80d900c2193468880f1089e031c35386a90d561ecc3da87a30d2619ec3a286e5044e15c42f18d190af234347de8d0f09de41ac1b5800722970f5c1ec807ea0d703340698061002a102401b8039084202dc5f7503581c2034c3268fbd083e34341b5845907951e863dd87a10bf933ae80b8109036a01846759149044933ae07080df01a6194c32682a9055e33ac66b826f220a00cc5f7841f1a22110c687842712f131e6084902b01be) (ReplayFast.packedGroup 6 0x7641ba86af19c613b40dc835f1a2513b62f18571017634ec22580f1012a01848248d1309da1c9469791391996352415781ed2103091c3744725889601841b88724a093178c2b8844b01e2025403082b1018e1aa435587b50f461b1c378873b0dca433480f8d2f2272332c8408d48a03f0184392c3e3078d1abe05d8d4101e202540ec8061013e43f4135826f199609c401281f501ca32c416e823f19e60aa40cc909a86eb02ec69d8d4106ea344c332c1d906bd13b669d844b01e20254030873b0f461aac06382a719e64104649419b833600521bac0bb08ce34bc1f180d101ae112c078819d012a01840dc837519c60ac406386a70d521ecc3da874f0de211cc21084030846109c1328d21180209c4846437580c243f41378ccb03ea0ad41ba8cb0817702ec16682a501c60354277864d09da448c6878d11083e0dac35744ed81760b2c16082a501c6035427684ef0376067404a80610c9a19943928fbd0836107c210836b06fa407c6648cf11a5a347c12180ef08b200fc1ef8337866e031a80fc1bb012a0184078844f0d5e031c68d86a707d22fe63d9874f08e51c960308d3919de331c078844f03da090c06386e90d4e1aa435587b30f6a1e8c37d86f10dca0b5c13382250b9a151c17e466581760b1c06d84ef0376199205dc1d90ca619343288bf90176028439240bb817613bc0ec835f1a1d2fe605d84ef0c12184c2338463209212fa05dc1d90ca6193432880bb0142118c392c41b083e009c87040bb8e4a0ac45fc84ef0376067404a8061227e34e4078844f018e1a9c35486ab0f661ed43d1874f0de21cec37280bb0bc615c48678d292272331c17f81ed045902ee69c844f01e2035c06e80ba8e4b13bc0dd80950c9a407c39280a108c6009c20f4bf980d606740ec86530c9a194439282b117f20284231841b083e4386072837d088e03e42f74bf989de06ec04a80611a7203c422780c70d561e8c39d86e517f2178c2b890cf1a5244e46638d3d2103091c84050cf889e420e03083e307912fe604a84ef1a7203c40dd8061089e031c35587a30e761aa43da86f10d4e1ecc3a7806b01ae02ee06884671a520f8c5fc80bb04c141e600883c497f301840f3801303da0f1c8418cc68177194c1388bf9016a02ec02b843e97f334e42278bf90156145c238472589de06ec04a901f2056199685a86650e49407e69c8cdf089e027c87e826f06ee079c0fa901ea093343c16690cf19fd40ae04f82c704de00cc3268463083d407e0308d291a72331c654846701e2113c15a823f0bc615c4374466588b213bc04a81d90ca619341bb80a108c6106c20f803306d60df4223866501ee1abc0729019858e33821bbc06119be34e404f90fd058e03c41bb4cd18b26178a392c4ef03b2194c3268c8b0142118c20d841f00660dac1be84470cca1abc67082c704dd1abe04a80f107c64122332c2a50556039413780f919a10dde13783e3198e07d415a8ca906eb031c11f803d066f1aac856807e83b31c9419b80f118ca0cdc07881d901c2037c3268375038e07241bb90a50cca176c35790191a2634ec6a58335185540663578665066e03c41bb90a506ea071c32690191596407c335911aa03f076406f80e1066e03c41bb85db1a8d40661ba81c7066e03c435783351a211abe06f80e103b20cdc07883770bb642f46748375038e40ac66b466586ee0dd40e480df01c2076419b80f10bb644ec0e39123214a450c1ba84ef066e03c40e48d408bb744e46964377a0f20dd689a833783b21c9407080df0c9a1abc19b8c611f7a44e489343378d5e1c940ec90bd20c606d407080df00c240642ed81c5038e072488f9137018e1aa43da86c70de21d1487091390c9a43847de91211a3244cc084819f066a0cdc6898d0f0b7a4494206801306ea0ddc33290eb04c53466623901f1a31448666b8ce30cd633a2870cc3b19ba343480fc109190b0cd40cf45dba242407c0ea90190d5e19346429147190e3ef487083351596176c64c5147990a448406f80e103b21abc80f81d5223e074c80c8725217a418c0da80610c9a031c35487b50d8e1bc43a28c99190e3ef48998109033e450619a8c80a26730dc61e90cd2249407e89081d90d5e406485e907118ee3264640864d066a321c5658fbd0cd644ca358c6b1018d4066357872503b242f483181b501c2037c030864d203e071c0e49123223e447489b80c70d521ed436386f10e8a40648968fbd227645048a1c66b1a75450619a81ef8b7a13c4866826504ce102c33381eea27f310c2778c3ca277352c2779014a25b34d43358d2ea0331c940ec90bd20c6037c07086af203e071c88f81b500c2072489b80c70d4e1ecc3a780d30c9a44e46998d2f1a5a0fb42778473203234a288fd11f05620acc68691391a31447e85e8cd719ba44e488f501fa25a448480f8c98a25b44b40ea81d9217a448489d9035a23e40d289dd12d22420674357872503b242f483181b5019a034c030864d018e1aa43da86c70de21d146428c871f7a32648358c8b219a16f42058265084202ac13880bb17bd44b664986af0c9a13bc896513781c2037c326913114ca34bc89d8c78a26344e4697844f1a5940563269014a2431abc0ec80e101be4482891c64d1a1a344c7de84ef1a1d447685a84ef19c5446e2de8d0ea06b335c1598d188d5f0f0c3048613206a))) (q (q (ReplayFast.packedGroup 6 0x107c1be8fbd1a360764296852f083610846628677220a33b46968243007e01841f4807f0d2e1e8c3a984788cef19347de83f9202a1144696407b8336193405d81d906e61184296807b0ca2116c2268d470cee34cc2f7467781421934230841f06fa0dac0188027220a0ac404a81d900c233246788d1f03da090c01f83df00fe1a4c3d986770dc20054810810702120bec6118c4102be05bc681419b8c9a02ec0ec837308c214b429780a1083e0df41b5841b08423ef403d82b10372025403080c70d4e1aac3d987a30e9e1cec0cd8d1b214a44861f484709a670284326841f06fa009c20d82bd01ca03e40f2419b80c2066c1e283df1a3d0dce05d8373224234cc7ce511f859644e2699c0bb00f60dcc8908449066a115c22584051a66351c16585da9a670d0c30a86091a5a12f419190e486e701ec15881b90176025403080c70d521ed436386f10e8a0dcc69981ef1f3b12b46944d3386e601ec15880950372018406386a70f661d3c05d86fb21fa34cc5f18f9d20ea34a425e8c3c9a6719340ec852d0a5e430415e85db227211dc1f68d329f3b193405d81d90df614b4297807b056202540dc8061018e1aa43da86f10d4e1ecc3a783350a2a2f8c0f68267080641d47ce911ba12e310283ac1b9012a41d287ec4ad1a69420603085e30ae242046a246fb88ca11a469a437380f60ac404a81b900c2031c35587a30e761aa43da87450de21b1c19a80bb0a2a1bec0f78f8906e60f127c4c3e31a710dce378809500260dcc13385b71f11406606880e305bd07be19a82b1037202540f746fb8ca21bec2f74cd18f9219b2622c52d0a76323a37dc07b056202540dc8061018e1a9c3d9874f0176076432686fb057a334469f84690a5a34e42978c4499a301ec15880950372018406386ab0f461cec35487b50de21b1c05d90cd03361aba37dc3c30176184430486fb1a7e11a4661c2c119a11bee03d82b1012a06e403080c70d561e8c39d86a90f6a1bc436380bb219a066c35782c11a8d1abe03083ff079615c42f18d4687ff11a46a3419b80c20ffa03dc1b9017602540cd83f900f61abc81586fb202a114485246fb88b611346a346af87f242d42268ce080f7193423080a1083e0df41b5802700663ef41a180610df643f4815826f185a0aec06386a70d561ecc3d186930e761abc661807b1989330e03083c507960f7c2bc8cc28df719340ec84610a5a14bc050841f06fa0dac20d842107f242d466c86fb07be1cdc3d9874f08e233820cdc0bb2032066c25686868337446c15c81b90176025403080c70d561e8c39d819b217a337c677908d895a3372677d0bd06e21bee0308ce107ff0f8c1e2419ba2360ae40dc80bb20fe066c1ff80bb0372025437d8be3895a331237dc2b900c2031c5f180db095a01ee04f86ab0f461b9435387b30df61a4c15c81d900c233b41218cef04e209b401781e703ea089465282fb05fe01ec61d816102bd33be15c82d697c7027c1358271095a1a9c3d986fb057233b412182d687ff0ae404a81b900c2031c35587a30dca1cec1e183ff198e42746778243044e004c1e543ff812a018406386ab0f461cec1b883ff078a0f8c66443ff86e2018406386ab0f461cec846419b813e025403080c701760aec82e90eb04d609bc13881e7033612b469486a90f6a19ec35387b30d3e02540308ca517ea00f41ff419b812a018406386a90f6a19ec5f1803d223e331c1b8819aa23f01842bc823f0dd12f8e35487b50cf602540308ca917c60dc401c819aa0ff0ae404a81b900c2031c35587a30e76337c65d907f19ba12f488f507f80c241fa88dc0bb20320d0c30a860919d234fc04f90fd199e446c3438405097a0c8c62382ff033a293288dcce9013e43f46678343185a06e404a8061018e1aac3d1873b223634d425e9075188d446e1b8911b07c6351a88dc0610789302e35587a30dca1a9c3d9869319d2027c87e8ccf068630b40ec806118160aec11f81e900f609bc1128161004a00bc17d82ff02be311a80cc1b9012a076432684690a5a14bc88d90bd059644e466e91332032339c39b83e50f661d3c23b8ce0a0670bfc8195133a24234a4893c44b1a594486229844d1a71446e88d90c0a23f41d4617501988d201841bb837107960f142b883e32032178a88dc469220b184430482c10bc612b42c95075821213b617f90668567441404a81b9066a41d43268fbd2236352c697845b0566018406386a70f661aac3d1873b223e01b435487b50de21d3c15e8d4109da407c2b8823503ce176413344ed814219341b584eca23f352c697845b00c2332c2bc83c8a23719347de8d2f07c63502882c0f11a8143ae15d9104a1c3076481f508d8af20f2a1ffc2fd07fe066a824cd111f1f416c6814d218cd6351a67ad041191d33ce1af8d0c817702ec80146af80c2333c69a8cf51a4a090c01f83df00fd13b620e8375884211ca17ec039015909de8208c8a8177193405d827701423ef4231841b083e34bc210836b06fa348401f83df1a82025403080f1089a0bf415282c105960b346798ccb1a26090c0dc833685fb113407885e30ae211cc7c7901e84ef02ec69d84f1033a02540308d4101e2112c1ba82a505820b2c16682c719e6332c6898ce3048607b40dc80c70d521aac3da87a30de21b9484d8267204209dc2df82fc86eb02ec69d8d410896) (ReplayFast.packedGroup 6 0x1dc32686110c12119423483ff0cee33242cb857915920d1c583410d8372025403d8377021a07640f782c100de43346648ce1056a07b4840437780f60ddc086cd211a81042e086810b1f0d0dde0dc807b012a018423184671a7233246968371056a031c35587a30e760f2c05cc5771a8901ee1bb8be701720ddc0ec864d00f614b4882852f19720f8c39b86fa98171ce4602c7b50e8902e61bb80b917cf112422684510896441480a40b986ee02e48828c2d095a2f9a5fac09f057603925f3d105012a06e403080c70d561e8c39d86fb198a41d42588c3a8e83028420d46fb80c20f8c3a0440d866a214a05cc1b906ee0254030846508d2118461680c70d561e8c39d80b9198a311466340b9812a06e403080c70d521ed43a286f10d4e1ecc34f846108ca038c06b807717ce0f8c37d8d290172103420485bd000e2fd25f3c0950372018406386a90f6a1d1437886c70d4e1ecc349846908ca118403b8c051a5202e45f38408980b02540dc8061018e1aac3d1873b0d521ed43638077180a0cd483c819e980b02540dc8061018e1aac3d1873b181641fc2bc905d0cfe1c9411f8ca886ef02543268377194a32646028d13198234340dd806f1f7a400c0ec82c10bc643342b88d1719ae0fb41578cb499331934227844b19d530166528377180a30b48968c991a3533ce07f80e4993319347de80950372018406386a90f6a1d1403b8c991a4a33cc89481b9012a01dc35487b50d8e12d468c4d2587b201bc04a81b900c2031c35587a30dca1aa43da86c700ee0dac008801307ae067c2b8834f045932663268fbd0d521ed43a286c70d4e1ecc34981b900ee02540308d2522260cd40cf800300fa058464c9129a24a450a64cc1d9199a3262889c64d1f7a33ce35487b50e8a01dc04a8cf31815349635487b50d8e1a9c3d98693037201dc04a81d900c2001c008807d00fe067c0b0823f066a44a4666c0ff03b5301603b81d90c9a07bc16085e300de3ef42b890cd1a4a30146668cbb07da0cd41e88aa0980b06e403b809503b2018432682b5018e1aa43da8745196a0fb469e8ce70812109c19a8c0510a603e40724cb580c2031c35387b30e9e11cc8248247047e34f465a842722123012824c061018e1a9c3d9869300fe00143744d258372025403080071a4a33341f68cbb20920ac406350cd813e09ac84ec2dd01c941260ec80610d4e1ecc349874f00fa11dc0b0852f18e603fc0ee4d25802606e404a8061056a031c37486a9048e08fc3da8d3d196a1b1c37890cd225532961bb8ca51a1a119c8014cf38cd634ec671840921d6109c6004ca586ee018403b8ca5089202540dc8c2d018e33cc8968d1b089241d433584b5188533ce35487b50de21b1c0dc8095202a302c8668cf29a37332c3358cce99e71aa43da87450892034406b8077012a405420484210846109c6928c0900ae02da652c1b90892038c06b809508c6119c6948cc5056a031c35386a90f661ed434f86c70de21d1405c8409000e43345faccdd21d609ac5fa8271015902e615a80d101ae02542108423084e346c5fa90eb00ae33748a280b897cf06e404a8061000e433403f8cdd047e41746524377812a01841e1844d07c60ddc0f78c2d19e6344c0dd8be699e70f0c1bb81ef185a0f8c226809500c206e45f3c0c70d561e8c39d874187860f141e4836b06e244d484e8d3e86ef0ddc6898cc10376400c2268077012a01842318d0f06e21d0439285771a2d1d0639c873b0f6a1e8c3a286ab0812031c21382af17de43ac66b4377889a0f0c04a806103720ddc616846b018e1aac3d1873b0d521ed436386a70f661d3c34981b901a2035c1f1844d00ee02540ec80610c9a0f141e4836b000e004420e807d033e10840b0833508e2302c297857903ba31ca1bbc4630372038c06b83e3089a02540308697018e0ac415a837719760dc4875826b078a2f9c1388741084e444c17e469780c21aa435587b50f461b1c39d83c5017706e403b809500220dc40cf833506ed01de0ec8077017603bc0788d11207e33c2332c4ad1a5909de80182cd0cc902ee03b869704ee02ec80181d90596447c67940bb83b2194482480bb207e17b205dc277017601dc65c504981761a5c88290c084ef09dc8604d1f86d60dc489a8d3899db0b2c676427780ee347c13b9048a13f065484f8c8119870c541b142779a3e076432680bb0d2e14b46998077198609dc6874cc380c21a5c05d864d03b214b429783e3089a330a676c44d0bc615c46765137a082344284bc45b0786018484b836b06e244d484e8f89079144d632690a58142107a84bc45b00c20f2c2bc8cc89a3f1a5c1e18d0383de400a676c7370791330e1b883c50e6f1cdc3d9874f08ed31161f1806106e20f1234bc0bb00f711a480140778176076403d80e701de03a40788cf106e60cd45fe809b00ee19dc23c90a50d2d1b8617f85bd14991a5e33b83430a2a18543048d39212e446c664832305fe441452685bd1a8d19de2328d2c80ef02ec03d80f103b2193403b8c4488f301b415e80e480ef02ec230807686e72ff48758ce083df18443048cc280ef01ec07880e901de030405d806107fe34e46788bfd06e243ac67083350b7a066c3da8739078a01dc4ca419b8d8e1bc43a281ee80f702ec0ec864d06e61184296819b00f611e469990c088f3028432680bb08c2)) (q (ReplayFast.packedGroup 6 0x112460f82c1059e018462882b10d5e031c21386a717b61ecc3498c69221a25f4126807e86e701dc234873708c6112406b8c1f058207643268373198e299463182b5012e13b21b9c07708d21cdc22480d7058207643268373035200bc137841b0562213e15a8cba88370dc404c83e3183e0184823437380ee11a439b8449183e313c15a807b0aee31a205cc07703b202e4129d02518b102e603b81d917c6307c05c807703b2106c129911f204a3182129c2c1183e02e42f1857106e60ac412b807704a60184329864d03de3ef4427809d0136313c6318c690886112c2018247108e0d4c618484f8c9a307c05c81ef1f7a01bc20d82c10bc615c41b982b1012e01dc0ec8061220a039439b8c9901fe031c35387b30e9e213c6638d3d07da32d2427cc1f00ee094c201847307da325a20dc2c1183e02e42f1857106e60ac404b807700c219341e1844d07c607bc5f38737018e213c35386ab0f661e8c3a7873b219e11cc6338d3b0842027420d4c1f80ee07640788be3a04a319205cc07708d21cdc23384630892037406b83730562025c0ec80610c9a031c35587a30d6e02e45fc8be318ca087c0d48c41020604440a58c2297f301dc0ec80610c9a318410f81a9187600bc0818111183a058c0a482fb201d2f8e03b81d900c219344278c63043e06a461e81030222052c60f40b986e6025c158807708d21cdc2248061018e1aa43da867b08ce118c06b8bf917c6332405c8d3897f3025c03b825303b201843268c61198a34a40d481ed080e040c0888015007630725f1c07708d21cdc231844901ae0764326884f18c6331c276c21f035230f408184ec86e701dc0ec8373217a40946284b07a0961a4a1b9c373058201dc0ec864d160e07bc2f1806f07863ef42b890cd216a338465d8ce70132112c15a83ed095a1cdc65a4b0786e60b0403b80d708c611a42338b0714ae299439b82b5017302642248061018e1aac3d1873b109e02e483e4a5780ee07643268c6114ae3372583c07703b219346278a571975299603b81d90c9a318c66f8a57a0f606a2427c07704a6100c3574737837a0704621821f18cd1abe04c83e300c21a5e0638bf90d4d176e66f905d195101ee03080990d0a1c9203bc07b01de03c467890e100ed0ffe397872d06d10dce07480f106e501de0ec807700f603bc07480f10bb61934308860919e234446a38373066a19ac5658d410b7a176469c8ac91f7a11841ff85968cef413c39c45db80f603c407480ef01ce01dc0ec864d19e234445fe837305820cd404d884f01ca11a4233898f00f603c464780770c9a01cc7ee890685670b341af4197a27a295a05dc33505fe291203dd0c103b201ec15e80bb0892065c15981970892114c22c83ff8c9a350469c8d330a59065e224864d089a11442258c99202a14b488f8d331a5102ee03d82bd03b202ec0cb81b9226e427a0cbc0bb19ea065a159c5db2005065e0cb80bb00f60af485e80770566176c6888d2118890c061808ce8856719dc15983ff1a2219ac61543ff9a8e0ace2338d2c832f02ec03d8f8f017601ec15e90bd00ee02540ec80610c9a065c1ff9035018e1aa435587b50f461d1439d8d110d2e30b4159852d1a6629947c4837117c61aba34bc09500f642f415e80bb032e34841ffc0610bc633842b88d111a3e351415883e52111065e05d807b217a025403081970d2e40d40638d110d521ed43a280bb0d2e01ec85e8077012a2c1c159846107fe2f8c69c469788d235020cbc0bb00f642f403b8061032e344405d8d20832f025432684631a72344439b8ce0817701ec15e806d00ee07643268697017606e484f80ff01ca065c42940bb817601ec0ec82bd06bd311685e807703b21934615852d21fa34cc8468335159616f47ce4c2b8c9a34bc6718d4b1f7a0cd46158d3a817702ec801869700f60af485e806d00ee0764326911f1a1a337419a8c8710a633ca616c6ab0f461cec35487b50e8a1b1c03d90bd00ee02540ec80610c9a0acc2968d33078a29940088c84856701dc04a8d4b19c60acc5f18d3a97cf0f8c0ec80610c9a14b42978cec8177400c34b807b057a01b403b81d90ca6193405d8c8101fe039404d80a117de110c687841f884e226a05dc07b057a1a5c2f18571217a01b403b809503b20184326841f01fe0394050885301760d44063441f87c60f0c03b809500c201c4326837718ee031c19a80bb10a62a8420d841f07360fda34bc07b0d2e41048384be386e2449234bc69720052c1e85e8ce308c2299635587a30e7642f46778cde8d2f01ec85e8077012a0184326846908c6119c37d86971a1a33746978d290e6f0cd41588acb018e16e42df86690d521ed4363810b033d1bee0dc81bb1a251a5e04a80610d2e031c37d8737056233e239bc07b217a1bec66a46978df6118c1f1869719f11bee233846900f60af403686090c26177c11c8665861e12fa1bbcc81056231da05dc6ab0f461cec35487b50d8e1c9480f80bb1a1d01ee0ec903f00f508ae11580c6821b0abc810407b80f6344403d810d08920ddc882866508b6351a1bbc64d06ee29946a5845b08ae31e48964377889219340f78fbd1a82115469c410d837201ec04a8061021a0ddc8828c2d018e1aac3d1873b1a8e425c5f1810d00f60ddc0dc809500c2441461680c70d561e8c39d8d47212e145483a911a86ef) (q (ReplayFast.packedGroup 6 0x18240ab832302164174875826f088600740cb817b039208ac05d841b175508ae0cb819d060105ee27780df01c2178c2b88095036a32c40bd8c0104c2405c6658d411a92090403182b501da08aa085c6150c12055c191807b04ee033406c80d300ee194c20281c90216101c19a840d1756012c0a5c14b016d10360e480df01c2178c06680d900ee103417f8b9b0096106e1e8808a881b194c180843f00ae0dcc1f88f90880f072463b410b8ca6110c63b833502160c02202c6150c12055c1918277078601ec03b865303ae10140cb8f8d223a0984025833506023e5c21f44058ca605ec2218407066a101418044078c9a338465d8be9223a109c17f8a7082af01ec13b81c501c2037c2f180cd01b20dcc0ab83d1011d0c063268a4d148a100c520427780f6038468141a9838a3202085cc7301770bfc614407b80f6400a046c66b179501ee03d809f057609bc03b86090c2602ec068846908ce02340858b9e811b01ec05d846708d2034404f82bb04de01dc3048613011a2edc085c10b097d02ee04f82bb04de0094866408d812a023403d809f057609ac138826f21d6417484281ef2266034405d810b060105ee32984430c9a44fc6208bd9084e2abc1a78a70817701dc05d8bc2821700bc01286150c12042c18d817b02bd042e012801d215d02ee03b8bab178e2e9c5c982b50086109c07680a5a11e02b203dc07b200602360528c59037a1cdc0468c24814b06e40db86fb186e023625e81a880f7418c03b810b011a094c03d80a5176e33e464080fd0316076a052c6150c120c8c13b8335014a331c61e8d3f00ca07b408482ff149a176405cd1490459029630a8609064609dc19a80bb01fa0294206833505fe02e48724405832e0986277913f05fe332a052c3350c9a20744108a45149a101405c85bd080e042466781ed20ea053c35c87970d021bd400a8261006e029413880b51811103666783338b7a439205dc07717562e6c3708bd080f7023412986150c12042c191827719ae337c65d8c2f19d20bfc22b807b20ea01dc5d780fd00d2194c67080ed17d2012c05d814b887e0fc404540bb8096026c07e80b680f733a432686110c1233742cb807b14962a04543833309e2199c2dd85b51f0d023630a860902160c8c03b8653058202ec0468c5918c62e7c6278c2518ca01a407e82ff0602119c072809b081a052a05dc10b08360c0403783c308ce12b416086150c120c8c329864d017603f4072809b088613b468791231a22107c5f744ed8c9a0cd4410885310c6211c89f840305fe331a05dc6150c120c8c03b864d17562e6c5db8f8d0175106e16086150c120c8c03b86530c9a2ebc66b8cdf197630bc03480fd05fe0c0423380e5013620ec41b840d8886100c41843018c12184c0d484be84a74354046410ba0060c0403580770582094c07f810b03de178c07284bd0032106c2068b9e883703fc03581730d5d103603b864d1f1a10345db410b84a601dc0858fa7173d076620d815e821711a4129807703b2042c7d38bca83b301dc7d38bc28217119c842844904a60c0413b906309de042c3da86a90e721dac06381d90a3e14bc7cd441b8036434a0ecc4ef08ce42142248077178e2efc1b884ed0a3d042e2778467089201ac3a2810b02e607646888d0d06e21024213841b17dd076623481d882171bc436384ef00ee2eac5db81ed066a042a129cc4904a612d40f74253860209dc831844908d2119c1298c811916324c19a90850ca2194c29f864d09de076456287b50e72321c647837109db11bc1e241d98de21b1c277833503b2042e1308267033e19a42e685bf02150dce03b8ba2860301ac13b906300ee2ebc66f8cbb00ca0dcc674845718ee05cc18084ed018d0c0666f8ce908ae32ec03286ab0f461cec18086b719c513b62768ce0909f05b404346b7897a33741b8807b07950dce03b8baf01fa01ac1608c7702e60dcc0f785e301ca0064357c3d101110dce66f8ce1089632ec0328077175e09dc831846908ce0dcc06384ed81da2fa420dc04b216d0dce66f8cdd06e2314467184ef089601dc5d790630d521ed43a284090846109c66c8be900a242da13bc27705620abc6604277909e335a129d06318ee31242248467210a031c35487b50de21b1c23480d105820b7c138914104c2076600781ed033e331c2778cca835311a40f7407784ee01da05cc0b9188d01de03b90c0834b119c25f40dd812e419a03bc077200502e62de8c2e80f733a42bc8cba80ef01dc0ec825300ee07645f1807b017201dc0a580dd034a07bc0d484ad1931069603b81d9223e11e463082dd034906a6160807b0bc615c405c8c1f00ee076403086150c1207bc03784ad219a1cdc0cb8323043e313c63482b5048e30c206ec3c301ba07ba0a5c6530c9a027404d80a117b6110c20f8c6281bb01dc0ec847901fe0b740d28c4880f701dc304861308d2119c06e807b0296319206ec07708d21cdc233844901ba035c60f82c103b201843268a5718c2025c158821f0352031c61d810302221aac60e87a302c61adc0a48bf905fe331203dc07708d2119c23186090c2601ec631814b843e12fa03dc373217a01dc23487370892037406b8c1f05820764030864d0836087c0d4802f0206044411a85710e4a01ec39e82b10f2e30bc60986b90295106e04c8373217a0f8c03b84690e6e) (ReplayFast.packedGroup 6 0x8ea11bc06d046d08d60368234847301b411c426f813e09ba134c09f04d109ae04f826a84db027c13644ff8c9a13fa280c64d0a01140e326850289fb193427e43d780de0f5a0afc06b02bd02260348088811f01a404740b7813602da05ac09b016915a631085688adf18842b7456d8c4215b2252c6230949022e034808a8b6b187c32541a3813a068a0d3c09d034d14163268504810f0fe4043451f80ee42aa28ec04f1f2113c60288f9689db01b47b9441f80ee2f0a20dc077177d101e03b8bba880b01dc5d843cd80ee2eba1cdc07717550e2e03b8ba686ef01dc5cd430180ee2e5a132c077173d098603b8bce84a701ac0e2817502bd05ae6b981ab1ab9043e0e2806b02d6043a115c1c503b5087e03581c502e6057a0ecce3d035639c20d4c06b038a05cc0ec41978a3a419a0a5c52d090e140a046c76d0e41021e03d870500f60d6c03d86150c120234809831f029603f40cb809f1fd600740ac8086832f052c03d86090c2a023418f81a9208203f40cb41a981fa01ec3048615063e404c830807b03a20afc07e809b01ca012c30a86110c260a5485b808b040a054c01a80b7079a0e6c1c54197a026065c858419b809e3f020cbc04d109d052e0bd808d80f6410415f835f01a60364066808d00f60afc1af80cd01b2034c81386530c2a184430981970296012c8149109011606141028121006a02dc1cd843e829701ec15f835f019a0b7c820814a832f01ec8208372811b43ac7f5801d06e60234043414b8caa0a840278fc1011b0614858407b832e33fc0cb8cf900f6065c0bd819b032a1854304821f063a1a2404e864d011a069c7e380690c2218240178233046e033c165814b0115066e03d8fc700d2194c0cd80cd01160fd421f419780f643740cb419ba04a01ea0cbc07b06e606447e38069010e0334812417b80ee2ed2046c197080630d404682ff197d02360d48a5280f701ec85e808d18c6094c1158c6100ce114c0bd8c4918a6316462b8077173e03ec85e8c510562418c036818b0172021c626801b006e012c0288273018e2f6c62e8c2501d610a40de80a482f7023403d8077173e01b407e8c49080e012c043818b18ad02360468cf9011a01ec1308077176e03ec036818b010e01340258ff9182d052e1f9858c818f01b40e2830f02bd0236860826100f642f403686550c2a182407f814b206a0ddc0468301018e0a8402590d3010e062c18e8d0902f633fa063c0ff057a0b7a046c335037242f483180770c9a2f0c5e88457011a16f4565819b095a1ed45df86a90f2a0dc40638077178e03b45c98bd10b7a218c22b80ff057a01b416f827104ca177437b85710eda08d43a4801d21fe102a180c0b90809052e13080ff00f601b403b83011786101c025814b010d0c0603d826101fe01b41bb8301080e012c043818d04c1101e07f82bd217a195420380b905420b7a203c0ff057a01b430a8609080e007400c900f046a0c74874840d838a0392203c0ff00da0634043440580da1854304804f170e434c18e4301866a08ac1808077177e10141b8822b00ee2efc5e38bcf07c2019c19a82b101fe0af485e90630c02193430882df221209c45d3856b03d61ea437987a30e760f1c2b885e308d23e344c7859d158d101603b8bc701fe194c3268b930886109c4238aaf1f1a0724234847886ef01ec13090bd00ee2ebc1bb804d0096304c0d58be886ef01dc85e8baf01fe01b4043818b19a90cce0f9821c84c343041309002818f1a1c063806710be16f469a42619902322c03d82bd04c211a42f18571045642f4831837301fa0c0416f8271181e0ac419a833306ee323c6438c9701da0dc41f08bdf078e442439c8c6f0f6a07ac37887a886ef0cd41588271060206e406386a70d521ecc3da874f0d8e1bc413287a9001e00140f5819f080602941bb8473190e0f8464b4377995a0a545fe4333845611a403180670f9e30ec0e984788603114c893427787c24222130cc811916400c03d90bd20c60dcc115830118fa0af407e82df04e242f41bb82610df609dc06386a70d521ecc3da874f0d8e1bc41998d4119c213bc19a87a9001e067a199c6fb217a0ccc6718d491a5e0cd43d483e104ca003c2398403033d0cce304861309de19940cb4301857a1124229913084ef323c07e806d01da2f7c0c8902884c3019c643422b88ce447a0ebc069009e022a0d4c347060105ee19a8332811b01dc0464157813e1954826826a80f701ec860414b831633fa05dc6ad018d02e60278f9880f701ec06980df036a02e462c8c63189e026403282b50176094c635905d21d609ac22b8c4d17b609c4021814b014a03b4632414b884e319205dcc4f056a01946318099036a038406f80d30bc631a46328571089602ec82e90eb04de31345ed81e70482052a05dcc6318ca112c06f80e10bc615c463481ef0132313c03b8b9f036a055c07680bb17b5055e62881ed056a019403b8b9f1862031c12086ab18ae31343d1804f1f821b940bc822d05fe30920a5c0ed0dd102e605c807b0c2a18240d4832320d601dc5db81d719f2062c19340bb8096033406c80d30ca6052a05cd00304ee01ec0da80e101be185430485e30ae202ec6638d3d096a0c8c61e82ff0172176c120810b92e625d205cc2ff02120ad403281ed017102ee03d80e101be178c13b80cd01b2034c03b86530c2a))))) (q (q (q (ReplayFast.packedGroup 6 0x191434787b0998f067419d8fcf0e3533162e6883a99830b947ed4cbf8a2e13d265dc0a1013a32e6243850292a700e403e895305f92f6631582eb068a3f92087c171021d21065ec8668904330ac24941718052034c0be815e821f00a4069815f02e2210441080d301aa0d6404d809d021e0d2476a8e4703563a2a0b8ccb5013638dc0d581711cd132d604e8ec299630b0c0fd8234995b0fac126855b135932a68188148994b0af460549b5938a26d41c889a885073fbc33e828305f1080610082030c39326638b87710a65324e04b82a721e9302e0f98234881f114c1b883cb1816103a647c5790791322e20c90a5190f142c5e14c85849e3cca640c2b50382422a63ec1cd034531e6316866e98ef03fc639c1c701c931be07f81c901c91dfe07d877e98d3013c04447c58f8a1e92633c5450ac9317662e832e98cb401c7ba4c5d838e132c0f14c5981ee389a522ca450791315e17d818f064d1bf62de86fc98a7016409e4c4d83e211ca624c6f70d01311e04f82c501c9311608281091c21310e33286949883018c81d4c3d80ba00d2377c1eb04f21bba61dc0fb031a022261bc54f0c76187261ac45b0ae60f1a464c45f186922fe7e58728914b02dc14f48919eee19b242dc50d0cc51f9631b81418ce616d2088c111034504ee0a0801b02751de661b88a510b623243bc84cb117d1de604a8093176e1b643bc86d30eb61b0442d88c90a6e134c26787e5112204ac24c83e902d130de42d84c5119130d61c183d687831b640d843b7876e007c1e04c318ce6198a617c37d077130b617186fb05e530ae37886809853145c2994c258f4e2f422e2c5c90b89216e5e887a70e32216a60fc48109490cf61a3833c983b0ebc2524c1782b2304e31e84be981f18f418e437f8c2e15ac2b4805d06fe0ee2604c3af0ad9300631e815906392ff628a84fe97f31b5c3404bef8a9a00d25f4c65b0bcd2f9e28b84f697c71bc43d7864497bf11f45edc76517b31d6c24a4bd18c4e19125e5cbcb05e92f3e2a6854b00692f2e2fa8644978f120427e4bc3890e13fa42dc095012e216a5dfc2db21392eee88083668f231e4436c81ae976f04c40d84bb58f6e0b94853833e90b7216c5d8c2e5067d2ebe0fa82688b8b026404b85c49757401c3224ba7812a024c0d74ba38e3643dc32245c58a8a171227cc47d09f12e7e16290de9737019439f9087205a422c0058226972f026c07b80e49727006c10c4b878a16140a557c057016d07963a090a506fa0792543c05904392a0654381b715012a1e5438ea9037e3b72543c1bd037207047554a81837606e475c4a6586e20f9452bc3c7148b2c1c03f4a4180c61cd47da814e936f1acc34f497d8c4208724b9c03f01de093c1f5807e90bf00fc1ef83c7160e01f2427c04b016d087e08b821e906314a424384fc903b072c08b81a28f9f15cc2ee47c7890e141c29084fc8f8704443e0c1c303451efe0768045085a02b237ec2730df916162bf85850c391ef62a9861c8efb03fc3be438781be076a1c2c387070a18723ddd10707891ee681782268f6b0afc16f4185809a06123c4c2af03da025c03287888f6705e40cd47ab85820b7a206c06b08191e6e0ea879a8f530db41e247a380ba0ee23cfc38107791e7615485750bb91e6e1668fa08f330b9419c479787ea40323cacfab04390a6614c86628f270dec1dc478f80660eea3c5c65b0bdd1e2687a902d0f1106160c290508de71bcc0db810906411e2611282fb06b11e1e817810c8f0b119c3c0c37b07ad1dfe02790508efb05840ed477786da0f1a3bac1b7021242a23b6c2cd0ed7119c07247679f5e15923aec37b07791bf615381eb0dfa098a3aac64f0e3e0d9a1c0c38106fe18723a6c6e50d011b9e3738fb3029d1d2e31e83228e9318f418d4321a0de053a18cc3190c1e0c823a2c109029d065e0e08196814b024c05246e980ca1ba233cc0670cf11d0e04b87a88e7703c48904737856a41d239ac45520f91cc602c8fb88e5f113480f42fd81260bf203fc06100fd0206030808080fb018403e408380c2020a112c065044902b604980ac84c7025c131419f812a067a1e3c067078d102e04c840a878b019c1e243cb80ce0f2a1e4c067079108a60328228845b0194116422780ca089a0a7c063029d0536031814c8293018c0a4440981321022133c09704cd103e04c840e818f05d406347138f561c4a360c7ab0d811cb63d5877c8cfb1eec33e46d18f761b42333c7a30ccd1b763d186dc8e471ecc4db47218f661d0a38fc72f0e591c36397871e8df71cbc38646d98e5e1b62362c72f0d891bde3bb87748deb1ddc3b346f18eee1d72372c7770e991b5e3bb86d68dc31e743c746df8f3a1e1236dc79d0e951b1e3ce877e8bfb1f1c2fe43798f8e0de235cc7c70f151ade3e387808bab1c8c2ea46af8e461e6a356c7230f111aae39187548d531db43cc46a78eda1e1a344c76d0dbd19963da86648d0f1ed439a46838f6a1b6a327c7c30c9d1a063e0864e8cfb1ee4327467b8f7e193a334c7bd0c9d17f63cf85fc8bab1e4c2ea43798e620de200ac6830029199e33e80148ccb19ec00a4357866a06e41588356821b0194086464b8212018c82b460181ea012c82845db80da403a2dfc0591f7d105e05084168ad718842b545bb80da3dfa119c06d046510660508418883b028420e423b80da) (ReplayFast.packedGroup 6 0x25408481b720853f761b6844d0f7e1a8c84383c48abf173c2af4ebd8af23af236ec6a30dba084a74cc5110949224674c8fdd06623a642628d3b11213de63368f790c893f1e0f490629893312429b4e999d323f740c780691b4e3a647ee818f1f8d3a6674c8fdd031e0f8c1f28f0c9fbb01a47ee8fe31bcd1a2634482129fbb3a641f283e31ebd3d9e08290a89d3b06fc8544e999d3a01bc74c8f5707da3d5274cce991fb93d967b283e907d63dba7b2cf6507da3d9a7eece9d00de3c2c1f68f089d4301bc00b802512fa328a74ec06900de37946d28e99831e35be06c80cb03b535ae30b84a4912301bc0348d6b1d323f747508e9d00d240a46b788911b4540a60348023002e0f748738d78a04b139c809c51108fe1292750ce991ad601bc03490571bc93a768148d709bf70f846fd48918312224274cce9907d63a746b5806f204a01bc8148ea09e9b18e425f4ec784fa02b274cc06f1ad63a747a690291d313a766b5806f204a35ac1ef83e51d8e062474e4ec79ad60f7c1f290131d3935ae6b58023002e418481d8ec7206a01a46ba503b9d8e01a41f183e11af13b1e0378ec7207511d621084749f3b07a41124ec79f3a35aa749c60b097d3a3637d82f89ad701bc0348e8d09463a4c6b54e8d80d23a347638de707ca3d7a763ce8d00d20f8c7638d6a9d1b01bc7638e8ca0f719047f882f4a0f307b43745075855e4242838c7c50ec537b61ac8deca0c708f476a4027804e005c31186210779107e043841e9fbb418c7ee4cf199e243c2835cefb07c63bda7cec4a31f39418e2608ec69f3b06247ce50618946062409c50579bd20f746f1504d8bea0bd2820c7a71fde339a7eecfdd00de40ee0348d711d3e0fb47504fdd9fba0f8c81ac3e51d4d3f760348fdd1ae937ee1ee8dfaa06715142e48560a06315242b5502f83120cc2814c1892025409e15a90328b2b3fbc17c45918b2a182c2c84e939d1a0f947495025a04a0fac1ef8f56a04b3d341f28f52a0430f7c7a84ec78046005c09f4e3b9d8e06ac71d501f8c42198a60ec47f0a22307280bc6391ee54056313866c919b23343b150138046005c09b500f86e21022801c7a71ff33fbc1794cf599ea1d8a6a9cd530356361a0a3c0d9019605840a34feb9f7e37927f2c70721e13f8e03780691bca0f846f44fdd80de01a46bc83e11ae1295e009800514ad3f3e1f18f0a9f8f01bc0348dab07c236927e0c6731a113e9e1cc86870d29051e0ee8fa6828b051c0a290429f7f0f8c1f48f4c9f7304b424c485f86da217a7d8cceb05e53e9e0358fa100d2367a7d0ce6902c63ab2373c6e704593e7601180170279224606c80cb03c51dbe448876e9f2f036c06c806d00d60d7c18c4f9186ca3e3e38f87cc9f1b3fbc17a4ee78aee35926cecd9b048a3672744c247049e3b9a69dc1291a751f2e03680690f9535a67448d69048e39f27c4c53521e13e1e121823f1e2d3dfe00983ca9ee701bc0368f038a92164a667c65f199d3bc6828801d04653b7634c873d07c60f14003807c9dab0aa437446798cf2089a762cfe306cd3afe0f48ebd856e089a75cc04b01ea02223cbc0510f2d3aae7d883d69d53119c1eb4e479de2090c7754cc38592330a71ec1fd046538e6277819e8e8b06dc3a24e3389120e2430e4d4b855e08b26a4c1bd029d104e28584131061351e07a808a9a8b2eec3b14d4188c60e2420c4d3f8cf61b842e04d3d825204c44a04d3b82621f6a69cc6290c8134d623f8d338c7a1872697c04d201934b62a2855e9a53056431e84d11a4134962f985f50f8d348624384fd119212fa68fc1c7188d30be2a485688db715ac2b4805d185d10e62e980ab0cf61b6c21c4d1b8a2e13ca68cc39d075a00d268bc34906cd344e6e08f2907be3caa688cf231e5a16f479a4d0f84463cca686c54907a2164a3dcc7b900fd342631a85b49a0700ac1194cff989214ca66ec50f19b933d63d38fef21e133ce17a8cf18df61ec43224cef8136006404f802b043a0a82676c09b013e0a7a675c6c70e1133a6171812905e9339e17182f499c73e640c28cc899c30d3c1ae43c18782193a66fcfad21c52f665ec87a6996b332419a8cb499bb028404d844299b315142b04cc9813e332466c81ab1cc9336604d809f1c65335e20185c0904b11f424a44258142027428484248fbb04a409887dc8f97398c6b182471ced1f1e24a868f85ea14d637d875e884b1204281416f803200ac10c410f904a1a3c087802901a6057c06a835919ae05bc26982eb01a60324050809d19ba1c3419d819d117a121c3e38b8719b214140f088c1113e1f243e585150cfa1bdc29a84251e05337604e87cd19b222f40ce8ed499b3028404e84870a0a14547f44cd78052034c0af84d3107905be0ba816f1969335604e8ebc999f25f41504ccb8cf61b1c2af4cc9813e027475f468f8d1e2096087834f068e2092532c45314c933162a4861c906f0a84409c01900560872347c68f021e20dc41287550cc2026c04f8cc510260a7c15082cf040e331e1b28cbb8e4e2f667f790e2906f034c06a8359021e00a40af80c901422f6441b87c703c232d40b78ef2996b026c04e887590ea3b125ecc62b05d6050c663468f821e00a4069815f02fa2f640bb868e97b332ec41b43058c560c1243ace6b035638e241bc10f106e050c5ec88748d1f067465a4305860a)) (q (ReplayFast.packedGroup 6 0x3ec67d88cd8a45322fc17a522785f2466e7f786be8ed701bc3b54faf81f6023a510d19b1441319e7d78c66a44b0b2c71e468f85c61a3a911c56900ba08627bdcf7b0c891d062308740a443122430e521f8ec213d2347c12d0d1e209290ecd190ad13ffe02e8fff0771334633e8cd0a437121c30e521988c21062908c5492421485e0968824a42b40ec909c2cb046548461e8903a9f933f243224a17942e174c2e58a26942f2d2c2e68a16a41f11f427a520d82b21d2a7c0c47d1f01482e00e8033077133163108cc496a7193c37d82f30bea2eaa518c47d197d286e51885cb0b9a286a518cb530ba628c2904d2090b3e16844d45209965616ac4e3520785c618ac181520585a60d92901c3af24030df420c51ff9fbe0bd28aac62719e5418683084f488f711ec2fd91549f233e4433751fd84120bca755c54d0a923aaa8aad155094947ee09881aca3f308248d251f78e4e0da28fac12905f147ce13e82f8a3e30df420e4f858ec63e143d385f91ff147be2fa8fb0a26744cc3b1468b86861a2a8f6cef323d73c043358efc92d7083c106896aa3d304a489e51e7857a17a28f2c63b0aa218724b8c20f041a25c28f1c07902d114c623685309fe316944cc4a2b8b9a28aa69cc2f91fe234e28f0c05b0775477e5d591058cd217d488251dd8a9a08542b551db8252474a8ecc20913a5475e094891ca37f17248df51d585c644fa8e9c4c712b1474623185eaa39f142424091cd80ba0164252468b8d1619023c6c5cb0f1946462e491908f1b46843c691c2a397174433e4963841e08344b14d2d9f5e34b28e4c12d0929471e02e83bca38b173434051c38bb218b433651c1825a450a8dfc5cd140d46f633a85e6a377431c8bb51b98c1e18642c651b785a60ffa6fdc0fd1bf546d63478498a36704c486646b78d6e1e928d8c207071a43528c8c67d0f4e46421ffc3ff0c9d2fbe2b7856b07662fba8d7c71f233a0da28d6c5c9200d431e86385eea22344442f751ab8b4639da8d4c6c102d1331631e8cc4870f03fc1c382dea2e745cc7ba51a7859e17aa8d1c5cb2345469617182f29d1b3a3432751a38cf61b848d0519b8b92466a8d0c5470bb217028cfc6730bcd30b6616864ea33b0b3c2f74a21a33a17442e78a20a33b28d42e98b54a33717342e58a1c850b174c05586f90509466605586810dca10da8cbc055016d46562b4821ca3130b8c8c4519386921d528c8c5991a71433632786810df61bc4866518f8b962eaa89ec349227946362e585c916ad462e0988d2522cd462610382f2a30f189c82f518581460a8a8c1d061092d46060988c2aa2ff04c48a14c2b985612628a1cd25228521060988840a2fb11b4624517b8c4e173c5d551798706117c20c517788c6178a8bac5450b923ebc2b0517385c6400a8b8c2cd0bd945be2a285c91a7d45b62a4916b8c7218728b4d14d214927662d5859f13b129361718a4ca2cf44cc32251658166111a8b1c4c7026d45860948e6897770d145dd515f9122225a435c89110d545761a48bbaa2b7224444a5159839a0d7a8abc031003e04f28aac12305e9417e82f8644a2a70cc464f50e58c5e0d2433747a18a8e18a43d090e49fa70d1c3b18fd30f31452e23182c722954546852914f87120df42b44203840607d42b5514d88c6179a8a5c26f006642928a4cfdf0cdd451e1d38c2ea28b072c08b8f7ca28719148a0c7a71fde43cc866513fa0061d8a89ec70719cd413633e86690f4e3f2c82686409c67118c71990a4a273152489c513b89a604ea89cc6330b1944de7e582f8a26716543d3513189161872875d1310bf643aa898c131092d44b6245815b182544ae30b815b024144a60ad912789160482892c5d70bcd2e2e5c585171705448e33985eea2030da488086409863187c6185121803e08723e2c7c50c89171e2a385d90b8d447e1a38ad8a23b036c01a5041a0823dd25ddcbbb1ee9446e1d99113842e15b274ac3a707ed3a467458e950cd63a42886c71b220b3f2c17a50ff8386076a87ec1c301c943ae09882f4a1d3189c5d150d38c16434a873c6271f0943963d38640a1c304c417c50dd8262435624c853505f1434e2a48d20a19b1254830c5fb05e90f0609883c0a00f189c5d54ef1a00e1d8a76ec26f058e17aa763c1c303c13a260788edc9c8f3a247234d0f8b42343a16cc0f305b132060328c80948306fc52047cf88b61f3a633c5c918cd38e60218ec69bf70af47784d3587ca37ea661c1bb1c71323e3118d3498ef116c6474c6b857e31da631c6750bdd1d0e15887428e6b019c39a4c61839e4182628c1d11985313e1a48fe885fb03a417e4609812a193404c8c631f7a318404b8c51217a313c8158c6b0c2218248664d478c9a069c018902301c242940e6807a8097012c6a350cf8af219e25d8c095012e2ec2866c5790b2e1de285bc12305f142d60f98232a1630af411c50af805e006c10e4a5783e608da114ca57045142ae30c8592a13f03bc33cca570cf14276234909783aa14b26a5c1ed1a95424602c813e98cf0e54633508f87c63d92846c63b0a921632594c1311651213e1ca8393134d03d607a884ea113120427f5085839e0442840c61d070241fe2a88034a00b189c802866ca0fb0804137506380920f9c2ad8398a0c3118427d852ca0af007c09b503b8c72163281ac2bd046940a602b80b49fc7) (ReplayFast.packedGroup 6 0x1846bf533b85ce0bd2324c649066135fe03180671afd3726125823d1b914ce60f98a86a48b189c2e89244a5fb4a341be807a86730d3c17583389d873b0c71b4fb784fa03ac7db4f479e8e15dc7934ed3812e02547694a5b952e0d3c52d50cf88b6433a7d3c03f06de10a47d38f8f81d201fa7b8c2c704dd18c6318822325f93db67b68f1f1e8a08f47994f6d9eda092c1208f249edb3c5c1228f1089eb145c7bb876109ea19b27b5c3910abd3cee7c78d169e733cdc79c8f6b0af23dc279bcf6d1e6e15cc79d4f6d8aee15d47b6533782622132761c1ab1d851b76106820913d9010e021827d0dba38e2681cd0301c94cd61278082a66700f403e4239847208d418881fca663045409b4e039c0613bc6ff532f86e2114c1e3532d807201f2994c01b26510cee175833aa657073c0d1501d855a407416c532980620eea92fc0330062497a8cac04f23294c9e0fd82c304653eee0268fbaa64b013409e532381f6078a75fc5751d7e1bac35685ae8dd3003400986e8a53b17342ee51ef86fa48627c2c2cb047128760918cf48be33e142f891ee92cf28744b34a1f889611ca50ed29d144616842d385ab143e287450690c987a218e42a48c2f219240c294ec967098a133c94e50c9875a43242c9529d941a168c2d48a1f253a2872990c54f07a6164a98fc61709fe140c1c49218a35f46bc3af514b88c2105a84fc05d252940ae2bc85751ead3f66154909e866f2e3c2e78b5a8517018419b426ba056452c13586050cba13fa135c5e5058e118c8a5826f04d600cc1458fd908314c7604f809b053a1fba831c42320c54c6e0df8f66a633114c1b883c4a62f06fc0a75307a60e1c9a844c50921114c56077807ea6270b948aa4fcd9f9a06b2988c6d703594c3e3939280a61b18d4440530b868a435a984c0f306d14c1e38c90d6a60b04c4673530385c64baa7b4c3df1ed14c06036806b25ff1864305831e8bfb0b942fe4c43988601fa97ec2eb068a0c0a97dc06f00da01ac31d92bd0c320c8a97cc3ab185d4bde163907ca5eb16249384e89889a3a2216cc2ad05b10e9628883a49c7303ac71c52ad8a0e4ab2979cfbd00f505160318144a0d3018c83452f187d200fc03e51f3809e3fb2140d1f305020a0c8fb51f38cfa19a43938fcb23e60da2977c13121e13fd67fa8fcd21e14bb617292eb825233ca974c47d02563f5e24a8fd71fe94b9e1608c6ea45348a49405111a222179a972c05120194b8e04d80a108894b8604e80a10a054b7e464843ea5bb056c18f52dba4e649da96cc61b181d4b5e19a84ef10a54b5617283470e0d4b4e1ea92d18bbe40ea2f0c5e10bd51836306860f02414b3e2a583a30ad14b362b7856b0a960ee2965cae70bb22ba288ec0d522394b2630c860b06394b1e2c3861ca58b11f424b52c3868e3e2a960c34711e14afe0ea835ea57b18ec2c952bba56a0a7a95cc3450e0d4ade85e92b50b1d080e101826ea56b17841374edda0ba3b72959c54d0ad5488631e9220a5630a8415182db04dd45261a3914921c54abe2d08ae6a55b14845e14fa19f42367a861d0c308094aae17292a4a5530ebc223527f841249fa55ac3a3090612923ccc5d30b9a2ad2338c5f50ce1095e12b8798a26318e4898474d868e49fa219c46d0e9a10ca953d2690bd54a560509294a53f193494f52a5868e0cea951c0c901aa0b7a950c31b241a0cc294fd2731a67121c69945018296140294ecc2f1ffe40c294dd2690bd14a6602e85688f5749a43d552238c3207dc91152978396045c0af4b93805e2e4a94ac37d00694a4e20e854b06fa15b2948c9c304462da2947c2c504dd4a3689a807a8e0f1c1c179528b863605f4191528982b23fdc6079287859208d2942c2cd0bc54a0e23283d6a5030d1c1b3527f99764812835d06b1b3d49b675485ea9bb722446ed87fa93af26cc4eb846d137d496631d92730c393e1e92c926c930f0d1c51f410b930e042a6edcddb1b5e3e1c788527d8412438a93dcb01068e2b0a93cc3e107da379293bc63d226149ce176927286130c2430e5275896e12ac30e5269819e03442f14ddba4d2376a939c2ef0069261e1a4834f130d49c616582348e2b1c5403d4f7b8c4e3dea7bcc6271ef13eb687185cb1f5949be198817aa4db2a6c1a78a5ea4d711b429b5269849208f46e052679bd23d141218f32a4cb18f424582ef0c391d2e84e852d03a61d2a7fbc63d1fed498e0ac8318a4c3305c2734ddb9e4a3e1c6ed525f85e20e0292ec05b0279496e547834f14a949661a48347149d495e0ae8c12a4ab2c2c28b8b0e822b044c08a861ca4a711a4233912ca4a30bbc18d5249a4923c941238ddaa49f2204926c7f70b4221e25eccbd90ec53f7e7ef90e49f8b088c7e2524b8a4e057425f5249848a093c6e044119f3e07942088fa8a43f11f490f52478c72163a922c20f1f09490e198831ea4830afc1b0523f864e16d290fd21f0f6d48f67c7866ea3df47bc2b0523b8c72187483fc54f20fd0e961d2843ea4730e7c25245658ba215923e2c6270f89159610786690e5a3f2c17c82f3024617e42b284a4a46f17442e48a3aa46b03cc2395233841e2d4a390c7210d3d289e2e885c9144d48c63398633245f0c942da44f58be613d2916c12d219948ae0968e8c8acb0e342b2476f8ede14ca7efcfdf23494416882869099b308348d28ceb19b1))) (q (q (ReplayFast.packedGroup 6 0x204412886ed1fde438c4344279a11a17946178549257a18ec2b880d70142026c048802d0052006404f809d0b6a0c941858307251a331424d813d0fba35b46a68d671ae235cc6b08d7503720ac42298371029505be12d863b01a6032404d8029013e30bc818820702de0a7c32d8655081e16d48858325060e076c662849b04f1103e43492d5110509e63ee8d6284b7096c00c809b013e00ac81885ef0cb60a7c10c425b8416233c06480190116451c44f85cb059e21a49618882821f02a408780d701aa034c01080c91a063c0c2c8863304b505c66e985771b79043e054827901ae035408785e302e244e213cc0c90032022c82884e5065203540698359005608ec41e888310d2232c1a28f4684ef38ec737425f9bbe15dc6df417181aa035c2f1802b0476381c2bb817084b7175c12d425d8c1e42aa12dc83d0c5e21a491e8882830338542ad8e20815302a40c0820b8192006404584e520a106064678811118a026c04f886911060d1c4098181053a206c169820b04b63c520c0c883059e233c2e48f8a815302a406a80d3030221741af887b068e035400c802b046a202c10e8dc3048236c20c0c0a9083615dc0c0859d01aa034c015835f046a1fd46ad8dc283030354069802b10b20d7c43b8347046a370a0b8c0d501ae178c06a802b047602846e3809f04ba372c2b988c6821f0354015823b01a60d84087883b118e218c2bb834f1b85043e08780d5005608ec06b809f0bc605c40c0825d0aee20e41a7885c84bb36f42de8dca8303373c2de8df482e30354015823b014237bc6c08dc71e6e0bfc41c40a9815205ae06a80d306bd051625183bc815315c420d80a10136024404f809d1b1209e46c8817104ba051454080a91a9e35ec6c28d81056211641b88d830297019c0768276828b09e46c8817104ba035c016928d01a6028404d8019013e02740b584250302103c6aa8dd504be052c28584cf077e05146eb425f813e02846ea809b1aaa00b400c84df077a097c6e8440f82d61094050809b005a006404e83351aa2364c20784df077a363c12fc4411a6a097a207c09d01a6032426981dd1b0d06060b5842501ae00b494680d30142006404e840f0296142c26783bf0301103e212802d0032137c1de81819a6a210a0b5c0d701a6132c29640a984f236440b8825d0ae2026c014809f013a02a46af8d971bb20cd4158816b0e72424c3778db7035636a40c08d7682d70284704837108a60f2a054c571014200b400c809f013a11640548d931baa0cd4158816b07960f241b683d91bf213141de416b813a02846c98109013e375404d8d5d0e721cf48498fb30dde3a746da816b02c21cc2054c5710136027439a8739209e103c0548d51066a0424661440f8e6a1cf47d9809f013a362c0848745069e19da054c5710e6a421c22c81bd00ce024404e82b10152422c0768d9484bb15c4050809b0122027c04e8d591bde36346e7825d1afa02a46f9425d814237bc04d8d59005a006412e84df09ae0ef469a8deb0882097e214888484bb02846f7809b1ab2035c016928d01a6006404e814b0a5a142c21284cf077e37c40a2cd35084e2212054c1b702120dc422984ef14821cd420787390e7a413c6028fb319861024854825d04be029c05481449b2318cc0a042798c66050406980c9003200ac192821d04f2356c42c87f50b52083442184df03c636626adc0190056087404f809d068e21dc3fc820d1ab509e600c802b043a027c04d8d591b9e36c413c8d911b62034c1258ddd199a36826c8c8070ff24c742ac82cf1f1536264628019013e00ac04e8869102208741068db11ab7362419a8dac8cef027c04e8d8b1bb21cd433b8cc288374d946ad88cf014237fc462841b19ba380c44f933d11320e446fb4d5b8c66050404d80d30032027c0158d91064a08746d98d5b053a33346d24d5b8136356c04f8dd304f24a8c3f7824b1bbd36462b880d5005608cc6e2801926c6027c6e982411b22425483a4d91813e374c0f6809d1b22026c6ad80d501a609e43a18deca6cb4d9c9b593650b3a166c26787fca6cb035400c802b26ca201a9b5c8c50b3a204299ec02d0032227c1df8403084a22f2701c02d0032337499e83f68837231420d80d701a602840168019013a380c0a5852d0a16109444f83bf115e0e546fb4e03813a36440508e03117a4da624385049c0f381c2ba8dc4a6cf202c06a801900564d9611a8dc504824d8e10e8db2a273027c6e980a11bfe381c2de88cf2272231a9b0c6610cb60e9c223856f26bf40e42f74d6b8a220ebc6b58c08a657172c33e4cd98b923362246c031091a2e1c99584fc8be3169c2f8535d83221e5a889c3b522254d6e15080f9016d48f61a3923d2501049e174812705e94d661a3930725014d565e693551a854d3e1f583ed07ca34749a78d2aa6af188c09888f6a6ab0f8c698414d820a05328ecc3291a0d28be21d8aae92d725ac8ec8a2ea6a717e417953518262251a583cb0726314d3e02e9344a69b412c399534b837a3d9a665c54319954d2607892f0a68f187c3118131165d34b62e48d2ca68b1884311875ca68704c45bb501d81e640729a0c4bf09863aa2858c20d17b13e167c290b10bd14cfe7998eb705fe3d22842d08509f909a610082688f1f00743c745f1841a17c296dd2db00694b9e23492e6a67b0efc26a83ba9aff) (ReplayFast.packedGroup 6 0x19ba33bc0210b42052c40681d90b3e1ff416f87ff0bab100c8d1450188fe45aa1d2c3471085052e01083a50b4e052c3f792330b92174440c414b8296008413883a50b4e0064015821d263a0b3c40687f50b924b0a1d2c87710b2201c00c802b043a076404d809f068e49fc40b829d059e0674983836484f7210c8a3885c84bf21bc43d914710d9082e426933725890766014801903b204fc01084250a0210940ec8123074a226c45d85cb0416081c746420b884a0084818856f116e0eac13d41d981a603240ec825f041607821d2c021014210d41d288b50b4a222a12fc25f03b2034c06484c103c1097e010917f114107660ec802104be140645a85a71005097e0ec825f098e22ec28088a084f7167c44541d983b209ea280c1310a0107660ec8021084a45fc01088010b42229a0ecc4252062081c2ea8cc903b214042dc813119be21322eac021084a462c456427b84f6076466480210b7216f4050809d0cfa1f2424385050a2a4052215c1311fb509ee01088c30b4e20320a5c14b0041097e12f8021014200a400c8685084a04dc0ec827b0dca10d41d287e10b4a1f5a13dc12900420064014813704be076466480c9013619dc8ef8e1304f610ac37785d50d4a0bf48288d628ddf006401585550ab208747304677825219dc01046e58fbe1f6420187e883b3028404d809d03b23b22280c5011992035c06a85bd0b7239e43348fcb05f2081c81885e28d0b008412f87dd0d0a450c4564685803200a409e87dd0cef140466485b923bd1406050809b013a076472e4437985e46c481844358a220ebc971441b90a6211c2018862881f0864818425f81a603240ed42518b9620820a5c8770b4e1fe209ccf3b189d008601081390296097c45e414b827209440a580d301920774010840f0fda00a400c809d026e04a472b440f8fda034c06481dd081e00a400c84ef026e04a42568e74881f028404d802900320274764813703b10946263825085bf028404d83a70881094609c80210296097c12842798c9a035c06980a1013a140212fc4ad014202749b44251919e230406b80d3117a14b44578517014202741288869033a3b7c2dc921e84a3026c0148019013e02747688e45035604fc742413989a613140a58019005204e43ee82510192034c0f0802101aa028404e84a9095a14141af825e84ef0ac4834425f814202747358e751cae4b5c738425b848e093c73e425181a603240f08cc88297132c0a5420b813a4ab20a5c20b0296206c66e889f119e008404e83d1255a226445e84030b9602ac8e286e5086a0f9c21b414b99ba227c46788830b9621a41a3814a8417035c0b8c675222105ae01c85b31f1e1ab434e414b8136027c7c58cdf059e081c14e414182c63a2a054c2e5245101de1f28f64804302a403b80d3013600a400c809f005605c401086370282091c126816b041633b43398c31054216d410e8325199a04dc0a582510fba398a128c141048e008431b816b041633b433985b5064a01dc0698ccd003200a409b824d186200ac04f809b054208740a58cd51e06106c04e842509b609dc0ce83e51115052e00c8029026e0354050809b012200ac04e8235061e0c2c2b88c2f071a127c3ee8251199232d47088e5d1cb2397c72d8e5308a60dc40de82b10295094686a884c8417050401080c901aa0b7c126824f00c2028404d80910032027c015809d0432082c78b8f1d1d9a3c6c71f8f15046a0c3c185845306e20f9407485711d623c641e381b705621a120b5c141049a093c010863701aa032400c809f0056027432d85b5064a05ac12882df0432082c7668f1506160cd478c42518c6e196c2da8325049e034c064809b0052006404e813703b609441498e671c6a06ac760425181a603240ed8019005204dc126809b013a38bc75d81ab1cc105ae126824f01a60324014801902d61f4c09b81db0252399c1498e6082d70934127806101aa0324050809b0122006404f802b013a0b7c10c820b1d9a3c6c71f8f151e3a0c3c185845306e203a401c8eb11e32218c0db8109102a0ac412c9042828305ac010863702821fd40148019064a04dc3e880d30192027c04e812903b6395c73283351cd5008606a80d31f8200843fc87f3064e09441b08349013602740c7887484a306241934021848e3f0401080d301ae032406a8d0301360c9c0c4818f04a1082e06a80c9003200ac16f8219048e093c1268f0e82e321a440880a9049a093c441816f99760da2087c6a3210e4c62054c0d5005602a40b7810f046a448c465881110d2168c44c817104b63db410388cf0136006404f802b04320a7c9b08fad113d05c60b7810f2246232c408802b01aa08d412f8dc9081d043e0b7810f01a600a400c81710c6e082c33985b5064a333409b82790fce17960948d6284f3006401481370056035411a8278883721743fa85a3099e210a0b8c86902e2106c198417190220b3c0b7888301aa05c4465802b046a02742f28f2b1dae090419a8cc68bcb035c06a85730aee178c79a441b82de0354465802b046a096c0c4841a89bf081c66f441b82de232c0c78279813602746a98ee704ed096e064809b003202747cc818504ee15dc128ccd51cc606ac718417182de232c01580d5046a032400c809f02e2338c79185771e7d05be0549031040e043c2a492bd02de0b3c12d822104f2)) (q (ReplayFast.packedGroup 6 0x205c14a828d193a025c04d87fd00c2054431182db10a6304401d886f003a02cc02b8ca106de119c97392f519662e5c6578c9b107606d422782af20350dbe64e8cb722f21144653836f0ea121be14a82dd016e32cc42c806f10ba205c14a809b0ffa054432b886f0bce113c9738cae90b3217440b829500e2054431182dd19460f8c659887507ee2164410c6210c464d1c59485a7104121d61f1844d052a015c557886f8c461084239813f0ea63044856803b10751d4621188370b7a1d44602840a90bb0a546554817852a03c465547fd85b61ff40748c6d22122f723fec603102e21746368c830512202c310861f0c4609c402e83bf08422f743fe895290c7016c09f485d852a31b240bc2db04e2205a42ccc1110a7014c09f48378846287a40bc03f0c3e31b4646910907d22f743df86a3215a01f43fec1610ff9084e15b82472091060e310865f05ba2efc5fa809b106d054630f8151205e054463d81830c4604ea0d2c161027505460118029005e17fc303861f0c0a0b7416d8151066220640d28817024230cc10980e5039a0c7467b823326ae0bfc65e4213834a084c30f8151066218848578c9f1a0203c4018801b0c46214c1de8cfb195a341a40bc61f02a20cc463d81c502a20b740ed41a58426187c0a8833110320b740b18c33045631ea0a8c621215e181c30281a502a204840e18c6d042600f440b48398102093464a4817805e0694303860502a204840e685ff0c3e084c03881c303260ca419182fb039e06d40b081030cba195c31188470a7e20e493083d9102e01f46548c3e90734bd42f34817834a181c30281510242084c0e181cf05ba0f6440b41a582aa18140118029177e17fc32b82dd107206942f34853842600f422480710062006c31086570c460f64429807d0d3a1aac2398421077e0fda429c4670bcd211e0788843991a063c68048198c3e0cc460a46838262236a109c2dd0036210c109801b09a2022a109cbc50c461884109801b00620ef45d082dd1086060c40c421397420b7400d8843108e054c5cc806305f618848578ba502c2040c0118029005e195c1388bb900922f342f3855b25ce2f240df81490d6a1a8434187bf17220a345d6809703d61994109836d04822ef497a8ba8908f187c1948bb29087414440a48178c4242bc421803d102d210e0788621215e211c34e86ab10863242423c83b1929210e2278031003618843118473084202dc1df8bdd085a320a41dc61f00fa01fc0b0824d22a520e601180290c0e195c3028fa303a6073c09048198c0e181408381c503860482400d11508e51fd62138c88820f076c27081e0804f195c2f386210c460b7401383b703b220041de803300620df44be813f268a00b401984210cae179c301861f05ba0b6c0838bbf0892177c11a87f510721ffc07884730ea642b4999807d102f00ec60847f58c462f345de8b95175215dc3fa41078cba110c146836b006200b401984210cae179c30186210c460b7416d848d034e205c0838bcd172a2f045ce8bc9268e2ca427785a71355041e030883901e220646988d271836317c66d8ca3013200ec08381eb049a310a41cc6231a8632ac610824d104304c44d4481981c2195c078844d08e61d4c843872f0ae2444240bc1b50f364b9c0e98d7f1742206440b8d4319ca3b4c68a80f1089a0ac434b48199a56349c61c8c1b18be342c66d8ca301e2112c01d82b103d63f8a40bcc8d01e211342398753210e1cbc2b88577046a31c2400c6230c420edc32f801d00ba02cc7b882a08c070b741ec8801102e180c6a18d1d1a560f940ec8bc49007188432f86230542202c8e346039032200c40b880107b2197c32b85e7178a34749a788070c060a8240dc331181d20664008d42902f187c40b83eb10320cc40c78c949033205c1f58d06902f20044018bc4902b187c1988bb2901b187c8ec480b8066007c667480387b2200412f8d0090030f6440083e707d22f3412f8d0690030f64400804b1006201c69183ed1771201e02b934490074d541f083ed177920061ec865d0c42197c31182db10060edc400844305420df41de801d04dd180e30185ff06f64d14754801d256d200e1ec8d2307da2ee412f8cfa900319743108623076e0174221837d07791ffe0b081db0ffb0cc463d47f98ff23c7c799823f1bd11fe63fc8247048236ba3fccf11049a37023fac13116551fce92492668fdf4b0447947ed9c8e36746d547e98482091c6dd47e78fce3b841238d988fcf09341208d9a8fc311f45ed84f28fbf0d1c1a48a468fb318b491e47d38a5a09e407247358c3e08e2377c4d3064d096e6b4825b1af2090c74146e5823a068a12dc25b048a3592342c235064519de1a4898689bf258c4cf440f8c6e48ba13dc3e307b637f212fc0fd0322023a105c0fd03b30144045414b803200ac2074021829619dc0ec802110161fe481882070d0a1fd2010c021029619dc0ec85ab04be218c421885d04f630bc423838d0756172c34086f10415097e01085ab0cee052c0ec84df0dde172c12f86e505bf224c16f889c8ddf21fc46386e5a062081c342c19d2205137e0a586770d0a231c26f90308d0b0354069835f03b200842d587b7214e1d8433e87c90cee052c313819d0d0a1b9443d886d25f221c2372c0a1013a0d1c19e866f0b7a3b6a342cf8109f2097c1a3833d0b7a) (q (ReplayFast.packedGroup 6 0xf403f869b0e021a4c82588430ae221fc445ce2d08c64c64712487f9c36092407982ad19620b5c1398e1890871c947128463108638b243dc0fb18b2353442e8249007a21d2429c1c719991a9e00d8c3a8b5b0db442e844d078a156c024836d0e721a1c83185ad1c4916be126824b1a9a09ac70d45ada20e1a7439f86a710ba21d46a685ad04d6118c70d88530b5d21d6078807e90a715cc71685771c2e0b2c03691070d3a421c010844d00ce03cc4b988531a9a03ec07281b5038e422c1558e1e84d713c4710818d0336385402485ad00d20084973836d10ba11340338ccd038607147088e0f012a04241e287390d0e199483181eb1c4a09ac70c45ad89e238841b6818d10ba38b416c8573186a386c39f819b0d4e06042d6863f06623872437c18b1c3911de079847690bb0f8c1ed8d4d10b313c471048538ae2026471280971c320b6471682c722ed211e1878e1c90870f8c22d83c890730c2c70e4821812e41e240cc0b91c39205e1228e2a902b0b64715480d83223872405c0f3056e090c1f190ce8feb384c3cec1c91c511abe2ba824520ea1bac357879d0b7a1fd4712480781f6384a3cec79d1007116c22e8e230f7312b471442138aea1ee410947ff98b2384a3face2705b2388c7de87ff0fea387a3ffc1c1037238a427d8e108feb389c16c8e230fea38440db81bb0ffb383c25e8e288feb13ec71481bf1c1e045c63e47cf8a3611da3dcc00100161ee237fc099089641221e3c2531c390b6637f83c70f9e0b621e3c3c70f9f093c1258d4d0b63387470a80b91c250f1e37f857307c20ab4079844d00ce0b5c3fa83c70e7e421c35386a90ea616bc2d887cf253a11dc8e587b70f921ae42e2908b069a146c7f947f5855a03cc37f82d70ae60f842268067001a0f2439f90870d4e1aa43a9908b0b624a7423b834d0a36426237fc57307c2113437f908707911ece0be8e1c84a7384c1298175022e38440dc8e1f202231723a8ce2b048238543d98e1c82f305e470e474f8af20db422d83ca8de7481445f91fc8d4b11fc9a0465da23e2c52301cafb068e2af2270c4e114b20d3c54a44e186920d1c524447394b60d241a38a4a866712cc199436f8de61d0a199c4a90c3909de267818589a20cc20bfc027225d05ce0988b0082a349cc60741079d8639a2013c027020e20545d0818f004e2ecc083c65d0c42187c083832918f606342788dfb0efe18043a88859102e203465e8d01088e156c120842d1371041e08381510cba18843118c7b182a05cc64f818d09e2180442c88171a0e3404223855b085a2d24096893482e717fc303819b009e05dc0b9831e82a3054431182dd030a4c940bf8c7a83070f3c96841778c420cca083c61f03220cc2013c1770c3e0ca41b7830b04ee0bec1988161020e0a34013803d18ea31c411f810d20a61a4c0c1436f84ee187c0bb832905f60cc40b08027007a05f40c48c7f181a309c0de810502923ecc34c8603107109de30f8177031e0cc2115c09704ed05de083802702a2188c16e8c7b10a605dc40c822b1866077c0b18d0101e20dba0bbcc7b02ee188c0a8810718f6214c1468cd3004e0b742394475803a02da239cc15186607ac04b816100c209c4680884706de078476381b50392071c62a8d0519ee113c15890bb0e850dbe297853b1a0a113c23986930e9e11d41b744739a0a06fc3598f6686df1884311933325e20f641db8cfa8307180c0404107820e2fac42c818f17b9041e08380f10c06009c01e818300fa1a54350815104e2254c3df8421084e11cc16e81830c0609c408380f1004e00f403e86950d421efc4a9815106de108432e8605031e1fd41df8c8288e719743028cfb19fa0efe1be880686df187c3118331027620640d58c7b21fe31520c1c2dd0c3e058419886230ffe04ec40c816318f6071461941078c06187c31182dd10860cc4083813b1031041e5f58d070356208463d8c550386041a013c603100603c41b780270512202c31088130ffa0b6c270885902c21a940c18bf125e21a7435584730892113c2268bff1d4231ba0c1c4e10cae179c1b780270c42017410e81f317ca200c32e86230512202c1df8443004a21640b080f110261ff416e82db08c6300c206818318d6091c5eb81b5204e2fb2352c6210c461084352805d077d1a96210816101e22fc421192f117ee1a4c352883b88c61062352d04b180e45e422887a917e51386401836f004e0a24405862110261ff40a8862305ba0b6c138885d0d4a10b440b9091183206ac62d8d231d8e138441048178c3e20ea352c0f10c3e188c4a982fd02c21a941988c53102d217607886210c3e188c02e83bf0842254c17e81610d4a0cc492e881790321aac0b1847318661124206480386de009c144880b0c42188c138885d102e200c02e83d9077e10845fd80e912a5205e301836f17f6217413880e9102e254a42ec61f02c20cc4680481786de205c5fd48598c3e0cc45f5481788420dbc01382891016054440b8d370852347241dc33119f5205e32e8605100f106490c841d01c2068c27f402799560dbc5f080390c0603a43a8816100fa1a74355827112a610843fe86210c460b74213842d194e32841be8027077e328c02d844d182211dc0d5852f1d8e312a3a8c61f22a5009e1f7802686df0a5442e885906de0f641f4880719410dbe42c806f10ba) (ReplayFast.packedGroup 6 0xac4845908721ea40b425a8e230af23dfc75e41bb822e38440dd82b88d9721748678d4c82ab06040aa8e1f02b60d8215cc4b11c51055608b8e11020600bc0aa88590d960ae42348463111638a215cc8590d9605543bf81171c220ae470b811b023200a40178bd517a622d42b885851c4638ac45e874f03720ac40818031066a2084461c19f08a6230627490a51c4922f60c08245048e386c4508d4c916b178c0aa488b9c4a330c19a874e90df429420c850b09fd21663bf81171c2206e415c8e1700ca025415880bb0fea38a442c844d097a388a42cc1171c2206e404a82b10572385c032877f017600a401181810892211e3ff80e48feb113c713415582aa1dfe37f8e268e9f09bc70c41559c5a045c70881b90572385c0328095056219fc845908702aa12d4711874f18ee38841ec92e5116a353233fc119022e117422d8e290972388a15cc8470571162e2c1858b0c390f1e5e98bd5101a38b422d8571012a38ac1f283c70cfd0c5e0178234857300bc11942b18fea0a9401782330fea0ac471682b90b590b5e3bf814e85631fd41528103005e0b5c233846908c6389c7118e291c4a0ac411d82fb06c60c5c70793170eff3ed498c4317805e1fd415282b104762f545e9811b062e0c5470f92f70efd0d8e1f1888b1a990ac616b857108c638942348e2908ce388c3fa82a5020600bc0c0826f1c320ac470f836318a20bec40cca411c1d0b5e3fa82a5004600a4017818101ca09bc70c82b11c3e08d416b88ac901b160496347f59c2e0abc70c82a5005e09ba3e7c4631915094e0e08253061a387a115c575056e091c11386eb0d5608aa3cec5bd1c311dfe1588e188edb090c98a427382c2078a063c0c71c39060632581811c4e084e1f68e2a8303389c0c0844f0fe906d62568e228303384c71386ff042609cc70b81b50302070c0e38d4d1c22387c04a82b520921cbe1238e2a8dff03c432542138c9615c41398e17036a038406f8e2b0426178c71646af87b61ea2109c247056e084a077c0ef0c97384c05c8d4c84e71abc13945ad9072387a139c2730b5a38b2139ce0f01be192c11982fb0352353470981c30392071c7088c451c52387c13993168c97033400e876d1a9a384c3ce81f31c2a00f40fd8e19012e192c0da8e13038e387c1588e2b1c4e0fb4078844f051509ce35a86bd2126441c37f81e703e607ec70a8e190e8609c41398fd11c351bfe11a92f50ae2388c715845907ca0f22325c0cd01be1bfc707872f0c961dfc119801d02f305e4828477f8dfe224a397c6ff1c1e033406f81610e5e3534828801d108e08ca397c6ff1c1e037c70e872f061e42d237fc0df0efe0bec0d48d4d0c9616b403c8e2d1c261cbc0e181c903e6302c6228e2925ea15c4711931708b21bfa3bfc0cd01be08cc00e81f30efe0584828872f1a991dfe0d4864a8edb2034828464b9c5635340da80df17aa2f4c3b6824d049e38a470a8e1d1c3642d4187830b060e0bec1888e0f1c3e384c0e18fd11c223114144864b1c321ad419a904f1986067c3358e2509d238cc716476d8392384a397ce15049a38aa37fc6bd220e0f22357c1c51c2516be25a8e228b5b384c0e38e1f039210363358e28801b003470c83cb0ae232c21b7d327012e3862135c2fb04650906037802101ca311c16482bf1c32385c70d809703da1db407786af1da908ae15b82470892119422f8e291c4e38941f680f10f9e1bfa041c8431c3501c617d807100ce113407880830d2642b4825905304d605f470782291c2e0c2c6588e1f04823862114c3e5048e15dc114408387c603c40b0933501064ccc70d82471c2a385c0f98759061e08ac707426b889a35342b89082845703c415e83e1004201b40b0844d05f60c2c1888307046a387c2b881bd10be38841158e1526661a4c82586b30e5e00440a4422b837a2f545e9889b00ba0864081828904563862120c1bd113906a605c8e12831703fc20640b984d638740c58e231c5602e470a85af1c4d062e07d8e1d03160fcc04741819c2e38ac07d81a91c5a0dbc70d886f0336023c8288e1507b2014412081811d7d06a670b81a91c360dbe715824504d738ac07d818d011e1dfc71383f31c2a16b471141a99c2e06a417d80691c56008416080fb1fa209c4713826b1c46119c40c8c6b1142103470c8e1f0386383c0f6836e835301a47158021058206a47078fd104e2389c1358e2308ce206463588a11c32387c0e181ed05fe0dbe1b78e108b5b16b442c48a787b20fac1eb837b1c41206623380fb00d2027c68f82c71c3e039420682b50386383c70882ff0e8a1aec816881903d2229c112476d804215dc2ba8e230eda38b240cc8191c2922ee716866b0f7108b60de806305fe1b9c84590672166003c11646e78012002c3734807854a0af415f8e171c3e07b417f8701845a40dc3a2469b9c1e0c5470f42d785ae201c6a642d78b12388c71580e7007a0f94126807f0d36210c3808e1b054e09cc16b484381fe384a10fc1bf0376383c7088e13043e210c6a644eda09620e42dd84ed1c4615c445bc3c9116b0f9471548ad9c3a3fec70a48a7848238aa450c06901fa039244ec0970562422a44dc3811879224e70e830f1c1d222e1ed8e2100a20f64406900c90ff15dc715484390ba386c0798249007a01fc349904b1086385c405888a9087217470d80f30492)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xc4c40c419f835235340c08c8106ae08a20bec05120a1040e22683db0eed03761678e2d08c638942348e2906c60dc404c80670dfe11240f981fb1c2a38641539047017a087a060ce1b01de119c22f8e2d1c4a08d40f981fb1c2a386412586fc817b06fc0e0869a81732f545e984a904723872046c181078d01ce0be815f095612dc184400da0964c62002c031000a388c0468e11001a112422c84531c52389427d90a4801b008c0148181001a38a403980c11c5a11a407287ff1c26001471180bd1c2e21740148023018238b40068e2925ce386c06e80b91a9a21fc7ec40dd818238b405e8e17001a38a401180291c2602e49738d4d0486386a060ce1301ba01cc0068e290046030470d8e27017a385c15880051c4615e401480b918de21746a68461203231dc11f8e250e7e385435482890f3a177206ece27000a388c05e8e170efe0ac470980b90d9503060028e23017a385c70980b91a9a202c7134073817a385c0028e2300e6383c158877f018238b42bc822d1c3e0afc70d88151c4d030605e8e1700e6383c1588103059a0b1c70f8e19037a0bfc06e40bd9c2602e46a680c10ae201cc7078063017a0af470d80ef05620b0c70c80970592387c0de908b210e001445b8e22818302f415e8e1b01de01cc70782c91c3e06f41618e19012e067a05ece27000a388c0398e0f020600bc0d48d4d07c60c5c2b883c90e7a3ecc11982fb1a9216b205dc52f08e1003601780bb1c2e0034164826b0176385c0398e0f037e0ac4081877f20ce025c85e8e18801b387c0028e23020601cc70780bd262e1af4883906f0176385c0df806305621dfc833889d001902f605d8e1705f601cc0028515011a384408f802f1e9a08da05dce130176386c0028e23018238b42bc822700e6383c0df82b1030206ec05e86e7045a0d5e17d83591c3d089e0398e0f02060aec15f8e191c3e0bfc22e931683771dfc05d8e1b00e6383c0df82b1020606043be8c40818302ec70d80731c1e06fc158810303020b043bf80c1188205e60b08175999a384a060c02f012e1d3a05dc64b01de01cc70781bf000a388c158824310fe2e6c37483ca811b02340608e2d004600a40c082c10efe06ec0608e2d00e6383c0db8095000a388c03182b10892118c3588e251c4e441c1b88363078902360398e0f0176385c0ba82ff1c3e0bec70d808d08a905d670d808d000a388c01180290302089c70d80ef06ad023607780c11c5a02ec70b80731c1e06dc0028e230562040c01880e3059a0b1c70f8e1905fe0cd404688c306ad030605d8e1700e6383c0db8095000a388c158857908b605d425e8e1b01de16c40bc8d4d05fe030470f44bd82ea001471180bb1c2e15e40398e0f0576201c70c41758efe01cc70780bb1c2e05e417f8e1f02ea11560c0836082f3001422a8e2282eb0014711845b00e6383c0db80950562040c17d877f20cd02ee01780bb02ea03bc81a8e1a82eb065405d8175005e05e41ab4175800a388c039802f08b638b416581750475115622d835780e6383c04a81b702060ac483340bb832a00147118073004600a40c08357059602ec113c449089a211a05dc073000a06541ab82cb0efe383c0db809500c60ac405d8fb3044e1d121abc60d2372163430b812081830afc1628e1b1c3203bc1218820800b001470e8c571c2500160398e0f0562040c002844908ca117c7148e251c4e06fc04c86ff20cd001671387b90dfe00c400283d70ae2122c0398e0f0562040c5ea8bd3037e113c83380950dce384470b811d0b15001622a8fb30d320fcc6a680051c2e030470d83ef0643046c71040c1805e0c8415e8356800b0fcc6a684551f661a6435d902d07b20ac425c80051c360304190400587b20ac4397800500fd12e6121876d000b0014112445580e6383c22a81bf0f7111560398e0f0206053a190c0731c1e018c158810308aa0afc15d8e1f1c3206f404b83210efe422a22ed0371a9511560118029030206ea1e3c84308f10d5e4018e2d0b1208d2113c02f04d506ee42180e4833f0ac4081802f20ce05e617d823682eb0bbc89341559a9a046e4b98e2a811b1b3404691170d9242cc0f682ff0e860894169835680e70ac40818031022e384404a8155037601cc71682c1059a0b1c1658e1b1c3e386470b80ef066a019408d8e23097a38a43e78e2519861154822411b82aa01cc71682cb1c2e046c1638e1903da0ac400d80cf0582386c0ba887f044d05d612181791a99046e0aa80731c5a0b2c70b8065022e38441668e1f058e386419a82c11c3603bc0dd80e3012a0ac408180310dc642cc82788c3211501ce0aa811b1c360aec15e8e191c2e067c37180730ae241d43a8872f1a9901ce0cf86e302aa046c70d82bd1c2e019408b8e11057e387c15d8e19066a07b40dd8095056219fc87783c71c4615e475e87511c3a35340398e1302ea24321e3c1550236386c08b82bf1c3e046425c840c833f045c70881550236386c15f8e1f0576386419a82bd1c2e07b40dd80e30562040c0189093209e099c0cf85bd1181046e08d8119005e2f545e9845d1c2e0f1c711858b02b608da1e3c45d1c2e03bc40b8d4d10b2387408b8e110232046c158802f061e0f1c11b4859849e38aa40bc155019e006c0bc445d902e03bc2588e2908ba21622d8c0ef0af23f1c2d848598376019408b8e11012a) (ReplayFast.packedGroup 6 0x158a0aac76302ca1b0c3d741498a9e0f4c2c6411b860e08bc7fd92fd24ee226a081cf491e820cd476c4101896a0c7a077c1291fb503761be90a4819700c482b40c783864c8a05ec06d017903160988f89093103062e9919881730d0c7bd4083a31240c2038c19b0bdd00fe30c860b0635003e22781c10e4500261668c72800f058409d8fa0800b1fbc1a4834f11fd000e2208fbd0a16111a000ce130002000c07f8e1b0556387c1538e19055a38b41548e17018a06a46a6800509da1a4a002c00301fe386c0028e2300020aac70f82a91c2e21ec456400580020aac70f82a71c320ab471682a91c2e20e42dd4001800600040bc8e231c26316422787b88003000400180cf03020d7a000c003010600040d48d4d000a092412180711c2a07cc70b40058006039c0d48d4d00c2001c7078e1f037a001484590b320de002470b82ff0172003c6a44009800206a46a68009007a38540f980030017033c11940098002001c7078e1f037a06a46a680610006039c00287230d26033c7098c59216a037470a40058002387c0038e0f0006033c0658005012e02640058e191c4a002470a81f5213e3884038803f0d26414c05c90b51c2d02e617f822480e3000c06781a91a9a090c1198e16807f000c0d48d4d007e1ffa004c001000e383c70f81a91a9a09240048e1705fe1fc2004c36f0003387c00180711c2e03040638e210ffe001404b8e1903f6026471280030196427c70a800900020bec0038e0f0172386c06e86930d66352206ec1a91a9a092400180e7042601fa063c0030106030400480071c1e06f400187ff059e0bec0038e0f000606a46a683e90202031c359814902c2037434e86ab08ee14bc0ef40dd83520552063c1a91a9a1a4c08d40c1800e383c0de800301ce06a46a680610e461a4c06380b901820c8470d40c78ffe000a060c0071c1e06f40d48d4d0006039c06580c9000a2f545e980b91c3638741838311017a385401e824904260a2a05ec1f3113502e6421800280e3000c0038e0f1c3e039c00281810e6e068c708400d899e0cc2003c003108616bc00386930172385c43f84b1001a38a2003c0050302001c3d9815e800f386c05c8e1705f60ae415481a91a9a090c00184591c26316442e80710972001c3dd86ea81730014063400d88b2412c00181a91a9a0f241f187fe800702f471180ef0006119405c8e28800705d470f80ef01ba02f4711806f0352353400680031c2e090c0c080c11c1e06dc0df8e111c5202743cd81031c5905d607780bd02ea388a077c19f1c32027c05e8e2300de06040778c4701ca387c16388ba81df00340018e17055203bc0d48d4d00c2037405e8e2308be389404c8243213609c4071819f1c322f545e984a9096609a20cfce2701ba02f4711800d0006385c15481a91a9a090c07780610302025c0f688211926422c2b89117215a00fc710837b033e232475483d71c4a38b407185bd203a099c1a387891c3d067e0d48d4d001a000c70b82431c4e42b401f8e21017a0fbc711403f807e0fa443a4175837a07043fe4103848238aa06ec0dd0fea38a206ec0bd036903062d780bd9c4e00340018e17055206a46a6824301de0f8c226887f0cf1000e00182cb234e0032001c0031c4d02e605c8e1c800701b400682cf035235340c08e2b0042093c1f680e50206030471182d91c5a03742348463047638a471282fb017a224c16b93190006441c34e8070820738ac00682cf0206388c2c485ea820715c422481a91a9a0fb400680ef03020b6471684631c4a1c9484391070ea61a7423b93350a5e09cc709400d9c36003471540b984a606fc707408da64e1d64150407187c621d2006c1a91a9a008403885710376040c70b808d194a1dfc70a803d0172388c2b983e51c5a01fc2318693001a389205cc2bd0171040e0388021030215d42bb8e2d1c460b043b5407183523534081806d1c2e091c4048103033e01c40c0817480e318ec037806d04ba01ac18f8e23035235340388e26833f040c0cf80db08a9067e0d48d4d00da385c123806f1c461dfc70f82b5043e05e62268e26820700840d48d4d000a06045ea8bd3033e040c123824d1c2e385470e84790eb207cc1888ffb08920c1c3bf889b1c42089c711817910bd089e70f8e2d08ca1032081c19f1c5a00840c082290206385c2c8822717ea039470c877f057e025c83a8e1f216612b44018c811c51040e114819f0042060423c83d51c4646e471381a91a9a0f94010800517aa2f4c37f822b1c2a1d640f9863b11363884081803f220e1a7443a4229804208a470b808d057a329470a877f045602e471140c7818e384a116c1fd046908ae0d48d4d07ca00f42248a448453067c71681a91a9a060415b822717ea38643bf907520a61a4c1148e2308b6087a114c1a91a9a229c0d48d4d00fe00fc710837b07de0f5a113c2b703523534224877f043e388c11581ed1c3241740f48e14843f0f9433c419f804206a46a681810582389c07286ff08ce118c7118e250e4a1cfc816819f0376299401e8e15194a385c83a905d1c3106ee0d48d4d048e093470b8ca51c29067e0c080211c4e06a46a684631c4a119c7118725220e1a7439f902d210e02642348e2908920fb437f82c1033e385c2c381bb02f201f20ddc1a91a9a00145ea8bd3000600fc01e8e211c2a1d640f9889b05f6)) (q (ReplayFast.packedGroup 6 0xc643a785890cd63c02058c25b08621dac7cb865b0cc21054209848725c213043a48c130a562efc3b6829d016202cc3e985ed059a05423b6d059217a0c623a1c4310ed63e5c32a865f0cc2096c261841508260b2c32d863d090e4b843a48d21045a14ac93980b3239e2efc3a1476b898e0cc2391c7230b9224bc4ae890f0b4a33d2391c9592626242a218c32906b601fc21887230e9f05843a5c4c10e6b077c779472389c217247c3862702521c8a218c4c708611c8e6798cf1149912be0ef87c3255910c6260800583be0d6c0028ef2859718f424382ed03fa1d2418f425b8986131403f825b090e198426084c70862129409182cb095e077c5e887a71fde43c454e82f90b4a157478344af95e60c24559443180fe198421884c1098e077c12d84c50e92128c1be83bb00a20cc47d089351276240c37c88d88863121c11d8269077f4ca425242cb956e02a457a407f898e096c03f83af0cc2131426183a3090e197c32a84c10e92128c165852b095e0efc30e86e5243232e21dfc515075e0ed42a4900d077e24e449d89370bb23de21dfc1df06623e82165c6610e92130c869866117861aec3a4807f075e0e8c1da84c3090e197c32a82cb097e187408e87228597198435d84c103be01fc251874909860ebc1da84c504b618f4195920301a202247d0891511ea457449d407f8cc2130c2628487094a1304263874900fd0a6632f865522264cc2147c331045901fe06581df090e198432f86550cb615bc2b4829905260a3c2df860b0a920cc46978d21045a4a0c1ad8a570fe63bd471b8eef1dda3bdc6cf8ef31dd201141ef80eb00fd096e24386610842096c16592cf098e0efc25285690e9208ec8bc92191d250efe12d82cb076a4b3c33084c50cbe195425184c10e92077c1df83310c7a121c9708f97253e49cc2a4822c877f10841ad832b1de600147d080f51c6e10bc77d42cb84b6172c32d83bf099e134c265813b21da0b2c218870b21e22b0454c91af093110c62e586f10dee12645b5926b16590b2e330865f0caa196c1c68431059615ba1dfc25b0b960efc39a917f0ed50efe3a58421090e19847e183bf04d11d2e12d85cb08421cd43a7876b073a0eb4243866125c2197c3a588a9040e159c94f917314f91dae617856f15822dd410382e51392168489f4751840e43723a7c25b08421d2c103918a8e97198432d856b20622fa46a0883122211d0e1c485e88e6b096c2e584210cc22b745bc82e50262031417a838d08621c2c2b486d7263e06545db4531897e0fbc2b442cb8532000212dc5cf0a62096c2668d3d099613242e582cb22862dc2165cb7315b21d2c5a0425b8a62173c2e5825b0e85099e0988afa84b714c424384d303be04ec2e78d3d0842133c1db86350cb616d415b8e6d0cb616d4210865f0caa10c4133800101ea0a5c12d85e905961cd4183880c8e970e3c0624749896220745e14743971e45fc5b8473fa55604c4988871c8a631984298465d832a2ff2298c4c5098e130c26085cf0cba189c39f85310a2a2f0c0ca85cf17a21e9c3d787190dee1d0c955926b15491d0e2e7926b15c91cfe56792ed12a119768e981290cb914c62e787c517a21ebc37b873f0a620d1c572473f8b9e2a942988ace8cbb2b6458a865d1fc91cde0d4899e8e5f2af48bf8ad88e4b183c30386150c3641f2391c61900de0eec94a81f70ad509a613485028dff04740d346fd826604d401a450183c2064a143c62d050d09ee1f0827a891b188c2804415882a123237cc5a721611ba61248dc88dcf114491a46e384863212366c453201d1abe22686ae829318e40a446cb8a2248e20b6c16d1f751b26074932c8d8f00e47c746bd8c724c8235dc509178d1ac603491f28d5307d476e469b87b63f7233fc5c91f6119e6234874a8c97173c633460d8c9a34ca2eec63d249516ee2a58eaa8b630bb48f245af8b4a27622d6c0e103c1161e07b8aae8ac701647f64561857a31ba2afc05706fa10ec1dd42c7858e2eba276cfeb1ea912f61a38bd115b912e611a8ca52565000e14a8002840b08bc10241bb8c4606ea25bc6750a1e14fa259c5d71ef111de1d78c2e88bb04c424c445b8cb6444222ac11d0f8111263a4815e881b17242e88a08850f151c2ec857c815702ac37c8286878f154413743899ee20a721b7c3a70ad10a262518288828b016c0a242f785ca0bda164c4a3027508b618e831f059208b20cfc543033d0d8e1a789fe86af08341ab43598a1634a21abc67b0c9e1b1c37d93530ac10c8626984cf12010c5e262898c8623018c030816686132f4417fc2c30f610b663e682c38e3e4a02160c67d261d0ae6580840f122d0ade377832884e70f9c13942b586ba457a158c61905de0bb490e42ad8c42446c94f42a7874e15ba145c5990c52428a06ec46101b909a60d181a7039e13f2133c26704d226e2144c05b22ae0ef2139c42d0ab62c7a135c02f0066482c5f783bc84d326d4133838f1359099e42789b484a7015c3cf4241888e142c852844080ff01fc3499053021a0d3c1a48a8a8477421465c422b81ee014c05b4229a33643c2113c5170edd05d6106817505f1087e027900c84270e2420e41fb8cea3e0a0ddc67510b506d60da8f3d1e4208fc70641b58fd2372c1268f1283531f9c7728dab047e3baa0cfc3950abd06061d88e9882f31964223417599d6) (ReplayFast.packedGroup 6 0x65c833901508ae13ca03ac34d069647a409480a9228634944338aab159a20943ab875f1eee1b1437d816902ca049c03a819720ce19b422b87e0871304a422a838906ce2b3439390f3104912be25782ad02620b643a7819d127912be257894726262412257d143129e244441282e5033a1d5c85392a488ab04a41c48ac31fea2d921c4c3670e4e1ca47f790f717950e0e7c4882484cf1304265800d04ce2c2c5808a9b25d2248a133c62704ce246448b88ff065711f40988fd684cf04a4678811da2862a3a006c3830eee198400684c1099a1324956881d0a42121c08e863d182634841988266855b04a49a842678276207425786e508aa03340e683190b123a440478fa126a1047609d835b06563e1c74593511d16207475a8ef302c61f043538de081df131c195400d81de18f43128777001a198433e87b70e4e429c08e86910a2a2f0c0ca8788823b401c7c340ef8cc2121c08e84ff0eee00341c182ad04ce198424384ff0a2a1ddc00684bd090e13fc28a8347098e1a442fa8cff01de2552156c51519fe2c3a133c661090e13fc00687770a2a12f413383470d2217cc67f884116d9099e3348fcb0711047600684870cc24b8408e85150a5214ac0d18023055a19f43e490150bae099a156c11d0a2a06543bb800d05590ec61a1831c855b196c1d884c703be12f439182e5055912f667f8ad4876319f433487b70d021f247e590a70dae0ec48fd8ac287630e241a3867125490e260b990f0823b06543bb800d0cb61e7408e84c309a20e0c15682e50ede2b0a1c1c00d200d0ab63db90a71fb610ac09482ad255624442638ac2855b248c26382b8823b198440e8d210f3a121c25f865f0caa196c2c28487103a12fc33084fd22f21e7432f86551a4216c41c1806f07f21ddc00692e10c32047422a9273055a02cc2238be90762014484f85d70b120e2439b82cf097a3dec7c5916f163512f633e900722de1e9c25e8b1a8f6726dc05644af8cbe1954257479d832a1ddc006879c8f3f2db426389548f3b1edc32790a70e3e1e268038789149e3e1c86b4789a1b2345c54d42678cb6099a3bfcaf1071e2b8a3bec99b041a2bea3bbc00d0cc2133c26284d309961d243bb82631982193c38f81292502245a3bbc1df02761dbc4828a8f153e212c55d8849025247a46248bf919fe39543aa81ad0e8a113c237851b069641b23b7c2d921991db673b8d63049e399a39fc4d3247d116e30c822c84c704c466040b18b6e098a006c00d0a5614a405884870cc24b8432d873f001a14a422d473fa18e17bc1af92fb177d16160d085850e0a17a237ccb670b922daa218ceb925ca111a133cbbf0bd101fe57e85d915fd0036058863d090e19849708655178613f440e8c1300de0e0c006807f099e099c690407f801a10c403f80b08a6345fc576407f890e198427e8bc3103a304c1c1806f25c2195403f8267998a40c410b927280ff121c33084fd17862074609845f070618f41eb8d290a620cc4964400d801a02c431e865b0cc22f0c40e84310b6a0c74170819500fe099c2e486f90eda2b7439f8b788edb2f443d387b11fde1c7c17a928104b51be62e48b1b15321be44d142678e5e1db4133915516291db63a7873f16e51d3e87492aa8343197c32a858b064500363c584870162197c32a8661001a34a42d88bc3103a06240c7819109a6304c27e807f08be0e0c03792e10cb60a5c1498bbf034200d402f838d0bce162439b85c903520a7406289c88e6f06a44ee8603a2fe2712006c0b1090e19845e1881d182613f432a807f08be0e0c03781950c7a4b8432f865b02760034690874f0b6234f419884cb03be17bc167829705262efc12f81a1006a017c1c685e70b0a1624170873705ea1c2c7f786f10e4e126430183648e9f17243a7899515522b04106839321b91d3e876865d9f9a43c2218c6611786196c382917122b10b2e5e88172853b264c2e48994816301fc16580b1068e01fc16582e50162121c33083670e4e1cac7f787190dee0bd486b8195255a13fc28a853302620a7453c40b180fe0b2c2438661086202c432e8a5f0c6a196c91f465d80fe0b2c3b6874f09963e1c32e474f80fe02c4165835b0e9d1db603f80b105960d6c290874f83be0c9c1a78ef28e8704c448b472386b60cac317cf871de502c603f82cb05ca134c3178a5f02e63e1c32e85150161197603f817314be0b943308bc3032a443419d462f80fe0b2c3308487086310c424ad17f14a910c631586450f4e1e9438c8f77069e436432e8fe88597196c1658a3d151e18bc098843109a6450c54d4431951e04c4171813b11fe4bac6738a9b0e16133c2658a8b1526077c3a18e76859710c424a84d3059604c439142cb8596290a391d13d1486450c527449586b604ec0ef82d90e460cac26782d9092a44f447844959cd639dc33b83490fbe290c3a1870b05ea17ec8d784948e871b0c37b816907da14da391c1df1cd110c61ad84cb099a0cac2188a43149e0b648a1443182760b641a48e8a85b304c4094890485974574561429d85b2313a12dc131158102c68ff8fe880ff1314218876b1f2e195432f866104b61054165863d090e4b843a1807f03021d2401a927302a20c7c090823122b101fe3a1876b0cc2130c21884c700fe1cc414e80b0895f162c18f429d895e048c3a484ad0e462f0c77e8111039a))) (q (q (ReplayFast.packedGroup 6 0x4c40cb42f7801a01d432d811d098a099c17b8b7b158a27345ae813125de1c0c387863114fe103c0ef813b2356133c59842f7898a0bdc56884d3157604c40ef813b1322133c8d58aa285ef196c0ce832b16d21974094893f081e29e4985871b13861c4c3184267808601d4006866104ce2a4c5818b0f033a131457c84cf25de04c423e87030e161d8436b86f109f22edc24b83f901460e34222877e84cf099c006804304522c2a133c2f70086099c5808a9b09862bac263892302aa269217bc267098a0ae654784cf15be266c0aa83fe84cf010c00682710572099c0ce8a9a84cf09c400680430572196c0ce87bb104a1d7c87986c50ee2099c47f868f062d099e20782668573124432d833f0d7e1dc417b82fb062e058420782b915350c5e18b875f0de21b6437d8681026243c417c842f11fd0c5e098882485ef0cac133c7bb0ce2084629a88248343067414c4199868a3b14318411d80ea010c006811d03322a6c585819d034205cc580847d24aa483c3b286f51f961d6c17b8497040e40c4340855d16290686021811d03322a6c0068b0b033a01d458781a115362ed434087b70dea13d45f385bd1635068658d85c90b962c5423b8af48333010c08e831709d6066489e8a4e8333003408e804309d62b3403a8ad503420c5c32a827103321f0c3854199959a145c133819910ca11fc17c82f50bf60b846628ad915ba1d3c10885c906961a045fc8fe10dea06cc07683891a3513ae18b80a887f73fd45be41a1862e010c006811d01522b3456183fb0e4e06841b443fb88fa3fbc879867d05f2125c1c6855d185e2b6218bc043001a047418b85b10ede4d6218bc129001a010c08e84c7129e1e24488411d862e04741fd8ff5026204a426283ff89a6245a1fdc11d0f120c5e08e80750cb60fec18b8131025213142698904862f0c5c26284d302762aec0ef88250ebe39dc38f86fb13220da412582f8862f133c26284d307fe2a7c4828c290ee61b048f1831687ff46bc41243fb8f762a4c2628a8f05971f04412411f8cb6103c08f81df1d950a661a28fe726150476006811d04532a444ce84cf15c2134c48c8155825208a208ec075001a134c0ef811d02a908a687880791faa1c2a08ec129099e04740d6820d05f21c2c36191e3032f02a4550411d832e04740d6c0a9131d065e2678b33206230bc2628207071a4354593411d80f204740b48229158d055603a800d09a6077c26788dd125205544a49031098a0a4c09d821f095e1db20aac90705ca16a4106867f129904760b084cf2062131409d821f0bc903ae85090f08087010c17282cb22a9010e16591df023a01d40758aa3008616ac4c840eb89860a62021c075023a2a4c1658043159e173c3b191330f4e08346a286d107fe06cc1558e3920e64192021c29900ea0474549800d158a0b2c2aa8855098e1d8c89989090f4e1ebc6a281550da23fbc38b86c307fe06b40d982ab036e339c17a933b024e05a407585fb00f2065c833804307f613ca14cc075059604748a18aba823b0b2c27582990596047214cc2cb09ee0a648208a3c85330b2c27b91df04e20bec14c8a970c52459c32287a70f5e1b4436186f70f7210be0b48165035a06cc29b80f1007a1d1421787b2853318f4006807509ee2a44165863f098e077c2618a8b0b722a5414c85f1866239a214cc549053116e62d28517119913de16584eb83420ffe1b4905f0e4e17d47c641a18cb6467208fc1a7023e00c40d0433f8e2e28c20d0c63d0dfe408c8a280e1039e495c0e681a107ad0b2e3ce8123001a198432a86470be20b2c23f84a5098e130c55a83b507fe21ac19f812911e50ffe09487d4867f11fc9398c8f198a2f3c3a1902301c2073c1eb925685970ffc3238075001a04c457c8af705960cfc0ce8517193213da19fc5f3033a0b942758aff17460cfc2dc8cfe8597191c09883ff001a2bdc0ce807515f21fa43d3863f05951fa638b8cbe8be304c432385f1098e475c32386610246131c23f84a5071a130c3f785a51a5a1fa23f7c12912251fa609489208be3191c57d85f10b922bfa2f8c5f113351f9e31485a10c811f861a38d448fbf0cc477f47d381da0e22323c30907ff01d41ff84c70c8e1f3e09489088c8f00341ff84c709861f3c09489070a2e14cc3b990f70c8e234a3e7c12912011f06879877118510ffe098898d0f76003455c807515760ffc3e086470f9b1ebc3e1c6f718511f0654f87c1157a172412d47c1a6c22ab42e5825a87ff3bc41ff824b16a51e763ce915d0f7704c40948a8f0f73131c47f479d826200345dd879d15fe18ac32287a70e320bac26390d9033a4bac48c479d824618ac32287a70e322eac2e485cb21b2067457b8aef183a2c123c4c19d26b11dde1af82bf22e11dbe0ce813116c91c8e39185688e9f2b6456e85c922091d0e30c912a8e6f1cdc2d385ab15c91cde7f8899e8e472f3c10b856e8d23477490e4671a60a28f2312c63f065101d6266807485730ae45858173070512f606a9273097916c60988ac28b0b3f0c43144bd8c7a41540a844af825204c449e445788ae419a22ac1290e850e26213844b0149099e0d686d30d9e3f2c3b0906080eb099c26584c109920034257812901520e248f4834b069a01d4561884b1572189c322915520be1e9c3d287af0bf60ba436887171eee1b0c0d9816501d6) (ReplayFast.packedGroup 6 0x12fa0cbc63b0b22065c08046c5828e172c58f46c182b604da35dc6270a2e3f2233fc6590bd118c630b84bb25790f3e2ef83cf0b2112261fc86ba869f174c055433b917e431219cc62717a2417c3d7824f1fa90c168bf8b6e8607122431842eb81622aac5368b4115d60d3c33f8754816319dc05886c517a21bd43d387a50f621c64360871f067606749408ae0816319dc362862b0c8a1e9c3d287190e1e1bf40b08f7b0dea0bac86c8339060a0c0c0f682af0dd218ac32287a71756472c05890fb0ee91bf627386c517a21e9c38c86f521b245740ca819d255a2b8237ad15d15151ba68ae8ae48d8b28fc1848a508d830d3c7bb90a71fd2145419d8195211119de33b8a510cee0d3c5454691853e3eac18b428b85c60a2a347ca110b9a2cfa345c5a1167919fe2e48b468cc3033c7c9465f8cbe198421384231c9119867a7842d1c99197e7278f5b08523d4216bc20f12c904560df810505ad005e00b811482ef005c0bb4445802e11122b1c0170ac5158600b85608cbb005c37e4199802e066225ec0170979196e00b86908563005c158426b802e09aa08dc0170235191e00b907e8c63005c91d4625802e427a004c0170011054600b81508beb005c92c45f3802e2f3a2f2c01725cd16e600b92948b63005c94f458f802e49ca2bcc01717dd14d600b908089ef005c68c44f5802e2fd2279c01718dd139600b8c6a890b005c5df4397802e2e5a1cac0170f350bce00b8fa281cb005c0724035802e00d215ac017090908461ca8924835345e428241478b9e1724591413d82523f9206dcfef260903662e885c9142501ae2d38599135d01a61b68396804b172c66b40238a12307a00bc06b004a005c06c80db199a01a401187cb0662131469d4023804a005c0118c5300db1314198406980da01a40d440db80d601b403487ed004a35ba037c44d078901ae44887fb00d6133c407406b802e18fc198802589a2005c03783251122457c3fd80db112208344468207004a01b403580690dd215ac81886190c16223c19185a10c521a2a06dc01700de0c948af88910ff6036c44785a10fce18a43d387ad1fde1b7c17985f905c2051c2bd813d0af9051e2ec8894827b2244447806d0af20ad41a1920c81b7224431d8f73111a456c2d3917480df224406d806f09a6225a05fc0bf00f9036e00b84e5065101be3128017802e036c03782110fb501be268806e81b701bc06d84d1092234ea06dc0db00de005c26891430fd5005e0b0806f0046005c108813d0992051a108c4c300df036c8af8025112201bc108882880df01b4035831926020d0c448806f00da0d9c39490f7257a1914314888e84233dd43d8871f22e60da410382cf0421036e7cb80da842301b40348dda81b7133c06d80d906c20094037806d112220a41a4867309ee16d43198f47111d0096108887909e6005c0129017043913ce279806d00d21fe43fb42118ae213d431f924f09e614d4037806d042114d603584f300da163c1a18319104614d427a458f8bae163c1ae84f48b1f15c492684f48a6b343c3fb44f780da01ac99f44f5910219cc279930d0b6913ce13b886a89d713ac2798b8d0b522d12279c5a30b3a2d02275c9b313ba166c4f0427b84f6382c7b48f6e893b186430786150c36164c91291b884f7423c13d8e04822b188c08a849d0ac511f62a681f30ad50ffe21382fc87f745fc512433fa2fe2bea0bbc09d21f9012e81883bc801701a402781f302ee0fec045800b043e032406780d1181618ec025858307fe0dec01a8153023640240a8404b809e07cc1fd808b019e302c19f851d043a0864025807525750cfe02783fb0116033c60581f3067e002a222d22125b50fee1fa81f307fe07cc1fd442fa17a0a7a1ffc04f043a15248ca43fba06a0e2693885ea867f07cc846821c86574244431856c862f015410e42f783120b220a0c1411bc1099e0988e8c8017002c04542119ec640ac79941ad8cea143c2f7844301f205520ccc72323ba34620cbc60f0c32163a0aac443205210fa08fc11f16ae174c51b411f8ba2173c511411da46e28dc2e68b8e80eb196c81882930bdd003603a8043001a047c08e8ad502aa0fec094879e82ab0cac5be411d8086003408f8267023a04c40aa80a91599055608e8131042205540ce8043023e265c08e813109220be4103820d0e5e1f0423e849702db0e342b74155823a04c4021800d023e47ec3698fcb0eb620949778acc823b01d4021811f023a197c32a819702aa265c26381df12220cc40948e6902da0bd438586c323c606620b6c911132e11fc17082e3149e18f4116816d1b3e01e40ccc4c31555055608f8043001a06644e88155098e253a0aac15509862cda0ccc78904cd065e1338043001a047c5b287891585047e133811d00ea003413884c505ee065c0d6831709a6133c4a1890511b60664493819d11ee168c08f4317865606b426981df027604c4469890d099e46ac48041ad82c204a40d081df027639a419382fb035a48b490b875f21e61b1436c86fb0ee210bc8fa41ad957e263426791ab153d06860948ff483330b8c0cc81a11209066623e81310f8d065e08e84c504ce00340cb8ab916c2133c59389c10cb6055449e840f033229da0cbc267001a01d408e84d3026213140ef813b099e065c73b8317035a05548d58ac8862f252c2d188dc832f)) (q (ReplayFast.packedGroup 6 0x2f627b85f30ad1000e00184c3017907e611a927123cd02f605e841d0c7e0214001826900420ac431e833103f2056c0cc8441040e10fa220c0210ade4acc27b443fa316285c803432b97c6124a05ec41d010a000c617863b20620cac01082b10c7e0cc40bd80bc883b1344001432b87e2002c78142b38882090480c91d0851f02d481c92a684d313441b7860b0c22185c153914700420ac4310828f06de152c30586110c2e18840ad84b50d623a5208dc5690f4615aa001c63f00061dac001811b04d21814042863102f6077c9678621004218f423f82b302b6195c2b18fab006a473c02a9145020d0ace96780210b5e126c7d080170ad107360e682b284d3131c001c63f06560cc4195811b000609a21b2d17f138d09a6042837f0c7e18f421f82690c2218642a5854d06ca498428a87c5068610749064339a32e0a7a134c63f010a0dfc2b486db1f8601741dc837b24c214547bc85d70bd614547bc85d70c4e0b3c2f3865904d20ce482f850086730ce42c1443f8c7e18f4042837f0c4215ac30886190a960d9493085150f8a3de41a185d7087e4832195c63f0656139a280d2af13310cae31f80850236000c1bf8621004205642c285af05da0bbc2b4856b065601742c6837b24c21974931900903aa075c280465d846a002c330819288db163c64743398b56167c19c846d1375160e2d5859f0b060ce22dfc6190b7d16be30c85ae8caf00842b7856b076a17ca24dc6210ade15ac24d86110c32182c116422f8c3208ba2d6c0210b5918c610f92e50add181630285a10b5624b2302c8d70b3e238a2dfc54d064649c465285e88b5f182c0fc45ad806a17cc18ec3a10ad109ae120914d088108be911856a8007000c08d863f010a188401084e7075e11fc60e863d0ade15a402c85bf0c2217cc0ad828e83f30c7c117831c8313008496783af183a15a42a6865c8007131c010808500060e841d9858f0236056431e862104d6159c2c2818917a21ec438f858d08fa4a2c1a18f7b03f20d9c965458d8b1e00d4222848b1a8e04822c2d28908fa3fda135c11b0042021400183a10766163c31f81590c7a18842b5826b0c2e1844944836524c214543e28f790686175c191843f8bd608e615e823886cb2f443d8871f010a188493683d7059e038c11c928b06863dec0fc8365259507e62d5859f06ce2682001c0850ad200842c285f30a96186430b856f03f2046c0ac863f251208640c481210006498428a8c611ef2110421f85d7052a19fa001c00324d9161604285690c32185c2b781f90236056431e8055083a4a2c1a187c50a2a304c4648440883b32941c443398b56167c4ea422f88fa4a1a0a4c0d10b59046e31f8085185e40c402e85490c76188401083a90672046c27392cf08fe16c420b85f50ca24bf480485ef011240fc20f85e703aa495c11792f48237131c0ac863f010a0ce431d8549075230bc818805d0c42008490583b906fe1af40a483d30d5208c4005811b24c2161410c8193008607241cb85e5053d0ce661783af0672139a05ec5490c7618840108cc524ca02f4318924286730084617903100ba0e842c786210a9218ec1d48339083a146e3288653226a1ddc2f78443052a44ba20ec5490c7618840109265066602f4781433982b218ec600811b06450c464649260824b43442f34085810a195c092861d0c4e417c168c2cf18c5059e2838662824b021430282fb0cae163420e861d062216843bc8bd10f621c7c3d786f70d8614cc1b483390a36146412782d105aa049483381668623021432b841d0c0a163430e85af100a2f443d786c306221ec438f86f70c4e14cc5d5853720be0d9c28d851901e60d2c34b85d32135195e04286478b4e166480385c913bd187658885a1133d181604284d100d5107620e89d28b1b23842d089568b071aec4e744b388fe12fa255d08908c208ea20ec5a1170901ae2d7806b0b5e1a2c4d6423b8902142411d43a98bbe0f542c643138b9225ba0cbc4870a56495a0c5c6230c9a120430e4085810a130c0cb4115883e430a05cc623056a17d2042c19709a2021428a819707a202e425991b88173021425885150c7618fc198831d06861f12042c1970c7600841e8912d010a060c2ef83cf08d617ac2a786e90c8e40642f386590e9210741d49164810b065c1e8863b0172021430d8313097d021605c8197010a18fc198823107a20f6431d82fb031618143098487095638cc607903d02290ec600682a0822b04ec77e8ef71d5a3be408a8e68831708c431d802124ae12fc1d8818b114205ec63d880c87634304406831b8cae17ba042c0b9045e08c40cb83d1225a00840a4903b006a185c92b80e5010a17ac1fb84850752097651090068173065c1e8825d0c7e0cc431d85910636175c05c41478d8a051c59f431785360c5c14f4253887e094c2214197853a11fc311863b0c7e065c2eb85df1ef23dec28a8343098e0cc41d88589097e0c4c406928d02f6007c80643b1853a065c2eb863f098e0cc437a4197853a131c5e887b10e3e0a742608197237212b431f83310e6e077c8f58366832f18fc198863b032e14543e284b10761065e14e81490982065c23f863b0b0612fc18a81df23d9160e31183d50b060ccc946817b2012023a14ec7370c7e401c184829d0b4e1cba37ac63b1ef60d0c18c831b096a0972374c6170b06) (q (ReplayFast.packedGroup 6 0x190432187a70b923fbc19c43ab899a06ea1b2c4c703750d862e589f486734c1457d432d8b92172c49a42b58b963bc20ddc00503760ad447e898306722972189cb7113920c1610691a48377001415a81bb0ec61e9c7f7932b11ea0c1447c917f11ee14441d78c2f08f623ec3d082e511e10c1619688d08377001418282b503760c4c19cc7630f621c7c3d786c30f4e3fbc1b4812906720be2189c00512be1734778430583760ad4002897513ca04a41049132837706ec00283050ec61ec438f87af0d860ad48e0897b06d204a41b041bb8c7e0cbc0dd831286c344cc19cc24902d10c1615a8005092a18fc19781bb06090cb62a285c9041a439a18ec207024635aa15ac00522ba0cb431586410f4e3fbc15a831c865b0c1431f832f22ba18ac32087a71fde0cb40ddc00d03750cb622a8ce6856b47e415a431d99d22352189c005060b18fc1978312837714340dd831d0609090e1218f428657033c16e872505350c763cb817a8627077c77f43058376184c0bd84a509aa34ba15acce7025223a214ec5cd0b9627a2128c5cd0cf908ee3cc89fc8407182c37441898cea17b2035c06b09d5060e08d857882e3142c20a411b8a960c72088c4830d95042e32a92b081630af425c40ab847610640708111095502361c98391126501d603d8fbd01ba12fa021c1272426484200bc3d123ba152490a8126800f0eac2b74005800a130c00b4005800602ac00b800505ba034406785eb0bc6001c8ee8233024d001e055800505ba17ac2eb81891ef50016001800501c60234055804301c20d8405880750292001a058c0b1011b000c00280e3002e0f3c11985510305010e00180ab002e001408582cf011a189c32287b10e3e401c1b48042800f18fc0018329000e3bca085c017015600840858199003602dc00280e30f16080c14f410b8156005c00280030162023607185df079e17ac5f4823308ea0232021c5310b96268c2d08b16800f000c23985a1021500160558043002e000c010811b0332006c14e817104a2000c31f832d03be00840cc801b20a204ec0028007103a12d474a80b7020d00160018004853b47740939147264e176c452411b802e0944264811a850b181c24e411b83be000c31f832d03120d6c77940b18c4e046c00186450f4a3ddc38782850b421664058897e850b0c142d3836484a3134400b4153a2fe054a08dc61d0b32169c4d040b1869243942ba9206815702c431380ab0162005c00182510c8e0a1430e40aba00e02ac2d0811b137a174c4b7425184a20a9c147c055051d02ae055811b16b10a168ae900704d309a44f685c913dd09a62e685d11509096620691bf16250626001810b0b4e13820a9ca27144a17345b840b1802e432405841278c723432058c017200e02c4093862b02a6169c8bf9303144a13744764153862625b2058c5cd0ba202c44ed820922e5049e00189ed0b4e257a058c003150a169c4c140ab8ba6172c51c401784b2049c00b80b10312054c13485cb015509a600b89b10b422d0a055cc65015506260c48605015618ac9814259824e005c03582590b3e16ac00189df130226ec315918e84b3167c2d58003183a048c82089808237191408d87a6824f005c8bf9208818304c48da40b1802e01aa055c00312ee168453440178672000c05885490ad6081c14e8477018202ac058863f00060ca419c867706b633e414e85492226477401092cf006a15ac10382b50ad211dc31186390086123400b8119098e3ad4195821f0282175c7ef891281e703dc14f40c194d629847d68a3e81630ce4001863f016102ae19c829d04d211dc8188207185e0e3405583a9185902ae00183a914d6279c413882b14a2298408d86270c9e10e4060828501561f2437d80f308020ff42de82590cde0be4093834d113a04bc33343a9875228342e58a12875317342e98b2284d30ce41d4826923261cda134c00314ce169c13443a981b21a3a1b7c6f724d50ce614e84c10c7e000c194829d0b560ce214ac2950bd50ce61ad84c703be042c779432b8c72491c3ac8e3d085e033c8cb407780ee34d46fb83e71c010ace93c8de707ca3d520c5c47f0a1213f4281818b0a561b9214ec29d2062081c195800306722f442d587a71fde0aca195c29d2062081c617838d0c4e2f4419587a70bf63fe219cd17312f50ace8d28a62852f0ce414d4269800625dc2d2897e817332c405c425186de0e9c2a582b2810b0e8c04241fb871e09420d6c033035907962b38444835b00c400f8268817308d415e829a810b15241da80b88007000c2648003098202120a9c9a70b422c8208dc67d265617344b34085810a000c33a81ad23ba01d408d85ef0bce0b740f28207042e465c14981531f8616e438a901f2222141c0708f7d0c4e18fc2668331199a3b0c8b34153835a0214001867503ca085c2f3863f00ea046c8ee81f9004215a40a992530be507960018675010a06b42f782dd00ea47742b78aaf00864ac20a9c0210ad2182c2f9928524a216fc0a98330823702141bf86750a92046c2f78085185e0dec84685df0042177424240758cea18848de85ef00ea46ec7cf8715052e07ea03ad1bd0c4230bc81885df00ea0e840fd851b251906b60018675010a179c0d687ab0bdd06b68189001206219d42f79039185e017431e854907521884010811b0b6207940d642698042) (ReplayFast.packedGroup 6 0x16fe17a85fb239116f6001924488db00642364215842e085401a427b84f601f21b2c3651b550ace0c982b30aa108e6305861904724b221b1c36313e116c633a85e71a8215a41be883a8b5f2d142ec8b4687ef45e41fb45a78ce644422cfc2a9047a3e7226fc96309be0824503458d80ba015c95842d7841a0b5a2c2c5df0b2d160e75485e68ae715cc1ee83eb1b4915e60028efe8897112c211873a8ae73c141f28da2863b006c18e45638c02032c047455d9ce6369c0b18eae8aa34584498453180c2019c6f242739dc638dc77a82731df500fe6b5803e8a3b143429f44599e561164798435d80060d72275d059207e0a7a1a7c2d3069d0e761d6839d09d613da28dc3970545017e02f856c8a07163c01a84451a8e1382280c6210c2e18442a5814289db477401a82170305050e31e858f028600d2275c15b084a12f411a40f381e60a5a212c63d08491386177912882db1a04378922b1f72081c0b6419d82622f7c0ce44d5825e059225dc5690ad60174222405f80be17ca25cc3a10766163a255c131139512560988a28887f08348ba4439825223ba212c2ef25b91006100840080d34d3403443bd878e42f495e43b581be03842f1438f8c3611121b0c033224106760ce8a30867f020c0018165071e0cfc57987e115650cfe803833f071e05942e580050fc22b5a19fc33f02ca0e3c0028b130b96131c1b0891c867f05941c7833e875700341a0438f810611041d5917b0106000c3b187b10e3e0e3c00187630f621c7c31383b525020b9497584c712290ed600187630f4e1b443138165151a4404167800d0546028c26381b3025210fa1d5d17b0106000c1d585c91de10eae8bf8b4a874704c417c855d23050e3e2e88439250227d2141c28303650d86094904c842324d44a0838f125502360468210840b1544102423984720c8a145c20d0515074615583aa82cb40c401f414382b608b201fc08303a2131c2b5854d000a188431f8361001a0ed405c87630f5e1b0c260863d0c7e0e8c1988143015600fc1a190711a8a0ef40948164876b0034308863d0c420ed4200809f026a131c0ad83a286c3020c002856b03a2001c2608425092a131c0558360884b10941b04495876a18f42f9815b093e12e41b0c4ab1de2125450d851706c112e66908515092912ae77884951436172c2e9851714590e8e19883a283a312ac95984b90c7e0cc4041800d0c424ac404d80f502f607442b684bb09a9074600680b90c7a0e8c01f81d1251e40fc14d44b9800a3bc400284ab0972020c95984e106863512270c00d0172483430c832b25622abc2b644d58c4215b402b844489770cac55744b98a62172c24d8afe895715bc1c680050ec61e9c8798ef108ba285a22dc0e30e210e8e30b861108b504d61da83a3026902ae0558022840b0bb4102449d8b5e15aa24dc1311a4a450432040cb81fa0a8a055c0cb0155059e33a816686c328642e68b4e847708ec3cc8360892f07fc2f980d5046912563b18ef10f5e1a3450d448d956e100c566448396ae2e042018b8e88eb2bd458d8403161511ce7d587bc866f463419b446f859e4612236c0c901110efe23f84c3077d11ae51d8d2d146d0e063c783810aa511060018ef0887f240c2e7890a831349a40c444398b9e1744500443595d6464c536442f968e2c942018b36883b14742f74211924e08444954415a52e12c484443cf9b3e0f3c77a440d96f217645bb4401a6b60a6a0d4c4ad03510ff6282914d10dd059e3268166879f0f7c77b429d853a367a1dec9190a2e246a1ddc4bb063d0eae050809b0cbe22120a0c1411d690d967e78f0c860744c41818034868b0f54235431d80620ef216ac2d51b810c4e02e83ba860b0c142ba85771eb10c1679585731e690b5679583e31e5d0a7614e8efa84f700ec01c800080ef01dc13d42b385660b52155c4ed055640846f342d59bd23d7c1f18f5685573efc1ed8de2853b0fa477a41c19eb23cd42bb8f6283774a1c18f41358be611b2099c6b70c8102960b8858e8107029404181bb22fe131c53e40a587560292097c4351ad6302409981350be502961b28083014a45fc53c40a586ca00140528ef1010617348bf89ea814b0014041829d06ca06ec8bf84950ec61ec438f87af0dee1e9c3688271084220cc41a84d106ce14cc531853706d20aac0e08515089e11bc87786a1060a04bc05281af032a321c6148a76853b0014041829d1de2172c8bf8a6e853b001404182d5053a3bc216ac271000a020c77887630b961e9c3d787b114a629cc417882d0da21bdc38f853306ce0da429b8515089e25e40e082ab05aa003c34f8305025e02940d78195211230a453843058ec61e9c36891331c7206ca041c62b010600141e786410f621c7c171907b060a0c4c18e813106ce0d14560431d85c618ac002907b063a45ca189c08305c618ac0dd80050c8241ec3d38fef098e04c41894305879e001404191d5040e18ac32087a71fde18fc1828365260a44049599031059e0ca44e482371ed90c16041862b000a19043d38fef0376319418285cf098e0ff2182c083000a18ac32087a71fde2d5418289bc87fb4c145b843cf810606ec8bf84c715fd0ce62fb84968543027c04d82a08107457419c8005037618ac26386410f4e1e947f78f77010619bc670867124b5020e982808300fd0ce61b280050c56))))) (q (q (q (ReplayFast.packedGroup 6 0x1344828404788de3e1c0234067a056070201dc3f50075011e7a38f48807713440058277084a00c4093804f099e180482880d104821064300808308de023c32f89bf044629d2008c2d905f1003e06981cf024200d2004c00f07b2023c6e0804700123cb407d83ef1e5e3ca407893490d3a1aac41b400f811e37040078f290c8a019c79880691cfe023c6e0803b008e00447d98699021d003e7978047001e12d4759400f81f6023c6e08f3307da01a473f803b01e201f434986b3215a0084023837b1dd2039c7b38775037e3b3c79884652506003c0bb408f808e023c7744047808e3cac77480091e5a01a473f80fb1e5e02ec7cd8dc105aa00ec07880f681773ba402381c501ce14bc7d28f2f00123cb479584531b820b5477480091e5a01a473f80fb007603c40be807d1e521a7435584710842109c2c38e40808f02fc05d8eb300123cb479580c72632011c35a8c050d9a13a40338f3109de3b3c77481c307b21a9c7be40c388d24a12033cee90392039c29d81e0808f00247968f2b1d6602ec063931907b20dc422980bf00d239fc0828067013203ec073814d1d3a1dd49a582fb1e623b3c79381d71e22011c061840b0e8e199c0f58b9f1e45030e073809d072a002406140c780d239fc08280091e5a0dc422980fb01ce1ce439e8c051f66102c0a68e9d0eea4d2c17d8f311d9e3c9c04e839501872e7c68840bf9d663cac0048f2d00d239fc07d8dc100760b5498c873d220e3ecc34e80bf1ecd02ee797842100123cb47748427084639042c38f2881471c8420440099dd20024797400f81be3cbc6e080f100c2039c0078f27037a17841ff84f5113a3c8a007c2cd09ca17aa004c0091e5203ec0518693269237040c6800e81470024794904b0d661abc0728f2a801f03fc0048f2900d239fc007818d01463cac79780ed085a1abc22683db0356421c76787530176031a051c00f011f039c047400f8146002479480fb1b8203a400784ad1e6200447d9869920ee3cca007cdc100123ca40348e7f01f63cac689827b0d26412c35987a9018611647b386428013003c0048e4081ef2c1c03e40e5895a3cc4008c0691cfe03ec25a81a4801f039c517400980d239fc07d800902c612b425a8f311d6606fc7b38fb30d321b2400740099e5e0024007c1d91b8100260348e7f1dd203dc1be8f2b03e203b407d80691cfe010403e869d0d561134349904b078a004413a8eb3039612c4798806701260284073827d08c6039400482a5001e3c9a13ecf2b089a03ec0348e7f008203b403e869320960f241828f3284eb03ec7448fb3089a1dd474e8ecf1e620dd427d41f185aa07662788ee882c712b479881f122f20f6422f80e708763cbc72080ed089e09d475981d902c509d604980691cfe03ec0738105037e310415281771dd107c6256837d08be322a0d2d31b1d65023e1f9818d011d05f69a481f1089501a603484cd02f9058e25a82d4821f370407d80810d92058a034c06909a2043a0b1ce410fe640e43fc410f821e04ea034c069021e44ea034c10f1f2a3ba2022c6af008a10b4034410f898e077c77440fb9e5e3ba40b080e7021e076c07d81610c023ba40e28eb302c237040b18e7f02fb130409d410fa2323ba207dc17d021e3acc07d8f291b82058c73f84a3034905f607d8f2902c2039c0be410f9dd207140b080e703b503ee0b080e701f60f641f4808f1b8103ee7208ee902c203ec08780d31999043e77483ff085a03b4087827110021efa087c161070e3ba207dc0fb1b823c94720810f085a1a8c3a982fd1c721b9c13882751e220b1c79a410f9e4a0e5c6e040fb9c8209f40278f111e66156c07d810f07e63caa07dc16101f5043e216804506da0e64087873284fb058413e44518d7e05a21ffc451089e3cd42f28f3084fb039c82840ff8c02390207dc0e7011d03de0d58ece81cf191c07b8e411e5e03fc795844d01f6034406780c91b823ba42798f2504fa039a1cbd0ad0cad09f621080fb01ee390479784271e5a10b48f78f28821f412c35740ff895a03ee79780d1019a033c798844f1dd203ec1cb80ff1b823904792810f01cf195479780e7189a195a087c10f1e56033406780d11e5e3ba41cb8e410842109c8bc8f2c821f033406780d11e623ba41cb8e41021e3cb432c80cd019e034477483971c8203fc792827d019a033c0688f2f1dd20e5c72080fb1b82113c32a80e710020bf2087cf2f1dd203fc79280cd019e03441cb8e4101f6370432a865d021e0ffa32ec0cf04fb09c413e82751e222ebc79146599e5e0344210842d24023ca232bc6e30d8d03de07b8ee88cab3cbc79983ed1b82191e07d8ee88c8b0fac79942c7858e3c8a321c4b11d6518ee104874c8c5718dc30f864d185e152425c921a8c3b04c40948926887b00348ee856f0c42055c331843d2561181609488da82af184488d811b0ad615a41d3935f0caa1814045820b019e055c14f46058c9a45a42fbc07b022a3fec0bd446f8bee2b6a0d9c71f0db20da423781b28503063c0ef427f850206cc36986d717f23f2c39582f904fe0da22fbcb19068e04f44ad80a9098e4d0a19cc6f10671105e2318d41082e15a41b044fb89f6452a090c6170c3204821b2c3650bee0f941f08da68bef3c241f68da48bbf11a429f45dd92e227741048a368b7f3fbc87985be8bb743cc7f783a30cf9) (ReplayFast.packedGroup 6 0x4bc0a68acf02ce05ae0018762829b048426d8ad500064be40038ad1040e34e2097c12109ba1f3a090c12102d62b52090c12f029a05b45688121206105b6551817709a605b44c88909029a04bc55180790c6204846dc416d840e05b40a68aa320622b440bbc5a3132105b60978037026205ac56a814d154605b42698909132218c403c8d7882db04bc09d816b09a62b520b5c12f22fe00da097c14d1546131456a89910b5605ac56886290c821ebc361816d040e059401f812f0246478c484416d898a2b5455189910b5605ac56886290c821e9c7f782f9024605342628ad5154626442d5816b15a218a432087a715a630749958ab082d7131456a814d154626442d5847702c72ac415a8ad2829b2b3c0a68ad5154616943b181630f4d059e3d3814b0b2905365678aa3029a24244c885a9041a01e433981630dda467412a4163959e2a8c4c885a9041a1dec8198ad2829b2b3c0a6923115462b3c4c88ad1098a166c2a18037072604c40ba415581062b520a6c99101062b542678aa30b5226445238cd915a5052e1068990824300dc10384cf09a62a8c484821f025a43541c68c2f1322242403c8ad10b46242401b812d027635e2087c19f159d043619881ba81e33c2c78383df1b5503a66048164819312041bf402b8056043c33a810c816b4a3c14b402b8996032426480b50cea03a4078842f005630bc2b480770a96160a015c0b501d219d4087802b01e2133429f850d055a0e340a5812116a22d341c1848c82970ab45c18b7907062b72090c4030b9630ac5b240f1816a19d42f3814b099a043c01580e90a7e1434156813b0bae13240648121164a03c45a3414ba52647c420b41219d4a3a8c1f68d7281e3172c156813b016a03c417a87090dc217042a086db06623a3a078c5cb0bf234fa074c4cd021e0cc42bc40dda53215aa064c4c9005602d40878675083a15ac2b7854b00a214741dc402b8a4a00ac0648675222230bc81880b5099213047ff40c98a4a149c33a84850bdd00ae05a87410c4219d404f801901360324264808b005600341d885f70a72198a015c0b509960064015814b04320594465889f119e048444140b5821e12dc28786210cea053481880b502ce198c30881570ada037407840b5821e12dc0a690310cea143c00680f102aa03a423080b5003e04348524155821e19d425b810d08210536287867502aa318c0a6834082ab043c25b86210cea059c9af8410821f043c31086750a7a17bc86381551fa20a4c331903d0b6201ea0aac675218e17bc29e810f1fa205361498157203d04ce2468adc824f16bc57587d91555043e266810e8243176431685cb0baa3ff41a38acc821f19d42f3810f20620ed4666410f8cea17a48188189076a076a086c5070a4214fa080c2431bc103fe31e92a081fb18848b640fb8dba257c107897e81ef18d439f40f188860554074c0f92535039e295848481cb038406880d705e5031e9848536817f088c00440bd934a48f44cb40bb8c2e159c25240678c5204cc2be4037817a2aec01b806701760c9449f813d15f102f655d834715f102ee01b87e500cd020610f856280cf29e44e1806716ce083437c8c2c80cf02041038067006e023e33986330e7d020601b867314f240c49488f85056e0022033caf916d2270c53c82e3234a1c0c3878fc4806f00dc021cabb15f22dac5b680031de23f4c2db8039868e0d7201bc08316d9004e021812700fa01a4267862107b20bec212817b0012019c01c8013000606b42378577017a02fc05d8e431aae392c086808f20a600d4349803700b202042618001025a272a05fc013008600242678127000611bc2bb806700d218f41238de50562040205ec043084a01f40338013035a08540fa826c8177010c03480130006002417d855507b202ec6e6810d0dd61ab42d940bb8026000c2aa83d902d5023e31e81f707763eaa009c0390086002417d806907b237a405d80131ca2023c7a0403980d205ec021807d00ce109431e862100aa17cc32d90010b1e49d418f4013817601a46f48043024e01f4033800905f615541ec81f505220e747288f5300721b1c82e8fa70d261a547a28f5d20a61a1c154822500260e6421083f6817702ec0ae8159008601a43f98067084a0ac422488531dfd02ee02180670c7a0ac418f40678086002417d8069013a027c048809b014200847288de91e823d7476c80e9055e019c05d8eb71ec606dc0848456811f1e1c363406787b2010c093808f001202ec25a80668177035c06a8043024e178a047c0a100423d7404d8e5105be109c7af404380fa01a41ec81f3011e15c41e8804305f614c405d809d013e026c05080211ca237a47a08f5d1eae3b64074932f08a61cf48438fb30e8a3adc18a8f490372227205dc621011e152403e81f3008601a40bd926509ee30ba047c07d14ae302c06a81f3073a15a403e8a57181603540f9900b194a186496485011802056c02a805901be033c63181e30346041a03ec0690ade15ac81883ad00fa023c13b87f9093a056c24b408f80d201f42b5854d206208dc3fc84cf065101f626782a702ca001c4e589e3137e172c0b684d111cd01a603483f50add01a603e800b024e49a4027806880fb00ec0058127009e133c03e85f30cb602f42b481f707e217ac07e819b0f6a48340418329008d01f602780c900d3)) (q (ReplayFast.packedGroup 6 0x27e17681af001a128c958809f183a0444409858e813f00340d784c7098a0bb417785b90c3218f40c592b1043a0bbc30a800d026a034c19884eb013d06be176800d0b1906a6006847f0166060402c92b08343130426381de8197077c19882731dfd022675c80cb0111061e1558fa10109038e19f81df0662002477a8ee31b3e3be471b823f085226fa06acb37010a0684555402f8986131400d802f098e403426081df215e188c0868331030e3bd41e78eff1dc6156c0b6402f82b600c400d8029005e0034311814501aa140c26384c50662043425e83c681ab00bc18b408b828a1384292846508d203440718515035e351c24582ef003600a401781490366131c2698fc3063a06a407e808b05de00bc11a920d06860d9406a81b50b5e000c83841b3a33e051400d81af0112056c19882b300063bfa0d7c4c3028a133c26484d10662077c77f8003035b0ab473441ab828a00c400d8029005e18842b38502821b056c177802f0c7a043440d4145828a0b220c3c48b05de10940bd858a828b0bdc177802f005200c4245801b09a205140c3862102f603f40a141a98c4212e40f241a58662041a081c7dd1ced027e01080a1013e0274081841b1eb9049e093846e829743c4087412b83be0d9406240a78c9e1d9c37d935280cf438c0874025921e03ac012890b00ce10fa012c12b014e043c0338025121d04ae0a58477025624120a5c90d0296240c0d280650c5a029c087806703be325c11389070a160eac61841a5921a1764487414b80ca029c08784cf010a45f42e5890e814f132c032406780ca052c26d808500ce24342d180ea80cf029c485814b00ca11dc26b810f2062081c033890e82970194053890b120a0c8407585a3121a04ae6179031071a1d42053c0eb00ca16a4190406580ca242c488890f002200ac0874065922200140328ef1122101962e4890e804b0044012832d0cd21cb403289111216240c2a28f6b099e0212032c025065a193c033812b05862472012c067040e009481880650b9624dc31685d9247a2452032c2072062009433e87c900ca24dc2ec8c79068e2452032c6691f96193c103903105ca004405380650c5a11bc26282f505861152053d0310022175c2ec919f08dd019610390310cfa1e0c03287c90cde0d1c48f867d0f9219b428c866f06a60d443db90a717621a0436b867b0dc21e0c2a391a10af6170c19a80a72116421c8be9318814f029c0d7406580ca0a1c3f140259206172c334867b0eb61b84818856b121a15bc2a0862d0bb200941c6890708ba052c48240678022019c48889030b96099c262890480cf3eb48718fef0e4e4a0448a4011800a401c2e58011067e06a44814011a00e172400287630f621c7c008890b25022472008c005184a3fbc313852f01d600440d28c1d08ee23fc48681232202151c2ec8067047a0be2008c005184a3fbc31f852f0022081c0d5401197b200420d5c2a709cd06a61038bd8834b001431f8a1d034905d6098820d05f205d419c870a810b021449741179f16337c32782cf040e1c3412b829a810b045c33991250109068e326905b25e50216042891312020d1c0b685c90ea9021608b80eb010a23ac2e684c5124e19a41048131226d021608b91dd0c6200ac3eb81a31b2240c46178327040e0e340ef90dd06e6021449341a3925a18b4489923d120104ae10680ea822f24c448980050ec60bfc48040f182561812075c0eb11c203c446a8755068e234a078c5c911c903ae01580eb0ce6133c31880c5022e30bc2b4854b0b0603c208bc8df01d619cc26780c50c6a068c46d87d1071a06a430b854b0a92159c471858311ca06ac24987571eee470c28a8517097e23741fe8117030607ec46c41ab871a068c46d85fb018106a62b582070346437446d41a3898a03ae4738627034606a40b280051ad6048c07588d28353239c5e887a7040e3fbc0d182f90246069446c932b11c906961d784c32049068e473917f11b503c60ef857301e101161ed8044833f04ac1654189895206a2062c18912ee06ac0d180d509a6131446b81df135204ac09d922d033e39dc0d2855902da03142b741898312266406dcd1701b61c9a0d5c4cb01a906960d289648347068c0c441a58b9a26c20d1c207033f04c417c8fef0e4e266494089888313035426289a881ab26cc00280d482ef00ac0b640d593661d8c4cc82ff131103161c6818901aa03145978a9f02d60bfc0bb40c5871a03120abc65102ad03168bf80c5155503561d9819f0052034c06a802110da221c1d2813f06be04c474b41898312172c58e80c51539062655481890e4e4a04574419f87660e8431087e50ce6477417b85030ace10f20cdc207036506268798fef21d62cb20c2c2ff15bd03a687185fd040e1504074417da2fe2a7a0bbcaeb22fe2b7a0b6caa502da2b941a3813d09a624aa0b6cb4105d6000c67a8b290252131c49541678bb245220b1c49b006d00962a3802482ab133c0c28012829b0b4c8e591f682971edc66886b90a2a12242e0412f80b615ba090c11b09d9043e0878121099e0552087c121021e133c56a410f825e00dc0878acf02d6176c3d3410f821e000c090914702c5043e0018ad10c5219043d3877b025e00dc090814d040e043c153814b159d043e5588165021d053600186410f4e3fbc09790e1006d04be09084db15aa) (ReplayFast.packedGroup 6 0x25404b90a7008a21cc19e8850808b1d8404a809917cd010636790a71762219a01ad0f10049008e0d0800f0652008c01a84c3001e01140b680410106173c21a4045898638dc1388efb008a3bdc34d8ef5098e0a22022cefb008a3bd41f38efe808b0dec8f0404181062c92011c035001e09c426084c703be0cbc7348e370082012477b80231df2114c1b8804509d23bec0768427014602b2022c00f0982131c19781df1cd200d471b80491dee008c77c837108a601041388491008a3bec0768427015a1a8c843806f07960f8404183371996120a022c0451c6d008e00784c30982008c26381df065e00d40248ef71c6e12448f88ef5008b011477d402387f21304263832f03be142420a8023077e0e343c785b90c4a014419f8fa10aa2474c4aa893b0b9e10ca024c4c1098e077c0078271096a12b48bc8ef91d5a3bf40df8e69020a018c71b8041020e3bec07687d3084e0a9405686a320de053c1aa90df1de500d607a84c3001e00d4091822b009e128c14e80830091013e00780ee806b003c07784c10986003c26380f503be00d414e80830aa100d60ef80f501364ca43c78057155e00d4066837b02be3e84835808480932bac89e8a6c807f1a4414d4033a21e0a8a018c35b0c5d00be40880bf1079003e26184c70c4611fc31e809f0032003c01784c5006201ac10f826080630d84239402f898e003c00c84c5013e11fc0178c8f006200cc260805d00b2013c0c0863d25420cc40ef834325fe12d41e78147088201b2019c47f0c4600bc00c863d0f2a003a018c47f013e188c0178c37001e00640188511062611fc31e8019001e131c017809f0c46323c0188731101a01247d5821d00aa143426381df098a0cc4284800f001618f401984b3062a45147618e90806712c40c34031805e188c31e800f08fe3eac00c91cd043900be263800f003218f423f86110ca600bc018858500ea4ce42524031801e131c23f86530032087c0bd803126720c2c97e84a48063003c263847f0ca600bc04f8019007e00c410f80330c9a184431e800d0b2e07bc7b88a87053e1304252855f0cf2017c259403f88fe016c03a84c1007d01d632686110c7a0344634817b0b0a0c2c187807480b7194c308863d08fe1304252803f2672161201fc64d0c7a4a3489a9097225a12cc10f805e805f1934263800f07a60f547de928d043e05ec1858114801f131c2618019098a00fc260800f2026077c19f833703160cc477a8eff0ab63b8a007c49f001a0a8402d809f0032131431e847f0c46003c1518eb900ae01dc328802f0a6901de9378662801f003415080190c4601dc75c855f001e198c0bd841f061601ea007c05b051a081400c855f00ae03e475c809f007e1304262863d08fe188c3288c8f186e14d40ad80ab0116022400784ad08f21642044c09f0ca2323c10180888117022c1a240ab8afe1604055407788fe016c00c863d0c460ec415d807720f902262c884b5015d01de1d882bb0c9a042c1de878f1f7a110a036c7550d022c3c575836f15e9016e01f84c10032131404f863d001a11fc311805b03020444044806d191e154c10081ff053601dc055c3310ff204aa03bc63d07ae12d4070903f064501b601f8019098a01b202dc03f0032131423f80ab094a194c02d807702d902ae01f8019098a027c055806d80d601b2055c63d0c460e04647407780460cfc5a3842f0b5e45ba036c00d08fe194c13084a500a2022202dc019013e18f4006847f0c46323c1c0805b070a02aa02dc09f191e006431e800d08fe188c03b8089003e02aa024c38503fa162c2a9403f807e0064029805b098213142508447019500fe01f800d0542012403680bb0c7a11fc04f8623191e00640fe8553040608c42628331257e054205dc09f0092323c01f84c506624bfa036c09f0092323c01f800d0c461284331806d015f192497f406d801a012404f8c8f0a9e00cc05c4049807e003404484a309820bec1c5840706ee0124031806d06d6436c30482650e8a042435a866503d207ac1cd90bd079901b60bd864d0ca211fc03680af1f5201ec18580c3083e17b2057c17b0c9a18f423f84bf0d4a3ef403d90b90616107c202406d86ee05ec326863d05f615c403684bf1f7a01ec18590cb0736107c13281e9080a0aa4380406d8c9a184431e84ad1f5201ec185909d0b2d017e0bd90bf00f500fe00686c1003a014c9584019898e01b4009809f034a323c2a5854d08fe03f4262863d001a188c116928902b602ec28685110a12084c00c8143026a085405c8081007e014c071403f801a027c0d28c8f0a9a11fc07e9289098a152c311863d045a056c05d850d0a2200640a18081042a04d40ae803f096a017c05781dd079e154200cc01908da0a842dd856703a102ee311863d013e11fc0d280fd045a056c647800d025e129405d82a1026904be0d286230c7a027c23f80fd045a056c647854d251204dc02c812e834b131c261861122261314806926e8157154c239801d0801027e30c809f0ad202aa06acaf5163611d43c640ab898a130c055809f05de0bb40d440ab898e027c0d082ef0156069c06a82ed043a015439881a481ab131c04f80ab067e03540d082ed001a4ac475c8331053906a60d484c7026e404a04fc1af05da0bbc04f809b006a185409a8361073e003419580b6831705b45c4917d16ad))) (q (q (ReplayFast.packedGroup 6 0x2aaa02fc8990c9a0484247812701fa0bbc004405182620e8c8264047806e4bbc08740158d120052017c33f040e05ac3d38fef000600ba01dc18d1f5d007e4b580668027007c00986730076034c06680468077017c00f8087002608bc01586210076142c13c862b0c1a1534028405f810e19cc2678013045e01dc891803b203219340648cc50b4d011e2f7912f05e500ee00f86730056049200fc013224619cc80c92a3010e103c31b87e5045e133c318801f0076444431085490b2601ac199403b8c420c3c058847d0616080c94684ba803f007c80092cf02364b32009c4c5008e182c33985b523ba00ac14080130016134c09d8327087a00ec10b85ad020617ca009c02b008e184426280130a26003461840138ce6011c30886210bde182c2da82db0a92185c0058013103a456411c82b6808f021c01587e5064a077c262856b027615a406e91dd0356011c2d681030241011e2b585690ce601c406e8621099e18d41bf86db1f861e4c6848327001612fc92b805f00e500ee2a4854b0ce6133c2c1912c805b18fc00bc0170012003c0184017801200b40078016805b0024006800f0c9e00b454d8ac30262066c1334017813200ec1728347002e40c4103870680772b742e58ab6802f11bc3168347002e0b3c8628f910e4e1034019cfef25dd005e0068017006617aa018c16b02ca1e9c1038fef0cfa0014017d0e305f2096c2e58074805b33040b98029868e003408b4017a3ba033c16e826f0f16028a009c3fd229e1412004d1dd00260d6c19482370012020c237802f001a3e1c0238f49007615d47a58f7108ce121414d8f43040e091405640138652020c8ee86210a9230bc818863925a6005c06e820706b63e1c01892fd1e92497c01082150606044c1708e8b098e1c1c0b9400ba3ba1884005801301a6037c07081d303aa14ac8a8807b005200b40418f87065208cc0048f490076152406e830280770ed423785751e9500b631084bb01fe152411a40298ce618d468484a7056e03f43424013801600ac009854925a614b432680628027002c8ee8051002615ac2a5800d23ba00a4041835b00fa02e41949283008d00a600691dd0026002c05c803a8027003400591dd040e085c0288013005200b404d809300da13ac07f80828027002c8ee801300a319cc31a85b503f212c415b8323207e030c2f44013a3ba004c05883888027004c005803b81fe40fc06185ea80274774041835b046e0ca40098f8708de0024023811b02423d24316846507ae00ec2ba80bd090a0402005c00d0015004e04180908017186406e85690c364774015800b013a00a401680a101a6035c178852d001e2e1c0aa83b8801718642b5820701ba15a417085150026134c00583290562003c2c784b9060e1e4c8a786a900a202ac14b82cf05b6022c24285e3032e01a2045c5150a5211a4034c09508de035479c816f0265002e00984d30c3203742b4856b0c2a4774015806905e2048409a813f02b21aa4005831903aa40fc04b400b8016064c0a4856101e501a6177808306b612b41428237008d004e045833100620664009806902260464041835b1f0e05040244031866200ac0ef806f010600c2045c61901ba183c33985b5064e163c18386bd011502b64c28fdf134902ae16e9269052a0a7a051d2a7052d027e2e590cc81332bd42e58b1a812311bc1038a57065200240488a4f14ea3eb4544409388de21a446780931105025e80480b4812b400c0b540938c5a059a048c22305c6269495c899680670a5c7b8801d016e00ca045c67301ca169a043c67301ed01fe15c8b01010e2bf403f8207133616845ec8a8e80ff022401b807f0a2e2bdc28a82b91602021c045808315f618f40b282a70a16321c40e8d208117021c57f82b91602464457e407f85722c040438afd1336168403f90048113266c0158afb041a132c580808b14aa05ac3d3877b00562bec0438afd0b320222045c4cb160200ac57d808705162bf2044d03315fd021e57f8a8f01122c04002900717b217241038086811336444388a8f0112280c0458cdf0b9617245768afb024230bc81881ab056d022e10390310ef902262e68cdf040e083c043d03115f501de89785ee80eb126c556404180821a5a00ac041002901be00784e680db447411a406b8ae20f0c17d851f03464a34043839b061a10141bb82a900d6099438090b903ce07b495a83cc80d7073485c4063890e03f202dd17f16c5015609685be80a318e478140498092248a011c4210045013e198804e80930194473834705ca1bcc47783310092251c027842b005625742e48958809f04ec0ef81ac8093003c260835b065e1cd2020c041010605ac3d386d1174d011610384d480830114027804900a200dc262804080a322c404a8099012613e43b486d9176d013e04a80930f220104024804f00aa00ac0284055812a026445c84f9098222aa028c0950132171445984f909ae228a027c041012a024c3b486d90e1a00ac02785c50362135c2718d3c809f025404b887d067a2182022c049174e01143674049812a025c024886110fa014419e404980a2010404a80931762012442b85c90782013a024c04100a22ec441f80910132025c5d380490daa1b5c2e586e10e5621142e38d170ef218ac40f40518e3a1b5c5d3404f898a212a024cbf9174d01060208ba6808b) (ReplayFast.packedGroup 6 0x28ea017c00315b900b60018ab6804f000c4ff401b80062b0a008c00310d100164cb80038006004480380270106011431f802d003e025c0019007004e0114016815723ba020c0b587b10e3e1eb436f80050c7e45fc03f884d06ce04841a1801b05de01dc31e92a1198a0262016c08302d601a4016802f0f4e3fbc97782ff00fd00be002849b13ee1734560402d8082020c0b587af0d861e9c7f7863f183a01d409191e3098e0192013c08302d61e9c7f7802d047601d4018401f898601b2008c02b0007000c0028ef1004e1d8c3d38fef0c4e0114028801f00ce01bc97684c70021007e00287630f4e3fbc01380030982007a013c0051de2054c001c083000600143b187a71fde00bc0078026805f01448bf800f1579009e33a803925de0222001c0030106001400781628007020c00287630f4a3ddc00183431fe6145402380190c9a003431e8487005e009c162808a805f40fc3828197190e0622001c0470032000c0028ef1001e18fc017841302e201ec3ef8085001a33bc243863d0c9a056490690bd00fa154c18b80e7040501ee0068cef05da0014778800d001e1934017850b014a01ec2c680b302f1000e00181de80df014493e8a3480cf2b5c2e689fa808f1f345e8404580a20114301804500a2264c033897f02d61e9c7f790f10252131c4704045808e026c041816b0f4e3fbc037820705f2048c02280750f5e1bdc0208c1d24d6262a037c0450136011c041816b0f4e3fbc03a852f0c7e1354037899504a2258203ad0e3040e01d204dc09b012f2f443d8917f012d011e261809b000a1d8c3d38fef008e438a04dd17f1319011e10382a702c9011604d808302d61e9c7f78047013a052c087812921c60114075409d8056026a023c09b010605ac3d38fef0056011a04dc05113a6020c0b587a71fde264c97790f1138a04a426c88e080eb01d40b2409984422b041438abe80a346b4041816b0f4e1ec4028800f0bb62b0404bc2c300fd00e60b587b10e3e431487c8038812713f400c4051810605ac3d890070b9217442aa8259058627f2021c6170125000e266818f0086131c04181590006198481e926325b2014460b8515012d014625685891e923d8c3358f608087010c33082350cc240f4041818f24c5010e330808305da010c0f9903d2419010e04182ed0cc205240288043001a02640c78c008133071c272851a80a3010c0068cee8087131c041816b0f4e1b4431f825d013214541ac801900a20fec28b804302620a0a028c51702d61e9c8798fef000618fc0284099898e0264041405180a2010a04cc16b0f5e1bdc3d38fef0c7e14cc021896b21c1025e00188cd02c5025658a8ad9015204c48ed8b72803b007405992b0807f03c43414027804e00fa049c027047102460138252811f009c222408b804e41f2043c0270be90216013860c80fb009c0fe407b804e198a03bc0270c2e0e3a039c50b003101c62d4807680d70b8c1a4870680b70e4c02040198032016c009806b129203ac10680731d1a17244a6406b803201c409480a900d601ec020898f0252083491391e280f7133c00c406b825202a40354077899e0102039c4c5095d01c6114801880b7134c00cc019161645fc03f8083161205ac3d38251001e281200cc01900ee2b3200cc07700b6020c0b587a7159645fc1288ab9003227e202dc08302d61e9c33e805b00e201ca02dc08300f6172402d407b810645fc0078b5e80ef0c241a380a9027a04c402484c716c901d60028a1d1ad5016e007805a80e728b42de8b7e80e346b4515406b80262b1a034c2a7228e0e9c08d828f02f209aa033c2fb0105009e013831a80bf020c7c3402780be009c0bf861f0652188410d8c9f09be03ec920834919ed017e2ff86070c3e017c15f82bd2541017e0138fd10c42086c167861f18da17748c384de8083017c2658041098a017a020c041006e017c039806b00ce05b49188085025a2cec2e490cc8083019c0348041164e145c0b68b2d0b9233fa020c06702da01a4038888915c2031459a820d0b920102038c06b00e6017c918819f010901ae035808509a6017a034c07300be01d41928071002605b410d82d700d101c602f807300ea0c94062864d0c3e004c339800d0cc60204140813b0c3a142c6b18e77028e0934746406b818a01ac59c8b2b15ce04b469280550d7e1c9c3b8816906d20d9c299824f0cd601c203ac05f002601ac0b6807516562b9c2ed872725022a9a03acd9100bd01ce02f808f00e5010633e8755189233fc32587270ee20d341a5844f018e0102039c06b14d22b9c033816d018a018e171834900c501ae316805f002605b4062859d00d601c602f80c5002605b4106843f15d24524554406b80be004c0b680c50ae217649658aa9041a4b52034c1df0276187473040678026017e02f806900ce05da034c05f00d601a40b6807102d61e9c3d28fef0cfa0ea431380730b9a45fc50783af0a2211ec07489f280e705b4509917f018a2cb410490b7183901c6041805e80d701a40b6800900d601b6263806e80d7017c0b587a71fde05f4977818480d3017c033c08302d61e9c87b866901b217242ed800f1659018e106870680bf2aac02f8b370f122baa02fcaeb00be2854062820905a605bc555405f80be2c945558b470b96193c1618aea80bf017c1758b4702da17240078b2f04c6)) (q (ReplayFast.packedGroup 6 0x92000c0050056002400981310006009c00e813b000e0034287843100020c040088061016e0104060849921ba17e42fd82e105ce0ba43ab803d01220fe41bc80150052092400f4011826200ac00582d1003d00360028003003a04ec00480130056077c00689510052274a006c021026239dc8d782cb08ba01cc04284311ac5000e0028009002600ac00880db0262433454182690596003403680730005002600280130046016c016802f026200248c0402f9a5a04c406082e3005e00744c1402f800a04ec73b402b800a01fc015802f001e00b602d802c805f00ac002807f134617248d9402d812a05d2015c02b00362472015c005004201fc096802310ee00ac016802f0a1e318c8de84b7152a177c242838300ed00be0028b0d00fe04b40b0802300aa1dc4007813b0a6e002c05a8e76805b001403f812d04b24332015c005162601fc096809f15e500a603c800a804b021473b401d80520072011c01d00220a0200fc025067600d2003c007004609fa003c02300fe001c075800f04120be438586f1003e005c48e40078022077c09d8023001e01fc73b800b016a001a011c45521da17348db803e803f016c22e401d8046008400f40078036007400340039862000a014c3250005009e31b8002804718d400140218ce6000a00fc5b5000500262ac8008800f000c26780019d4e007c00380011d0e008474d808504be35d2010c003000e00047438017041635d4010805d1cf6093426584d3096a03ac0ef855c804300143ae4007803e3a7c003808d26ba3a6a000d1a7000239ec0118e9b00ba0dec0108c23003e1e142bf84a9010e0ada011c01f010a35d40c8821e8003000474d80851aea00ec73940018496469c1038785004e162402b8e8100020aa47db8022804f0dec3c280050095008e001801f0b3e0bec377401f8006134c0018efb0996077a00ec0050275006600881de80270064009801700fe007453d801b23d2250200ec003099e19cc2078941027601e4265800300fe34f426781df04fe358c512800d0101004e00c80030026271200cc0030032132c01b401b89a6000a00cc07f0a5e006400d820d029a01ac4f580030aaa086c33984cf081e02540ef8ee48037000c00c867300fe006c4b4827f081e00fa00dc01900fe289c8c9897a8033006403f89c90b920b044c64019800601fc29780630036006426785c9012a0d5a00cc0030ce6133c006840f03be04ec040894521da006200dc00300e210fc53e401980f2358a00bc013000500462658002801f133c001400b825a015422840098aae4352001c0050012000c0164009801200e4024827e8013000c334864f1f96002400d82f9001a066a004c0290007002400185d30071000e001800900ea003c0184009802e000e00480030b92007a004c02b0176008c8ee811b001a0074004800b00221f247f7802f040e0a8481881830ade02e42c7912d0f02116c07f401180460024015804f02b2002c8ee811b001a00740ab8033004e0044087801b0242163c033808f225a03f4165926d00e6006438280428067020c044858f00ce03f4056809b18f1009e09882e50046002c004802b070646d4039806f071a498461792de804700ac034802300e6007c2e68047004e028c01987c9008a10dc05640458bb215c403791c318f2145405783110125008e0228023004d01160158023008e06740224049803618ec0584039804e00e405180a8805f438c00d82f8805b01fc04590cc8047173400f400f826201ea002c4c7098a0014197805f06b61d2a003cd751d4e028474f4005800a004c002800f0982131c0248023009a014c0ef8007005a019419880a500f2367a003c005001e008c02c8006805b077c0164023898e1304011402d86623bea007c4c7009204a4263800f0982077c2f8402383be012409485f0801f00140079163028a008c2a48b930ad9008e8b184c702190016262800f015600bc288800f012e000c00280750046029a002c099005a00141a7807c8133025c66f402f898a00bc007800308fe1594091802701323302017c47f098a00bc262800f08fe12941c684c3098e012405980bd0132027433480b5235102f600784c1008a026462440238986008a00dc13100350146028821081771344027404187c6010205bc3e9008102d61f6804081430f94020407980f2010204ac5a9008102361ee8040810b0fac020401989fe006203bc523003101be243801880db193400c401d842e0072033c61300ed002600980088087184402140658a224aa2028c5550119005e00b80a0806309fc036402f8aca000a011c3910081007e0178031004600ac00f80088047008c0378031005e1304032800f00a1008e0188023005d00c60338031005e09fc09484c7009101960338139012a0212017c06500ce00bc94080330e4d025603381390a2a321c01781950531000e0018094809f000c02740b3800610e2058c003095501260018048815f000c1b140ad800611ba055c0030bb9029600189d68147000c24a40a180060cda04ec00308d5026e001840c8133000c08e40978006047a045c00302e50226001927a810b000c5c54083800622ba03ec003153501ee0018b4c80eb000c511406f80062d6a036c00315e9019e0018b1a80cb000c5bc405180062a22023c003145101160018a328073000c50540318006) (q (ReplayFast.packedGroup 1 0xc00083b70276004c02d8005002604c400c8e6c8007001400d813b1a7a00040098003000a006c09d8d3d00020edc0118e6c80070014028800b0046) (ReplayFast.packedGroup 0 0x3c00b801b000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32798 : (runProg 6 (evenMask 217) (s32798,get4 s32798 0) p32798).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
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
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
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
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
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
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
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
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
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
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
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
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3918 := (m.poolC true [28] [2, 4] 0 1 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4029 := (m.poolC true [11, 50] [2] 0 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4325 := (m.poolC true [26, 37] [2] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4329 := (m.poolC true [26, 41] [2] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4381 := (m.poolC true [28, 41] [2] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4481 := (m.poolC true [35, 44] [2] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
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
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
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
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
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
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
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
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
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
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  intro h14 h16 h26 h28 h30 h46 h63 h64 h78 h84 h90 h93 h96 h104 h107 h108 h116 h117 h118 h120 h127
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s32798 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4152 u84 84),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u65 Z854 65),(R Z5236 u96 96),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1877,Z6092,Z1877,Z1877⟩,⟨(R u121 Z2950 121),(R Z6864 u104 104),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z165,(R Z4462 u96 96),Z165,Z165⟩,⟨Z1092,Z5483,Z1092,Z1092⟩,⟨(R u121 Z2115 121),(R Z6316 u16 16),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3323,(R Z7102 u104 104),Z3323,Z3323⟩⟩,⟨⟨(R Z386 u104 104),(R Z4814 u93 93),(R Z386 u104 104),(R Z386 u104 104)⟩,⟨Z1359,(R Z5615 u96 96),Z1359,Z1359⟩,⟨Z2345,(R (R Z6550 u28 28) u104 104),Z2345,Z2345⟩,⟨Z3550,(R (R Z7452 u16 16) u28 28),Z3550,Z3550⟩⟩,⟨⟨Z584,(R Z5097 u84 84),Z584,Z584⟩,⟨(R u65 Z1695 65),Z5826,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2652,Z6758,Z2652,Z2652⟩,Z3784⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z4316 u93 93),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z917,(R Z5264 u117 117),Z917,Z917⟩,⟨Z1924,(R Z6150 u104 104),Z1924,Z1924⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6893,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4560,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1127 u118 118),(R Z5524 u93 93),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u108 Z2175 108),Z6370,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨Z3373,(R Z7156 u116 116),Z3373,Z3373⟩⟩,⟨⟨Z436,(R (R Z4834 u96 96) u117 117),Z436,Z436⟩,⟨Z1392,Z5658,Z1392,Z1392⟩,⟨(R u107 Z2428 107),Z6620,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3611,(R Z7566 u116 116),Z3611,Z3611⟩⟩,⟨⟨Z638,(R (R Z5122 u84 84) u96 96),Z638,Z638⟩,⟨Z1744,(R Z5970 u16 16),Z1744,Z1744⟩,⟨Z2675,(R Z6784 u16 16),Z2675,Z2675⟩,Z3835⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4372 u93 93) u96 96),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z974,(R Z5420 u93 93),Z974,Z974⟩,⟨(R (R Z1973 u104 104) u118 118),(R Z6216 u104 104),(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,⟨(R (R (R Z3092 u44 44) u58 58) u64 64),(R Z6961 u28 28),(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R Z3092 u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z306 7),Z4668,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u71 Z1165 71),(R (R Z5547 u93 93) u117 117),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u108 (R u107 Z2269 107) 108),Z6416,(R u108 (R u107 Z2269 107) 108),(R u108 (R u107 Z2269 107) 108)⟩,⟨Z3434,(R Z7296 u16 16),Z3434,Z3434⟩⟩,⟨⟨(R (R Z492 u78 78) u90 90),Z4862,(R (R Z492 u78 78) u90 90),(R (R Z492 u78 78) u90 90)⟩,⟨(R (R (R (R Z1547 u78 78) u90 90) u93 93) u96 96),Z5696,(R (R (R (R Z1547 u78 78) u90 90) u93 93) u96 96),(R (R (R (R Z1547 u78 78) u90 90) u93 93) u96 96)⟩,⟨Z2507,(R Z6680 u104 104),Z2507,Z2507⟩,⟨Z3651,(R (R Z7650 u28 28) u116 116),Z3651,Z3651⟩⟩,⟨⟨(R u7 Z725 7),(R Z5149 u84 84),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1764,Z6006,Z1764,Z1764⟩,⟨(R Z2740 u61 61),(R Z6808 u28 28),(R Z2740 u61 61),(R Z2740 u61 61)⟩,Z3878⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4407 u93 93) u117 117),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1044,Z5443,Z1044,Z1044⟩,⟨(R u71 Z2018 71),Z6268,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 Z3209 126),(R Z7068 u16 16),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4762 u84 84),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1235,(R Z5590 u96 96),Z1235,Z1235⟩,⟨(R u108 Z2286 108),(R Z6476 u104 104),(R u108 Z2286 108),(R u108 Z2286 108)⟩,⟨Z3498,(R Z7398 u16 16),Z3498,Z3498⟩⟩,⟨⟨Z546,(R (R Z5059 u84 84) u93 93),Z546,Z546⟩,⟨(R (R Z1604 u96 96) u127 127),Z5763,(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨(R Z2582 u58 58),Z6732,(R Z2582 u58 58),(R Z2582 u58 58)⟩,⟨Z3733,(R (R Z7766 u28 28) u116 116),Z3733,Z3733⟩⟩,⟨⟨(R (R Z808 u78 78) u96 96),(R Z5185 u84 84),(R (R Z808 u78 78) u96 96),(R (R Z808 u78 78) u96 96)⟩,⟨Z1824,Z6046,Z1824,Z1824⟩,⟨(R u120 Z2858 120),(R Z6839 u28 28),(R u120 Z2858 120),(R u120 Z2858 120)⟩,Z4028⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4170 u84 84),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u26 Z875 26),(R (R Z5243 u96 96) u117 117),(R u26 Z875 26),(R u26 Z875 26)⟩,⟨Z1893,Z6100,Z1893,Z1893⟩,⟨(R u121 Z2954 121),Z6871,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z189,Z4481,Z189,Z189⟩,⟨Z1103,(R Z5504 u117 117),Z1103,Z1103⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z6326 u16 16),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨Z3331,(R Z7126 u116 116),Z3331,Z3331⟩⟩,⟨⟨(R u1 Z398 1),(R Z4819 u93 93),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1370,(R (R Z5628 u96 96) u117 117),Z1370,Z1370⟩,⟨(R u126 Z2380 126),(R Z6568 u28 28),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3568,(R (R Z7469 u16 16) u104 104),Z3568,Z3568⟩⟩,⟨⟨(R u108 Z588 108),(R (R Z5103 u84 84) u93 93),(R u108 Z588 108),(R u108 Z588 108)⟩,⟨(R u65 Z1704 65),Z5841,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2658,Z6765,Z2658,Z2658⟩,Z3800⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4322,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z941,Z5275,Z941,Z941⟩,⟨Z1931,(R Z6176 u16 16),Z1931,Z1931⟩,⟨(R u57 Z3020 57),Z6898,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u14 Z265 14),(R Z4574 u117 117),(R u14 Z265 14),(R u14 Z265 14)⟩,⟨(R u7 Z1135 7),(R (R Z5528 u93 93) u117 117),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u108 (R u107 Z2217 107) 108),Z6380,(R u108 (R u107 Z2217 107) 108),(R u108 (R u107 Z2217 107) 108)⟩,⟨Z3384,Z7179,Z3384,Z3384⟩⟩,⟨⟨(R u26 (R u14 Z452 14) 26),Z4841,(R u26 (R u14 Z452 14) 26),(R u26 (R u14 Z452 14) 26)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u96 96),Z5666,(R (R (R Z1442 u84 84) u90 90) u96 96),(R (R (R Z1442 u84 84) u90 90) u96 96)⟩,⟨(R u107 Z2438 107),Z6632,(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3616,(R Z7589 u28 28),Z3616,Z3616⟩⟩,⟨⟨(R Z651 u93 93),(R Z5128 u84 84),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1751,Z5978,Z1751,Z1751⟩,⟨Z2682,(R Z6790 u16 16),Z2682,Z2682⟩,Z3860⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4381 u93 93),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z982,(R Z5425 u93 93),Z982,Z982⟩,⟨Z1977,(R Z6236 u16 16),Z1977,Z1977⟩,⟨(R u108 Z3116 108),(R Z6993 u28 28),(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R u71 Z318 71),Z4703,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1172 71),(R Z5561 u93 93),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u108 (R u107 Z2273 107) 108),(R Z6432 u104 104),(R u108 (R u107 Z2273 107) 108),(R u108 (R u107 Z2273 107) 108)⟩,⟨Z3445,(R Z7301 u16 16),Z3445,Z3445⟩⟩,⟨⟨Z514,Z4877,Z514,Z514⟩,⟨(R u63 Z1560 63),Z5711,(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R u121 Z2535 121),(R Z6704 u116 116),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3668,(R (R Z7739 u28 28) u116 116),Z3668,Z3668⟩⟩,⟨⟨(R u71 Z740 71),(R (R Z5153 u84 84) u117 117),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R Z1790 u43 43),Z6018,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R u62 Z2777 62),(R Z6816 u116 116),(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z3882⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4416 u93 93),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1072 u117 117),Z5449,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u71 Z2023 71),(R Z6288 u116 116),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u63 Z3230 63),(R (R Z7072 u16 16) u28 28),(R u63 Z3230 63),(R u63 Z3230 63)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4771 u96 96),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u57 (R u26 Z1245 26) 57),(R (R Z5594 u96 96) u117 117),(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨Z2295,Z6492,Z2295,Z2295⟩,⟨Z3505,(R (R Z7413 u16 16) u28 28),Z3505,Z3505⟩⟩,⟨⟨(R (R (R Z572 u16 16) u28 28) u44 44),(R Z5063 u84 84),(R (R (R Z572 u16 16) u28 28) u44 44),(R (R (R Z572 u16 16) u28 28) u44 44)⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),Z5769,(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R (R Z2607 u116 116) u118 118),Z6737,(R (R Z2607 u116 116) u118 118),(R (R Z2607 u116 116) u118 118)⟩,⟨Z3741,(R (R Z7810 u104 104) u116 116),Z3741,Z3741⟩⟩,⟨⟨(R u1 Z814 1),Z5211,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1831,Z6056,Z1831,Z1831⟩,⟨(R u120 (R (R Z2926 u116 116) u118 118) 120),(R (R Z6846 u28 28) u116 116),(R u120 (R (R Z2926 u116 116) u118 118) 120),(R u120 (R (R Z2926 u116 116) u118 118) 120)⟩,(R Z4036 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4184 u84 84),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u26 Z884 26),Z5252,(R u26 Z884 26),(R u26 Z884 26)⟩,⟨Z1898,Z6114,Z1898,Z1898⟩,⟨(R u121 Z2958 121),Z6885,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z194,Z4495,Z194,Z194⟩,⟨Z1108,(R (R Z5513 u93 93) u96 96),Z1108,Z1108⟩,⟨Z2136,(R Z6338 u16 16),Z2136,Z2136⟩,⟨Z3341,(R Z7134 u28 28),Z3341,Z3341⟩⟩,⟨⟨(R u65 Z418 65),(R Z4824 u93 93),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1376,(R Z5638 u96 96),Z1376,Z1376⟩,⟨(R u126 Z2391 126),(R Z6584 u104 104),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3574,(R Z7491 u28 28),Z3574,Z3574⟩⟩,⟨⟨(R u108 Z592 108),(R (R Z5108 u84 84) u93 93),(R u108 Z592 108),(R u108 Z592 108)⟩,⟨Z1724,Z5954,Z1724,Z1724⟩,⟨(R Z2662 u116 116),Z6772,(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z3809⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4328,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z961,(R Z5294 u117 117),Z961,Z961⟩,⟨Z1943,Z6192,Z1943,Z1943⟩,⟨(R u57 Z3033 57),(R Z6933 u16 16),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z289,Z4623,Z289,Z289⟩,⟨(R u7 Z1143 7),(R Z5535 u93 93),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u108 (R u107 Z2222 107) 108),Z6392,(R u108 (R u107 Z2222 107) 108),(R u108 (R u107 Z2222 107) 108)⟩,⟨Z3390,Z7204,Z3390,Z3390⟩⟩,⟨⟨(R u26 (R u14 Z459 14) 26),Z4847,(R u26 (R u14 Z459 14) 26),(R u26 (R u14 Z459 14) 26)⟩,⟨(R (R (R Z1446 u84 84) u90 90) u96 96),Z5680,(R (R (R Z1446 u84 84) u90 90) u96 96),(R (R (R Z1446 u84 84) u90 90) u96 96)⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),(R Z6646 u116 116),(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,⟨Z3621,(R Z7594 u28 28),Z3621,Z3621⟩⟩,⟨⟨(R (R (R u14 Z677 14) u30 30) u46 46),(R (R Z5134 u84 84) u117 117),(R (R (R u14 Z677 14) u30 30) u46 46),(R (R (R u14 Z677 14) u30 30) u46 46)⟩,⟨Z1756,Z5988,Z1756,Z1756⟩,⟨(R Z2691 u56 56),Z6797,(R Z2691 u56 56),(R Z2691 u56 56)⟩,Z3864⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4391 u93 93),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z991 u28 28),(R Z5431 u96 96),(R Z991 u28 28),(R Z991 u28 28)⟩,⟨(R u7 Z1987 7),Z6248,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u126 Z3195 126),(R (R Z6999 u28 28) u116 116),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4753 u84 84),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1187,(R Z5567 u93 93),Z1187,Z1187⟩,⟨(R u108 (R u107 Z2277 107) 108),Z6452,(R u108 (R u107 Z2277 107) 108),(R u108 (R u107 Z2277 107) 108)⟩,⟨Z3452,Z7340,Z3452,Z3452⟩⟩,⟨⟨Z520,Z4883,Z520,Z520⟩,⟨(R u63 Z1568 63),Z5730,(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨(R u121 Z2548 121),Z6715,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3690,(R (R Z7743 u28 28) u104 104),Z3690,Z3690⟩⟩,⟨⟨(R u71 Z748 71),(R Z5170 u84 84),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u107 Z1799 107),Z6028,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R u62 Z2790 62),Z6821,(R u62 Z2790 62),(R u62 Z2790 62)⟩,(R Z3980 u84 84)⟩⟩,⟨⟨⟨Z141,(R Z4432 u96 96),Z141,Z141⟩,⟨Z1076,Z5456,Z1076,Z1076⟩,⟨Z2052,(R Z6298 u16 16),Z2052,Z2052⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z7076 u16 16),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4799 u93 93),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R Z1282 u90 90) u93 93),(R Z5601 u96 96),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨Z2313,(R Z6516 u104 104),Z2313,Z2313⟩,⟨Z3519,(R (R Z7442 u16 16) u116 116),Z3519,Z3519⟩⟩,⟨⟨(R u108 Z576 108),(R Z5071 u84 84),(R u108 Z576 108),(R u108 Z576 108)⟩,⟨(R u1 Z1672 1),(R Z5775 u117 117),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2613,Z6741,Z2613,Z2613⟩,⟨Z3759,(R Z7842 u116 116),Z3759,Z3759⟩⟩,⟨⟨(R u1 Z830 1),Z5220,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1848,Z6070,Z1848,Z1848⟩,⟨(R u57 Z2939 57),(R Z6851 u104 104),(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R Z4131 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4240 u117 117),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z911 u84 84) u90 90),Z5260,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R Z1920 u117 117),Z6138,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u121 Z2962 121),Z6889,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4508,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1119,(R (R (R Z5517 u93 93) u96 96) u117 117),Z1119,Z1119⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),(R Z6348 u16 16),(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨Z3355,Z7145,Z3355,Z3355⟩⟩,⟨⟨(R u65 Z427 65),(R Z4830 u96 96),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1388,(R Z5645 u96 96),Z1388,Z1388⟩,⟨(R u63 Z2409 63),Z6600,(R u63 Z2409 63),(R u63 Z2409 63)⟩,⟨Z3591,Z7513,Z3591,Z3591⟩⟩,⟨⟨(R u14 Z603 14),(R (R Z5115 u84 84) u96 96),(R u14 Z603 14),(R u14 Z603 14)⟩,⟨Z1735,Z5962,Z1735,Z1735⟩,⟨Z2668,(R Z6779 u16 16),Z2668,Z2668⟩,Z3824⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4352,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z968 u84 84),(R Z5303 u117 117),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R Z1950 u46 46),Z6206,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u121 (R u107 Z3058 107) 121),(R Z6937 u16 16),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨Z296,(R Z4635 u117 117),Z296,Z296⟩,⟨(R u7 Z1149 7),(R Z5543 u93 93),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u107 Z2226 107),Z6400,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3427,Z7262,Z3427,Z3427⟩⟩,⟨⟨(R Z488 u78 78),(R Z4855 u117 117),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5688,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u108 Z2481 108),(R Z6656 u104 104),(R u108 Z2481 108),(R u108 Z2481 108)⟩,⟨Z3644,(R Z7621 u116 116),Z3644,Z3644⟩⟩,⟨⟨(R u7 Z719 7),(R Z5142 u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1760,Z5998,Z1760,Z1760⟩,⟨Z2729,(R Z6804 u116 116),Z2729,Z2729⟩,Z3874⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4400 u93 93),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1030,(R Z5437 u96 96),Z1030,Z1030⟩,⟨(R u7 Z1995 7),Z6260,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 Z3202 126),Z7059,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4757 u84 84),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1207 u56 56),(R Z5575 u93 93),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R u108 Z2281 108),Z6464,(R u108 Z2281 108),(R u108 Z2281 108)⟩,⟨Z3458,(R (R Z7360 u28 28) u116 116),Z3458,Z3458⟩⟩,⟨⟨(R u107 Z529 107),Z4892,(R u107 Z529 107),(R u107 Z529 107)⟩,⟨(R (R Z1600 u93 93) u96 96),(R Z5743 u117 117),(R (R Z1600 u93 93) u96 96),(R (R Z1600 u93 93) u96 96)⟩,⟨Z2573,Z6722,Z2573,Z2573⟩,⟨Z3708,(R Z7753 u28 28),Z3708,Z3708⟩⟩,⟨⟨Z791,(R Z5178 u84 84),Z791,Z791⟩,⟨Z1818,Z6036,Z1818,Z1818⟩,⟨(R u63 Z2836 63),Z6826,(R u63 Z2836 63),(R u63 Z2836 63)⟩,Z4008⟩⟩,⟨⟨⟨Z161,(R Z4450 u96 96),Z161,Z161⟩,⟨Z1082,Z5466,Z1082,Z1082⟩,⟨(R Z2056 u56 56),(R Z6308 u16 16),(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨Z3318,(R Z7081 u16 16),Z3318,Z3318⟩⟩,⟨⟨(R u71 Z363 71),Z4807,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R Z5610 u96 96),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z6536 u28 28),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3531,(R (R Z7447 u16 16) u28 28),Z3531,Z3531⟩⟩,⟨⟨Z580,(R Z5091 u84 84),Z580,Z580⟩,⟨Z1680,(R Z5784 u117 117),Z1680,Z1680⟩,⟨Z2632,(R Z6746 u116 116),Z2632,Z2632⟩,Z3764⟩,⟨⟨(R u65 Z847 65),(R Z5227 u93 93),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1871,Z6080,Z1871,Z1871⟩,⟨(R u57 Z2946 57),Z6857,(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R (R Z4140 u84 84) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4160 u84 84),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z856 65),(R Z5237 u96 96),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1879,(R Z6094 u116 116),Z1879,Z1879⟩,⟨(R u121 Z2951 121),Z6866,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z166,(R Z4464 u96 96),Z166,Z166⟩,⟨Z1095,Z5488,Z1095,Z1095⟩,⟨(R u121 Z2117 121),(R Z6318 u16 16),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3325,(R Z7105 u116 116),Z3325,Z3325⟩⟩,⟨⟨Z387,(R Z4815 u93 93),Z387,Z387⟩,⟨(R Z1363 u28 28),(R Z5625 u96 96),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2346,(R (R Z6552 u28 28) u104 104),Z2346,Z2346⟩,⟨Z3563,(R Z7455 u16 16),Z3563,Z3563⟩⟩,⟨⟨(R u108 Z585 108),(R (R Z5098 u84 84) u117 117),(R u108 Z585 108),(R u108 Z585 108)⟩,⟨(R u65 Z1698 65),(R Z5833 u117 117),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2655,(R Z6759 u104 104),Z2655,Z2655⟩,Z3786⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4318 u96 96),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z926,Z5266,Z926,Z926⟩,⟨Z1925,(R Z6152 u104 104),Z1925,Z1925⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6894,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z247,Z4567,Z247,Z247⟩,⟨(R Z1128 u118 118),(R Z5525 u93 93),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u108 Z2177 108),Z6374,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3375,(R Z7158 u104 104),Z3375,Z3375⟩⟩,⟨⟨Z440,(R Z4836 u96 96),Z440,Z440⟩,⟨Z1393,(R Z5659 u117 117),Z1393,Z1393⟩,⟨Z2431,(R Z6622 u116 116),Z2431,Z2431⟩,⟨Z3613,(R Z7568 u28 28),Z3613,Z3613⟩⟩,⟨⟨(R (R Z646 u78 78) u93 93),(R (R (R Z5123 u84 84) u96 96) u117 117),(R (R Z646 u78 78) u93 93),(R (R Z646 u78 78) u93 93)⟩,⟨Z1746,(R Z5972 u16 16),Z1746,Z1746⟩,⟨Z2676,(R Z6785 u16 16),Z2676,Z2676⟩,Z3854⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4376 u93 93),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z976,(R Z5421 u93 93),Z976,Z976⟩,⟨(R (R Z1974 u104 104) u118 118),Z6224,(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z6972 u28 28),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4680 u117 117),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u71 Z1167 71),(R Z5549 u93 93),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u108 (R u107 Z2270 107) 108),Z6420,(R u108 (R u107 Z2270 107) 108),(R u108 (R u107 Z2270 107) 108)⟩,⟨Z3437,(R (R Z7297 u16 16) u28 28),Z3437,Z3437⟩⟩,⟨⟨Z493,Z4863,Z493,Z493⟩,⟨Z1553,(R Z5698 u117 117),Z1553,Z1553⟩,⟨(R u57 Z2509 57),(R (R Z6682 u104 104) u116 116),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3661,(R Z7688 u28 28),Z3661,Z3661⟩⟩,⟨⟨(R u71 Z733 71),(R Z5150 u84 84),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1765,Z6008,Z1765,Z1765⟩,⟨(R Z2741 u61 61),Z6809,(R Z2741 u61 61),(R Z2741 u61 61)⟩,Z3879⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4408 u93 93) u117 117),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1046,Z5444,Z1046,Z1046⟩,⟨(R u71 Z2019 71),Z6272,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 (R Z3210 u118 118) 126),(R Z7069 u16 16),(R u126 (R Z3210 u118 118) 126),(R u126 (R Z3210 u118 118) 126)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4763 u84 84),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u57 (R u26 Z1239 26) 57),(R Z5591 u96 96),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨(R u108 Z2287 108),Z6484,(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨Z3500,(R (R Z7401 u16 16) u28 28),Z3500,Z3500⟩⟩,⟨⟨Z548,(R (R Z5060 u84 84) u96 96),Z548,Z548⟩,⟨(R (R Z1605 u93 93) u127 127),(R Z5764 u117 117),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R Z2584 u58 58),(R Z6733 u16 16),(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3735,(R (R Z7768 u28 28) u116 116),Z3735,Z3735⟩⟩,⟨⟨(R Z809 u96 96),(R (R Z5188 u84 84) u117 117),(R Z809 u96 96),(R Z809 u96 96)⟩,⟨Z1825,Z6048,Z1825,Z1825⟩,⟨(R (R Z2877 u117 117) u127 127),(R Z6840 u28 28),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,Z4029⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4172 u84 84),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z877,(R Z5245 u96 96),Z877,Z877⟩,⟨Z1894,Z6108,Z1894,Z1894⟩,⟨(R u121 Z2955 121),(R (R Z6876 u104 104) u116 116),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R Z190 u84 84),Z4484,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1104,(R (R Z5509 u93 93) u96 96),Z1104,Z1104⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z6328 u16 16),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨Z3333,(R Z7128 u28 28),Z3333,Z3333⟩⟩,⟨⟨(R u1 Z404 1),(R Z4820 u93 93),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1372,(R Z5630 u96 96),Z1372,Z1372⟩,⟨(R u126 Z2382 126),Z6574,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3569,(R (R Z7472 u16 16) u116 116),Z3569,Z3569⟩⟩,⟨⟨Z589,(R (R Z5104 u84 84) u93 93),Z589,Z589⟩,⟨Z1706,(R Z5848 u117 117),Z1706,Z1706⟩,⟨Z2659,Z6767,Z2659,Z2659⟩,Z3801⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4323,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z942,Z5286,Z942,Z942⟩,⟨Z1934,Z6180,Z1934,Z1934⟩,⟨(R u57 Z3022 57),(R Z6899 u116 116),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u14 Z267 14),(R Z4575 u117 117),(R u14 Z267 14),(R u14 Z267 14)⟩,⟨(R u7 Z1137 7),(R Z5530 u93 93),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u108 (R u107 Z2219 107) 108),(R Z6382 u104 104),(R u108 (R u107 Z2219 107) 108),(R u108 (R u107 Z2219 107) 108)⟩,⟨Z3385,Z7185,Z3385,Z3385⟩⟩,⟨⟨(R u14 Z453 14),Z4843,(R u14 Z453 14),(R u14 Z453 14)⟩,⟨(R (R Z1443 u90 90) u96 96),Z5667,(R (R Z1443 u90 90) u96 96),(R (R Z1443 u90 90) u96 96)⟩,⟨(R u107 Z2440 107),(R Z6634 u104 104),(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3618,(R Z7590 u28 28),Z3618,Z3618⟩⟩,⟨⟨(R u14 Z657 14),(R Z5130 u84 84),(R u14 Z657 14),(R u14 Z657 14)⟩,⟨Z1752,Z5980,Z1752,Z1752⟩,⟨Z2686,(R (R Z6791 u16 16) u116 116),Z2686,Z2686⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4383 u93 93),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z983,(R Z5426 u93 93),Z983,Z983⟩,⟨(R u7 Z1981 7),Z6238,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R Z3119 u116 116),(R Z6994 u28 28),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R u71 Z319 71),Z4704,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1174 71),(R (R Z5562 u93 93) u117 117),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u108 (R u107 Z2274 107) 108),Z6440,(R u108 (R u107 Z2274 107) 108),(R u108 (R u107 Z2274 107) 108)⟩,⟨Z3446,(R (R Z7305 u16 16) u116 116),Z3446,Z3446⟩⟩,⟨⟨(R Z515 u43 43),Z4878,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R u63 Z1562 63),(R Z5713 u117 117),(R u63 Z1562 63),(R u63 Z1562 63)⟩,⟨(R u121 Z2541 121),Z6708,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3675,(R Z7740 u28 28),Z3675,Z3675⟩⟩,⟨⟨(R u71 Z742 71),(R Z5155 u84 84),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1791 u43 43),Z6020,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u62 Z2780 62),Z6817,(R u62 Z2780 62),(R u62 Z2780 62)⟩,Z3885⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4422 u96 96),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z1073 u93 93) u117 117),(R Z5450 u117 117),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R Z2024 u104 104),Z6292,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u63 Z3231 63),(R Z7073 u16 16),(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨(R u7 Z337 7),Z4772,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u57 Z1248 57),(R Z5596 u96 96),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2306,Z6500,Z2306,Z2306⟩,⟨Z3506,(R (R Z7421 u16 16) u116 116),Z3506,Z3506⟩⟩,⟨⟨Z573,(R Z5066 u84 84),Z573,Z573⟩,⟨Z1659,(R Z5770 u117 117),Z1659,Z1659⟩,⟨(R (R Z2608 u116 116) u118 118),(R Z6738 u28 28),(R (R Z2608 u116 116) u118 118),(R (R Z2608 u116 116) u118 118)⟩,⟨Z3752,(R Z7821 u116 116),Z3752,Z3752⟩⟩,⟨⟨(R u1 Z817 1),Z5212,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1834,(R Z6062 u28 28),Z1834,Z1834⟩,⟨(R u120 (R (R (R Z2927 u104 104) u116 116) u118 118) 120),Z6848,(R u120 (R (R (R Z2927 u104 104) u116 116) u118 118) 120),(R u120 (R (R (R Z2927 u104 104) u116 116) u118 118) 120)⟩,Z4042⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4196,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z887,(R Z5254 u117 117),Z887,Z887⟩,⟨Z1899,Z6124,Z1899,Z1899⟩,⟨(R u121 Z2959 121),(R Z6886 u16 16),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4496,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1113,(R (R Z5514 u93 93) u96 96),Z1113,Z1113⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),(R Z6340 u16 16),(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨Z3351,(R (R Z7135 u28 28) u116 116),Z3351,Z3351⟩⟩,⟨⟨(R u65 Z421 65),(R Z4826 u96 96),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1381,(R (R Z5639 u96 96) u117 117),Z1381,Z1381⟩,⟨(R Z2396 u78 78),Z6592,(R Z2396 u78 78),(R Z2396 u78 78)⟩,⟨Z3575,Z7500,Z3575,Z3575⟩⟩,⟨⟨Z593,(R (R Z5109 u84 84) u93 93),Z593,Z593⟩,⟨Z1726,Z5956,Z1726,Z1726⟩,⟨(R Z2663 u116 116),Z6773,(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z3817⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4329,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z964 u84 84),Z5296,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R Z1945 u46 46),(R Z6194 u28 28),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u121 Z3046 121),(R Z6934 u16 16),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z292,Z4627,Z292,Z292⟩,⟨(R u7 Z1145 7),(R Z5536 u93 93),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u108 (R u107 Z2223 107) 108),(R Z6394 u116 116),(R u108 (R u107 Z2223 107) 108),(R u108 (R u107 Z2223 107) 108)⟩,⟨Z3422,(R Z7217 u28 28),Z3422,Z3422⟩⟩,⟨⟨Z470,Z4849,Z470,Z470⟩,⟨Z1459,Z5681,Z1459,Z1459⟩,⟨(R (R (R (R Z2477 u16 16) u44 44) u46 46) u64 64),(R Z6648 u116 116),(R (R (R (R Z2477 u16 16) u44 44) u46 46) u64 64),(R (R (R (R Z2477 u16 16) u44 44) u46 46) u64 64)⟩,⟨Z3632,(R (R Z7595 u28 28) u116 116),Z3632,Z3632⟩⟩,⟨⟨(R (R (R (R u14 Z678 14) u16 16) u30 30) u46 46),(R Z5136 u84 84),(R (R (R (R u14 Z678 14) u16 16) u30 30) u46 46),(R (R (R (R u14 Z678 14) u16 16) u30 30) u46 46)⟩,⟨Z1757,(R Z5990 u28 28),Z1757,Z1757⟩,⟨(R Z2692 u56 56),Z6799,(R Z2692 u56 56),(R Z2692 u56 56)⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4392 u93 93),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z992 u28 28),(R Z5432 u96 96),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R u7 Z1990 7),Z6252,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 Z3198 126),Z7037,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4754 u84 84) u93 93),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1193,(R (R Z5568 u93 93) u117 117),Z1193,Z1193⟩,⟨(R u108 (R u107 Z2278 107) 108),(R Z6454 u28 28),(R u108 (R u107 Z2278 107) 108),(R u108 (R u107 Z2278 107) 108)⟩,⟨Z3454,(R Z7341 u116 116),Z3454,Z3454⟩⟩,⟨⟨Z522,(R Z4885 u117 117),Z522,Z522⟩,⟨(R u63 Z1569 63),(R Z5734 u117 117),(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨(R Z2556 u117 117),(R Z6716 u16 16),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3691,(R (R Z7746 u28 28) u116 116),Z3691,Z3691⟩⟩,⟨⟨(R u71 Z749 71),(R Z5172 u84 84),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u107 Z1805 107),Z6030,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R u62 Z2792 62),Z6822,(R u62 Z2792 62),(R u62 Z2792 62)⟩,(R Z3996 u93 93)⟩⟩,⟨⟨⟨Z158,(R Z4439 u96 96),Z158,Z158⟩,⟨Z1077,Z5457,Z1077,Z1077⟩,⟨(R Z2053 u56 56),(R Z6300 u16 16),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u126 (R u120 Z3301 120) 126),(R (R Z7077 u16 16) u104 104),(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4800 u96 96),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R Z5602 u96 96),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6524,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3521,(R (R Z7444 u16 16) u28 28),Z3521,Z3521⟩⟩,⟨⟨Z577,(R (R Z5088 u84 84) u93 93),Z577,Z577⟩,⟨(R u1 Z1674 1),Z5777,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2619,Z6742,Z2619,Z2619⟩,Z3760⟩,⟨⟨(R u65 Z840 65),(R Z5223 u93 93),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u108 Z1853 108),Z6074,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u57 Z2940 57),Z6853,(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R Z4132 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4248,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z912 u84 84) u90 90),Z5261,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R Z1921 u117 117),Z6142,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u121 Z2963 121),Z6890,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4524,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1124 u118 118),(R (R Z5519 u93 93) u96 96),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u108 Z2164 108),Z6350,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z3357,(R Z7147 u104 104),Z3357,Z3357⟩⟩,⟨⟨(R u65 Z428 65),(R Z4831 u96 96),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1389,(R (R Z5648 u96 96) u117 117),Z1389,Z1389⟩,⟨(R u63 Z2411 63),Z6604,(R u63 Z2411 63),(R u63 Z2411 63)⟩,⟨Z3593,Z7515,Z3593,Z3593⟩⟩,⟨⟨(R u14 Z606 14),(R (R Z5117 u84 84) u96 96),(R u14 Z606 14),(R u14 Z606 14)⟩,⟨Z1739,Z5964,Z1739,Z1739⟩,⟨Z2669,(R Z6780 u16 16),Z2669,Z2669⟩,Z3825⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4356 u117 117),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z969,(R Z5308 u117 117),Z969,Z969⟩,⟨Z1957,Z6208,Z1957,Z1957⟩,⟨(R u121 Z3059 121),(R Z6939 u16 16),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R Z297 u78 78),(R Z4636 u117 117),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u71 Z1158 71),(R Z5544 u93 93),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u107 Z2230 107),Z6404,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3428,(R Z7293 u16 16),Z3428,Z3428⟩⟩,⟨⟨(R (R Z489 u78 78) u90 90),Z4857,(R (R Z489 u78 78) u90 90),(R (R Z489 u78 78) u90 90)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5689 u117 117),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u108 Z2487 108),Z6664,(R u108 Z2487 108),(R u108 Z2487 108)⟩,⟨Z3645,Z7622,Z3645,Z3645⟩⟩,⟨⟨(R u7 Z720 7),(R Z5143 u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1761,Z6000,Z1761,Z1761⟩,⟨Z2731,Z6805,Z2731,Z2731⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4403 u93 93),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1032,(R Z5438 u96 96),Z1032,Z1032⟩,⟨(R u7 Z1996 7),Z6262,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 Z3203 126),Z7061,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4758 u84 84),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u120 Z1212 120),(R Z5579 u93 93),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u108 Z2282 108),Z6466,(R u108 Z2282 108),(R u108 Z2282 108)⟩,⟨Z3489,Z7364,Z3489,Z3489⟩⟩,⟨⟨(R u107 Z535 107),Z4896,(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R (R (R Z1601 u93 93) u96 96) u127 127),(R Z5748 u117 117),(R (R (R Z1601 u93 93) u96 96) u127 127),(R (R (R Z1601 u93 93) u96 96) u127 127)⟩,⟨Z2576,Z6724,Z2576,Z2576⟩,⟨Z3710,(R (R Z7754 u28 28) u104 104),Z3710,Z3710⟩⟩,⟨⟨(R (R Z805 u78 78) u96 96),(R (R Z5179 u84 84) u117 117),(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨Z1819,Z6040,Z1819,Z1819⟩,⟨(R u63 Z2839 63),(R Z6829 u28 28),(R u63 Z2839 63),(R u63 Z2839 63)⟩,Z4010⟩⟩,⟨⟨⟨Z162,(R Z4452 u96 96),Z162,Z162⟩,⟨Z1086,Z5467,Z1086,Z1086⟩,⟨Z2083,(R (R Z6310 u16 16) u28 28),Z2083,Z2083⟩,⟨Z3319,(R Z7090 u104 104),Z3319,Z3319⟩⟩,⟨⟨(R u71 Z365 71),Z4808,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1341,(R Z5611 u96 96),Z1341,Z1341⟩,⟨Z2336,(R Z6538 u28 28),Z2336,Z2336⟩,⟨Z3545,(R (R (R Z7448 u16 16) u28 28) u104 104),Z3545,Z3545⟩⟩,⟨⟨(R u108 Z581 108),(R Z5092 u84 84),(R u108 Z581 108),(R u108 Z581 108)⟩,⟨(R u65 Z1689 65),Z5818,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2634,Z6752,Z2634,Z2634⟩,Z3776⟩,⟨⟨(R u65 Z849 65),(R Z5229 u93 93),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1873,(R Z6082 u104 104),Z1873,Z1873⟩,⟨(R u57 Z2947 57),(R Z6858 u104 104),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4142 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4167 u84 84),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z859,(R Z5239 u96 96),Z859,Z859⟩,⟨Z1885,(R Z6096 u116 116),Z1885,Z1885⟩,⟨(R u121 Z2952 121),(R Z6867 u116 116),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z180,Z4472,Z180,Z180⟩,⟨(R Z1101 u30 30),(R Z5495 u117 117),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u121 Z2119 121),(R Z6320 u16 16),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3326,Z7115,Z3326,Z3326⟩⟩,⟨⟨(R u1 Z389 1),(R Z4816 u93 93),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1364 u28 28),(R Z5626 u96 96),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2347,(R Z6558 u28 28),Z2347,Z2347⟩,⟨Z3564,(R Z7461 u16 16),Z3564,Z3564⟩⟩,⟨⟨Z586,(R Z5100 u84 84),Z586,Z586⟩,⟨(R u65 Z1700 65),Z5838,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2656,Z6761,Z2656,Z2656⟩,Z3789⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4320 u96 96),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z938,Z5271,Z938,Z938⟩,⟨Z1927,Z6172,Z1927,Z1927⟩,⟨Z3018,Z6895,Z3018,Z3018⟩⟩,⟨⟨Z259,Z4571,Z259,Z259⟩,⟨Z1129,(R Z5526 u93 93),Z1129,Z1129⟩,⟨Z2187,Z6376,Z2187,Z2187⟩,⟨Z3380,(R Z7161 u116 116),Z3380,Z3380⟩⟩,⟨⟨(R u14 Z441 14),Z4838,(R u14 Z441 14),(R u14 Z441 14)⟩,⟨Z1430,Z5661,Z1430,Z1430⟩,⟨(R u107 Z2432 107),Z6628,(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3614,(R Z7578 u28 28),Z3614,Z3614⟩⟩,⟨⟨(R (R Z649 u78 78) u93 93),(R (R Z5125 u84 84) u96 96),(R (R Z649 u78 78) u93 93),(R (R Z649 u78 78) u93 93)⟩,⟨Z1749,Z5974,Z1749,Z1749⟩,⟨Z2680,(R Z6786 u16 16),Z2680,Z2680⟩,Z3858⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4379 u93 93),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z977,(R Z5423 u93 93),Z977,Z977⟩,⟨(R Z1975 u118 118),(R Z6228 u116 116),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z6979,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z316 7),Z4688,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u71 Z1169 71),(R Z5559 u93 93),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u108 (R u107 Z2271 107) 108),Z6424,(R u108 (R u107 Z2271 107) 108),(R u108 (R u107 Z2271 107) 108)⟩,⟨Z3439,(R Z7298 u16 16),Z3439,Z3439⟩⟩,⟨⟨Z496,(R Z4864 u117 117),Z496,Z496⟩,⟨Z1554,Z5700,Z1554,Z1554⟩,⟨(R u57 Z2512 57),(R (R Z6684 u104 104) u116 116),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3663,(R (R Z7695 u28 28) u116 116),Z3663,Z3663⟩⟩,⟨⟨(R u71 Z736 71),(R Z5151 u84 84),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R Z1787 u43 43),(R Z6010 u104 104),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R Z2744 u61 61),Z6811,(R Z2744 u61 61),(R Z2744 u61 61)⟩,Z3880⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4413 u93 93),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1047,Z5447,Z1047,Z1047⟩,⟨(R u71 Z2021 71),(R Z6276 u104 104),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u63 Z3228 63),(R Z7070 u16 16),(R u63 Z3228 63),(R u63 Z3228 63)⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4764 u84 84) u117 117),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u57 (R u26 Z1242 26) 57),(R Z5592 u96 96),(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨(R u108 Z2288 108),(R Z6486 u116 116),(R u108 Z2288 108),(R u108 Z2288 108)⟩,⟨Z3501,(R (R Z7409 u16 16) u116 116),Z3501,Z3501⟩⟩,⟨⟨(R (R (R Z569 u16 16) u28 28) u44 44),(R Z5061 u84 84),(R (R (R Z569 u16 16) u28 28) u44 44),(R (R (R Z569 u16 16) u28 28) u44 44)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5766,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R Z2585 u58 58),Z6735,(R Z2585 u58 58),(R Z2585 u58 58)⟩,⟨Z3737,(R Z7798 u104 104),Z3737,Z3737⟩⟩,⟨⟨(R (R Z810 u78 78) u96 96),(R Z5209 u96 96),(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨Z1828,Z6050,Z1828,Z1828⟩,⟨(R u120 Z2913 120),(R Z6841 u28 28),(R u120 Z2913 120),(R u120 Z2913 120)⟩,Z4031⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4176 u84 84) u117 117),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u26 Z879 26),Z5247,(R u26 Z879 26),(R u26 Z879 26)⟩,⟨Z1895,(R Z6110 u16 16),Z1895,Z1895⟩,⟨(R u121 Z2956 121),(R Z6883 u116 116),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R Z191 u84 84),Z4490,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1105,(R (R Z5510 u93 93) u96 96),Z1105,Z1105⟩,⟨(R u121 Z2126 121),(R (R Z6330 u16 16) u104 104),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3337,(R Z7130 u28 28),Z3337,Z3337⟩⟩,⟨⟨(R u1 Z405 1),(R Z4821 u93 93),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1373,(R Z5632 u96 96),Z1373,Z1373⟩,⟨(R u126 Z2386 126),Z6576,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3570,(R (R (R Z7481 u16 16) u104 104) u116 116),Z3570,Z3570⟩⟩,⟨⟨(R u108 Z590 108),(R (R Z5105 u84 84) u93 93),(R u108 Z590 108),(R u108 Z590 108)⟩,⟨Z1712,Z5855,Z1712,Z1712⟩,⟨(R Z2660 u116 116),Z6770,(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z3803⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4325,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z943,(R Z5288 u117 117),Z943,Z943⟩,⟨Z1937,Z6184,Z1937,Z1937⟩,⟨(R u63 (R u57 Z3029 57) 63),Z6900,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨Z270,(R Z4576 u117 117),Z270,Z270⟩,⟨(R u7 Z1139 7),(R Z5532 u93 93),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u108 (R u107 Z2220 107) 108),(R Z6384 u104 104),(R u108 (R u107 Z2220 107) 108),(R u108 (R u107 Z2220 107) 108)⟩,⟨Z3386,(R (R Z7192 u16 16) u28 28),Z3386,Z3386⟩⟩,⟨⟨(R u26 Z456 26),Z4844,(R u26 Z456 26),(R u26 Z456 26)⟩,⟨(R (R Z1444 u84 84) u90 90),(R Z5668 u117 117),(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨(R Z2451 u127 127),(R Z6636 u104 104),(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3619,(R Z7591 u28 28),Z3619,Z3619⟩⟩,⟨⟨(R (R (R (R u14 Z675 14) u16 16) u30 30) u46 46),(R Z5132 u84 84),(R (R (R (R u14 Z675 14) u16 16) u30 30) u46 46),(R (R (R (R u14 Z675 14) u16 16) u30 30) u46 46)⟩,⟨Z1754,Z5982,Z1754,Z1754⟩,⟨(R Z2687 u56 56),Z6794,(R Z2687 u56 56),(R Z2687 u56 56)⟩,Z3862⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4384 u93 93),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z986,(R (R Z5427 u93 93) u117 117),Z986,Z986⟩,⟨(R u7 Z1984 7),Z6240,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z6995 u28 28),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4714 u117 117),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1175 71),(R Z5564 u93 93),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u108 (R u107 Z2275 107) 108),(R Z6444 u116 116),(R u108 (R u107 Z2275 107) 108),(R u108 (R u107 Z2275 107) 108)⟩,⟨Z3447,Z7309,Z3447,Z3447⟩⟩,⟨⟨(R Z517 u43 43),(R Z4879 u117 117),(R Z517 u43 43),(R Z517 u43 43)⟩,⟨(R u63 Z1563 63),Z5715,(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨(R u121 Z2542 121),Z6713,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3677,(R Z7741 u28 28),Z3677,Z3677⟩⟩,⟨⟨(R u71 Z745 71),(R Z5165 u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1792,(R Z6022 u116 116),Z1792,Z1792⟩,⟨(R u62 Z2781 62),(R Z6819 u28 28),(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z3886⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4424 u96 96),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z1074 u93 93) u117 117),Z5452,(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨Z2041,(R Z6294 u16 16),Z2041,Z2041⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z7074 u16 16),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u7 Z338 7),Z4778,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u121 Z1276 121),(R Z5598 u96 96),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2308,Z6508,Z2308,Z2308⟩,⟨Z3509,(R (R Z7424 u16 16) u28 28),Z3509,Z3509⟩⟩,⟨⟨Z574,(R Z5067 u84 84),Z574,Z574⟩,⟨(R u1 Z1663 1),Z5772,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2611 u118 118),Z6739,(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z3756,Z7822,Z3756,Z3756⟩⟩,⟨⟨(R u1 Z823 1),Z5216,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1837,Z6066,Z1837,Z1837⟩,⟨(R u120 (R (R Z2928 u104 104) u118 118) 120),Z6849,(R u120 (R (R Z2928 u104 104) u118 118) 120),(R u120 (R (R Z2928 u104 104) u118 118) 120)⟩,Z4044⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4200 u93 93),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z897,Z5256,Z897,Z897⟩,⟨Z1902,(R Z6130 u28 28),Z1902,Z1902⟩,⟨(R u121 Z2960 121),Z6887,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4498 u117 117),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1114,(R (R Z5515 u93 93) u96 96),Z1114,Z1114⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R Z6342 u16 16) u116 116),(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨Z3352,(R Z7136 u28 28),Z3352,Z3352⟩⟩,⟨⟨(R u65 Z422 65),(R Z4827 u96 96),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1384,(R Z5641 u96 96),Z1384,Z1384⟩,⟨Z2401,(R Z6594 u116 116),Z2401,Z2401⟩,⟨Z3579,Z7501,Z3579,Z3579⟩⟩,⟨⟨Z599,(R (R (R Z5111 u84 84) u93 93) u117 117),Z599,Z599⟩,⟨Z1729,Z5958,Z1729,Z1729⟩,⟨(R Z2664 u116 116),(R Z6774 u104 104),(R Z2664 u116 116),(R Z2664 u116 116)⟩,Z3820⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4331,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z966 u84 84),(R Z5299 u117 117),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z1948 u46 46),(R Z6196 u28 28),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u121 (R u107 Z3047 107) 121),(R Z6935 u16 16),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R Z294 u78 78),Z4628,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u7 Z1146 7),(R (R Z5538 u93 93) u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u108 (R u107 Z2224 107) 108),(R Z6396 u116 116),(R u108 (R u107 Z2224 107) 108),(R u108 (R u107 Z2224 107) 108)⟩,⟨Z3424,(R Z7248 u28 28),Z3424,Z3424⟩⟩,⟨⟨Z481,Z4853,Z481,Z481⟩,⟨Z1461,(R Z5683 u117 117),Z1461,Z1461⟩,⟨(R (R (R Z2478 u16 16) u46 46) u64 64),Z6652,(R (R (R Z2478 u16 16) u46 46) u64 64),(R (R (R Z2478 u16 16) u46 46) u64 64)⟩,⟨Z3633,(R Z7596 u28 28),Z3633,Z3633⟩⟩,⟨⟨Z705,(R Z5138 u84 84),Z705,Z705⟩,⟨Z1758,(R Z5992 u28 28),Z1758,Z1758⟩,⟨Z2722,Z6800,Z2722,Z2722⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4395 u93 93),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z996 u28 28),(R Z5433 u96 96),(R Z996 u28 28),(R Z996 u28 28)⟩,⟨(R u7 Z1992 7),(R Z6254 u28 28),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 Z3199 126),(R Z7038 u16 16),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4755 u84 84) u96 96),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1199,(R Z5570 u93 93),Z1199,Z1199⟩,⟨(R u108 Z2279 108),(R Z6456 u28 28),(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨Z3455,(R Z7353 u28 28),Z3455,Z3455⟩⟩,⟨⟨(R u107 Z523 107),Z4887,(R u107 Z523 107),(R u107 Z523 107)⟩,⟨(R u63 Z1571 63),(R Z5739 u117 117),(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨Z2560,Z6719,Z2560,Z2560⟩,⟨Z3696,(R (R Z7749 u28 28) u104 104),Z3696,Z3696⟩⟩,⟨⟨(R u71 Z751 71),(R Z5173 u84 84),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u107 Z1808 107),Z6032,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R Z2795 u56 56),Z6823,(R Z2795 u56 56),(R Z2795 u56 56)⟩,(R Z4000 u96 96)⟩⟩,⟨⟨⟨Z159,(R Z4440 u96 96),Z159,Z159⟩,⟨Z1079,Z5462,Z1079,Z1079⟩,⟨(R Z2054 u56 56),(R Z6302 u16 16),(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u126 (R u120 Z3304 120) 126),(R Z7079 u16 16),(R u126 (R u120 Z3304 120) 126),(R u126 (R u120 Z3304 120) 126)⟩⟩,⟨⟨(R u71 Z361 71),Z4802,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R Z5606 u96 96),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6532,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3522,(R (R Z7445 u16 16) u28 28),Z3522,Z3522⟩⟩,⟨⟨Z578,(R (R Z5089 u84 84) u96 96),Z578,Z578⟩,⟨(R u1 Z1677 1),(R Z5779 u117 117),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2620,(R Z6743 u104 104),Z2620,Z2620⟩,Z3762⟩,⟨⟨(R u65 Z843 65),(R Z5224 u93 93),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u108 Z1859 108),Z6076,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u57 Z2941 57),Z6855,(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R (R Z4136 u84 84) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4313 u93 93),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z914 u84 84) u90 90),Z5262,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R Z1922 u117 117),Z6144,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u121 Z2964 121),(R Z6891 u28 28),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4536,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1125 u118 118),(R Z5521 u93 93),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z2171,Z6354,Z2171,Z2171⟩,⟨Z3359,(R Z7150 u116 116),Z3359,Z3359⟩⟩,⟨⟨(R u65 Z430 65),(R Z4832 u96 96),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1390,Z5653,Z1390,Z1390⟩,⟨(R u63 Z2415 63),(R Z6610 u104 104),(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3595,Z7516,Z3595,Z3595⟩⟩,⟨⟨(R u14 Z609 14),(R (R Z5119 u84 84) u96 96),(R u14 Z609 14),(R u14 Z609 14)⟩,⟨Z1741,Z5966,Z1741,Z1741⟩,⟨Z2670,(R Z6782 u16 16),Z2670,Z2670⟩,Z3830⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4364,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z971,(R (R Z5418 u93 93) u96 96),Z971,Z971⟩,⟨Z1968,Z6212,Z1968,Z1968⟩,⟨(R u121 (R u107 Z3060 107) 121),(R Z6940 u16 16),(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R u7 Z302 7),Z4644,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u71 Z1161 71),(R Z5545 u93 93),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u107 Z2233 107),(R Z6410 u28 28),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3430,(R Z7294 u16 16),Z3430,Z3430⟩⟩,⟨⟨(R Z490 u90 90),Z4860,(R Z490 u90 90),(R Z490 u90 90)⟩,⟨(R (R Z1471 u30 30) u61 61),Z5693,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u108 Z2493 108),(R Z6668 u116 116),(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨Z3647,(R Z7632 u116 116),Z3647,Z3647⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z5144 u84 84) u117 117),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1762,Z6002,Z1762,Z1762⟩,⟨Z2735,Z6806,Z2735,Z2735⟩,Z3876⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4404 u93 93),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1038,(R (R Z5439 u96 96) u117 117),Z1038,Z1038⟩,⟨(R u7 Z1997 7),Z6264,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 Z3205 126),Z7062,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4760 u84 84),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u120 Z1224 120),(R (R Z5582 u93 93) u117 117),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u108 Z2283 108),Z6468,(R u108 Z2283 108),(R u108 Z2283 108)⟩,⟨Z3491,Z7367,Z3491,Z3491⟩⟩,⟨⟨(R u107 Z538 107),(R Z4899 u117 117),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨(R (R (R Z1602 u93 93) u96 96) u127 127),Z5761,(R (R (R Z1602 u93 93) u96 96) u127 127),(R (R (R Z1602 u93 93) u96 96) u127 127)⟩,⟨Z2579,Z6725,Z2579,Z2579⟩,⟨Z3713,(R (R Z7757 u28 28) u116 116),Z3713,Z3713⟩⟩,⟨⟨(R Z806 u78 78),(R Z5181 u84 84),(R Z806 u78 78),(R Z806 u78 78)⟩,⟨Z1821,(R Z6042 u16 16),Z1821,Z1821⟩,⟨(R Z2848 u56 56),Z6830,(R Z2848 u56 56),(R Z2848 u56 56)⟩,Z4012⟩⟩,⟨⟨⟨Z163,(R (R Z4455 u96 96) u117 117),Z163,Z163⟩,⟨Z1088,(R Z5469 u117 117),Z1088,Z1088⟩,⟨(R u57 Z2089 57),(R (R Z6312 u16 16) u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3321,Z7096,Z3321,Z3321⟩⟩,⟨⟨(R u71 Z366 71),(R Z4809 u117 117),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1352,(R Z5612 u96 96),Z1352,Z1352⟩,⟨Z2342,(R Z6546 u28 28),Z2342,Z2342⟩,⟨Z3546,(R (R Z7450 u16 16) u28 28),Z3546,Z3546⟩⟩,⟨⟨(R u108 Z582 108),(R Z5094 u84 84),(R u108 Z582 108),(R u108 Z582 108)⟩,⟨(R u65 Z1692 65),Z5821,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2635,Z6755,Z2635,Z2635⟩,Z3778⟩,⟨⟨(R u65 Z851 65),(R (R Z5231 u93 93) u117 117),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1874,(R Z6084 u104 104),Z1874,Z1874⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z6861 u116 116),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,(R Z4144 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4168 u84 84),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z864,(R Z5241 u96 96),Z864,Z864⟩,⟨Z1888,Z6098,Z1888,Z1888⟩,⟨(R u121 Z2953 121),Z6868,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R Z188 u84 84),Z4476,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R Z1102 u30 30),(R Z5499 u117 117),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z6324 u16 16),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨Z3328,(R Z7123 u104 104),Z3328,Z3328⟩⟩,⟨⟨(R u1 Z392 1),(R Z4818 u93 93),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1369,(R Z5627 u96 96),Z1369,Z1369⟩,⟨(R u126 Z2377 126),(R (R Z6562 u28 28) u116 116),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3566,(R (R Z7466 u16 16) u116 116),Z3566,Z3566⟩⟩,⟨⟨(R u108 Z587 108),(R (R (R Z5102 u84 84) u93 93) u96 96),(R u108 Z587 108),(R u108 Z587 108)⟩,⟨(R u65 Z1701 65),(R Z5839 u117 117),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2657,(R Z6764 u16 16),Z2657,Z2657⟩,Z3799⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4321,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z940,(R Z5273 u117 117),Z940,Z940⟩,⟨Z1928,(R Z6174 u16 16),Z1928,Z1928⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z6896 u104 104),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u14 Z262 14),Z4572,(R u14 Z262 14),(R u14 Z262 14)⟩,⟨(R u7 Z1132 7),(R Z5527 u93 93),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u108 (R u107 Z2216 107) 108),Z6378,(R u108 (R u107 Z2216 107) 108),(R u108 (R u107 Z2216 107) 108)⟩,⟨Z3382,(R (R Z7165 u104 104) u116 116),Z3382,Z3382⟩⟩,⟨⟨(R u26 (R u14 Z446 14) 26),Z4839,(R u26 (R u14 Z446 14) 26),(R u26 (R u14 Z446 14) 26)⟩,⟨(R (R (R Z1441 u84 84) u90 90) u96 96),Z5664,(R (R (R Z1441 u84 84) u90 90) u96 96),(R (R (R Z1441 u84 84) u90 90) u96 96)⟩,⟨(R u107 Z2434 107),Z6630,(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3615,(R Z7588 u28 28),Z3615,Z3615⟩⟩,⟨⟨(R (R Z650 u78 78) u93 93),(R Z5127 u84 84),(R (R Z650 u78 78) u93 93),(R (R Z650 u78 78) u93 93)⟩,⟨Z1750,Z5976,Z1750,Z1750⟩,⟨Z2681,(R (R Z6788 u16 16) u104 104),Z2681,Z2681⟩,Z3859⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4380 u93 93),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z980,(R Z5424 u93 93),Z980,Z980⟩,⟨(R (R Z1976 u104 104) u118 118),Z6232,(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R Z6992 u28 28),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4696 u117 117),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1171 71),(R Z5560 u93 93),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u108 (R u107 Z2272 107) 108),Z6428,(R u108 (R u107 Z2272 107) 108),(R u108 (R u107 Z2272 107) 108)⟩,⟨Z3443,(R Z7300 u16 16),Z3443,Z3443⟩⟩,⟨⟨Z499,Z4866,Z499,Z499⟩,⟨(R u63 Z1557 63),(R Z5703 u117 117),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R u57 Z2518 57),(R Z6688 u104 104),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3665,(R Z7734 u28 28),Z3665,Z3665⟩⟩,⟨⟨(R u71 Z739 71),(R Z5152 u84 84),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1788,(R Z6012 u104 104),Z1788,Z1788⟩,⟨(R Z2745 u61 61),Z6812,(R Z2745 u61 61),(R Z2745 u61 61)⟩,Z3881⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4415 u93 93),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1049,Z5448,Z1049,Z1049⟩,⟨(R u71 Z2022 71),Z6284,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u63 Z3229 63),(R Z7071 u16 16),(R u63 Z3229 63),(R u63 Z3229 63)⟩⟩,⟨⟨Z334,(R Z4766 u84 84),Z334,Z334⟩,⟨(R u57 (R u26 Z1244 26) 57),(R Z5593 u96 96),(R u57 (R u26 Z1244 26) 57),(R u57 (R u26 Z1244 26) 57)⟩,⟨(R u108 Z2294 108),(R Z6488 u116 116),(R u108 Z2294 108),(R u108 Z2294 108)⟩,⟨Z3503,(R Z7412 u16 16),Z3503,Z3503⟩⟩,⟨⟨(R (R (R Z571 u16 16) u28 28) u44 44),(R Z5062 u84 84),(R (R (R Z571 u16 16) u28 28) u44 44),(R (R (R Z571 u16 16) u28 28) u44 44)⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),Z5768,(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨Z2596,Z6736,Z2596,Z2596⟩,⟨Z3739,(R Z7801 u116 116),Z3739,Z3739⟩⟩,⟨⟨Z811,Z5210,Z811,Z811⟩,⟨Z1830,Z6052,Z1830,Z1830⟩,⟨(R u120 (R (R (R Z2925 u104 104) u116 116) u118 118) 120),(R (R Z6843 u28 28) u104 104),(R u120 (R (R (R Z2925 u104 104) u116 116) u118 118) 120),(R u120 (R (R (R Z2925 u104 104) u116 116) u118 118) 120)⟩,Z4032⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4182 u84 84),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u26 Z882 26),Z5248,(R u26 Z882 26),(R u26 Z882 26)⟩,⟨Z1897,(R Z6112 u16 16),Z1897,Z1897⟩,⟨(R u121 Z2957 121),Z6884,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R Z192 u84 84),Z4494,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z1107,(R (R Z5511 u93 93) u96 96),Z1107,Z1107⟩,⟨(R u121 Z2128 121),(R (R Z6332 u16 16) u104 104),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3339,(R Z7131 u28 28),Z3339,Z3339⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4822 u93 93) u117 117),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1375,(R Z5636 u96 96),Z1375,Z1375⟩,⟨(R u126 Z2388 126),Z6580,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3572,Z7490,Z3572,Z3572⟩⟩,⟨⟨(R u108 Z591 108),(R (R Z5107 u84 84) u93 93),(R u108 Z591 108),(R u108 Z591 108)⟩,⟨Z1723,(R Z5858 u117 117),Z1723,Z1723⟩,⟨(R Z2661 u116 116),Z6771,(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3806⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4327,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z958,Z5292,Z958,Z958⟩,⟨Z1940,Z6188,Z1940,Z1940⟩,⟨(R u63 (R u57 Z3031 57) 63),(R Z6932 u16 16),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨Z285,Z4584,Z285,Z285⟩,⟨(R u7 Z1141 7),(R Z5534 u93 93),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u108 (R u107 Z2221 107) 108),Z6390,(R u108 (R u107 Z2221 107) 108),(R u108 (R u107 Z2221 107) 108)⟩,⟨Z3388,(R (R Z7197 u16 16) u104 104),Z3388,Z3388⟩⟩,⟨⟨(R u26 (R u14 Z457 14) 26),(R Z4845 u117 117),(R u26 (R u14 Z457 14) 26),(R u26 (R u14 Z457 14) 26)⟩,⟨(R (R Z1445 u84 84) u96 96),Z5670,(R (R Z1445 u84 84) u96 96),(R (R Z1445 u84 84) u96 96)⟩,⟨Z2454,Z6644,Z2454,Z2454⟩,⟨Z3620,(R (R Z7592 u28 28) u104 104),Z3620,Z3620⟩⟩,⟨⟨(R (R (R (R u14 Z676 14) u16 16) u30 30) u46 46),(R Z5133 u84 84),(R (R (R (R u14 Z676 14) u16 16) u30 30) u46 46),(R (R (R (R u14 Z676 14) u16 16) u30 30) u46 46)⟩,⟨Z1755,Z5984,Z1755,Z1755⟩,⟨(R Z2689 u56 56),(R Z6796 u28 28),(R Z2689 u56 56),(R Z2689 u56 56)⟩,Z3863⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4390 u93 93),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z989,(R Z5429 u93 93),Z989,Z989⟩,⟨(R u7 Z1986 7),Z6244,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u58 58) u61 61) 62) u64 64),(R (R Z6996 u28 28) u104 104),(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u58 58) u61 61) 62) u64 64),(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u58 58) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4716 u117 117),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1182,(R Z5566 u93 93),Z1182,Z1182⟩,⟨(R u108 (R u107 Z2276 107) 108),Z6448,(R u108 (R u107 Z2276 107) 108),(R u108 (R u107 Z2276 107) 108)⟩,⟨Z3451,(R Z7322 u28 28),Z3451,Z3451⟩⟩,⟨⟨(R Z519 u43 43),Z4881,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R u63 Z1566 63),(R Z5728 u117 117),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R u121 Z2547 121),Z6714,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3689,(R Z7742 u28 28),Z3689,Z3689⟩⟩,⟨⟨(R u71 Z746 71),(R Z5167 u84 84),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1797,(R Z6024 u116 116),Z1797,Z1797⟩,⟨(R u62 Z2789 62),Z6820,(R u62 Z2789 62),(R u62 Z2789 62)⟩,(R Z3918 u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4428 u96 96),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R Z1075 u93 93) u117 117),Z5454,(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨Z2048,(R Z6296 u16 16),Z2048,Z2048⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z7075 u16 16),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u7 Z340 7),Z4782,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u121 Z1277 121),(R Z5600 u96 96),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2310,Z6512,Z2310,Z2310⟩,⟨Z3512,(R (R Z7434 u16 16) u28 28),Z3512,Z3512⟩⟩,⟨⟨Z575,(R (R Z5069 u84 84) u117 117),Z575,Z575⟩,⟨(R u1 Z1666 1),Z5774,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2612 u116 116) u118 118),Z6740,(R (R Z2612 u116 116) u118 118),(R (R Z2612 u116 116) u118 118)⟩,⟨Z3758,(R (R Z7825 u104 104) u116 116),Z3758,Z3758⟩⟩,⟨⟨(R u1 Z828 1),(R Z5218 u117 117),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u108 Z1846 108),Z6068,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u120 (R (R (R Z2930 u104 104) u116 116) u118 118) 120),Z6850,(R u120 (R (R (R Z2930 u104 104) u116 116) u118 118) 120),(R u120 (R (R (R Z2930 u104 104) u116 116) u118 118) 120)⟩,(R Z4124 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4232,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z909,Z5258,Z909,Z909⟩,⟨Z1919,Z6136,Z1919,Z1919⟩,⟨(R u121 Z2961 121),Z6888,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4506,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1116,(R (R Z5516 u93 93) u96 96),Z1116,Z1116⟩,⟨(R (R Z2161 u46 46) u58 58),(R (R Z6344 u16 16) u116 116),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3353,(R Z7143 u116 116),Z3353,Z3353⟩⟩,⟨⟨(R u65 Z424 65),(R Z4828 u96 96),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1387,(R (R Z5643 u96 96) u117 117),Z1387,Z1387⟩,⟨(R u63 Z2404 63),(R Z6596 u116 116),(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3589,(R Z7512 u28 28),Z3589,Z3589⟩⟩,⟨⟨(R u14 Z602 14),(R (R Z5113 u84 84) u93 93),(R u14 Z602 14),(R u14 Z602 14)⟩,⟨Z1734,Z5960,Z1734,Z1734⟩,⟨Z2665,Z6776,Z2665,Z2665⟩,Z3823⟩⟩,⟨⟨⟨Z35,Z4340,Z35,Z35⟩,⟨(R Z967 u84 84),Z5301,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z1949 u46 46),Z6200,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u121 Z3048 121),(R (R Z6936 u16 16) u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R Z295 u78 78),Z4632,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u7 Z1148 7),(R Z5540 u93 93),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u108 (R u107 Z2225 107) 108),Z6398,(R u108 (R u107 Z2225 107) 108),(R u108 (R u107 Z2225 107) 108)⟩,⟨Z3425,(R (R Z7255 u28 28) u116 116),Z3425,Z3425⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),Z4854,(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨Z1464,Z5685,Z1464,Z1464⟩,⟨(R (R (R (R Z2480 u16 16) u44 44) u46 46) u64 64),(R Z6654 u104 104),(R (R (R (R Z2480 u16 16) u44 44) u46 46) u64 64),(R (R (R (R Z2480 u16 16) u44 44) u46 46) u64 64)⟩,⟨Z3642,Z7612,Z3642,Z3642⟩⟩,⟨⟨(R u7 Z716 7),(R Z5140 u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1759,Z5996,Z1759,Z1759⟩,⟨Z2723,Z6803,Z2723,Z2723⟩,Z3873⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4399 u93 93),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1023,(R Z5435 u96 96),Z1023,Z1023⟩,⟨(R u7 Z1993 7),(R Z6256 u28 28),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 Z3200 126),(R Z7053 u16 16),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4756 u84 84),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1205 u56 56),(R (R Z5573 u93 93) u117 117),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u108 Z2280 108),Z6460,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z3456,(R Z7355 u28 28),Z3456,Z3456⟩⟩,⟨⟨(R u107 Z526 107),Z4889,(R u107 Z526 107),(R u107 Z526 107)⟩,⟨Z1574,Z5741,Z1574,Z1574⟩,⟨Z2572,(R Z6721 u28 28),Z2572,Z2572⟩,⟨Z3707,(R (R Z7752 u28 28) u116 116),Z3707,Z3707⟩⟩,⟨⟨Z754,(R Z5176 u84 84),Z754,Z754⟩,⟨Z1814,Z6034,Z1814,Z1814⟩,⟨Z2825,(R Z6824 u104 104),Z2825,Z2825⟩,Z4004⟩⟩,⟨⟨⟨Z160,(R Z4448 u96 96),Z160,Z160⟩,⟨Z1080,Z5465,Z1080,Z1080⟩,⟨(R Z2055 u56 56),(R Z6304 u16 16),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨Z3317,(R (R Z7080 u16 16) u116 116),Z3317,Z3317⟩⟩,⟨⟨(R u71 Z362 71),Z4803,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),(R Z5609 u96 96),(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z6534 u28 28),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3524,(R (R Z7446 u16 16) u28 28),Z3524,Z3524⟩⟩,⟨⟨(R u108 Z579 108),(R Z5090 u84 84),(R u108 Z579 108),(R u108 Z579 108)⟩,⟨(R u1 Z1678 1),Z5781,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2623,Z6745,Z2623,Z2623⟩,Z3763⟩,⟨⟨(R u65 Z845 65),(R Z5225 u93 93),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R Z1867 u104 104) u116 116),Z6078,(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨(R u57 Z2945 57),Z6856,(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R (R Z4138 u84 84) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4315 u93 93),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z916 u84 84) u90 90),Z5263,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R Z1923 u117 117),Z6148,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6892,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4548,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1126 u118 118),(R Z5522 u93 93),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u108 Z2173 108),(R Z6362 u28 28),(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨Z3372,(R Z7153 u104 104),Z3372,Z3372⟩⟩,⟨⟨(R u65 Z431 65),(R Z4833 u96 96),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1391,Z5657,Z1391,Z1391⟩,⟨(R Z2423 u43 43),(R Z6612 u104 104),(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3596,(R (R Z7529 u28 28) u116 116),Z3596,Z3596⟩⟩,⟨⟨Z625,(R (R Z5121 u84 84) u96 96),Z625,Z625⟩,⟨Z1743,Z5968,Z1743,Z1743⟩,⟨Z2674,(R (R Z6783 u16 16) u28 28),Z2674,Z2674⟩,Z3833⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4371 u93 93) u96 96),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z973,(R Z5419 u93 93),Z973,Z973⟩,⟨(R (R Z1971 u104 104) u118 118),(R Z6214 u104 104),(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨Z3071,Z6948,Z3071,Z3071⟩⟩,⟨⟨(R u7 Z304 7),Z4655,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u71 Z1163 71),(R Z5546 u93 93),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u107 Z2241 107),(R Z6412 u28 28),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3433,(R Z7295 u16 16),Z3433,Z3433⟩⟩,⟨⟨(R (R Z491 u78 78) u90 90),Z4861,(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5694 u117 117),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R Z2504 u104 104),Z6672,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3649,(R Z7645 u28 28),Z3649,Z3649⟩⟩,⟨⟨(R u7 Z723 7),(R Z5146 u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1763,Z6004,Z1763,Z1763⟩,⟨Z2738,Z6807,Z2738,Z2738⟩,Z3877⟩⟩,⟨⟨⟨Z87,(R (R Z4405 u93 93) u117 117),Z87,Z87⟩,⟨Z1041,(R Z5441 u96 96),Z1041,Z1041⟩,⟨(R u71 Z2016 71),Z6266,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 Z3206 126),(R Z7063 u104 104),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4761 u84 84),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R Z1229 u84 84) u96 96),(R Z5588 u96 96),(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨(R u108 Z2285 108),Z6472,(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨Z3495,Z7385,Z3495,Z3495⟩⟩,⟨⟨Z540,(R Z5058 u84 84),Z540,Z540⟩,⟨(R (R (R Z1603 u93 93) u96 96) u127 127),Z5762,(R (R (R Z1603 u93 93) u96 96) u127 127),(R (R (R Z1603 u93 93) u96 96) u127 127)⟩,⟨(R Z2581 u58 58),Z6728,(R Z2581 u58 58),(R Z2581 u58 58)⟩,⟨Z3715,(R (R (R Z7761 u28 28) u104 104) u116 116),Z3715,Z3715⟩⟩,⟨⟨(R (R Z807 u78 78) u96 96),(R (R Z5183 u84 84) u117 117),(R (R Z807 u78 78) u96 96),(R (R Z807 u78 78) u96 96)⟩,⟨Z1822,(R Z6044 u16 16),Z1822,Z1822⟩,⟨(R u120 Z2857 120),Z6832,(R u120 Z2857 120),(R u120 Z2857 120)⟩,Z4020⟩⟩,⟨⟨⟨Z164,(R (R Z4456 u96 96) u117 117),Z164,Z164⟩,⟨Z1089,Z5481,Z1089,Z1089⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z6314 u16 16),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨Z3322,(R Z7097 u28 28),Z3322,Z3322⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4813 u93 93) u96 96),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1358,(R (R Z5613 u96 96) u117 117),Z1358,Z1358⟩,⟨Z2344,(R Z6548 u28 28),Z2344,Z2344⟩,⟨Z3547,(R (R (R Z7451 u16 16) u28 28) u116 116),Z3547,Z3547⟩⟩,⟨⟨Z583,(R Z5096 u84 84),Z583,Z583⟩,⟨(R u65 Z1694 65),(R Z5824 u117 117),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2651,Z6757,Z2651,Z2651⟩,Z3780⟩,⟨⟨(R u65 Z853 65),(R Z5233 u93 93),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1876,Z6090,Z1876,Z1876⟩,⟨(R u121 Z2949 121),Z6863,(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R Z4148 u84 84)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32798 ok32798)
