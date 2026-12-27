import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s15463 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 5682272791614206427148) (lf 57349) (lf 57349)) (lf 1414164371814563866) (lf 1957999) (lf 116554004594699)) (node (node (lf 3288473609) (lf 828753601907441700) (lf 3288473609) (lf 3288473609)) (lf 13423403202) (lf 1941725) (lf 126450683002920)) (node (lf 1279038238836817932) (lf 12544308436063486623764) (lf 3522861) (lf 868438)) (node (lf 10994520700901422022666) (lf 1013431976714764448) (lf 3309929) (lf 9150612001129799385178))) (node (node (node (lf 1597587) (lf 7231862344203410636812) (lf 1597587) (lf 1597587)) (lf 4228341815) (lf 811059) (lf 116558702215196)) (node (node (lf 14161240211) (lf 122058140074022) (lf 14161240211) (lf 14161240211)) (lf 48933703852101) (lf 3178761) (lf 136350985551916)) (node (lf 2080595991) (lf 53332287348809) (lf 3408193) (lf 16643981418)) (node (lf 97318390292621) (lf 13134604255219359170596) (lf 3449251) (lf 909831586185822270))) (node (node (node (lf 13221666949) (lf 7010456383720266088468) (lf 13221666949) (lf 13221666949)) (lf 4765294659) (lf 958565) (lf 1035922479140667432)) (node (node (lf 10805764233) (lf 107764488208452) (lf 10805764233) (lf 10805764233)) (lf 118760746287240) (lf 3162391) (lf 119859250413626)) (node (lf 11476967587) (lf 1794139) (lf 3375445) (lf 8486529196882861523002)) (node (lf 1450033) (lf 131407143526599) (lf 3506559) (lf 828759097586614280))) (node (node (node (lf 1946263557) (lf 101165136740374) (lf 1946263557) (lf 1946263557)) (lf 6778691653) (lf 16712130743) (lf 864793387331960872)) (node (lf 50031738724379) (lf 5302214727) (lf 3211553) (lf 123158724870216)) (node (lf 10847144912192706764806) (lf 15101305045) (lf 3539291) (lf 981901274113589332)) (node (lf 11437512784544503578662) (lf 57731273269289) (lf 15301640203) (lf 5682263784414951669772)))) (node (node (node (node (lf 548869) (lf 7231817308207136849932) (lf 548869) (lf 548869)) (lf 9224218816401005428890) (lf 1958119) (lf 7114244107)) (node (node (lf 5436219409) (lf 101166076461092) (lf 5436219409) (lf 5436219409)) (lf 15436669122) (lf 25636552814) (lf 1035953265466703912)) (node (lf 103914386186381) (lf 9003002018649834406084) (lf 3424567) (lf 126458467762266)) (node (lf 102266125508770) (lf 1859683) (lf 3457387) (lf 666609718516678668))) (node (node (node (lf 1409359877) (lf 999890386136907788) (lf 1409359877) (lf 1409359877)) (lf 105565935583414) (lf 2007251) (lf 125354795368476)) (node (node (lf 1243008891726479364) (lf 891803992664358950) (lf 1243008891726479364) (lf 1243008891726479364)) (lf 48933166948361) (lf 3293449) (lf 102266795671606)) (node (lf 53330676293661) (lf 66526963769429) (lf 3162439) (lf 8486367065097252634678)) (node (lf 8707655931444491223180) (lf 1099008066820260036) (lf 3375485) (lf 6493884492663606050824))) (node (node (node (lf 319495) (lf 828750302298767380) (lf 319495) (lf 319495)) (lf 13624713411) (lf 2007253) (lf 14227767336)) (node (node (lf 14563860617) (lf 7969885260326791331908) (lf 14563860617) (lf 14563860617)) (lf 1663170) (lf 3326231) (lf 109964048269376)) (node (lf 15235113123) (lf 190221619118106) (lf 3490133) (lf 8412697187890150195264)) (node (lf 1369129474381381648) (lf 135805189808295) (lf 85767678558219) (lf 101164197412872))) (node (node (node (lf 10470137988) (lf 7305631313796454940698) (lf 10470137988) (lf 10470137988)) (lf 117111478853765) (lf 1693419988264583272) (lf 1026926274868150312)) (node (lf 120409073868947) (lf 6510223433) (lf 3162407) (lf 136352864600136)) (node (lf 26940786663461) (lf 15034212570) (lf 3514795) (lf 9150611997831264501844)) (node (lf 135802505322647) (lf 66527500509225) (lf 837769590141796363) (lf 6272559594774731063308)))) (node (node (node (node (lf 286739) (lf 999883789067042828) (lf 286739) (lf 286739)) (lf 12953559213) (lf 1949872) (lf 123152416636939)) (node (node (lf 3422724115) (lf 828755801064947750) (lf 3422724115) (lf 3422724115)) (lf 57729259987013) (lf 3162371) (lf 109962706092076)) (node (lf 121506840682637) (lf 9003002018649834291348) (lf 3440955) (lf 126458870415456)) (node (lf 24741897609229) (lf 15504023779) (lf 3342703) (lf 1130496975293464602))) (node (node (node (lf 4630683653) (lf 792710507210866700) (lf 4630683653) (lf 4630683653)) (lf 175926223028256) (lf 2023635) (lf 8412535038512355262492)) (node (node (lf 14295408773) (lf 122058140106794) (lf 14295408773) (lf 14295408773)) (lf 57729796874249) (lf 3162383) (lf 119858981978166)) (node (lf 15100813469) (lf 15101272277) (lf 3195211) (lf 8412724203990356328502)) (node (lf 1564849) (lf 1892455) (lf 3473789) (lf 666607518621007880))) (node (node (node (lf 79791760605864921497911300) (lf 7969714097152671875092) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 14161600707) (lf 8121147447) (lf 15301640232)) (node (node (lf 12416360585) (lf 972885278631592004) (lf 12416360585) (lf 12416360585)) (lf 5436432397) (lf 3277083) (lf 123158187999296)) (node (lf 94569074278532) (lf 122610245001371) (lf 3178841) (lf 1026926275271098432)) (node (lf 1466419) (lf 1108012517094375590) (lf 11543085067) (lf 882780300735184904))) (node (node (node (lf 253969) (lf 7453250302382673575962) (lf 253969) (lf 253969)) (lf 1026930679425286276) (lf 136905708437688) (lf 1035937872303685672)) (node (lf 119859250946194) (lf 6107603027) (lf 3309863) (lf 125358553464916)) (node (lf 57727649128487) (lf 1843297) (lf 3457381) (lf 1026943867054456918)) (node (lf 136902151184567) (lf 61030076604459) (lf 954865381221548043) (lf 7231790286609372577804)))) (node (node (node (node (lf 1204357) (lf 7305631306099873546252) (lf 1204357) (lf 1204357)) (lf 35738356244535) (lf 974947) (lf 1116978477548240924)) (node (node (lf 10403111059) (lf 891813892429758502) (lf 10403111059) (lf 10403111059)) (lf 44535120453641) (lf 3285391) (lf 123156845821996)) (node (lf 8117414157133615890572) (lf 1777753) (lf 3244351) (lf 15301689444)) (node (lf 1351106279510458380) (lf 15504007331) (lf 3506547) (lf 101166210785318))) (node (node (node (lf 10000375941) (lf 891789699013197836) (lf 10000375941) (lf 10000375941)) (lf 869299194305118368) (lf 1859763) (lf 9150620974244193681436)) (node (node (lf 12282159251) (lf 101166881570864) (lf 12282159251) (lf 12282159251)) (lf 119310502125705) (lf 3293455) (lf 12214681654)) (node (lf 2617548835) (lf 136904298930377) (lf 3178833) (lf 1035927976967716918)) (node (lf 1958059) (lf 61029808365639) (lf 3383707) (lf 828752500516749320))) (node (node (node (lf 221195) (lf 792714905257377812) (lf 221195) (lf 221195)) (lf 1613893) (lf 7986798679) (lf 837769590141796392)) (node (node (lf 14564139145) (lf 118754235842640) (lf 14564139145) (lf 14564139145)) (lf 182524299477004) (lf 3473693) (lf 136352327729216)) (node (lf 125355869642884) (lf 9224362949183415074970) (lf 3391835) (lf 981901273039814740)) (node (lf 12550824083) (lf 57731273498697) (lf 13422362635) (lf 972852292208951304))) (node (node (node (lf 2214731789) (lf 828753601639006240) (lf 2214731789) (lf 2214731789)) (lf 56630687899719) (lf 2056379) (lf 1035944469373550632)) (node (lf 15944730714125) (lf 14698569875) (lf 3309867) (lf 14630469718)) (node (lf 57727112224777) (lf 193520556703776) (lf 3408231) (lf 1035953265466703958)) (node (lf 1531963) (lf 1630361895557480490) (lf 105558888153099) (lf 7969660049559096819724))))) (node (node (node (node (node (lf 90117) (lf 5903651734897633214476) (lf 90117) (lf 90117)) (lf 9224227824150620029098) (lf 7449960551) (lf 981901273039798283)) (node (node (lf 5435957257) (lf 828755800930730020) (lf 5435957257) (lf 5435957257)) (lf 126457260597442) (lf 1941693) (lf 136347495612456)) (node (lf 1279039888305586188) (lf 12544308434414017740820) (lf 3178801) (lf 16643981398)) (node (lf 10994736873683535806474) (lf 123709958095008) (lf 3359083) (lf 8486529217773582450784))) (node (node (node (lf 1597603) (lf 738667311682322444) (lf 1597603) (lf 1597603)) (lf 11732417495893935570974) (lf 13651122103079349665842) (lf 10469687324)) (node (node (lf 7748434236364146507923) (lf 101166210678822) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 57729796874309) (lf 3211529) (lf 8412535047308448284716)) (node (lf 4228112411) (lf 66526963769431) (lf 3473729) (lf 8412553067204515938358)) (node (lf 130303739125901) (lf 13134604253569890156580) (lf 3506553) (lf 122059347632202))) (node (node (node (lf 13221798021) (lf 7231817312605183361044) (lf 13221798021) (lf 13221798021)) (lf 5033730115) (lf 958549) (lf 12214255656)) (node (node (lf 12416458903) (lf 108863999836230) (lf 12416458903) (lf 12416458903)) (lf 1663051) (lf 3227927) (lf 123157785346106)) (node (lf 12013838499) (lf 50033349713947) (lf 3391829) (lf 8265096213702441074752)) (node (lf 35737416605737) (lf 127008828350631) (lf 3539327) (lf 882806691161735176))) (node (node (node (lf 3020136461) (lf 828750302701420570) (lf 3020136461) (lf 3020136461)) (lf 125907571876035) (lf 16577781943) (lf 1026922976333217832)) (node (lf 85232590831888008332066826) (lf 7449731147) (lf 3244321) (lf 125357748158536)) (node (lf 10847144912192639614982) (lf 15101304989) (lf 3318163) (lf 8412724220483030745172)) (node (lf 11437512784544503480342) (lf 66527500738633) (lf 15435874315) (lf 5903624713299868942348)))) (node (node (node (node (lf 155659) (lf 7305604284502109274124) (lf 155659) (lf 155659)) (lf 12953559227) (lf 1949932) (lf 1008926169741606923)) (node (node (lf 1204243) (lf 7969876235535350530084) (lf 1204243) (lf 1204243)) (lf 1646665) (lf 210014640652350) (lf 125351439925288)) (node (lf 121506572230797) (lf 9003002018649834406036) (lf 3522871) (lf 14630600794)) (node (lf 1417261) (lf 6913040483) (lf 3506539) (lf 1103463281961631756))) (node (node (node (lf 2483101701) (lf 747674510937079820) (lf 2483101701) (lf 2483101701)) (lf 1581121) (lf 2007219) (lf 126454307012636)) (node (node (lf 10182981046450943836164) (lf 972868785957175334) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 57729259970569) (lf 3326217) (lf 105565330604086)) (node (lf 10625756950164884652048) (lf 12691792317210438565960) (lf 3227975) (lf 8043735279319965663286)) (node (lf 8707709976289488486540) (lf 1099008066820260004) (lf 3391869) (lf 630578721601978376))) (node (node (node (lf 581639) (lf 7010483405318030360596) (lf 581639) (lf 581639)) (lf 14161584323) (lf 2023543) (lf 704552)) (node (node (lf 14564139159) (lf 891820485338775620) (lf 14564139159) (lf 14564139159)) (lf 1786059) (lf 3162395) (lf 116561118134336)) (node (lf 1351717) (lf 1558295504352788506) (lf 3359063) (lf 8412724209487914467392)) (node (lf 1450157) (lf 1108016365720846534) (lf 1026906483658555403) (lf 7305793433487435923464))) (node (node (node (lf 11543879812) (lf 720660608143589402) (lf 11543879812) (lf 11543879812)) (lf 125907571875973) (lf 1693419988264583256) (lf 1035933474257109032)) (node (lf 102265051635858) (lf 12396644407632502259728) (lf 3211559) (lf 14227783764)) (node (lf 22542605918217) (lf 15034212570) (lf 3375461) (lf 1026940568519524438)) (node (lf 9076653869361651925158) (lf 13282128667113555558440) (lf 864791188308672523) (lf 6493920523659648335884)))) (node (node (node (node (lf 548883) (lf 828750301761896460) (lf 548883) (lf 548883)) (lf 12953559197) (lf 1933488) (lf 125351439925259)) (node (node (lf 5570207763) (lf 828759099599880230) (lf 5570207763) (lf 5570207763)) (lf 40136939708425) (lf 3187075) (lf 116559775957036)) (node (lf 8117414157133615939732) (lf 48934106488855) (lf 3473723) (lf 15033253984)) (node (lf 26941055082509) (lf 15369789635) (lf 3482023) (lf 1130512368456482842))) (node (node (node (lf 9463472261) (lf 101164465651724) (lf 9463472261) (lf 9463472261)) (lf 175926222913568) (lf 2023603) (lf 9150422815860589019164)) (node (node (lf 10256632915856606773254) (lf 999903582289903658) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 57730333745161) (lf 3211535) (lf 123157516910646)) (node (lf 123708011454621) (lf 136903762026697) (lf 3342667) (lf 8486529194683838267446)) (node (lf 1958065) (lf 61029942616135) (lf 3506557) (lf 6125039683181291503624))) (node (node (node (lf 9740205152083120300038) (lf 6494001592850987663380) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 15235342531) (lf 974951) (lf 15435874344)) (node (node (lf 14563844233) (lf 972886377069412422) (lf 14563844233) (lf 14563844233)) (lf 5033730061) (lf 3293467) (lf 125357211287616)) (node (lf 125355869642914) (lf 120410684874907) (lf 3227993) (lf 9150539933640156676168)) (node (lf 3959873587) (lf 1108016365720617126) (lf 12214255627) (lf 891787498379329544))) (node (node (node (lf 647199) (lf 999892586099720218) (lf 647199) (lf 647199)) (lf 1026937276495052932) (lf 1121531563521802424) (lf 116554004594728)) (node (lf 1286173) (lf 6107619411) (lf 3326247) (lf 126458065109076)) (node (lf 57727112241161) (lf 53332287299617) (lf 3506533) (lf 1035951066443415638)) (node (lf 16711622839) (lf 1630363545429098570) (lf 981886979388424203) (lf 7305577262904345001996)))) (node (node (node (node (lf 1335429) (lf 720652911562194956) (lf 1335429) (lf 1335429)) (lf 4362592315) (lf 974931) (lf 94568469331996)) (node (node (lf 12013723795) (lf 909828290939273254) (lf 12013723795) (lf 12013723795)) (lf 57730333745223) (lf 3318163) (lf 125355869110316)) (node (lf 2214846491) (lf 53332287348821) (lf 3277119) (lf 136354743648356)) (node (lf 1351104630041640972) (lf 1876069) (lf 3252619) (lf 134702523793446))) (node (node (node (lf 11074117765) (lf 999910177346502668) (lf 11074117765) (lf 11074117765)) (lf 869299194305052832) (lf 1728691) (lf 11543085096)) (node (node (lf 12215050386) (lf 101166881767472) (lf 12215050386) (lf 12215050386)) (lf 119310502109321) (lf 3326223) (lf 136351656640566)) (node (lf 2885984291) (lf 15101272265) (lf 3244369) (lf 8412580091001303466042)) (node (lf 1564839) (lf 61029808136231) (lf 3408255) (lf 7231862342004387381256))) (node (node (node (lf 352267) (lf 101165002522644) (lf 352267) (lf 352267)) (lf 5704851525) (lf 7986798647) (lf 864791188308672552)) (node (lf 972865490509791368) (lf 5436465227) (lf 3490077) (lf 116561655005256)) (node (lf 56628540153895) (lf 15101305051) (lf 3440987) (lf 1026937269984608340)) (node (lf 1499191) (lf 57731273498665) (lf 14227767307) (lf 74773770665992))) (node (node (node (lf 3288473613) (lf 747685506053357600) (lf 3288473613) (lf 3288473613)) (lf 98530627489893313900199942) (lf 3113076) (lf 1117009263874179112)) (node (lf 18143888187405) (lf 1744981) (lf 3326251) (lf 15033172054)) (node (lf 57727649128457) (lf 123710025212121) (lf 3424615) (lf 125351439925334)) (node (lf 34638576050203) (lf 1941733) (lf 981890277923356683) (lf 999880490532110348))))) (node (node (node (node (node (lf 155653) (lf 828747003226963980) (lf 155653) (lf 155653)) (lf 9224227824150620029082) (lf 7449960527) (lf 1026937269984591883)) (node (node (lf 3288604689) (lf 828759099465662500) (lf 3288604689) (lf 3288604689)) (lf 126457260597442) (lf 1810621) (lf 1026943867054456872)) (node (lf 88521223397525) (lf 119311307530437) (lf 3244337) (lf 123159932829786)) (node (lf 10994736881380117200906) (lf 123709958062240) (lf 3391851) (lf 9150621013826612281444))) (node (node (node (lf 106663500726404) (lf 6494001588452941152268) (lf 106663500726404) (lf 106663500726404)) (lf 106115691405495) (lf 2023669) (lf 119857237147676)) (node (node (lf 1220629) (lf 1071957877524906022) (lf 1220629) (lf 1220629)) (lf 44535120437257) (lf 3227913) (lf 9150539918246993887276)) (node (lf 4228112407) (lf 66526426882121) (lf 3522881) (lf 8486340043499488362550)) (node (lf 97318390243469) (lf 13134604255219358924836) (lf 3187075) (lf 5460866824533992112136))) (node (node (node (lf 73735) (lf 693635711844433940) (lf 73735) (lf 73735)) (lf 5033746499) (lf 2040053) (lf 12885426216)) (node (node (lf 14563942551) (lf 1071965575314260038) (lf 14563942551) (lf 14563942551)) (lf 7181393995) (lf 3277079) (lf 12483117114)) (node (lf 15235063971) (lf 190221619183690) (lf 3424597) (lf 9150539929242110165056)) (node (lf 26941055115281) (lf 135805726941383) (lf 10469212171) (lf 891813890416492552))) (node (node (node (lf 80999653353768227677749252) (lf 7010483408616565243930) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (lf 125908377182403) (lf 2039929) (lf 1035930175722176552)) (node (lf 85232590957989897410068490) (lf 7449731143) (lf 3277089) (lf 126457259802696)) (node (lf 15503646887) (lf 14832803997) (lf 3408225) (lf 8486511196778003169364)) (node (lf 101717107859607) (lf 66527500738601) (lf 868363) (lf 6051198665889813790732)))) (node (node (node (node (lf 286731) (lf 693631313797922828) (lf 286731) (lf 286731)) (lf 12685107373) (lf 15973843120) (lf 1026940568519524363)) (node (node (lf 1543675923) (lf 882795693897973796) (lf 1543675923) (lf 1543675923)) (lf 44535120453701) (lf 25636552766) (lf 100067101294636)) (node (lf 88521223348365) (lf 9002984002601856041108) (lf 3359035) (lf 136354072559706)) (node (lf 26941055131685) (lf 7181475939) (lf 3285391) (lf 1130484879725854732))) (node (node (node (lf 4630585349) (lf 828755799320117260) (lf 4630585349) (lf 4630585349)) (lf 35738356162593) (lf 2056439) (lf 10469851164)) (node (node (lf 14295408787) (lf 828759099868315690) (lf 14295408787) (lf 14295408787)) (lf 57730333810761) (lf 3178765) (lf 116560447045686)) (node (lf 10625756967207516225552) (lf 123709622493385) (lf 3260743) (lf 8412670160794827784246)) (node (lf 1450155) (lf 9003074083391570215076) (lf 3416479) (lf 6124985639985762959368))) (node (node (node (lf 9740061023700435124228) (lf 7231844334202947633172) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 15235326147) (lf 991351) (lf 14630469672)) (node (node (lf 10805747849) (lf 972885277557784644) (lf 10805747849) (lf 10805747849)) (lf 14631395522) (lf 3195163) (lf 12885606464)) (node (lf 55528357437477) (lf 121510733373595) (lf 3424599) (lf 9150593972437638709312)) (node (lf 1581233) (lf 1108016365720846502) (lf 85769020735499) (lf 882780299124572168))) (node (node (node (lf 11544002701) (lf 7969714100451206758426) (lf 11544002701) (lf 11544002701)) (lf 1026937276696404162) (lf 1693419988130267224) (lf 954873077803057192)) (node (lf 119857237680274) (lf 1728595) (lf 3227943) (lf 119860995244116)) (node (lf 57727112241189) (lf 1835231) (lf 3391845) (lf 119853881704534)) (node (lf 9076653868811560468630) (lf 13282196222757367775272) (lf 864793387331960843) (lf 828743704692031500)))) (node (node (node (node (lf 548899) (lf 7010483400919983849484) (lf 548899) (lf 548899)) (lf 12684992669) (lf 958563) (lf 10469310492)) (node (node (lf 1812127763) (lf 855785095410728998) (lf 1812127763) (lf 1812127763)) (lf 48933703852103) (lf 3252619) (lf 11543429164)) (node (lf 8117414157133615939724) (lf 12618104419557713788998) (lf 3506491) (lf 136354475212896)) (node (lf 11068262641749675245580) (lf 15369789603) (lf 3359091) (lf 1130514567479771162))) (node (node (node (lf 11074084997) (lf 7453340366678639755276) (lf 11074084997) (lf 11074084997)) (lf 106115691389105) (lf 2056419) (lf 9150539909450900865052)) (node (node (lf 10256777031044682629126) (lf 8781505956480817807402) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 119310502125765) (lf 3244303) (lf 125356540198966)) (node (lf 15101075617) (lf 14564368585) (lf 3457357) (lf 1026920777712959542)) (node (lf 1400999) (lf 61029942616103) (lf 3539325) (lf 6493974564656153624584))) (node (node (node (lf 13422895236) (lf 828753600833699860) (lf 13422895236) (lf 13422895236)) (lf 14161633475) (lf 974935) (lf 868392)) (node (node (lf 12416458889) (lf 108858631127110) (lf 12416458889) (lf 12416458889)) (lf 5436383245) (lf 3375389) (lf 126456722931776)) (node (lf 1026915284114751620) (lf 9224371956933029675210) (lf 3277145) (lf 8486529204579442917448)) (node (lf 12550856883) (lf 9076870067985174806694) (lf 12482723851) (lf 7969885227341442498568))) (node (node (node (lf 9961593097067841011718) (lf 7453340374375221149722) (lf 9961593097067841011718) (lf 9961593097067841011718)) (lf 1026937276696404100) (lf 136905573990584) (lf 1008922871206674472)) (node (lf 18143888236565) (lf 5839151123) (lf 3195179) (lf 14227947604)) (node (lf 26940786647049) (lf 193520556769360) (lf 3539301) (lf 123152416637014)) (node (lf 16711688377) (lf 1630363545429098538) (lf 1026922976333217803) (lf 7453151215494289850380)))) (node (node (node (node (lf 1597573) (lf 7969714092754625363980) (lf 1597573) (lf 1597573)) (lf 4362592311) (lf 974899) (lf 100066027552796)) (node (node (lf 14161207443) (lf 101166210482214) (lf 14161207443) (lf 14161207443)) (lf 48933166964745) (lf 3547567) (lf 126455380754476)) (node (lf 2214846487) (lf 48934106603593) (lf 3309887) (lf 15435907174)) (node (lf 1351106279510409228) (lf 57731139018789) (lf 3408249) (lf 138001058676774))) (node (node (node (lf 13221601413) (lf 1071978766501003276) (lf 13221601413) (lf 13221601413)) (lf 869298094524989600) (lf 9224480056518695862450) (lf 819749693805658152)) (node (node (lf 10805764245) (lf 909831590682116158) (lf 10805764245) (lf 10805764245)) (lf 118760746303684) (lf 3178773) (lf 105565599039546)) (node (lf 2886000675) (lf 16711950553) (lf 3293521) (lf 8486367067296275890234)) (node (lf 1958055) (lf 108203214782563847118798886) (lf 3441023) (lf 828753600028393480))) (node (node (node (lf 614411) (lf 909808493958610964) (lf 614411) (lf 614411)) (lf 6778593349) (lf 7986667575) (lf 954863182198259752)) (node (lf 972878685320429716) (lf 5436465223) (lf 3522845) (lf 13422477384)) (node (lf 10846928731713944436742) (lf 14832853205) (lf 3473755) (lf 1035944469373567060)) (node (lf 34638307581975) (lf 66527500755017) (lf 704523) (lf 972852293282758664))) (node (node (node (lf 5435957261) (lf 792721502327144480) (lf 5435957261) (lf 5435957261)) (lf 98531217785703672605851654) (lf 2056429) (lf 123151745466408)) (node (lf 1279039888305635348) (lf 48933972254741) (lf 3391789) (lf 15301640278)) (node (lf 1400875) (lf 123710025179297) (lf 3457383) (lf 1117018059967332438)) (node (lf 1414164371814629418) (lf 1941677) (lf 1008911876090232843) (lf 666609717644263436))))) (node (node (node (node (node (lf 286725) (lf 7010456379322219577356) (lf 286725) (lf 286725)) (lf 9224227824150619963546) (lf 1648378493627318350) (lf 119852807929867)) (node (node (lf 5436088337) (lf 101166076264484) (lf 5436088337) (lf 5436088337)) (lf 15436677319) (lf 1126034063100707004) (lf 1035951066443415592)) (node (lf 88521223397517) (lf 119311307415701) (lf 3309873) (lf 125358956118106)) (node (lf 12550774955) (lf 123709823844512) (lf 3441003) (lf 1117018059967381604))) (node (node (node (lf 872488965) (lf 828753600296828940) (lf 872488965) (lf 872488965)) (lf 12953575611) (lf 2007267) (lf 123155772080156)) (node (node (lf 46731190509573) (lf 7969849215037097885734) (lf 46731190509573) (lf 46731190509573)) (lf 57730333745221) (lf 3260681) (lf 8486529189186280128556)) (node (lf 1318945) (lf 53332287332425) (lf 3547567) (lf 8412580088802280210486)) (node (lf 6936768500368374268044) (lf 125909316706469) (lf 3219847) (lf 6124949611188743929864))) (node (node (node (lf 188423) (lf 7969687075554907602964) (lf 188423) (lf 188423)) (lf 13356277955) (lf 2007269) (lf 13422362664)) (node (node (lf 12416376969) (lf 891820483728162884) (lf 12416376969) (lf 12416376969)) (lf 99740291233317385788735498) (lf 3293463) (lf 136351925076026)) (node (lf 12013887651) (lf 190221619183642) (lf 3473749) (lf 1116998268757917760)) (node (lf 1369121227708629008) (lf 131407143297191) (lf 954848888546885643) (lf 101164197216264))) (node (node (node (lf 94568470126724) (lf 7231844337501482516506) (lf 94568470126724) (lf 94568470126724)) (lf 125908377215173) (lf 13872496543863466164312) (lf 1116994970222805032)) (node (lf 120409073885339) (lf 5436465225) (lf 3227941) (lf 13422641224)) (node (lf 126456052375714) (lf 15034212570) (lf 3490145) (lf 8486529211176512684116)) (node (lf 105015642841239) (lf 57731139051561) (lf 16643981323) (lf 6124985642184786214924)))) (node (node (node (node (lf 548875) (lf 7969687071156861091852) (lf 548875) (lf 548875)) (lf 12685107357) (lf 15973843120) (lf 119853881704459)) (node (node (lf 1812111379) (lf 999910178957115428) (lf 1812111379) (lf 1812111379)) (lf 48933166964805) (lf 25636487230) (lf 105564659515436)) (node (lf 103914654638221) (lf 9003002017000365523092) (lf 3391803) (lf 125359358771296)) (node (lf 26941055131661) (lf 7181492323) (lf 3309935) (lf 1130494776270176282))) (node (node (node (lf 1409392645) (lf 828759097855049740) (lf 1409392645) (lf 1409392645)) (lf 175926223028272) (lf 2023651) (lf 136349911810076)) (node (node (lf 14295474325) (lf 909828291207708714) (lf 14295474325) (lf 14295474325)) (lf 48933703852041) (lf 3293453) (lf 12214517814)) (node (lf 12953329821) (lf 136904298930389) (lf 3293511) (lf 1026920777310191670)) (node (lf 1450151) (lf 1099008066820014244) (lf 3441021) (lf 6493920521460625080328))) (node (node (node (lf 9740205138888510980100) (lf 720657309608706068) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 13624729795) (lf 8121147479) (lf 15033172008)) (node (node (lf 12416458901) (lf 107759119499332) (lf 12416458901) (lf 12416458901)) (lf 5436432453) (lf 3244315) (lf 119859653066816)) (node (lf 10773096719422698307588) (lf 122610245066955) (lf 3490135) (lf 8486529200181396406336)) (node (lf 12953460909) (lf 1071983720075411622) (lf 327691) (lf 7969876220142187741192))) (node (node (node (lf 94568470126724) (lf 828753601236353050) (lf 94568470126724) (lf 94568470126724)) (lf 954873085387358340) (lf 136905708437720) (lf 1026930672914726952)) (node (lf 119859250954395) (lf 5839167571) (lf 3260711) (lf 123159530176596)) (node (lf 26940786663433) (lf 1827034) (lf 3424613) (lf 1117012562409111638)) (node (lf 12953526455) (lf 61030076801099) (lf 900822184887795723) (lf 7010429357724455305228)))) (node (node (node (node (lf 77978150488493595035746308) (lf 7231844329804901122060) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 1564735) (lf 958547) (lf 1035913683047612444)) (node (node (lf 10403094675) (lf 882806693175001126) (lf 10403094675) (lf 10403094675)) (lf 57729796874311) (lf 3260675) (lf 119858310889516)) (node (lf 8117414155484147122316) (lf 12618104419557713788950) (lf 3522875) (lf 126459138850916)) (node (lf 1351106279510458404) (lf 15504007363) (lf 3424627) (lf 1130534358689366042))) (node (node (node (lf 13221568645) (lf 999907978323214348) (lf 13221568645) (lf 13221568645)) (lf 106115288670369) (lf 1859795) (lf 1116978477548617756)) (node (node (lf 84023517546408279781031942) (lf 891806191687614506) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 110514274869385) (lf 3260687) (lf 126456051843126)) (node (lf 1335331) (lf 16711885013) (lf 3490125) (lf 9150611981338590085174)) (node (lf 1564843) (lf 57731273252903) (lf 3359103) (lf 720650714149552136))) (node (node (node (lf 106507) (lf 747678908983590932) (lf 106507) (lf 106507)) (lf 15235375299) (lf 974903) (lf 16643981352)) (node (node (lf 14563942537) (lf 972886378143219782) (lf 14563942537) (lf 14563942537)) (lf 182523896823820) (lf 3391773) (lf 12885770304)) (node (lf 125355399856260) (lf 9224371956933029675162) (lf 3359067) (lf 9150611991234194735176)) (node (lf 12550824099) (lf 66527500755045) (lf 12885426187) (lf 891787499989942280))) (node (node (node (lf 1140957193) (lf 6494001599448057430048) (lf 1140957193) (lf 1140957193)) (lf 1630279) (lf 2056411) (lf 1026937269984591912)) (node (lf 18143888236557) (lf 14698586323) (lf 3244331) (lf 136353669906516)) (node (lf 57727649128485) (lf 193520556769312) (lf 3359079) (lf 1117015860944044118)) (node (lf 136352328261814) (lf 1630363545428901930) (lf 102261695397899) (lf 666609716033650700)))) (node (node (node (node (lf 1335443) (lf 828752500785184780) (lf 1335443) (lf 1335443)) (lf 4362592287) (lf 811091) (lf 109961632350236)) (node (node (lf 12013756563) (lf 972878685722574886) (lf 12013756563) (lf 12013756563)) (lf 57729259986953) (lf 3383707) (lf 11543593004)) (node (lf 4228128799) (lf 66526426882133) (lf 3350935) (lf 136354877866086)) (node (lf 97318390292645) (lf 13134604255219359170628) (lf 3424633) (lf 12348989520))) (node (node (node (lf 11074183301) (lf 828747003763834900) (lf 11074183301) (lf 11074183301)) (lf 1597507) (lf 991349) (lf 1026915279751708712)) (node (node (lf 10134659209) (lf 891820490707484740) (lf 10134659209) (lf 10134659209)) (lf 118760746303624) (lf 3195157) (lf 109963645616186)) (node (lf 11208532131) (lf 16711885001) (lf 3342673) (lf 9150539925943575281722)) (node (lf 1958079) (lf 108203214782563297027211302) (lf 3473791) (lf 7231889363602151653384))) (node (node (node (lf 1155085) (lf 828753600967917590) (lf 1155085) (lf 1155085)) (lf 55531042054213) (lf 16712130791) (lf 100061329932328)) (node (lf 1269787) (lf 7449747535) (lf 3178785) (lf 119860189937736)) (node (lf 10847144904496058220550) (lf 14832853149) (lf 3490139) (lf 116555346788436)) (node (lf 11437260579116744491030) (lf 66527500754985) (lf 14630469643) (lf 5534689831825006821388))) (node (node (node (lf 2214731785) (lf 101165807829024) (lf 2214731785) (lf 2214731785)) (lf 98531217821735768226848774) (lf 2007277) (lf 125351037157416)) (node (lf 1279039888305635340) (lf 12544308436063486623812) (lf 3457325) (lf 15435874390)) (node (lf 58827831877675) (lf 123709958095064) (lf 3228009) (lf 1117019159478976598)) (node (lf 1414164371814629402) (lf 15906676909) (lf 981894675969933323) (lf 8781316788803793485836))))))
set_option maxRecDepth 524288 in
private def p15463 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x2ca4b7c03d00d50f061e083c5087925b61b2848684a3094c128843c926724cc0af496b8b1a156c1a2496185e20d12255c2af009e12ac29f82ea92bf00e40354937807201a201dc03b034a01aa47ec3b1050523ee1da84068b73166429a82d68b6b0dcc0954017816a23dc00b45b3848e0a022d8c445090d16b629389368b570bf405545a791fa05422d2c247051116861d882888353149423d41a78352120c0d344e791e60e8a211c54f0845044623d85250461043e0878111090d0936126824b0879053e0a784e709ed166e24f84888b2f16bc2c9c56706e9043601c810d00d1138e02284e282b301240ac44938096124a0c0c05b03010b1e02e82c68b2301742d340a9811e02a22c7c47911f500fe01f8150800b0abc0024475888a11d2028c04500a10136022804c809f01140274053808a014a1d1c44107450576024815c8307016c0c140e380b2038a072c05901c909f6025827c80cb015c032427b809609ea13fc04b04fd058e024816282bf01240af41618092058205bc047016d02d602380b48167011c059430388860c0a180c4430601061602d818488d310fc234446d887e11b217fc44305fd0e9622083a4873f11041cf43a188820e822c6c5a10b2d15ee2d0857a8a9b16842a645098b4214222b7c5a10add15fe2d685aa89fb16b427e44d78b5a135a2b4c59b0afd154e2cd855289cf166c27345278b4a2582248c5a50921149629385248a2f149c28b45018a4e140226ec52709b9159e2b485668abf15a42af454f8ad2153a2a4c5690a9114de2b4853689b715a426d45898b2616222bec5930af914d62c985348ae3164c2b845838b72160a2bbc5b90aed147e28f85908a7f147c29f45638ac6163a2c0c5630b0115562c6855489cb1634272447b8b6a11ea2d7c5b308f516ae2d5847a8b3316c423d44978b5e11ea211c5990845005e24b80168923124400b495b83f6048c11143ab888e0eaa102c47904090c2e224830a86af11dc1ab435988ee0d621aac47706a90ea622383a8875f111c1d743ad888e0eb2188c44906210c36224830c86131124184430f88920c3a238c44508e111ce2228472840f11e4103420388f2080a495c45f12091656127828089c70dcc15784e289ff164c27f44a5894a166c282895c8a6705a40e3451d86fa0db228cc5630a3913b6024812312be13b449544f192b613c2276c4ed0b361462265c51f0a6512de2d284ca812f025c0124155827e05521a1c3430b2901d625b807492d30cec1c3494785e623aa492c925128d259e02d88e8924b06cc49249658a5212822d3c245058d14c62d385308963011403a84b10b4a1284028800702b124f603a893d0169138e02984e30259258e1f78594896b01d425a894300a112ee25d8074858f0fc41634495808a12524b0c4b100e905660ac815e8cb3086c32c495f83f6088a4aec22d0391146e2c6851a89f3158c27c495b8ac6134a259c4b300e902a6014804500fe03d402784bf015106060fd818092b30bcc1a3495780b606024a6c43f129925560e182328a1f16ec2d6850e92a700cc034495188f616742d685aa929f04c41c3494d889a11a24a5c5bb0ab316b42ac459f8b42167a25cc4b900e9150e2d6854292931154246450b88f2062400f850a83ff074c11081fe897f12fc2d384a2928f11f420949458b3613b2271c4e31287166c25248e9808e01d449e80b68a1b16e42864595884611ec4748594927f127c246493b887e13d624f891889d3169c27a449b809224fa033c03300cd124e27484f10926126c250852f127514ae25a8074892b01d425884b509261254250852b127724ec02849418b3614aa49fc13d02bd126624c80748987166c261493d8986166c25a4499893212da283c49b0a0d24ee004827c924f100c34e44c18b4a1302268c075124e1282262c58d09a1126624c84c5016524ce49984e89273169427444cd8b4e1332294c5a50a5124de26f812a81df11e423b80ee926b13142c684ee9267169425044e189c224c62d384be925f126c278492d8b7616162d6858482b313c403a849b0971054e0a9801b02b124ae09e815c9253026407849278b4a12c2492c47d0815248e1238284924300740118150923f114c2dbc48b093f16dc24f85a98b5211ea285c47908ee03c224ec49d0a15247622281f508e1246e19b844503ea11ca237c445066611ba48cc44d0919245e2308915888a07cc238490b88b209e418a437988f60de448585aa9227115c2464911867e2412487c481081524361ba8543121716b42b2490986ee049c057811288d710fc23545978b2e108a2a2c5a10a89241e11a84108a2b157c2b485148a8315042abc5b90aad2416222846e8a970c542a085b90a95240e22383a909020c22480c457043a078247fc443063a0bbc17f48fd8286050410448fb840a06dc10448f9849e0b323eac8f90fb20a5c3ea48f9800a1f6c14d87d2841311e41044005855a0a543eb40018012001400082dd052a0c4c13d80b50a5a23de2c684c491eb11041d288f388f615bc2d085ae828b050c0a2843c91e3102c0d9841288eb0ce423a48ef888a11d2476c47b045e16ac2d6852091d70b141a2847b0aae23a62dc85a891cf10fc23483a111cb16742b6c5ad0ad9238e0cb88e188f613fc2c985b091bf16e42db48dd887e114423548db85e60d12233c43f08cd) (q (ReplayFast.packedGroup 6 0x299a534c71907ca1952533ca370c521c3c532c12906ed298e52e84430eea2542530c2550591297e12782c88eeb0ca418f8775146e1dc252ec71b147a1c82214c35f01ce10a252dc38d074323cc1d04a59837e103a4ffc38d13fd295e51e85e087bb0fa41ee868894ab11244cdc4791335294e22a893e812f0c241858249012d29461248337061128b621f84410e3521ee227887a93fb0084166475b86461d6a28ac457043a122a20bc51513010d2e2a485728293052420a841707f227f41a541498b5226942ab8a2c828305240a083aa949f087435c4a4d863e1c02525c41f134929261c88a3b88be0f2a17fc2ff062a0a341ba47d594760c7437d40058faa00122a0c2f11302150417f4a47803a055a522c25f11fd290e19c837e88530d5c21484771335290621f84430ded25362bf859d129916162a1858505fe107c1fc4a3f8de21bd451ec441146d03f609480fc94770c9c18d86dc947306e420645458a8a161a51bc38d1349288e226898a92a325442364a0f889e262a504c129144125de194831b0e0521ee191898a89c7020c2714065810a019242cc85910f525ce04481c892bb0b944b94797853e28223cac02f12ed1e4e042895c8b230b842c8479186ba283a3c7c21d122510b602c847700ba1e5447c879300b61e440da878f03721e5c21a842d144528d601980548347068c519806a933f0b2c164802304aa267c0c44a33803a0b22518c38f07f128be1dd8006945b107c1a54a2b89061204514c0e7144f0d5c21d8208943f120450f4a2580460b22511c3bb07aa178a510c47b09ba03fa307c05d0c12236c3074a1f865a0dfa507c0e7143d27460ea81ea8bcb1154244446b80ba0fec2f285e1131a162c2af846b0bbe236c2ee446b890217941fd85e1131a162c29b805d00ae0b5c12e85d904c2176c12c85870b3e0bdc18483190666179c23585dc892704fc0b34007800e124a436c13d02c519de13089d08327064c33b886c941b0a6450c47d5941a1f52002ca0d0fb600143ee4a0d941e283250fc2f706ad1d3621e824d0e8b0e64012436b86a20daa13ac36304e91d0e3a28743063e1d323a2c31b06461d1250ec3bb02bd019607d806494370bc417f480f86a203b21d6c1510759064e07d80f5101d01960c980649433286415282ab11a9286646382b11195285e218830a94130a5c5044a1587f627d2509c10700d111ae227846a942304f40ac4a0f853a0a7c14c88d8941b283415782b111ad283646982b311a9282e1a884fa8a5b14b44a088f70a56002c05a4a0985221f32434c39107550f4e1c5839e879f0f4c21783ce90330a4c460480b901621a407c8818901703ec07a880a940f111c4da4979889a12223e2c8bf0f89001e00a800712f128161fd83a892170bbc48548bf85320a9445f447188c207c4238493585de0bfa05bc163126a02da501c48d0b27164c2e0498f843a244c43bc22f0f6b14942e147b38f6605c43da485982e605ec43b47af90b21ebc0b9885290fb0e441e844938926057a09cc13902bd21ee43e816f10f513ee12482cc838b0d4447c418380ba0fc409e818302be263c2794183838a060c27d898f8a3e101a0e2c1c5131e101a500c257059127fe2cc858907e527f62c4855c937f082c4df40db826a036a4fdc4790416121a4fcc38d073d27de12e83e3073d257e1f9892d091104562418481022a257c08949f587220ea2131c26304d600924f9c14d038606724f8c21d046101be01e806e93df224444d83f1114927b619b8472926724cc02849eb913a27a61678896905b064c41649e7829a0e924e5c45f08e10dde4e5837693cb0cf423940dd826a03724f1c54905fd278616288da90931004245483f909220fc07b87ec93bf0ca44c549dd88f6145c0ff498f8ac612e2432c2c507f1212e2cc8571073d20762c483f4902b263c1fa4807900e207442580f91029201e403886493b704bc11c49af82620452406c0fb01ea2032420c9af05fd201e42080fb100d207607a80f70fdd19de07c881c8cdb19dc12e866c923f100c48f49d982fe16a428681fc93af051c0a4843c93ab016c25c49d388a6122a234c8e508d127461c683a2939f0b4416787f0939b10fc0f1c95111b9077e0ef841d03c5272e2b385ae8b5700c42d544bf85520bf425f804e9393023404a87e0897f12fc055493d808e24f24abc13b0322255a4e3c39708c610f24e2c2e5076609f24e1c0990175270610b817d0405106620c8488937f08940ea8202937b0cf44774577826a0d841c3456b8aee15aa4ddc3e508cd26e617b83088603110c4d78300936f0fec20949b587f6121a4d9c44504eb08541fe848684db09b400e82749363010c13a49af8a9216ba4d6c35d05ee0c2a4d5c21b04010fde2d4858307ed26a62268996934f102c20084888a8b151417f49a58b3216241fc49a3886e0eac1d48043049609ba4d0c35f133f039c1ab490384ce240a4cec44d08d5266e106848693330cc41bf4997863211aa1c1c1270705265618c8993815e0c2a4c8c31f1315263e2c48598931b017402d898293172544235498980b2015c4c3c12901fd26164ac855b0b3e11aa4c1c38d07f12606178834a92ff01741718526803300640a8497d848e0ad4140497b807a01a24bcc27d12ca01424bbc0fb00c925d61b1811881d7026407549738766101a4b8c12503ba) (ReplayFast.packedGroup 6 0x18417b835d012e2944164462983e6274230ec21d129114d60d7840c88d3251c3814097812e0b2a1eac58f08660f540da81bb040d109621f898a8537037c138c217040d040615682a70536231a04bc06108920b0c17b835d0f220d5c06f809713f60ff41fd8101145a18bc18786a0820301841ae8097089227ec1fd8791087e04043148271143e189c2128a6b12a11096191862284e318a421f82710a6a187a080c09700c20bdc1ae8357089227ec1fd83fd01be0b0c080861d14421874030844906ba27ec1fe83fb05860bdc1ab80df02020e34212844d066a0c2412c8468884b09c4348831908491876161806105ee0d741ab80df087e0c3a29ac31912ad040621f89d30201119e47284668203166423d853509ba0402212c3e3084909c61ae82f7061226b4124804104e1025e030835d0c3a025a1d6c99b07f60eb230ec3fb075a0fec52a409780c21e444dd82f706ba0d5c04b8a2d0d4218bc36c80df13321c540318a0889eb0534327430f8b5e018c26d8537020108ce2dc8232812f01843c8830f0c5201843c882c309ea18ac1c6809689eb10fc27a409780c210fc17b835d06ae112416182c9004600743a1809706321872187c9bb00c20bdc1ae8357087e037c16189990b5e136c29b89e3061e04a407e80a506160c641bb430f861e1a3a4f1c699061f018c080c2d702020964052830e93a7018c34d49bb87fa01841ae8a54933f02944d64997843a23b2496c1c311d90d36201834d125a274a4c1c3fb0815257e48e86f2924f07bc4e8446988d227e2212c25d084924761a6892d0851239e4fc89e30ae5053e1fd814e8b3f23cc4fc45878b7610a6201845309110fce178877087070534473425781be081a030c0610595053e12b82cc80c3053c1fe858700c2297c1fd82c30d261bd431086f100c60e0c37b83fb0de2110437a82c30b3227fc29a840305ae1bcc12e892b067e1b6a1c1c38d08821a4c031844d0afe125c2cc859d0ade14d44fb82d70db6096415e83191376192212ac17d130501860a783fd0586161c030862d07f60ff421441f1867e23ba074c1d5137e089423081f1036a07aa030c14f07fa161c52f83fb09061204161806101d20954424862900c60e0c1f9861b0e350fce22b84430b32125c29a859f05ae096412d86e3132e0af21c1c4430da616a42d788df09b61454200838301be0f3c0da8a2684ab212422183fb09ea1c5a074c061029e0fec161825501d2212435a40e980c2053c1fe85870586212423f848101d224741fd862900c60fca48ec46308f228e44df83531466275c3a1802487e70fec0ea84430906120436985af09b60e0c06f8a27036e081212ac3f300c3053c1fe85870586095422b892712be1a3c03086a10c37117c48e4061829e0ff416181f907f6186c030869a92bf115c221821d127d249e1fe83fb0d360e34493895e8b0f12044cf8a2a87e7053c1fd82c30b0e0b0c0a78a3b071e0fcc2c484430b3128ee1fd8a3a947f12045214a3b8806161e424871684ab0fec1fe847f08f20b0c34d868d04c207542c3846314020b2412a843c8b0f0ff41fd869b071a249c34e83f30b0e15bc1cf83db0c7528a60a686548ec71d6c3b142ff8ace153c2a4845505de0bfa4aac4390b1d210629289548ee3110c420461d892e26942cf817d11ba1dc430e4987836a27424abc3e312a1067e19c8904833324d4380414f829e1bd40cf83ad029e0b0c37884410331247e20085b9838210420a7c5b90ee2067c0a7861b075a18b416186291093098422185af092e28dc29b856f05ae064433b477186be083c514414f833e053c16183ad085113d62cc8589069911b610b893a87ef0c7c1948770829f067c1d6814e84af008c00e8256869b0e3c20183f2829f16e452f82c3029e0fdc242834d040e082410b843903aa110c0cc871b0d6a247c22b857f0e2e16ec4248a3a87ef053c0cf847908860b0c2d7853707ee082c2d8871b0d42098403182d687ef0b0c1fb8443033311b44ff414f8b72297c0fc82c3029e12141a682070412085c2198439033201862218061146d0666221844d0afe247c2dd8717091610041e5414f8b72067c0a7820b13f610ac1018217088613d20a7c2c3033207e41fb806184c20e3422185af092e14dc2b782d70cee0e7c03180610276255c1f2814e87ef110c369869b00c611ec26e838301be29841ab4383930e03fc1c1870e8333110c51b83f708f61a6c200850100c60664207c1c1081d28e610581d5044a0812510c3e50c7516e60d68a388853110c34f871904c2018c2dc43ad94660b24011825784ae09241d641ab8d3e018c510419f841a10a40cf81aa822304a408849df889a262c18f86fa8357072c16481ab003a01a24e3c4030da911b6200840a884b0e7c472846c833f1094209819f14020eaa2a2c44d13bd0be612482c881d30be40748356884b10940e7c1cf082510960be8429041a11e41618a3f084a16c41ad85448eeb098449a454588861514389862d0dae1c04094831b06ed15162218a370da61c3c37e831b14cd1096161817d147e297c52e854506b6266c212842708861dd438c8701149a0bbc13088408eeb110c51b83f70802100c1e587168e8711e40ea89c68a8b0b0c0be8429147e1dd436986cd0dae09844c182ef0e8615123baca5d14c61dd45344a6b87ca18523bac4430eea))) (q (q (ReplayFast.packedGroup 6 0x26d4073820904e20fcc1a3875e84e31db44348760841326d4073820f04e20d1410486ea868b1104107834685e311840cf42718df221a437641ab88be067a0a7c25d07ce279a074c1ab029e1c3c0a781ab01d21c6212bc57f0b0d03a612b834301d210fc0d5814f041e078c4cd876a84af03a40d5814f03ae0fdc3ad41e3887e21ea074c14f035603a438d41ab83561c4c1a2843b04ae0d944ca81e30b1d095e12b81ab068a075434c86b308a209c20f1c1ab068a07541c441ab868a10ec20f8365132a06ac22080e914461c820d5c41f07de163c1a281d5041e06ac34b869506460bc20d5c41f07de163c1a281d501d20f540d581e2883f163c22080e9083e288a1f7c67706890e0e1cb8744868f0bcc2d78a530abe085c4938346868b0d1438983450d320e0c22682718c9e0e3413843a38a861f521a2c38308d20c8c34a870108d20fbc23681ab871a11040d582590b5e125c29b855f0ade0d141d1446d870611a4074841e88d3113c1c142f186ca1a5434688dd05e2168c06f85671211078e22081e3128e1aba0f1c44103c5113e2208a22883f0c8c4bb86ea87df0e0c22080e907de26ec51143ef8706083c073846d04090f564dd841e87070e0c074844108d21c821c1c0e90706039c386438384ae03a4220820f040a0d0c10b8a530edd0d0e17b881c85e30c8c227427187ca0e0a12bc0e9029e083c2c787690f0e110c1a1843b03a210e40ea873708ae15fc2dd83d50f020bc4138896304ad0f5639b84570f0e083c073835f06b210a424487850802297c1ea43438b1e03a40a7876908861e1c107857f0b761a1c3c0827104ae0fbc1a1877c8d0f083c0738205042e25243be4225836a08922c7c0e90e4203a42c7820f0882266c38646778876207227ec4fd0a4118a64f1894b1225107e22089fa88330f5c1f28686871311040f186b285371a8438684190e4108e61a5867681d308e4074814f0e1d08e607487130b1e03a438286fb0882251a074c20f029e0a6c0748389131607d4097841f04721bc410b8443127d107e1b2841e8713110414d80e9041e261449f82170711107e48d843112bd0fd618d8774871307d44ed429b8b1e053c14d820f06d20e2438383f50e320b1404b87a287eb083c2bf899b0b761dec3c7873512910e263a88749058a266c16587a285370fd4220820f0e56266c2bf85bb0f1e1c0422085a90aae15fc2dd820f08aa252414d88db12b2122410b81b50686037c200862907120e2c102873908660f321a1c5a90aae15fc2dd84551292256420f83428e9b117c48a472b8882083c4cd86d6883f085c06f81d104090fd60a7858f0d9e11042bf85bb0f1e11042bf85bb083e0fd4247c3650e9a23944af441f8df20c6c47f43f58eb20fd43954419858a212214dc959053625221fac41f1291095e221857f04ae16ec20c42578afe16a42dd85570b06123c4f183f5042e095a39ac2170c521cd24c8c4550b35262e22a84570e5d261622a84570d5d257e05783370615163e073820f103a10ec2c7481d86da26822a0c599071a20721dec15b07790956174859684130b141308a1b0a82151c06f858904aa082247fc7070df221a613089d087e709841f9470b8882296a2acc26111cd15161d4804302a1053e107814f06be11e44a88544889f113c4c24263867e1b9a0ebc43f1445053e0a7870b04c6262c10783fb0dea1c040eb80df0ab21f520a7c14f13161bb422183fb0df221062bf87d58b7626422d3c84108f5053e107899b058a053c1b487a284c7169c13146df864e23fa2d3c98b041e1b7c37086ef0e0a096c3ea8713058a169c2a046df8dbe268c4cc86f5058a21a44af49a38dce0b1448e88690dc91b7e37686df04b60ba419386f911ff243447f499984b60ba419389f88b4f037c2d3499188aa269a463c33f061d21a61fd845f142a231c434495584b61dc2463c043134626640a845a792aa0fec46383ab0086169a4c3c40113051516131835f130d098e4c58a4104c61c344c586ed13221be2131c98b04c61bdc52082f111d61c82131c98b1482098c107899b0a8a1bd2131c98b13be1bba0ebc3fb0b1e231c0eb81d904c515662ac89e29323113c4c849ff87f621a24fdc1e30d6127e64868a1a93ef06b411d43af87f60eba1a2c2c505ae0644525834492c30b144b0411780d6045a4f1c2f1068d274e0e1822e93a30bbc3b8499f933e080a4ddc70d06461be20d5c365063206aa4dac20f0b1d267e0eb81d90049266e16282709333111c23c81d7072a10f23a6c3650e99095e0be825693170d944c3c20f088e11e44da495786ca02bc19a831092a30fec2d8492781be0812472c431060a241243bc877091508961128926918f25541d4479185020f4220fc2170c5109c62d485570b3216241a4834501be107c20d83f9127e05f4138462988c2075410786288e9b0cdc0d54629840606d4314474388f200940eb874c858726fc112898680c3018416541ab815e0c42030c06106ba266403082c303560eb619b830f83ea23ba0d5c06108920d7434782f706ae037c3c88097075a1b5c31687130e3204a422081aa858701841ae82f706ae037c3c8809708920b0c3a189fb07fa0fec316869f145a0c3a3a1c06106ba0bdc1ab80df0f22025c39086d70c5a1c4c21f85af1446136c18c899f01f91a3e1fe899a875b0fec1d640978596) (ReplayFast.packedGroup 6 0x10f21e2c1bd0ffd0d3e16f852a828b030c3f1403789e600dc3d387f2806f1fec127828b06e60c643c6878b05821ee416f87ff140223e401b834f0fca0a241e281450eb100de09383eb07da00da1f5c7fd02ee052c14582b70fe2205c10f87930a0a15a41f583b10f5500de3d28175037e00dc27148d380fe013a296c52d04f5147e28f838689e7020c04384f28f571d143d548bb939e1fd245ac7290f49147e2408412810b021404084f38fc61e8c3d2402b810200aa05bc1b703761fa43f3813d016e057c279851f11f622b61f88a5f0fe9220e1e3828890630a2c1558283048e1fc205bc3b5106100461d8800d8fee06d43f4805b035e1fac0de87ff008e022416f84bb0966147c266840707e21fd43fd836f06820d443f089c903f60392005c125008e0774005852b11d2251400881628017002c00680b690f706ec06c87e683070b8c0c14867831a071a096c371025921763fa87450fe51d7e3af87fc90b30b7c3fb47498e920d444ba820f1251215e02d852a909305cc3fe483f85ba0b6c16f87f30fea1ffc2048744906306fc3ff48258e521f7a3e4c3b70ff9014604180508f73022417547b7831a14ca121c24504861fcc3f887b3856e15ba3d8c05b14211e8e06a87ec847f05c43fe40d987760b94044873d0f4a1fb406c80d50ff21f8c3d382950a76250411f827c802b0eec1728941128a09f400a8a1c8f131fe406c87ec8e7b02240b782990f45160e1a882ca8b0306dc3f4849b09e6147c20383f1038a1fd2297c3b502e2160402d852e8b03056409e852f836e1fa21f6c7e3023e087e0df87ee8007000c006893282ab014c3d24009852e1cf43d8800912e605ec3d287ed01aa1f8c0b887e703761fbc08f808905ba012c4a0852b00b61eca004c00902f605c43d287ed0fce03540dd87e3006f08b43f7400987660a5c04482dd00961e24004827d0a5e25042c0856307d60fb44ae826f0b5216ec2c1898d0a56087c48c400981120ecc14b82dd0096003c004827f0a5e25042c0852b07da087c49d4009801e022416e804b0f1200242958455043e24fa004c2410fe2005400480890f62071c0c583b3052e250c4a2856900a2057c1f587a50fce0e6c01b81550fca06343d9c1b50fd11ec614b850512821cf64e2823f847e091416487f48e771fb4065c0c701961e9414e87f88e53031c3f647278e7a20fa391c7230e4e088439d4723843a086c39147258e52087410d87248f571ea442e82d30fed1ea616a82cf0fe91e9e16e8373052a0baa3bfc01d05051a06046849889571b8c1f28646883f020c25541798efe0f94340416d927a14b4009827a82d705b444488a302d61f220b6c17902e605b43dc4179910205e43de404d809a107c3d481710f4d107e0b9817b10490136418804d0f550f561ea841e8f5f21643d987b68287050c0a947ad8f5e1eb43d8816f10ad1eb642481710f59218e14c828d0fa1214e15188d290a30d8c09889688efb10fc476419383261df2426c32d070d1e1e3c3878e909305cc0bd8852908f117c48848438436294a416c21b0b6d204e0bf8812905710cc21c83ca85b3018c16c481d853e286240bc7e5073a1fc2409c4031169203e110893e901303dc095480587fa16c23e0c90f06fd1ed6327870f029a1a623a8c9650ea119de1c5884a8a6b020c33b447f88fe23c21dec45b077911260de853487ff112410a896c821f111c08783ff12dd1dbe224847706ba121a3b6c35b06c603b2019c03300d5152e49a82ef0a9507f611081d303f91cf639e876d0edd1cf607d876e8e531cf411087288f470b94517479584ba0e7a3c3c7b513e11e1619789048f031e0407c80f5102d1e0640480fb10cd1df63fc884701ee21423bdc84301ee21323b7c81301ea20123b6c0f910c51dae0a6871a8ec31ad40a6868c809b05bc415402b805601323afc17b00a5025604a80b48eb70254071404d82ea0132013c027009d1d6601a815702a20ffc1d445b5810e16d23a2c24f051116fe23b87448afb15f42df454188821502395c31f0e55061e0c380e8896b011425a46598052023c07a807f01c61964027475185c2091413d47498132203a25fc029097d1d161af85b08e73039c21d820485eb023417a83168e6f0d944c9431585de0c52149c293119d1cd61338a048e5726742ce87058a8624d2032c3fb04ce27d2017c02f00c908261af82088dd701e43ca46bd86ba26e2343c46103e6279224cc047093114b6023852c8cef0a94016804e84df11042bf4041808209ba330c1b114b1196e2048410872710c421980a284cb0e4c13283a88cb313342514629843623b22d1c479041e0c922c7c43f1299161e456882d110515be01b80548a8b15144db404380860ea22a2c1b31305050e21c81430a89006600f80188acf023405a449785920d62236c2ef0df5114622886590cb511a6363817f0e41114610e82210cc1113e22185a88403086c246850f040110ae4e386d6883f1f2445d816f11450fce18f864a87ab0f5444981730f810fbe0ad890087ab05c40bd87bc87131aac11086bc868f0874314432586c6121a14dc3250e0108260738358822b03a408a813101d20d8c1c3411581d20cc42278209068e11e407483630856083c243811505361bda1a3c0e9067a10cc482411581d2039c0988114868b0cf4495427186720e1a104c441041e)) (q (ReplayFast.packedGroup 6 0x250413e827f048a0c4c3fa87df006e12ea004c01f0fe61ff400487eb080206bc1e7401f8ffa002c00f80470fd605c40bb87e70fca00d409f8025048e094c3ac40478f461f8c0d681af0fd206c43f3805b027a1ca43f780490fbe047c0ee87f702c613cc4a2834e803f007c3f3891f00e9007e3fd87a30fc6007c039811f02361fbc2c087e0803f1ff43d187e3003e1fac04280470f261fbc42c852e808f012400585050a0625144bf815f02721fd409b87e5049e00d4012401f835a1fa40d887ef003e0774412401f893613bc28d84eb0a62007c24d84eb09d204f410d88ad0309007e00584ed04461f840fc80f106820d443fa82e304860b1a007c2dd023a0a54189801f001e05b200fc295003d00de3f1811b0ff61f843a4836a803f0474189852c802b0a24008c247049e22ea006c16f010a250c029400b804200343f980370fc2002c17080a10ff5002e00f80110fce00343f980150fbe138c02387ff0776002c3f781b10fd621ec3fb4047803e00443f380150fbe022c0df81b90fde1fa409281dd12cd007e271800d0fe600543ef83130ff21fec00f811d0a3a1f8a00fc0110fce00343f9801f0fde06c40db81bf0fd61fa43ff805b027a0eec11f8158803f00543ef80110fce077400a87df0116028c24c4011803e00543ef81bb0fde0494008401f8ff606d43f481bd0ffe016c0d787eb010a00543ef804703761fbc09284bb099602cc29384df003e1f8c1168125025a0d9a059c0370fc200343f9834106a216443fa401f836a1fa402d81af0fd6021400a87df008e06ec3f781250976132c0de87ff0ff600dc3f0800d0fe6007c18987f906fa0dac1b387f50682164200fc1af0fd6021400a87df03761fbc09281b50fd2016c045801f02b9028e3fd80370fc2008402e80a18fea027e1a882cc806f027c3ff80370fce00543ef812100b200343f9808b09c61fdc16e849903ba087a04fc0370fce00343f980a1006e1f9c00a87df03621fbc0ee84e3013d028606c87ea813f003404f87f2806f00dc0428075835e1faa01bc0370142007c0a28074814300343f982e50789027e1728075802a1f7c02c81210116126201bc015001a037c0de839310560f2c21b80a2801b00343d281fb076200dc00a87df004201d43f381dd0fde027c03881b703621fa43f5813d02de057c49c84a10961027e03a87e7002a1f7c01b81dd0fde07ec1d8809f001a1e940d881b70fd61fa4042816f0f6101d600687a5013e00dc00a87df008e06bc0da87fd0fd61fa40dd808502f61fbc092807513aa086428381c8801b07ec1d88037002a1f7c3d187e3023a028400687ee814300543ef87a30fc6047404f87f70ffa13cc0df81b103761ffc3f5852f0fcd027e050809f0fdd028603981fb076200dc00a87df001b077400687e6813f06fc091403780420a04145809f11ee129c01b87a501961fac042875e806f027c264853f0f460adc15c87e30fee1fc43fc87a9006e032c3f5409f802a1f7c010878d0f1606043f780b300e6047409080cb0fc61f843f587a3013e02843d281bb0fce05bc14483c1016e1ffa059c0150fbe022c0594181802a1f7c04581250165032e00a87df011606cc0d781b1035a1ffc3f387ef0fd21ff41da886d125e131c4b8407580ea1fac0658167835e1f9a065c0150fbe077409e80750fd6049402d80470042032c27b852b030a1014072c1b30ffd01d600a87df024a016c023802101ca1fd403a87e703ba032c29582db0fed01d63c5878d00ea1f8404f80a1078607ea072c0750fc207143fd40cb928a16844364075802a1f7c092808b00ea03941a083c9011600543ef812500ea03941a080cb0fce011c01082890762060c20487fe819700543ef8125008e032c4ea85630042220c3ff81fb076223e43fa83f1080d0576474814583b6059a065c02111061ffc17183c880eb00543ef812500b6011c262807501961f9c0108289078e048e42c87fe8197134c28c84f9099e251409e81dd030205740e1895a802b00840918569002a1ffc0d987eb037a1f9c0a281bf0fde02143f680c70f4a032c0618053094a1f8a0a2c16f1169048e00a87ff037a1f9c0dc87e9027a06cc3f58085037e1fbc04c87e1013a026c3c6878b07620f043f987fd02e2205c278815e802b00543f581ad035e1fa43f381e509d6048c1d888490935048e0f280150fd606bc3f3804901321f84091805907d612cc39487ed0f4a01fc0a241fb80420a220f2c0990fc200543f581b10fde06b43f481fb035e1f9c09e81230116008427484cd030a03941f887aa802b027404d80210f1a1e2c00a87e703ca1fcc1e1828883cb00543f380850e521e9417284b90fda02643f0812300b2007c0f281670762032c24a44b982f61ff200ac23f0029036606c87f68963014c1458280802b21640248085024602643f080590972141c497873d0fde00543d287a30f261f8a00ac123009202643f080590a56008425887f30e760052258c28905020ec414584b08e7b06dc3f4813d143a02dc3f9412381321f84039811b02461f8c3f781bf0f4606c40dd87ff0f4a1fac3f3816f016e1fcc39e87f6816f02dc3fe485d8fea0ec43a24849909222d240bc123011600840fd87b101ca0b843d5c341059a1fd22b4c2890fe5138e27987f687db0ed43fe43eb85ca0b8c42e43c991f21fd21e1c3c30792) (ReplayFast.packedGroup 6 0x8c411781270382147a10fc4810819001e09980068433275c0c442098882212a0fdc16301d107e61ef875483d709d408a41e5867a253a0eec3e507ae19c20edc20f0e7208220e9c75304c21d5a01bc03706961dd207dc2ef060101ae13a806a809b1ebc07d804c839f0d84426413d827a1f6c14988d4827b283409e87d68393074c359413f81ae15bc18840f9885e10c4199890281ef0e5409f83aa8143028407c80f7109d028600180f5103501f6050825b0de101ee03d8833011220ba03dc07b00fa22e20ccc18d103d063e1488852830b234446b828d11b1060e056830c83030b7c175417b83e611844f64177836a06dc0f5417382e618641eb861682e70f6c1f2863882e31dac333416f886610e41e6416d890623c20b3c4410b3d02ee10e821b0d51026e04d80ba8163088448940ad815a02c40124139823604e20acc11b0cb1003e043800e82ab021c3d3413d852e218a03bc33502790156213805480a307cc028402780ee009a0a2c3310aed05061f183dc827301e4404409582420252096c7c5118501562178439086a0152072c34b1269002e072872100161c4c09c870101ca055439040e580161c4c09682e90dce0cfc0ac86f50886241422580e4825b05140a0800b0e2604b436b8905089611845278a02828b098c0a081590dea096c0a2877082b3123c3168159066e24120b1c3fd07fd039609686d708c203920aec50903c1056609686d700161c4c230815882831c0418c800b0e260c6c37a83210dce04b436b846f122e10c435c8737029e18b2096c70102821b9c0b1872102ce1ae422b812d0802002c389815d0912170417f83ad0de905060b1814082cf11c43908163889a10fc09684010b3504b609689830e3105064638720825b0504390870104de04b20a0c61b0e3a231c0a086e682c3117c52481bd10f9057e16085a5057d04b62ce812d0fa90576005871306460c8439088c70dcd05660a786b882ab10fc507414f82521e1a09ec0b104d20c32072ca4f127d033e1c583bc8017002c390813d0dce0a6c0eb400b80161bd419e892b0e3a1a1c35c813d0dce050438c87010caa0fec18e815b07c21124455400b80160cf41b0838101ca1e140678a16828b0bbc380414188820f641c588f30f2904f609e81410e4104f60058a3f0279050600588f109020fec50f812d06fe1c6437a859d063209842a18198827b002c0cf833908ea104c230838503821ae411b898f0dad04b60968713133a04e61918700825b120400589a906fd002e00588f082470f840ad88a8801712041fd83fd0e321a7c091870100161c8413886e7070e0cbc37a8a450a8e15c40a7865480171c041fe869f07f61c64095800b0dce0cb437a82610e55002e18c870108aa0974514800a825712041c34123824e0fec38c844107fa1a7c241870108aa0dbc09a86d70b5e24fc26d8217149e086c36281d5040a037c073862d01ff018c07f411380c623840ce40e5865e23ba06cc38b006d032e2bd83bc816f086c4a440b3823a04aa02fc05f031e161a051c25105010286371808b84c21b6a042c66d010a096c337408584c219b203ac3fb028101ce2da84e10b55015612882848017002c1f1846680a30cfc2308472808f0ff40e7403784c20e7a016c2150225007e1fe8412802b099c1868437140900461f2867c801b08744e9400b87c60e92004c439085e07aa003c2130475000e00387f300121e94008801f0fce05bc001800b0fbe04943f781b70fd2021400684a1095224e4283849b038e1edc1d8818b0fca2484144400b8fee001c3f98011003e1f9c00487a502de002c05d81db001a128449c816107620052006c7f7000e1fcc00487a50022007c3f3816f010a011c02987f1051616ca001c7f7006e001c3f98011003e1f9c00487a502de021400687f1005a0a9425a800300ba2172006c0510fd200dc00387f30022007c3f380090f4a05bc0428045048e0034295805d0fea06e43ff80550762000c145859480ab007c3f383ed0bc5003600387f3001a0a02028c7f7006e001c3f98011003e1f9c00487a502de0214022805b0f6214ac1d88943008e1fc41238283001b00243d28011003e1f9c145800c808f00b41528050806f20fc3fb40078fee004400f87e700121e940b7808505320b743e48006803f06f42dc80118fd61ff40b38011076a0392008c0090f4a00440b98166802306cc00487a5002206bc3f383cf035a1fa4271849b1272128402980090f4a0aac15987f112fa1fe2008c16703661ffc00487a5035a1fa4271849b1272128400f87f305ca004200fc0090f4a20c4004815480230a7c0034009806e00243ff801103661faa008c7e70ffa05c400887f3076e00243ff87a30fc606e40df87e90fde007c24d403780120f12008c0090ffe06cc3f587fd0f461f8c0de81b9037e1f9c3f487ef02e204f400883b102be007e4a285050f2500463d187e300121ffc0df87ef023e06e43f4805b03661fac3fe81bd0fce05c402480850fee1e4c281852705b61d143fa40098ffa002c00483b507661f9c3f987f7003e1f9401a813f0022009200fc7fd00120ec41d987f30fee0b7c27983b50fce06d43f487a30fc6007c14582b90ff20dcc175853d0a0e06bc3f5817710cd007e3bf805480131fdc3c480090bc6007c3f987fd052e13cc172804b0f461f8c3d3853b0a7e)))) (q (q (ReplayFast.packedGroup 6 0x99a01dc7bd1286009c029882707aa00ec0b5409f926e225c128889c812b009c25384e5012a0c4c450885f017a21e41b9813910de0b4404f889a812b009c25385550942130414b832b11360dcc43c88a1017a027c04a885e85370db44504299926e094214bc29d052d025604a886e852f1d440134293819a21e2148c0c510bd0a3e16f81b311490a261688249113500fe08f811d112a00fc42f4285862609d605f885e84e32274168889b05aa0be444b426782720b444378a0b1135098e16a889c84ab0b444134253817a217a128c2d5104d093e167889a84870c7448541978436065a093c07f0b5900160028126847f05b41bf423b8052107a11cc5930bc908162208204846f195c3b586a084630bcc4b5422f924206f61c8845f0f2206f41408a48845b0cdc495422580960174170852a83f307e432341978386065a09ec35f0279088e0e181128143028443580a1101a211210fc32104a9015602a89230751081622186f083f70b1444741f9829a1a420fbc64d029a1a5a0f5c25f03d5078e11c81e283db08dc2f241eb864e114c13c854a83cf0ba436f40ed8e16002a040c08901021f1a011c023148d008601080ec83cb056c38b41e384c20c0a0f0c06313e5033e1ed80ce81370d7404d40f981f211ba0ebc455101d04fe066813e83a708944df4183866a060a0e7c0d5070d065e0cb84fd13a505a60b481e0835305340a0418f85de0c6c2ac418588aa114c3bc414b8296074a0c0c44109cd000e3c0877b000505e6220867682bb115c245815d0b7904060c0810102f2233c14a88ca830306140c788cd052e23220bcc2a1051e23520a5c25d04b61da207fc47701fd050622083a0827b0db41ab400592460012093c13d024e0acc15382ad0f99013602687ac827b049c09e82a905421f6a09ec7d1055e233a093c127027a0a8c15287dc827b1f6415588d8825b04b43de412f825e0ed41db88c4825f22641d988a4825b226414c889c824f234446682b10f9d04660e7813c820704b408188190f8d040e45f828d0f85026e17b809b04920d62008c0110b1d02be1c784030779026e17b849680ef11e40fd40658112060202fc36303c900fe0f3809a802b070402f40118462151400a812710a20054032801101d200fc49d4011824e00440578014807f002439183d70e49004600a812710a2004200ac54500ee019400a81270012119421f81f70206075c18c80a3007e08740d4822280ef049c00a816d03b9005603b8065024e075c18c801502f1040e0f683d707ca19aa01fc1f90205005639a8267002a0e5401f83ae80ef075c0a08065824e01dc428812703c601dc032811901d2052c49d4119824e078c03b80af84260d944ab80af025e25bc08c41e380ee049c428801107f608b4205414b801211441f2872280ef049c03b8065142a27fc12c814b03c61a4c395869483c70fec0f186230e5618820f1c43f08260704089407780ee078c1f2869a83c701dc31d410380121a8c1f2863c80ef1194004807703ee049c0f18319014607e4081822f038608743be41038ca2002403b846503ee049c0f183190146054c21f800b0c2a16bc03184db0a6e207c1ce82d7058a19341f9864906ba26b40f5810312d107e60a980090c860f943b0863100c6207a0f5c64f0646192a0f1c9cd0012190c1f286b482a313fc0cd41278a8a0542081c127014a040a0b9c1730b5105460a884aa839f20743cb87cb05461f4a0a8c545039d03de07b8150839f0f8c1f4865082e7237c3c740b9888e0e9c05c4165839626da0a0c17302820c8c0b2417386520c7c3b983df0cf905963b283df0ce905063ae83df0ce502e6182843c8013151400440ad88f207aa051c06f00660b02004c009028202e40f680ad02ca028c21f847f02e6049c0e783df03ae1de418f876706c21a3c2d386a6839f002405c843f0d12095c345417392d205b624088f081ff0d6c24340b982820f5c00483e50cd6028c056816503aa119421f8851067605b40b9847f0afe11ec290859d09ba26741118217040a037c05c831f0cf20d840e7868f024e03fc3204165815a0024051833b03f210040a0844d02ca087c1ef874f03c61d0210fc009015a028c19d814103f210040b2844d0cc619a40f1c21b091605be2e1852504450596226843f07ae0f94332882d0cd502b6004816f015a00240f1816482df00240b741f980120504205841107fa06b40e0843f036207e410f83df0e9e18a43a0421f8cc619a4344868b0c7e086c40941f9887e0f5c1f286650c5219aa0f6c74f07be19a20eec13512d105e60b7816503c602b20b7c41903c602e2056c0ad0d090506116814082cb19fc1ef87788283073420840b988ca0f5c0bc40ad87be1e0a051c14103ba05040fc866e802300440eb4077839a196a004c0a3001201dc0568401089a085c21f85b6815b0cd4231816503620f3410f80ac80ef1024051800902ca118c1e6816f086e07b403b80b9070508c60e5801e801305942048009018706c42084009814608c42048463079a05bc004836d03da030c4878968846f1c142dd42318146113421282310023004411b83e50ec508de33983230ce900461fb831f06520042118c33b08121f02117c64507ca1b4a051c0a3045b100421f849f12f102b61cc8437072e02b418540a388c605941e7816f079a10d421380a28447) (q (ReplayFast.packedGroup 6 0x6436181c90d66002c02587110d3205fc00887150df60bbc22e80130e1e0e342c6851103f900660258711008a1c3c50a825900221c541fd8391006627fc23c892b0632117c2228019028624843a180b905da1dc4377404581d2012c38886990c4e018c1cd80110e2a117c32784f502a6011412e83e7104601bc446404b8762002c34c864f009e1b841f0805307f6012c361817f00aa099414186fb04f222dc03a818880ab002c1c786ef0886100c40a404b87f6193c37083e101d2012a029c64f009e1b841f0800b0e1e1ed4385404f8c9e002c027870f0f6a0f6c385404f80221c5400580f90dde110c12b404b8dc21a64313806307621bec02a82791072019c0378118808b2444370404388c211ba020c449024500fe12381bc807b0e340c0403b819e15ac1e94039880602bc2be85148067010c1d5402d8806002a014c17f032d009e2428203040e07643b6402588aa0bbc18d844306ee03ec2cb85af0b3624fc08f80870a9e0b7c34083168027117c4ff8013045d005e0e1821d10ed004e48283fb13fe28541c8826b056a03dc1e84001806621e401388970002009444e802d11360b44413897b0f3a091c01e80170f7a0a2c00988550052020c02784a3126203cc509886f011e02ac17d803a804b2274016889b13d216cc000401780021ecc020400180022274016889b059e025444b4001806621e400080c5002e09c4413889d007a00e444b40179142005c3de803310f204c444c889f053a00fc000809d00262154014803310f200b444d8899048a012c02e8271104e041c437889d011e020c01c804f112e12841258491026e009201fc03310f20da4138813d020e209a01dc10f04e5005e01988790182000642f889d00262154046802d11362264122804b006621e402e82d1059e209c44b803d12de284c43781210076020c04487bd1126035c0d081a5113e22444408313000204ec00b403b82422264016889b0076130c112403b8242004c42a802d11362264170804b006621e402e85670626227c06b87bd025a00a402780bd094100e6016824e806700b444d803305b62272019c033007200fc01d889c807f00fc44a811f005a226c02e801310aa014c3de8045005201fc26888d280a7009c44b803f112a00e444f87b31132012c44e811f005a226c02e808706e616b4079897a807f00e444f801310aa22741b9803f04761ef201fc039113e22740df88a500760dcc01f8899005a226c12288a3138a250429d8154807f06fc452802d113601a40d8889300ca14f41678563112e101c12382b711f900ee44f828b05420a5444b85b3113100e601c803b007e09c4029812c80d300b40df81b713dd014e51a8826807f004c42a80530f7a00a403f804f094200b444d803911320b84025805d007e217c08e8526807f01041388827007a00ec36e8039113200b444d82e1048a004c42a80530f7a00a403f804f094214a413e845900960c6402e879b0f321e74034811b007e047c43788950132270c0df81e9114a09341dc8025026e1244048809308460bd2034c02d11360b84025805d0a4d014e020856f00770104145802d113600e444c824505c2012c0098855057622743de88a3010e00a4027803b094214a413e812f037e225408f885703722242020c897004f00b40134039805a226c4be89ea805b00b4019c271104d00b6450889d008221e401c801310aa014c016889911f216540e28341057221bc0ac87bc805b22840208039002601a43de8953006601c41bd8583005901c603487bd0066254c450804100260dac016806b86be0b2a034c89d00a62284020887900262154034837106d602a44374069913a0b7402588a1008221e4009885500d2160c437406980b2046c07a812680a70be444b828b051a165444c404180722274020805311321d14062885f05f2225c3de8535128622743de8083008a01a444a81250cb60a3c0d68857112101a60df80c280a700e414882dd00720be444b80410f7a14d44a18083008a22841be836b10de0164090852a8083035c01cca3305f2225c0098855007221bc0478271104e227c03480f30b5612f425b804110f20b2c1a080e300e2048425f885f01821ef2020c01310aa227c01c886f011e046c039889c8073160c4504027849e2272009c039013e227403c889900a6227c01c82dd052a010429d8539128624dc41380270f7a02fc066885f10f20c4c08e8012808301e403580b300a602d415f8040816b01e444c8053113e03340aa8878816700e4059406b807201ac059c249113602564bd825480d70bec44c80b30f7a014c44f829500d6025441340b385f62264029889f052a0b7414d8371050a0cac2a88553114614a429d87b904fe224c0d9812e80f32274035882705a202d2035c039126d014e035889d00a6225c1838053112e00e44bd80410512209a035c33b0535014e14c80398f3a1e6c14d8053104e00e4035405385360dc4131889700f21ef40598879113a041402988a0820b0d8c1c3897d025902ce03c8263112e03cc082886f04a61ef444e80b3114502f6090852681670484158802705a2128444d84b70eb60d0427d40798526227414d8263112e01e4069889f01e60dc43d98899052a0b7413a811d01660c4c00984de80f301e40988878816b297c44d40138a52130413d80130169014e01384a709ca) (ReplayFast.packedGroup 6 0x28b400580bf0686251c01440cd8aba157c22a82c50b12170424689c107f10046008871a818b00440b84033802200ca061c01108d103060088776817f004438140bd80221b6205cc0110d8d02de00886ba816b004437b40b380221a92058c0110e7d02be0088632815b004434140ab80221a82054c0110c5d027e0088656813b004431b4099802219ea04ac0110c69024e008854504c21c6a048c2f70051023e1aa802881170ce41874089863a013a043c2e9009d020e12d804e80ff097402740798f7606343df407780221d1a038c47f01fd01ae23f85a280cf11fc19240298052019a02fc103009d00a602f807900d61ac4343864d00e2002c03b869703ee03a401486c080ef01dc360826f0b7602dc37c407787fa004c03880770dda1be41d183f480f3193403c8039001501e6384806b068a002c035892b08be08ac0048911066e013c37c86ed07ce063a01cc3db007101c62a2870700e2019c00884410e1a1a1c0b986b080eb097c027407388fe1a3a038c0710d62019c009814f0c4901c603585450e0e004c230817b0e9a244437687090df207ac027406780ce1b3a037c12914ca0ab41bc406780ce01ae008870c80cf0c3c19e88c7009e0eb40fa80130df21bb42a289cb0e0e07ac384405f8a8a1c1a020c441008223b410488f5093a10840b4405d802208da02dc011029501660a68222809f15143718441009e210436e4053888224b2027c545009e1b941fe86910dc60144323404f80b224ac22285450dc60ff402d831900a6013c36486910c3e0104031850113e6191a02dc48300b211f42408805009e1b24348800b0c8e016c371814d00521afa02dc4810906016423e8950809f013c323805d0dca120c240847d00b20f6c02d405d8c360162027c0590a8a1b8c240847d009e07e40a981f51111016e4a886e280b30044374403787b600da00ac587002a06644174057863607b2012c0110e3d0036006802480ab00342484053815a03a2022c25d011500562c3801503222212019c62f00c61a82006c01100a600cc2e885cf001a053402a400d8386015c02d819509fe148c02f800d0ba500ce02280130066016402e805b00ce162c2af860f0a8a0524019805d00b628f430640678bce00cc033860f0a8a016402e805b131a28c430685e31302117c3c2860480cf179c02e805b0abe15140338a31068a178a033c0730c25011602285c50066016402e8053131213542ab83490bbd017e48b85e68083110423d403380160104019805f00b2016c2ea89ab0bad017e2898589131a01562a285e08083014c10685e7008a010402f85cd100a0ff41ad86111312135c02a405f841a017c2f38045008220141ad801280bf011410685e70082017402d805f0b9220141fe891d00ce178c18d87d50a8616141fa8259142a172a02fc05d00b6262426c84dd0b1201aa029c0330bad01162f3803300be011407485d700de014c2ea81f300ba016c45781b7043622f2037c05300b2017402b8925045201bc03885e9043a21d441a87a10212042c02e805b140e17d451b85f680e3014c037822900ba086c3d0805900b626ac28b847a80df01642f685eb03fe143c058405386da016c029806f0bda01c411485e9043a22ca038c1f3116101be02d805900de115410085d680df17e402d80591356144c2c485170c12017402d806b87f2105423d405380a6011422280570a1606d40dc806b06a6086422f87450bc601bc022806b06be142c0d181090b61014e0228053144a0622029c05900b621ca022c07100ae0174022807510750116022805300d601d4038805900ae204203ac05306d101160298369008a017402b8071107501ce22085ae80e301c403983fd00b2017402d804510e206842094073842a0ff42df8071085a058c03a807300f2113c30140798bae016402e83490abe17042b0851700b626ac3c785f10bd2266423089110bdd01d602c805d00b617f430586c30dde105c4d5407380b2016c28680730bf626ac2f940738aae016402e834880e3042c49289b280df20a441e83bb106d01ae4fe80f080d304341c340338066179c032c33d061d0106077842c806700cc00985e700ca0c3c19b8603067e17fc020860680cb0c3c19b833f03ea01942ad854d0bba17642ed82431396178a032c05900ba260446d86008067179c00980650065019e1af835d0b8d0196105846b0ede0c3c2ed833f0bba01042ec40338baa00cc02e805b14ae002a019c47100ba002c2e98221118e0d3401985e280ab1f54304405386be11dc4d94021933e0084103405187160f6c0d4404f84222012025c26f0a4208ca022c47900d626ca00bc457002d010612d81e6807f100c4c84033942a00fc0b040138012011c009400980820024388892b063200cc37080450dde11b44aa4045801208b4388403380121c444238040801300cc02280090e2a193c1f080510dc1011601980450e2a1b44359821d08b61e3c2dd85bd0a8614242bd864f07c20f6c0ad83ef0dc21c3c0ef842101f2244437d86ef085e281412c893500160c4c20183be808b0f7c32740338066010600887148067245c01986e10df609e4359801307fa0ec414380410c9d00ce36880510c9e1acc00cc0390015004e008871500961c4401980190882004c387403380221d3438a401980961c4400887151256006419b86ee8033))) (q (q (ReplayFast.packedGroup 6 0x1b432e800d0cbd01b6071800b0d5e063c3564069805e102c095806902bd0006068800080d3035400040078636243449a4001800e01a40178013010e000201ec09d007901ae0b6830a8023004403b4003891e000a034c9bd0005019e178800280cb067c00140639222000a030c3390005017e482800280bb1184001405b88be000a02cc3330005013e00886ca809b00443a5404b80221b52024c0110c89011e00886d2808700443554035908e000a018c1e50d6900be19f800280570c6c357402380221b32010c01101760e2200ac0210c55000600181f10a8a000c01580010092005400383371362008c0a988c10502062c461805f048203240698a3501ae00d4430885b106621fc0ab808d00621bac09b804e8057000c00a89cb0006245c24940158a8a000c4438007067a00543da800706321e7c2cb4015910e001c0c581cb117200ac419807b034e00543e380d301ae216c43f802f095e06d42838533000100560ba80148057062c51a87c7005612a428381750102071a00ac003000e0cdc00a403f866e000a019c33d0005008601080290066151401f864b0dfe1bf41ed8024807f151400980c10016021c07a83750806159413787168067000c014802106c20cbc1c3813f000900a611680028043000c021800300220ccc0b6846f08620c2412c8029125603e4369864500221b54355842b004100a6014800301f21abc35a84410066004c09489910802012a019c00301f21ad4220857f0b7606ac35b8429001500a60018333029e004c013c21d02de1e3a00ec3450005006e48b8002802b09b404288c08023000c463854500060054008826d00ca004c0fa808711810056008804500f900461d68002801f0c6c37f40099256000a003c8ef0007151405f80090036001c0014009801202ac0088441009a000e00180bc800f004422080ee8007000c0a28003008e151402e8153000e002c007836d03f60072007c36d012d001e0038545145a00ca003c545008e0174003800f007e118c00a81c103a6002c516811311c605fc0574015801e1514001804702a6001c014803f08c60cd40f780a3002a0b0c0134033817e02e40eb80b6800f011c2a2805d0022002c1c68007145a00fc06189a50b3200cc169815080531514008809f01c601fc014403f808e02aa012c07f02f1003e2a2800e803b0244033400f804a0044516800b001e011c037400f804a0f6c01f80ac8007000c52085af0afe02d42a485bb017e004c1fa85e5130e0042001c00b016a151407b800f000602fc17781e30021003e05e800f1482016405c821b0012151400e4059801202ac2a2801100360136054859909fe03ca007c0bd00b2003c0268a4101e10136107804c80b3024c00480990a8a004452080b30d96016404a404d88f2281c00d403d80c201ca019c03d001500a600881670015009e0bb814703110076055893f083a0314005400f80e20d9452085a90aae003c4b0800a801f0d945208481001e01c405886cb043624fc20d88eb0015006e00383630022002410781150632006c04d8027087600a4164801d022e01a44d74027813626d200dc0bf00160b14008838d0882083c00d88db03a20332007c06b000f00240744003828a00cc04580b50066000c09a81dd0416089c4fb80268007001c023806d0066110c023808b0156016c19d813500f207bc05b800f0172018c052804d0006036a007c08b0172037c4ee4003867602940c982fd0006073c15b8061101602840708801001e200a026c0330116011c19d809f00b601e4052808b000e04d407580c703de02dc05c8221100e08d40dd804c80f304d400380a501ba01b4075872680b7001c019808b015101560418770809f01542564033828a001c032809f06e21514023801100ba02ac0a980e3011e09b402d888b074a15cc2ba85370a0202a405a8033014e0b640ce88210336013c20f8a3502fa01e2047c3190a8a0194023814500ba004402d83a5016a039405f4007842604cc0e6823d000e06fc483406780ce023a062c011071a28b40c089d9018903de004805c81eb030411c40f383c2027a027c2e7009d039e1f0804e81c70f9c02740c18642013a04ec34106dd00a61ac80288137039c014407186be00a2033c35d005101861ad8028803711541184009801202e40238545145a02f410d8a53017d00260058165002228b41c685990b12006c0be800910ca00a2004c04700120594008800b003605f42a08401015202f41fe820d00e2004c094804a8037011c516857f0b7602f400d820d040607543c780b68013011c05e83fd0036083423c8067001202d403081db0052026c103820301be07541a380b68137083423c83fd00ce061a030c01b041a11e41fe806700c20dac0c3820680ef110c39986a70e9e0874496406f80220e2c02e814080770af4080804e800b0014027402187b600ea00dc3fd0cc1002611580090a8a28b4005801101c608ac2cc8571071a006c027821f00dd006e0058545145a004407185990b1211ec26e838d066a01dc014802111d6006c00e826905da060a03bc9ad0d7a029404d80df01fa02a2037c0770182027403787948043002c2d7855f041a00a407980f500ee0274432811102fa085c01040f58052251c00540f393c20302078c0ef017d038e2a28a2d008e02fc07180bd01df210c05c40e38a8a) (ReplayFast.packedGroup 4 0x5742de84210195001e00d80010736000c004800701c60054005821d0a2a115c2de857b019e1bcc03a80408017009435b4007802a0e6c005801b0006002400680070021003600480510d2a1a34006861c801700241fe800b00ce104c03080650816070411f844b080200f401088768017018c225801b0026002c1cd8003002a1104004838d001e007410e85b6803b000400a86b70d5a00dc357400f80020024007803900561ab2007c001001e1bca00ac05b00c60004071800b008a059a004c545008e0074025800100b6002403183190029007600080470092013c01683db0036010c06785790ada0362006c57d019d001e35b821d00950016177808900a900060148007000a00fc000806a800b003401f8004801b01640af4007886200fc02f4003801a000c02d800900c60c6401f8205000e05cc00ac023009e01d4177800b0092038c473400780060074004803f040a016c031800d02e60134011804f010e020c0034003805a1c5c200802d001a000c2208401002a103c4cb4015805a012a008c0530d39000e1fe80030ca61c5c07180ed029a1a72001c3fd00d21bfc00182050ca600540088766802b16bc2a486f307ea004a001c00300290036016806d0e6600743988009007e1cbc006872c80db00b435b805b00120074031803f0026)) (q (ReplayFast.packedGroup 3 0x22443440058006002401a8653005a00140308067004e190a002c0010006192c22a864900260c6c0074003800e000c0028545006a1c5a002c001000e151437880050df9000e00580130066002c00983b1001a001c00480110a8a019c00186b50062007c034821d035e06fc453401181ce001c00485450032006c35a400b8a8a004407380090762001c016801b0d6a00c410e800a802300041d8800d000e151437886fd030a00b4007c5e500ae16f412c854d005e0c5413b803a8007001c004805f0a8a017434d86b50006005a006c0010632001c004805f0a8a017437886fd0d6a000c18d821d0a2a05bc009400b8a2a) (ReplayFast.packedGroup 0 0x8545000a000c32486510c96)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15463 : (runProg 6 (evenMask 217) (s15463,get4 s15463 0) p15463).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.H3 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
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
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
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
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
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
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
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
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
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
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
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
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6661 := (m.poolC false [36, 46] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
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
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  intro h26 h28 h30 h38 h46 h47 h54 h63 h64 h76 h84 h87 h90 h102 h104 h107 h116 h117 h120 h127 h128
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u87 (R u71 Z321 71) 87)
  have u69 := (R u87 (R u71 Z325 71) 87)
  have u67 := (R u87 (R u71 Z328 71) 87)
  have u79 := (R u87 (R u71 Z330 71) 87)
  have u103 := (R u87 (R u71 Z332 71) 87)
  have u12 := (R u76 Z546 76)
  have u23 := (R u87 Z1129 87)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s15463 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z6901,(R u1 Z3 1),(R u1 Z3 1)⟩,(R (R Z1471 u30 30) u61 61),Z2825,(R Z4555 u107 107)⟩,⟨⟨(R u7 Z340 7),(R Z7491 u28 28),(R u7 Z340 7),(R u7 Z340 7)⟩,(R (R (R Z1813 u67 67) u103 103) u107 107),(R u126 Z3207 126),(R (R Z5160 u84 84) u107 107)⟩,⟨(R (R Z677 u30 30) u46 46),(R Z2159 u46 46),Z3534,(R (R (R (R Z5386 u26 26) u90 90) u107 107) u117 117)⟩,⟨(R Z1044 u23 23),(R Z2503 u128 128),Z3799,Z5826⟩⟩,⟨⟨⟨(R u65 Z32 65),Z6951,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u63 Z1566 63),(R u57 Z2946 57),(R (R Z4942 u26 26) u90 90)⟩,⟨⟨(R u65 Z431 65),(R (R Z7594 u28 28) u47 47),(R u65 Z431 65),(R u65 Z431 65)⟩,Z1829,Z3351,(R (R Z5206 u26 26) u90 90)⟩,⟨(R u7 Z716 7),Z2247,Z3615,(R (R (R Z5413 u26 26) u90 90) u117 117)⟩,⟨Z1105,(R Z2582 u54 54),Z3861,Z6577⟩⟩,⟨⟨⟨(R u65 Z70 65),Z7059,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u1 Z1663 1),(R u62 (R u57 Z2970 57) 62),(R Z5068 u84 84)⟩,⟨⟨(R u76 Z577 76),(R (R Z7743 u28 28) u104 104),(R u76 Z577 76),(R u76 Z577 76)⟩,(R (R Z1870 u104 104) u116 116),Z3422,(R (R Z5332 u26 26) u90 90)⟩,⟨(R u65 Z843 65),Z2295,Z3707,Z5572⟩,⟨Z1182,Z2651,Z3885,(R Z6829 u28 28)⟩⟩,⟨⟨⟨(R u38 Z265 38),(R (R Z7252 u28 28) u104 104),(R u38 Z265 38),(R u38 Z265 38)⟩,(R u38 Z1729 38),(R u121 Z3048 121),(R Z5102 u84 84)⟩,⟨Z609,(R u7 Z1990 7),Z3470,(R (R Z5356 u26 26) u90 90)⟩,⟨(R Z942 u23 23),(R u126 Z2386 126),Z3741,(R Z5764 u117 117)⟩,⟨(R Z1363 u28 28),Z2676,(R (R Z4291 u26 26) u90 90),Z6885⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z6924,(R u1 Z7 1),(R u1 Z7 1)⟩,Z1498,(R u120 (R u87 Z2858 87) 120),(R (R Z4607 u107 107) u117 117)⟩,⟨⟨(R u7 Z344 7),(R (R Z7529 u28 28) u116 116),(R u7 Z344 7),(R u7 Z344 7)⟩,(R (R (R Z1817 u67 67) u103 103) u107 107),(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64),(R Z5178 u84 84)⟩,⟨Z686,Z2183,Z3575,(R (R Z5392 u26 26) u90 90)⟩,⟨(R (R Z1074 u69 69) u117 117),Z2507,Z3806,Z6029⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z6968 u47 47),(R u1 Z37 1),(R u1 Z37 1)⟩,(R (R Z1602 u79 79) u127 127),(R u121 Z2952 121),(R (R Z4946 u26 26) u90 90)⟩,⟨⟨(R (R Z461 u12 12) u26 26),(R Z7616 u116 116),(R (R Z461 u12 12) u26 26),(R (R Z461 u12 12) u26 26)⟩,Z1833,Z3357,(R (R Z5313 u26 26) u90 90)⟩,⟨Z774,Z2254,Z3642,Z5438⟩,⟨Z1125,(R Z2607 u116 116),Z3873,Z6720⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z7072 u28 28),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u65 Z1692 65),(R u126 (R u121 Z2997 121) 126),(R (R (R Z5078 u26 26) u84 84) u90 90)⟩,⟨⟨(R u76 Z581 76),Z7799,(R u76 Z581 76),(R u76 Z581 76)⟩,(R (R (R (R Z1920 u69 69) u102 102) u103 103) u117 117),Z3430,(R (R Z5340 u26 26) u90 90)⟩,⟨(R u65 Z856 65),(R (R (R Z2319 u46 46) u47 47) u61 61),Z3713,Z5626⟩,⟨(R (R Z1207 u23 23) u56 56),Z2659,(R Z4087 u107 107),(R (R Z6846 u28 28) u116 116)⟩⟩,⟨⟨⟨(R (R (R Z295 u69 69) u72 72) u102 102),Z7300,(R (R (R Z295 u69 69) u72 72) u102 102),(R (R (R Z295 u69 69) u72 72) u102 102)⟩,Z1753,(R (R Z3093 u28 28) u64 64),(R Z5121 u84 84)⟩,⟨Z644,(R u38 Z2041 38),Z3498,(R (R Z5361 u26 26) u90 90)⟩,⟨Z971,(R (R (R Z2450 u79 79) u107 107) u127 127),Z3763,Z5777⟩,⟨Z1386,Z2686,Z4315,Z6889⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z6929 u47 47),(R u1 Z15 1),(R u1 Z15 1)⟩,(R u126 Z1541 126),(R (R u120 (R (R Z2929 u104 104) u116 116) 120) u128 128),(R Z4659 u117 117)⟩,⟨⟨(R u1 Z395 1),(R Z7568 u28 28),(R u1 Z395 1),(R u1 Z395 1)⟩,Z1821,Z3317,(R (R Z5196 u26 26) u90 90)⟩,⟨Z693,Z2188,Z3593,(R (R Z5398 u26 26) u90 90)⟩,⟨Z1082,(R u121 Z2535 121),Z3825,Z6248⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z6990 u116 116),(R u1 Z44 1),(R u1 Z44 1)⟩,(R (R (R Z1629 u28 28) u30 30) u64 64),(R u121 Z2956 121),Z4960⟩,⟨⟨(R u76 Z481 76),(R (R Z7649 u28 28) u47 47),(R u76 Z481 76),(R u76 Z481 76)⟩,Z1837,Z3382,(R (R Z5319 u26 26) u90 90)⟩,⟨(R u76 Z797 76),(R u76 Z2281 76),Z3663,Z5488⟩,⟨(R u87 (R u71 Z1163 71) 87),Z2613,Z3877,(R Z6746 u116 116)⟩⟩,⟨⟨⟨Z164,Z7078,Z164,Z164⟩,(R u65 Z1700 65),(R u57 Z3022 57),(R (R (R Z5082 u26 26) u84 84) u90 90)⟩,⟨⟨(R u76 Z586 76),(R Z7813 u116 116),(R u76 Z586 76),(R u76 Z586 76)⟩,(R u38 Z1928 38),Z3446,(R (R Z5345 u26 26) u90 90)⟩,⟨(R (R Z911 u84 84) u90 90),Z2336,Z3725,(R Z5639 u117 117)⟩,⟨Z1235,(R Z2663 u116 116),(R (R Z4191 u26 26) u90 90),(R Z6861 u116 116)⟩⟩,⟨⟨⟨(R u7 Z304 7),Z7337,(R u7 Z304 7),(R u7 Z304 7)⟩,(R Z1761 u102 102),(R (R Z3119 u116 116) u128 128),(R Z5133 u84 84)⟩,⟨(R (R Z651 u69 69) u79 79),(R u57 Z2089 57),Z3505,(R (R Z5376 u26 26) u90 90)⟩,⟨Z977,Z2454,Z3780,(R Z5796 u107 107)⟩,⟨Z1427,Z2735,Z4383,Z6893⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z6939,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1554,(R u57 Z2939 57),(R Z4919 u84 84)⟩,⟨⟨(R u65 Z424 65),(R Z7590 u28 28),(R u65 Z424 65),(R u65 Z424 65)⟩,Z1825,Z3324,(R (R Z5201 u26 26) u90 90)⟩,⟨Z704,Z2242,Z3609,(R (R (R Z5404 u26 26) u90 90) u117 117)⟩,⟨(R (R Z1100 u30 30) u54 54),(R u121 Z2548 121),Z3840,(R Z6409 u28 28)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z7020 u116 116),(R u65 Z66 65),(R u65 Z66 65)⟩,(R Z1655 u128 128),(R u121 Z2962 121),Z5049⟩,⟨⟨(R u76 Z522 76),(R (R Z7692 u28 28) u104 104),(R u76 Z522 76),(R u76 Z522 76)⟩,Z1853,Z3388,(R (R (R Z5323 u26 26) u90 90) u117 117)⟩,⟨(R u1 Z814 1),Z2285,Z3689,(R Z5499 u117 117)⟩,⟨(R u87 (R u71 Z1171 71) 87),Z2625,Z3881,(R Z6796 u28 28)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z7126 u116 116),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,Z1712,(R u57 Z3032 57),(R Z5088 u84 84)⟩,⟨⟨(R u76 Z592 76),(R (R Z7844 u104 104) u116 116),(R u76 Z592 76),(R u76 Z592 76)⟩,(R (R (R u38 Z1950 38) u46 46) u54 54),Z3455,(R (R Z5350 u26 26) u90 90)⟩,⟨(R (R Z916 u84 84) u90 90),Z2346,Z3735,(R Z5753 u107 107)⟩,⟨(R u121 Z1280 121),Z2669,(R (R Z4267 u26 26) u90 90),(R Z6874 u104 104)⟩⟩,⟨⟨⟨(R u7 Z336 7),(R Z7413 u28 28),(R u7 Z336 7),(R u7 Z336 7)⟩,Z1773,(R u126 (R u121 Z3157 121) 126),(R Z5152 u84 84)⟩,⟨Z657,(R u121 Z2128 121),Z3524,(R (R (R Z5382 u26 26) u90 90) u107 107)⟩,⟨Z986,(R (R (R Z2478 u46 46) u47 47) u64 64),Z3786,(R Z5802 u107 107)⟩,⟨Z1447,(R (R Z2744 u54 54) u61 61),(R Z4435 u107 107),Z6897⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z6917,(R u1 Z4 1),(R u1 Z4 1)⟩,Z1495,(R u63 Z2836 63),Z4559⟩,⟨⟨(R u7 Z341 7),(R Z7502 u28 28),(R u7 Z341 7),(R u7 Z341 7)⟩,(R (R Z1814 u67 67) u103 103),(R u126 Z3208 126),(R (R Z5163 u84 84) u107 107)⟩,⟨(R (R Z678 u30 30) u46 46),(R Z2161 u46 46),Z3545,(R (R (R Z5388 u26 26) u90 90) u107 107)⟩,⟨(R Z1046 u23 23),(R (R Z2504 u104 104) u128 128),Z3801,Z5838⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z6957 u116 116),(R u65 Z33 65),(R u65 Z33 65)⟩,(R Z1574 u23 23),(R (R u57 Z2948 57) u61 61),(R (R (R Z4943 u26 26) u90 90) u107 107)⟩,⟨⟨Z436,(R (R Z7595 u28 28) u116 116),Z436,Z436⟩,Z1830,Z3352,Z5216⟩,⟨(R u7 Z719 7),Z2248,Z3617,Z5425⟩,⟨Z1112,(R Z2585 u54 54),Z3863,(R Z6661 u47 47)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z7060,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u1 Z1666 1),(R u62 (R u57 Z2971 57) 62),(R (R (R Z5073 u26 26) u84 84) u90 90)⟩,⟨⟨(R u76 Z578 76),(R (R Z7749 u28 28) u104 104),(R u76 Z578 76),(R u76 Z578 76)⟩,Z1871,Z3425,(R (R Z5333 u26 26) u90 90)⟩,⟨(R u65 Z845 65),Z2313,Z3708,Z5610⟩,⟨Z1193,Z2655,Z3886,(R Z6840 u28 28)⟩⟩,⟨⟨⟨(R u38 Z267 38),(R Z7297 u28 28),(R u38 Z267 38),(R u38 Z267 38)⟩,Z1741,(R u121 Z3059 121),(R Z5109 u84 84)⟩,⟨Z621,(R u7 Z1993 7),Z3471,(R (R Z5357 u26 26) u90 90)⟩,⟨(R Z943 u23 23),(R u126 Z2390 126),Z3756,Z5768⟩,⟨(R Z1366 u28 28),Z2680,(R (R Z4295 u26 26) u90 90),Z6886⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z6925,(R u1 Z12 1),(R u1 Z12 1)⟩,(R u126 Z1530 126),(R (R u120 (R (R Z2925 u104 104) u116 116) 120) u128 128),Z4623⟩,⟨⟨Z387,Z7542,Z387,Z387⟩,Z1818,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R Z5179 u84 84) u117 117)⟩,⟨Z687,Z2185,Z3579,(R (R (R Z5393 u26 26) u90 90) u117 117)⟩,⟨Z1076,(R u57 Z2509 57),Z3808,Z6030⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z6969 u116 116),(R u1 Z38 1),(R u1 Z38 1)⟩,Z1606,(R u121 Z2953 121),(R (R Z4947 u26 26) u90 90)⟩,⟨⟨(R Z462 u12 12),(R Z7628 u116 116),(R Z462 u12 12),(R Z462 u12 12)⟩,Z1834,Z3359,(R (R Z5314 u26 26) u90 90)⟩,⟨(R Z780 u12 12),(R Z2264 u12 12),Z3645,Z5465⟩,⟨Z1126,(R Z2608 u116 116),Z3874,(R Z6729 u116 116)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z7073,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u65 Z1694 65),Z3018,(R (R (R (R Z5079 u26 26) u84 84) u90 90) u107 107)⟩,⟨⟨(R u76 Z582 76),(R Z7801 u116 116),(R u76 Z582 76),(R u76 Z582 76)⟩,(R (R (R (R Z1921 u69 69) u102 102) u103 103) u117 117),Z3441,(R (R Z5342 u26 26) u90 90)⟩,⟨Z864,(R (R Z2320 u46 46) u61 61),Z3716,Z5632⟩,⟨(R u120 (R u87 Z1212 87) 120),(R Z2660 u116 116),Z4099,Z6856⟩⟩,⟨⟨⟨(R (R (R Z296 u69 69) u72 72) u102 102),(R Z7302 u104 104),(R (R (R Z296 u69 69) u72 72) u102 102),(R (R (R Z296 u69 69) u72 72) u102 102)⟩,Z1754,(R (R Z3094 u28 28) u64 64),(R Z5122 u84 84)⟩,⟨(R (R Z646 u69 69) u79 79),(R Z2055 u56 56),Z3500,(R (R (R Z5373 u26 26) u90 90) u107 107)⟩,⟨Z973,(R (R (R Z2451 u79 79) u103 103) u127 127),Z3775,(R Z5790 u107 107)⟩,⟨Z1389,(R Z2689 u56 56),Z4319,Z6890⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z6936 u28 28),(R u1 Z16 1),(R u1 Z16 1)⟩,(R u126 Z1542 126),(R (R u120 (R (R Z2930 u104 104) u116 116) 120) u128 128),(R Z4679 u117 117)⟩,⟨⟨(R u1 Z396 1),(R Z7578 u28 28),(R u1 Z396 1),(R u1 Z396 1)⟩,Z1822,Z3318,(R (R Z5198 u26 26) u90 90)⟩,⟨Z701,Z2198,Z3594,(R (R (R Z5399 u26 26) u90 90) u117 117)⟩,⟨Z1088,(R u121 Z2541 121),Z3830,Z6268⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z6996 u28 28) u104 104),(R u65 Z62 65),(R u65 Z62 65)⟩,(R (R (R Z1632 u28 28) u30 30) u64 64),(R u121 Z2957 121),Z4977⟩,⟨⟨(R Z514 u12 12),(R Z7657 u47 47),(R Z514 u12 12),(R Z514 u12 12)⟩,Z1838,Z3384,(R (R Z5320 u26 26) u90 90)⟩,⟨Z800,Z2282,Z3670,Z5494⟩,⟨(R u87 (R u71 Z1165 71) 87),Z2619,Z3878,Z6780⟩⟩,⟨⟨⟨(R Z166 u12 12),Z7096,(R Z166 u12 12),(R Z166 u12 12)⟩,(R u65 Z1701 65),(R u63 (R u57 Z3029 57) 63),(R (R (R Z5083 u26 26) u84 84) u90 90)⟩,⟨⟨(R u76 Z587 76),(R Z7823 u104 104),(R u76 Z587 76),(R u76 Z587 76)⟩,(R u38 Z1931 38),Z3447,(R (R Z5346 u26 26) u90 90)⟩,⟨(R (R Z912 u84 84) u90 90),Z2339,Z3727,Z5670⟩,⟨(R u57 Z1248 57),(R Z2664 u116 116),(R (R Z4255 u26 26) u90 90),(R Z6864 u104 104)⟩⟩,⟨⟨⟨(R u7 Z315 7),(R Z7340 u47 47),(R u7 Z315 7),(R u7 Z315 7)⟩,(R Z1763 u102 102),(R Z3120 u128 128),(R (R Z5148 u84 84) u107 107)⟩,⟨Z652,(R u57 Z2095 57),Z3506,(R (R Z5377 u26 26) u90 90)⟩,⟨Z980,Z2472,Z3782,(R Z5797 u107 107)⟩,⟨(R u76 Z1430 76),(R (R Z2740 u54 54) u61 61),Z4391,Z6894⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z6941 u104 104),(R u65 Z22 65),(R u65 Z22 65)⟩,(R u63 Z1557 63),(R u57 Z2940 57),(R (R Z4921 u26 26) u90 90)⟩,⟨⟨(R u65 Z427 65),(R Z7591 u28 28),(R u65 Z427 65),(R u65 Z427 65)⟩,Z1826,Z3326,(R (R Z5202 u26 26) u90 90)⟩,⟨(R u7 Z707 7),Z2243,Z3610,(R (R Z5406 u26 26) u90 90)⟩,⟨(R (R Z1101 u30 30) u54 54),Z2560,Z3854,(R Z6410 u28 28)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z7024 u47 47),(R u65 Z67 65),(R u65 Z67 65)⟩,(R Z1656 u128 128),(R u121 Z2963 121),(R (R (R Z5057 u26 26) u84 84) u90 90)⟩,⟨⟨(R (R (R Z545 u67 67) u79 79) u107 107),(R (R Z7695 u28 28) u116 116),(R (R (R Z545 u67 67) u79 79) u107 107),(R (R (R Z545 u67 67) u79 79) u107 107)⟩,Z1859,Z3390,(R (R Z5325 u26 26) u90 90)⟩,⟨(R u1 Z817 1),(R u76 Z2286 76),Z3691,Z5515⟩,⟨(R u87 (R u71 Z1172 71) 87),Z2632,Z3882,Z6798⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z7132 u28 28) u104 104),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,(R u38 Z1723 38),(R u57 Z3033 57),(R Z5089 u84 84)⟩,⟨(R u76 Z594 76),(R u7 Z1981 7),Z3456,(R (R Z5353 u26 26) u90 90)⟩,⟨Z926,(R u126 Z2377 126),Z3737,(R Z5755 u107 107)⟩,⟨Z1341,Z2670,(R (R Z4275 u26 26) u90 90),(R (R Z6876 u104 104) u116 116)⟩⟩,⟨⟨⟨(R u7 Z337 7),(R Z7421 u116 116),(R u7 Z337 7),(R u7 Z337 7)⟩,Z1787,(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),(R Z5155 u84 84)⟩,⟨Z663,Z2136,Z3525,(R (R (R Z5383 u26 26) u90 90) u107 107)⟩,⟨Z989,Z2481,Z3787,(R (R Z5803 u107 107) u117 117)⟩,⟨Z1461,(R u126 (R u120 Z2809 120) 126),Z4439,(R Z6898 u47 47)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z6922 u28 28),(R u1 Z5 1),(R u1 Z5 1)⟩,Z1496,(R u63 Z2839 63),Z4567⟩,⟨⟨(R u7 Z342 7),(R Z7512 u28 28),(R u7 Z342 7),(R u7 Z342 7)⟩,(R (R Z1815 u67 67) u107 107),(R u126 Z3209 126),(R Z5172 u84 84)⟩,⟨Z679,Z2164,Z3547,(R (R Z5390 u26 26) u90 90)⟩,⟨(R Z1049 u23 23),(R (R Z2505 u104 104) u128 128),Z3803,Z5855⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z6960,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,Z1580,(R u121 Z2949 121),(R (R Z4944 u26 26) u90 90)⟩,⟨⟨Z440,(R Z7596 u28 28),Z440,Z440⟩,Z1831,Z3353,Z5275⟩,⟨(R u7 Z722 7),Z2250,Z3619,Z5426⟩,⟨Z1114,(R Z2586 u54 54),Z3866,Z6713⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z7063 u104 104),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u1 Z1672 1),(R u126 (R u121 Z2992 121) 126),(R (R (R Z5075 u26 26) u84 84) u90 90)⟩,⟨⟨(R u76 Z579 76),(R Z7753 u28 28),(R u76 Z579 76),(R u76 Z579 76)⟩,(R u38 Z1879 38),Z3427,(R (R (R Z5336 u26 26) u90 90) u117 117)⟩,⟨(R u65 Z847 65),(R (R (R Z2316 u46 46) u47 47) u61 61),Z3710,Z5615⟩,⟨Z1194,Z2656,(R (R Z4059 u26 26) u90 90),(R Z6841 u28 28)⟩⟩,⟨⟨⟨Z268,Z7298,Z268,Z268⟩,Z1746,Z3071,(R Z5110 u84 84)⟩,⟨Z625,(R u7 Z1996 7),Z3472,(R (R Z5358 u26 26) u90 90)⟩,⟨(R u87 Z961 87),(R u126 Z2393 126),Z3759,Z5769⟩,⟨Z1375,Z2681,(R (R (R Z4299 u26 26) u90 90) u117 117),Z6887⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z6927 u104 104),(R u1 Z13 1),(R u1 Z13 1)⟩,(R u126 Z1535 126),(R (R u120 (R Z2926 u116 116) 120) u128 128),Z4627⟩,⟨⟨(R u1 Z389 1),(R Z7544 u116 116),(R u1 Z389 1),(R u1 Z389 1)⟩,Z1819,(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64),(R (R Z5193 u26 26) u90 90)⟩,⟨Z689,Z2186,Z3589,(R (R Z5395 u26 26) u90 90)⟩,⟨Z1077,(R u57 Z2512 57),Z3823,Z6032⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z6972 u28 28),(R u1 Z39 1),(R u1 Z39 1)⟩,Z1614,(R u121 Z2954 121),(R (R (R Z4948 u26 26) u90 90) u117 117)⟩,⟨⟨(R u76 Z470 76),(R Z7633 u28 28),(R u76 Z470 76),(R u76 Z470 76)⟩,Z1835,Z3372,(R (R Z5317 u26 26) u90 90)⟩,⟨(R Z783 u12 12),Z2279,Z3647,Z5467⟩,⟨(R u87 (R u71 Z1158 71) 87),Z2611,Z3875,Z6735⟩⟩,⟨⟨⟨(R Z162 u12 12),Z7074,(R Z162 u12 12),(R Z162 u12 12)⟩,(R u65 Z1695 65),(R u63 (R u57 Z3019 57) 63),(R (R (R Z5080 u26 26) u84 84) u90 90)⟩,⟨⟨(R u76 Z583 76),(R Z7808 u104 104),(R u76 Z583 76),(R u76 Z583 76)⟩,(R (R (R Z1923 u69 69) u103 103) u117 117),Z3443,(R (R (R Z5343 u26 26) u90 90) u107 107)⟩,⟨Z877,Z2330,Z3719,Z5636⟩,⟨(R u120 (R u87 Z1217 87) 120),(R Z2661 u116 116),(R Z4107 u117 117),(R Z6858 u104 104)⟩⟩,⟨⟨⟨(R (R (R Z297 u69 69) u72 72) u102 102),Z7303,(R (R (R Z297 u69 69) u72 72) u102 102),(R (R (R Z297 u69 69) u72 72) u102 102)⟩,(R Z1759 u102 102),(R (R Z3097 u28 28) u64 64),(R Z5128 u84 84)⟩,⟨(R (R Z647 u69 69) u79 79),Z2083,Z3501,(R (R Z5374 u26 26) u90 90)⟩,⟨Z974,(R (R (R (R Z2452 u79 79) u103 103) u107 107) u127 127),Z3776,(R (R Z5792 u107 107) u117 117)⟩,⟨Z1393,(R Z2691 u56 56),Z4371,(R Z6891 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z6937,(R u1 Z17 1),(R u1 Z17 1)⟩,(R u126 Z1546 126),(R u57 Z2935 57),(R (R (R Z4905 u26 26) u84 84) u90 90)⟩,⟨⟨(R u1 Z398 1),(R Z7588 u28 28),(R u1 Z398 1),(R u1 Z398 1)⟩,Z1823,Z3322,(R (R (R Z5199 u26 26) u90 90) u107 107)⟩,⟨Z702,(R Z2210 u47 47),Z3595,(R (R Z5401 u26 26) u90 90)⟩,⟨(R Z1097 u30 30),(R u121 Z2542 121),Z3833,Z6272⟩⟩,⟨⟨⟨(R u65 Z64 65),Z7003,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1637,(R u121 Z2958 121),Z5019⟩,⟨⟨(R Z515 u12 12),Z7659,(R Z515 u12 12),(R Z515 u12 12)⟩,Z1846,Z3385,(R (R Z5321 u26 26) u90 90)⟩,⟨(R u76 Z803 76),(R u76 Z2283 76),Z3675,(R Z5495 u117 117)⟩,⟨(R u87 (R u71 Z1167 71) 87),Z2620,Z3879,Z6782⟩⟩,⟨⟨⟨(R (R (R Z190 u67 67) u72 72) u84 84),(R Z7097 u28 28),(R (R (R Z190 u67 67) u72 72) u84 84),(R (R (R Z190 u67 67) u72 72) u84 84)⟩,(R u65 Z1703 65),(R u63 (R u57 Z3030 57) 63),(R (R (R (R Z5084 u26 26) u84 84) u90 90) u117 117)⟩,⟨⟨(R u76 Z589 76),(R (R Z7825 u104 104) u116 116),(R u76 Z589 76),(R u76 Z589 76)⟩,(R u38 Z1937 38),Z3451,(R (R Z5347 u26 26) u90 90)⟩,⟨(R Z913 u84 84),Z2342,Z3729,Z5693⟩,⟨(R u121 Z1274 121),Z2665,(R (R Z4259 u26 26) u90 90),Z6865⟩⟩,⟨⟨⟨(R (R u7 Z317 7) u23 23),Z7364,(R (R u7 Z317 7) u23 23),(R (R u7 Z317 7) u23 23)⟩,(R Z1764 u102 102),(R (R Z3123 u116 116) u128 128),(R Z5150 u84 84)⟩,⟨Z653,(R u57 Z2099 57),Z3519,(R (R (R Z5378 u26 26) u90 90) u117 117)⟩,⟨Z982,(R (R (R Z2475 u46 46) u47 47) u64 64),Z3783,(R (R Z5798 u107 107) u117 117)⟩,⟨(R u76 Z1439 76),(R (R Z2741 u54 54) u61 61),Z4399,Z6895⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z6942,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u63 Z1560 63),(R u57 Z2941 57),(R (R Z4937 u26 26) u90 90)⟩,⟨⟨(R u65 Z428 65),(R (R Z7592 u28 28) u104 104),(R u65 Z428 65),(R u65 Z428 65)⟩,Z1827,Z3339,(R (R Z5203 u26 26) u90 90)⟩,⟨(R u7 Z710 7),Z2244,Z3611,(R (R (R Z5408 u26 26) u90 90) u117 117)⟩,⟨(R (R Z1102 u30 30) u54 54),Z2576,Z3859,(R Z6412 u28 28)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z7035 u47 47),(R u65 Z68 65),(R u65 Z68 65)⟩,(R Z1658 u128 128),(R u121 Z2964 121),(R Z5058 u84 84)⟩,⟨⟨(R u76 Z573 76),(R Z7735 u28 28),(R u76 Z573 76),(R u76 Z573 76)⟩,(R (R Z1865 u104 104) u116 116),Z3412,(R (R Z5327 u26 26) u90 90)⟩,⟨(R u1 Z823 1),(R u76 Z2287 76),Z3694,Z5516⟩,⟨(R u87 (R u71 Z1174 71) 87),Z2635,Z3883,(R Z6808 u28 28)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z7158 u104 104),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,(R u38 Z1724 38),(R u57 Z3034 57),(R Z5092 u84 84)⟩,⟨(R u76 Z595 76),(R u7 Z1984 7),Z3458,(R (R (R Z5354 u26 26) u90 90) u107 107)⟩,⟨(R Z938 u23 23),(R u126 Z2380 126),Z3738,(R Z5756 u107 107)⟩,⟨Z1358,Z2674,(R (R (R Z4279 u26 26) u90 90) u107 107),(R Z6879 u116 116)⟩⟩,⟨⟨⟨(R u7 Z338 7),(R Z7442 u116 116),(R u7 Z338 7),(R u7 Z338 7)⟩,Z1788,(R u126 Z3197 126),(R (R Z5158 u84 84) u107 107)⟩,⟨(R (R Z675 u30 30) u46 46),Z2151,Z3528,(R (R (R Z5384 u26 26) u90 90) u107 107)⟩,⟨Z1023,Z2487,Z3789,(R Z5805 u107 107)⟩,⟨(R (R Z1469 u30 30) u61 61),(R u126 (R u120 Z2813 120) 126),Z4443,(R Z6899 u116 116)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z6923,(R u1 Z6 1),(R u1 Z6 1)⟩,Z1497,(R (R Z2848 u23 23) u56 56),(R Z4591 u107 107)⟩,⟨⟨(R u7 Z343 7),(R (R Z7526 u28 28) u104 104),(R u7 Z343 7),(R u7 Z343 7)⟩,(R (R (R Z1816 u67 67) u103 103) u107 107),(R (R u126 Z3210 126) u128 128),(R Z5173 u84 84)⟩,⟨Z680,Z2177,Z3550,(R (R Z5391 u26 26) u90 90)⟩,⟨(R u87 Z1051 87),(R (R Z2506 u104 104) u128 128),Z3805,(R Z5858 u117 117)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z6961 u28 28),(R u1 Z36 1),(R u1 Z36 1)⟩,(R u87 Z1581 87),(R u121 Z2951 121),(R (R Z4945 u26 26) u90 90)⟩,⟨⟨Z458,Z7601,Z458,Z458⟩,Z1832,Z3355,Z5298⟩,⟨Z758,Z2253,Z3620,Z5437⟩,⟨Z1123,Z2596,Z3868,Z6718⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z7064,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u65 Z1689 65),(R u126 (R u121 Z2996 121) 126),(R (R (R Z5076 u26 26) u84 84) u90 90)⟩,⟨⟨(R u76 Z580 76),(R Z7798 u104 104),(R u76 Z580 76),(R u76 Z580 76)⟩,Z1897,Z3428,(R (R Z5338 u26 26) u90 90)⟩,⟨(R u65 Z854 65),(R (R (R Z2318 u46 46) u47 47) u61 61),Z3712,(R Z5623 u107 107)⟩,⟨(R (R Z1205 u23 23) u56 56),Z2658,Z4083,(R (R Z6843 u28 28) u104 104)⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),Z7299,(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,Z1752,(R Z3092 u64 64),(R Z5113 u84 84)⟩,⟨Z635,(R u38 Z2031 38),Z3491,(R (R (R Z5359 u26 26) u90 90) u117 117)⟩,⟨(R (R Z967 u67 67) u84 84),(R (R (R Z2449 u79 79) u103 103) u107 107),Z3762,Z5774⟩,⟨Z1379,Z2682,(R (R Z4307 u26 26) u90 90),Z6888⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z6928,(R u1 Z14 1),(R u1 Z14 1)⟩,(R u126 Z1536 126),(R (R u120 (R Z2928 u104 104) 120) u128 128),(R Z4635 u117 117)⟩,⟨⟨(R u1 Z392 1),(R Z7554 u47 47),(R u1 Z392 1),(R u1 Z392 1)⟩,Z1820,(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64),(R (R Z5195 u26 26) u90 90)⟩,⟨Z692,Z2187,Z3591,(R (R Z5397 u26 26) u90 90)⟩,⟨Z1079,(R u57 Z2518 57),Z3824,Z6244⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z6982 u28 28),(R u1 Z40 1),(R u1 Z40 1)⟩,(R (R (R Z1628 u28 28) u30 30) u64 64),(R u121 Z2955 121),(R (R Z4950 u26 26) u90 90)⟩,⟨⟨(R u76 Z479 76),(R Z7646 u28 28),(R u76 Z479 76),(R u76 Z479 76)⟩,Z1836,Z3378,(R (R (R Z5318 u26 26) u90 90) u107 107)⟩,⟨(R u76 Z796 76),Z2280,Z3649,(R Z5475 u107 107)⟩,⟨(R u87 (R u71 Z1161 71) 87),(R Z2612 u116 116),Z3876,Z6737⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z7077 u104 104),(R Z163 u12 12),(R Z163 u12 12)⟩,(R u65 Z1698 65),(R u57 Z3021 57),(R (R (R Z5081 u26 26) u84 84) u90 90)⟩,⟨⟨(R u76 Z584 76),(R (R Z7810 u104 104) u116 116),(R u76 Z584 76),(R u76 Z584 76)⟩,(R u38 Z1925 38),Z3445,(R (R Z5344 u26 26) u90 90)⟩,⟨(R Z885 u26 26),Z2332,Z3722,Z5638⟩,⟨(R u120 Z1223 120),(R Z2662 u116 116),(R (R (R Z4127 u26 26) u84 84) u90 90),Z6859⟩⟩,⟨⟨⟨(R (R Z298 u69 69) u102 102),(R Z7322 u28 28),(R (R Z298 u69 69) u102 102),(R (R Z298 u69 69) u102 102)⟩,(R Z1760 u102 102),(R (R Z3118 u116 116) u128 128),(R Z5132 u84 84)⟩,⟨(R (R Z649 u69 69) u79 79),(R u57 Z2086 57),Z3503,(R (R Z5375 u26 26) u90 90)⟩,⟨Z976,(R (R (R (R Z2453 u79 79) u103 103) u107 107) u127 127),Z3778,(R Z5794 u107 107)⟩,⟨(R u76 Z1426 76),Z2731,Z4375,Z6892⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z6938,(R u1 Z18 1),(R u1 Z18 1)⟩,Z1553,(R u57 Z2936 57),(R Z4916 u84 84)⟩,⟨⟨(R u65 Z418 65),(R Z7589 u28 28),(R u65 Z418 65),(R u65 Z418 65)⟩,Z1824,Z3323,(R (R Z5200 u26 26) u90 90)⟩,⟨Z703,(R Z2212 u47 47),Z3596,(R (R Z5403 u26 26) u90 90)⟩,⟨(R (R Z1098 u30 30) u54 54),(R u121 Z2547 121),Z3837,Z6292⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z7019 u47 47),(R u65 Z65 65),(R u65 Z65 65)⟩,Z1649,(R u121 Z2961 121),(R Z5027 u107 107)⟩,⟨⟨Z519,(R Z7671 u116 116),Z519,Z519⟩,Z1848,Z3386,(R (R Z5322 u26 26) u90 90)⟩,⟨Z811,(R u76 Z2284 76),Z3677,Z5497⟩,⟨(R u87 (R u71 Z1169 71) 87),Z2623,Z3880,(R Z6791 u116 116)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z7105 u116 116),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,(R u65 Z1704 65),(R u63 (R u57 Z3031 57) 63),(R (R (R Z5086 u26 26) u84 84) u90 90)⟩,⟨⟨(R u76 Z590 76),(R Z7828 u116 116),(R u76 Z590 76),(R u76 Z590 76)⟩,(R (R (R u38 Z1949 38) u46 46) u54 54),Z3452,(R (R (R Z5348 u26 26) u90 90) u117 117)⟩,⟨(R (R Z914 u84 84) u90 90),Z2344,Z3733,Z5696⟩,⟨(R u121 Z1279 121),Z2668,(R (R Z4263 u26 26) u90 90),(R Z6867 u116 116)⟩⟩,⟨⟨⟨(R u7 Z335 7),Z7412,(R u7 Z335 7),(R u7 Z335 7)⟩,Z1765,(R u126 (R u121 Z3156 121) 126),(R Z5151 u84 84)⟩,⟨Z654,(R u121 Z2115 121),Z3521,(R (R Z5380 u26 26) u90 90)⟩,⟨Z983,(R (R (R Z2477 u46 46) u47 47) u64 64),Z3784,(R Z5800 u107 107)⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R Z2743 u54 54) u61 61),(R Z4407 u117 117),(R Z6896 u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z6949 u28 28),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u63 Z1563 63),(R u57 Z2945 57),(R (R Z4940 u26 26) u90 90)⟩,⟨⟨(R u65 Z430 65),(R Z7593 u28 28),(R u65 Z430 65),(R u65 Z430 65)⟩,Z1828,Z3341,(R (R (R Z5204 u26 26) u90 90) u117 117)⟩,⟨(R u7 Z713 7),Z2245,Z3613,(R (R Z5410 u26 26) u90 90)⟩,⟨Z1103,(R Z2581 u54 54),Z3860,(R (R Z6549 u28 28) u104 104)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z7058 u28 28),(R u65 Z69 65),(R u65 Z69 65)⟩,Z1659,(R u62 (R u57 Z2966 57) 62),(R Z5067 u84 84)⟩,⟨⟨(R u76 Z574 76),(R Z7741 u28 28),(R u76 Z574 76),(R u76 Z574 76)⟩,(R (R Z1869 u104 104) u116 116),Z3413,(R (R Z5328 u26 26) u90 90)⟩,⟨(R u65 Z840 65),(R u76 Z2288 76),Z3696,Z5549⟩,⟨(R u87 (R u71 Z1175 71) 87),Z2639,Z3884,Z6821⟩⟩,⟨⟨⟨Z247,(R Z7217 u28 28),Z247,Z247⟩,Z1726,(R u121 Z3046 121),(R (R Z5093 u84 84) u107 107)⟩,⟨Z599,(R u7 Z1987 7),Z3469,(R (R Z5355 u26 26) u90 90)⟩,⟨(R Z940 u23 23),(R u126 Z2384 126),Z3739,(R (R Z5757 u107 107) u117 117)⟩,⟨(R Z1362 u28 28),Z2675,(R (R Z4283 u26 26) u90 90),Z6884⟩⟩,⟨⟨⟨(R u7 Z339 7),(R (R Z7448 u28 28) u104 104),(R u7 Z339 7),(R u7 Z339 7)⟩,Z1790,(R u126 Z3204 126),(R (R Z5159 u84 84) u107 107)⟩,⟨(R (R Z676 u30 30) u46 46),(R Z2157 u46 46),Z3531,(R (R (R Z5385 u26 26) u90 90) u107 107)⟩,⟨Z1032,(R (R Z2501 u104 104) u128 128),Z3795,(R Z5809 u107 107)⟩,⟨(R (R Z1470 u30 30) u61 61),(R u126 Z2816 126),Z4483,Z6900⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15463 ok15463)
