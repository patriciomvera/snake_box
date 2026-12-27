import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s32445 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 109955995090955) (lf 90117) (lf 90117)) (node (lf 1035927981061849222) (lf 14630469684) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 22549364808) (lf 1103473177566429196) (lf 22549364808) (lf 22549364808)) (node (lf 7986798679) (lf 84671790792716) (lf 7986798679) (lf 7986798679))) (node (node (lf 1155085) (lf 8633850931400998748188) (lf 1155085) (lf 1155085)) (node (lf 4228243495) (lf 1053947873035026490) (lf 4228243495) (lf 4228243495)) (node (lf 52232909905947) (lf 1103509462121775126) (lf 52232909905947) (lf 52232909905947)) (node (lf 3178773) (lf 1044925280483049504) (lf 3178773) (lf 3178773))) (node (node (lf 954848892909928580) (lf 119857237147676) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 16711622839) (lf 8265096218100487585864) (lf 16711622839) (lf 16711622839)) (node (lf 1876069) (lf 1103503965503078436) (lf 1876069) (lf 1876069)) (node (lf 3178821) (lf 972878686393663536) (lf 3178821) (lf 3178821))) (node (node (lf 4228128799) (lf 1116987273641639980) (lf 4228128799) (lf 4228128799)) (node (lf 125908377182403) (lf 125358956118106) (lf 125908377182403) (lf 125908377182403)) (node (lf 109412288167125515646877738) (lf 1103509465208782916) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 3506553))) (node (node (node (lf 1335435) (lf 109960223178824) (lf 1335435) (lf 1335435)) (node (lf 58827026571307) (lf 1008906378532044854) (lf 58827026571307) (lf 58827026571307)) (node (lf 46734814781461) (lf 1130534357749841932) (lf 46734814781461) (lf 46734814781461)) (node (lf 1121531563521933496) (lf 82473304375316) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 647199) (lf 819740897981153308) (lf 647199) (lf 647199)) (node (lf 1369129474381430828) (lf 1053962166686400570) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 6510321749) (lf 1103489671180615706) (lf 6510321749) (lf 6510321749)) (node (lf 3178785) (lf 91270471270436) (lf 3178785) (lf 3178785))) (node (node (lf 12416360585) (lf 954857684640104492) (lf 12416360585) (lf 12416360585)) (node (lf 35738356211743) (lf 123158724870216) (lf 35738356211743) (lf 35738356211743)) (node (lf 9003056068993060733092) (lf 1130522264866586662) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3490133) (lf 14497022040) (lf 3490133) (lf 3490133))) (node (node (lf 53330676293661) (lf 136350985551916) (lf 53330676293661) (lf 53330676293661)) (node (lf 48933166948361) (lf 128658296356966) (lf 48933166948361) (lf 48933166948361)) (node (lf 16040943791) (lf 1130525566756962392) (lf 16040943791) (lf 16040943791)) (lf 123154362793995))) (node (node (node (lf 4630814725) (lf 14630469639) (lf 4630814725) (lf 4630814725)) (node (lf 26941055131661) (lf 9150485880549023481910) (lf 26941055131661) (lf 26941055131661)) (node (lf 52232775720983) (lf 1103489670777962516) (lf 52232775720983) (lf 52232775720983)) (node (lf 3162371) (lf 122055723565076) (lf 3162371) (lf 3162371))) (node (node (lf 7600842271574581133446) (lf 1008892084880883740) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1387172460461703188) (lf 9150485886046581620800) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 123160269373598) (lf 16845832224) (lf 123160269373598) (lf 123160269373598)) (node (lf 3326251) (lf 8191210142822503530532) (lf 3326251) (lf 3326251))) (node (node (lf 87421711769747) (lf 8633895976193365557292) (lf 87421711769747) (lf 87421711769747)) (node (lf 175926223028272) (lf 9150566961834990714964) (lf 175926223028272) (lf 175926223028272)) (node (lf 1108016365787996326) (lf 1103512761998884906) (lf 1108016365787996326) (lf 1108016365787996326)) (node (lf 3440993) (lf 127557845188696) (lf 3440993) (lf 3440993))) (node (node (lf 11476983971) (lf 125351036928052) (lf 11476983971) (lf 11476983971)) (node (lf 58829979639883) (lf 1103473177297993736) (lf 58829979639883) (lf 58829979639883)) (node (lf 1007667) (lf 828752500516749320) (lf 1007667) (lf 1007667)) (lf 10469212171))) (node (node (node (lf 1237127) (lf 15704342535) (lf 1237127) (lf 1237127)) (node (lf 97318390243469) (lf 8412724203990356328502) (lf 97318390243469) (lf 97318390243469)) (node (lf 66526963769417) (lf 1130493676490096662) (lf 66526963769417) (lf 66526963769417)) (node (lf 3178761) (lf 118757322850326) (lf 3178761) (lf 3178761))) (node (node (lf 14161240211) (lf 8486403079600620503068) (lf 14161240211) (lf 14161240211)) (node (lf 105015777091735) (lf 8412697187890150195264) (lf 105015777091735) (lf 105015777091735)) (node (lf 1843416) (lf 1130494776941264932) (lf 1843416) (lf 1843416)) (node (lf 3522871) (lf 118758396592166) (lf 3522871) (lf 3522871))) (node (node (lf 51129505521685) (lf 8633941012189639344172) (lf 51129505521685) (lf 51129505521685)) (node (lf 15235326147) (lf 14630469718) (lf 15235326147) (lf 15235326147)) (node (lf 16712016103) (lf 138002266783818) (lf 16712016103) (lf 16712016103)) (lf 3539307)) (node (node (lf 125905692565637) (lf 13422362676) (lf 125905692565637) (lf 125905692565637)) (node (lf 1695823) (lf 1130522262853320712) (lf 1695823) (lf 1695823)) (node (lf 2056371) (lf 1044936277747367944) (lf 2056371) (lf 2056371)) (lf 109955995041803)))) (node (node (node (node (lf 548883) (lf 125351036928007) (lf 548883) (lf 548883)) (node (lf 7046750245) (lf 15033172020) (lf 7046750245) (lf 7046750245)) (node (lf 6107619411) (lf 1130500272888872972) (lf 6107619411) (lf 6107619411)) (node (lf 16712130743) (lf 90169349013516) (lf 16712130743) (lf 16712130743))) (node (node (lf 1206988891270258692) (lf 85765799706652) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 11879702695) (lf 1008922871206674490) (lf 11879702695) (lf 11879702695)) (node (lf 104576584816600607743361050) (lf 134700509429786) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3211543) (lf 104465953177632) (lf 3211543) (lf 3211543))) (node (node (lf 10256777044238822162438) (lf 123155772080156) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 11585104751532957909034) (lf 116561655005256) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 59930430971973) (lf 1130534359360454692) (lf 59930430971973) (lf 59930430971973)) (node (lf 3195211) (lf 122057602613296) (lf 3195211) (lf 3195211))) (node (node (lf 6375596059) (lf 119858310889516) (lf 6375596059) (lf 6375596059)) (node (lf 125908377215173) (lf 8486529217773582450784) (lf 125908377215173) (lf 125908377215173)) (node (lf 1126030764498567338) (lf 14496522328) (lf 1126030764498567338) (lf 1126030764498567338)) (lf 3375485))) (node (node (node (lf 1597603) (lf 13422878792) (lf 1597603) (lf 1597603)) (node (lf 90068884478223274941366282) (lf 12214288438) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 102762974726248130400632852) (lf 137998641659924) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2056315) (lf 9932374036) (lf 2056315) (lf 2056315))) (node (node (lf 1302673) (lf 819740899860201500) (lf 1302673) (lf 1302673)) (node (lf 11879686289) (lf 1117015860944044090) (lf 11879686289) (lf 11879686289)) (node (lf 1826911) (lf 1130522264061280282) (lf 1826911) (lf 1826911)) (node (lf 3293473) (lf 7969759141945038684196) (lf 3293473) (lf 3293473))) (node (node (lf 101165137297544) (lf 1026915279751774252) (lf 101165137297544) (lf 101165137297544)) (node (lf 11732417495893667069982) (lf 9150620998433449492552) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 13208400242012188368994) (lf 1130534359494672422) (lf 13208400242012188368994) (lf 13208400242012188368994)) (node (lf 3424599) (lf 1044957171689521246) (lf 3424599) (lf 3424599))) (node (node (lf 1297089473536073758) (lf 100061329932340) (lf 1297089473536073758) (lf 1297089473536073758)) (node (lf 12101532535098123517960) (lf 138001460928574) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 1076488969238724782) (lf 1103509466953613406) (lf 1076488969238724782) (lf 1076488969238724782)) (lf 819740897712504839))) (node (node (node (lf 13221568645) (lf 1026943869403299936) (lf 13221568645) (lf 13221568645)) (node (lf 59926672416781) (lf 8265096208204882935862) (lf 59926672416781) (lf 59926672416781)) (node (lf 103367511432038939215151126) (lf 1130514567077117972) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3227907) (lf 10066591766) (lf 3227907) (lf 3227907))) (node (node (lf 1204243) (lf 10469457948) (lf 1204243) (lf 1204243)) (node (lf 34638307680295) (lf 8265096213702441074752) (lf 34638307680295) (lf 34638307680295)) (node (lf 1843297) (lf 2007072) (lf 1843297) (lf 1843297)) (node (lf 3522861) (lf 8191327236412815376420) (lf 3522861) (lf 3522861))) (node (node (lf 711654513434574986) (lf 954857684640153644) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 106115691421873) (lf 9150593983432754987092) (lf 106115691421873) (lf 106115691421873)) (node (lf 57731273498697) (lf 16443113520) (lf 57731273498697) (lf 57731273498697)) (lf 3391845)) (node (node (lf 15235113123) (lf 954868679756480564) (lf 15235113123) (lf 15235113123)) (node (lf 14698537163) (lf 1103478674856214536) (lf 14698537163) (lf 14698537163)) (node (lf 111830139851395718072385586) (lf 828753600028393480) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 94561892663303))) (node (node (node (lf 13490004101) (lf 16643981323) (lf 13490004101) (lf 13490004101)) (node (lf 792728653582860428) (lf 8486529194683838267446) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 136903762026697) (lf 1130496975025029142) (lf 136903762026697) (lf 136903762026697)) (node (lf 3326217) (lf 972862187813208090) (lf 3326217) (lf 3326217))) (node (node (lf 46731190509587) (lf 8412670146501176623132) (lf 46731190509587) (lf 46731190509587)) (node (lf 135802102669463) (lf 8486511185782886891584) (lf 135802102669463) (lf 135802102669463)) (node (lf 7181492323) (lf 1130500274499485732) (lf 7181492323) (lf 7181492323)) (node (lf 3473723) (lf 8560262118987189125158) (lf 3473723) (lf 3473723))) (node (node (lf 10478164980977407000588) (lf 8486403088396713525292) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1613893) (lf 15033172054) (lf 1613893) (lf 1613893)) (node (lf 15638241481) (lf 134705745166440) (lf 15638241481) (lf 15638241481)) (lf 3482023)) (node (node (lf 125355399856260) (lf 1026937269984591924) (lf 125355399856260) (lf 125355399856260)) (node (lf 6375989323) (lf 1103512759717183496) (lf 6375989323) (lf 6375989323)) (node (lf 9224480056518695862450) (lf 111059801817096) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 125353386082356)))) (node (node (node (node (lf 1138821) (lf 1105978) (lf 1138821) (lf 1138821)) (node (lf 3288637449) (lf 15435874356) (lf 3288637449) (lf 3288637449)) (node (lf 14698586323) (lf 1103489670241091596) (lf 14698586323) (lf 14698586323)) (node (lf 13872496543863466164312) (lf 96766418878476) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 11611021453) (lf 85767678754844) (lf 11611021453) (lf 11611021453)) (node (lf 12819226795) (lf 1117009263874179130) (lf 12819226795) (lf 12819226795)) (node (lf 1126021967331868874) (lf 1103473178505953306) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3162395) (lf 972881979022753824) (lf 3162395) (lf 3162395))) (node (node (lf 12282224791) (lf 125354795368476) (lf 12282224791) (lf 12282224791)) (node (lf 12953559197) (lf 1053952271081717832) (lf 12953559197) (lf 12953559197)) (node (lf 107598678058756990325784612) (lf 1130500274633703462) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3211601) (lf 12752191550) (lf 3211601) (lf 3211601))) (node (node (lf 10671579287) (lf 9150593961442522431532) (lf 10671579287) (lf 10671579287)) (node (lf 14295801989) (lf 126458870415456) (lf 14295801989) (lf 14295801989)) (node (lf 7315693613) (lf 16846225512) (lf 7315693613) (lf 7315693613)) (lf 3473789))) (node (node (node (lf 1409359877) (lf 1117009264881107028) (lf 1409359877) (lf 1409359877)) (node (lf 129204227498147) (lf 8412580088802280210486) (lf 129204227498147) (lf 129204227498147)) (node (lf 119311307530437) (lf 1130494775867523092) (lf 119311307530437) (lf 119311307530437)) (node (lf 2056427) (lf 91269397528596) (lf 2056427) (lf 2056427))) (node (node (lf 1433739) (lf 8486322014807327686684) (lf 1433739) (lf 1433739)) (node (lf 3691421747) (lf 15301640250) (lf 3691421747) (lf 3691421747)) (node (lf 53332690001999) (lf 134701180551200) (lf 53332690001999) (lf 53332690001999)) (node (lf 3408169) (lf 855785095276511268) (lf 3408169) (lf 3408169))) (node (node (lf 118759605059720) (lf 819749694074175532) (lf 118759605059720) (lf 118759605059720)) (node (lf 864796144030826654) (lf 981901273039814740) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 128108608643239) (lf 1130507971483648042) (lf 128108608643239) (lf 128108608643239)) (node (lf 3440987) (lf 122058542137406) (lf 3440987) (lf 3440987))) (node (node (lf 2885984291) (lf 1035927976698888244) (lf 2885984291) (lf 2885984291)) (node (lf 128107668906121) (lf 1103463281693196296) (lf 128107668906121) (lf 128107668906121)) (node (lf 1949872) (lf 7969624018563054534664) (lf 1949872) (lf 1949872)) (lf 1026906486007955484))) (node (node (node (lf 11074183301) (lf 15033171979) (lf 11074183301) (lf 11074183301)) (node (lf 11068532857727317475340) (lf 9150539923744552026166) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 48934106603593) (lf 1103509461987557396) (lf 48934106603593) (lf 48934106603593)) (node (lf 3293443) (lf 93468555034646) (lf 3293443) (lf 3293443))) (node (node (lf 1812127763) (lf 8265006121918684200988) (lf 1812127763) (lf 1812127763)) (node (lf 65425170161687) (lf 9150539929242110165056) (lf 65425170161687) (lf 65425170161687)) (node (lf 53332555800609) (lf 138003205521440) (lf 53332555800609) (lf 53332555800609)) (node (lf 3391797) (lf 96768163708966) (lf 3391797) (lf 3391797))) (node (node (lf 981871590588432522) (lf 1053936877918699564) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 106115624304824) (lf 9150611997831264501844) (lf 106115624304824) (lf 106115624304824)) (node (lf 7047274569) (lf 1130522265537675312) (lf 7047274569) (lf 7047274569)) (lf 3539301)) (node (node (lf 55528894275619) (lf 1026926274868150324) (lf 55528894275619) (lf 55528894275619)) (node (lf 15772377291) (lf 1130507969201946632) (lf 15772377291) (lf 15772377291)) (node (lf 2007251) (lf 93467615510536) (lf 2007251) (lf 2007251)) (lf 1116987273641295883))) (node (node (node (lf 106507) (lf 7084324429206577840156) (lf 106507) (lf 106507)) (node (lf 1433647) (lf 128655075131446) (lf 1433647) (lf 1433647)) (node (lf 15101272265) (lf 1130507970141470742) (lf 15101272265) (lf 15101272265)) (node (lf 3260685) (lf 12349292570) (lf 3260685) (lf 3260685))) (node (node (lf 10182981046450943836164) (lf 981870486714236956) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 7010591510958326464662) (lf 8634103152771341254720) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15772459235) (lf 1103486373316771876) (lf 15772459235) (lf 15772459235)) (node (lf 3277119) (lf 12349423658) (lf 3277119) (lf 3277119))) (node (node (lf 86321998758028) (lf 8265096202707324796972) (lf 86321998758028) (lf 86321998758028)) (node (lf 55531042054213) (lf 15301640278) (lf 55531042054213) (lf 55531042054213)) (node (lf 1925227) (lf 1103500668712976446) (lf 1925227) (lf 1925227)) (lf 3506547)) (node (node (lf 3691372583) (lf 119852807929908) (lf 3691372583) (lf 3691372583)) (node (lf 16040714443) (lf 1103464381473275916) (lf 16040714443) (lf 16040714443)) (node (lf 958517) (lf 8191327221019652587528) (lf 958517) (lf 958517)) (lf 425991)))) (node (node (node (node (lf 1204359) (lf 1035933476740448320) (lf 1204359) (lf 1204359)) (node (lf 1333122667527847972) (lf 900819985864540214) (lf 1333122667527847972) (lf 1333122667527847972)) (node (lf 14698569875) (lf 1103500665357533196) (lf 14698569875) (lf 14698569875)) (node (lf 136905775456441) (lf 118756651761676) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 11611119757) (lf 1035913683047710748) (lf 11611119757) (lf 11611119757)) (node (lf 16040583343) (lf 136347495612474) (lf 16040583343) (lf 16040583343)) (node (lf 9224371956382669815962) (lf 1130500273828397082) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3375389) (lf 14898937888) (lf 3375389) (lf 3375389))) (node (node (lf 14563860629) (lf 819749693805723692) (lf 14563860629) (lf 14563860629)) (node (lf 35738356244535) (lf 119860189937736) (lf 35738356244535) (lf 35738356244535)) (node (lf 125909316706469) (lf 16443031590) (lf 125909316706469) (lf 125909316706469)) (node (lf 3375445) (lf 13154844740) (lf 3375445) (lf 3375445))) (node (node (lf 14966579351) (lf 125355869110316) (lf 14966579351) (lf 14966579351)) (node (lf 1646665) (lf 9150621013826612281444) (lf 1646665) (lf 1646665)) (node (lf 1648378493627121710) (lf 1130525565817438282) (lf 1648378493627121710) (lf 1648378493627121710)) (lf 85770966892555))) (node (node (node (lf 2483134469) (lf 123154362794070) (lf 2483134469) (lf 2483134469)) (node (lf 1053936882281627786) (lf 900819986804178998) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 1098997070630109380) (lf 134702523645972) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 1711434936395595868) (lf 1044936278552674324) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 1695879) (lf 864776894657544220) (lf 1695879) (lf 1695879)) (node (lf 3691405347) (lf 7822320312737077985344) (lf 3691405347) (lf 3691405347)) (node (lf 123710025195727) (lf 134701583253536) (lf 123710025195727) (lf 123710025195727)) (node (lf 3195179) (lf 1044936279626416164) (lf 3195179) (lf 3195179))) (node (node (lf 85231410240267290920763402) (lf 819749695953223724) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 864796144030826654) (lf 1053958868151484500) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1108016365787996386) (lf 1103500667370799146) (lf 1108016365787996386) (lf 1108016365787996386)) (node (lf 3277151) (lf 118760409858116) (lf 3277151) (lf 3277151))) (node (node (lf 11208532131) (lf 116553870164020) (lf 11208532131) (lf 11208532131)) (node (lf 1044953874296242312) (lf 1130488177992351752) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 974947) (lf 738665108095631368) (lf 974947) (lf 974947)) (lf 1116978477548142599))) (node (node (node (lf 73735) (lf 15301927012) (lf 73735) (lf 73735)) (node (lf 97318390292621) (lf 12214517814) (lf 97318390292621) (lf 97318390292621)) (node (lf 66526426882121) (lf 1130488178931875862) (lf 66526426882121) (lf 66526426882121)) (node (lf 3449251) (lf 1044936278686892054) (lf 3449251) (lf 3449251))) (node (node (lf 12013707411) (lf 105563585773596) (lf 12013707411) (lf 12013707411)) (node (lf 105015777091763) (lf 1026926274868330560) (lf 105015777091763) (lf 105015777091763)) (node (lf 15101313240) (lf 138004279394336) (lf 15101313240) (lf 15101313240)) (node (lf 3522869) (lf 972878685722574886) (lf 3522869) (lf 3522869))) (node (node (lf 51129505521691) (lf 864785692227010604) (lf 51129505521691) (lf 51129505521691)) (node (lf 1597507) (lf 128657088397396) (lf 1597507) (lf 1597507)) (node (lf 8121032777) (lf 138001461477438) (lf 8121032777) (lf 8121032777)) (lf 3539303)) (node (node (lf 6778429477) (lf 109956934729780) (lf 6778429477) (lf 6778429477)) (node (lf 13557596300) (lf 9127813128) (lf 13557596300) (lf 13557596300)) (node (lf 2023635) (lf 855785093397463048) (lf 2023635) (lf 2023635)) (lf 100059182432267))) (node (node (node (lf 1155211) (lf 8043555121041219354652) (lf 1155211) (lf 1155211)) (node (lf 7449485359) (lf 981890277923356730) (lf 7449485359) (lf 7449485359)) (node (lf 1794139) (lf 1130514567211335702) (lf 1794139) (lf 1794139)) (node (lf 3211535) (lf 747687700647411744) (lf 3211535) (lf 3211535))) (node (node (lf 10537312389) (lf 10469687324) (lf 10537312389) (lf 10537312389)) (node (lf 9076653869361651826838) (lf 128655746220096) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15504007363) (lf 16845668388) (lf 15504007363) (lf 15504007363)) (node (lf 3408193) (lf 8560262121186212380714) (lf 3408193) (lf 3408193))) (node (node (lf 103364630315148) (lf 116559775957036) (lf 103364630315148) (lf 103364630315148)) (node (lf 117111478853827) (lf 8412724223781565628506) (lf 117111478853827) (lf 117111478853827)) (node (lf 61030076604459) (lf 1130534361105285182) (lf 61030076604459) (lf 61030076604459)) (lf 3408249)) (node (node (lf 127005875298467) (lf 136347495612468) (lf 127005875298467) (lf 127005875298467)) (node (lf 184724396556360) (lf 134699569905676) (lf 184724396556360) (lf 184724396556360)) (node (lf 2023543) (lf 81373255860236) (lf 2023543) (lf 2023543)) (lf 900819990092513334))))) (node (node (node (node (node (lf 155653) (lf 116553870163979) (lf 155653) (lf 155653)) (node (lf 1035927981531652230) (lf 1026943867054456884) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1728595) (lf 1130494775330652172) (lf 1728595) (lf 1728595)) (node (lf 7986798647) (lf 101164465258508) (lf 7986798647) (lf 7986798647))) (node (node (lf 9887652997285959254020) (lf 9150359765465805717532) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 7449468967) (lf 12885426234) (lf 7449468967) (lf 7449468967)) (node (lf 52232909840411) (lf 1130531059885998102) (lf 52232909840411) (lf 52232909840411)) (node (lf 3227925) (lf 11140382752) (lf 3227925) (lf 3227925))) (node (node (lf 1237015) (lf 8412724189696705167388) (lf 1237015) (lf 1237015)) (node (lf 16711688377) (lf 8412670170690432434248) (lf 16711688377) (lf 16711688377)) (node (lf 59930162520133) (lf 1130525563267301412) (lf 59930162520133) (lf 59930162520133)) (node (lf 3342661) (lf 7969849220534656024624) (lf 3342661) (lf 3342661))) (node (node (lf 6375612447) (lf 11543429164) (lf 6375612447) (lf 6375612447)) (node (lf 14295834821) (lf 126458467762266) (lf 14295834821) (lf 14295834821)) (node (lf 131407411765419) (lf 16845979722) (lf 131407411765419) (lf 131407411765419)) (lf 3539321))) (node (node (node (lf 1597579) (lf 1008916276754251848) (lf 1597579) (lf 1597579)) (node (lf 58827831877675) (lf 1026920777309962294) (lf 58827831877675) (lf 58827831877675)) (node (lf 48933972254741) (lf 1130485979774369812) (lf 48933972254741) (lf 48933972254741)) (node (lf 1121531563521802424) (lf 828747003763834900) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 9961593105864873558022) (lf 7084369465202851627036) (lf 9961593105864873558022) (lf 9961593105864873558022)) (node (lf 11879702701) (lf 14630469690) (lf 11879702701) (lf 11879702701)) (node (lf 6510321693) (lf 16845586458) (lf 6510321693) (lf 6510321693)) (node (lf 3211553) (lf 7969741127546529169444) (lf 3211553) (lf 3211553))) (node (node (lf 14563844233) (lf 94563771777068) (lf 14563844233) (lf 14563844233)) (node (lf 34638576148527) (lf 8486529204579442917448) (lf 34638576148527) (lf 34638576148527)) (node (lf 1099004218327990436) (lf 1130525563401519142) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3539285) (lf 14899675230) (lf 3539285) (lf 3539285))) (node (node (lf 1297071879269629980) (lf 100059450884148) (lf 1297071879269629980) (lf 1297071879269629980)) (node (lf 7047159881) (lf 136354877866086) (lf 7047159881) (lf 7047159881)) (node (lf 16040911055) (lf 1103509466550960216) (lf 16040911055) (lf 16040911055)) (lf 774704900767711243))) (node (node (node (lf 9463472261) (lf 14630838362) (lf 9463472261) (lf 9463472261)) (node (lf 24741897609229) (lf 109963377180726) (lf 24741897609229) (lf 24741897609229)) (node (lf 52232641470487) (lf 16442884116) (lf 52232641470487) (lf 52232641470487)) (node (lf 3187075) (lf 127553281785876) (lf 3187075) (lf 3187075))) (node (node (lf 9731940489) (lf 1026906483658801180) (lf 9731940489) (lf 9731940489)) (node (lf 11363716796102272647188) (lf 109964048269376) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 1008928926708908190) (lf 134702925594656) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3375405) (lf 118758262374436) (lf 3375405) (lf 3375405))) (node (node (lf 120407194837147) (lf 100067101294636) (lf 120407194837147) (lf 120407194837147)) (node (lf 175926223028256) (lf 119860995244116) (lf 175926223028256) (lf 175926223028256)) (node (lf 1108016365720846502) (lf 1130534359763107882) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3490145) (lf 127558247841886) (lf 3490145) (lf 3490145))) (node (node (lf 12013854883) (lf 126450682773556) (lf 12013854883) (lf 12013854883)) (node (lf 58829979607107) (lf 1130494775062216712) (lf 58829979607107) (lf 58829979607107)) (node (lf 811091) (lf 90169080578056) (lf 811091) (lf 811091)) (lf 94567060111404))) (node (node (node (lf 1368199) (lf 15704580202) (lf 1368199) (lf 1368199)) (node (lf 103915728511117) (lf 8486511180285328752694) (lf 103915728511117) (lf 103915728511117)) (node (lf 123709622493385) (lf 1103473178237517846) (lf 123709622493385) (lf 123709622493385)) (node (lf 3211529) (lf 122055857782806) (lf 3211529) (lf 3211529))) (node (node (lf 7748434236364146507923) (lf 109961632350236) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 135802505339063) (lf 8486484164185122619456) (lf 135802505339063) (lf 135802505339063)) (node (lf 1859683) (lf 1103475378200330276) (lf 1859683) (lf 1859683)) (node (lf 3359035) (lf 122056931524646) (lf 3359035) (lf 3359035))) (node (node (lf 51129237020685) (lf 105564659515436) (lf 51129237020685) (lf 51129237020685)) (node (lf 14161633475) (lf 1026943867054456918) (lf 14161633475) (lf 14161633475)) (node (lf 15638257865) (lf 134704671424600) (lf 15638257865) (lf 15638257865)) (lf 3162479)) (node (node (lf 94569074278532) (lf 116554004594740) (lf 94569074278532) (lf 94569074278532)) (node (lf 647243) (lf 1130525561388253192) (lf 647243) (lf 647243)) (node (lf 1859795) (lf 104462731952136) (lf 1859795) (lf 1859795)) (lf 116557292929076)))) (node (node (node (node (lf 548899) (lf 125351036928011) (lf 548899) (lf 548899)) (node (lf 3288653833) (lf 1035953265466703924) (lf 3288653833) (lf 3288653833)) (node (lf 5839151171) (lf 134702523580428) (lf 5839151171) (lf 5839151171)) (node (lf 16577781943) (lf 7969732107153134878732) (lf 16577781943) (lf 16577781943))) (node (node (lf 9731940485) (lf 864776894657495068) (lf 9731940485) (lf 9731940485)) (node (lf 12819243183) (lf 1026937269984591930) (lf 12819243183) (lf 12819243183)) (node (lf 122610245066955) (lf 137999044313114) (lf 122610245066955) (lf 122610245066955)) (node (lf 3227927) (lf 1507360) (lf 3227927) (lf 3227927))) (node (node (lf 10256777044239291965446) (lf 8486529180390187106332) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 11585104751532957909018) (lf 981894675970048072) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 59930162274341) (lf 1103475378334548006) (lf 59930162274341) (lf 59930162274341)) (node (lf 3244363) (lf 127555160834096) (lf 3244363) (lf 3244363))) (node (node (lf 4228112407) (lf 8412724198492798189612) (lf 4228112407) (lf 4228112407)) (node (lf 117111478853765) (lf 8634103170363527299168) (lf 117111478853765) (lf 117111478853765)) (node (lf 1126029114627145898) (lf 16443490398) (lf 1126029114627145898) (lf 1126029114627145898)) (lf 3391869))) (node (node (node (lf 7158066364012550996100) (lf 116557292945492) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 90068884532267570048622602) (lf 7379562420672666271798) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 102762974708232082422267924) (lf 1103472078591655956) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 1007723) (lf 972858889278324756) (lf 1007723) (lf 1007723))) (node (node (lf 1433745) (lf 8043600157037493141532) (lf 1433745) (lf 1433745)) (node (lf 12953460881) (lf 15033172026) (lf 12953460881) (lf 12953460881)) (node (lf 53332690034775) (lf 1130525562596212762) (lf 53332690034775) (lf 53332690034775)) (node (lf 3326241) (lf 828759099465662500) (lf 3326241) (lf 3326241))) (node (node (lf 118757323341960) (lf 1035922479140732972) (lf 118757323341960) (lf 118757323341960)) (node (lf 11732412989545260630046) (lf 126457259802696) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 108203214782563847118798886) (lf 1130500274902138922) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3490135) (lf 107764890763326) (lf 3490135) (lf 3490135))) (node (node (lf 1297089473536073756) (lf 981884780365135924) (lf 1297089473536073756) (lf 1297089473536073756)) (node (lf 128107668906181) (lf 138002266234954) (lf 128107668906181) (lf 128107668906181)) (node (lf 16040927409) (lf 1130531064717836382) (lf 16040927409) (lf 16040927409)) (lf 954848891969896476))) (node (node (node (lf 10000375941) (lf 1035951068658057312) (lf 10000375941) (lf 10000375941)) (node (lf 11068262641749675245580) (lf 8412670160794827784246) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 12618104419557713788950) (lf 1103500665894404116) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 3252619) (lf 828752501456273430) (lf 3252619) (lf 3252619))) (node (node (lf 1543675923) (lf 7822284264148849655836) (lf 1543675923) (lf 1543675923)) (node (lf 30239992635415) (lf 8412670166292385923136) (lf 30239992635415) (lf 30239992635415)) (node (lf 6510338137) (lf 2056224) (lf 6510338137) (lf 6510338137)) (node (lf 3178801) (lf 8560262117887677497380) (lf 3178801) (lf 3178801))) (node (node (lf 8043492070650799079562) (lf 94563771826220) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 106115691389105) (lf 123159530176596) (lf 106115691389105) (lf 106115691389105)) (node (lf 7047274597) (lf 16845766704) (lf 7047274597) (lf 7047274597)) (lf 3424613)) (node (node (lf 8338730055520019054755) (lf 105558888153140) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 15772278987) (lf 1130500272620437512) (lf 15772278987) (lf 15772278987)) (node (lf 2023669) (lf 91268592222216) (lf 2023669) (lf 2023669)) (lf 900814492534374444))) (node (node (node (lf 13490069641) (lf 774704901304713244) (lf 13490069641) (lf 13490069641)) (node (lf 846773498580123788) (lf 8634103147273783115830) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 14564368585) (lf 1130500273559961622) (lf 14564368585) (lf 14564368585)) (node (lf 3178765) (lf 828759098794573850) (lf 3178765) (lf 3178765))) (node (node (lf 46732801122323) (lf 8634031075386093895708) (lf 46732801122323) (lf 46732801122323)) (node (lf 105015642742935) (lf 8634085138372831739968) (lf 105015642742935) (lf 105015642742935)) (node (lf 7181459523) (lf 134702523777060) (lf 7181459523) (lf 7181459523)) (node (lf 3506491) (lf 8560289140584953397286) (lf 3506491) (lf 3506491))) (node (node (lf 86322065875085) (lf 9150485875051465343020) (lf 86322065875085) (lf 86322065875085)) (node (lf 46734143692867) (lf 1035953265466703958) (lf 46734143692867) (lf 46734143692867)) (node (lf 136904835899593) (lf 138004280049768) (lf 136904835899593) (lf 136904835899593)) (lf 3359091)) (node (node (lf 125355869642884) (lf 1035944469373550644) (lf 125355869642884) (lf 125355869642884)) (node (lf 7449731147) (lf 1130534357481406472) (lf 7449731147) (lf 7449731147)) (node (lf 991349) (lf 118756383326216) (lf 991349) (lf 991349)) (lf 125351036878859)))) (node (node (node (node (lf 1204357) (lf 475147) (lf 1204357) (lf 1204357)) (node (lf 7046832165) (lf 15704342580) (lf 7046832165) (lf 7046832165)) (node (lf 14295916739) (lf 16442818572) (lf 14295916739) (lf 14295916739)) (node (lf 1693419988264583272) (lf 7969786150348663422988) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 95118293049477) (lf 981870486713958428) (lf 95118293049477) (lf 95118293049477)) (node (lf 16040452267) (lf 14227767354) (lf 16040452267) (lf 16040452267)) (node (lf 1126021967331868826) (lf 1130494776270176282) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3195163) (lf 999903577189629984) (lf 3195163) (lf 3195163))) (node (node (lf 819742003734659206) (lf 126454307012636) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12684992669) (lf 1117002666804428872) (lf 12684992669) (lf 12684992669)) (node (lf 107598678076771388835266596) (lf 134702523793446) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3244369) (lf 972881985465417790) (lf 3244369) (lf 3244369))) (node (node (lf 12819095707) (lf 123156845821996) (lf 12819095707) (lf 12819095707)) (node (lf 15369543813) (lf 9150639026026098540640) (lf 15369543813) (lf 15369543813)) (node (lf 1957999) (lf 16443621486) (lf 1957999) (lf 1957999)) (lf 3506557))) (node (node (node (lf 2483101701) (lf 1117009263874179083) (lf 2483101701) (lf 2483101701)) (node (lf 783720904639398026) (lf 8486367065097252634678) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 119311307530389) (lf 1130496974890811412) (lf 119311307530389) (lf 119311307530389)) (node (lf 2056411) (lf 96766955749396) (lf 2056411) (lf 2056411))) (node (node (lf 1695883) (lf 8633895967397272535068) (lf 1695883) (lf 1695883)) (node (lf 3959857203) (lf 15435874362) (lf 3959857203) (lf 3959857203)) (node (lf 53332690001951) (lf 137999715434528) (lf 53332690001951) (lf 53332690001951)) (node (lf 3457321) (lf 12349374500) (lf 3457321) (lf 3457321))) (node (node (lf 118759605043336) (lf 7084369473998944649260) (lf 118759605043336) (lf 118759605043336)) (node (lf 105565935550638) (lf 1008922871206690900) (lf 105565935550638) (lf 105565935550638)) (node (lf 131407277777063) (lf 16443064362) (lf 131407277777063) (lf 131407277777063)) (node (lf 3490139) (lf 127556100358206) (lf 3490139) (lf 3490139))) (node (node (lf 2886000675) (lf 1116992771199516724) (lf 2886000675) (lf 2886000675)) (node (lf 127557845983428) (lf 1130484879457419272) (lf 127557845983428) (lf 127557845983428)) (node (lf 15973810352) (lf 81372987424776) (lf 15973810352) (lf 15973810352)) (lf 1026906483658555403))) (node (node (node (lf 13221666949) (lf 1117018060974129252) (lf 13221666949) (lf 13221666949)) (node (lf 11068532859376786243596) (lf 116560447045686) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 66526426882133) (lf 1103512760522489876) (lf 66526426882133) (lf 66526426882133)) (node (lf 3318163) (lf 96767089967126) (lf 3318163) (lf 3318163))) (node (node (lf 3422740499) (lf 8412580074508629049372) (lf 3422740499) (lf 3422740499)) (node (lf 11437512784544503578662) (lf 116561118134336) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 6510321697) (lf 134705073340448) (lf 6510321697) (lf 6510321697)) (node (lf 3424565) (lf 7969786164642314584102) (lf 3424565) (lf 3424565))) (node (node (lf 1286173) (lf 1116987273641410604) (lf 1286173) (lf 1286173)) (node (lf 106115624304816) (lf 125358553464916) (lf 106115624304816) (lf 106115624304816)) (node (lf 66527500738633) (lf 1130525564072607792) (lf 66527500738633) (lf 66527500738633)) (lf 3359079)) (node (node (lf 3557138469) (lf 1035933474257109044) (lf 3557138469) (lf 3557138469)) (node (lf 8634058124478159274122) (lf 1103489669972656136) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 2007219) (lf 828759097586614280) (lf 2007219) (lf 2007219)) (lf 11543085063))) (node (node (node (lf 221195) (lf 7379472334386467536924) (lf 221195) (lf 221195)) (node (lf 3288719403) (lf 136351656640566) (lf 3288719403) (lf 3288719403)) (node (lf 16711950553) (lf 1103489670912180246) (lf 16711950553) (lf 16711950553)) (node (lf 3293453) (lf 118757591285786) (lf 3293453) (lf 3293453))) (node (node (lf 10537312403) (lf 1008892084881113116) (lf 10537312403) (lf 10537312403)) (node (lf 9076653869361651925158) (lf 125357211287616) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15369789635) (lf 1130507971080994852) (lf 15369789635) (lf 15369789635)) (node (lf 3309887) (lf 972878685991010346) (lf 3309887) (lf 3309887))) (node (node (lf 103364630364308) (lf 8412670155297269645356) (lf 103364630364308) (lf 103364630364308)) (node (lf 11953868501719538221060) (lf 15435874390) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 61030211084331) (lf 1130522266477199422) (lf 61030211084331) (lf 61030211084331)) (lf 3539315)) (node (node (lf 6912598055) (lf 123151745466420) (lf 6912598055) (lf 6912598055)) (node (lf 16040845519) (lf 1130485979237498892) (lf 16040845519) (lf 16040845519)) (node (lf 2040053) (lf 8560262102494514708488) (lf 2040053) (lf 2040053)) (lf 1105972)))) (node (node (node (node (lf 1335431) (lf 1116998269764829248) (lf 1335431) (lf 1335431)) (node (lf 1333122666856742920) (lf 954863182198292534) (lf 1333122666856742920) (lf 1333122666856742920)) (node (lf 981901281160872082) (lf 1103503963892465676) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 136905775325369) (lf 122055186694156) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 6346382602072256233604) (lf 1053928081825628188) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1450033) (lf 704570) (lf 1450033) (lf 1450033)) (node (lf 6510321755) (lf 138001058578458) (lf 6510321755) (lf 6510321755)) (node (lf 3391773) (lf 15570108448) (lf 3391773) (lf 3391773))) (node (node (lf 12416376969) (lf 94561892728876) (lf 12416376969) (lf 12416376969)) (node (lf 35738356244527) (lf 8486511190180933402696) (lf 35738356244527) (lf 35738356244527)) (node (lf 128108474179749) (lf 16845684774) (lf 128108474179749) (lf 128108474179749)) (node (lf 3391829) (lf 972885284000301124) (lf 3391829) (lf 3391829))) (node (node (lf 14966841503) (lf 8634112148975479734316) (lf 14966841503) (lf 14966841503)) (node (lf 5973286981) (lf 126459138850916) (lf 5973286981) (lf 5973286981)) (node (lf 1648378493358686254) (lf 1130531063375659082) (lf 1648378493358686254) (lf 1648378493358686254)) (lf 9328607239))) (node (node (node (lf 4630618117) (lf 1106006) (lf 4630618117) (lf 4630618117)) (node (lf 1053937981793255562) (lf 8265042165009354391606) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 1098997070630109332) (lf 138001058529300) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 2056381) (lf 107762072190996) (lf 2056381) (lf 2056381))) (node (node (lf 1433759) (lf 900805692213379100) (lf 1433759) (lf 1433759)) (node (lf 12282388643) (lf 900825484362317888) (lf 12282388643) (lf 12282388643)) (node (lf 123710025195679) (lf 138000118136864) (lf 123710025195679) (lf 123710025195679)) (node (lf 3244331) (lf 1071957877390688292) (lf 3244331) (lf 3244331))) (node (node (lf 85232590831888008332066826) (lf 8264961094718503436332) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 105015575691422) (lf 1117009263874195540) (lf 105015575691422) (lf 105015575691422)) (node (lf 9076870068535266394278) (lf 1130522265135022122) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3318163) (lf 122058944790596) (lf 3318163) (lf 3318163))) (node (node (lf 11476967587) (lf 5771837492) (lf 11476967587) (lf 11476967587)) (node (lf 127557845983368) (lf 137997836353544) (lf 127557845983368) (lf 127557845983368)) (node (lf 974931) (lf 747672307484590088) (lf 974931) (lf 974931)) (lf 1116978478555529244))) (node (node (node (lf 188423) (lf 15436144742) (lf 188423) (lf 188423)) (node (lf 95119232770189) (lf 8265123229802647207990) (lf 95119232770189) (lf 95119232770189)) (node (lf 53332287332425) (lf 134700240994326) (lf 53332287332425) (lf 53332287332425)) (node (lf 3514795) (lf 104463671476246) (lf 3514795) (lf 3514795))) (node (node (lf 14161191059) (lf 7822320292945868685340) (lf 14161191059) (lf 14161191059)) (node (lf 101717107957927) (lf 1053947873035206720) (lf 101717107957927) (lf 101717107957927)) (node (lf 15101313240) (lf 134706147213344) (lf 15101313240) (lf 15101313240)) (node (lf 3359031) (lf 1044936279760633894) (lf 3359031) (lf 3359031))) (node (node (lf 15944730714125) (lf 8265006130714777223212) (lf 15944730714125) (lf 15944730714125)) (node (lf 5570601027) (lf 136353669906516) (lf 5570601027) (lf 5570601027)) (node (lf 15638257893) (lf 134703329247300) (lf 15638257893) (lf 15638257893)) (lf 3359083)) (node (node (lf 29140078338053) (lf 981894675969933364) (lf 29140078338053) (lf 29140078338053)) (node (lf 1654924) (lf 16845438984) (lf 1654924) (lf 1654924)) (node (lf 2023603) (lf 882806691161735176) (lf 2023603) (lf 2023603)) (lf 105557411659783))) (node (node (node (lf 1269899) (lf 8264916049926136627228) (lf 1269899) (lf 1269899)) (node (lf 3154468903) (lf 1008911876090232890) (lf 3154468903) (lf 3154468903)) (node (lf 52233044189211) (lf 1103500666028621846) (lf 52233044189211) (lf 52233044189211)) (node (lf 3244303) (lf 101166075904032) (lf 3244303) (lf 3244303))) (node (node (lf 14295474325) (lf 8265123215508996046876) (lf 14295474325) (lf 14295474325)) (node (lf 9076653868811560468630) (lf 136352327729216) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15504007331) (lf 1103492970386636836) (lf 15504007331) (lf 15504007331)) (node (lf 3440961) (lf 855785096081817648) (lf 3440961) (lf 3440961))) (node (node (lf 1302559) (lf 1008900880974135340) (lf 1302559) (lf 1302559)) (node (lf 125907571876035) (lf 9150593986731289870426) (lf 125907571876035) (lf 125907571876035)) (node (lf 109412288176133265261609034) (lf 16443277380) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (lf 3424633)) (node (node (lf 127005875364007) (lf 704564) (lf 127005875364007) (lf 127005875364007)) (node (lf 22549217352) (lf 137998104789004) (lf 22549217352) (lf 22549217352)) (node (lf 8121147495) (lf 82472767504396) (lf 8121147495) (lf 8121147495)) (lf 1008906381149601846))))) (node (node (node (node (node (lf 286725) (lf 5771837451) (lf 286725) (lf 286725)) (node (lf 3288653861) (lf 1035951066443415604) (lf 3288653861) (lf 3288653861)) (node (lf 5839167571) (lf 1103475376589717516) (lf 5839167571) (lf 5839167571)) (node (lf 7986667575) (lf 9395503116) (lf 7986667575) (lf 7986667575))) (node (node (lf 1206980094170578948) (lf 94568469331996) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 7449600047) (lf 981894675969933370) (lf 7449600047) (lf 7449600047)) (node (lf 104576584825608357357961290) (lf 1103512760656707606) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3277077) (lf 1044926379994693664) (lf 3277077) (lf 3277077))) (node (node (lf 10256632915856606773254) (lf 8486511165991677591580) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 136352328261814) (lf 8486457146985404858440) (lf 136352328261814) (lf 136352328261814)) (node (lf 59930162520101) (lf 1130531060825522212) (lf 59930162520101) (lf 59930162520101)) (node (lf 3457353) (lf 107763951239216) (lf 3457353) (lf 3457353))) (node (node (lf 2080595991) (lf 8265123224305089069100) (lf 2080595991) (lf 2080595991)) (node (lf 15369576645) (lf 128657491050586) (lf 15369576645) (lf 15369576645)) (node (lf 1126030764498763978) (lf 14496473176) (lf 1126030764498763978) (lf 1126030764498763978)) (lf 3187075))) (node (node (node (lf 1335443) (lf 1035937874518523976) (lf 1335443) (lf 1335443)) (node (lf 58827831894059) (lf 1053942375476838454) (lf 58827831894059) (lf 58827831894059)) (node (lf 51132995510293) (lf 1130488178797658132) (lf 51132995510293) (lf 51132995510293)) (node (lf 9187586568371679461560) (lf 84672327663636) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 1187979) (lf 7379517370382741323804) (lf 1187979) (lf 1187979)) (node (lf 12953460911) (lf 1026943867054456890) (lf 12953460911) (lf 12953460911)) (node (lf 6241820701) (lf 1130514567479771162) (lf 6241820701) (lf 6241820701)) (node (lf 3244321) (lf 8191102056431446442020) (lf 3244321) (lf 3244321))) (node (node (lf 14564139157) (lf 981879282806980652) (lf 14564139157) (lf 14564139157)) (node (lf 96111964126363120197550110) (lf 9150611991234194735176) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1099005867796758692) (lf 1130531060959739942) (lf 1099005867796758692) (lf 1099005867796758692)) (node (lf 3359063) (lf 15570763880) (lf 3359063) (lf 3359063))) (node (node (lf 1297089471455674396) (lf 864791188308672564) (lf 1297089471455674396) (lf 1297089471455674396)) (node (lf 5973286921) (lf 136355146301546) (lf 5973286921) (lf 5973286921)) (node (lf 16040911023) (lf 1044953869060997208) (lf 16040911023) (lf 16040911023)) (lf 85770967089180))) (node (node (node (lf 10000343173) (lf 14630469643) (lf 10000343173) (lf 10000343173)) (node (lf 59926403964965) (lf 954863182332723254) (lf 59926403964965) (lf 59926403964965)) (node (lf 65427317907479) (lf 16845537300) (lf 65427317907479) (lf 65427317907479)) (node (lf 3195139) (lf 130851816718356) (lf 3195139) (lf 3195139))) (node (node (lf 11879456909) (lf 1053928081825677340) (lf 11879456909) (lf 11879456909)) (node (lf 1387172460461588500) (lf 954868679890862144) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 123160269275294) (lf 138001460477984) (lf 123160269275294) (lf 123160269275294)) (node (lf 3391789) (lf 122056797306916) (lf 3391789) (lf 3391789))) (node (node (lf 120407060603027) (lf 864785690750566444) (lf 120407060603027) (lf 120407060603027)) (node (lf 175926222913568) (lf 8412724220483030745172) (lf 175926222913568) (lf 175926222913568)) (node (lf 1908841) (lf 138001058758704) (lf 1908841) (lf 1908841)) (node (lf 3514795) (lf 8560289168072744091736) (lf 3514795) (lf 3514795))) (node (node (lf 15235080355) (lf 475188) (lf 15235080355) (lf 15235080355)) (node (lf 12175256455500754599946) (lf 1103475376321282056) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 811059) (lf 7969732104954111623176) (lf 811059) (lf 811059)) (lf 94561490010123))) (node (node (node (lf 1122313) (lf 15704342539) (lf 1122313) (lf 1122313)) (node (lf 103915460010125) (lf 9150593966940080570422) (lf 103915460010125) (lf 103915460010125)) (node (lf 136904298930389) (lf 1130494776001740822) (lf 136904298930389) (lf 136904298930389)) (node (lf 3227913) (lf 101165404782618) (lf 3227913) (lf 3227913))) (node (node (lf 1220629) (lf 8043735265026314502172) (lf 1220629) (lf 1220629)) (node (lf 101717107859607) (lf 119859653066816) (lf 101717107859607) (lf 101717107859607)) (node (lf 6913040483) (lf 1130496975964553252) (lf 6913040483) (lf 6913040483)) (node (lf 3391803) (lf 127554489745446) (lf 3391803) (lf 3391803))) (node (node (lf 10478164982626875818004) (lf 7822320301741961707564) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 15235375299) (lf 1053965465221333078) (lf 15235375299) (lf 15235375299)) (node (lf 136904835915977) (lf 134705074077790) (lf 136904835915977) (lf 136904835915977)) (lf 3285391)) (node (node (lf 125355869642914) (lf 981901273039798324) (lf 125355869642914) (lf 125355869642914)) (node (lf 778319) (lf 1103509461182251016) (lf 778319) (lf 778319)) (node (lf 1859763) (lf 8191210127429340741640) (lf 1859763) (lf 1859763)) (lf 116553870114827)))) (node (node (node (node (lf 77978150488493595035746308) (lf 128649974464519) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 7046832167) (lf 1117018059967332404) (lf 7046832167) (lf 7046832167)) (node (lf 5839151123) (lf 138001058463756) (lf 5839151123) (lf 5839151123)) (node (lf 136356019617974) (lf 91268860657676) (lf 136356019617974) (lf 136356019617974))) (node (node (lf 95118293082253) (lf 900805692213329948) (lf 95118293082253) (lf 95118293082253)) (node (lf 16040468655) (lf 1035944469373550650) (lf 16040468655) (lf 16040468655)) (node (lf 122610245001371) (lf 1103472078994309146) (lf 122610245001371) (lf 122610245001371)) (node (lf 3277079) (lf 118759604551712) (lf 3277079) (lf 3277079))) (node (node (lf 10671546515) (lf 8634103132980131954716) (lf 10671546515) (lf 10671546515)) (node (lf 11585104749883086422042) (lf 1008916274136924232) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 107598678076773038304280644) (lf 1130496976098770982) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3342667) (lf 8191327243009885143088) (lf 3342667) (lf 3342667))) (node (node (lf 6375596055) (lf 8486511174787770613804) (lf 6375596055) (lf 6375596055)) (node (lf 125907571875973) (lf 9150612004428334268512) (lf 125907571875973) (lf 125907571875973)) (node (lf 7315742821) (lf 16846143582) (lf 7315742821) (lf 7315742821)) (lf 3416479))) (node (node (node (lf 1089541) (lf 116554004594699) (lf 1089541) (lf 1089541)) (node (lf 90068884532267569981440010) (lf 7822284278442500816950) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 102762974726246480931749908) (lf 1130493676355878932) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1007707) (lf 828752501322055700) (lf 1007707) (lf 1007707))) (node (node (lf 1695889) (lf 8264961085922410414108) (lf 1695889) (lf 1695889)) (node (lf 864788446912544912) (lf 1053967664244621370) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 53332690034767) (lf 1130531060154433562) (lf 53332690034767) (lf 53332690034767)) (node (lf 3227943) (lf 96768029491236) (lf 3227943) (lf 3227943))) (node (node (lf 118759605059732) (lf 1116987273641361452) (lf 118759605059732) (lf 118759605059732)) (node (lf 106115691372719) (lf 128656283091016) (lf 106115691372719) (lf 106115691372719)) (node (lf 13208400238713586335782) (lf 134702523826218) (lf 13208400238713586335782) (lf 13208400238713586335782)) (node (lf 3359067) (lf 8191237178713918963774) (lf 3359067) (lf 3359067))) (node (node (lf 1335331) (lf 1008906378532012084) (lf 1335331) (lf 1335331)) (node (lf 119310502109321) (lf 1103458883646619656) (lf 119310502109321) (lf 119310502109321)) (node (lf 1949928) (lf 1130534363252768862) (lf 1949928) (lf 1949928)) (lf 85770967367708))) (node (node (node (lf 11074117765) (lf 1117015861950873696) (lf 11074117765) (lf 11074117765)) (node (lf 11068532859376786292772) (lf 8486457137089800208438) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 1777753) (lf 1130522263658627092) (lf 1777753) (lf 1777753)) (node (lf 3260675) (lf 91269531746326) (lf 3260675) (lf 3260675))) (node (node (lf 1812111379) (lf 864776896133988380) (lf 1812111379) (lf 1812111379)) (node (lf 34638307581975) (lf 8486457142587358347328) (lf 34638307581975) (lf 34638307581975)) (node (lf 53332690018337) (lf 138002265882656) (lf 53332690018337) (lf 53332690018337)) (node (lf 3309873) (lf 8560289139485441769508) (lf 3309873) (lf 3309873))) (node (node (lf 981871590655615114) (lf 981879282807029804) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 106115557171377) (lf 8486529211176512684116) (lf 106115557171377) (lf 106115557171377)) (node (lf 66527500755017) (lf 1130514568956166192) (lf 66527500755017) (lf 66527500755017)) (lf 3457381)) (node (node (lf 1351717) (lf 981890277923356724) (lf 1351717) (lf 1351717)) (node (lf 14698504387) (lf 134702523547656) (lf 14698504387) (lf 14698504387)) (node (lf 2056437) (lf 7969741112153366380552) (lf 2056437) (lf 2056437)) (lf 1008900883591462956))) (node (node (node (lf 900799099506311300) (lf 6715389547731715719196) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 846771849111306380) (lf 125356540198966) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 16711885013) (lf 138001058545686) (lf 16711885013) (lf 16711885013)) (node (lf 3195149) (lf 7969786158045244817434) (lf 3195149) (lf 3195149))) (node (node (lf 46732801187861) (lf 9150539909450900865052) (lf 46732801187861) (lf 46732801187861)) (node (lf 135802505322663) (lf 9150593972437638709312) (lf 135802505322663) (lf 135802505322663)) (node (lf 7181459491) (lf 101166076616740) (lf 7181459491) (lf 7181459491)) (node (lf 3522875) (lf 828759099868315690) (lf 3522875) (lf 3522875))) (node (node (lf 103914386186381) (lf 109962706092076) (lf 103914386186381) (lf 103914386186381)) (node (lf 55530236715075) (lf 1053967664244621398) (lf 55530236715075) (lf 55530236715075)) (node (lf 16712016073) (lf 16845881406) (lf 16712016073) (lf 16712016073)) (lf 3391859)) (node (node (lf 1368103) (lf 1117009263874179124) (lf 1368103) (lf 1368103)) (node (lf 7449862223) (lf 1103463281961631756) (lf 7449862223) (lf 7449862223)) (node (lf 958565) (lf 122054918258696) (lf 958565) (lf 958565)) (lf 136348502523956)))) (node (node (node (node (lf 1335429) (lf 105562176667712) (lf 1335429) (lf 1335429)) (node (lf 7046733833) (lf 16643981364) (lf 7046733833) (lf 7046733833)) (node (lf 14295916691) (lf 16845471756) (lf 14295916691) (lf 14295916691)) (node (lf 1693419988264583256) (lf 855785093665898508) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 10537246853) (lf 1008892084880834588) (lf 10537246853) (lf 10537246853)) (node (lf 12819226791) (lf 123151745466426) (lf 12819226791) (lf 12819226791)) (node (lf 1126021967331803290) (lf 1103475377529241626) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3244315) (lf 13153894432) (lf 3244315) (lf 3244315))) (node (node (lf 10134659209) (lf 128653330300956) (lf 10134659209) (lf 10134659209)) (node (lf 105565801250972) (lf 13422477384) (lf 105565801250972) (lf 105565801250972)) (node (lf 107598678076773038304034852) (lf 138001058676774) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3342673) (lf 999903583229689918) (lf 3342673) (lf 3342673))) (node (node (lf 14966579355) (lf 8486529189186280128556) (lf 14966579355) (lf 14966579355)) (node (lf 125908377182341) (lf 128657893703776) (lf 125908377182341) (lf 125908377182341)) (node (lf 61030076833871) (lf 16846274670) (lf 61030076833871) (lf 61030076833871)) (lf 3539325))) (node (node (node (lf 4630585349) (lf 14228185172) (lf 4630585349) (lf 4630585349)) (node (lf 8633859947400709554314) (lf 105565330604086) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 117112149942421) (lf 1103478675661520916) (lf 117112149942421) (lf 117112149942421)) (node (lf 1007725) (lf 12349243412) (lf 1007725) (lf 1007725))) (node (node (lf 1302663) (lf 9150404801462079504412) (lf 1302663) (lf 1302663)) (node (lf 3557187603) (lf 15704342586) (lf 3557187603) (lf 3557187603)) (node (lf 52232909938767) (lf 134701314785312) (lf 52232909938767) (lf 52232909938767)) (node (lf 3522857) (lf 972878685588357156) (lf 3522857) (lf 3522857))) (node (node (lf 1269787) (lf 7379517379178834346028) (lf 1269787) (lf 1269787)) (node (lf 105565935550622) (lf 1026937269984608340) (lf 105565935550622) (lf 105565935550622)) (node (lf 131407143526567) (lf 16845717546) (lf 131407143526567) (lf 131407143526567)) (node (lf 3539291) (lf 8191327250706466537534) (lf 3539291) (lf 3539291))) (node (node (lf 3422871587) (lf 12214255668) (lf 3422871587) (lf 3422871587)) (node (lf 118760746287240) (lf 1103464381204840456) (lf 118760746287240) (lf 118760746287240)) (node (lf 1900720) (lf 82472499068936) (lf 1900720) (lf 1900720)) (lf 1053928083772227612))) (node (node (node (lf 13221798021) (lf 1117018059967332363) (lf 13221798021) (lf 13221798021)) (node (lf 97318390292645) (lf 1008906378532274230) (lf 97318390292645) (lf 97318390292645)) (node (lf 53332287348809) (lf 1130534358286712852) (lf 53332287348809) (lf 53332287348809)) (node (lf 3326211) (lf 12349259798) (lf 3326211) (lf 3326211))) (node (node (lf 10134659219) (lf 8486367050803601473564) (lf 10134659219) (lf 10134659219)) (node (lf 11437512784544503578646) (lf 981890277923536960) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 6510288929) (lf 138003608223776) (lf 6510288929) (lf 6510288929)) (node (lf 3473717) (lf 855785095410728998) (lf 3473717) (lf 3473717))) (node (node (lf 18143888236565) (lf 11543199788) (lf 18143888236565) (lf 18143888236565)) (node (lf 106115624272048) (lf 126458065109076) (lf 106115624272048) (lf 106115624272048)) (node (lf 8121032805) (lf 1130534360165761072) (lf 8121032805) (lf 8121032805)) (lf 3408231)) (node (node (lf 6778363941) (lf 1053947873035026484) (lf 6778363941) (lf 6778363941)) (node (lf 13624713357) (lf 9127763976) (lf 13624713357) (lf 13624713357)) (node (lf 2056439) (lf 96766150443016) (lf 2056439) (lf 2056439)) (lf 11543830572))) (node (node (node (lf 352267) (lf 7822194192156302082076) (lf 352267) (lf 352267)) (node (lf 3288719399) (lf 900825483422728250) (lf 3288719399) (lf 3288719399)) (node (lf 16711885001) (lf 16442900502) (lf 16711885001) (lf 16711885001)) (node (lf 3326221) (lf 122056126218266) (lf 3326221) (lf 3326221))) (node (node (lf 14295408787) (lf 1035913683047989276) (lf 14295408787) (lf 14295408787)) (node (lf 9076653869361651925142) (lf 8634112159970596012096) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15369789603) (lf 1103489671851704356) (lf 15369789603) (lf 15369789603)) (node (lf 3350935) (lf 7969849217236121141290) (lf 3350935) (lf 3350935))) (node (node (lf 103364630364300) (lf 8634031084182186917932) (lf 103364630364300) (lf 103364630364300)) (node (lf 11953940559313576148996) (lf 15704342614) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 59930565173323) (lf 1130525565012131902) (lf 59930565173323) (lf 59930565173323)) (lf 3252619)) (node (node (lf 6912663591) (lf 125351037157428) (lf 6912663591) (lf 6912663591)) (node (lf 130856783569098) (lf 1103466580496564236) (lf 130856783569098) (lf 130856783569098)) (node (lf 2007269) (lf 8560289124092278980616) (lf 2007269) (lf 2007269)) (lf 425995)))) (node (node (node (node (lf 1597575) (lf 12886007872) (lf 1597575) (lf 1597575)) (node (lf 1333122667527831560) (lf 100061329965110) (lf 1333122667527831560) (lf 1333122667527831560)) (node (lf 1744981) (lf 1130525561656688652) (lf 1744981) (lf 1744981)) (node (lf 136904835801273) (lf 8191327223218675843084) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 647179) (lf 1116978477548339228) (lf 647179) (lf 647179)) (node (lf 4362477615) (lf 1008926169741606970) (lf 4362477615) (lf 4362477615)) (node (lf 6241869909) (lf 1103486372645683226) (lf 6241869909) (lf 6241869909)) (node (lf 3490077) (lf 999917870841004064) (lf 3490077) (lf 3490077))) (node (node (lf 14563860617) (lf 864785690750517292) (lf 14563860617) (lf 14563860617)) (node (lf 35738356244511) (lf 8634085142770878251080) (lf 35738356244511) (lf 35738356244511)) (node (lf 1099005867797004484) (lf 1130514568285077542) (lf 1099005867797004484) (lf 1099005867797004484)) (node (lf 3424597) (lf 1044942878038360132) (lf 3424597) (lf 3424597))) (node (node (lf 999903581552459926) (lf 126455380754476) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 7047028805) (lf 128658162139236) (lf 7047028805) (lf 7047028805)) (node (lf 16040943847) (lf 1130534361910591562) (lf 16040943847) (lf 16040943847)) (lf 9060171787))) (node (node (node (lf 2483200005) (lf 704523) (lf 2483200005) (lf 2483200005)) (node (lf 1417261) (lf 8486403093894271664182) (lf 1417261) (lf 1417261)) (node (lf 1098995421161226388) (lf 1103486372243030036) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 2007229) (lf 111060607123476) (lf 2007229) (lf 2007229))) (node (node (lf 1695903) (lf 954848888547131420) (lf 1695903) (lf 1695903)) (node (lf 12282388627) (lf 8265042170506912530496) (lf 12282388627) (lf 12282388627)) (node (lf 123160269373646) (lf 138000520839200) (lf 123160269373646) (lf 123160269373646)) (node (lf 3260715) (lf 104464611000356) (lf 3260715) (lf 3260715))) (node (node (lf 85232590957989897477251082) (lf 8412535047308448284716) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1581121) (lf 14227783764) (lf 1581121) (lf 1581121)) (node (lf 1071984270166999206) (lf 1130525563669954602) (lf 1071984270166999206) (lf 1071984270166999206)) (node (lf 3375457) (lf 8191327254005001420868) (lf 3375457) (lf 3375457))) (node (node (lf 12013838499) (lf 119852807700532) (lf 12013838499) (lf 12013838499)) (node (lf 1044953874296242312) (lf 1103472077786349576) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 974899) (lf 9127067656) (lf 974899) (lf 974899)) (lf 1116978477548142603))) (node (node (node (lf 319495) (lf 15435874315) (lf 319495) (lf 319495)) (node (lf 103915460059277) (lf 8412697182392592056374) (lf 103915460059277) (lf 103915460059277)) (node (lf 66526963769429) (lf 137998775877654) (lf 66526963769429) (lf 66526963769429)) (node (lf 3547567) (lf 7969849206241004863510) (lf 3547567) (lf 3547567))) (node (node (lf 10403111059) (lf 900805693153017884) (lf 10403111059) (lf 10403111059)) (node (lf 101717107957911) (lf 12885606464) (lf 101717107957911) (lf 101717107957911)) (node (lf 1843422) (lf 138004682096672) (lf 1843422) (lf 1843422)) (node (lf 3408183) (lf 8191210143922015158310) (lf 3408183) (lf 3408183))) (node (node (lf 51129237069845) (lf 8412580083304722071596) (lf 51129237069845) (lf 51129237069845)) (node (lf 13624713411) (lf 1008926169741606998) (lf 13624713411) (lf 13624713411)) (node (lf 136904835916005) (lf 2007224) (lf 136904835916005) (lf 136904835916005)) (lf 3391851)) (node (node (lf 55528894341157) (lf 1008916274136809524) (lf 55528894341157) (lf 55528894341157)) (node (lf 13557596300) (lf 1130514566271811592) (lf 13557596300) (lf 13557596300)) (node (lf 2056419) (lf 12349145096) (lf 2056419) (lf 2056419)) (lf 105562176487476))) (node (node (node (lf 1400971) (lf 8412490002516081475612) (lf 1400971) (lf 1400971)) (node (lf 4228243499) (lf 1026926274868150330) (lf 4228243499) (lf 4228243499)) (node (lf 51133398278219) (lf 1130522263792844822) (lf 51133398278219) (lf 51133398278219)) (node (lf 3260687) (lf 11006148640) (lf 3260687) (lf 3260687))) (node (node (lf 14295408773) (lf 8412697168098940895260) (lf 14295408773) (lf 14295408773)) (node (lf 12953526455) (lf 954873077937373256) (lf 12953526455) (lf 12953526455)) (node (lf 15772442819) (lf 1130514568150859812) (lf 15772442819) (lf 15772442819)) (node (lf 3522881) (lf 882806693846089776) (lf 3522881) (lf 3522881))) (node (node (lf 2214846491) (lf 1026915279752052780) (lf 2214846491) (lf 2214846491)) (node (lf 14295802051) (lf 123159932829786) (lf 14295802051) (lf 14295802051)) (node (lf 109412288176133265261609002) (lf 16845930564) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (lf 3449251)) (node (node (lf 819750800901554310) (lf 1008926169741606964) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 22549364814) (lf 1103472078054785036) (lf 22549364814) (lf 22549364814)) (node (lf 8121147479) (lf 6051225687487578062860) (lf 8121147479) (lf 8121147479)) (lf 12214919222))))) (node (node (node (node (node (lf 286739) (lf 123151745236999) (lf 286739) (lf 286739)) (node (lf 2617548809) (lf 1117015860944044084) (lf 2617548809) (lf 2617548809)) (node (lf 6107603027) (lf 1130496974353940492) (lf 6107603027) (lf 6107603027)) (node (lf 16712130791) (lf 828752500785184780) (lf 16712130791) (lf 16712130791))) (node (node (lf 1206988890263601156) (lf 819740897712701468) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 11879702699) (lf 13422362682) (lf 11879702699) (lf 11879702699)) (node (lf 104576584825608357357961242) (lf 1130534358420930582) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3162391) (lf 11811553312) (lf 3162391) (lf 3162391))) (node (node (lf 10256777031044682629126) (lf 9150593952646429409308) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 34638576050203) (lf 9150539933640156676168) (lf 34638576050203) (lf 34638576050203)) (node (lf 55531981545509) (lf 1103512761596231716) (lf 55531981545509) (lf 55531981545509)) (node (lf 3490121) (lf 118759067680816) (lf 3490121) (lf 3490121))) (node (node (lf 4228112411) (lf 9150566939844758159404) (lf 4228112411) (lf 4228112411)) (node (lf 13490495621) (lf 136354072559706) (lf 13490495621) (lf 13490495621)) (node (lf 1126030764498763946) (lf 16443441240) (lf 1126030764498763946) (lf 1126030764498763946)) (lf 3219847))) (node (node (node (lf 1597587) (lf 13422362631) (lf 1597587) (lf 1597587)) (node (lf 90067113590792198824411146) (lf 1116992771199549494) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 102762974726248130400632900) (lf 134700106776596) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1121530463204868280) (lf 101165002129428) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 1187975) (lf 7822239228152575868956) (lf 1187975) (lf 1187975)) (node (lf 12953460909) (lf 1035951066443415610) (lf 12953460909) (lf 12953460909)) (node (lf 12839366271999406669852) (lf 1103500666297057306) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 3277089) (lf 828755800930730020) (lf 3277089) (lf 3277089))) (node (node (lf 14564139145) (lf 1008900880973856812) (lf 14564139145) (lf 14564139145)) (node (lf 11732417495893935505438) (lf 125357748158536) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 1892455) (lf 1103512761730449446) (lf 1892455) (lf 1892455)) (node (lf 3408215) (lf 1044953873154637912) (lf 3408215) (lf 3408215))) (node (node (lf 10625756967207516225564) (lf 954863182198259764) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 7047028745) (lf 137999045009434) (lf 7047028745) (lf 7047028745)) (node (lf 131407411994831) (lf 1103512765085892696) (lf 131407411994831) (lf 131407411994831)) (lf 85765396856843))) (node (node (node (lf 11074084997) (lf 14630871130) (lf 11074084997) (lf 11074084997)) (node (lf 26941055082509) (lf 8043735279319965663286) (lf 26941055082509) (lf 26941055082509)) (node (lf 12618104422856315822162) (lf 1103492969312894996) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 3219847) (lf 8191327227616722354196) (lf 3219847) (lf 3219847))) (node (node (lf 11879456905) (lf 1116978477548388380) (lf 11879456905) (lf 11879456905)) (node (lf 1499191) (lf 8043735284817523802176) (lf 1499191) (lf 1499191)) (node (lf 122610177917086) (lf 134703328296992) (lf 122610177917086) (lf 122610177917086)) (node (lf 3457325) (lf 127554355527716) (lf 3457325) (lf 3457325))) (node (node (lf 120407194820755) (lf 900814488306401324) (lf 120407194820755) (lf 120407194820755)) (node (lf 106115691421881) (lf 8634085149367948017748) (lf 106115691421881) (lf 106115691421881)) (node (lf 66527500755045) (lf 1130507971886301232) (lf 66527500755045) (lf 66527500755045)) (lf 3375461)) (node (node (lf 12013887651) (lf 900825483422728244) (lf 12013887651) (lf 12013887651)) (node (lf 12175328513094792527882) (lf 1130496974085505032) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 679987) (lf 8191093033839028895752) (lf 679987) (lf 679987)) (lf 819749693805658123))) (node (node (node (lf 1188989884648439812) (lf 16644104312) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 846773498580123812) (lf 123157516910646) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 15101272277) (lf 1103475377260806166) (lf 15101272277) (lf 15101272277)) (node (lf 3260681) (lf 10335027226) (lf 3260681) (lf 3260681))) (node (node (lf 29139004465171) (lf 8265096193911231774748) (lf 29139004465171) (lf 29139004465171)) (node (lf 135802102669479) (lf 8412724209487914467392) (lf 135802102669479) (lf 135802102669479)) (node (lf 7181475939) (lf 1103478676735262756) (lf 7181475939) (lf 7181475939)) (node (lf 3440955) (lf 8191327237512327004198) (lf 3440955) (lf 3440955))) (node (node (lf 10478164982626875817996) (lf 8265042159511796252716) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 1017928978064244931) (lf 1117015860944044118) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 16712016101) (lf 138003608961118) (lf 16712016101) (lf 16712016101)) (lf 3309935)) (node (node (lf 1026915284114751620) (lf 1008922871206674484) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 909391) (lf 1130531058946473992) (lf 909391) (lf 909391)) (node (lf 1728691) (lf 107761266884616) (lf 1728691) (lf 1728691)) (lf 5771788299)))) (node (node (node (node (lf 1106053) (lf 136347495383051) (lf 1106053) (lf 1106053)) (node (lf 7046750217) (lf 15301640244) (lf 7046750217) (lf 7046750217)) (node (lf 102157552558725185994768402) (lf 1130507969470382092) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 2039929) (lf 7969759128750899150860) (lf 2039929) (lf 2039929))) (node (node (lf 10537279629) (lf 954848888547082268) (lf 10537279629) (lf 10537279629)) (node (lf 11745452199) (lf 1053958868151468090) (lf 11745452199) (lf 11745452199)) (node (lf 120410684874907) (lf 1130493676758532122) (lf 120410684874907) (lf 120410684874907)) (node (lf 3326231) (lf 122058139484192) (lf 3326231) (lf 3326231))) (node (node (lf 12282159251) (lf 9150611967044938924060) (lf 12282159251) (lf 12282159251)) (node (lf 12953559213) (lf 1026930672914841672) (lf 12953559213) (lf 12953559213)) (node (lf 107598678076773038304280612) (lf 1103478676869480486) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3178833) (lf 8560262124484747264048) (lf 3178833) (lf 3178833))) (node (node (lf 6375858207) (lf 8634085127377715462188) (lf 6375858207) (lf 6375858207)) (node (lf 15369674949) (lf 125359358771296) (lf 15369674949) (lf 15369674949)) (node (lf 7315742765) (lf 16443572328) (lf 7315742765) (lf 7315742765)) (lf 3441021))) (node (node (node (lf 872488965) (lf 1008922873824018516) (lf 872488965) (lf 872488965)) (node (lf 96218878664867) (lf 864791189785149494) (lf 96218878664867) (lf 96218878664867)) (node (lf 102762974726248130400518164) (lf 1103473178103300116) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1007675) (lf 90169885884436) (lf 1007675) (lf 1007675))) (node (node (lf 1302667) (lf 8412535038512355262492) (lf 1302667) (lf 1302667)) (node (lf 1466419) (lf 1117018059967332410) (lf 1466419) (lf 1466419)) (node (lf 53332690034719) (lf 1130534358689366042) (lf 53332690034719) (lf 53332690034719)) (node (lf 3260711) (lf 7969786163542802956324) (lf 3260711) (lf 3260711))) (node (node (lf 972878684649324680) (lf 11543150636) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 106115691372703) (lf 136352864600136) (lf 106115691372703) (lf 106115691372703)) (node (lf 13208400242012188368934) (lf 138001058709546) (lf 13208400242012188368934) (lf 13208400242012188368934)) (node (lf 3391835) (lf 118760007204926) (lf 3391835) (lf 3391835))) (node (node (lf 2617548835) (lf 1026920777309929524) (lf 2617548835) (lf 2617548835)) (node (lf 128106595131529) (lf 1130480481410842632) (lf 128106595131529) (lf 128106595131529)) (node (lf 15973810352) (lf 76974940848136) (lf 15973810352) (lf 15973810352)) (lf 1008892087498440732))) (node (node (node (lf 13221601413) (lf 15033491552) (lf 13221601413) (lf 13221601413)) (node (lf 11068532859376786292748) (lf 8634031089679745056822) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 53332287348821) (lf 1130525562193559572) (lf 53332287348821) (lf 53332287348821)) (node (lf 3285391) (lf 7969741119849947774998) (lf 3285391) (lf 3285391))) (node (node (lf 5570207763) (lf 8043645193033766928412) (lf 5570207763) (lf 5570207763)) (node (lf 65425170161703) (lf 8634031095177303195712) (lf 65425170161703) (lf 65425170161703)) (node (lf 6510338081) (lf 134704670638112) (lf 6510338081) (lf 6510338081)) (node (lf 3375413) (lf 828759099599880230) (lf 3375413) (lf 3375413))) (node (node (lf 981870491076804746) (lf 1026915279751823404) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 869299194305118384) (lf 8634103163766457532500) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 8121032807) (lf 1103500667773452336) (lf 8121032807) (lf 8121032807)) (lf 3506533)) (node (node (lf 3557072931) (lf 1008911876090232884) (lf 3557072931) (lf 3557072931)) (node (lf 15772246211) (lf 138001058430984) (lf 15772246211) (lf 15772246211)) (node (lf 2007267) (lf 8191102041038283653128) (lf 2007267) (lf 2007267)) (lf 1116987274648551468))) (node (node (node (lf 1138699) (lf 774704901707366428) (lf 1138699) (lf 1138699)) (node (lf 846773498580074636) (lf 126456051843126) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 136904298930377) (lf 1103486372377247766) (lf 136904298930377) (lf 136904298930377)) (node (lf 3244301) (lf 855785094605422618) (lf 3244301) (lf 3244301))) (node (node (lf 46732801122309) (lf 116558702215196) (lf 46732801122309) (lf 46732801122309)) (node (lf 135801968320663) (lf 123158187999296) (lf 135801968320663) (lf 135801968320663)) (node (lf 15504023779) (lf 138001058660388) (lf 15504023779) (lf 15504023779)) (node (lf 3244351) (lf 7969786166841337839658) (lf 3244351) (lf 3244351))) (node (node (lf 103914386137229) (lf 8043735273822407524396) (lf 103914386137229) (lf 103914386137229)) (node (lf 55531042021443) (lf 1117018059967332438) (lf 55531042021443) (lf 55531042021443)) (node (lf 1117020816129425608) (lf 1130514569895690302) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3473779)) (node (node (lf 3691307043) (lf 14227767348) (lf 3691307043) (lf 3691307043)) (node (lf 14966972619) (lf 1130484879725854732) (lf 14966972619) (lf 14966972619)) (node (lf 958549) (lf 127552476479496) (lf 958549) (lf 958549)) (lf 136347495333899)))) (node (node (node (node (lf 1597573) (lf 1008911876090232839) (lf 1597573) (lf 1597573)) (node (lf 7046832137) (lf 864791188308705334) (lf 7046832137) (lf 7046832137)) (node (lf 14698569923) (lf 1130514566540247052) (lf 14698569923) (lf 14698569923)) (node (lf 1693419988130267224) (lf 12349177868) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 11610988677) (lf 1026906483658752028) (lf 11610988677) (lf 11610988677)) (node (lf 16040452263) (lf 125351037157434) (lf 16040452263) (lf 16040452263)) (node (lf 1126020317460381850) (lf 1130496975293464602) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3293467) (lf 14496235552) (lf 3293467) (lf 3293467))) (node (node (lf 12416376981) (lf 136349911810076) (lf 12416376981) (lf 12416376981)) (node (lf 1564735) (lf 8265123239698251857992) (lf 1564735) (lf 1564735)) (node (lf 128108474425541) (lf 1130507971215212582) (lf 128108474425541) (lf 128108474425541)) (node (lf 3277139) (lf 1044939579503476798) (lf 3277139) (lf 3277139))) (node (node (lf 12819095703) (lf 9150611975841031946284) (lf 12819095703) (lf 12819095703)) (node (lf 8412670170696942895236) (lf 136354475212896) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 13503516619794991923246) (lf 1130522267282505802) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 3383707))) (node (node (node (lf 1409392645) (lf 14227767307) (lf 1409392645) (lf 1409392645)) (node (lf 1053937981860438154) (lf 7822320307239519846454) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 119311307415701) (lf 1130500273425743892) (lf 119311307415701) (lf 119311307415701)) (node (lf 893021) (lf 972878684514615316) (lf 893021) (lf 893021))) (node (node (lf 1433735) (lf 100066027552796) (lf 1433735) (lf 1433735)) (node (lf 3959873587) (lf 16643981370) (lf 3959873587) (lf 3959873587)) (node (lf 12913153249393756454942) (lf 137999849668640) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3162411) (lf 999900283352629284) (lf 3162411) (lf 3162411))) (node (node (lf 50031738724379) (lf 7822239236948668891180) (lf 50031738724379) (lf 50031738724379)) (node (lf 105565935485086) (lf 1035944469373567060) (lf 105565935485086) (lf 105565935485086)) (node (lf 135805726941351) (lf 1130514568553513002) (lf 135805726941351) (lf 135805726941351)) (node (lf 3178845) (lf 8560289153779092930622) (lf 3178845) (lf 3178845))) (node (node (lf 6644097059) (lf 105557411708980) (lf 6644097059) (lf 6644097059)) (node (lf 127556839309448) (lf 1130485978969063432) (lf 127556839309448) (lf 127556839309448)) (node (lf 1007735) (lf 84671522357256) (lf 1007735) (lf 1007735)) (lf 1053928081825431563))) (node (node (node (lf 1105927) (lf 15301640199) (lf 1105927) (lf 1105927)) (node (lf 103915728511147) (lf 1026920777310191670) (lf 103915728511147) (lf 103915728511147)) (node (lf 66526963769431) (lf 1103466581167652886) (lf 66526963769431) (lf 66526963769431)) (node (lf 3416479) (lf 972878684648833046) (lf 3416479) (lf 3416479))) (node (node (lf 10403094675) (lf 8633941003393546321948) (lf 10403094675) (lf 10403094675)) (node (lf 11437512780695877238806) (lf 1008911876090413120) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 12986944728738600517664) (lf 134705744511008) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3506485) (lf 12349390886) (lf 3506485) (lf 3506485))) (node (node (lf 18143888236557) (lf 7822284272944942678060) (lf 18143888236557) (lf 18143888236557)) (node (lf 106115490054320) (lf 9150639019429028773972) (lf 106115490054320) (lf 106115490054320)) (node (lf 7047258185) (lf 134702926594110) (lf 7047258185) (lf 7047258185)) (lf 3457383)) (node (node (lf 3557072901) (lf 12885426228) (lf 3557072901) (lf 3557072901)) (node (lf 1654980) (lf 16442785800) (lf 1654980) (lf 1654980)) (node (lf 2023651) (lf 7969786148149640167432) (lf 2023651) (lf 2023651)) (lf 11543085067))) (node (node (node (lf 614411) (lf 774704903586414620) (lf 614411) (lf 614411)) (node (lf 4228259887) (lf 954868679756480570) (lf 4228259887) (lf 4228259887)) (node (lf 1117015867454554312) (lf 16845553686) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3162383) (lf 8191327230915257237530) (lf 3162383) (lf 3162383))) (node (node (lf 117108525670547) (lf 1116978477548617756) (lf 117108525670547) (lf 117108525670547)) (node (lf 9076626847213796245654) (lf 126456722931776) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15772475619) (lf 16443015204) (lf 15772475619) (lf 15772475619)) (node (lf 3375425) (lf 118758665027626) (lf 3375425) (lf 3375425))) (node (node (lf 846763051944411276) (lf 9150539918246993887276) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 13490495683) (lf 16643981398) (lf 13490495683) (lf 13490495683)) (node (lf 61030076801067) (lf 1130531062570352702) (lf 61030076801067) (lf 61030076801067)) (lf 3375481)) (node (node (lf 88859811120685952352403462) (lf 126450683002932) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 6510207049) (lf 1130488178260787212) (lf 6510207049) (lf 6510207049)) (node (lf 2007253) (lf 828743704692031500) (lf 2007253) (lf 2007253)) (lf 1138740)))) (node (node (node (node (lf 1204363) (lf 12885426187) (lf 1204363) (lf 1204363)) (node (lf 1400875) (lf 981884780365168694) (lf 1400875) (lf 1400875)) (node (lf 51132995625029) (lf 1130531059214909452) (lf 51132995625029) (lf 51132995625029)) (node (lf 1121531563521933528) (lf 8560262104693537964044) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 385055) (lf 10469408796) (lf 385055) (lf 385055)) (node (lf 4362477613) (lf 1026940568519524410) (lf 4362477613) (lf 4362477613)) (node (lf 6241869853) (lf 1130507970409906202) (lf 6241869853) (lf 6241869853)) (node (lf 3522845) (lf 828753601907441700) (lf 3522845) (lf 3522845))) (node (node (lf 14564139159) (lf 900814488306352172) (lf 14564139159) (lf 14564139159)) (node (lf 35738356211759) (lf 9150593976835685220424) (lf 35738356211759) (lf 35738356211759)) (node (lf 1099005867797004452) (lf 1103500667102363686) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 3473749) (lf 13557497930) (lf 3473749) (lf 3473749))) (node (node (lf 35736342749213) (lf 128654404042796) (lf 35736342749213) (lf 35736342749213)) (node (lf 4899512329) (lf 136354743648356) (lf 4899512329) (lf 4899512329)) (node (lf 16040943823) (lf 1103503968992739416) (lf 16040943823) (lf 16040943823)) (lf 9060401163))) (node (node (node (lf 4630683653) (lf 1138774) (lf 4630683653) (lf 4630683653)) (node (lf 26941055131685) (lf 8633977046484216512566) (lf 26941055131685) (lf 26941055131685)) (node (lf 1098997070629994644) (lf 1130507970007253012) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 16779215036) (lf 118757188632596) (lf 16779215036) (lf 16779215036))) (node (node (lf 1695919) (lf 981870486714007580) (lf 1695919) (lf 1695919)) (node (lf 1387172460461703204) (lf 8412616123096857378880) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 1008928926708908190) (lf 16443179040) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3309867) (lf 7969849213937586257956) (lf 3309867) (lf 3309867))) (node (node (lf 85232590957989897410068490) (lf 8486322023603420708908) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 35738356162593) (lf 8265123246295321624660) (lf 35738356162593) (lf 35738356162593)) (node (lf 1108013067185963174) (lf 1130531061228175402) (lf 1108013067185963174) (lf 1108013067185963174)) (node (lf 3408225) (lf 122060286967896) (lf 3408225) (lf 3408225))) (node (node (lf 15235063971) (lf 123151745237044) (lf 15235063971) (lf 15235063971)) (node (lf 1663051) (lf 1130493675550572552) (lf 1663051) (lf 1663051)) (node (lf 1007715) (lf 1044909887320227848) (lf 1007715) (lf 1007715)) (lf 10470088732))) (node (node (node (lf 1122439) (lf 1117021358502264843) (lf 1122439) (lf 1122439)) (node (lf 103915728511141) (lf 119858981978166) (lf 103915728511141) (lf 103915728511141)) (node (lf 66526426865737) (lf 1103472078725873686) (lf 66526426865737) (lf 66526426865737)) (node (lf 3383707) (lf 8191210135125922136086) (lf 3383707) (lf 3383707))) (node (node (lf 14161207443) (lf 8265042150715703230492) (lf 14161207443) (lf 14161207443)) (node (lf 105015777091751) (lf 8265123235300205346880) (lf 105015777091751) (lf 105015777091751)) (node (lf 15101313240) (lf 1103473179177041956) (lf 15101313240) (lf 15101313240)) (node (lf 3424567) (lf 107763280150566) (lf 3424567) (lf 3424567))) (node (node (lf 18143888187405) (lf 8486367059599694495788) (lf 18143888187405) (lf 18143888187405)) (node (lf 14161584323) (lf 1117012562409111638) (lf 14161584323) (lf 14161584323)) (node (lf 128108608659657) (lf 2056376) (lf 128108608659657) (lf 128108608659657)) (lf 3457387)) (node (node (lf 125905692565667) (lf 1035937872303685684) (lf 125905692565667) (lf 125905692565667)) (node (lf 1605772) (lf 1103500665089097736) (lf 1605772) (lf 1605772)) (node (lf 2056403) (lf 972878683709308936) (lf 2056403) (lf 2056403)) (lf 105557411659787))) (node (node (node (lf 1663115) (lf 8486276978811053899804) (lf 1663115) (lf 1663115)) (node (lf 7449468971) (lf 1035933474257109050) (lf 7449468971) (lf 7449468971)) (node (lf 51133398278171) (lf 1130525562327777302) (lf 51133398278171) (lf 51133398278171)) (node (lf 3293455) (lf 972867685371379744) (lf 3293455) (lf 3293455))) (node (node (lf 117108525670533) (lf 9150566931048665137180) (lf 117108525670533) (lf 117108525670533)) (node (lf 136902151184567) (lf 8043735289215570313288) (lf 136902151184567) (lf 136902151184567)) (node (lf 15772442787) (lf 1103500666968145956) (lf 15772442787) (lf 15772442787)) (node (lf 3547567) (lf 12349472816) (lf 3547567) (lf 3547567))) (node (node (lf 2214846487) (lf 1035922479141011500) (lf 2214846487) (lf 2214846487)) (node (lf 15369543875) (lf 8634103167064992415834) (lf 15369543875) (lf 15369543875)) (node (lf 109412288176133265261412394) (lf 1103500669115629636) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (lf 3473785)) (node (node (lf 1035923583015338118) (lf 1035947767908483124) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 184724396556360) (lf 1130493675819008012) (lf 184724396556360) (lf 184724396556360)) (node (lf 8121147447) (lf 828747003226963980) (lf 8121147447) (lf 8121147447)) (lf 12214255627))))))
set_option maxRecDepth 524288 in
private def p32445 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x18c4847509183260cea847c239046e009405d8fdea11b151c7ae4fff83223ffa844c07b0c664222845c07b0c6600bc0188c0f187e422606b816b029d421e2f582b306161b8c3cb87770c25421664b857919493f960548fe4a1070a6c2d844c189822ee2840c5330b69261e4c38d5ea0b708446704d258186412a60fc0d7200d261e14d89870b620a6431d863120fe02f40c985a9183e05cc07c8121053616c414c863120fe02f42d4905b1a4a08445f385331785349614c863120fe02f42d4908119c234942ad81eaa1030a64318907f017a16a405a82df0a6607f40dc8d04a0b7084c10b8bc3177e06e40f14c1f910a02f405480af20b604847fa8c1f2102055c65b8bbb0a66085c66c508199262ee429982171959307e6018baf0a66085c60f4ff5815202bc7fa505b8c6618c45f7809b002e013c1e983d697df416c8408bef02aa2fda840c15f02ae309282dcc291916056c5fd49878c76416c14c90810242420c83f819302e6221418b86330c520814842898712a624b409b90658be24192842c5eb0c6618a41028955131224bc09b9064a1070c0c1808332a103082c5ed507f86760bf419b507d999a05fc63c50658566419283dd05918b205f462e507982f632ec0be817f192e3ffc6345077820a03440658c24a0eb08a4839c0a3202a1ae2837c7850d6d416e6ca831712aa0814106906f12860ccc15b8303134224bc2f585ff20b541c63c18612a0df18c44cf8955053618a418089a1125e17ac15982bf0db21b3c2d786ff0f2e1d443c186e30c260c242dc85fb0ae62674287855b133141b63ba86aca0d704146345069840a082c5df5067848e0904672503d8eea1992325c64b2079419615f8fad0615418e3cb86e2a0c30d741ef505f817a0cea82ec5f120b70afc7e68612a0b305fc0c28c8aa0af1e1c3364f638b9218e47b1876aa0ab013404d50538f0e1ae2828c17d02ae413e0518085209b19dc3c2866aa09701e4021809aa09304540b9504787d6360a822c67b0145410e02e8d1aa08318cc263503f804a08ea7ffc07b1ffd40f63458104a07703443275039a06a028a327c64f014540de3ba868aa06b1a2c3ba867a8c9f193c33e46cd814619fc15086538ca61b32819c07300ea325a818c04d03c540be3c28686a05b0a5403182df03f940ae31881c1047540a619e81a2a04f07645b1502586960b7c199464f8c9e1a340825023830a04126aac20b1aa9408617e8356a03f1e1c349501d8c7618c4135826f00fa0a4480c501b84de40660dd823aa02f0fbc26350158f0e19e2321c64320271a840d2464781a2016c3234fe58c763f92808c1a3201f028c7fecffd0d4140363198ff780f60532610cff702ae01e4610500b86760a2c1ab4ff38bc21754030806305ee3fca804c0a90559191e33b86790cf6190c323864b0d421a4c34581a5027612ac083500783263f7a802c6870f0a1982801c631200301f48004f7d80fe3df23aec78d0eb93ffe3198ffea0030a4411b41e583ca00540f54fff81ba05427fec7850ced3fee3238ff98cf2028a7fbc15302aa055c62a8c211feb012c04d4ff3816a02dc19d4ff1815202ac19d4fef80c60a547f6c1b903f93f9e02f8fe69fd7018c14a81b903fd3f9e31d8fe69fd317f44c14fe780da049c0548fe58156031c1ab83369fc7005c7f0c02903c51e263c486389fbf18cc32fc07b02a10cd63bb865f0ea614a2199c33501760cca7eec631053216a405e83368dc317dc1c184388cbb1974370465786161b8c372865f0cae1b3c3bb86dd057e184c10482d29f5b3eb437141c5838607142f44e4f83ea393a7edc5f30606188a32dc65b0f013f661888fd78bee18fa7eac08f07bd3f4e1b483de9fa317ec2a686109f9f03940954fa59f4a1b8a7e6c7790da31e3436846598ef6196437d83409f97190c38783fa9f9318042234fc78c123f162f983010c453ee60cd8fb9066d3f0e30485f305fe188a7d1c5f31f453f060df802a9f7f197c37b4fbd86860b547ddc6f70db71e5c36d4fb9817e13127dbc4751f413ed60d083429f6703ec0b94fb188ae25f27d7c6d30686196437d4fad8f2e1b3a7d5c2c11eff18e47bf86d28c2b17ac30a4fa9856207d4169471d8efa1c72396c72d0f2e1a627d3c7970e593e963cb87769f47158430f4fa18be615b430f47258f2e1c927cfc77d0da53e7615582a501813e6e2d5861e9f3317742e78f669f2f0a3c11a4f95871e0f5a7c9c373001a1c043c286409f230f441eb4f8f8ef61df43a04f8d8bea14727c5c5ef08a210142134f899f0a37aa7c3c30f0c7d3e161d18dee9f071d943464f818c721d2c7bfc77d0f1d06fe0de81bf0bd13df61f783d29ef716b42da828d1ef30fcc0604f7781b6106a7bac3e307f9189e2f986269ee718c455a4f7180be031c0364f6f80be0ebc0364f6d8f0a1c3a260cbdd09062f8a25ec4c1017a12f27b5c3130c7d3da62ef85d11ecf0c4431f4f65890a18e43968f638f2e1e227b0c293046d3d7e0e082329ebb17ac309850f1eb71de43a4c78d0e913d662ef85d10c7d3d5e2f385d90322064c17a4f558bd6156423086169ea717ac2ff86149ea3104c20a802a9e9f17ac30a85bd057d3d3631782b706320c227a5c49b0c5a12ac20484849e933d2422b845915793d2655d846115ad3d1e7a38a3908c229527a3c45708b228ea308c5eb0c21) (ReplayFast.packedGroup 6 0x16403d863b0b9a18cc2ee81cd042a073c0e981d9213a2e7428f8ca90f2e1b8c3a9830d043e08a413386b905121e1c33c855b014607fc5d083e1005217ec1e990470a5d32a62f886cf0eee0b0430b80e5184b11340954c238566419418582111f7d2b6e314831705be064c832907f0422081c1458d1091373ffc2f085d50252307c17a46e58f1a1b92397c05902fe068c0828599a06e1a920cfc19f184a16643978bb88b3307ac0cf8c250b32322c64c86310416326c64982fd024a045c16f8c59193e226c19f8ada8e5f048464d4599833e30942cc8123022a32a46458c590e5e32ac365c6330d951cbe318872e8b332ee42cc90990b3207ac2f085d5214e16640cf90af18491ade38a86f50ce916662cc819f184a049464d459999521adc1d285988d6f32a4318828b19160cdc0cb819b18b232ac26d90708b331adc656819f184a07ac2f085d5193e16641798117213519ce35f873b0ce5166602c82891846019c33087850ec616ac657828507ce1662611c02f00662fdc5f9cc8f13ab031413082ac913732a4319844119561b2e27084bc8d6f01640cf8c2503d60b1c10a820f1936323c649805103720b9416f81e318b2327c11e826104aa41645fb8c97206600bc13e80670cc21e1434386b7020a001c114419f993607ac645819f030241ec1708c9e833f067c64c863b01ca05cc64d81eb05fa1b2c5f78657191e031403c82c713aa327c5f982e50512316481582ad00b641dc64b9033047a1a3413e81b10eca226a5f9c1eb19360bf4649909b040e2e9e08d8bb893ab067c64c863b01ca05cc64d81eb05fa1b2c5f78657191e031416382df05c20a2c6498c59055a01740d79077047a09643468c9720661d9413d889b8d7a08a2365c6311229067e31d80e502e6322c0f58c9b05fa18a4318819f1136235c462833f20ca327c10282df1925067e64580e503d6326c17e82c70b9a18c42ef8bef0d9610ec4ea833f0342067c64f82df05c2324c62c812b00ba41dc02f804301861a1c036878507321c3c20049d5974e2752365c0e517de322c0f58c9b058e047c0938c5920f62ee402d90770422082c3438c8f19261e1402682df03721b2c64f81e304ee0cfc11e82a0974f03b4567465780f203141309054896b1dec37d42d183820a3c11d41eb8c760b440f581730c6224543198b85184a17342ef8a1301da2d6421d8467172a12f425a84ab19550c8e26484bc83d7195c7b982d1212a18c45388fff0c76425c84f831706a62e9c318832303d631947f690b518c107ae7ff8323217a02a403d863b212e427c18b8353174e18cc31881f517422fcc0a7817903d63184859820700862eda0f5cfff0c76425c84f831706a60d442e685dd0c6201341308303215a07ac2ad851d070a320c2ac8b2c97e702a47ff8c2300f618c40098141216624540af8bf304c2026a85ecfff064601ec31d9097213e0c5c1a98ba70c6618c40a68fdf02f2009400980c5217631940fa8ba10dee42ce3188c611426081c0ec8209176e2e74641855f00d90c8e31d9097213e0c5c1a98ba7059a0c8c7ef8025216642ee14481fca16718c450986f72166338285cc61310c318e43bc878d0f150c8e166807b174e18ec319863101760c8c0bc8915029e00940fe8c3102be300a191c195015202ec166807b0c76425c84f831706a62e9c2e686330bba18c41918915029e009400981fd013630c41308ce1142607640768b9d16b20e3c2914323859a18c44308865212e06040a990b91862348c06581a306461a9481b8106a1730b3415b863b212e427c18b835305360d445d385cd0bba18c47f68a130be242e484e81d3057e1b5418190ad0ed21acc10c85450aaa147c5ce50b9a12e0a9c84f50b78ed21aca84ac657174e425c84f83170c7618c484a835319163ffc62e82cd196e3fb465990b5942642ce0e982a7133d403e009804316eb05e40a742d18cae18cc168807b01ae053c7ef8195216512d63188b74864718cc3188323170a12ac25a900f034d42ce31d9097213e0c5c1a886330c6203ec181812509b62e145ac8ba516ea2e5422984ab1b4141c622084cd16c90b4632b9097213e0c5c31d83530cae0c5c84b909f21622ee48578c5901ca2e9c64d830305a12e9e318886285a318c45388ba71ee6195c31882b705a20b345098ba519260b047f686d9191e1bfc10a9070a16318ec0908350a15f18ec08b83508cb7196c3904fed85123fb26a2cf8f09ad195e32b8f7297530d2c19946578c62195c53846f780f618cc0a8814d0c76009400980d70dee078a397c4cd088212a426d8b648def09840bc46df8f1a1cba32bc2b70c5218c436f8ba50bd617fc32b8a128dbf0adc3188a130be218c436f8af90c520c2c37187970d9e0c0c6ac8c9b03260cec14a828b142634546a28205057d1b7e2e685dd0c5218c419e83331752425415b830b0dc61b9c3cb877d0d9e1bdc3bb86df215642b450982bf039a07645ce85670a3d42b63188ba4a15717fc30982d3041a0d02854c29b0a8a164c2d750a785fa0bd23bdc77d0ef5429664f8fff18e1428e7ff8c9a8e371e3438d50a18be20acc1605097867a425c7b9509f8c62425c540509d8c62267a84dcc93193e17842ea863118b20bec1669097144942661a58c9aa12f18c484a831915f142563188a709f7f0d047df86e2a1270acc15f508f80f6)) (q (ReplayFast.packedGroup 6 0xcf419480051a3519b60178bf2800b034c05e80af0c6618c4336820b000a326410b8207191e41fc1078cad0b5632bc8659084800b082c6a5805902f63efc34687650d0e1e14335866d0d660012357c5270b51001605480bb00b2081c10782ad047a001435782830d7a16ac69f907f1a09001603980bb015e18c40d680050476301c5f9c15701051abe33e807302f6028c35780bd017618cc31881f70a4e16a435e8595170a2ad409b89148d7b350c83f8d088d6701640bd8fbf0d1a1d9435e8073017a02a405d81b304f60ab411e90c3045119b60bd80a90176016433680731f7e1a343b2867d0d5e1af41058207041e352c37982ad13aa08f46728d05036609ec2d58229014607dc2ca8d0886530cf4069863b02ea346c33680730c76034c0ba805902f619b47df820704161a2c3ba869501a2054c05d8329027604e424186b319d2354c10f819b21391ace05d86f313aa340c672819b203233ca336c0d30176082c1038bf319310ca631d80d302ea05cc05d820b040e0ca467e89d51a990ca602580bd015e18cc31883d319f202647f040d38652426c86c866d07ca034a336c0751a69034e0698221a13634d2069d0c72192064c0bd805901a6000c845810504fa40e2069d0c72192064c0bd80af00b218cc069814f0192041434687650cfa4372069c193044209cc0a990d9218e04d410b817b00b2028c33e80d30eca19b4378824104460cac6a3427384fa09cc6a3422182a643640c9817b00b2088486e80d3a18e43240c98fff02f6016431985e10baa19dc33d867d0f0a1dd43b286610d421a2c03381050196034c35990cf034a297c17a830114022e1c2f882c11f9a3d52359cbfb211230a2110c153213604d410b817b00b20204336823d0442090c05186770f0a1a8481481b90d66078a336c19302f60164041866d0f0e19e486ec0a321b709f46b650d9832a3632863d0c70651435e01780311806422461843298652346a869c2851a85431e86382c7017a02ec05a80af0c6618c40fe802907a6360a863d09b026a085c86390d18af234d2863c2c7017602d40fe81b91b2a36466bb8cf9042a36427fec4cf07fd35de05e80bb0c6214cc2d44329a1920ca46bb8fff032617842ea81ed05f604d410b819502f602f405d80590416081c6a98cbd19d2430c3b290cf21a936ae1f68d94865302ec1948207041e35dc7ff81930bc217540f682fb026a085c0ca817b017a01647fe90c30eca43546d590d321a227546814dab832a33648678dad0b5636aa66cd0c719b143563198a5ea1a701641038135042e02ec05e817b032a35dc7ff81930bc217540f682fb1ffa430c3b280af0c6618c42bc90d121963662868cd771ffe064c2f085d503da0bec3198a5f1996433e353868d02f602bc02c8633020a042c06484ab029e054c0d24ffda19a43448678d028653081c6bb8fff032617842ea81ed05f60cf47fe8329219a434c67282a7211d434e0ca90d1a0fe34f4867c4dd099e299a866ccbb20fe32ca194c2811aee04d410b817b017a02ec02c90c30eca1bc419450c78b5633727fecd77026a085c0c9817b017a02ec05780590c663314679907f1a62430c3b2868d0d4e04140d180c9218d35de09a8217032a064c0bd805921920b346628d750416081c10781f11a8e33cc6bb907f1a6201d4866833d0b5635e41f684cf01463ff40d450cda0fe34c405e80bb015e18cc31889d50b5635e42bc8d6f219741841e950c99ffe31da863c153029d43161f280a2a05305ec05480bb0c7609b465990290559430e13d81b300ea18c433e86af014607dc29385950b523652860c28b21214066068818500ea0c1c16681391f7e40dc34a5015801a028c80a86448d7f1cec35f4ce98c6233a4695807d203142fe1708ba8a17b0a342d4507f837641fa85ac3d31a9942ce0f281e9215f06ec13546f380f218c412c82368d2f1bcc39d8696a09b413405150ad809a096c853c1bb03c53db605183ff1eda19da84fc28d0b5941de3199077020a01ec064814ea13b34ac1838d46a13701f41685099896a0d1284bc0c5055942560a981570cae303283fc63100fa095411c507182a6068a832c2a704d540b60dc902ca0b30c1c09c505580b2020c033902ba07a19ba7dfc0d102093dce18382269953126c20484ab090d30962558b8e9847018c7f64b7583260a2c19b4adb813209b2431c075044d053603d863b0c660a2415680a9018a0534371cfdf01ae05e2369c29f06891ace03d863b0c66004c028804d16e914be2a2851d8b4616b2168c63105a1085e0f5819f00ca226c18082fd1ffe18c455a8af914262e942f882b30a3a085c16082bf01ca084410a812b068a113437e86170dfe1e0a10bc51d0c5207ac0cf8065113618c455a82fd15f2284c1808ba5056617c47ff863b0db21b3c36986ff0f2e1df43c186e30df60c341a2821f0536085c14f8617213a113413590890255147631481eb033e019444d8631156a0bf457c8a1306022e946118fff0bc2175456d82fb03da0acc2f888630c662e1403d85cd0bba0cfc29782bf0db21b5437f87690e461acc10c85450ab2153c2aa8b2d17422e740fc851f0a3a0da402a838906f62d640158407093a035c61284268a5f18a40f5819f00ca226c3188ab505fa2be45098301174a308c0c0831b1ffe17842ea8adb05f607b4159886310ca) (ReplayFast.packedGroup 6 0x318466642cf800234741678d6f20760cda167cd1d036609fc5d5818900e618a41838227045a0cac2c78577059d034e318807d01a540ee1058d61069635322b9c18904fe15ca39cc7391b193efe1758fbf20493f2e0518fcb0ced1ce639c8297051a09c405f80b1090618cc3188f6d07a60d746bec18900e601641f280a31afa19dc1cf8fca9edb35341058d1c81a70b440694739800218cc318873900fe0fc41e985a90052007400b835d01820f7c04880c50b6a156c0f38cf90422352a6c8cc1704d630de1208c369af3346c1058d4a8e73120c6c14327847e261a069c23b1a3a06ec1038cfc8003034c0008ca2864731dc69a8d6d01a20c1c09f4001864e0c8c6bc8d911eda0004193819b20761ce4069909b206605ec02c80a30cf21e1c35c86659ada0c1c3324d79864e35e419150598c66411e1838aa2a04b31fc2418c78864706640cd80d30002426c819817b19960c8c812503ba1b60882812cc771a6a35b406890589b230f9c6ca4d7982a61ce40008ccb02ae305432b8d90988b33a46bc43c380160f0a332c153199605540ab8c45182a195c7fa866519f13db61108000864f0c9c39c800101a6067461dd0251abd0c9e0009029213634d4069903302f601640cb8d6d060e09f40518c3b0cf21e1c34986b90272001c113823d01a6000484d903302f60164051867d0eca1bc439c80a901763db4193502987ca363261dc001213634d40cb8d6d04fa034c819817b00b2028c33e87650de235b413e8307064e332c0aa81a11556136c08f8119187535e6698827f1af130ce65d8155186519960d88664a033156c0f44fe184060ab4163833d06493db619e82ac9aef085c682d085195d33ce3198483120133a613e90d299c30b1c0fe4cd9899e3db21e3d03d0e250f0e2bc83c6801709f41838009001604fc1e1822c99830c1c54147398e7216c2641d0471b291ce639c800098e319dc0514c37867e0c1c4a247399aee16d2377c27304ee34c2000cd1b04160002336cc990b5632b2000c0011a960fb605e8631017616a42ee85d50ddd0006000819707da12de25b8283050a345a25bcd29050235e21f6cd95186e363400081970c7618cc1f683530cda12dc6418c71196e345c68e87391a2131c605d820b040e33a239cc33f09062b9225bc0d3096d19b61f680d318e212de649820b19310fb60698ca318e20fb465b820721990fb61f6817b00b201cc0518c71190619f43b287390cee1e1433580bb015e18c425b84831a6e08dc379823d0cda305a25bc17b099e12da641c0bd017602bc319863107a600a411d8d3498e3332c61b800109ba065c6b6830718c3133c55545738c6618a4318830715460cac55a8483090211ec2bb85731a3a2eac167c2cf05923d8a000c00118ed30de00080d30bc217540cd819905f631c462c8c650416081c6358c6120fe31a41838c3703ea28a261bc001033231941058c6b041e320c2d580d318b2066c638820718c241fc634830715661774618c5d50a851db62d486ef8b5614fa194c3e3014500062f085d50206000419486ef062e0bec0698c8b040e082c1668cbd219a0c1c51446ef80023314000876d19aa1bbc1944c0d854e400a377c0d3191601cc0bd80590416081c1078cc1197a43343778ba88edb066c66246ef858e09ec66c83ed207519c63c6876d0b91199611e82268c8f13241ff4329800232da0f7c63321aa0c6455140058c662b92000c6650652346c0cd80d302f602f405780590c6618c400286470ce21a9435387750eca192433e8001041607c40f78c991aa601cc06880a3001a0fa41ac90b4800305ec02c8001041607c48628d528ce305ec0d181a9000a0b1c199863b0c8e0d5c0cd80d3041632646a98155099a30dc0928d508c8f0014163819b1752359c323820719dd191e0698c9b00e605ec02c907f212a34bc323827b21890016069817b017a02ec02c820b0ce2085c1038c99191e41fc64b90c30eca1a9c64d81a30696054c002467184160344397815302ae00141038d4b0696303432b8cee8ccb35b40bd86650ce20ca405d80af00b218ec3188281040e30c411b8ce101a23efc397868b02a6055c3ba80050dde0d4c1928307180e195c6724ce181a6328a618c6710cca081c105832901a618ec6188c99191e09840ba82a7000930c631d80d10e5e054c0028bf3854e0d4a338c6650206034c0ce832902f602ec02c8c931a2e03447df86710e5e1a2c601815302aa1dd461886ef1fea33cc686827d0d2b0c1c19246658206034c0ce832902f602ec02c8bf31926345c03980d11a2a19c4601869502a605546188ff5047a33cc686827d060e341432b8ce1024a00cc0d88d21044e1aec35c87750f0e199434586a300ce041c22a81a89a0b034c6498d171a1a0c1c31d8353150533ce379825b19e51a563388c0301a6324c0bd80bb015e18c434a83071a1a08ec37981bb19e7416c688467181a6324c039832902f602ec057863102ae068c34a86a7060e1d946868671046e08f401780828d2b0344039832302710ca619e8329058e0ccc34a8bf3859a35b2191c6330d261e1c351832303491a5619e8329058e0ccc069817b00b218ec6498d1700e6034418c8d1517e6054c0b9813901f6049434a8693152634843ba87870d161a8c083844f03492fce0698c93119205540d08c3115561ace09284e08653))) (q (q (ReplayFast.packedGroup 6 0x1754145833706760d2c85182f6842f085c6b643d387e61bca10bc3d3042e192c2d883f10de5085e6c186290d7a002c10b909b21a2365235ed0cf1ffe1af40c58c768d7b0f4c7b68629096e0f4c867807b1ffe18cc0008151004a032437786bd07c6423c11e80770c6601ec0008151019240340a98fff00b2028c33b867b0f0a1dd4335868b190e082c86b80831806096c82d4c8780b231ac8658d108d7b36ac35e8d428edb0cfc0d14739a19a321a377c631017e08ec6aa462987a618a4379864b87a635e2314c3d30016000402c86330c6202cc05c80bf07c20fcc38490cf1ffe054401280c9047609cc6a58d8318ee01dc051867b0eea1a2c105810519c2346a139c2730dde34aa1e9cd6d2186000431986310c960f4c84d82890eda1ce403f862887a7192c00580010c6618c481a807f07a6328c0138150a06b430c25b864b000218cc2f085d5219e3ffc3b682fb098e0a1c7ff800b042e1c246a18dab1a6a347463c82cd1452088c15189429b5718cc03d800102a203247ff800b042e016403b83eb0af234348358c689a87002c384863300f600040a880c91ffe01646a18dad206a01d46d590389aef19f4051476d8c7618cc81f4739801635da325c3e1017202cc861800b0002016431987390e121db484d8ce9219e3ffc0a88025019234d463b8075014642ec33d82c70c951db600587390e12430c25b90d28e7302fc059800b042e1ce41f7876d0af2360a869c3e1017e02cc00080590c6618c48678fff02a20094064823b1a6a346c63b807520d70b343274d5587c2002c10b80591aaa01d4051867b0eea1a2c81a85791a3a432c63c503580b2321c8658d289aab0f8405f80b300b235546868c6900ee0b34051903520d5433e0058ca2a19b15e463450cb859a0412861cd6d21862ffc2b9800b0002018c60a8f9d19460aa40a650c380160fcc38483e1017202cc146800100b218cc3b68ca300ea09f47ff8151014631dc064867b0eea1a2c08290c3059a346a863c2811a1940fe03d900d02a2006406b903f018143163848fcaa187002c00080590c66328c7ff815118ee00940648105058e42ea81fc0c502f11db600580010c6618c4651876d1a69355600580010c6618c46528d370edb40fc0a847098316063c63f8fff195507be19f8a78800b07bc00240d3867e0012005c00b07ce1db4814400b8e1216c4000800b05320cec86182df1abd002e38480d300e601646aa90c321361bcc37783f307e206246c18d6d001634d2861c7091af135563848d4a8de718c43794c3b9aaa36525d5c3e107c62eac6c14bff80f201fc1ed470997fe30ec38445998b3206a2823c63315451c266b68bff2136034c31990471a69002e05186790f0e1a4c35c8709001506260c381891ae9427626784dd213942d6662827d197542763198b7ca103133c5be4bffa1020a2c0008bfe99e7055c679400b80160f1284ac5731b29422e03e82870181421615480c0a10335b406986331a362a8c1838d35040e41fc67c503b9a1a09c4601501784e20f6a168c0a3206a041a069c0d30c66000416884c69f7f0bac19d4d9d8c6618c468ac07f07a50b4606983f30b62000405f82d11a2935f62bc8ab49aab09e41418d1098c315e45124c1580c60a2406043c38d261ae438483c28de70a5c37942d18c66034c000901705a12eae03f86330c6218a61e9835d003a0a2431480c085a3034c000863305a20f842634a81867e2a022b9c5dd0baa18c42b942d185a209f40c3807300b2028c33c87870d261ae43848bab0786360a5d5c0d30edb000431984c70e730fcc6ca43c3830e01cc1e146f3a10216a22b9c28d0ed90b4606982d10c66000480b42d181a615cc641822105a11af6000904085a30b4414281871a6a35e403e807300b2028c318828704e208dc11e86770f0a19ac039847b18290b4606985731a8601f41688d291aaa350c03e82d11a52081c35e467f84ee0a0468845738c660004167c3f3098d034e0698d8c84e30a1c37940d38e7216c439c8dab059e034c1388d9518c201cc0c4827f026e0a2402c8bab014509c60c48073060e120413e8dab00b2028c33f873b0ece19f43b286f100c6365419582c70b36149c10140d381a615cc03f86330c6202fc1e9835d04e235f22b9c7391b560b3c2b98d951b3a318666584dd18c13676039818904fe01640518137175534566b68bff866e0d2c6af4bab8cee1e1435080011756133c6654bab9ada0cdc19e81a7199515ce39c82cf031201cc183827d1b560164051867d0eca1bc42b9832a8c5303141ef45738baa17742a18ab303ea346a167c2210ae634d41678291050e345c1058d46859f34d439c8d9501a6000416784b704f20a0c19b8d1106963452167c63100fe08ec0dd8237047a36ac0c4807300b2028c33b87850cd60b3a2b9c5731a6a0a1c39c85b08ae7088439c8317096e18c4069807f1b5606240398059014619dc3c2866b1a6a08dc11d823d03760b3e2d886f3059e11ee0178086859f300c1038bfe81a71ce42418dab031201cc02c80d304e2028c33e87650de20b3c69b847b1ade0a541458f6c88f711ec240c2890b6111ee24185731b390b3e14385b081a7120c39c8d9d08f612046d5818900e6000402c80d31a6e09fc05186790cf619f43c387750eca1ae434586f1059e15dc6b7833b058e3efa2bbc30709ba) (ReplayFast.packedGroup 6 0x34e01683e3213640cc01c83f30b56226c31d85cd0bba0cf41a882a701a6147c1108307031204fe09f8cca831320243e481d519f104fe13e80c7030e018c05186770cf219f43c287870eca1a8435c86f10d2a0b1c85d8021182a19940d1403980722b7c6b74039805a426c01c8d990aee34da01cc189005a0a2484d903300723184063909b00c604fc2d6804703722e9c0ff413f87c613746748631041a04fc6d68d3d060e15e40d8880d20e608b209fc4dd0c66120c3779081197500e60c4802d0512426c8198039018e0c9481483c3044e0ab411e8323014619e43c386b90d26359c241813f1a690c8e84d83c3064a062405186790f0e1a4c191413f860e3dcc003813e864736340c4909b090600141728322844f426c1e19029064a089a1e1c27d216a2a0469e432589ba34d46c68ccb060e133c40342278c760d440698189213640cc2d585dd0b9a147c05186790f0e1ae433b87850e1e137484d820d1b1a18cc2418325060e06c411381d5153d0c963198cbb1a7e133c7fe855716f108363198ce51a0632cc18384830785034e03182fd1fd900e60008bc7060e15ca016c02d194a00e464f867f193218ec1a98c8b0b62327c649819f041a0f04069420d80ee060402e80a30cfa1d94378833f0c621b3411e820d192e0b3e03e8f60841b083465680011772017c0cf822304820c945fb81f5018630dc53f402d859e00e46b785b1005a2b7a044c2930b5100b61f98d47198a05f468b827500ba00045e8805f00e618c419486770f0a19ac82080bb015216a42da8c37174e303c016804702ae0224467906695bf33146ba8a8189064272467c07d0c7618c480d8236859f00e416785b08cdb00043188beb178e2eec2bc830715010b3e16782930c6201f411d81bb007219b468e8d4d040a33f2336c0390c620b3c03e8293047606ec00d80150cda02a405e85a9119e2fec60448cf803600540008bfb179519b631d863100fa0a4c11b823b037609bc00d80010cda0fcc06080c318122f2a336c63b06a618cc4678c0909ba2b7c65b866d1a452b7e31d83530bc2175456f82fb000a120c60e4adf983a120c08d8ade983b08146814c09800241a45e148cf8c6632f46a9848309ba4202167c039059e302468e8d4d00022f7431880bd017616a405480b50c760d4c66688cf186e08346cd4c098c620b3c05e80bb0b5202a405a80390c7617842ea8353183a066417d83db18aa0c1c604800117862f2c5dd8bb7067e0b3450b4c3780862e9a60ec63b00720d4c0f7864b1813010c5fdc5b5174f158c03642cf80720b3c69b83071a9a18ec1a98ccd067e2a0a467cd371a9a18ec6c848bf82360bea325c63b04d605d43258307117e233c2418cd5186e3072467c63314f2253419f824117f522fe3198cbd1812354c0ab8483117d192e3198d2b180e32ec69e8157067e120c46741ef800218cc5e38bcb1776130418381ee859f192c68683070072344431d863306a632dc19f8a7909060b3c6914adf8c7617842ea82f3069e0012325c0390c9619fc31d863306a60f6c16780c300ba061c0398adf060e06cc19486790f0e1a4c35c8227047a412c5d38153027a04e40689024974f030c31d8b75a092412a56fc4dd0c6634ac65d8d3d0cdb0cfc24184cf15bd192e0008bc7060e18cc1678572807318c432580af017605ec01c8c9f194a324c03b805d050219b45d38caf20fe09c411b83eb191e2fdc11e8b748cdb324c14d866d18b241fc1048c8e98b332941f180bb017a18c42d4852700ee324c0bd8c9703660a0402e80011772028c33d8c9b0eea1ab408d81f7059a3162643c1cb00553186000863b09822f8c5dd9059178e09c40ba8cf3175d315605480b5000218cc5e38043097a01b454ec47109c115ce26e80010c6613045f18bbb0787133c54e40399ada360c32580bd0ae612dc2ea8c83208601cc0bd85e100720bec1ed808104e236546308c55078640ea630c6311a6a0c1c6304bdb875e0f5a01cc64b017a15cc25b8c83208601cc31d85e10baa066444d8bdb1a6a41fc08d82f306a200142418d0319aa09c460e803920a1192e80b864a96eb00e4512d04d010d192e3258a25174e061c6b64a25944a327c0058708944b002c0c4464b9ada360c69a8b75174e17842ea864b05f61a1481983071906410c5128c55078634a262ac2cd18ed28963188a25180715e46ca4b759946192c69a8685206635b40058573060e410c8238d8307c2120c8128d2301a241aa325cd350c962e9c5ba8c02984320341e14c039ada360c31984c717b70c1c3188d7d0dde36b25d3cd05033d2dd644d8b75023635825bac64b206634d444d86851ada0c1c82183e107860f840568d2919ba06cc05186790f0e1a4c35c8227047a308409c80cd022a31521e1cffb0785226e0008bda8c9715cc342864a8ddf0c1c24190468d0b1a1413e827b1a2d1a168638d308c97410c1f983e12066028c33b87850e1e34d43258685191632ac26783fc8d7b120c6b3468587c2410c05186790f0e1ae434983f3015a0a34156823d0d0a0c1c6b64685844e001c0d9813f1a3a120c691464b87e6000431d8351174e00043258001060e046c26090468c97046c5e842178eca1a12005c3f30ae5000610b800b00020a5419d82df219e000410b833b00ca226a314cb7521820d2c17b400b9af2085c00580010bc2)) (q (ReplayFast.packedGroup 6 0x1c6b7817f00b6426c13982712019001631d800706a600b47ff8001000a2f746a68ccd18f2048419f81271b2e028c0ca8d9909b611042668ad68147365c7ff8c791892032c02d8ccd20fa40340a981a30d4a1dd4345810708821b2c6cc4005800e088484d82730c760d4c01680050242049c051805b03160c8c05d8195205208b46148cd119aa032c22083d2845b136c0c5822d067e016c03b807b0c660c940a78153202108b66a8822d1aa50c9602d8063004a03240fe82c7064a0412191c02d000e426c13980a30316016c03d863302a203241f1832307860f4e08383258d1a1d9433e83248787334422086cb19a90c8e016900d02a6001c84d82730146062c02d807706460cfc8084323800e352a051d0c90059001603b8fff00022f2c5db8bbb00b6062c19f83231766032c1e1819517c60fa405186770cf61e143ba86a10d1606a40828107058e12ac00243c380023ffc5db805b00ee18cc806815303461a9c3b2867d01460f841f484c717c50c8e0008bc7179618ec8448baf04d609044b14221800e00b47ff81350002034c11090a517a235bc68b8cc51a8e05fc090807704ea30fc06581271ae60c8c8068329832a35d41f2844105a10c8e6b98cc51a2e09d40bf80d304e3054c03b832909aa190c33b4221805a3ffc0698007000208845ee8d1d1a9a41f46668c7902420b3419f8c49029a049c3438d970f0a1a8426a81a8844300b47ff85e10baa0bec31d800706a6001433f813503d6034c03b83c10442049c138818b064602a41e180a2864700b40038fff0bc2175417d863b06a6001409a81eb078208840908127044e017c03683991ffe034c33f807704e2062c19286770cf61e143ba870f0d160f0c0ca83d302a60c8c0658c4d189e132c1fc43d383163ffc069807b0c66053c83b80c9059a041c69084411a450f0e7ff80d300f618cc806815102a60324191432580ee0ca2191c18b0cee19ec3c287750d421a2c08282cd1a221db465b42719ffe31746358181067e028c33b87850d4206a40d18c7d099a054c63f819520190886002813503d60f0403b867f1ffe034c03d80010c662f0c5e58bb717760b340c5833f014619dc33d87850eea1a84345814d1766035c838814e829b032c08240079ada357c016800700c6053485d80251fbe06547ff813503d6226c00a80a9024e04840bd807b0c66053c26e8221199a31e46cb8d99045b13342208b68844318ec0bc8fff00c601b41cc902918ee088404c827d1b1a016c03b84dd19b2334422084cb152a088c4bd414d800e426c0168fff058e226c090814d20fa34dc63c8c4904fa016c06581050d1a1d9433e8fff18f2016c84d8d3700ea41f405183e5175606546cc414d913600b4003812709c20bf409082c7026a18cc25e8709029a001c13e8220829b3ffc1f18077029a09c463b809900b60f8c03b822c84e33ffc31d817918ee016c116d03920ed06260008bce800f00b40038d6f00022f4403d863b0c6618c40c48271050e08ec012814f02f204846ac418980022f44113805f018e01b41cc8077198a04d4852817f1ffe034c34283e3014619dc3c2870f1ab20f8c0008bd1024e35cc01cc4d507f1001e0168fff0bc2175417d889b044e001c25b80c700be04d40f5807b0c7618cc318806d073206241388287047600940a781792162048401c8d60831300b47ff85e10baa0bec44d8007096e062411685dd0bc2072c2d6805f018e089c0368fff00f617742ef83b1075e04b41b380d70055089e0228226845b226c06380470b5a3dbc1eb422780f618ec319900e8313226c0908227018e017c0c442278c7605e4806817b026a07ac7ff807b0c7618cc0bc814f0192089c68e8ccd18f2312460b82cd02be22da113c0d300ee1ce41f180a30cf61dd43458105059a34342bc8d28800f405c003403980ee089a003c28d005a3ffc2f085d505f6226c063805f0c761a1401c800706a20ab41369089008604b4115c06d00170eb41eb4007913617342ea8127000e3e6c18240079136049c0908fff01a60cf40038d1d20fa333463c8c491b2e0b3406584d50b320412003c89b018e0a34003807500be3ffc069813507b6010c036839900160f8c8624039807200b2113c00501a60f04636818b1f95034e02d805d18c900e61f686f6800f3ffc69b8d0d20f231a403b805d059a0f8c051867b0eea1a2c356810500ba18c406480071fbe07dc05e86ae805b328c6b6863b00720d4c016909b01a635346668d37067e3302106c1b903d107be08780e281a700e406985b0827f02a405684c681a700b401c863b06a6034c84d80630de602b41f9864b008604fc2da40d3a13600045e581ef07a619b201cc0d3005a00e40008bd1018e018c1ed81898b5a010c09fcbdb00d9034e6c1802d213640cc01c80d3030e311411083070b5a04fc3188c830146300c406413f860e031c14480630cf219f43c387650d721bc409f82ad047a08ac7b981ad036207fc5d380470af2342209fc307018e061c1448063067a0a9c34a8fe1058e2e9c00a90ba81a7061c84d8c45000218c45f58bc707d615e41838c20807335b46c1802d051200e41f9909b2066226c06380d3055a08841838189047a04fc665418987e6016c3cd8c770332305209fc30704fa0f8c0c3813f014619dc33c87850f0e1c3c34986b91ee6001c09c81a11ee9) (ReplayFast.packedGroup 6 0x13d4279802a9773128c5dc4c0988ba3f4c2134c03882212425fdc2a321092eae24e8baa97ef12d41a14beb81f610ea0b4c0ed02d12f9e364825097c7114c5dd4be1824a05ca5eec6390b6e18525edc4f10a3d2f463c482b320c60c325e7c8610c212f2e15385b0978f0acc1864bc388d23e825dfc07700ea2eba5ddc8610c292ee60398071176f06840b34bb38c4a1cc43bd8614975f139c2c04bab880e12225d4c29121212e9e00981e286570c1c1954b75a0c2345256fc05103d12a5601b805b01060534540d02f0cd5020e0af808294ff17d40f44a2589ee161201dc03b0e1d20360c880dd0291137e23884de9013020c3b681a4900f031c3e4c0491edd1e6e0c582cd020919ce13d81b30ce51e5e01d808681c305247fb80e10921089e27f82268f2b098c0b78d248f27067c126434d869a18fa3c8c68b07fd1e3e7dd83408f1b40bc809478b89e23e323c3c49b0ced1e1614682ac8efb13942894139860e061c09c477584c618fa3b9c19b0ed51dc62cf80c08edf0694042876da0ae1a8a3b5c2991ef11da6278858a8ecf1a0c3374765801604ea3b1c66f01091d7e15983088eb700a40f447578df20d023a9c4d503491d3605580a9066d1d2e132863e8e8b17cc31f4743884603c239dc19b097d1ce60788217842e193239bc01b03c50ce614c83388e670e147cc8f8c8e57146c1cb4729874a1c8626a84008ce7020c33982288e2f18e4377834286c30d841af85e88e2b401432542f985a61b6c36742f185e2176c17c470f80e22892386c5ff210d1c2603a8f728e0f0f947fe470580e24152381c5451f1105360bf814c8983017c5d3447b80e211ea000c00109811bfe02881e28dfb0e947c2406780b2019a2bfc62b0afd160631585808afb18ac2be457b8c5615ea242c62d090914462f685108a2717b4289413980e604e2043c071010d08a603a8228827701cc09d408380e2020a09ec073027907de02e81f6820f016c083410980b60422085c05b0215041602d8104878b01dc1e2408580e20212161c5f105850b062f882c0858b17c4162442b8bde10aa217c5ef085d10b62f7842c885317bc21442bf8be20afa309c5eb0c250c263178308891318b424444878c5a121a186c62f06190c2e317830a8c2f17ac30b44278bde109a28ac5ed0a2914362f6850c8a1f17b428746f78efa1ca237ac77d0e9519ee3c6867a8d8b1e34362469b8f1a1a6a324c7750c911a0e3ba86828de71e1463846418f0a1902378c7850ec51bbe37f86fc8ddb1bfc37646d98dfe1b62364c6ff0d911ad637f86b48d3f1bfc34f46cb8e8a1d0a363c7450e651af63a2872a8d731d1439046af8e8a1c1a34ec7450d391ab63b4875e8d4f1da43ab46958ed21c12349c7690e9919563cb86548d231e5c3ad468d8f2e1d4a345c6f50e291a1e37a87028d0b1cec3b3440f8eca103a33fc7650d4d19163c386448c731e5431c467d8f2618e233dc78b0c7119e63c886388cef1e3c31c45c98ee61722336c7710b9119963b785c88cab1dac2e444a78e6e129a207c717081d003632a800c8ca31944006464d8c9a0032324c64900191916322800c8c831904006464b81a2016c811422b82fa08aa321c063217518a62f890928c4b18b4654462380fa3e5a28fc5f50a3d07f603181fc8b0f18c42c3420180c608020ffc06303fd080e0318202847701f411d423380fa08ca11ac07d046908de03e82368c4301f47af423980fa08e230fc5f30c3d10ee2fb843a892718cc249458b8c62162a24ac6330929125e3198496892318cc248411380c2044a04dc079013514962fa85248a4317d429045238bea148a21fc5f7087d10e62fb8438887b17dc21e45898c6216222c2c6310b0901b602f806c8b9b17cc31045998be618922bbc5f30c45052e03d814a829301ec0a4414f80f6053a24cc6330931001e1df80068ae7181c7d144b7808e3dc21fcc00117c50fb60008be087d300045ee43d380022f2a1e1c001178d0d9e0008bc2865300045df432580022eea191c001176d09ce0008bae84e300045dc422d80022f9a115c073019a055409c422789fa00aa110c251033f1b540a8c7690d8d034e1878266805b1c3c1fe4007800a17842ea80071ffe18a2003c005000e0ccc606802d033e00141458007175218cc3188b85000a0cec0cd86bc805b00140038ba91936001c002802d17520ccc69782a70c66411c1118988805b0014145833b03362ea435e4007800a0a2c2f085d5000e0bdc0cb8337181a00b400383db018e00142ea85e105ee3fcc31d8b75018e01e402185e10bba177c130806d0396043c015837706cd028e37a870c805b0624003d017000a0a2c1a58337015202d405790bf0bc217742ef800707b6010c4ea806d0242072c071802b06ee0f5a003c007000a0a2c1a58337033602a485f907b01a601dc0008bc317c62f1c1f4827b03660ab411e9074800f405c003400b8f0a1a42003c00505160d2c19b889b033602f400385792129001e31d8633192e32ec69e8483024e048426d8d3b02e630cc26688fa800b00140c4802d044e017c0028fff000e02a403683db2112002c0964007805a089c02f80051ffe01ec31d8633201a054406b8179025a030c1154005800e00b409a80010442426c1398005214a2f446b78cc500b605fc0908077187e032c0938d73065200b409a90a5198a)))) (q (q (q (ReplayFast.packedGroup 6 0x175c29e43f9803a003c395400387321fe402f80031bba0e947e38f2107f238d421b847687f3000c051c06100be002607281288007018426980031c420fe4731400387321fe480984d30f3e11dc1d383f7017202d43d2901b1c82390c7148431097e11e43d8866b0012000c0688e25091a38f41e280a30cea1f740428df88cd738a40bf80631c62015c3358df90fbb018c718800f0036081c1058e2f1c66146c13081e68cd701c401780850cde19ac81b86f303e204123d8c1530f6237e40ab8e250f9f12341ed47b1816a00641ea8149092d1e961cc87f92026134c3cf8477083a0e7c05a80190062032c1fc8e991e7605fc21887671c361e940a981551cea0f54248814a8f4b018c7718031016e03c434186a50346081c105833d1d8a2754784476782be1d9a1fcd01307321fe4269879f08ee17dc1cf83a7074a0fe405c80b5097e18fc208843d071e1e943d883d5207d1ec61ed848d07a21ec43dac7b51cce056c70247b582be055470047b18f761ec43da861709ce163439647a5a07e12341ea81708f3f018402f812a89a7404c1cf83a7074a0fdc1cc87f900c6018402b801d001e04947a08f391cc23b8474b84d30f9e1e943cf904d20963cbc1cb834701f620540d087ac8f9f404c1d281251b0e0fe431f47a580c604947708d891b0a3ce407287a50e4e1de430b87ed0f860b0436b86d90d7218e47c5883101f60e3c3dd88530342164440d830f0f9d1f0e2e385bd088d1e9607286d10e3619ec7c587a5040e0b123d2c7e301f60e3c3d287e9034216443ee830f0f8541561e88584a0a3098c156504d859a0a04662504b80c63b8428d82071d85404e02f9012a09302641ef5047882212fa821c3990ff211da820c31b061140fe05a8019092e0f6c81dc16d02910fe605c80b500be18cc26183f8a0731de4815c6d1057d408e0ec86289b07360c30b4f4583ba164428a4767810a1d9c07847f98ff23d1430e902b08da0e6402f801d001e408c6ee50359f8e37727f0c84b0ff63f82819c2ad0b693d168158ffd1e8940ae41484750ff137de2c88df6a05310147e45025861e0a9c1ab5023873e159c1cb8f18a037404480bc39f1c75404602f8db29f8f0e7c78c4f898c120bfc2e64f4580be3d0e7a183a71bd91fe67fe87f89047101421347f98ff2018c02f800f003637c47738207041e3b247c48f448ff33f1c02f90111046017c3fc83a520273ff46f6482380be208c808c56d07753b46031805f1b963a8675082111da1208e807806310461354741500f80c6017c806c3a51b95375e10282071bad40166b782be904b0c4464b47f98ff215cc41247fb8ff607d44254ffd817202d42624ffb862602641374cbd862632f27f9cd3f21413fb610582071d5520960fa88249fc3018c2a88ee49f7f018c7dec4ef0a7d3e8e02f8f9b9bba081c7594f97801e006c0f44f898ace07a269ac63d1a693e160c281871f793dfe2f185e703953de614a8fbe9eeb02b405585a89ee707140fe4f7186ca17a20fbc27b03ed3dbe061806c9edb2fdc30b4f618cf21ab42bd4f5f8d221b3a396c7790e9214320b3c72d02cd11a623486e09e370dc46a3c4e70a1916ee2dd85bd1a8d31de1b88c769cdf0f441ee455f89de157a1c6c313013209aa1bdc37b071a00aa713c46718f935562f88d548d6b1d4435a82189c4707d476d4e158cee3e7c15f455f8abe3e326fbc1d50a2936b630385cc9b5711cc2bb4d9b8cda366635c84269b2f16742d74d91870a3e326c6ce271c46055c6fb4d838ef21b448504d7d858235e636c87830c2935d623184389ae7143c6b7c6930da934861878d209adb0ac41604d67862201e403d81749ac3420c1264d5f83a635567bf86289aa717d431f4d518ef21b443144d4d89ce143a6a5c407085134f603f807b1a79351e2148d43858234fe36c87229a7b104424b4d3b802200840f14d3594fe09b2698c6790d261432697c6ad0af934ae1368d29802200840f44d239a36184a690c07900fa419268ec62f0cf534166828e6e85ab17fc16a4d098db2342216ac2d50c2a346e32e87829a2f0acc7d5447b805e019c815847a9a23196c2144c839906109a686c7490cf616fc2874d098f06184a682ce1502ae3a22681c28f038207fa67ec28919c933e62dc85c3088d33ce2c782230f1233a68318308838f071c0e485e899cb06e40ff4ce1873e3c6a66ec28704aa06ec1194cd99eb6184a289c4e70a2533562f588611ea533461458330878f0f1c1fd4743807e1d0a168c05b05a1333602a802a9997182c2f440dd832203740894cc582fe40e40854cc19f3e1bea65ec09902f132ee145833a996f13942874cb3880a113c2144caf8d1a1d1a656c6090ace1732655c0d7029132a61c1843e994b178c7c64c9f88221b8264dc411087132662328c7c992f18cc31f4c938be63daa647c5dd0c7d322e30f85d70a3d320e35c867c98ff126c26b4c7d882210ea63cc58d177d31de38d87490a1a170c2134c71882210f2636c6310c7d31ae2b48f8c98d31044632c38f087931862c787890d2215fa62ec389087d316633c86ad0b011b0e34886c298ab0e3c2914c4f8dce3e7c8504c4d8952124a61bc453186e10a2624c4f10b0931161e88490987f13d40154c378d7230ce3c0861498531cc438e84289843163c2c04c1d85220cda60ac7790c29303e07f843c981b) (ReplayFast.packedGroup 6 0x28c0f8818d01ca02dc053800f06960d1a001c4c90005003e1cc818d003a02741cf83a7001e07c405c86750196150419e836a8ceb017c44d806118ea18fa2a0c03102fe1cbc0d182cd0d4a081c7958f330d063af4078841d07f10dae07280b7014e0d1e65e82ac83e30274007818d01ca018402f812b089a1e6400e818d00ae0e9c1b584c908ce11cc2a087ab0f5a1eec0c183e5080a17f40d286110d4a1a843bb90370de61c94225814d03e202e6031805f1136346431f409d831a057c007805f11360274609863e813b003c00e809d00be226c1ea8e750c7d027602f889b07320f5c6bc863e801f00740c6805f1136029c007863d013a137405c815302aa0d1c3da809b04ca39c40db82d08173007404e84e109ba12a42a08311062602dc05380b8868f38fc1a387ce8a83113423384730f561eb43dd83f7880a17f4198c4470d7a30ca04ec0a3013a0634072833102e21ed41b5c0030f5d0cc631e801d00be226c33a82d1069a0cc204ec01d00c60d1c04e8e0d06d6082c708436b80c6383431e805f113602dc053834d055a081c12f8e088147028c0c6409d831a057c1a3809d003a00c4001817f016e029c40487af047a0c4405cc2ad01720b4204ec18d00c239546fd800301390d1e05a80192075027605b80610036057c3d7831304661f347288241048618f402f889b017202747564331816e029c82842d18a823b44083c2071d5902e60078736813b02dc053834d0559007602f818d1bba36f400e84c900be2f5c44d80b90c7d007602f80611b6a063400e8dbd02fe032c08390370d4a000c0d2815302be02746d74003899e000a04ec05f05a202746e842d180be01846da817f0196041c81b86a500c6372c05a801900ea09ec16883f706d6069204ec0a7001e026c031805f1b96027412c8dc3035f08146ea408582be021204ec0a7001e096c04d401d803a13840c6805f1bba0074233809c8173017c0308db502fe032c0318dcb016e02d402b87a1034a1a9481b814d0f360b1c6f183470661027602f8dbd00c236d40bf84c917ae226c04e85ad0b6a0d3405c90370d4a1e840d240b980be01846da80cb00c6372c05a8057029a1e6c16383391bc5027602f8bd7113601846da817f0992032c0318dcb0732015c3b38de701721e8404e81af1f2e370a3d0c0b500be00640a9836b82aa36da04ec03f034a1a9435586830d1603c41fe836b013a19223b3c05f00c236d40bf83f91b8600f43b38daf0edf057c3b7476780be01846da817f00c6372c5eb889b00ae0f540db8de91baa01dc1f18e308173156c05c80b707be06dc2d886750a4613c42d44675801e006c3a581e2888b00dc3b3436d9f1a07ce2f1843c836b0e3c710401d80be37740308db50fda37ac6de8399003a003c80984cf036a187430d846d060237bc1cb8fbf1fc106d602f818d00c236d43f68dbd2026133c1f28443088a05fc06580631b962f645ea884d0cea0da401f839d1bde18443bb81b50f42015c1b688490ab6212c3fd82c703e6193a1b6c36d07fa1a2c00646758ab2184433a83a88fdb110422a84590ff221320c6c7ed00be37740c68e329bdf017c6f3839d1bdd38ce733901a9c6309d401647ed873e063478c87ed024a38ea710c4ef1f19206e3bf8616836f02dc053834d0eea0ab20c6c1b7103606342678e28831b017c6d983a71c8638c40308e21031a0f9402b8e3d005938c60318e3104ea0a0c71985ab1c8938f603880771bf20f5471e481b9036399e09287ec9c83196c30b4e3f816a006432f4e2f8db20b1240dc7ed103610dc71a481b80be206c6ee48158bfa18523f6c1b70fda205402f84a900c237ac6da84cb0882136441c4815874a20541058f069063184c7e682c08fdb1fb480883a51c7d1fb60db84a9003620c426c8e411cce1fb440a4831873220c46bc8e2f1ceb0e7c6bd4831906218fa733c06100be36f46f584d51b6a110441c4e638b2207741628e619ade1452720c25f0dfd150614d820b1da106de0db84e10a8136de0a48db69c5f017c5eb4d899a1235b26bcc01d001e17dc2fa8396805b1bcc0164327864e0f0a418c0b900c6017c00e8d9d000f001c1f441b79af220c40db4d4b893a352a6bcc541036e04942338fc710370e640318d888f6335e485045418f621fe4426805f0a82206c417845f208638066f5839f1e71206e70081b7103615040928fc69c0306dc40d883180be04946ee481b8a8202e405a88311e7e411c21c45418f621fe442681b700be006c40d8437071e2054424855310623d042a08dea90371fe4426805f003620bc22f8e0110362052700c39900c6017c0928ddd1b133b5c1d38f2507f23e8a6c2c5bd058120c63d887f91062213267cc77910a71b446b6483188b220e240dcdeb0fd215062a087ed840e1fb240ac063201e3b823f6c3a51d851fa61d283a71e8106de3d8805f1b660e9c7218e35074a38fc30e87ed109a0e7c80d80631c621fa41c78839036e21223f4c05f1b660e9c721901b00c638c41cc87e88fdb017c6d983a71c860e9471f901b00c638c41cc84670fd30fe41038e2e836f17f430887790eee1d243928cf9040e14420dac1b7036a19523f1c6110caa1dda3eec65b0c211ec626480028f4b1b5485b821a8e57139c2c6850e8d5f13bc28f46758d5e1e02335c4e50a19150628d8ade8a7b1b4416244d38a82)) (q (ReplayFast.packedGroup 6 0x1541cb50f98bf641ca60ac2b10ce2305287bc5bd057d43d624e84a113f943ce24e84a116f943c62298b68a1df15b431350ed88ba2982858c4a5216143ae2c7895ca1d3427c83550e79a2a0fc42d650e58b1e24ba871c5f11c29350e6a1842e866b153422c8334a1c312844564335866a185286fc68d0eed423627285fb2119437615886030ca9436e2c6858f125126c62fd89b0987f149428f8393187d436684d83449ef33de45a250d79ade0b1284fd09f0b6942f685e85b49c47388c41750d5905e2b72869c4051d7b3af46b64cad860232b2586c45308be2c32641c5ef1905431e30490c6a1a3077481cd0391ea5433e2508908a19b03b46b689429edf03b425290911ede3b12865c5530e1143262b090c786021732862c45314ad41de2fd9076a187164c2d850c18ac616b285fc1dd21770ac415f4f7186c63dc2717ce2f0c7142d62b385ac9847156c83d84d30b661e6461150b1a122264a852c45308ba2d8a851c1dd05890d96014801706c9427605f80ad2129426e14d85b4a1330fc40605095855a3932849ce510a850d961b2835d0171424622e908981da3b12843cb4b094623ba38bc1a10e2d42166b782c2a1031d3c3a886d90d7242041614ec58b763b12841c45313e542062e3842ca0ff15142d6507d8bf6153c6c4507b89de156c28f507983b232da83bc5470c2532ce659842ca0e717c45dd5071876601241dd506b87e216a2834c58d0cf5419e2038e94a0cb18ac273858d20c33e042875039856240e282dc2990b613d8631584e70b1a3d8262ccc590fd541663bc86df1e95414685082c10562288a826c7030c29412e2ff8a58a08f096c1ef4c0f8722303a821c30f0e8940fe2f585ed14192d96230845916c940ee18c8e0ca037000c414501388d61b82808c39107bd403e09b8bc6977f17f45df4ff7804a009c11d80bf1a293b8e05d80bd1dc53f860c983369f8f04d45e34c0988ba302430b4fbf804a197a7d6c0e505813e8e15882c29f2f0e148244f8fa13218527bcc45716693dbe2298b62975f16345d74f398bea3daa604c7790e36302274ac62b09d217ec3388e949a2f18bc2f88d169e371ae43a74f0b87e20a4c7714f05839206ec28f4ee3847600a468a4ed188a62d922afc3850abd3b1630a8d798ef21b4438d8d789d7b34fc2144ea1a072185a74ac7790c253a1e18b8fb49b0b19ec33b87791f3e36143094e838aba13bc7414e218aba3882741c6070a7139f636782be95fb115c2308afc8e0714f43bc46fd8e061bf273acb8716ee12ac79f44b5868a12d43094e3d880a38f2670cce11bbd399e2c68ae68e7b3e9c39e4e55802e07a2728c5cb0c7d39361f885b0986f101461b4e479f1e185a722cbc71f5a18a2721c5670a3d38fe1b88f8a9c7b03b461b47dd8fba109a71dc3850a4530de2fe8c369c6701541ef4e31870e0f7a715c6d9058133e667c8f529c471c8c36c8d6c9c230684706cbf71ea538261c98e0583c2148a6fdc569070a0eda6f7c5eb0bde27b26f4c39307bd331602d8cc49bab1de430843ad825a0eb40944c598bda31620b2c1a102c9374603681289b6f11dc0964b1388b611742278b129b6b0c140964be797ce334e26584d519a53166315858d18b136be71584cf1c8d35e62148cb38b8e0b025e8c62f17a131662738c5890c3218430b4cab852616c2651c5ff136930ce22e844f13f12f9e66784cf1b3d2f661828d6297ab18ac5094bbf88ae2eea426c6830c7d212e0cc81128e1b18bc38643f98a8e0fe2424c54f1c450cae13e832a8f3717f43cd476b80f21daa384c58d1e35020e01b80828e0b09f4384402f805e1c1239bc1950e6d06360ca818c810b00dc04245138b1a144a41cc1971ef10ce60cd8338905f1284659414d80b605323f6c07319451ede319814f004e18c47fb80bd1a2a064c002468380be226a298c5310d051ece0218f6e8c430a3c31047a380e201d43db87a30fda1eca415c07300ea2f1a404c3f305260302128c1dd04a11fee0dc81fc8fdb2efc0ee8be70ec11fa62ec85768f9b152c0ea8591196d1eee14482028d631d2435847af804a004c0f4448184060a5c24047ad837208023d5c5e50a7d1cee2f382f683ef0fcc39d41b3836607da3d0c05102011e6e229840508951e6630584ef0a711c0e3f487028dfb1fa437e8df28ed7017c061876a80730e9401c478d8822124a3b7c19519551d9e2f483610ec713ec01546238382188a083cea10416041a0c2c1850f1a192a39bc3ef091a130a396c4fd079e161235ec6bd10d6076443e46bd83a6075444b46838bae173c2ee85e3038a19d614481fe8a83013c04d43f98bf61394396861286d70dac417845710550dae22e845310710d1e04e861685a312742038426813b1de424e8407013907c601b876e836f095c156418d891a052a05cc1e30a45027638d8426803b106c2f4400f86e2114479c4003803a06340018e8b001e3a1c04e8cc900be226c0db409d8062381404e8763013a018472480cb00c63a0c01883990d06081c078820f1cfa107474d83f901470e7c74a409d816a00640a981490f69003e00e800300c6082c7414003803a018c030809d001e000c0bf8e4d0416394a001c01d031a00c41cc806300c20e7c1d38003034a1a9434182d10172082c7268edf01463b9205cc0611e0a3c2c72980a387f2032c20e80f0801f) (ReplayFast.packedGroup 6 0x1ecc03c85a9052e0a64002863f02de0b7623b812b02660c1416e8c8723ef043c0954caba3e602646558236a3eb25544d0899f125e26741598e958bd63a528f9c51b0a2e151404c80790bea18c4624858b0b3e1684119801b18aa023c31f80c102de00a401287b323de137427084a90976113420d81c70bf247c64d08979130626743088405235e3f228f7c477160e45bc7904dd39326262425589829b9337246e951ed857a00aa8f5c29703fd39d67ee80048fbb2c1c73a85eb0c2a1f743bc871b085e2d0c2558b3ca3d32bbc56e84ab15c9479e8b78132a3cb3b2478682051dcd1f765ca8b4b17222df45cb87dd20cd372610882051b91478e7a68bc7136947860a181729087213c42184ab1075477e41a844f1075477657b85511585476e7a8802b01ee10ea7a7cf4f165e15445d14f4fa2123c4c168854f17053c4e39186b90db21e047a78a091eaa278257ecf1315f939d673a8b96a2df0c14088812a9fdb0acc7504e41952618a44f74bd181320f6a568c5f117a12b067208a50957b2af45608ad108b62bb255ed16f08be117455e4f1388be1174590409d95f62bdc5618ad315ca02747e84ecf9e263c0419f8e8c9ba73b3c7f68dd2a3b3106424b51d78c2e1de4368871b01b610bc85089ee81b72a1c54d8f8b1525036606c80db0bd1475623a861ea3a70c0417951d185660ac451051cfa17628a28e6c31318d9472e2628492a24702340ba4eed8832124a735d1230c25270e7768ecf1df639ac18389c303ea268a8dfc0e502e12cc63188f86961746fc1ed4ab9957211645624aff95fe117c2298b0a95ff2cc422c8afea3930dc47c051c78da62b4a730ce61057d1f2e00187ca9d57087c1df85808af7139c2bd4e9f9b823a7c1058eaaa38b12a426e51c38c562d6256ac407080a2b528e0cd3f05a1464e8c98252a37f0fbc5ba45658aca187a237c46f09c13f6e2398fdaa20b101c88251438562450c8a64bbf8bd62efa8dec49d14b5450e2269143087535de1f3827f1aed38562f68e14a28703947d54763a286143a27cc4f90ec546ee1c183d6a3730df421e51b78d161aaa8dac5ed2369401640d850e8a27401428951b18b1a46c25d9c457176546d60ee8bba90371a4c40d4d4d9a9a185a60ac5ff18290f161f583c4a36716442c68974a36318446a6cf5b1a9946be3928776a35b181c2b085cca35718145b4517da2fa1b3a8d4d0f31695469e04a8178a34b07748cf51a38942126c5a151a18ada458a8cfc1d9125d46761818350a337139433850c98c0e43228ccc4a1167d465e07d846d08754656273857c9f0318ac7c051938d921d428c8c4a1093627928c7d0bb1ade35328c6c1dd231740146a6421d8d6208725bfc62d0c562dfa697c67909ce34ba8c4c1f50a55461e1c1915e9ee30fc47b88d149c2b077470a50658bda41928c2cf1b0a29460e14b8f72a3033e3402a81e2976717f45d9517f877e0da41eb517d9f4e121a8b1c47522c545ee05684c4a2a318ac5d2470183621924320c6bb10c50dd6320870106e92f8e2fe8be28a9b25b42a6899c999717d42778cca97bb18ac8a84bbb97ba1b6415f85c10b7a2eea884d10922f5088611082be8fbb171c2de87dca2f7156458251798bfe17ec526517789ea078a6f4c0951bd12bf657e8b4a9c83299422d8a40885739042155175856217fc169516fa2de2b228b9c1d3167d45c614f8340a2df118455c4b1f9492117c51d4b1395ba3f2457b4b0d9d6a377c1038ed8960f2c345898afd160d2c368b78b0d163d45be5998b4908b22c0258fcb1f08a22d9a583cb3b08aa2c1a8b6c5ff0bf629ba05cc029002e13cc05c49d988ae27624f8c45713e145ae50084ab13f521862f588609d27132c26a8e929d233a442678f349cff39fc19f8eaea2d317fc2fe8a2e9f5717c47d54bdd8f062f728b3c5fd0bfe29528b2c46d22c70c0c313516188ae118458a515f81f611ac21f515d81f605e28adc44d087d3eb620185c71f5945662fe845920e5455e0e982be9f5b3eb421e5155837e078a8a9c135091145463168b84a29f074c85d514d8bfe41ca8a5c3f9133545263688726a28f17ec5e751459eba1de42e2902aa28716f480251418096026a89fc0e5089a1c0e3818616a27b03ec21f513b9ade32da0b2c4a302c92c4622b8461162144e62c883f8a26f24342c88880a26b102424250bda17a16b27e2c60908da3f12899c60b09f617a25bdc04b018a026a47fc8ff16f6127c48348ff8936128c47f49ff940a126c4ff51319402126c5045011812a4042897d12f112a127c4fe512f8936128c449512d856235f2895ca6109362972894c5eb1775449e2fe8b60a24b118458751238bf617f45b9512181f610f25e7c5eb179d447e2518b7ca23b34941ef44b5834212d288dcf5b0c2144660728d6ca22f128c44f511589de156c7c6511388b22d8a86bd0d70a25444622c89f2a21f16342c7887ca1d71634875510d83ba264a885c3f10b651d9e30587669673115c59c4a47948e126c5244b3f92de126c4b848e78b1e19ea472c8e50936127c47348e5967e128c47246598cb2184a884c54d1611441e2c68cd91a8d44162048b3aa207164433d4d999a8e36643a74b5f880a2d7a47dc4a511f5416682c86109f033e046a3510183fa150a87bc6d921ed43fe22d8371084d23ee24e84a111f543f637a86faa1f7))) (q (q (ReplayFast.packedGroup 6 0x8848f886110d2e1ddc39281391482074c4eb4a4184963bc234bcdd9040e3b52247c2f30837047c17d40f38172026404e91150f6617d402681e3004a13d40de8f8d0a8a03cc34b804d09ba12a431d81e3004a073420d81bf0bf2123c3088b87174628545ad8ab716ee101c31491491f911a5e31f818907da308c18240f3809a15140f181cd010218cc31f816d09ba12a407985d90d2d03ce31980f3037d1a5e24b85f907a208868f8848f0c222e9450a8ab7190e163c1598220891f1de43bb86d10e4a04e431489fb13de40a4508413995662a4c8148a9a81e7122c1eb40b9960e3bcc7ee86330132027488a85f50172073402681e3215a13d47c68545011e0f5c1e480f305360ab431f80bb02da472c040840308ee47d477b8c870c2e1de436282530b1e284c7f68ab481e7151402681e3037206f485681cd0f66054c0798a4108061764247847702710cae14c85a8827347d416e8ce1060a3bdc64386170ef21b4439382c719820c5c17d811716be063c1958307027236bc555432b9cda0cfc7344139819a04e434b832a948318cc72b40f3837207342548477098a29048b780e508ee03cc6438ef681e7185c381877713de28444fd8725205102e604e901b1fba02e403c85f50a46178c27a80951c6e0f2401585e3028a124c2f284c5033203cc0714e378c6638dc24b4c87990e26827eecef30172026404e808f07ae345405f90949deb2adc18c8a7293873bd44e14fcf818a47ca779c099013a17d427885231f1a312404783cb009a18c43d9807903c642b400d85870b4216ac31f80c102de3bca660cb071e06185c4d08a15156e45c466086289e071de43c186d10dde0d0477a8629053e255277ac29f125d3bce0dc847722de2c1c5204c4989e231242c581bb1d9d02e604c809d01713afe1e683d69b932be44b18afb15ee163c8a34b5f9d3a3cd419f8f0c968344145af8b40984717545f0811f200e3f7c17d80bb19c92c4e0a184929483377c780820b1db128de51b8a3b08ba290204ec099013a156c04790330b4a308a4b5c5d90a7d212e3058cab0bd10bbe4f0903914850276177823d013a16d484f90968e4f275c3148a8285bb2c245968b2b16422784250862b0b1e43e459742d98a9e2caa04ec2ef047a013c3d980790bea145c28d809d018a0ab41ea838f06fe02dc05d80bf050e0a24003863f02da05bc16c84dd23f60c1409484c723b2212a16cc04f0f6601e416e424b8632088c538409d87aa0b642d8804f0bea25ac26e83f302da146c28b87b300f2406c04e87690b5202ec14b837f1b91027680d82ef047a17d4270844d09ba0fcc2548e750a2e151403c821f16260a4c0128029071e023c06084bb0836071c2fc809d0e4e1de43088b5b16ee1014223409d8d8a1c6c80d836900f2020404780c1097602741258e7f93de0b4450042d987aa0b6260ec1d31c890b661c782d9060a146c3d98b0708ee3c0475a82111bbd2c4e11c8ecf18910b661c782d885db47a4589424b83a60a7c12542d98a2e013c03c85f505b2018c1bf8cab183a0bb47ee82950bd23f8419b81ff0336009424a841a983b001402782ef047a0b641bf807900c632ac310876903da146c28b83690bea11dc5838ef3183a0b9c17285e9080639fc2a287b31cd61de438d90f31d7e3f3c2154ebf8f061bbc3bf90b7238e2b4c19f8ead83a6086260ecf031d7e08fc77a47dd83a618a2171d1a323510b663ee8079009e0bbc28b851b047a0dfc7ee8477160e0c5c2a283690bea3074779901b05b20b8c0e585e9005610647564c1d8f6617d460e900123de31240b7896a9fbb3f742d84ead813a44c430b8a15053e074c75651318f061bbc8b847dd809e0bbc2a2847706fe023c28d8517047a1ecc03c85f523fa1f7480d8cab039600ac07991f68fbb0da458387dd1cff2d6c5cb84a122a22ddc5d284050b1e320a3eec7b30c2e1de4372871b161a1ecc11e8237017602fc2628239004a087c00287dd0836125409a90f3178e074c75f8e7f150543ce4f78a0913c227ec2508f8a8fbb08f411b80bb017e13148f28239038e12442fc82e91d8604ac07287dd226243cc8b951fd8f6601e42fa8c490b3e16844b58ecf02de006c8f780c0a3e73dd42d84ef39e023ad411f8ef2990f2e941118ab685df026417780c5055a0a3464385aca0cf0e9c6ee4c878f66026402782ef018a0f541568289000e0a1c3b480bf017602dc1bf838f00f217d42a285170a3618fc0b6816f23e613748fd8c8700563dfc24b9066a3f732ac0e58c87005547ce1ea84c5092a013c3d9807923f600ac0e582bb20cd0bbe17785b4a3db15344d0506792aa26844cf8979131226744a182b70bd6419a767c58b0b4208ca74fc96708ba2592746c4f10b16429c28f42ef87aa0bba72bc4931c6f05b431f4cab857647b24b5ce750c7d0bbe17785b08f9725e48fa84051305116e4b5899108b625da177c0990f9632ac8f9851b0a2e013c3d980790bea31541bf82ef1cea18fc0b684dd07e616a405d82971b93321c01581cb05760c143974c87a3b2131a397cdc91d3d0bbe3d98153190e02fc05e83f3066e001431f816d02de12548fe802508ee2c1c20d91ff0406071416382ef05ce395c71b8ecf1bbe3a34065872ea3ff11dc0e582bb060a04ca8fec7cb009e1ecc03c802b23f711dc09991f9a3ee0c12643c04f0f96) (ReplayFast.packedGroup 6 0x1d9c0b885f901ca0d9430a904d13ae27144da83191e0504e606d8653013a0d1c1ef83db071e0efc26e84a90f96151409c836593422e942c786fe82730d9409c86170ef21d7461082b30f251f2e3c285ac8f27074c750413995662a1c09c91af1fa10d961b287ca8f0b1e142da46ff95f6268450a8ab7190e0a7c0e987930fb9106e7af857c84e70f4c37f8272868f02746f7865301b602741ef83db06d20f441e58d970a8a0d1c5ad89a1142a2adc5c381d30835365e2da8cc1974e365a1a3c3470c2e1de4368871b19821f7473f434792f20d1c4c44def871e0f7a6e4c1d70c51365e26384dc847f08fc1a04d5f8c5e18ac55a40db813a0f7c1c780da999718bc4e24b5f8c5a18bc5514b1f8702104c21e496b871e4452176c59d0b0d092e278855b0b3a161c31084d281b7036c34b824b22a22e9450a89a116b62e5c55b858f0942357a125c0db013a28544d08b5b172e074c25083db156e0efc1e88629170e1b3c36b84071f4e1ae45d58429026a46fa122cfbf0465090e7ba85b2848301fc17640db8496194c04e824501b6090412183da86cb15644b64243a0f644541c981e3037206f427782430c6625ac66582dd860a11dc790424181b60914125809d05ba1f2c23b8f0f1c3e091c1208ecb163e3be2121c3652216345206dc245013a15142ad86170ef21b4438d824307ba1f2c1b480db21e5090e12285450c2e1de4368875d0ab60efc610809d0e361f2c12580db0486073431482bf156a2a4c5558a9b0b82365a121c52308ee13d411c8b5f1dde384c1218eae81b70da43ee8a931556128406d4b5f96be08fc1238e0e96bf382c1208ea8864f0f4c00283270651091612585b5013a0f6c2a286170ef21c6c36885eb013a0f4417182451fa62d7a6d7c62915552d7e73f8cc1237e4282122c3d1077e1b7c38d86e50da204d45af83df06d239fc660862f0c522f1c122867a99832a8c1688a9298c318c46a940a7814e02dc156424b8ca6261c04e85f50496445483d855b09de0dfc1c981cd0d6612dc0de81e3003600840dc83db1b3a25ac3b384770dfa0bba125c09d07b6194c1258cc10f0a16b2610c9c51422284c49784e904463082125c653130e0d94660901b18c20a1c5d3829b013a151430b83df1bd21de43bf878306d2145c28d86d10dca1c6c85b86ef0682092c0f687cb1d5a43ca6cbc4a10b1e2efa125cd1500fe13141254cf3863226d2125cce119e600ac09a81cb0576365c18c91e30496250a6cbc9c512aa074c8e74c618ca633042f5809d1b2e445483d855b0726078c0dc84d30b260f6c1df8aef15062be45698963094218bc1118c609b2f33043298aef1506477456984a10c5e3722679cce109263dfc01542dda3da156416e4ce1828a3bb2143c287046d1b8e31f86e302e933762628494930f02fc4c34cc1813a194c27883df06d20f6c1e88ba7191e0b8c660851f039a1acc7a78f130cbe39fc0b880e50e0533061468ba70a8a16ac2c38233004a197c8df91d6851b0a1c1468586991f13c483d859d19ba161a61dc4f10a3e3a34611c0551f19307e2ad8d96974f02ec80447859eea1e125afc979175626224c3c0ad05591bfe801898704820f0a329c311013a17d4329863f0dfe0a9c80e8352963f06ec11c46ff862205d40bc81910dfd06f62f281bd2301270e0c9865e8d6700945d34653862202742fa863f0bba148c1f6c68302ea05e403d819101ae307c029800505db0d7401542a186560a6482f41a7854e09ba04ec09d0bea0c440d3863f1f66177c0b58c64834f0274176907b06220cf43d9807902a617d431f85dd0d060624194852307aa00141a583d3064a1acc0b98271022e05f419180d107da13240d386a30d52407c329813b00020c9c11e808d04ce0a843b98d0318750c9e3189001064d1ace1ea80050c62064404c8239064d0bb604e83110f6617d44e1863f03121acc17649c3813a0c443d985f5138618fc0c483ed824a2c1c1f649c385da027220dd1c10c510bb602683110bea18fc176809903c50bb61888173032300a401286330cbe401c05e80b99b3a001204ec0b901f6064405c809d08ce10fa0c8c0b9013a0bb420d81910bce448220dc5f5191e148a0c8c099009a02e404e81e3004a06e439389c30f6605ac32f843d087e064c0c885d9083604a24e1c0b905da3eca393c41122410bb605c809d222a05b40b78313087a10fc20185d90bc6179c2088415089a148c7c684bd039a01340f190ad0a8a06e439385870b56270c18b82ed172e268457d8b8716ee0a7c2558f0885db185c3bb8f030e4a0bb24e1c4bd089a106c79182f313862e5c2678e8a9387185c3bc87770da21c944e182ec8e4f15145ee8727163e0c5c5cb8a15156e2e944d08b87093617c41598cf2963f01340f181b9215a106c6438ef08e4f073422686170ef21b4458f83171e061c9a58fc44d0c2e1de4368804d03c606e485681cd0f66106c09482f3022602ec4ea87271387270c31491ce8837106c1824a37963e118451b40f39f5e0afa05cc0b901e6088622684e081e702e404c809d222a17d407985230a4a177427984f509e218fc0b6816f04421374520cf7d07ad03ce04c804d03c600a407946978be237ba110c2390a8a17942f18079092612a404a84e1203600ac071811f021e080411089a1142a321c0e98ea684430ccc3d9808122da)) (q (ReplayFast.packedGroup 6 0x1d6c1cb48dda21a074c4c547599fa203b43ac8b3b08be117446e8a9d16651d660728fd10bea17cc4bd845d16de076465e875892f703942268fab12f617d465e84e1221a2d8a4bdc44d09c217d42f98b6316ce1d8c2c88cbd12f53fb613081e49fc314447eec5c5057d3f462fb8b3c8eb3079426a8cb08cbb19743ac4fcd8bea011c0f481bb03ca18f43d984b704d53efe2fa85f7168a07644f34ef98b223be27d7c18303e1243e2fa85f31f5e243a59dc5f316753e062c68f80967727e42f985f7167603b447b4bf78bfe2fda5a4c90701da2d227d9c0bd1ef53ebe2fa85f711d211744814fab9f5617cc5bb844d0bea11742aa84e116c53eae2f985f7167617d42fb855516692cce2fb88f313e603b45994d8b8882362a7c2c2b304460c327bfc60323113d7e41487bb0b5d3d3e2528faa9e2717dc7b5448b83aa1caa1b1c36309163452785c0d900551dbe24b876f09213be60ee87629def07643b14ef5871e10e276ac1f51df13b2e31d8267064d2b7e0dc8ade9d2717dc64b4e91929e076448d4e8781720d740024e49a196117c88d4d7d80a610e2176c4f705d934be7248d2f1af939962ce8a249c9f18f40b94e4982be35f2714c2930475389630181f51da9380e2f784a50cf537fe6fc8e2902ae38926bece0302aa37fa697c15b1cc928360e981d514191db63b689af03a624f23b6c1d903aa24620d5c04722a902160af80850eda06aa63fc03300cd0b9e10181ff05ce07120dfc1bf15bd305618881748f2311642fe85590c223f348ab46ab8f221aaa0a5c47902951bce14086f2947317fc2fe8a3886170adc1854bf3832a0522540c46709c11a8e80f86a290cf42147a2485b808e3e340f448599d263a42427c8ad03ea2412426c4ef0aba147a147c1c1051e07f2421c05b00ba0b5a41dc3d1092d20d65a98467171d20a614b82028ec720a42dc876290534514309481d81da20462528ec48ffb12ac63f465b8cb620523fcc5f118291fce1f183fa8fab18cc3a2453b89ee14ea3dfce4d0b3e16123d8c32f06a91e7e0ed86288f3b127c33d468389ce1a4c3568ecb0a1d198e1878bf2899b17b46974493806203340aa813b0cc6019a0e4c237046607242c2436b810a2a040a6433189e2161a05bcf130df102d685080579a7e20ba004c5fd0f61000e3f9849300ae0cc41b5883b0012113442788150ef21c6c3688003016e02d403180610ffa20a417e846b106a12844118369066e204417d86290bca07340ec885889270cc41b5883b089a000c414846b109e20d42508811102a1de438d882306d2101436885eb0c5e18a460a81cd03b2138c42c4009889a20543bc871b00060024414436b90ce0cc423a901a86631e7c02b87f306620dac41d849301ca213c031806101f61efc26688670bfa35f440a82af05621e0c3fe86ef05fa0bec743881c899b000c7d088288927213c030845710ce1fe422084cd1c910dae030805f02610cc641d87f301ca213c41a882f0e461b64850881080af1764198836b232e213c8ef805686d70cc43fc88431ffa176405a80190292124a198c84f00ae0dac433405780ae0cc43fc8866866320ec198805710cd0cc630486070ffa000c414847510b6018c0308ef51c9d015e198881d109e1fcc02b81a10d05015e3ea80570fe51a0e2fc86830c29015e2fc86150f061bbc1a28057068609dc0c783e50ef21b943ce80031f951f564278331103a1fcc2fc86150f021b2c70586838f7e1de436885cb10221f743ea831310990cc678586831dee17e419885d92026406a785cf0b1ded3c4e3728f02866320ec41a84050661111e3bb8725088d3c3e09b86249e17213c1b5c45706d520860768d6c8f3b20ac3ce436b800620842ec836a9e070acc18548598a462162004c46b109e018402f8835001220ba1b5c44d0dc20daa77cc2b705a53bde43387f90d073ff442185cb0bb21a0c2494ef580c6110442d81f51dc13bce1c48c6a8d071a0c05a80190c7e0c440a44ef1839a1c0a777c06300c217942eb82f69ddb18bc15986549dd31b4431782b31f5a1952657ccaf0a59344668886109dab0adc18c82d29d9723ec0e6821f04cd3ab615385b49d53182c3b385e505f507ce0f985229d4f40f40334e8d83360cea1eec09907b915ee2c6857a91f716348ca48e591f6239273fc5831e15351e2c68d468ed7066c3b54e6d8be240fa6d5c609060236aa734c5eb2155193e02d864e9caf05f47c24e37873e00d40334e1f8bda440a686c5ed1a19384e07690a09c1f119c21d4bf797ee184a145c28b20b5382e0d084a309ad37ce2c386210a85365e03c807f07b9321e03d807f092d30862d285b295f313cc1c08f8c95832ddc597845116b52aee57b84e915f12ae62f285d705e9198e80f8662946f05c406e81288a6f14dc2f447cb862205e23c9c19b066d1d9e305853e8dff28dc560465386ca09aa20ac411082a197a1f6c4f503be147a1b2c59d0b4a08ea1a3c4770261029e77a8afa813b02741ef80a7013a0c4c2fa83ed0c7d0a367658df3040e3ba2126c26d04de0a8c11d40db85d217a2053c0db0442029a125c5a1051a16c20dec223049904e655c845308be2aea06dc0a7089a2c1c1c7913c814f194c04e85f501b604e4125911520f6156c2778055039a2ffc1bf83db0b6a42740538b751b3a137435981e3037a122c24681b90a7e) (q (ReplayFast.packedGroup 6 0x41bc34582290e0e0fec0c68571183602845fa8f7d08f2124a0fbc23d02a600bc609418d8e0e0fec60d812f87c2065404f41098bee32c467a8bfd005e054c0af8c2b0193014c0804035803e098467a83d5003e098467a804f003217dc67d803500ce00c46158099020100d61f183c6803f0a8c153823d06d200d400f8fd304c20e7c033903d0cd21c4c06487f319f5032613080670cc2002c12c8ce3003217dc34587071a020324824809708020fec080818d09920f9c6158c8d1a0e08ac0fb830719e1032623c848d191a05f42fb8067092619843338c2b001619fc025810102a61d4c09d8cff01a2046462f401f806a32c44ea839f17f2007c3cb409f8bea18f41548bfb211601e4695401f9d4e19ba00cc5f50be60a9c3d782f70032035406b8d5d060a0494163801f19fe317c6468cb10c961a3c3458728803f17dc2fa809f0026009c1cb80190be60a9c6ae812509c20e6418282c701aa0bdc064801f18fe2d9c3308669205e1a2c084872118b5027e17b82a70be6357418282c70032035c06a801f013e3284639864b1f06199c1d28c7e813f0a9c2f98d5d060a0b1c00c812501aa0bdc064801f074231fc3308669205e1a2c2708b670212316c01c8215190100e62d58c8507ce00e200fc2a70be6357418282c70032049406b80d505ee329c8aa8c7b0e2a31fa00cc0190ba6174408680e30be6065409785f709ba11dc15180250032174c2e8810d01c6064c2e582a70be60bdc0328129060a0bec0ff81950732158c5e94019825e0bdc2fa87af004a0a8c00c810f023e07f467582071a2500662fa87af05ee04bc00c801f17f60f840138013013e30ac01883a307c217d42f985f7072e33d41cf859b1c6d027e06485f505ee04bc1518019003e2fec1f08027002600942f985f700662f641cb809f0476019c2cdc6690d16191c23b409f8b5631d404f8661020b38dc6bd409f8be617d42b783e1205e1bc46c985270b9e172c88082c7020a027c2cd4bd985ee00cc1f083a387320f1c033412f87460bdc03285f50f5e03241538cff00662f64163810f025e31ec7df81051f06199c033915585ee009c00985f50bee0e641cb839f1afd3efe0c582071ae20b7c68f4bd98be62f621d1c2f7054e11342708065074536a66758c391ad32d9c3ac43a3889a17d43d785f307462d9c8fc8cea85ef004c1548bd700da0bdc1d88d5d0bea1ebc0908a9d1a6b361c5f2c3a319ee2d9e2f985f716ce2f94227845713d92f965b385f31a6a3efa5b3c5f50be62d9c7df845303b22e325b3c5f50be617dc227845716cd0e8e2fa8759166630ac61384d5204d0bde1548bd70032007c2e785cb054616b417b85a3018214fc08680250b96174c32183a31ad20bd40908be51b1535a6012864305be35721d1c10d0b96174c2e8812702460bd40c980e285ef0a9c15182a917ae16b400c801f004a172c2e981ff1ad20e8c08782fb05ee32043b98121024e36a46288da308821d626c5cc751b0e310c6c58758a2a30c146ae4d698bea1ebc6b48cf69b03049c6ae4d69854600940ff82091a312c3e2298b0e9ab717cc1828bcc9a6b114c5034bd38bea1ebc69a803317a534d62fa87af00ce19a43458d351b5208546804d3587ca0fea5f2c019003e174c2e88f7b033206540714bd3806230aa2c1cd0319fa09b21d1c5f3060a35a21cec029002e34d211dc23b073a0e6c1cf8da317ca049c6b4423b873208ec3d98d8f074e2f5a11dc5ad073217d431e85f705460e8c8a283db04da160c1ae8397002a08ea1d1cd81074e0e8c5e98d7f024e356a8a2c5f50bee015489ec3db06ba0e5a29dc59d0a7539e63dd828f05d936ee4d6893b03ba29826dcce79041e36e2614c215041236ea39bc40718521212261c4c3015e030225fca5315260c6456941b79536296418c8adc802316b42cf80110c3e176427084bd098a065441d40238c5e2a1a008c47300223e4425e40118b5a167c84f85b5203600440118195018203140db873707b506de0118195002216b42cf913d098d008e2d6914507a211cc2cf909f0b6a18c40db8744802300440118e05097e0e5a8a4c0c7228f0124036514588e612f289ec5b5203612ec7bd80c507a20f6a0dbc497098a17642f180a90b9a162c18181b6a26311cc30f511f8c1e337404e511b880a114c2144f4f81da3d3a7d2cf531f4a3d32886c46309c1442e1c48ca51ae9440e1c78d9699bb01fc03c838507b102be05980af00fe01ec66e4f6184fa193a6ffc5ed1ec114e62ed85e50a711c5e2518716897f02cc0578d3d08ca12fa243c409090d1ed63da8dfe8f57176c3d550f9860617323d2c07f00fa162a21bc437072d0b0e3d282c2a1970e142b483df0a4a38ae32b85b495130e3c0f948c19a8e441c3a885bd1c5522f654488c1094222f2544c4a3094a2a22855c027082e2fce24b8bf30921427656484a31195425e88d8d469c93154c72450958c6e3bde2aa8ef6a10b128c25088e8a07f447c480502b879212e42484e0580fa01fc3b44395872a381280fc4f503be3152073c2b501ce0b02298cd030a62161a804c4a30cf53fb62fa8feca00f0a642c35001879616127fec7491fa340ac2e28510966717cc2fb8b3313c53eae2f985f7160d2d9e0ec8b50967717fc68490ba966730cc4f9497b9406075449347598eb23f4422685f3186613844f9475b80aa) (ReplayFast.packedGroup 6 0x6ec026825b031514de299882889270e14292447b8a8e17ec82e422b87de08aa0a7c149029e0654248442f85fa0d42200c56917b50ffe18c8ac287f719dc2df850c878f3b5432e8f7e87470c3c749439d8aaa2c9a149c4bb162508ce014823304720a4c396436b83b20964162436388ba2f3a1acc4ff03190bde012801303cd0b868c9850e842b18bc894420985c208246dc84cf1d4a083c6e342099852085410484cf1b9d0b861708e81099e3b32170c2e1040e3a142678eea85c336fc2678df4855311d43048598854716843b842838b7e3d7213ec59d218109ee189817284b335bc28842558d621caa11dc2691cfe0f6a11ac3df07b608ae1ae8d14845301fc0318297213108762ec85e705e907f6188835083ef0a9c1a7406780c6019a0e2c4a501da3fcc21741c1873202720d9c1cd18a906b62aa8b8e832f066c262418d87a2162a0c5c09b01563e4411a41859ece0ab20a6c6571ece2752097c31106a5047e1e58a24821702ac0fe40678372019a084c45708ba2b12082c51b07bd037e0e281fe81b713c429140a188f2131a04fc5350a6d023615e80df01b5020e0cb811280cf0d84666406587de0d8a030cc4f1e050166189808d02f1012e6978d8c80732bdc559831914dd00de5368af306322ac201ac96312860c644aa40339ea629b2018c9a1132611744bc401f8ade16b200cccc9054e17cc00c82c722a1006600f8bd71b020062017c04907bd00662708031006a00bc00c81151ac63eac03480331b5100660188035005e00642fb812d008a040404c80330c7a0aa42c1826d098207041b285ac806b00d40984031805e007c2fa85f3054e0c14172803117be04ac56f8bbd09c22d9c26a9027166500c6090802f006200dc6254031824217cc153802f060a0b7c1728063047a00e463d80311ae205fc065814d04b209843d986890d1e34e467f839920a61a2c0d88705194e1c1c0c6812f1b3d00e609080378be617dc2708b0700d22f94019c5f5041900be68c801f005e00cc01a811f179900d603082a7003e356c088809f07c217cc2fb823d17be1384583839909aa0ffc5e68711022e415c5d880831ad22eb41308bbc806700bc08a811b187200bc1538115023a138408d801f0546358c31e829b047a35a467589d504aa05e46058d2d02be020c01b8673121e19bc83681b30a960874395402f806600bc11e8035182631d454a8c42806b04846ae4033803e2f5a018cc1918f62a54625402f805e09846c7820919ed00be1308259003e16ac0178d5d006600c45de4033805e09642d5804b04c2007c0198031900e00c2019cbb5178a00cc03a83e7024a33140508bde8063012c2fa85cf0b9617cc2a1856f153a00c401983b11a6900ce5da8bc5176205fc03a83e70196193a018c121024a0ed2017c5ab04c2007c5f487b307622a746d38d5d02422f9200fc0190be60a9c00f803104b2357418282c700660b7c1708035007216ac103802e809709ec1418d40805f01646858c63005e349c03a817f1f0635da01cc0351aba0a9c2f9830500660b8416f82c70062007c00c823b18fe19848178207005f17dc631814d0c9630bc648816b005d00d66ae82a70be60c1401982df003e081c65a4033803e00cc01a821519ad00d66ae85f3054e00d408f803318b6049461380cb1986062c01c8305058e16ac66d83e7031900ce6ae8035023e31d400f80390362357401a8125006208f40bf8033187a09f4025821518a1012e03a80590b56314c1f38ff9208a414c81e82291c6e15e462083d5188d00ce00f8039036201d42e985cb054e17cc6ae8305006a047c17d8063058e00c403c803300b200642fa80cb029a1a247c186450cce0d640338399047615bc0fc802b009e041201cc03104b234ca01ac2a70be6357418282c70062096400f8065003217dc084804b025600bc0a9816b006a32546338d39021632e201ac03100ca17cc1538d5d003e0c14084804b025617dc00c802f02d60b1c11e81b10072330c62d8035191100e601880650be60a9c6ae801f060a0424025812b0bee0064017816b02a60b1c01c8c6f193a35c4085c4d5030900e600f81b1006201942f982a71aba04ac2fb8019005e05ac18282c7047a00e463d8ca7006b00d43254039803e06c40188065025617dc00c802f02d600cc11e810b18ae1c1435d86c1207a1a2c03380390475042e0c0803100ca17cc1538d5d025617dc00c802f02a60c14163801f09aa069435290370142042a025c11705ca012a084c2a70be63574182801f00ca039409582e50212081c68f418d80ea3d82025c207185d00d634490530e0900c600f8033054e00d40338661205e00c460585f3060a012c1638bed031a047c5fc814d17e106360258bed183204263ac80a189c22d9a025c5f3060a0b1c092811718322fc4270804b17f100c601a803080972d9c0bf810a806b18f400f81cd04da0a9c11e83a51826081c01a828f1b0e357416382e5024a31d4621836b199100d62f98d131a3e0c14092811f058e30bc6318a95196900c611e847a805f012c080401f803e00bc1308cf6805f33dc1cc914507bd007e00f80190bee08f401a81090062331c608802f02a6057c3d08c40806308f41ed803108f62fe2018c5f500aa07a40dc81ad003617dc12a839d003208f40fb87a108f630146008bed04f600c403386610cd2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xc7a842d589561dc20acc4a50942237a09dc0e1092903461a0821f05360e32005c2b7187a0c6416a8e57068603440ac813b0016129a6d4c3110e89369e0ec84e50562437473e4d9ba04635bc3e64d9988e613826c9c31301320f740bb83bf22a5363604d80171ef9361627b8df283d307a439545038c96140c16841e983d21d42358c6b11f2136062298b149af717a4113c003044d05261e88c45092a3da420c81489aef18b47b24d6386fa10e223dc2b308f5356e18883568007000c80d4d51880a192a6a5cec91be2081c7734d459cf6133c75b4bc1840a2f02001ca9d000535062028bf09a6b12a489a423f863208fc7a6485b90b6397a699c4570ee134be1b48c9a98ff0ac463f4d2d89ca0daa32dc4530cb62e662528b989a57129488d4d1b8c0e15da3f1c4050fc52e662298822965308446e64b2590b639722edc5db1732155c59445db8aa2152c59245398bca176c2f085e70a7e460c29c436586ca15ba1b6c38f06d90ea62728557075114862b5861f0bae1482645c56708da322a4bdc4f50372147a3ccc3191daa346c63346c985661b443148671039a138c28f465391ba25ea1fed16b1411083631e835683d31b240de410b808e06e4106806d0156339408584b703d2078c3d98652810f021c1fe4653998a194a085c047041a01b40558ce50372042c3cc8047041a01b40558ce50372406235bc5fd2095021e35b80869a4f3d4421e444188823c2242dcf3108823cba106c20d1a4e06e442d81b90b6508362b4820c958f10245634c438c6617a420bc419082e00aa42dc04703d213bc42d46758bc6310a2d9c67523d616ca3ccc1b90f3207a2693c1b9008e0e140f44d13808e07a2106c0470419344621a8f768d2b1e84064852287531a4c34a86a70a220ea4103852c9a1701340f44d078c5e2ada27fc4ff0462161a404c5f1094a03b471740e38832038a03ec07d101130e661c88c8996b13940ec8cb499f712ac58a44499aa21842081c4ab0812189422481350206067267ac45f08ba259a085c10b00d9017e02f80451e1533ce0ea919e99e30a448034cdb93f6114c4f74cd787e616c2666c3771d7d314e2da83db018a15021bdc56918a60fb41bd42e18b220a7c0ea82e09993110472d4027832a0fbc7ef80271b3915061ed854107ad331e0ec90230a9644ea662d07b0ab6330e12f85b4997307343144cb58a961442650cef50bc631520f7c2bd03dd32761898916992b11ac65446698cd20d0a648cd3f1a953236316862f1379322609b8c3c8f1f0c643c78e24990b17b47c04c8184ba099429183d50b1531fe2ff8830962f237c24f8b1698eb17ac6c24c73847616c2637c54f0ab2277a633c5fb0a9e184a631c90908ba23ba62fc555122102de05b834298bb0c6415b82c10d9e1b6436886db0f061be4734428b85160cda109c2130c51316e5a180ed140107fe0ff8d03051209a2629cc531f19040601380170201315e62682c498a730340f0852498a304dc8be90a0852b087414a873a9143268c45080ed143531364e288c901da2a4a61ccc3911b1311e67989c49887038c27c4c3d86320c2a61cc319116d30be250889498530acc5f6c1d917d9234684e84a509422342613cc11141d306e501889703422742575ce6715d5306650988c501da2a3a609c08904d1032e065844498232d4c7b78910981704d46264aaf93822a2c55288c3178a2aba223c5fd081212ac223861094e718145394c0581ea03f40154c01894243fa39bc49d0e6d2fe61e690aa837b163c0de41a382fe068a0b4c4a502d12ede2518bb685530c041544bf58c62410a139d01d04e52f8e3188c9281a70a9c06947b185fa1ec22f7c5ef17c52fc62f78d9a97db16348c54bbb8be22eea5f4c58d1b312f962fe833497b3163c8c64bd38b1a463a128c59104a1069e18781a6979f13248cc4bcd857644ca5e2c4a521212ed60458e30976301447e0473b8bb21cea5d6ce0107360e946f34b3381fe03dc27c4adf852a080a54acf1b1045289607d809d13ab11ac62e490f8de21212234c4690bb22f0a414c56b070a3e342eb91d4902b155c30284e50ff707d429647f38c063b523f4c5671f111f3e0ff8cfd09ea147a3cbc561060636b23b8cd45102906ee0dd8e288e5b0a9c85981a68d5f181c7418fbd0d5e0a5c3fd4729894619da390c46b193d1c561888e92885f0c44217471383f2072a388c37908711c1618c830b02aa3832378c3bf07ad1b062a881f51dc907de18781f68d630e5c02783da87f30fe41b490770ef23ba43bb46a595a603b446c468f9c5209a2345c4f1013a1a261c28c6a8cff01d483a443780a610da339c4a310e519be09b830a8cd33eec16946678bfe19862f590b88cbb07642e4464b8c5e0adc3384647a32e11b43f445c98be219e431c86930db21722322c59103ba1d2436885c99fba143a2dfc18d0bc620ea20acb2f1642115c58a4171882a05c22cdcf9d025d1236113858a80370a640cd859b003616fc3e7813e8037066c1f984c50532066c2cd85c9062205e400d85ab09c204941ab4063880a17f4688401b83360fcc263806300360c440cd829907e6123419d82fd06ae3bbc3b3832b054e3b3a2e4c2990f2516fe0cd82990ee601ec2cdcc15066d166627286010b91160e1598e608a8f10441e8876f0879096e2c691c8831713c40c680db1cde) (ReplayFast.packedGroup 6 0x124c2fa8ead035637ea29acb1b11c22c1484889de8a5f2d5440e89128a3b0e3c6528ef4891f14941bf8c3e885f1514756442797fe15141dccaf9071e0db47c683b789ea301216cc55905b10eb66ce828b0b6a0f6c1308ba6868f16b48748c5285e7164410a42bd86f2150202fc05f039315540e4423586224572109c21d01bd07262a78b9a838715542ac8b2280d307242c4405f80d2151402f832f091d017e2a280690a763ab45ff85b5085e0aac02f85ad09ba0fcc3b884bb077208d202fc60b00d20bf42a282130b6a0aac152842f0c1e2ffc15e852f018204441a88ab905ea0bc431d863d03860bcc080805f068d0bce088860f1b6d0af603482130a5e0bf45ff85450b6a237c088860b05ea0aec15e83510c7a18ec55c842f05e60404064805f076d0bce2a280690a5e0bf45ff85b511be0444756842f075a4474094421380d20bf421380a9065e04441a8821d157218ec28e80fd042601b4179421388d6084a28ec129025a10f42359146891f14745ff854511be16d2213cbff00d215142da851d11bd0fde5888b1c85e715142d685a30b6a0aac1dd832f1d5a2ffc17983df1fea226c7ec42f38bee182c029843506fa3a1c655834d013e0bca1dec4110edd0eee5ff854511be308406043b99b1a314a1c5ce8522510de6054917a85d70c3c396408b8d7a128c329406987160e74045846b17fe151403481f905d60b7c1d98379180a04b2034c39d01160e2c86085a50b4611ac5ff854500d20eec3b387ab09f201ac08780f50cea0302139c00704e50e2e1ce808b08d62ffc2a2907f0b460e2c088907107663aa41bc8e8703f214d4081438b873a022c83f85a30b4a11ac5ff8545018201ac1c183bc80d311ac034838b07710f361c183b286ef15545c042138bee2ffc2a283b320e20de442541038bee129c425408b811612a41ce8a9d1d4e3a0c1fb8ebe81170e7474284270c2a1e0c377808b062e151484d8eb68117040c04584f70b3a41520fdc62f1899022e081839d042607e40fd8bff079a022c1bb43f5903a24421bbc39d1abe109c26f85450b6a0a6c75f81ad0942123a045c37701150f361e483f481173384060808b176a0f34015448f9d0a18543bc871b1d063a4c0d688bf104644a40d0850912210dde088848e82070e7413e839d0206168c8604103873a137c1bb88e5042607ec2138bff1d9a03044728e850c2a1ddc39287790dbe1c6c7418ebf035a446c0818c5b12013b3674284270c2a1de438d854500d63a0c1db8ebf06d2208a1bbc52f04260e74742842709be18543bc871b03f60ddc7418ebf05c6446c6fa854520650dde0478fd507b60ddc68a48bf9f1e3a4a29dc59d0b590fd62d183f4891f050c0ce442789be3a9a109c39d1d0a182c2a2853b09be3a9c6af86150ef21e0c368871b0dde123c18b8e831d7e3adc0d6840509422efc2138509141e084c558448f8c16151424787ab117e0bca247c39d0c1615143d5848f07753afe2aa8b529d4f3a9c2aa8f789d6f0d047494ea78aaa4292752c55513313a4e2aa8af29d0b17f4741c55516e13a060fc8e7f087610e41be8c049cff104c2538c05072210fa73ec4c5032a125a733c5e3166610ea045c495028603041ed84910116105a71ec2671a1609aa1cec559073919d60c986749c23436c5094d7d9afa10ea617c4a5185d0b5624d82d498a3127c6284d5b894a38f2587c463193d038e0a280e2960318ac5ce49dd865e030246dd085094a240a13dc4a313b905660ac827b11b51a0e0048b2e882b18c4789427b82b2128c5804009948617fc13d800900462c9c471841515022c842518b0f0bee16342c88b2d166225b220ac8e30bfe2c243418b070c2a10543bc4503880e140a341cb2704422c2447185ff082a1de42aa8610882b1b4441089e084f700241ff868314862a0420a827a961f15543304b03961e2c0a5f5cd81161109ee4718ac31c222c820fecd5b03fa32ec0cd84dc80130024188827b0d06399c2268beb0bbe3f5a733c3110bee31b42f58023150e2c9c5218b21165a17fc2c684e70c2a1de4325840313c243448a1896d09360e8c58c468384f6290c5938b0713c2076481c44498b1a1a0a13dc27b14850c2e10f80d284f717fc5438b27044215544f081d9089100261ff8a4300122a1c5938a81082a3d4c3bc86e5061603ec09a827b12da43444f0400994862a1c59380091611398604c81748013278458a8453001243440728cbd12d9134e14784d2945703b441843ff9cbe28ac72f83ff14e9397e5438319148508e60e382389cbb17b46984e5b855616c272bc4a30cc10b5622b82d49c6f0c5431f43f989ca17ec2f583f89647153c591416782ce1222718c36901ca456a717c4a70875229645284a3147538a61118bae9c1b0acc5ec4e019ada37d60728cbc9be70da46f3cfad0ff127664ec89dc9b9f35345094adb86262b6a6e6c5e30a85371e0c981729a4f35bc65a40038006349a03ec00300f9310e0018c42882f000c20b4675800619d25d8c003176130160018c0486f7000c1bd4b3380062cca246c003091913e600184f88b37000c2cd42a380060a8a425c003109530360018c0c8987000c2614dbf80063eca120c003048136e600191da9957000c6554c3f800630fa5fdc00317f51dce001877291bf000c7ce477180063dea060c003018100ae001802a894f)) (q (ReplayFast.packedGroup 6 0x273c85f895a8d7f16347a987770c5617fc158841f20e5194685f847c88ff2b2c4ab90bf139111f60208c7909ce18ac2ff82b11ada07443fc884306b6033c328864d0d7e103c23e847f0af62ebc61e827f10c537ce2c68df29bf7269c5258ef9126d36de20285ff1b6d37ce8d884e7212e379e0e6836907b936fe2c68e029b6f13a474a852d05961e6a6c9c4051d291ca64438729135936362c790088b2b31c44e6452989d216542944d8194ae3be449c4d59839a03945444507a0720da42838de69aaf17c47764d11861e448a2edc1c30bb51e662fd879894e717f4539444788ae111a141c5b7050522fe1af8d10816702b405944f389e622fa6aac4132371010e31d8043008a05e2487c49b121d35462f88ee89813128460443fb8bda0fea1e3c603078d0d8e25083628f471a443d146af8aba1aba3e7c2890f9d16662f68598850718d41414d2f8be243724b8c62f1aa9116e4b8845a816702cc6df4cf58e9217ac77c84e71a8e24e449883690bfa3ba2004c60f00110f7656d8eab07b9338618c895097b30ac45ec4cd58c2e1de436887490c56139c6f98d46998b34bc89749719d3e33d42308970994b3c5c637c0370b2200d220fc5eb09ce441c20f865497d72fac22c845f1679317e464849f1545316e5ca84a116b1310e5a984a1171d30fe81f849b093e242247ec49b094623f2617c8d3093e2b82610ca4b09422982602c86d094624ea523ca47094246f2562cac51c062332563cac715892eee2f586770cc21bd42dc85fd0bfe143452b4b8b86d2364a276ca4f134e24dc7c28a1a835b066c65d4131826206b4041437589da13ac1ba4b4581ca31c259fcfb113152ce6453845311512c764d6845d134d2c3e22e90828f13298425188ae8e23431452545098bfa17fc52b41ad826603540984159866600dc8288c1b1d1105060a081590a8a11ac1e6419d88d610ec2358711180905060ac8509035a3e5c02f85451d5a0ccc3c4860f060a35646ab8f6a821b0504086819c95eb18a485d8a2294d713a46a84a5d88ba2ce22d2c5a508ba43c2284c1ad0a8a0eb4284457f803218fa284c159153a15fc02f86b71d4e18543bc8c5f1d7e3a0c40e8e030cb6142450745398ba614e24d8d0a51ef10fc62ff89b0835b06b41f881590a8a124c526cde922ee1a220d6c1ad039128fe5aa845d1721257e531845d14990fc60d681590a8a16d485e85ad03920fc44af4243809a090a4afc493070a195c1ec42aba072273a0d6c2ab035a461c0ac41ad82b2157c0d649418bea3d9a0d6c159153a06b21c5caef09422b4a0d6c38b035a128475f438b87162a740ac44cd94ce11745294427815602a4056833b0b350e2e0ac855f2182164c1c585ff1abe3a940d68ebf08ba185466a8779163a38421c5cd5f00be109c1c58809099a29b2470cb3f1492128c45348db8b1a267a404c809127a16344a048098b1e1644535478980be155401b45358b1e2e721c5c535084e088c1c54691a21e44da29ac05f0aaa288a231c46b19350eee8d989730b1e2d3a1cec62b12290aae0ac855f02b20aac1ce855510fa12942518973221a262a1cec1590aaa0e741dd844d1ea61de4368914f112e129425189e908c6280a1ddc545079a138484288db16890e7602f88af094a128c24f853514c22c3c52e42ab82b20aac708839d071617fc2aa887d07761134896908901ca32544b943bb82b2151427083cd131642444b9439d82b215142c78591084e24340e99039089a13841e68b8b21222d3a155c2ab071617fc0ac85450afe44a422684e1079a3a9a1c5c05f0aaa24f2155c2ab02b217ac2a2857f0cf619dc37c8f9f0716113427083cd073a15548a789d118361b4a1cec427073a14d21c5d1290bfe0e2a1cec62b00be15543b689af101222ba1c5c05f0aaa1db45dd89ae85570e2c2a2857f02b243042d185b505560eec54e8cd51d4e0e0c64a8ff507bd0e2e213857f02b243042c9805f0bd61e24348838b23760efc1ce457f8aaa2c021c5c159153a017c29a838b08ba1554530453580be1554525438b884e18ac1c5442780be1554535439d9bfe15fc1118a22836b28fc2c7893482b30564213839c82b314d40da88e102b24422470c1b518dd05662a7855902b206d44708221103905662ac81b502b114d6307809d07390ef657a858f12bd05660ac854f0a690bbe1de8c7c836b15141ce81b505de156458442ef85de117c6c042ef873a41ec0e6805f0ab20bba5e7c9ef2072294a5daca130b1e24825bac4a5219d2cfe25290e0966b116422f8b349647088c7d24b1d8da2453a588c12506a12c161c7852495732f3c59f849d130922fe1bf8f8c8f5702441ed4771809a01440bc4767985e223c25189e685b30e141ef41ab871e3e3202fc05f0a8a0eb402f854505b216b484f85b503560ab42af8f750e5b13c434441ab8a8a017c0d582d88ceb301470744bb8976137216cc05f0a8a0b641d6c5f50b5a16d41d6867507e242f45ed825f18d919d615383db1cea1dd21d6c5b5054e16b42fa911520f6168c662837f0c7e0eb405c42d980be183c04e82d920f63f8c88a907b00aa13bc30585f517fe151429f8cab03f216b42da8c53188616742d1865716e9055e70e8e7702ae3a72197c2fd065e044417845a59696115c59e410982122b5c2298ac88487026c32b824283571a242eb85dd0bc6) (ReplayFast.packedGroup 6 0x184c3bb86db0ef21b440e7865906322a5a0e7c5ff0282184c3bb86db0ef21b440e7865906322a920e7c5ff0c261de43688d6d167600f43bb86db0562210c3c186ef0f021b2c34d862b0bd611fc07384b51f6a382c5dc829d040a073c19084b105ae405422184eb0ca911fe2ff86130eee1b6c3bc86d10cb20c6446144718282033c20785ff0c261de4368862b212e141c155912f222e11e420e85ff0282184c3c186ef0ef21b9400589be881f17fc30987790da238747008a0e879b0c6461e815517ed09ee13d888c86b717fc22682b9220e003466282aa85730ae48928b628573116459342ab8c561634333421781f617fc30987790bd6139c84b8cd506d2448463884030c9626fc24d89bc842b0da46384109a206407c73f8ef4819f033c08482ab0c5617fc0a086130ef21b4410a82b906b6163c10b8e03229e222a1adc91d10e220844ab42b99502042210ac5ff0c261de4368860f060a085410b82b9079a272a15cc5ff0c26085410b87770e4a1dfc35387790c5617ac202845305722354252888b119622e42ad86c8857311c42b48f26842f1dfc35387790da217fc4e490bb039a41ec46642158bfe184c3bc86d108ce1d0c15c821508b2085c4e542b98da2271c10bc40f217508564db84671e4e156c10a84030bc63a541ca8819203e129a10ac4671de904e656a8ac6819f085c15581410bfe184c3bc87490da2085415c80cf02721c244e44139827239d215cc62b0bfe184c3bc86d1042a15d4883858d06b611fc21285ee842b274446988211595033e11e83990bfe184c3bc875d0e921ddc31585eb0b1a139c63c91070e560da40208575019e222c4e587db139203a42298425080a0dbc1eb82150caa0efc15c8baf0af6192413f8640819f17fc88386130ef21d2439580410eba31e4273858d0eee1b6c31585eb0562074433388430ce22b1420f80cf08163e4a2bac71b10a6222c4e58d2b1391085e08482ab028223442ff86130ef21b7c233862b042e0394713843b087e100c1b4910715b2274455f8ae1185e11648a687f90aea34d426c42178bfe184c3bc86d10c5617ac10b8d6d0b1a441c445867b06d2127c64d89cc91a3050464a85ff0c261de436880e5042e26dc6ba45958c563632084c109055605047a48595128a234446ac5ff0c221ddc392877f0d4e1de438d88d51396271c4e4890f1f1523562ff86110eee1c943bf86a70ef21b4485d81cd20f6232c41088cd8ff62b32465c8cd119636dc46a49458b2a05042ff8f490c221dfc3538945071e44543fd89d2928b05042ff8f490c223a143bc4595828217fc7a486110ef216544a289c713a239244e44595828217fc315895d1116273c4e884a30b2925760a08f4919aa2bca084c2ab219604221e6c82111990426155862b0bfe05041e681090c221de44a2888b13a236fc4e4494591a225144acc62b0bd641a21e6c14108d61b841e684030ac626dc74a8af6928b2b9c5658bc511a516562c6866085570aac3b28594921f0da46db911513a51d9654e86808b2b16540a082ab121e2a742ff841d02721d92487c0e5121d1c2638489c6921f18ac2ff81410bd6184c3bc86d1121e35b41ad89d1080a139c4db8670921f17fc368875d1ada27444e584531be516560a082ab153a165454081388b2b17fc2ca8765997a18443bc87490da225722cac5ff01ca03ec6c489c885570aac2ca86818c1e02721dec7650d010aae2ca81410bfe0aac08486110eee18ac1de8ac915ae10142af8ae909d234bc4e743bd8b2a05042ff82ab021218443bc862b0bd6157c48783631f2e163c1de895914d62512487c493039a40e44e44595855616540a085ff021218443bc85eb15922b5c573840509ce192c53d4595828217fc15581090c221de42ca890e92b70264604490f828217fc315890f15960d8c65e90ea921f17fc30887790eba1b44315858d1be60d8c23f45958e36039467c89c9105e272a155c2ab230e3d22155c59501f6243c54481cd0555243e0a085ff0c221de436f80fb071e2a248908c71039a100c81c89cd139612ac4874595828217fc30887790eba1b443a4859515ce2bac2738d470e560da40e683dd12b516560a080fb15e618ac2ff858d19aa441c8948369093616525aed095134d1a1e63e8c9b01ca0da4460464d828217fc3158660881f0734650437391e6127c5ae435b939625645ec8ad8842f35b44e8400d8bfe184c3bc86d11ada2cec01e87770db60ac4421875d0c5617ac2c684e718f2441c0e882171c06199c33880e7093e0d6c326800d081e1a1c22c83728e8715a48854217807a184c3bc875d0c5617ac2738c79220e074433880cf06b6085c3a14ea78c261de43ae858d09ce441c6f38f5c83bf077c29149b7856226da6bac6130ef218ac2f584e7220e19c41b48d7499c3050432c914f19c12d3e5a78e9d83b242ea394c6170ef618ac2f5872910c23a743c44ea59f2e027274fc4e7200a379c6a34e9d89ce16340ec90048cb317fc85d86591d2708148ba4d75880635d23fdc4e90ff53a260e68a889d0b1b4485d8d591ad9124e2b4849281ef03fc07b8c0c9d07082c77d4e778946218273ac5ff0c221de43a481d90e55257673a895d229e274273ac72b03b2075448e4e1d8bfe18443bc875d1be530160a085eb101219ec3c48c051df21ca26ffc4a11b7526de15b89b692b7))) (q (q (ReplayFast.packedGroup 6 0x15a428e4165801610b4881838f0c560504430858f02ca26b449d901f03e6039407a80fd0e0630340d941658282002c30b87810d961ddc392877f0d4e1de4368862b085a21842c7838f0c1e059448c893912661f1c51291151f5a17f4165886d127e12d40da80e71c1613a4294833504f212cc327844a82cb050400586170f021b2c3bc86d10d361ddc881838f203e0424275850303e6039407a80fd02ca30344d48ef118a907ce1ad81f282cb17f488180e501ea03f42198c0d18aa073482688870342059416a89aa8a07002c4d291691f5a445451984e91aae285a275c38f209110b6005862b028213ac2168a610b1a459c330442d88ae10b42c68a5689d7002c315814110c2163453644d186d22eea23fd0ed149510b62f5862b0cee1dec35b8612853b184c2fe8d811945002e14e800b142610b40058a13056205042ff86130ef21b4414e915712c110b62ff81410c261de436887770db633821fdc6130ef21dec3a483fa86f71c6c281429d86f6002c2ff814114260ac4216847f09a220c460c85ff0c261ddc36d87790da20a72268c00b14260dec216847f056217fc0a084d111ad11fe15885ff0282042422688311ab240e2216c00b14260ac41bd85ff028211fc30988310ef21b4421684eb01da2d3a275c90d0bfe050430987790da23a74509442d8bfe050430987790dca1d2450982b1106203943bd8b3b0c1e17ac64a84eb0a0e119c7138e0f087e100c1b48d5f0ce21a0c297842d0a0a2db4556857588b21c12297c49f02ba30f4550450794260ac42ff81410c261de437286d11062183c3418b650e0a3a7455644eb828217fc30987790da23a74486447f942611fc57844d194562b3a23fc5ff0282184c3bc847d8da23a72216c141085a2eea238c7b304dd10b61fd8b7e87eb170c216437b801617fc0a086130ef21b447008a1286b7078400142d9953a0b2604c83df197a13845e8835d086d035627391071bce1caa067cc790af62ebc13f870081172de424f89028017002c04580cf0442113415580d50a3a15a44ec40d588c24442067c08b0016050459d81cd089a32842498bea8117002c067808b01aa0b642ff81410c261ddc36d87790e360dec164911506d2227c4f78b9913f50b262ff81410c261dfc35387790c560b241ad8e030b1e0fd449142c993d60b24274852c86f70eb44e2855b1c4a284216cc0cf01aa002c04582d885bb453c4bc42d98bfe050430987771676073483d87790da235b436d852f1c4a3132166ca9d0139035630780d5153a027400540d58116002c30780d505ba0b2e344849309ea40c416c40d58116002c06781410c56183c23880d505b90b260fa89ea81ab17fc0a086130f061bbc3bb860f0bd615a42af8689070a3374249830509c63c741bd87ad1e4e3b6c06a8e39059a108432a82c905960d0472c820b023a3782166c84913d5035606a81231cb23784166820b068111c63078b3b039a124c16e44438c1e103e1e2809c881b2484250892687eb17fc0a086130eee1c943bf86a70b1e2ed46db892a878b1a2424984f51bd23a940f1431f8f66201c137408b9502022c00580cf0282183c512831e86b71fec44c431f913e0c7c4f981a1207626ea18fc38f222a17fc30987810d961dfc35387790d3617ac18f835b140a27f427484090c9626fa1adce0b034212ac81d89bc863f0e3c88a841118e203940b287fb140905967058c0b02c9022e0a0800b001b17fc30987790da235b40728e891675002e0a0808b0016003466d42ab961e278c22b89e6801b003410bc9b1153a073e59a8b028017022c06781410556085c0058a0f0bfe184c3bc858d0c5617fc54e89ef1c063924446400b828213241fa85ff0c261de43688d6d167600f43bb86db0562210c3c186ef0eba1b94315858d09ce425c63c81cf17b2074435f90730ff2039c24f816108fa102c0058f6d0c920c7c35d870b10c623ec1e28bae842f085c50782170556022c0678a9d0bfe050430987790eba37cc0048e4912422c8c4dc42178bfe033c0a086130ef21b440a981cf042d0aae04580cf0282183c1ad840d0ece0aac60d903b155d10361ad808b019e050420683f587ea2d4a206c5ff0c261de43c186ef0dca073c35f89590946127c00588bc86b70d6c0458141081a280c4fa89e9080a103c4ad90da881f280c250864c881b033c1ad85ff0282184c3bc86d1042f380410b435b82a6022c2ff80cf028218ac2c681cf0cc217fc0a086130ef21d743bb862b1be60b5c15b8b23083e248216bc9b9094226fa0e7c5ff2362425c02086130ef21d7463c84e70b1a1ddc36d86e50da218ac1588d6d03a241cc3fc86bf10861944205840d0e71056607d8cbc8117033c0ac808b150217fc0a086130f061bbc3bc86d10c56073c59f858f0da6453c33384d11405073e226862b0bfe163427391071eba003433383690ca6126c64d89f081172a040ac80cf0282073c10b862b0bfe16348d8808b0ccd073e0a081cf042f085c4948b231381085e2ff86130eee1b6c3bc86d11676085c14ec3190cb1085e8a78e90839f18ac2c682170ccd056654081410c1e0c140e7829d0bfe184c3bc86d106b6325439080e51ada44bc1558158853b11342ff80fb150210fc63e84bd06d204cc88382b9075e3ca42658b8e839f2a040678141081e11c40e78c1b207627020e7c5ff0282) (ReplayFast.packedGroup 6 0x89618982248bd317d42f483b708750fde5b283f68e2710146ab46a5952627bc5a1900f11dd06be35289d6820f041c0d78dc281ef178c07b843c8c4745843ed8b2081ff03fc0bc40d981b21a5215dc2bb0e2508e63058623059e373411c47fb99ae13123edc45916d10eae1d584e08c97284c315864a8b7703b42dd8d790c2107ee2ff86130ef21b446b681fb0cc11f6665186608a5f14bc22f80228f8f21cc49a8821123d1ea652c8add11f21c1454d479f9c7602723cdc8070f1347cc8a347659a061cba3a1cddf1d6a081c1088ed91e0216ac298473988be0b42394c54517b60502388cb550e222d4a38cc6311af51c463e689788e17263c2c6898a835f041c0d78dca8e1313dc2a1464b8c962182380c60303ea152c65787cc8c97192c3304669856e19a235fc21f077e1da235dc4092335000e63480028d4f3b445a3468784020cc44bd46838c5a18bc4a643618a8a1e2c0a0408b91fa022a00ec52306c2007232ccfcf0135194615185868467089c119802a8a5316e4294464f89c614722aecb75210d07ce0f984a50ab9192632484a5093e25ba2c2cc3d0b0a3d32326c3ab1f21192e2fd85ff12bd192643a849d10f119062508aa48bdf29ec2508a768b7b0da42a34585843e04d42df40a3814636f22bdc38307bd0a4e14980c08abb12744804443888636c227ec45111d911fe333847e89db13f4119c23309d914de5558aef0632299a275c4eb172114be3168b428a5317b4830451d9d9e1612283c62d0c5e2a7a281cc25170113b61e7858a89d72e0c2558b7286c72e5c5c384ab16ed09c674383de82ff17fc1b1417d82fa05fc1388fff06450a261448f7289a7167426982ec89a316746c2444b89ea148a221c3a51c310c7618e8f20885b16742a14331851e14dc198434f9fd633f41a7441f85da0cc42b743c58b0e162403f8226877b0ef46eb8dc504163aba1deced316523a8a029c053072d0e861d08f18826304c41a8436f963233ec590435b873e3b7a19ad0671e490c761d28ddc86131a3438c42cb8aba36b214ec0bf20bd065e0cd8197017e0cea12dc371230a38fa112c6331aa5085686f861280072a24881838f163e0f7c0268003203e026c0568d151f2907ce477849f1685076e4a6849d129106ce44f849f140105960b28893093a223a0b2c4a5093e27920acc89f094a27ba078c7490eba351c8bf857a81d32c2c26c40cd97f232aa020c2252081002e020800b14e1010606680e90016033c35b8141001618ac07480cd0366163c020886d126e24646ad89388083002c07480cd0282184c3bc871b0da201043078305075a294c07889a91152384c50e40f18ad217d4229882306d20f7c3d981890c7e1d2c13185b10a6e1cba066c0cd0eca0102074ca810199033e52984a5116d0106078800b0282010414e87790e921db4395404181d218dc315800b028205640ed80410bfa05946518a45103a22a2020c15901d2002c0a081db047a139c31b862b0c26441c7ae87790eee0da402086d10eba2d74252842506de107c44387a921420ad437880ce83b71adc75341598d6e05040668467220e0da421c8c9b0826290426c40e98282002c074862b02b206cc2c689af115e292c3889088836719840b2886082b3050400580cd01d218ac0ac89af14ae292c3888ec50bde039465e880882b318ac2c68661153a05620b2c5fd0b7a2ce46518f4f148905662fe85eb1472096c52240e98016050406684670c5603a42c680f1801629b2074c6610bfa26a463a80e509a210fa066c15901d2002c30780cd01e223841e286fe81e311341c781650366326c456849f14b503360ac80e90016050430b87790da207cc06680f109420852078c9a70c52286a066c0e9001605640f988e102820b2c523847902a6185c3bc86e50da2033425089ad03a624ea066c937145a269c50d84ed03b60acc85082230612033407842cb91c2183c75241f38282002c30b87790da20e3c0f98279039a0b2c4d688ad0e06127c0728c7114b50b2e251849b110e22ac5a2870284f3440c5448c5501ea03f460641f3871e03ec5448c71039a07cc24d8215935a18a451041f3935618a450f41b583aa0a7c0f4415981d218dc005814102b207cc0da8c21163a37ec6ff876283e705640748637001618ac0a086170ef21ddc3bd8c0504f207cc6108dfb09ce37fc80241f382a603ec10a81f284f318dc23c849b225636ec6a64215883a1b943688215135e24f451190511f0a1e7c11180cd0ebe03c6078831d077908563a48cf51a8e08544d541f3946233d44d2415981d218dc005814102b206d46108ef7163906d6226816503661e244d688ad093e1a1c52d41b388c2126c251816511561c844524165a30e3d1a0acc6370e52056430b87790eba1d2431b88e11d3e3082074c165085a002c31581410c1e133430b88610ef21ddc38d81b301d229244d68a551ab6103c45641b38b1e002c0b284cd085a24dc48c8939080a208c2fe8369222a24c449f84e91aad03a626686170f061bbc3c086cb0eee1c943bc871b0366110c0da87d9134e26a4443911b0342382c0748f6d068a0f9425982770c9e1e6a0dac443036a29145e288a8836b110c26686170eee1de438d85fd14a6356c61b840510460da488a88b109d2355c45041b3934a28b45178bc5080a256c4514165801610b40b2844d1e8e)) (q (ReplayFast.packedGroup 6 0xf43528c7f0e0a2a4a1fdc1590d6e184c3c086cb07fa275c504889f19b6382a177c159003e002c05783d11cca45b430987790f021a6c37286cb07f6104460182ef107612a42268135032a0de415183db0b12020410f8467178e2a0c4648bb71555119e50489d71c16227a1fdc159003e002c1e88e6522da184c3bc871b0dca0fec00589c513ae16144da43fb801600f40fd8c7f0b0a31320fdc8e1099900f65778ad3035e435200fc3fb221a00f40ac800b081645b40e8861303f60564005840b22da184c3bc86e503a22d7c30785010012119c00f85930a1a2cec297845908121fe428284e51152127c489452f836e2a6c33788f88a1b296453784e517c9119e8b686130eee1de437286d102b2297c63f846712022d842ba8aa288cf2b8c53c88a507f107ee3bc86e522da28044eb81fb136a32244e243fb82b2002c01e840b22da0564005803d08162a741fd440b8c62167417685b10032095c31f43fb82b2002c01e81d10c2609743bb87250ef21c6c280800907f61ce459e8459081213742548fc916a90fee280800916be184c3bc86e502b22bfc52f8c7f0f522d0c0f986a522b10c862b785b484bb1de438d8a0113de1ce44f041d197fe0f442e88f9107b6013c048826304ba16c42df848d028e0a8a073c9210e72249201ec159001617b42de84670c261de43c087830da21b2c37783fb0a1a264c4428963125e250c3e987d7096a3ed425180e718fe2cec1588277064216e4072803d0a0a074431a8c950ce2188c4c18e0b081612c480a450d8c261de43a485910a1a14ba1fdc1590b7a119c00586491f220da4333859110122dd41fd4667932625e44428bc5125d16f62ff82f31945119e0ac800b08ce0c54446452f8c263be43bc81b30b79119e0ac800b0c1e1404233852f0c9307cc30987790da216f44bc8885219a24ba2decef9191a387a297c27d0c91119e0ac800b0a5e119c2ce84f71cca16c482a83cb198114be270844d13c2238c40e8b0888cf0564005846703e6184c3bc85bd0a5e117c70f89788b7b16f4497864f92f2207444245bd8b223be463b89ee88cf183c280864882b315540ac42b784fa07220bfcc630d75059630987790c1e17b45af86611c3e25e4018894312aa0dec4c4415982b218ac2c6816502fe0adc23385ff14ce22dc25188a888cf05fc0b28159056e139c2c6862b220e0da430987790da217b44548fad187e19c464d82b1089a299c73b88b6856f05fc0ac858d0c56282444f8ca31cad05fe0b285f702b21634315817f061e325c15b858d0c5622a462f84670bfe449c24f88b688cf139c4218612856f328c0d9866082ff05fc0b281591946163431591070cc20da40d98467193507ae2c980f082cb05640b2858d1ded05960f582b70bfe0564273862b02ca27ba15bc1590b1a18ac4d384a50fb107ae0ac84e70c56328c4448887111e224415b87e282cb271415b87e313f505660b281590b7a24542fb8ab5061e3e1c64b81eb026e2e122dec1590bee2cc40b2430b91520fec2de8b5e82b305940ac830b11a629c2185c64f061e34842e88b5f11ca13342ff830b0ccd133645b84cd0b76294a185c8e50c261de4368830b0d4a13344108c628d4b16ec35d430b8dca1b4472086a5039a0c2a35dc5ed119223bc45b837b120117461e88c970ba2173c248849720aa06543d582a282b30594509830f02b2328c4da89ef0c9e282422e86130ef2271437285ed1a3a0adc1bd8a01192e17442e7883b031a04d410f830c8c9f2f2c2d086631d1a1372286c41107a2151c5f98369004a193c28641fb991a17b444488871126226444882b70d7505960b2817f85e6469459d416582ca284c0bf8a09113e328c4978ccb09461644330417f994624bc2c88ccb0cc206cc45c85470b3a0da489c8a1082cb05940bf81fb1df242c44bc42f39df2250a0fdc16502fe1d9c0fd85ff1412271449789ef08ba0bca0fdc919163a268c4d685910c5e39da0bfc17f117a23bc45b8b7503f505fe4358889110e223c44a85910c5e05fa0b2c50102ca2a742708009089a21b45098a710bfe18443bc86d10c8a20844ba486d8c1e140446581f30d6e18443bc871b10da214c438486d93de38fc4fd41658a02183c46681650b2221ac43688d383b22cea0b2c1650a021af414148d18bda19ec6868c8d0d07077434148cd922a232e45c859d0c9122f62c8888488930c3c1538448917312ec5ff8e5b0b6215041e488de90f7025c1c38e6e90f321e424d849f10f521e64c284a310f119261e88f9118a60eac2b741658c920592455c3ef11bd1ce61b88738915321841fd8e310e012296850862901ca14146ab84031c1d228e07682c50a1632ca2dcc3fb06d21c040728c711df21a0c2dc48a189ee212a2dccef91fd219821fdc5eb07f616e42db8d30852302ec14886508e0331d42db85c11061192677c864889f7139438042bb89f60aea446c5f718d9104e2098d6282cf127c0b3488b89e23202439c5f11b4d05367f6814c90e319144bc447f88fe2182431c22319d1214e22f85ba88f7254423d899a9093246448d892b1246248415b84e50fc717ac22987e29087441c3bc877706d23542149cd6720560a4a224cbcb0b261122294c5f716610a0e14185290cc120666b78f4490133be44f747119012194c22e8710901332dc51f4707a36e1c1a3edd1a513c1) (q (ReplayFast.packedGroup 6 0x3df2282c6b3181913361e88c3a80d316ac0344245917209142d5832b06a90ede3188f66865f15a477989d515f20eda034c2a50a6201a419788de898715ac15443818822326c6be8381195617a225cc9110972283a260c37f072632aa25cc0ed16a511ee1ef8b7b0b69119e2048d76881b420428a43fb8e7a1ff21c3c3691cdd0dee5ab84a117250cee4bb80ed11050c2e18987d4860f32d478d8e3e85e7076483242ef9906170c72e42b783aa076420642138c1217cc10982f08533405c6d94293972e12845ad425d815a0f2c2a04095870e0254737424f940e12844f6424589721372086c311021906365038c3313d901f66229055031a20ec1bc819500f9038e08780e28287415441d8c450b3e16840a18379098507a654981e916b108de0aa86248467128c24d845711e101a61e58068841b264c250897883fb282425089ee839718c445041978f6600be017806c81ff1ecc1ef4093812603fa0b2c0bb017a16a2073cc8720560302004c01b0012007c00586310a02039c04c83131ff608dc85940e780323daa018c54509a6176a004c1970a02183c00d800b01ce00c4182800902ca0ccc2de81e51502138422686110ef209743228035234a3ac2073ca9d0063140401880090036002c199860f060a07940b280e708c2194c29b8eb082cb0f441ed8e650f6615bc19a40e78036007c00585bd0c1e0c1407381fd05da167473284d3051e1c242ec816501f644841ea85b1100e28da0b2c2e302c900c600f91870036183c18281cb041a08cc2c880308397006c0738779001613dc2ce856320aa072a106c60f00360c1400580e70ef21d240fe83330a023e441b4820d1e2e00e4637866a841b14040f2864d075e1d0a0fec01b066612f410681fd1e2908361fe8ef91ba507f65af801b0a0231bc01a820d10c23be40fe423f80920e5a0e5c01b0a020ccc65281ca846f0254719423587a21ac2106c861211a1d8c4ff41fd8f061bbc3bc86e503fa126c4d589bd047e27320fec7830dde1de437289cf135a08fc4df41fb824a32f20e5c8d115723be40d1d0f52322279a0ceca5d0d4d006e00d81978282154c28082b7001105fe2098db882b3402c1a8401b82b2006c00f83111fae3da400280fb046a0f5421e417b894e1c620acc01f0622006c07d8dc7067632ec82d413d9dee0aaa073c6170c2617fc0ac401b803e006c04c8c15054e198c5d4838c8037007c7cc801b003e3da40cb80e703362c4c0fd82e30bfe0592073c01f062205ec00d80e7032e02ec11b80bd02fe0434097813d033a16ac29f8643005202e46c7863e833b05ec28090c10a86190c0148d15072e0f5a0bdc5d51ca104f600f831106a205ec19e815308f220948f081430b4a045c5888ca718f6333c6b88d39060e04f435181a2832f007c073801b02fe14045ff8427032e0cec14c90c115fa07ec67985ff033a37520cbc311021a3da43078351025e166c2d185ad2182130400481970396190c01280290cbe0e5c5f08bac839730c4849419787920f6c24b80dd08ee05ac095417f803e3da400d80e70622183c280824f02fe20940e5820d06a232ec0cb8b1283972094188810d03ca091409787bb039647840908b1103f9093e28082330b221c2c22e91b2848b0a741a5832b0b61072e0f28bff025e166c14387bb039505fe8b686110ef21d240bf824483973da41e481cb092215bc05942458e56284c77c847a82ff1404329876d03b205fc8c8864a83973da41e48497104a33340a285d3039600aa119c50122da3364388410d81f2469a078c3d102861252073c01f00363e6407380f10f4a109c7b48293032a20ec25e40e7803e140400d81e5062231b40738d65197e093c67540e781ce007c7cc87a5084e0a4419d81930622006c636850117c2169417740e7803e3e64122801b025e39e414d809501021e94213850103ca0c4463685d31ed2054c1a8829302f6043411981cb043e039c57e8cd30732194c6808cb10e0e1d4a073c01f0a020bbc5f080e7026a185c3bc86e50c8a2f1c4aa42ef83ca333c67f8d9f049f133c32940e78c2e1de46518c4516be14040f280e704fa21241fe81d51a01039e38d86c50a0200240738591049d0a4e7cc87a5054640042cd4245803e3e643d28427048a0a4419d81931829091600f831118da04bc73c850103ca006c00f831102f20d440908b110b4a07f667f8d1f040e2f7a078c19b19e20cea00dc01f09c21374226801b01e2185c3bc87490da2191412291a50e5618a44a8401b8132198c00d8bca81e3007c270844d194618443bc874909ba359c1888245142607f40788d4717c2164c1b481950b6222ac1eb424589c23da47cc84dd0496359c188842703fa0a4c5f08195048a194216ac0291ca907ee17989b4833b1d24368872b14e242ec509417f8bfe17b42c886111242246c492837b0ef10566533845714b102de69283b4807b11ac73f819c803f15540ac801f05de05fc01e800b0bda2d7c61f830b03f60fec23381a1016e17fc59d82b117ee184c28283190ef219c455186e5081214ba05bc1a114be28a416a8137036e02da233c8d3116d0fee5728a3511b22a0c09b8bb3036e1c320fdca670a6e24245558b7d026e1c320bfcca30c261de437289d71402271444f8c89136900f600f82ef11ca05645af86b70c2619843bc86e50e360fec2d281fb02fe) (ReplayFast.packedGroup 6 0x89e5078215894a16ea0fec7730b6107a657d8b970342245a0dac3a71e6500ee09b8e0b03422edc25684af06860d1418d8249007505de3048fb6825b0c4c04c817715b5020e2fd82150a550116313856d00da004c02280830259068e2ad8eac831b2bb45c98991155206f4503417f814e3c420a2ce7d0979050e2da84b70a3d03c6155818c815f159c85a801107e60b2c85e409586c60024281408f81e205fc11e855d011e0b8c1e88c4309e21da428e8f050ace1a2a047c2e3011e050c0bf83d11cca02bc1c580950b0a1b9c37a87cc811f023c1384095972212845aa408f85c6025404790c681e3050c0bf8c5b071607f40de80af955612845494095812a017c149409582fe08f42ae8095013a2934249409582fe0a4c6218ef903f9023e2ae81a303e215140bf8143011e316c0da838b1886128414f81d503d1023e0d1855d03e202bc0bf823d028613b41e881451cca15bc04a83db091a32ac113808f0c424154151807d01e204442ec8fb905f506d60a1817f07162aac0da8c4283e315a404e41a38a8a15842b68567050e05fc0a182b70bde0b5c13681a309ca1f340f882e0856f18dc62181fd198e160c5aa83711655093e87e87cc83630a7c0e986370ef21e0c36286d10362094a0a1c2e30aba0c440bf823d0286093c64b81e5050e0bf4675428782fe08f415b86530942038a0a1c1430036157417186330622354c621424f8aba0b8c31989408287050c143824e856b1ad43e641438aba0b8c319894102860c8c143c55d05c609ce3198da88287157418882e30c661d140bf831f03ba3e647b481430a8a383403e837a82870b8c2ae8f691f32050c2ae831105c618cc3a28c9702fe08f418f837b04460ad42d7828704e50ad60bf823d063e0dec11182cf04e70794671426d951a1284553420d80be3be20d1c641151505de0bb821f1f8d05fe1368293071a09b410682730aba026415a8313078605fc0e68ffb0032325c31b81a282ff18dc3b1817f23210f0e31b81a30aba0c4c31983c30c6e1d8c155417f8c2e3d6c0bf438d84da0e3414941a39dee068a1e1c1cd0afe3fea1c6c20d04e618dc1c68ef705ad0e36136838d04190e1e072842a82ff18dc28a838702fd0e362ae82b50b4a2824192cdf51b050c8e5a884a117190ad615a8292861b4284367906305660c4c56d821f061a04d4730431f9522128455442b580be157406b8009188505160a28419107509fe30491d284e7157406b8c4284e3294c2508a6683773fec0dd838c84db17cc13682710aba324c31982e284e3325c55c426d8aba0c4c106426b839a1ca20f8c7510db206c68ab82c5056a1bbc8b886d30302111425081f0820b1144814405b87960f6a003c5dd1c12035c00384f30a3e3e341c28e2b0c76016c03691490156233c135405b8c6618c4873800504e640b40c44007800e016c28d904680b718ec2ee8523070a0c7c44d40078bba18ec11e810504da148c13383d5100e001400383c307d20ca40be88390b5606c41f18d95064615e413f805b0cfd05f60be8324820b04142ee889b0d121eca06bc5f50626026465e8e6101ae3dac11286e3138602f413841e183c2103e2b3840e8c4b3b8c7ef41e19a4213cc18981e1197a035c73043199c261b3c7d3906317561afc5e340d1863232f407290a10d9e1b4483186f901a21d7a2f4cf3905b1123e04e8569091d0fd635c83f48b4717d41db42eb8622069c3b882ea8b373cbc1d28de28a8714cc14b8ce48a7322d40768a508a6b166c592443188620e5a288cdbd074a3a5a27fd00d1dc113e623c84bc86770cec49644a7894e28340ec892c894f28344cb44418a6a266220dc2970b610f3e00b889b06fb1ecc03680ad1fe209c2193c63921ee1982173c71b0da2380c25288a285bf163c111841b214106f614f81d3033f06f40cf87dc85773b0c1d28dc2847327843148a86845b184c2fd8b2a83f33a0c6ec41e788823c1a0e5c5690396148c40385b0839712dc2d8409f852e0b9c04f853305b614e2071c97303a627a2049c5550126040c30580e282ff1d8c6e741038036002a071c0930bee040c31984110e2a34f4607800b0472040c69e80930e2a002c2088c0f0bca13e459980e28207040c2f184e317fe399c599843d06d2024c226881b1a8e14440ec8a128207072c60780930a022ffc004810302fe0aec0fc822d0ac600145e88fe703ce062419382df000d0aee5ff81cb181e00242fb823990960df46aa83df02de18fa116c63b22420f548ae41f9845a049c6b541038bee00a45e681f9020634542d18542820700145e890030205072e04985f70a02177c2f3901117fe002425381f903963dc42a141cba0222ffc25385df0bee2f4411c810383ca0aea049c00909ee1e942ce8e6505da0f3c04986210bd217dc60781ca812713dc31884ff0626024c08145e98bb21c22281c50316e1174622b90588b87156c26945bf9a4e408a0f5c5b50b6215140f545bd83ba1df22dcc1dd0566144a296c54b09ca14b22d0cbeb1581167e78684418882394a2cdccc910b50e9e1d38de28b130a3c3dd8268841f3b746f2820f1e6d15d63c290b48aa71b642cc453f9a120b12298c433117e0ed2247c38901ee3e320f0c3ed00560784247452f9bda0e7c79d41df89ea077a1cac5e3072a129a286c6332085091626e83470cb2005c1c983d7048a))))) (q (q (q (ReplayFast.packedGroup 6 0x3f0c5378d991a362e441a1837b03b201147d186d70d720d4c6cc85770bb2346c1c0882f16aa465c64d891309d60c6c5c18c5115650e0668d8b7286f7346c5cd43539b320d0c02286270a8a346c7e1836906a615b42b3837b03ca0e044ca897f12d2076422a8eb487030d0c1a986270ace07947e18d1b0a8a01146cc836906f615b40e98e63164e3ad422a8b6a86f7298c5c4898d0562077443343538aee1754821434596e629bc5aa89131656101425284511d790d0e68d8a10808b0d0c68d834506f627ac1a986270a8a15b42b389df14160dc40228899094a3e2c38f86931bee4094495437b9a360d0c1a2804506e7244c0768b5486a70d0c0728d1b06e60d4c59b43739a360d0c4fb80ed008a23d21a2c57701ca0d121a1c34306bf346c7e181f51dae2b7c3dd8354826307d40ec8ed70f5a3ad2022cfc3062246740988357018e011204dc09b0e3d0d4e2bb83458bb210ea1a1c57701ca17542ec8fc3136a10ec52980ed1b5222da119c9af01da22ba110c77306a5067600b81e4827b0884119813d1362183c583844d070a15a41d9413d846606742c6813c8467188c119844d0dc2177c64f8383082646ec7eb857b1a2a0ed43ca8e4c84671134119814106be0d1464a83f7068632141b4843e86bf118422b8c9516290d360e9897c868b11341c7843e84670884119433588b22dc2119c44d066a0d34230845704660d1458a434d866a023c2268141069a0dcc2fe845914122c5c65480e510620acc555434d811e11340a086331a7a31f464d80e506d20d141fb8a0918fe3d1c460834319420e040e685f90a7d0d1664f808e8687444c59343358c46461c0474327a1422aaa057c00301ca02bc16243238956240218fca1302821caa18dcb8308122dca17cc2b105f235b218cc6070ac908de11b87fc85e3017c309426b8bfe3e7c3bd90bb04d6184a15ac4e51d3a07642a58d72853f152c14f81d50569093e127917085d70bfc0c442e381da0b6e0ec82c506d60fd436b42d787a2051462242d38e9207647e842cd89e206aa156c34d06690a866488d6c852318cc312428f86be10c2143c5fd0ba1092e2c885bc84931eb42c440b181620a42122ce430f3d08ee2fe8e4880b717ec02d422ba2060ee208fc5a7023d00762fa801c844718bc364406388a6018a0fbc0a5084d07c643186ce83c317ac19341a3802e2c9a06ac58d01a9066e5978b2111c62f145844199854e069c06987b30ec9061e04c82ea801b20a43578b91030e00345048199060a066c55581a30aa20ccc79941a38c5e17c451d8b151636180c3f986dd0da21b243148405039a322c5a5419b801a14da0ccc3330a6e3c420c3c00d141215142b3855b060a061c0ef82011dae066400580db039a2cec53185fb0c261de436891d1057d061e2b4855b0ace0da428b851b09023b5c0c3819994ca07d45d1418798aa2d2c06b8aab109e071407686ff18ba2af2006c2a71d5a156c00686630332061c50441998c620a842d841878ab6159c5d18a650c0607d4158831705a61b74368818703c2241a0c3c30f10423f5c5a5400d83463ab42a28187001a17ec5048663062e103c456884f1a4645d20c3cead141200342b485450bf60c3c0038fd7169606140768d8914750036756800d120a15a4340400d8ad22c6c2a28a0914c600340c2c08f10a62d2a0b5c1f715be3b5a09bc1371555056e2b0853a820f07c4399809c80c310446388e6f0a8e05ac41d403f83ba139c2c782b3044618a472285130daa1b3c01f81510d5a418c128857d0b021d7c0ad828507d6061c827405980b23444072813500c1039e64d913f18e103163048bc2815f073413c409f8c0e475204dc3710751019e1c4836080cb0a3c7f78266809b308c28f401789c213745ff804d0bea005c2b3846f216a02bc2da909f07e6186c2d48fbd109a3884357902d05b603143598e8700cd005e16684dd009a17d40c2907b002e325c31f85dd000e148c1158248802f013426e818520f6066c124806503323f3c1f7809b002e345425d80e71a4a18ec2fa8315048a0a9445c809f020d08a629c89b2833701340c2907b0332124c26e82630f6616c41f985a9052e041a0ccc18520f613745ff804d07b62c2c1f784bb03322fec60985b08333061424983df09ba0134585907b07b60fbc85e879b09762ffc0cd85b123e608a4083418589ba2ffc0268199030a0f6c1ef8b0b07de146c25d85b5018a066e46f8314830b066402682650309066626e804d0bea325c31f8b0b000e061632b82870b69031612f8069800e354a02dc60116ed013602684f1049617d4636863100b6098c0a680c5030a148c1c9809a80b70134278824b0bea3814318823b03320ab41a6829300b6080c03487ce833317d463684f1075a095c2d5858680b7137402d8e0509e2092c11d80c10332066c1ef838f009a1a248a486310bea02bc178868b0b86183406c812884770f6c1e8813f09b901362d8804d05ae0f6c1e8823b09e2148c2da856703e2137460f87bf0bea31b409f84c70f920c543d88687020d0b5e278804d0d12148c1ea858b183e340c167c7b3020d01362da856703e213742fa8c6d0a363e441ef8265009a04fc04d422d965e08b43bc86d104710ade09b83188527323c60f42878a36156c1ef804d0cb109c6679899903a6283a136c4a71d7109261ed8fcf0a81) (ReplayFast.packedGroup 6 0x138c6a040c580ce2e1c04d812c80ef019c5c3809b1632031403b8b80818b019c5c3809b09862c6203bc149018a2d0a033ca0100ee262403381671702083400f416780ce240404d8b19108e087c0b38169065e2d0a0b3c09b16320e141b0406781362c640b38b81043e07cc02f806714be2d0c0e09038843f01dc0e9898883e7059c5c0860f108e005c2478b7d1686117430b877902ce2e043078847091e2d0c04d8b190ad217ac5b09127080a088c551416780ee26242aa8ef880ef01dc0b380d706ed059e03b805f01362c64480801f17020d8403383691686196c5b0407780ee2e040b38b4301ae240410a81c188a62d820b4c0ed058a449c684416780ee2e0404d8b19108e0e240ef8395202501de0ec809b1632052459d8b4314be449c178877900ee14f204dc16701362e1c2ac86170ef21b440e08b81140207640b441c181362e1c2ac8167140207cc0e08901042a09e45a141c1813607020f9c09b170e15640b386170ef21b4450081cd02d318a4551409b813605a42368b4321921abc0a48b8082d315cc04dc167170605a45c081f314be36ac1808b61013611b4790409b8c02059c5a1808f013507ce0b48b811706280423e875503e5026e04d8e3e837705a45c08b830f9a1d1c34681bb14be07ce40a8b60837705a45c0859103aa2e0c2a88dab1f8a2d845a1808f04b505a65c18567218e3d7c3608a5e82cf059c5c3845916c1059e226816714be05a45c08b610ae62e0c40a875508fa28020b4cb6108aa005c5be41679b562df422a8b608293280420e814902ce366404741499402076420e8501170e052477b85550b22262404c81bb153a2df422e81688377026458c82c908be2df40b4cea10b8e30220b3c16716320dc40b48a5f21922e0c1838b6082d3155c0ec8e9d17a61b545c2869302b632d45c141678ada2d842028a9d05523edc23a8b7d14be181c2278b830a96369443941499686240450080ed03e62e1c00f805f224e1c04309863505ce1de2096c475163104161378d1280af015c16240b197e6178c2c5407781ca325201fc059007d01d62c887cd17460bb42ce821f1ac101ce2a5907880e30394096406f854e2f2c63681ba80b30164037877900e20bc42fe883c80e3016403885ff0ffd01c603880590c26319c2a2814109a62172038c77900df1b94058881280b301d4037807300ee01c442287c100b220dc5d587350d3e052202cc0591502214202cc06f0f82016403a807300ee01c4422881f0342059c204883c80eb204c03787c110d201d40b4885119320394082416980e601c441b80b10dd61a740a4c1690fe901d603a8bb90d32418c058407580b2207a037c86900de05243eb881300e601d460e87f482db1354747414982920c2c04c80711c3620f442884ab1089052618584bc820b09cc3fa40b190561fd2037c0b117c6324c03b807100ea18cc3f68099180e01bc60b40b180ee01d405887ed211e34dc01384dc81630164237847301621f7c3f087c500e2005c3f5857310ba13942a482e0816311cc3a28a810fae02c44018801100a114403980711c3205b473940b180e601d460e4059820a366402c406f9fee0a4202cc1050716016442f8c790ec21bb403740598fde01643e8810500e201d4407882b0dd20544128838a80b314a441980590dd601be141880e80b301643de807300e21a740b487ee80b30af4165885f1662173c3f78149062e0c4403782a70f7e203c139805901ca02c46e380c085971fbc165885518f21d84376882b101d0b2e00b8104857b1f4415e885f0fde0414165838b802e2152165c07100ea31e43618250857b1f442d1885503aa01cc03a87ef1c8a203a0a4c7ef101e20ac3738f9f0cc61f743e84105829221440828868850720ac3f74273989e20aa082c845008a11b423a830304e61cd4376810510560af2082c2730e621bdc38e87e70fc21f9420484ab1802041414187ea857b09cc39886f70e3a200c4028801080e12ac600810510160a0e165885c84e701cc03b8bab1e9620b20a4c86904e614342f9882507a2150405482bd029109ce1398851102618cc141838b071a128c82187a30f4d0e3603b8075071a3164509438d80e601d4568438b8ace01cc03887f50f8220ac375869d045605a441b428390ca163c28687d681f70a0c004805f07163be407d8a0913f6024c508913906d2111c6388a008507002402f82831df2227a1c5c08f0b2216948da808f0b2228244fd8ccb177d0a0e0ea8153003e017c77c85910506128c504432d865a2772193c32714110e061e8876e84df42bc137406d83123f94036419b833627821afcdaf14110d4e77f8f11067e3a2a1a6c43f009238ba1a1ca7316ed06e60dc8d0a86470c8c48440458606011218ec1d303b2237474880b512e50c6e40c90be85870e5c027826e82d70174379413183b20d32022c6270ace011418d8d1b1f8626d450781f509f605ac49740458c4e159c022831b1f860d7c53640458aee176418e8d990686189c2b6831b008a151468d8fc3204a076409887cd0e9e1d4435c86d91f46290c52c8e3f058504c64a1813112d90b0e21c8a528263076415881f502620e84161431d9f86189c1a9856d0ace0e0418e8b2687030c6c2728369008a189c2a2836a86f70c448ce4353900e1f247f883548637189c2b3831a868710e4047431b9a36)) (q (ReplayFast.packedGroup 6 0x7cc0b4877903de19ea0f9cb2f031e2c9c0a08023013a290c2ff86610c261de436881f30b1e453c50941f3923e1f1c85d8d6d1ab225920f7cb2d0b1e25b20f1c1cd0591066e06a8b27003a035c115819a81ab063c59785eb0046040c0b4877b01aa19dc0ddc58d1659035659780fb12da2cbc0c7810302d21ddc3bc8141162a17f406a909514250356047875d0e9203546a384e704f60da46a88aab094622ea0c7c1bb164e2cbc0c78008839719cc4b3418f83762cbc01181cb11c62c9c0b4877913c20b9c58481ef15861e0c37787810d96017c5408b150bfa209c59086231f6a382c25a818f096209dc0f141ef965e06ec59381690ef21b4417e902503af1f6c11c41cb965e06ec0e5896d01f30c4c04c91cd00323fec137817901f229fa0e5c1690ef2017c593864513c106ee0dd81cb13c22cbc0b487790da21f7454341cb92da2cbc0dd81690ef21b44278801d0a3e073411c41bb89e22cbc52181cb18aa07340dd833d13c20ac413590bb0df61b3c36c86db0f060ffc73441bb8376075c4e382bd123d075e59784f1039631540e681bb14862cec0eb82bd1585075e2a284d30a99072e04e8017033506ee0dd8b2f148617fc2a286130ef21b448a789e083772cbc0dd8a4313c213c428f81cd002e2c1c81c41bb948613c462a81cd0356151415441b5861e0a9c810417f978a03b4530907d171105ae31a862b04e6284a026c0090099059622f81f2829b2c0433d414782d21de402f85eb0cf6051c64686830a0d051e2f5867b02d6323209cc8730c6a0ad2099c1e504d904ae316879c81bb17fc2fd917907e222c451e80c988be0852059ce4709ad0236329835e80d343ec161406390fa453c44b404d811e11fa025c8c50b1e21ba01ac2b322ae04f410f887710ea364c43f40118c6617d471b4007995a20a40258567006a004400386af0ae9012e1818035002e013425e4035806a018c3f4856701ba459400383030b9a175c72186b31f1a17546d480c905220a940a6804d002e012c0068f2280c700d42b39165000e458c18185cd0bae390c3598f8d0baa36a40648291044604a201ac567218e0a4400389870ace1abc85e8291000e159c357882904463d7c5d38cd1002e00d40da820f099a0dba01ac5670522001c35788290446005c26681b707fe14dc01a8f43095606ea006c32311f1001e00384f1003a20a403485b50446018c1f684ef0b6608240064063800e14642ee84f10bea17942eb8063216a3dc400e85b504c20f62031c0070bba17d431f800709e2178c0318491000e13bc278801d21d242d2003c01d0a3e330c0038744810f1804389400d802e32b40064077857a0c14005833302fd01a603180170bea325c25e4063803a018c83d80b32179018e00e8cc280430944508401d80d2007428d826507bd00762ad801d00c6112c0468077100e15a403180290ab6159c00e8279002e0b240468077057a13d4012802101ae08f41ed8695027202f41e4812b0266021c17281128273479c5fd407784d208bc2d8906b07b5018e00e83df0ace007413c8569002e2c1c164855b03fe023c15e8545047a145c1bf8393011a01dc0e5813917fe0f6c01580870792105c5fd8147161a0c140f780e502ca2c5459780631611059615d84ff040e37aa043cb071a2a3df41f08d4b06de0ff422182bb0a22075c26780868273007404680770b6102362b4856707b60f446308c730b56095c20f401d84f200740ef85690f66001c2b3855b002e04e41648b07011904e62fa8774811b0ef48f585b0803b15a417082cb0f6601e406b80070ace156c2a282bd002e0da42608517071e0f5403482630b620b2458381650ff60a2c09d82f102723c842fa82e9011a007209ccb07045a3c1c288833f02562b4c09c838715f508b658a822d06de167c1088dea85e33cd42cd836e85c3001c2fa888b0c7d0b2e2b487b3000e17d43ba855b0902159c00b85690592328458383bc859309e423b40778b561a3a01dc1690f061bbc3c086cb0ef21c6c368869b011e07f403b8e41041a28244eb89c5113e1fc422e803b05a10af61878068834f1ecc0d342a996762782148c5670b690a0e0ee83011f8a33b404780ea84e7017c0b5425b8c5a1e1a128c373068903ae0ee80ea847711cc2b94223896e4524292412d825a2eb210fc881042a25d2106c62918ad07f60b487790bd619ec316807683c307844f741f388c22d2a0f0c49d00ed05a602f8617089a0bc42fd85fd0bf2183c09e883f16e609f42d08e8102d1076e0f081db12a5078628081e51d220c0475941db80be252c4a3845f06e2107428085fd047618444a8877909da1c6c11a81db104505ae0f085b70b82417206cc5f501b1016602c816a805b016401641e380b23f2a0e0c0590d9905a627b842c82cf005c2b7414983fa1372096c125206901368d685f30ace173475688250bb2175c721804d0d66078c853835917e60f2485e40ef88da0112075c5910b91031616286370daa026e349807280cf019c5c3809b163211a45a181491702005c5a18a0100ee297c5be808f16c2113c71180eb01de031402c840500ee297c3028067170e026c58c8149170215ac50082b10be2210436786d70d72208c1b4878b17ba2e141ba8654818b01dc52f860500ce2e1c04d8b19018a05245c0856b14020ac485d81cd0a422f6c28f836917ba) (ReplayFast.packedGroup 6 0x2be4307819b013a2c1469d86b3059a06942f185dd0bae2ec400141a5835600ca0cdc0330c1e01dc00e82cc80670024018c023006229b45078999066a074c81c4031806200cc09fc06114d900ce0198031082a002a019c03100462bcc0198a0e826f00646364033966a00dc01987790eee1e0c36886db0dde2bd45368e93068103c600c8f6a81370064412406380323d9a018c031150203c403180310822107400d809b034a066c2f580230d6e04dc67c861501ca1de421d8911133220d42ca8b9d04ba0b5a09bc01b127a295c51182b30f2103c60318031082206942268c7d070204f2018c01b039e066c07881a5026e183c0188140826f006c2ff86110ef21b4425c905081e3006c0d2819b115e292c078881080c7006c0cd8063034a30440d2801b00c6026c0cd81cf0972019c00d84dd095204fc2a083bf0e6e33e452540639502006c0d2809b03361adc53685030572022c0338cf90c2a1de43c086d10dbe1b2c5b8848700c608dc09b41a580320434188809b03ca18fc1be82710651068e53682711675026e0c3801b0136066c01181a3034a118453689110bfe0ac42ac8f5510621de43c086df0d962dc411b83a300cd069604d801b171d068e00d8c108137026c6b382a70cc607dc0a4409b861e066c00d819f028229b415885ff1062039404d84b8833f0064598419b8036283a0c7c019076d05e60118551004615645d1415fa06a008a021c2ff008a0c4417580431fce0d42093c6f11c51042e54080fa807f139c0ee803f1c1a067c85482de81ef37d418640e98b22385206ac3710045030600e822a81373d64707406b8ad2124c344855f070a13c412183de80c30b1c00f8af3058e007c030879915610186163800b00c2151429d82c7003e2e6a030c061058e31fc2ff801f0c261de43728911079a2ac2030c2c7003e283a023cb8901f6263200cc0f70136357408d81270242362c04d8d5d0c7a01842fa81e5008e29fc090801904de046c0618d29021601ac2e585d30ee60bec0d1406180d6026c00c8061076216d2030c0611b0e1d640358cf7153a2d9a030cd5d00c2026c09381a480c311346ae809b024230ac270806080d7026c00c863d018211c403540c19f9a026a035c09b0f66026c6ae8121024e008c035863d0be617dc0bc80c101aa03a46588bfd19fe057c27e875881d301ac2fa85f3094d035600c8c2b186a091c6fc40c1804617cc2fb89770676312c228898080d72ffc0c780d501ca066c0d181690ef21b446ae82fd013601ac08d812707e617dc2e585d30ee60bec14b80c1032a393c0d784e1037603a46b48e40837700646b88d4f067e333a0d1c09b00d6357408d8127003218f42f98db517fe08820cdc5f5033605042ce81c283370354011819b1aba026c00c85f50be6049c6a78da30ade3f342998cff040a347a0cdc4590eb103566ae809b0bee035401181270242312c270816481ab03546ae81bb189617dc27085a481ab026c1d880d4831f357404d818f0336049c0d141a58242312a0cdc1d7013618f407281790f66357404d81270732075c0728153031e066c0e58ccf1b3e060c1f28be70d5606920ebcd5d0136049c6ae818f0bee068c5f38b4b141203b448441cb8bee108c6698b4a834706ec2fb85a51895066e2fb81a319a62d2c0cd80e9188106ee090809a8337026c00c819a8347026c00c8d7f03370ebc2da418f9aba026c09384da82070e6c01140f7803216c206ac0190b69026e00c85b50b62026c2a180191a922f5c1058d18813700642d885b50bea18f406a85331a06099c04d40f18466292a074c4530eb1035606a80e9177a082c66f40e984222f0206ac0191792339c1038d0e81a3095410c40198bea00640f2809b84e233da030c5f50be617dc0788b6703b226c45b7402380c22cac06a823b01aa008c1808061165646b406a402381aa026c3cb8ac31642026c06a802313c217c4003815b164e2cb42c680d111c6397c38b40d181aa026c0ad8b2d01aa001c5938a4313c20ac419e83ff150e03444b681f103ad026e595806181aa03dc4f085f100c22cb407480230b1a026c33c406193c22a1c1598103164e139401185bf20460da436786d9162a021c2cc8b09081201840334103800e0352074c0d50206063c033849d093e126c58488e31642119404c8be301d1063e4f080d50c66063c3a28313150e238c2528b090822119464d8ef506d216fc593418f8c66035459084a31926238a081c18f12da27841638102831f290c31b80d513c20ad407b410381aa001c59387cd0ea21b642a5823d0fba079450c8609020629d47ed828282071f343a886d922ae0abc06a824f053e0c5c0f6827e81ef001c59340d5965e063c06a80f7034617ac011810302d21de40dd867a81ef278459780f7212a2c9a07bc01701ab0354593819b01ee072c06b827a83970354593809d165e063c0a080d5164e066c04780f70006440c80f80e5027a0e5438181e31de903de0c780d5164e066c0478b2f03de05a43bc877b0da207cc07b81cb000603940e982c481ef023c31b81410bd6440c1c781ff01ee096c62a8cb9155507fe881838f01ee31540e6862901ce2a120f9c19b011e03545938a0904f6126c1c7872713b507be0c780d5164e066c5978141148617fc30987790da20274047827b2232000a0cdcb2f031e066c06a85eb0046))) (q (q (ReplayFast.packedGroup 6 0x5a43bc86d1001202663ee8998812f1de40048b010bd619ec03c809715e501e6004894f00f2270204bc009173a2664049c1bd141d01e63bc86d1001206c43ee8a7c80ab017c01dc06b0019006e63880668013015400481690ef21b44811805503b2002402f81690ef2006c3a4872b1569006e3188055001205a43bc805f003600ec03b8263012d00ee01d801b0a02183c2058320807702fc00d8099012201e4049803d00aa00240b4877900be02c47fe83691f22037c0668a9d0075037e3188108819b16c43d882a2817f02c4049803d00aa00240b487790da21d2402f872b0c52306429e40b183b2015204cc055001205a43bc805f012f0f7c1b482d28127006c65e801b00aa00240b4877901320c4c072853d039a05b407840558216024c09380fb0012017c00d85010c1e1fdc0bd83d1028e399403e8013012e21ec0588e6f0ade340c02a80490722183c1558477051901f631880cd082e20ec622807d05ae20347dc85d7017e037c17d417b8012049c0498067141205a43bc86df003d024e07d863100361404307840b00ee024c13185b5153a15ba049c01b01f6049c00481d1012618dc0b483db077e019c8e287790dbe44d44fd414784620d62093c01b01f203ea085c0fb0c62025400d40fb81f600240b487790e920c7c0e6875d1426163400d84e700be351c1b483dd01fa024a07dc00900be05a43bc87491426351c1b4801b07be098c0f5409382d21de40d98126803f227c4e28f0f13f5006e00f801b02d21de43688501012625541388629125d011e2488066803f007c07d809311b6024c4aa8047028e024c2f580fb1abe19ec004805f0da21d2449790a1133e25e42128d468127051c004805f0c8a03ec3a4848b1425011e0858a81012603ec00481690ef6017c0a3892f0a0217ac46d817b00ce096c55583f9008d05ee3a4817b06d2326c638844d01ca360c4aa417b9a8e452a07dc17b01f625540bd814701f606420bdc18702f6051c0c8c6d1204624ba0c3ca81028e05ec317800900be191470f84ed153a140411a81e082f7002454e805f028e05ec32289c482f7076c5408948828f1de40b48008824f17ac665867a803f0c5400f858d0b2204dc4cf401f862a007c0b4877902f6049c0ee80fd0bd6019c0958884824f0c5400f81690ef21d2402f81271a8e04dc5094127862a007c0b487790eba14042f58369028e284c07e806702562224093886a828f3e440d9814682f7007c0b487790da21d2402f85eb0e56143c28a85c506d20afc5098f9100ce04ac44f41799ba6264c31188851c16258a0bac479093a07f20b6c631049a06440ba4161857a061a0aac3fb1e1d050e22a8236825b2eb41da8022822b00f4047407180ce18cc078406f8c5242840e6807080330064037410980321dd206fc01901bd03f600c8c9681bb006414440b780322ec2053c019037d028e00c8bcc812b00647c3408b8032071a03bc0190c7d00f6234803d01b9018650a82b3156d00f603b8721221a0e0c6cb803d03be0254736846b0872177c20191870af60f5c1df808b033e028c00480608147006419984bd00ce23fc0538b9f1aee3cb4285874b1d81022e1c183d70af61c842358439082634542ef8fd704c63932030c0610116140c4578a6114ae28c40d08d328107006471b407780320e0c235915f192a03d421c80fd0bb2178c2f380a30f4a05ec2bd8077046202da03bc57b192a11ac1c1843908c6457c03b8d250a6101de0518c9501ea03f41e2859307060f5c1e583bf0af611ac21c85e30f4a17642f3840301ca118c8af810901220bb41da83b3024204542a282f50e760a54196879303da06e426f8bc300ee050c09683271a8a020c8b5816c8107019c16085c5010607645cf4083850e020c5b9414391fe44bc84a808a825b019c36786d91f4e1e0c242816906c5028e05180dd8706457c23580b70af5028e23583830872104c64a846307ae0ed468a8121022a02fc05e821d204a0cda03bcc9508d601dc0908f2080ef0e0c1da4011871e04b4011400d8066183c0118017001a0594047809d0022050403b80a314262f54430858f01b9028e0a081650c2e1de4368808f0286028c0a0839d10c20554459914f043d05562c78884828705040c289088147207405140dd8c1e01dc49740a38ef217ac06e80a313dd037652788a70b2a24da051c7790da20b72008c0330c1e004415e801d0b860c140bc8f24802300cc008855b0146036c307800d013a0734011801702ca151406e86110efe42dc3bc86d10662050c0aa8161142226d40fa835b0435058685d8bc5116d050e50490bb030a22b2051c0230066005c00681650022156c307809d0a8a037430887790e361b441b4814300ce0b444bc80a302ab27bc85d8a52828700cc00884f10a360cc41e8905507b616ac16740a383a627ba008c0330b86006401984f10c62183c006809d0046005c0b280110b6a050c1564011a2da2f6c0e6878b06d2004430a80670ef21c6c1688bce801b00cc0d581a50ab6066c2788c550a3645b42a2860f013a008c0c580ff0c1a06bc21f843d089a100c30887790dbe00348568dee801b005c25e80670ed20efc2978299014600340aa8161091106be00c86b31fc638143188bb108662eb20d5c0330336183c04e81ab000645046f741ab801600cc0d2855b1eea396a0d2c0190066) (ReplayFast.packedGroup 6 0x33600484a6819300245a040bf8012341a059c009193902c60049104815f00243dc40a380122a6204ec00913f1026e00489ec813300244bb409780122682046c009156d01f60048b7680f300245cb406f80122d6a035c00912a5017e0048a2680ab0024548405180122852020c009118d00ee00489168067002444e402b801223da00fc71500cd00360048ba4801710440334009801a002407c800a801300cc00f802b0012283c0e481a28067183c006868b0015007e006800b0c1e1a2c0b487790da2002404c800915610036005801f09e21a2400f800d003a007c00b80230ab2002c00f82cd02ca183c23b8f40803f007c005819f0019007e00f80090066017c01d891116a6085c10a403b8066017c20e802b0012183c4888af316e200f4011856f08b23d0441a81a11d3500ce004813e80631ecc25b8104803f00c400682bd006600ac00b8a090016003400e83ed09e2382470281690ef21b7c00f807d00cd00ce015800b001a00c4343860f136a28440fa8ed7057a0c12018c009141d00360048031001a283a018c0310016003401584f1002e39ac3bc871b0066036c2008c5506d243ca019c031001a002c01580171cd61de436f8a0918920f4400f806680630034015800900be153c01d8a0a801b00ac004860f001a00c4019805f0a9e176c4858b4d153a05fa019c00d0082079401981d30c1e00ac026c56f1d8d010654e8031001a00246084033806200340158009132a21f44b9854f042a114c4be4031801a00c40048998806300340f2803d0c1e00ac2b785db03a63b1a006c00d03a600ec0b487790da2005c1af82c50c5201ac011820d0f021b2c3bc86df0082232454d814300cd0036018800b09e2005c00681690ef21b4436f803318aa0e3c624818b1f5a374c1df806710f21212019c06b0046015444280c912f100c600b8055001613c401586891cd61e043658031071e062c0bc40318c1e116c327402b806600ac004800b04fa00c201ac0e301da1af2019c00b0c161344205800a80570a4c005c033005600d4026806f00ce002c0b487790dbe1b4401a8033000609e407281cd064e0b1400f404b871231ac0288504806b00d4005c00b00660af4006c00d00763e643444035801600cc0b487790da201bc047860f00f200d43ee81d302d6041c15e81690ef2023c035804b004500d603c803300160af40b487790da201bc04781410c1e0234035802308b6087c315804b0c52073483d89791c2600d2025c5eb009619ea046c60f020d01e60058033057a05a43bc806f011e17ac5098bd511ce24ba005c06f006601e4046809b012e002c00e8a0902d21e0c377889f0146275a04dc03300f2023404d801d045601bc046809d155623245e28a92813b00cc0378079011a026c00e800b02d21e0c37787790da2050431481cd0926008c04e8e13030a2b4c051c1a121b102760198079011a026c00e800b02d21de43688629039a147c271907b21421ddc1b988ef010e23e204dc00b02d21de4368806b0046026c02587dd110a1de43688e1312f1012e0a0804b019225242c78a8e8137002c0b487790da202ba04bd0e514250236019802b881e183c04e911f011a124c6c884f30d6613d46f4802a811b035c01940798016183c0378033011a027408a81690ef21b442f581fd0cf6089403c408d801605a43bc85eb011a357c33d408d806601bc00581690ef21b443bd85eb011e000c072832704b6013403340798b8218ac4cf915717a901be00b8032809b00cc020c03d082231941c780ff002100ce004804d122201bc0208141001201e401981e502d21de4368808d0136019c04b8999141e104424b81d3058a039c0b1815d07aa37f204bc04100f200cc0b4877b00122c042f58096813705a43bd8009160217ac24f8097888219da046c079006605a43bc8041011a019c00485eb088204aa046c04d17f201bc2088079006605a43bc804d0082002430785eb011a2e744cc8595171d02363db807b0cea028c2b7834680f300f4037c041009a050409e806f00f21a441dd82151c2101e60b487790da204f40048b01028201e4046821510fa1f74461408d80121de436889730fba2a2a037c041009a01ba03cc8971c0627a2037c141027a002428486110ef62c042f58911173a26645a9858f094a19da020c04d02820024488804116a604f41134041809a2a0409e8009122201bc5c7803d006601040d081b515e501060048b71141e05045c78b9d0c2e1de437286d10d36128c42b823d016612a428184b109661e341d18ab1026a2bcc6e482b3176e0104387406f8012309a026c06f009a023404b82d900f205a204bc00900de025c033808d009a058405f817515022a2a037c06f02c202340b487790da2002404cc9990fba283a037c08d02d21de437286d1001201bc0048092812f013400486330bd203f4188809280f31de400485eb017e01e40a64093973a2664558809315e502360268009153a00c2037c06f141d0136026813d001205045588325141d013600485eb011a023c026800b02d21de4058814c809b02340478009013601340b481fd0ef2384405f86d104e218a2026c0091602050402681a31c210236004808d007a00c2046c0090bd605a43bc877b0da2023404b871500ce096c7088099017d025e0b48009012e02c670880b1017f2ab42c7894e8163)) (q (ReplayFast.packedGroup 6 0x2e427c813f01be3a62006c01300fa00ec001800500320034009803d00f2023406f813502a900360288013011a022408a801b001a16340ec897080370064009800301be001401e80fd1cca176c2b78e9a8027014400c80bf000a0454046806100f2004c00680f70036025a009c01900c2023405f80f900f2001401e8115012e03342c880e90c52126c36a80130d26045406d85db196d006e07481270b71000e0028a810005006654080048027047c00940038056000c002896b022a16447368019001a39940c783bf01fa022403e813f08cd0066002805b000625ac0668115007a006c00c8078803704ec8324019800a022424d801e8027002c07e8145002303f400e40038032004c002838f003634ec001804b01fe0044002401b802609e40024003800a004c5448003000a004c00b80270a36006c09f8569039a103c0448c49077e319407f8403090a1cc47cf8051028e0bf40af4003800a004c013840f0005009e009836d0009007600580468027045406d854b000a016c01e80cd03ca0132004c0d505dd0016009801d0622024402880050026009c00e82fd00be02fc04786970032002433b8f9f057e0734066824509c60152002c017003a006401381e5019a0014009831100ee13840928c2c804f017402b8051007e073434b8009004d017601f801d0032041c0f24057807e007400c819d011d00fe028801d003200fc0e98096807f00fc047800912e2023201fc03f002e0524677801d000a38b402880170292007400c8115000a0b1436a869300ae003486b872b06d21514031847a80af002400b8115003a001416286d50d2601cc06d827d012a04ec06a840c807f005c0a4801d000a006408a809b013200fc02e800c807f005c08a801d0032026400290a30daa1a4c0a88074804f02fc31c86d901090076013808d003a01bc04780090d2e18bc33e86b900fa208c2278078804f01bc028801d0d2e002401386d50db21a4c046862f0c72022424e80d30bd2005c08a80970b723d14125800d0a8a14ec06d4027802e0454811808c803b01bc0288013003a0da4824401d80260da4004801d004e045406a8a9d0012023c0344027802e103c3c580e6803b02fc2508369003a0184871401d839a03342078524802701bc05f869700a20224004801d0cee1c74009803f105e028a009c009011201440098d16803b1a5c0288009003a004c013401d817e0224004803f155619dc00b8f9f022a07641624009801204542c88097011a002408a858d001a18c431a840b00ee036c059805100fa01bc15984050aa6384a004c01d001a163c00480d7012d0026037801700f2005c028807d0c6e113c0378405001200ec07680b5011900ae00c8096803b01bc00e80170d1601443968b0709e2015c051802b056e071407e83691892148a02bc0510c6e1014004801300ae02d40e9806a801300242148d3f064d007600b801d0e5a0a4c583847701b604f47a040858c5200fc162407f829e04b2036cf231ce2120c78f40598276197202ac0fb01623d8a009c01300dd010609b8ddc807f01040768054806701fc09640278112345a009c05101da00ea002ca9d1b32005c08a813b09c2004c03b8d990032005c08a81e5019a0cf42648005021639ec013816705360d242d585271d623aec0c083e7050a06a435486a10d0a01640688596800b11340028d99150200640718017022a022417e81050066035403740338b220c6c28a809b152a0272013c0e5067a0d5473d80270f6602147034027825220e43974013802e009c00287b70baa2a040728fdb003204545f7801301c5009e2ea8017153a1ecc7ed801903ca033419440138c62003402080af007e00ca002c0e5062205cc0b087cb09ba00140978077032a005c7ef908f004e0bdc765876b0b6100161888173032a359c46f83f307de018c7ef80050b5a004c1a583d7075601b20a4c11503b201420a3c05f057d050e005843a828304f409d8a68827f01e4255807c80cf03f40334023873e008a09ec551004504ee2ab8022826f0e94011413588aa008a099c4790cbd019e24a8066825b125c033412b8932019a07ec3d100cd034e31980668193180c7d440bd802e0b6205cc007091d0256044849d0622024607e8066811302445408088812301bc252803a811301e4251803a801f008c0db84bf001e00da040ce8b0c3a3a5a034ca091556194c4b840658dfa008a02fc2b30562017a02ec1dd0b1a435c85183690daa0f7c349815101021cac1298545213500661538d2100320254331901d0122052200cc0190062019402e812c80cb016c00c830f054e0af403480291c7a16c41b285b480bb016c00c847680630c3c15e8031034d016e0da83a3061e3f5c09b800d0032198c1e78067061e0a9c19e823d203a0a7403287b31a2a0f4c1b383e904ea01741e0817d0381006600c819f001900661878019011202f41538e4d0b620fcc09d82a7057a04542da8545089200f409580db09ce17b4315805b019201843324089854e16c4095857101120af4095830f054e16c42b8832b01a60b5405c80768257158c75640f78b1a0acc07b8079039a25c4289812789360da43938066801300245a4411580122e7a030c00900c1042e004813280eb002403a4105801208a207dc0090685039e004818c81c7002419d40df801207a206dc0091745) (q (ReplayFast.packedGroup 6 0x624017800307de1fec1ed81090115000e014802d023201e400a80271c6a057c0878111000500be00a802d02221314014811900f2009c71a815f021e000e002800307aa013c147802e800700540148079013e000c7918e17099e3eba017c0310266011a016c02900f2009c0af8015005201e4013809f031201140358129009601dc0b7802900f2009c09483db06ba001421b4027802a00a408e80790f6601ac01382f50bc20264055802e804f02240148079032d00560148079003e00540148027023a226c08c8045000a38d402880f103ca00b2018c06d0255005600f80150062062400280f103ca120401640318052011403c80050f6600c200ac029008a001401a808f003e015400a80390066010601588ee806700a4226805d0562017c71180330081017e5b9813d009a2dc202eca09142227ec50781f50c0620bc184852c8073050401c401580aa007c072801500a33b5c02e8051136a03b445b405d83ea008200ac203040202ac00a8dd080ab01e4014404194c2434c5b1403980a226d453680cf009900d603a8028805b3e6c76b402980aa3c8401681030052452478c402d805a01a402f402d805a017c035806300723c42016c02d083600b4101806b00bd00b676b81f500aa017c016806b00ba16c426c808306a500b60148f21003601f402f806b006a1f2405583791fe23c8c745835304063c441f284cb03063b5c1408067005900d60818f188053010479040258032028c040809480333cbc09b8de28023311c03040018052019400280a11fe2000403280ad0022046c09080a11fe2030c054802508762a040a18171098a052c3da80910a6a21644794011803602b403280c7015602841018ff1018602a401280a7006a2a0426285b10b5200440a5809700323b5c682884e814f01940508ff100520014000c23f00010286035807b00bd00060008f2f02063caa032c06509c202a405684c50146000c2678006812f025404884e1014202040ab8135012d000e6de81370005028e6f681371e7d0206255800680a7146c053404b8202012c029400f80d20212001c08100050006000800e813f431c00140938002024a04ec3190005026e0ad80028133084c0014097800214da04ac001036d02460008c38806f000401b4039800200e2046d1310005022e0008986811300043a640859f6e000a041c001067101fe7d0800280fb189c001407b8602000a03cc475000501d6239800280e7187c001406f8c32000a035c609000501a6303800280cf000440b406380020cca030c00113ad017e2bb800280bb000451a405b813e000a02bc02b11d1014601588a6809300ac44740358c8e000a018c3df009244f2009c003000a011401e80311f8a004a018c003027a04ec2b98b9a80270114270803500a200c400280450286002c07a807f087200f407e8d7d04820f541ae83690026034c02b829b01ca016c000800701ca010c16086d10df23f5c12f805d036e00dc09a81d91d85017600180010ae60d0455d40318062227a02dc00100860b041b586d115e600dc3ab405780060da4072805b0c0e09243c4805700c9016e04580b704d1015e00186070006000419985450c323b5c0fc8c39006e00e4696803080ab43bc0014051806a034c0018001062a1d12022c46d000500d6001800b232d001e0018007171e04ec0018007171e282401a804506d211b47e285730872299c5c884030271011600180351412001c5c7846d1f8a15cc5338b9105a646ac0fa803b8eaa14b201ac003000e2e3c5a580d514122aac0018007171e16fc6148b9102b62e52018c0030002275c4fd8a81141206842368fc50ae626d4508860503ea271462386688057000c0008ad300622d2c0d0802b14a627bc158800716a6076425f80f28063000401589ef097e000c5298031019208ec5aa403180061b743688e9d000e2d4a015c003005636ac5a5402b8002000c59e8031026a2b4c0158301000e431c2a280351c161cfc3a086d10dee04d45a989ef03b21f0c15f40358006001c25484ab13de2d4c1798b5901fa019c0238f5701c100c60bb80028057000c6d5808e8003000c1818003000e000c01891a10002011402a802b008a3aca015c003007636640158131063a00ec0158034808b00ac00087af0f4212e471a40318006468400f803b00560764022805103ca1d6c1878031054e376c1a78efd04163b5a028c03b03b23aca022c003234201141b480d500a2015c09187b3023a39ec7168e070196392a02bc0231b81015600f819880a3000c8d081e50062057a026c0d505b5012e28b80d880870acc1588a28806703546a1400180060c440198da900860dec086835700060c0c02283cf1fce0002019c0031b5215b4019403f800a283a01dc0030076001c507403b80063664015808f007600fc06a8045089a012c2178bf52086284c069840717d1012e00180d5008a11344fd88230e3e1a4c49780d5027637da01fc02b13dd00ee8d080028067000c2ea90f8803f46b4001400180060d243a2829d035a007c0698d9d000100ae0778002804f080c10080bb004a044a00fc19302b100762b08002803715cc00140198006011442c81b7026a3c8200bc12100c900362b68002800b001c001c003001a0304002401380f600ca001c013001a001488180d3000602e40414013801a00148818003002e) (ReplayFast.packedGroup 5 0x40078003000a000454e8b90800b001c00080050006003c5cd40078002000c003802700f2027453740078002003402d80010006004404280070baa002400540118002000c00780168013005c25080f1133a16440ee8971156500060028019013600040498019003600bc0044001800e004406a801900361134004800100e20b4438f86930e461b6409d81d91fc1000600c801b0136357c003801300ea0002009c13b01d60bcc4cf40118032001c04d8013002a04ec61480108033000c00b8009000e000c0138b9b14de0354158813b17da0c6c5d080f913390006000808e802f00045aa401580022d62009c00116a500460008a928013002448880270002002402b800701da1294001801114da208436b86b9085210145b84011889a006c5cd40098012000400180270041002600d80750002026c003808f001200c48e1858d00b1002604d800700020354047813b05c60bcc48a4003800a004c0088009000602f448840138022000c4888003171e00040018b530026113c5b840138002000c5a98027000e00242f8807114da0a8415880e501f200043018b53080e18b40478b9d09d219b45f886c71715004600081530056001c0768003000a009c536860303ea00dc17c4009804e000c003800504e229b485d86cf0db600dc06440038006001c0098009000225e46cd8a928013000407c8a930a9630a45ac4003804e001c00180ed001222dc2a58009000e010c5148bed198e29c42c880f91285000e00380090022076400182c50d9e1b5c35c8015004e296200ac4e5080a021c214844d00fe01ac514401183b20312004c00709ca152c0ec8017027207d40ec8603084214f401d4007807e009c4da80091422018400889c50f1e001c14d90c2801301a4042801d00d2023409d80190036113404d8bd5002a00040478a130b1a002449040158002006c00a808f0276026c5098c8501aa32f402440198002026c509801b03aa003c09d8075011e4192009c0010081002e0008b7306e6388a003c54b09ca0f1a001c13b00990006013803d008a000403985d9000610ea000c0070992018c000800b09f22162005c063028600a400c40018026001c04a800b099213e4255801f0046451c05280010699008e00384c909f2018c012401f800e025409a8da1003e00b401484351be2014c6a58ec901ba08440f3400b800e13240318439087e002c01484f910b2025409a84ab1be2008c79e4007950200f40034031805623aa00bc2592175000e00b8002805f07ec001402d822e000a014c1210005009e03d8002803f01bc0014015824a000e0148075003e00b400a8111004e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32445 : (runProg 6 (evenMask 217) (s32445,get4 s32445 0) p32445).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1.H1 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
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
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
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
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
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
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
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
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3918 := (m.poolC true [28] [2, 4] 0 1 (by decide))
  have Z3919 := (m.poolC true [28] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4061 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4261 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4509 := (m.poolC true [35, 62] [2] 0 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4717 := (m.poolC true [52, 62] [2] 0 0 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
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
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6001 := (m.poolC false [3, 34] [57] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 34] [60] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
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
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [57] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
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
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6637 := (m.poolC false [34, 43] [57] 0 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h8 h20 h28 h30 h35 h40 h63 h64 h76 h80 h84 h90 h93 h99 h102 h104 h107 h110 h120 h127 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u35 := negOk (f:=f) (i:=35) (fun eq => h35 ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u38 := (R u102 Z1924 102)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u118 := (R u126 (R u120 (R u102 Z2812 102) 120) 126)
  have good : Claims4 f s32445 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4375 u93 93),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z967 u84 84),(R (R (R Z5396 u63 63) u90 90) u127 127),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R (R u40 (R (R Z2056 u8 8) u38 38) 40) u56 56),Z6050,(R (R u40 (R (R Z2056 u8 8) u38 38) 40) u56 56),(R (R u40 (R (R Z2056 u8 8) u38 38) 40) u56 56)⟩,⟨(R u57 Z3032 57),(R (R Z6925 u35 35) u99 99),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z247,Z4933,Z247,Z247⟩,⟨(R u7 Z1146 7),(R Z5517 u93 93),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2308,Z6226,Z2308,Z2308⟩,⟨Z3412,(R Z7409 u80 80),Z3412,Z3412⟩⟩,⟨⟨(R Z491 u90 90),(R (R Z5035 u63 63) u127 127),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R u76 Z1430 76),Z5665,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2560,Z6390,Z2560,Z2560⟩,⟨Z3632,(R Z7693 u28 28),Z3632,Z3632⟩⟩,⟨⟨(R u7 Z713 7),(R Z5283 u107 107),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1746,(R (R Z5827 u63 63) u127 127),Z1746,Z1746⟩,⟨Z2744,Z6622,Z2744,Z2744⟩,Z3863⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4478 u107 107),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1027,(R Z5424 u93 93),Z1027,Z1027⟩,⟨Z2145,Z6100,Z2145,Z2145⟩,⟨(R Z3119 u128 128),(R (R Z7046 u35 35) u99 99),(R Z3119 u128 128),(R Z3119 u128 128)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4952 u93 93),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R Z1206 u8 8) u56 56),(R Z5562 u93 93),(R (R Z1206 u8 8) u56 56),(R (R Z1206 u8 8) u56 56)⟩,⟨(R u62 Z2360 62),Z6262,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3469,(R (R Z7494 u35 35) u99 99),Z3469,Z3469⟩⟩,⟨⟨(R u76 Z586 76),(R Z5198 u90 90),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1559,(R (R Z5692 u63 63) u127 127),Z1559,Z1559⟩,⟨Z2610,Z6436,Z2610,Z2610⟩,⟨Z3713,(R (R (R Z7750 u28 28) u35 35) u99 99),Z3713,Z3713⟩⟩,⟨⟨Z774,(R (R Z5312 u63 63) u127 127),Z774,Z774⟩,⟨Z1833,(R (R Z5865 u63 63) u127 127),Z1833,Z1833⟩,⟨(R u120 Z2855 120),Z6692,(R u120 Z2855 120),(R u120 Z2855 120)⟩,Z3947⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4645 u63 63) u127 127),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1079,Z5452,Z1079,Z1079⟩,⟨Z2196,Z6138,Z2196,Z2196⟩,⟨Z3317,(R (R Z7155 u35 35) u99 99),Z3317,Z3317⟩⟩,⟨⟨(R u71 Z333 71),(R Z4972 u93 93),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R (R Z1311 u28 28) u30 30),Z5596,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R (R Z2450 u107 107) u127 127),(R (R Z6312 u28 28) u80 80),(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,⟨Z3525,Z7536,Z3525,Z3525⟩⟩,⟨⟨Z626,Z5218,Z626,Z626⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5766,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R Z2664 u99 99),Z6490,(R Z2664 u99 99),(R Z2664 u99 99)⟩,⟨Z3760,(R (R Z7828 u35 35) u99 99),Z3760,Z3760⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z5334 u90 90) u93 93),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1885,Z5978,Z1885,Z1885⟩,⟨(R u57 Z2944 57),(R Z6796 u28 28),(R u57 Z2944 57),(R u57 Z2944 57)⟩,(R (R Z4119 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4717 u63 63) u127 127),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1114,Z5488,Z1114,Z1114⟩,⟨Z2259,Z6180,Z2259,Z2259⟩,⟨Z3351,(R (R Z7274 u35 35) u99 99),Z3351,Z3351⟩⟩,⟨⟨(R u65 Z431 65),Z4997,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1373,Z5626,Z1373,Z1373⟩,⟨(R (R (R (R Z2506 u80 80) u104 104) u110 110) u128 128),Z6352,(R (R (R (R Z2506 u80 80) u104 104) u110 110) u128 128),(R (R (R (R Z2506 u80 80) u104 104) u110 110) u128 128)⟩,⟨Z3579,(R (R Z7614 u35 35) u99 99),Z3579,Z3579⟩⟩,⟨⟨Z665,Z5243,Z665,Z665⟩,⟨(R u65 Z1695 65),(R (R (R Z5795 u63 63) u107 107) u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u120 Z2697 120),(R Z6548 u28 28),(R u120 Z2697 120),(R u120 Z2697 120)⟩,Z3809⟩,⟨⟨Z909,(R (R (R Z5362 u63 63) u90 90) u127 127),Z909,Z909⟩,⟨Z1977,Z6016,Z1977,Z1977⟩,⟨(R u121 Z2960 121),(R Z6846 u28 28),(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R Z4267 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4397 u93 93),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u20 Z974 20),(R (R (R Z5402 u63 63) u90 90) u127 127),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨(R u57 Z2095 57),Z6060,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z3048 121),(R (R Z6952 u35 35) u99 99),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R (R Z273 u8 8) u38 38),(R (R Z4938 u90 90) u93 93),(R (R Z273 u8 8) u38 38),(R (R Z273 u8 8) u38 38)⟩,⟨(R u71 Z1161 71),(R Z5544 u93 93),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2320,(R Z6234 u80 80),Z2320,Z2320⟩,⟨Z3424,(R (R Z7444 u28 28) u80 80),Z3424,Z3424⟩⟩,⟨⟨(R Z517 u12 12),(R (R Z5041 u63 63) u127 127),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R Z1469 u30 30),(R (R Z5671 u63 63) u127 127),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2572,Z6400,Z2572,Z2572⟩,⟨Z3663,(R (R Z7715 u35 35) u99 99),Z3663,Z3663⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z5291 u63 63) u127 127),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1752,Z5838,Z1752,Z1752⟩,⟨(R Z2769 u118 118),(R (R Z6639 u35 35) u99 99),(R Z2769 u118 118),(R Z2769 u118 118)⟩,Z3873⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4510 u63 63) u127 127),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1046,(R (R (R Z5430 u63 63) u93 93) u127 127),Z1046,Z1046⟩,⟨Z2159,(R Z6112 u80 80),Z2159,Z2159⟩,⟨Z3124,(R (R (R Z7075 u35 35) u80 80) u99 99),Z3124,Z3124⟩⟩,⟨⟨(R u71 Z320 71),(R Z4957 u107 107),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u120 Z1224 120),(R Z5570 u93 93),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2401,Z6280,Z2401,Z2401⟩,⟨Z3473,Z7508,Z3473,Z3473⟩⟩,⟨⟨(R (R u76 Z593 76) u80 80),(R Z5202 u90 90),(R (R u76 Z593 76) u80 80),(R (R u76 Z593 76) u80 80)⟩,⟨(R Z1578 u63 63),Z5700,(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R Z2634 u35 35),Z6448,(R Z2634 u35 35),(R Z2634 u35 35)⟩,⟨Z3719,(R Z7766 u28 28),Z3719,Z3719⟩⟩,⟨⟨(R (R Z783 u8 8) u12 12),(R (R Z5318 u90 90) u107 107),(R (R Z783 u8 8) u12 12),(R (R Z783 u8 8) u12 12)⟩,⟨(R Z1842 u35 35),Z5918,(R Z1842 u35 35),(R Z1842 u35 35)⟩,⟨(R Z2877 u127 127),Z6702,(R Z2877 u127 127),(R Z2877 u127 127)⟩,Z4061⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4650,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1092,Z5466,Z1092,Z1092⟩,⟨Z2212,Z6148,Z2212,Z2212⟩,⟨Z3321,(R (R (R Z7195 u35 35) u80 80) u99 99),Z3321,Z3321⟩⟩,⟨⟨Z387,(R (R (R Z4978 u63 63) u93 93) u127 127),Z387,Z387⟩,⟨Z1352,Z5610,Z1352,Z1352⟩,⟨Z2454,(R (R (R Z6322 u35 35) u80 80) u99 99),Z2454,Z2454⟩,⟨Z3534,Z7561,Z3534,Z3534⟩⟩,⟨⟨(R Z646 u93 93),(R Z5225 u93 93),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1634,Z5772,Z1634,Z1634⟩,⟨Z2669,(R (R Z6506 u35 35) u99 99),Z2669,Z2669⟩,Z3776⟩,⟨⟨(R u65 Z856 65),(R Z5342 u90 90),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u102 Z1899 102),Z5986,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u57 Z2948 57),(R Z6808 u28 28),(R u57 Z2948 57),(R u57 Z2948 57)⟩,(R Z4197 u93 93)⟩⟩,⟨⟨⟨(R u76 Z182 76),(R (R Z4731 u63 63) u127 127),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R Z1125 u118 118),Z5494,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z2282,Z6188,Z2282,Z2282⟩,⟨Z3359,(R Z7303 u80 80),Z3359,Z3359⟩⟩,⟨⟨Z447,Z5015,Z447,Z447⟩,⟨Z1377,Z5633,Z1377,Z1377⟩,⟨(R u57 Z2518 57),Z6360,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3594,Z7628,Z3594,Z3594⟩⟩,⟨⟨(R Z677 u30 30),Z5253,(R Z677 u30 30),(R Z677 u30 30)⟩,⟨Z1712,(R (R (R Z5801 u63 63) u107 107) u127 127),Z1712,Z1712⟩,⟨(R u120 Z2704 120),(R Z6562 u28 28),(R u120 Z2704 120),(R u120 Z2704 120)⟩,Z3830⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z5376 u90 90),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u7 Z1992 7),Z6026,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2964 121),(R (R Z6863 u35 35) u99 99),(R u121 Z2964 121),(R u121 Z2964 121)⟩,(R Z4290 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z4418 u63 63) u93 93) u127 127),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u20 Z982 20),(R (R (R Z5411 u63 63) u90 90) u127 127),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨(R u121 Z2115 121),Z6070,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R Z3092 u64 64),(R (R Z6985 u35 35) u99 99),(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R u102 Z289 102),(R (R Z4943 u90 90) u107 107),(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R u71 Z1169 71),(R Z5549 u93 93),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2342 u110 110),Z6242,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3441,(R Z7457 u80 80),Z3441,Z3441⟩⟩,⟨⟨(R u76 Z525 76),(R (R Z5046 u63 63) u127 127),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R u126 Z1542 126),(R Z5676 u107 107),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2584,Z6408,Z2584,Z2584⟩,⟨Z3690,(R (R (R Z7734 u28 28) u35 35) u99 99),Z3690,Z3690⟩⟩,⟨⟨(R u71 Z742 71),Z5296,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u102 Z1756 102),(R (R Z5846 u63 63) u127 127),(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u62 Z2790 62),(R (R Z6648 u35 35) u99 99),(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z3877⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4582,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1056,Z5437,Z1056,Z1056⟩,⟨Z2164,Z6120,Z2164,Z2164⟩,⟨(R u126 (R u121 Z3155 121) 126),(R (R Z7100 u35 35) u99 99),(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R u71 Z325 71),Z4961,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u57 Z1239 57),(R (R (R Z5576 u63 63) u93 93) u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2406,(R Z6294 u80 80),Z2406,Z2406⟩,⟨Z3509,(R Z7522 u28 28),Z3509,Z3509⟩⟩,⟨⟨(R (R u76 Z597 76) u80 80),(R Z5208 u93 93),(R (R u76 Z597 76) u80 80),(R (R u76 Z597 76) u80 80)⟩,⟨(R Z1600 u93 93),(R Z5753 u107 107),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨Z2643,Z6460,Z2643,Z2643⟩,⟨Z3737,(R (R Z7779 u35 35) u99 99),Z3737,Z3737⟩⟩,⟨⟨(R u1 Z817 1),(R Z5322 u90 90),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1864,Z5958,Z1864,Z1864⟩,⟨(R (R u120 (R (R Z2928 u104 104) u118 118) 120) u128 128),Z6727,(R (R u120 (R (R Z2928 u104 104) u118 118) 120) u128 128),(R (R u120 (R (R Z2928 u104 104) u118 118) 120) u128 128)⟩,Z4098⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4671 u63 63) u127 127),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1101 u30 30),Z5471,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2244,Z6162,Z2244,Z2244⟩,⟨Z3325,(R (R Z7231 u35 35) u99 99),Z3325,Z3325⟩⟩,⟨⟨(R u1 Z398 1),Z4984,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1360,Z5615,Z1360,Z1360⟩,⟨Z2467,(R Z6336 u80 80),Z2467,Z2467⟩,⟨Z3564,(R (R Z7581 u35 35) u99 99),Z3564,Z3564⟩⟩,⟨⟨(R Z651 u93 93),(R Z5231 u93 93),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R (R Z1655 u80 80) u128 128),Z5777,(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u20 Z2676 20),Z6520,(R u20 Z2676 20),(R u20 Z2676 20)⟩,Z3783⟩,⟨⟨Z873,(R Z5346 u90 90),Z873,Z873⟩,⟨(R u102 Z1905 102),Z5996,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u121 Z2952 121),(R (R Z6822 u35 35) u99 99),(R u121 Z2952 121),(R u121 Z2952 121)⟩,Z4247⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4924,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1129,(R (R Z5505 u63 63) u127 127),Z1129,Z1129⟩,⟨(R u76 Z2286 76),Z6200,(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨Z3376,(R (R (R Z7355 u28 28) u35 35) u99 99),Z3376,Z3376⟩⟩,⟨⟨(R Z462 u12 12),(R Z5021 u107 107),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1388,Z5639,Z1388,Z1388⟩,⟨(R u121 Z2538 121),Z6366,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3610,(R (R (R Z7645 u28 28) u35 35) u99 99),Z3610,Z3610⟩⟩,⟨⟨(R (R Z700 u80 80) u110 110),Z5270,(R (R Z700 u80 80) u110 110),(R (R Z700 u80 80) u110 110)⟩,⟨Z1726,(R (R (R Z5806 u63 63) u107 107) u127 127),Z1726,Z1726⟩,⟨Z2719,Z6586,Z2719,Z2719⟩,Z3840⟩,⟨⟨(R u20 Z922 20),(R (R Z5382 u90 90) u107 107),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨(R u71 Z2019 71),Z6034,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6878,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩,(R (R (R Z4309 u63 63) u90 90) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4452,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R u20 Z992 20) u28 28),(R Z5419 u93 93),(R (R u20 Z992 20) u28 28),(R (R u20 Z992 20) u28 28)⟩,⟨(R u121 Z2128 121),Z6086,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3106,(R (R Z7018 u35 35) u99 99),Z3106,Z3106⟩⟩,⟨⟨(R u102 Z293 102),(R Z4947 u90 90),(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R u71 Z1175 71),(R (R Z5557 u93 93) u107 107),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2347,Z6252,Z2347,Z2347⟩,⟨Z3451,(R (R (R Z7471 u35 35) u80 80) u99 99),Z3451,Z3451⟩⟩,⟨⟨(R u76 Z576 76),(R Z5193 u90 90),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1554,(R (R Z5686 u63 63) u127 127),Z1554,Z1554⟩,⟨Z2596,(R (R Z6422 u35 35) u99 99),Z2596,Z2596⟩,⟨Z3707,(R (R (R Z7741 u28 28) u35 35) u99 99),Z3707,Z3707⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z5302 u63 63) u127 127),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1818,Z5855,Z1818,Z1818⟩,⟨(R (R Z2849 u56 56) u63 63),Z6664,(R (R Z2849 u56 56) u63 63),(R (R Z2849 u56 56) u63 63)⟩,Z3899⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4594 u107 107),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1074 u93 93),(R Z5445 u107 107),(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨(R Z2183 u110 110),(R Z6130 u28 28),(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),(R Z7135 u28 28),(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4966 u93 93),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u57 Z1250 57),Z5588,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2429,(R Z6302 u80 80),Z2429,Z2429⟩,⟨Z3519,(R Z7529 u28 28),Z3519,Z3519⟩⟩,⟨⟨Z620,(R Z5213 u107 107),Z620,Z620⟩,⟨(R Z1604 u127 127),(R Z5757 u107 107),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R Z2660 u99 99),Z6478,(R Z2660 u99 99),(R Z2660 u99 99)⟩,⟨Z3754,(R (R Z7799 u35 35) u99 99),Z3754,Z3754⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z5330 u90 90) u93 93),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1868 u99 99),Z5968,(R Z1868 u99 99),(R Z1868 u99 99)⟩,⟨(R u57 Z2939 57),(R Z6779 u80 80),(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z4113⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4690 u63 63) u127 127),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1105,(R (R (R Z5480 u63 63) u107 107) u127 127),Z1105,Z1105⟩,⟨Z2250,Z6172,Z2250,Z2250⟩,⟨Z3333,(R Z7255 u28 28),Z3333,Z3333⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4990 u63 63) u127 127),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1368,(R Z5619 u107 107),Z1368,Z1368⟩,⟨(R (R (R Z2501 u104 104) u110 110) u128 128),(R Z6344 u80 80),(R (R (R Z2501 u104 104) u110 110) u128 128),(R (R (R Z2501 u104 104) u110 110) u128 128)⟩,⟨Z3570,(R Z7593 u28 28),Z3570,Z3570⟩⟩,⟨⟨Z656,(R Z5238 u107 107),Z656,Z656⟩,⟨Z1659,(R (R Z5785 u63 63) u127 127),Z1659,Z1659⟩,⟨(R u20 Z2686 20),(R Z6536 u28 28),(R u20 Z2686 20),(R u20 Z2686 20)⟩,Z3792⟩,⟨⟨(R u20 Z879 20),(R (R Z5354 u90 90) u107 107),(R u20 Z879 20),(R u20 Z879 20)⟩,⟨(R (R (R u102 Z1973 102) u104 104) u118 118),(R (R Z6003 u35 35) u99 99),(R (R (R u102 Z1973 102) u104 104) u118 118),(R (R (R u102 Z1973 102) u104 104) u118 118)⟩,⟨(R u121 Z2956 121),(R Z6839 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R Z4255 u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4929,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1139 7),(R Z5513 u93 93),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2295,Z6212,Z2295,Z2295⟩,⟨Z3384,(R Z7398 u80 80),Z3384,Z3384⟩⟩,⟨⟨(R u76 Z477 76),(R (R (R Z5028 u63 63) u107 107) u127 127),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1392,(R (R Z5649 u63 63) u127 127),Z1392,Z1392⟩,⟨(R u121 Z2547 121),(R (R Z6376 u35 35) u99 99),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3615,Z7683,Z3615,Z3615⟩⟩,⟨⟨(R (R Z704 u80 80) u110 110),(R (R Z5276 u63 63) u127 127),(R (R Z704 u80 80) u110 110),(R (R Z704 u80 80) u110 110)⟩,⟨Z1740,Z5817,Z1740,Z1740⟩,⟨Z2735,Z6600,Z2735,Z2735⟩,Z3859⟩,⟨⟨Z958,(R (R Z5388 u90 90) u107 107),Z958,Z958⟩,⟨(R u40 (R (R Z2052 u8 8) u38 38) 40),(R Z6042 u80 80),(R u40 (R (R Z2052 u8 8) u38 38) 40),(R u40 (R (R Z2052 u8 8) u38 38) 40)⟩,⟨Z3018,(R (R Z6894 u35 35) u99 99),Z3018,Z3018⟩,Z4322⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4383 u93 93),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z968 u84 84),(R Z5397 u90 90),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z2083,Z6052,Z2083,Z2083⟩,⟨(R u57 Z3033 57),(R (R Z6936 u28 28) u80 80),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R Z268 u8 8),Z4935,(R Z268 u8 8),(R Z268 u8 8)⟩,⟨(R u7 Z1148 7),(R (R (R Z5520 u63 63) u93 93) u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2310,Z6228,Z2310,Z2310⟩,⟨Z3415,(R (R (R Z7416 u35 35) u80 80) u99 99),Z3415,Z3415⟩⟩,⟨⟨Z493,Z5036,Z493,Z493⟩,⟨(R u76 Z1439 76),Z5666,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2566,Z6392,Z2566,Z2566⟩,⟨Z3641,Z7701,Z3641,Z3641⟩⟩,⟨⟨(R u7 Z714 7),(R (R (R Z5284 u63 63) u107 107) u127 127),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u102 Z1749 102),(R (R Z5831 u63 63) u127 127),(R u102 Z1749 102),(R u102 Z1749 102)⟩,⟨Z2761,(R (R Z6632 u35 35) u99 99),Z2761,Z2761⟩,Z3864⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4486,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1032,(R Z5425 u93 93),Z1032,Z1032⟩,⟨Z2151,Z6104,Z2151,Z2151⟩,⟨(R Z3120 u128 128),(R Z7058 u28 28),(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R (R u7 Z317 7) u8 8),Z4953,(R (R u7 Z317 7) u8 8),(R (R u7 Z317 7) u8 8)⟩,⟨(R u120 Z1212 120),(R (R (R Z5565 u63 63) u93 93) u127 127),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u62 Z2364 62),(R (R Z6268 u35 35) u99 99),(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3470,Z7497,Z3470,Z3470⟩⟩,⟨⟨(R u76 Z587 76),(R (R Z5199 u90 90) u107 107),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1564,Z5693,Z1564,Z1564⟩,⟨(R Z2611 u118 118),Z6440,(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z3715,(R (R (R Z7751 u28 28) u35 35) u99 99),Z3715,Z3715⟩⟩,⟨⟨(R (R Z779 u8 8) u12 12),(R (R Z5313 u90 90) u93 93),(R (R Z779 u8 8) u12 12),(R (R Z779 u8 8) u12 12)⟩,⟨(R u40 Z1835 40),(R (R Z5868 u63 63) u127 127),(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨(R u120 Z2857 120),Z6694,(R u120 Z2857 120),(R u120 Z2857 120)⟩,Z4055⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4646 u63 63) u127 127),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1082,(R (R Z5453 u63 63) u127 127),Z1082,Z1082⟩,⟨Z2202,(R (R Z6142 u35 35) u99 99),Z2202,Z2202⟩,⟨Z3318,(R (R Z7156 u35 35) u99 99),Z3318,Z3318⟩⟩,⟨⟨(R u71 Z361 71),(R Z4973 u93 93),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1312 u28 28),(R (R Z5597 u63 63) u127 127),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R Z2451 u127 127),(R Z6314 u80 80),(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3527,(R (R Z7548 u35 35) u99 99),Z3527,Z3527⟩⟩,⟨⟨Z629,(R (R Z5221 u63 63) u127 127),Z629,Z629⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z5767 u63 63) u127 127),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R Z2665 u99 99),Z6492,(R Z2665 u99 99),(R Z2665 u99 99)⟩,⟨Z3762,(R (R Z7830 u35 35) u99 99),Z3762,Z3762⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z5335 u90 90) u93 93),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1888,Z5980,Z1888,Z1888⟩,⟨(R u57 Z2945 57),(R (R Z6799 u35 35) u99 99),(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z4190 u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4718 u63 63) u127 127),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1116,Z5489,Z1116,Z1116⟩,⟨Z2279,Z6182,Z2279,Z2279⟩,⟨Z3352,(R (R Z7275 u35 35) u99 99),Z3352,Z3352⟩⟩,⟨⟨Z436,(R (R Z5001 u63 63) u127 127),Z436,Z436⟩,⟨Z1374,Z5627,Z1374,Z1374⟩,⟨Z2507,Z6354,Z2507,Z2507⟩,⟨Z3589,(R (R Z7615 u35 35) u99 99),Z3589,Z3589⟩⟩,⟨⟨Z670,(R (R Z5246 u63 63) u127 127),Z670,Z670⟩,⟨(R u65 Z1703 65),(R Z5796 u107 107),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u120 Z2698 120),(R Z6554 u28 28),(R u120 Z2698 120),(R u120 Z2698 120)⟩,Z3818⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R Z5373 u90 90) u107 107),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u40 (R u7 Z1981 7) 40),Z6020,(R u40 (R u7 Z1981 7) 40),(R u40 (R u7 Z1981 7) 40)⟩,⟨(R u121 Z2961 121),(R (R Z6849 u35 35) u99 99),(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R Z4274 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4399 u93 93),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u20 Z976 20),(R Z5403 u90 90),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R u57 Z2097 57),(R Z6062 u28 28),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u121 Z3059 121),Z6955,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u102 Z286 102),(R Z4939 u90 90),(R u102 Z286 102),(R u102 Z286 102)⟩,⟨(R u71 Z1163 71),(R Z5545 u93 93),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2332,(R Z6236 u80 80),Z2332,Z2332⟩,⟨Z3425,(R (R (R (R Z7446 u28 28) u35 35) u80 80) u99 99),Z3425,Z3425⟩⟩,⟨⟨(R Z518 u12 12),Z5042,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R Z1470 u30 30),(R Z5672 u107 107),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2579,Z6402,Z2579,Z2579⟩,⟨Z3665,(R (R Z7716 u35 35) u99 99),Z3665,Z3665⟩⟩,⟨⟨(R u7 Z722 7),Z5292,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1753,Z5839,Z1753,Z1753⟩,⟨(R Z2770 u118 118),(R (R Z6642 u35 35) u99 99),(R Z2770 u118 118),(R Z2770 u118 118)⟩,Z3874⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4554 u107 107),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1047,Z5431,Z1047,Z1047⟩,⟨Z2160,Z6114,Z2160,Z2160⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z7078 u80 80),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u71 Z321 71),Z4958,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u120 Z1228 120),(R (R (R Z5571 u63 63) u93 93) u127 127),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z2402,Z6284,Z2402,Z2402⟩,⟨Z3475,(R Z7512 u28 28),Z3475,Z3475⟩⟩,⟨⟨(R (R u76 Z594 76) u80 80),(R Z5203 u90 90),(R (R u76 Z594 76) u80 80),(R (R u76 Z594 76) u80 80)⟩,⟨(R Z1579 u63 63),(R (R Z5701 u63 63) u127 127),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2635,Z6452,Z2635,Z2635⟩,⟨Z3722,(R (R Z7769 u35 35) u99 99),Z3722,Z3722⟩⟩,⟨⟨(R (R Z784 u8 8) u12 12),(R Z5319 u90 90),(R (R Z784 u8 8) u12 12),(R (R Z784 u8 8) u12 12)⟩,⟨Z1858,Z5930,Z1858,Z1858⟩,⟨(R u120 Z2911 120),Z6704,(R u120 Z2911 120),(R u120 Z2911 120)⟩,Z4082⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4654,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1097 u30 30),Z5467,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R Z2213 u35 35),Z6154,(R Z2213 u35 35),(R Z2213 u35 35)⟩,⟨Z3322,(R Z7205 u28 28),Z3322,Z3322⟩⟩,⟨⟨(R u1 Z389 1),Z4981,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1355,Z5611,Z1355,Z1355⟩,⟨(R u40 Z2459 40),(R (R (R Z6324 u35 35) u80 80) u99 99),(R u40 Z2459 40),(R u40 Z2459 40)⟩,⟨Z3545,Z7562,Z3545,Z3545⟩⟩,⟨⟨Z647,(R (R Z5226 u93 93) u107 107),Z647,Z647⟩,⟨Z1637,(R (R Z5773 u63 63) u127 127),Z1637,Z1637⟩,⟨(R u20 Z2670 20),(R (R Z6508 u35 35) u99 99),(R u20 Z2670 20),(R u20 Z2670 20)⟩,Z3778⟩,⟨⟨Z859,(R (R Z5343 u90 90) u107 107),Z859,Z859⟩,⟨(R u102 Z1900 102),Z5988,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u121 Z2949 121),(R (R Z6811 u35 35) u99 99),(R u121 Z2949 121),(R u121 Z2949 121)⟩,Z4206⟩⟩,⟨⟨⟨(R u76 Z185 76),(R Z4921 u90 90),(R u76 Z185 76),(R u76 Z185 76)⟩,⟨(R Z1126 u118 118),Z5495,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u76 Z2283 76),Z6192,(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨Z3372,(R Z7343 u28 28),Z3372,Z3372⟩⟩,⟨⟨Z450,Z5017,Z450,Z450⟩,⟨Z1384,Z5634,Z1384,Z1384⟩,⟨(R u57 Z2524 57),(R Z6362 u28 28),(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3595,Z7630,Z3595,Z3595⟩⟩,⟨⟨Z683,Z5256,Z683,Z683⟩,⟨Z1714,(R Z5802 u107 107),Z1714,Z1714⟩,⟨Z2706,(R Z6564 u28 28),Z2706,Z2706⟩,Z3833⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z5377 u90 90),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u7 Z1993 7),Z6028,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R (R Z6865 u35 35) u99 99),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,(R Z4291 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z4419 u63 63) u93 93) u127 127),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u20 Z983 20),(R (R (R Z5414 u63 63) u90 90) u127 127),(R u20 Z983 20),(R u20 Z983 20)⟩,⟨(R u121 Z2117 121),(R (R Z6074 u35 35) u99 99),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R Z3093 u28 28) u64 64),Z6988,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨Z290,(R Z4944 u90 90),Z290,Z290⟩,⟨(R u71 Z1171 71),(R (R (R Z5550 u63 63) u93 93) u127 127),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2344 u110 110),Z6244,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3443,(R Z7458 u80 80),Z3443,Z3443⟩⟩,⟨⟨(R Z545 u107 107),(R (R Z5050 u63 63) u127 127),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R u126 Z1546 126),(R Z5678 u107 107),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2585,(R Z6410 u28 28),Z2585,Z2585⟩,⟨Z3691,(R Z7737 u28 28),Z3691,Z3691⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z5297 u63 63) u127 127),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u102 Z1757 102),Z5848,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨Z2825,(R (R Z6650 u35 35) u99 99),Z2825,Z2825⟩,Z3878⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4583,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1070 u93 93),Z5438,(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z2166,Z6124,Z2166,Z2166⟩,⟨(R u126 (R u121 Z3156 121) 126),(R (R Z7121 u35 35) u99 99),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u71 Z326 71),Z4962,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u57 Z1242 57),(R (R (R Z5580 u63 63) u93 93) u127 127),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2408,(R Z6296 u80 80),Z2408,Z2408⟩,⟨Z3512,(R (R (R Z7524 u28 28) u35 35) u99 99),Z3512,Z3512⟩⟩,⟨⟨(R (R u76 Z598 76) u80 80),Z5209,(R (R u76 Z598 76) u80 80),(R (R u76 Z598 76) u80 80)⟩,⟨(R (R Z1601 u93 93) u127 127),(R Z5754 u107 107),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨Z2646,(R (R Z6466 u35 35) u99 99),Z2646,Z2646⟩,⟨Z3739,(R (R Z7780 u35 35) u99 99),Z3739,Z3739⟩⟩,⟨⟨(R u1 Z823 1),(R Z5325 u90 90),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R Z1865 u99 99) u104 104),Z5960,(R (R Z1865 u99 99) u104 104),(R (R Z1865 u99 99) u104 104)⟩,⟨(R (R u120 (R Z2929 u104 104) 120) u128 128),(R (R Z6741 u35 35) u99 99),(R (R u120 (R Z2929 u104 104) 120) u128 128),(R (R u120 (R Z2929 u104 104) 120) u128 128)⟩,Z4099⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4686,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1102 u30 30),(R (R Z5472 u63 63) u127 127),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2245,Z6166,Z2245,Z2245⟩,⟨Z3326,(R (R Z7241 u35 35) u99 99),Z3326,Z3326⟩⟩,⟨⟨(R u1 Z401 1),Z4985,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R Z1363 u28 28),(R (R Z5616 u63 63) u127 127),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u40 Z2469 40),(R Z6338 u80 80),(R u40 Z2469 40),(R u40 Z2469 40)⟩,⟨Z3566,Z7584,Z3566,Z3566⟩⟩,⟨⟨Z652,(R Z5233 u93 93),Z652,Z652⟩,⟨(R (R Z1656 u80 80) u128 128),(R (R Z5778 u63 63) u127 127),(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨Z2680,Z6524,Z2680,Z2680⟩,Z3784⟩,⟨⟨(R u20 Z875 20),(R Z5347 u90 90),(R u20 Z875 20),(R u20 Z875 20)⟩,⟨Z1923,Z5998,Z1923,Z1923⟩,⟨(R u121 Z2953 121),(R Z6829 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R (R Z4249 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4925,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1132 7),(R (R Z5508 u63 63) u127 127),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u76 Z2287 76),Z6202,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3378,(R (R Z7379 u35 35) u99 99),Z3378,Z3378⟩⟩,⟨⟨(R u76 Z467 76),(R Z5022 u107 107),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1389,(R (R Z5642 u63 63) u127 127),Z1389,Z1389⟩,⟨(R u121 Z2541 121),Z6368,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3611,(R Z7648 u28 28),Z3611,Z3611⟩⟩,⟨⟨(R (R Z701 u80 80) u110 110),Z5271,(R (R Z701 u80 80) u110 110),(R (R Z701 u80 80) u110 110)⟩,⟨(R Z1734 u38 38),(R (R (R Z5810 u63 63) u107 107) u127 127),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2723,Z6588,Z2723,Z2723⟩,Z3841⟩,⟨⟨(R u20 Z924 20),(R (R Z5383 u90 90) u107 107),(R u20 Z924 20),(R u20 Z924 20)⟩,⟨(R u71 Z2023 71),Z6036,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6879,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R (R (R Z4310 u63 63) u90 90) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4462,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R u20 Z994 20) u28 28),(R Z5421 u93 93),(R (R u20 Z994 20) u28 28),(R (R u20 Z994 20) u28 28)⟩,⟨(R Z2131 u107 107),Z6090,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3107,(R (R Z7019 u35 35) u99 99),Z3107,Z3107⟩⟩,⟨⟨Z294,(R Z4948 u90 90),Z294,Z294⟩,⟨Z1182,(R (R (R (R Z5558 u63 63) u93 93) u107 107) u127 127),Z1182,Z1182⟩,⟨(R u62 Z2351 62),(R Z6256 u28 28),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3452,(R (R (R Z7472 u35 35) u80 80) u99 99),Z3452,Z3452⟩⟩,⟨⟨(R u76 Z580 76),(R (R Z5194 u90 90) u93 93),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1555,Z5688,Z1555,Z1555⟩,⟨Z2602,(R (R Z6424 u35 35) u99 99),Z2602,Z2602⟩,⟨Z3708,(R Z7744 u28 28),Z3708,Z3708⟩⟩,⟨⟨(R u71 Z751 71),Z5303,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u40 Z1829 40),(R (R Z5856 u63 63) u127 127),(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨(R (R Z2850 u56 56) u63 63),Z6668,(R (R Z2850 u56 56) u63 63),(R (R Z2850 u56 56) u63 63)⟩,(R Z3918 u93 93)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z4618 u63 63) u107 107) u127 127),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1075 u93 93),Z5447,(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨(R Z2185 u110 110),(R Z6132 u28 28),(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨(R u126 Z3199 126),(R (R Z7145 u35 35) u99 99),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4967 u93 93),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u121 Z1276 121),(R Z5589 u107 107),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2431,(R Z6304 u80 80),Z2431,Z2431⟩,⟨Z3521,(R Z7530 u28 28),Z3521,Z3521⟩⟩,⟨⟨Z621,Z5215,Z621,Z621⟩,⟨(R (R Z1605 u93 93) u127 127),(R Z5759 u107 107),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨Z2661,Z6480,Z2661,Z2661⟩,⟨Z3756,(R (R Z7800 u35 35) u99 99),Z3756,Z3756⟩⟩,⟨⟨(R u65 Z843 65),(R (R (R Z5331 u90 90) u93 93) u107 107),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R Z1869 u99 99) u104 104),(R Z5972 u80 80),(R (R Z1869 u99 99) u104 104),(R (R Z1869 u99 99) u104 104)⟩,⟨(R u57 Z2940 57),(R Z6780 u80 80),(R u57 Z2940 57),(R u57 Z2940 57)⟩,Z4114⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4706 u63 63) u127 127),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1108,Z5481,Z1108,Z1108⟩,⟨Z2253,(R Z6174 u80 80),Z2253,Z2253⟩,⟨Z3337,(R (R Z7258 u35 35) u99 99),Z3337,Z3337⟩⟩,⟨⟨(R u65 Z422 65),Z4992,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1369,(R Z5621 u107 107),Z1369,Z1369⟩,⟨(R (R (R Z2503 u80 80) u110 110) u128 128),(R Z6346 u80 80),(R (R (R Z2503 u80 80) u110 110) u128 128),(R (R (R Z2503 u80 80) u110 110) u128 128)⟩,⟨Z3572,(R Z7595 u28 28),Z3572,Z3572⟩⟩,⟨⟨Z657,Z5240,Z657,Z657⟩,⟨(R u1 Z1668 1),(R (R Z5788 u63 63) u127 127),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u120 Z2693 120),(R Z6538 u28 28),(R u120 Z2693 120),(R u120 Z2693 120)⟩,Z3801⟩,⟨⟨Z881,(R Z5355 u90 90),Z881,Z881⟩,⟨(R (R (R (R u102 Z1974 102) u104 104) u110 110) u118 118),(R (R Z6004 u35 35) u99 99),(R (R (R (R u102 Z1974 102) u104 104) u110 110) u118 118),(R (R (R (R u102 Z1974 102) u104 104) u110 110) u118 118)⟩,⟨(R u121 Z2957 121),(R Z6840 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R Z4261 u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4930,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1141 7),(R Z5514 u93 93),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2299,Z6218,Z2299,Z2299⟩,⟨Z3385,(R (R Z7401 u28 28) u80 80),Z3385,Z3385⟩⟩,⟨⟨(R u76 Z479 76),Z5029,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1393,(R (R Z5652 u63 63) u127 127),Z1393,Z1393⟩,⟨(R u121 Z2548 121),Z6378,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3616,(R Z7688 u28 28),Z3616,Z3616⟩⟩,⟨⟨Z705,(R Z5278 u107 107),Z705,Z705⟩,⟨Z1741,Z5821,Z1741,Z1741⟩,⟨Z2740,(R (R Z6602 u35 35) u99 99),Z2740,Z2740⟩,Z3860⟩,⟨⟨Z961,(R (R (R (R Z5389 u63 63) u90 90) u107 107) u127 127),Z961,Z961⟩,⟨(R (R u40 (R (R Z2053 u8 8) u38 38) 40) u56 56),(R Z6044 u80 80),(R (R u40 (R (R Z2053 u8 8) u38 38) 40) u56 56),(R (R u40 (R (R Z2053 u8 8) u38 38) 40) u56 56)⟩,⟨(R u57 Z3020 57),(R (R Z6910 u35 35) u99 99),(R u57 Z3020 57),(R u57 Z3020 57)⟩,Z4342⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4387 u93 93) u107 107),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u20 Z971 20),(R Z5398 u90 90),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R u57 Z2086 57),Z6054,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z3034 57),(R (R (R Z6939 u35 35) u80 80) u99 99),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),(R (R Z4936 u63 63) u127 127),(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨(R u7 Z1149 7),(R Z5524 u93 93),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2316,Z6230,Z2316,Z2316⟩,⟨Z3417,(R Z7421 u80 80),Z3417,Z3417⟩⟩,⟨⟨(R Z514 u12 12),Z5037,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R (R Z1442 u84 84) u90 90),Z5667,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2567,Z6396,Z2567,Z2567⟩,⟨Z3656,(R (R Z7705 u35 35) u99 99),Z3656,Z3656⟩⟩,⟨⟨(R u7 Z716 7),Z5285,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u102 Z1750 102),(R (R Z5834 u63 63) u127 127),(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R Z2766 u118 118),(R (R Z6637 u35 35) u99 99),(R Z2766 u118 118),(R Z2766 u118 118)⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4494,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1038,(R Z5427 u93 93),Z1038,Z1038⟩,⟨Z2154,Z6108,Z2154,Z2154⟩,⟨Z3121,(R (R Z7061 u35 35) u99 99),Z3121,Z3121⟩⟩,⟨⟨(R u71 Z318 71),Z4954,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u120 Z1217 120),(R Z5566 u93 93),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R u62 Z2367 62),Z6272,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3471,Z7498,Z3471,Z3471⟩⟩,⟨⟨(R u76 Z588 76),(R Z5200 u90 90),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1574,Z5696,Z1574,Z1574⟩,⟨(R Z2612 u118 118),Z6444,(R Z2612 u118 118),(R Z2612 u118 118)⟩,⟨Z3716,(R (R (R Z7752 u28 28) u35 35) u99 99),Z3716,Z3716⟩⟩,⟨⟨(R (R Z780 u8 8) u12 12),(R Z5314 u90 90),(R (R Z780 u8 8) u12 12),(R (R Z780 u8 8) u12 12)⟩,⟨(R u40 Z1836 40),(R (R Z5871 u63 63) u127 127),(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨(R u120 Z2858 120),Z6695,(R u120 Z2858 120),(R u120 Z2858 120)⟩,(R Z4058 u90 90)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4647 u63 63) u127 127),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1083,(R Z5464 u107 107),Z1083,Z1083⟩,⟨Z2208,(R (R Z6144 u35 35) u99 99),Z2208,Z2208⟩,⟨Z3319,(R (R Z7157 u35 35) u99 99),Z3319,Z3319⟩⟩,⟨⟨(R u71 Z363 71),(R Z4975 u93 93),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5608 u107 107),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R (R Z2452 u107 107) u127 127),(R Z6316 u80 80),(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3528,(R (R Z7549 u35 35) u99 99),Z3528,Z3528⟩⟩,⟨⟨Z632,(R Z5222 u93 93),Z632,Z632⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5768,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2666,(R Z6496 u28 28),Z2666,Z2666⟩,⟨Z3763,Z7849,Z3763,Z3763⟩⟩,⟨⟨(R u65 Z853 65),(R (R (R (R Z5339 u63 63) u90 90) u93 93) u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1893 u38 38),Z5982,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u57 Z2946 57),Z6802,(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R Z4191 u90 90)⟩⟩,⟨⟨⟨Z141,(R (R Z4719 u63 63) u127 127),Z141,Z141⟩,⟨Z1119,Z5492,Z1119,Z1119⟩,⟨Z2280,Z6184,Z2280,Z2280⟩,⟨Z3353,(R (R Z7297 u28 28) u80 80),Z3353,Z3353⟩⟩,⟨⟨Z440,Z5013,Z440,Z440⟩,⟨Z1375,(R (R Z5631 u63 63) u127 127),Z1375,Z1375⟩,⟨(R u57 Z2509 57),Z6356,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3591,(R (R Z7616 u35 35) u99 99),Z3591,Z3591⟩⟩,⟨⟨(R Z675 u30 30),Z5248,(R Z675 u30 30),(R Z675 u30 30)⟩,⟨(R u65 Z1704 65),(R Z5798 u107 107),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2700,(R Z6558 u28 28),Z2700,Z2700⟩,Z3823⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z5374 u90 90),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u40 (R u7 Z1986 7) 40),Z6022,(R u40 (R u7 Z1986 7) 40),(R u40 (R u7 Z1986 7) 40)⟩,⟨(R u121 Z2962 121),Z6853,(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R Z4275 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4405 u93 93),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u20 Z977 20),(R Z5406 u90 90),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨(R u57 Z2099 57),(R Z6064 u28 28),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R (R Z3069 u107 107) u127 127),(R (R Z6964 u35 35) u99 99),(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩⟩,⟨⟨Z287,(R Z4940 u90 90),Z287,Z287⟩,⟨(R u71 Z1165 71),(R Z5546 u93 93),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2336,Z6238,Z2336,Z2336⟩,⟨Z3427,(R (R Z7449 u28 28) u80 80),Z3427,Z3427⟩⟩,⟨⟨(R u76 Z520 76),Z5043,(R u76 Z520 76),(R u76 Z520 76)⟩,⟨(R Z1472 u30 30),(R Z5673 u107 107),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2581,Z6404,Z2581,Z2581⟩,⟨Z3670,Z7727,Z3670,Z3670⟩⟩,⟨⟨(R u7 Z723 7),Z5293,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1754,Z5841,Z1754,Z1754⟩,⟨(R u62 Z2777 62),(R (R Z6644 u35 35) u99 99),(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z3875⟩⟩,⟨⟨⟨Z35,(R Z4555 u107 107),Z35,Z35⟩,⟨Z1049,Z5433,Z1049,Z1049⟩,⟨Z2161,Z6116,Z2161,Z2161⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z7085 u28 28),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u71 Z322 71),Z4959,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1229 u84 84),(R Z5573 u93 93),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2403,Z6288,Z2403,Z2403⟩,⟨Z3501,(R (R Z7515 u35 35) u99 99),Z3501,Z3501⟩⟩,⟨⟨(R (R u76 Z595 76) u80 80),(R Z5206 u90 90),(R (R u76 Z595 76) u80 80),(R (R u76 Z595 76) u80 80)⟩,⟨Z1584,(R (R Z5704 u63 63) u127 127),Z1584,Z1584⟩,⟨(R Z2637 u35 35),(R Z6454 u28 28),(R Z2637 u35 35),(R Z2637 u35 35)⟩,⟨Z3733,Z7773,Z3733,Z3733⟩⟩,⟨⟨Z811,(R Z5320 u90 90),Z811,Z811⟩,⟨Z1859,Z5954,Z1859,Z1859⟩,⟨(R (R u120 (R (R Z2925 u104 104) u118 118) 120) u128 128),Z6708,(R (R u120 (R (R Z2925 u104 104) u118 118) 120) u128 128),(R (R u120 (R (R Z2925 u104 104) u118 118) 120) u128 128)⟩,(R Z4086 u107 107)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4666,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1098 u30 30),Z5468,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2242,Z6156,Z2242,Z2242⟩,⟨Z3323,(R (R Z7220 u35 35) u99 99),Z3323,Z3323⟩⟩,⟨⟨(R u1 Z392 1),(R Z4982 u107 107),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1358,Z5612,Z1358,Z1358⟩,⟨Z2461,(R Z6328 u80 80),Z2461,Z2461⟩,⟨Z3550,Z7564,Z3550,Z3550⟩⟩,⟨⟨(R Z649 u93 93),(R Z5227 u93 93),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨Z1643,Z5774,Z1643,Z1643⟩,⟨Z2674,Z6512,Z2674,Z2674⟩,Z3780⟩,⟨⟨Z864,(R Z5344 u90 90),Z864,Z864⟩,⟨(R u102 Z1902 102),(R Z5990 u28 28),(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨(R u121 Z2950 121),Z6814,(R u121 Z2950 121),(R u121 Z2950 121)⟩,Z4226⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4922,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R Z1127 u118 118),(R (R Z5498 u63 63) u127 127),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u76 Z2284 76),(R Z6196 u28 28),(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3373,Z7349,Z3373,Z3373⟩⟩,⟨⟨Z459,Z5019,Z459,Z459⟩,⟨Z1385,Z5636,Z1385,Z1385⟩,⟨(R u57 Z2525 57),(R Z6363 u28 28),(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3596,(R Z7633 u28 28),Z3596,Z3596⟩⟩,⟨⟨Z686,(R (R Z5257 u63 63) u127 127),Z686,Z686⟩,⟨Z1715,(R Z5803 u107 107),Z1715,Z1715⟩,⟨(R u120 Z2709 120),(R (R Z6576 u35 35) u99 99),(R u120 Z2709 120),(R u120 Z2709 120)⟩,Z3835⟩,⟨⟨Z917,(R Z5380 u90 90),Z917,Z917⟩,⟨(R u7 Z1997 7),Z6030,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R (R Z6866 u35 35) u99 99),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,(R Z4306 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4434 u107 107),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u20 Z986 20),(R (R (R Z5417 u63 63) u90 90) u127 127),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨(R u121 Z2119 121),(R (R Z6076 u35 35) u99 99),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z6992 u28 28),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u102 Z291 102),(R Z4945 u90 90),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R u71 Z1172 71),(R (R Z5552 u93 93) u107 107),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2345 u110 110),Z6246,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3445,(R (R (R Z7461 u35 35) u80 80) u99 99),Z3445,Z3445⟩⟩,⟨⟨(R u76 Z574 76),(R (R Z5053 u63 63) u127 127),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R (R Z1547 u90 90) u93 93),(R (R (R Z5679 u63 63) u107 107) u127 127),(R (R Z1547 u90 90) u93 93),(R (R Z1547 u90 90) u93 93)⟩,⟨Z2586,(R Z6412 u28 28),Z2586,Z2586⟩,⟨Z3696,(R Z7738 u28 28),Z3696,Z3696⟩⟩,⟨⟨(R u71 Z746 71),Z5298,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1758,(R (R Z5849 u63 63) u127 127),Z1758,Z1758⟩,⟨Z2837,(R (R Z6652 u35 35) u99 99),Z2837,Z2837⟩,Z3879⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4586 u63 63) u127 127),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1072,(R (R Z5442 u63 63) u127 127),Z1072,Z1072⟩,⟨Z2171,Z6126,Z2171,Z2171⟩,⟨(R u62 Z3181 62),(R (R (R Z7130 u28 28) u35 35) u99 99),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u71 Z327 71),Z4964,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u57 Z1245 57),(R (R (R Z5583 u63 63) u93 93) u127 127),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2412,(R Z6298 u80 80),Z2412,Z2412⟩,⟨Z3515,(R Z7527 u28 28),Z3515,Z3515⟩⟩,⟨⟨Z599,Z5210,Z599,Z599⟩,⟨(R (R Z1602 u93 93) u127 127),(R Z5755 u107 107),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨Z2652,(R (R Z6468 u35 35) u99 99),Z2652,Z2652⟩,⟨Z3741,Z7791,Z3741,Z3741⟩⟩,⟨⟨(R u1 Z825 1),(R (R (R Z5326 u63 63) u90 90) u127 127),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R (R Z1866 u99 99) u104 104),Z5962,(R (R Z1866 u99 99) u104 104),(R (R Z1866 u99 99) u104 104)⟩,⟨(R (R u120 (R (R Z2930 u104 104) u118 118) 120) u128 128),(R (R Z6757 u35 35) u99 99),(R (R u120 (R (R Z2930 u104 104) u118 118) 120) u128 128),(R (R u120 (R (R Z2930 u104 104) u118 118) 120) u128 128)⟩,Z4106⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4687,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1103,(R Z5474 u107 107),Z1103,Z1103⟩,⟨Z2247,Z6168,Z2247,Z2247⟩,⟨Z3327,(R (R (R Z7250 u28 28) u35 35) u99 99),Z3327,Z3327⟩⟩,⟨⟨(R u65 Z415 65),Z4986,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1364 u28 28),(R Z5617 u107 107),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u40 Z2472 40),(R Z6340 u80 80),(R u40 Z2472 40),(R u40 Z2472 40)⟩,⟨Z3568,(R Z7588 u28 28),Z3568,Z3568⟩⟩,⟨⟨Z653,(R (R (R Z5234 u63 63) u93 93) u127 127),Z653,Z653⟩,⟨(R (R Z1657 u80 80) u128 128),(R (R Z5782 u63 63) u127 127),(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨(R u20 Z2681 20),Z6532,(R u20 Z2681 20),(R u20 Z2681 20)⟩,Z3786⟩,⟨⟨(R u20 Z877 20),(R Z5348 u90 90),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨(R u102 Z1957 102),(R (R Z6001 u35 35) u99 99),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u121 Z2954 121),(R (R Z6832 u35 35) u99 99),(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R (R Z4250 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4927,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1135 7),(R Z5509 u93 93),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u76 Z2288 76),(R (R Z6206 u35 35) u99 99),(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨Z3380,(R (R Z7380 u35 35) u99 99),Z3380,Z3380⟩⟩,⟨⟨(R u76 Z470 76),(R Z5024 u107 107),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1390,Z5643,Z1390,Z1390⟩,⟨(R u121 Z2542 121),Z6370,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3613,Z7656,Z3613,Z3613⟩⟩,⟨⟨(R (R Z702 u80 80) u110 110),Z5273,(R (R Z702 u80 80) u110 110),(R (R Z702 u80 80) u110 110)⟩,⟨(R Z1735 u38 38),(R (R (R Z5813 u63 63) u107 107) u127 127),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2725,Z6592,Z2725,Z2725⟩,Z3854⟩,⟨⟨(R u20 Z926 20),(R (R Z5384 u90 90) u107 107),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R (R Z2024 u99 99) u104 104),Z6038,(R (R Z2024 u99 99) u104 104),(R (R Z2024 u99 99) u104 104)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6881,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,(R (R (R Z4311 u63 63) u90 90) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4466 u63 63) u127 127),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R u20 Z996 20) u28 28),(R (R Z5422 u93 93) u107 107),(R (R u20 Z996 20) u28 28),(R (R u20 Z996 20) u28 28)⟩,⟨Z2136,Z6092,Z2136,Z2136⟩,⟨Z3117,Z7031,Z3117,Z3117⟩⟩,⟨⟨(R u7 Z310 7),(R Z4950 u90 90),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u20 Z1187 20),(R Z5559 u93 93),(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨(R u62 Z2354 62),Z6258,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3456,(R Z7483 u80 80),Z3456,Z3456⟩⟩,⟨⟨(R u76 Z581 76),(R Z5195 u90 90),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1556,Z5689,Z1556,Z1556⟩,⟨(R Z2607 u118 118),Z6428,(R Z2607 u118 118),(R Z2607 u118 118)⟩,⟨Z3710,(R Z7746 u28 28),Z3710,Z3710⟩⟩,⟨⟨(R Z754 u80 80),(R (R Z5306 u63 63) u127 127),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨(R u40 Z1830 40),(R (R Z5859 u63 63) u127 127),(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨(R u120 Z2852 120),Z6672,(R u120 Z2852 120),(R u120 Z2852 120)⟩,(R Z3919 u93 93)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z4619 u63 63) u107 107) u127 127),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1076,Z5449,Z1076,Z1076⟩,⟨(R Z2187 u110 110),Z6134,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨(R u126 Z3206 126),(R (R Z7152 u35 35) u99 99),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4969 u93 93),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u121 Z1277 121),Z5591,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2448 u107 107) u127 127),(R Z6308 u80 80),(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,⟨Z3522,(R (R Z7532 u35 35) u99 99),Z3522,Z3522⟩⟩,⟨⟨Z623,Z5216,Z623,Z623⟩,⟨Z1606,(R (R (R Z5760 u63 63) u107 107) u127 127),Z1606,Z1606⟩,⟨(R Z2662 u99 99),Z6484,(R Z2662 u99 99),(R Z2662 u99 99)⟩,⟨Z3758,Z7812,Z3758,Z3758⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z5332 u90 90) u93 93),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1870 u104 104),Z5974,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R u57 Z2941 57),(R (R (R Z6786 u35 35) u80 80) u99 99),(R u57 Z2941 57),(R u57 Z2941 57)⟩,Z4115⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4707 u63 63) u127 127),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1110,Z5482,Z1110,Z1110⟩,⟨Z2254,(R Z6176 u80 80),Z2254,Z2254⟩,⟨Z3339,Z7261,Z3339,Z3339⟩⟩,⟨⟨(R u65 Z424 65),(R Z4993 u107 107),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1370,(R (R (R Z5624 u63 63) u107 107) u127 127),Z1370,Z1370⟩,⟨(R (R (R (R Z2504 u80 80) u104 104) u110 110) u128 128),(R Z6348 u80 80),(R (R (R (R Z2504 u80 80) u104 104) u110 110) u128 128),(R (R (R (R Z2504 u80 80) u104 104) u110 110) u128 128)⟩,⟨Z3574,Z7602,Z3574,Z3574⟩⟩,⟨⟨Z659,Z5241,Z659,Z659⟩,⟨(R u65 Z1692 65),(R Z5789 u107 107),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2694,(R (R (R Z6542 u28 28) u35 35) u99 99),Z2694,Z2694⟩,Z3803⟩,⟨⟨Z882,(R Z5356 u90 90),Z882,Z882⟩,⟨(R (R (R u102 Z1975 102) u110 110) u118 118),Z6008,(R (R (R u102 Z1975 102) u110 110) u118 118),(R (R (R u102 Z1975 102) u110 110) u118 118)⟩,⟨(R u121 Z2958 121),(R (R (R Z6841 u28 28) u35 35) u99 99),(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R Z4262 u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4931,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1143 7),(R Z5515 u93 93),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2300,Z6220,Z2300,Z2300⟩,⟨Z3386,(R (R (R Z7404 u35 35) u80 80) u99 99),Z3386,Z3386⟩⟩,⟨⟨(R u76 Z481 76),Z5030,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u76 Z1426 76),(R Z5663 u107 107),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u121 Z2550 121),Z6380,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3619,(R Z7689 u28 28),Z3619,Z3619⟩⟩,⟨⟨(R u7 Z707 7),(R Z5279 u107 107),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u102 Z1743 102),(R (R Z5822 u63 63) u127 127),(R u102 Z1743 102),(R u102 Z1743 102)⟩,⟨Z2741,(R (R Z6604 u35 35) u99 99),Z2741,Z2741⟩,Z3861⟩,⟨⟨(R Z964 u84 84),(R Z5390 u90 90),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R (R u40 (R (R Z2054 u8 8) u38 38) 40) u56 56),Z6046,(R (R u40 (R (R Z2054 u8 8) u38 38) 40) u56 56),(R (R u40 (R (R Z2054 u8 8) u38 38) 40) u56 56)⟩,⟨(R u57 Z3021 57),Z6918,(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R (R Z4366 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z4393 u93 93),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u20 Z973 20),(R Z5401 u90 90),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R u57 Z2089 57),Z6056,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z3046 121),(R Z6949 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),(R Z4937 u90 90),(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨(R u71 Z1158 71),(R (R (R Z5531 u63 63) u93 93) u127 127),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2318,Z6232,Z2318,Z2318⟩,⟨Z3422,(R (R (R Z7437 u35 35) u80 80) u99 99),Z3422,Z3422⟩⟩,⟨⟨(R Z515 u12 12),Z5040,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1461,Z5670,Z1461,Z1461⟩,⟨Z2570,Z6398,Z2570,Z2570⟩,⟨Z3658,(R (R Z7714 u35 35) u99 99),Z3658,Z3658⟩⟩,⟨⟨(R u7 Z719 7),Z5290,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u102 Z1751 102),(R (R Z5837 u63 63) u127 127),(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R Z2767 u118 118),(R (R Z6638 u35 35) u99 99),(R Z2767 u118 118),(R Z2767 u118 118)⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4509 u63 63) u127 127),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1044,(R Z5429 u93 93),Z1044,Z1044⟩,⟨Z2157,(R Z6110 u80 80),Z2157,Z2157⟩,⟨(R Z3123 u128 128),(R (R Z7072 u28 28) u80 80),(R Z3123 u128 128),(R Z3123 u128 128)⟩⟩,⟨⟨(R u71 Z319 71),Z4956,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u120 Z1223 120),(R Z5567 u93 93),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R Z2370 u38 38),Z6278,(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨Z3472,(R Z7502 u28 28),Z3472,Z3472⟩⟩,⟨⟨(R u76 Z592 76),(R Z5201 u90 90),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R Z1577 u63 63),(R (R Z5697 u63 63) u127 127),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨Z2613,Z6446,Z2613,Z2613⟩,⟨Z3718,(R Z7764 u28 28),Z3718,Z3718⟩⟩,⟨⟨(R Z782 u8 8),(R Z5317 u90 90),(R Z782 u8 8),(R Z782 u8 8)⟩,⟨(R u40 Z1837 40),Z5890,(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨Z2863,Z6698,Z2863,Z2863⟩,(R Z4059 u90 90)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4648 u63 63) u127 127),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1088,Z5465,Z1088,Z1088⟩,⟨(R Z2210 u35 35),Z6146,(R Z2210 u35 35),(R Z2210 u35 35)⟩,⟨Z3320,Z7167,Z3320,Z3320⟩⟩,⟨⟨(R u71 Z366 71),(R Z4977 u93 93),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1341,Z5609,Z1341,Z1341⟩,⟨(R (R Z2453 u107 107) u127 127),(R Z6318 u80 80),(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,⟨Z3531,(R (R Z7550 u35 35) u99 99),Z3531,Z3531⟩⟩,⟨⟨Z638,(R Z5223 u93 93),Z638,Z638⟩,⟨Z1633,Z5770,Z1633,Z1633⟩,⟨Z2668,Z6500,Z2668,Z2668⟩,Z3775⟩,⟨⟨(R u65 Z854 65),(R Z5340 u90 90),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1894 u38 38),Z5984,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u57 Z2947 57),Z6803,(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z4195⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u12 12),(R (R Z4730 u63 63) u127 127),(R (R Z163 u8 8) u12 12),(R (R Z163 u8 8) u12 12)⟩,⟨(R Z1124 u118 118),(R (R Z5493 u63 63) u127 127),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u76 Z2281 76),Z6186,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3355,(R (R (R Z7300 u35 35) u80 80) u99 99),Z3355,Z3355⟩⟩,⟨⟨Z446,Z5014,Z446,Z446⟩,⟨Z1376,Z5632,Z1376,Z1376⟩,⟨(R u57 Z2512 57),Z6358,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3593,Z7627,Z3593,Z3593⟩⟩,⟨⟨(R Z676 u30 30),Z5251,(R Z676 u30 30),(R Z676 u30 30)⟩,⟨(R Z1706 u99 99),(R Z5800 u107 107),(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨(R u120 Z2703 120),(R Z6560 u28 28),(R u120 Z2703 120),(R u120 Z2703 120)⟩,Z3824⟩,⟨⟨(R Z913 u84 84),(R Z5375 u90 90),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u40 (R u7 Z1987 7) 40),Z6024,(R u40 (R u7 Z1987 7) 40),(R u40 (R u7 Z1987 7) 40)⟩,⟨(R u121 Z2963 121),(R (R Z6856 u35 35) u99 99),(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R (R Z4279 u90 90) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4415 u93 93),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u20 Z980 20),(R (R (R Z5407 u63 63) u90 90) u127 127),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z2105,Z6068,Z2105,Z2105⟩,⟨Z3071,Z6978,Z3071,Z3071⟩⟩,⟨⟨(R u102 Z288 102),(R Z4942 u90 90),(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R u71 Z1167 71),(R Z5547 u93 93),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2339,Z6240,Z2339,Z2339⟩,⟨Z3430,(R (R Z7450 u28 28) u80 80),Z3430,Z3430⟩⟩,⟨⟨(R u76 Z522 76),Z5045,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u126 Z1541 126),(R Z5674 u107 107),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2582,Z6406,Z2582,Z2582⟩,⟨Z3689,Z7728,Z3689,Z3689⟩⟩,⟨⟨(R u7 Z725 7),Z5294,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u102 Z1755 102),(R (R Z5842 u63 63) u127 127),(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u62 Z2781 62),(R (R Z6646 u35 35) u99 99),(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z3876⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4562,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1050,(R Z5434 u107 107),Z1050,Z1050⟩,⟨Z2162,Z6118,Z2162,Z2162⟩,⟨(R u62 (R u57 Z3131 57) 62),(R (R Z7088 u35 35) u99 99),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u71 Z324 71),Z4960,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1235,(R Z5575 u93 93),Z1235,Z1235⟩,⟨Z2405,Z6292,Z2405,Z2405⟩,⟨Z3503,Z7518,Z3503,Z3503⟩⟩,⟨⟨(R u76 Z596 76),(R (R (R Z5207 u63 63) u90 90) u127 127),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨Z1585,(R (R Z5707 u63 63) u127 127),Z1585,Z1585⟩,⟨(R Z2638 u35 35),(R Z6456 u28 28),(R Z2638 u35 35),(R Z2638 u35 35)⟩,⟨Z3735,(R (R Z7778 u35 35) u99 99),Z3735,Z3735⟩⟩,⟨⟨(R u1 Z814 1),(R Z5321 u90 90),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1860,Z5956,Z1860,Z1860⟩,⟨(R (R u120 (R Z2926 u118 118) 120) u128 128),(R (R Z6724 u35 35) u99 99),(R (R u120 (R Z2926 u118 118) 120) u128 128),(R (R u120 (R Z2926 u118 118) 120) u128 128)⟩,Z4094⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4670 u63 63) u127 127),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1100 u30 30),Z5469,(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z2243,Z6160,Z2243,Z2243⟩,⟨Z3324,Z7223,Z3324,Z3324⟩⟩,⟨⟨(R u1 Z396 1),Z4983,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1359,Z5613,Z1359,Z1359⟩,⟨(R u40 Z2463 40),(R Z6334 u80 80),(R u40 Z2463 40),(R u40 Z2463 40)⟩,⟨Z3563,(R Z7578 u28 28),Z3563,Z3563⟩⟩,⟨⟨(R Z650 u93 93),(R Z5229 u93 93),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R Z1654 u128 128),Z5775,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u20 Z2675 20),Z6518,(R u20 Z2675 20),(R u20 Z2675 20)⟩,Z3782⟩,⟨⟨(R u20 Z866 20),(R Z5345 u90 90),(R u20 Z866 20),(R u20 Z866 20)⟩,⟨(R u102 Z1903 102),(R Z5992 u28 28),(R u102 Z1903 102),(R u102 Z1903 102)⟩,⟨(R u121 Z2951 121),Z6815,(R u121 Z2951 121),(R u121 Z2951 121)⟩,Z4246⟩⟩,⟨⟨⟨Z194,(R Z4923 u93 93),Z194,Z194⟩,⟨(R Z1128 u118 118),(R (R Z5502 u63 63) u127 127),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z2285,Z6198,Z2285,Z2285⟩,⟨Z3375,(R Z7353 u28 28),Z3375,Z3375⟩⟩,⟨⟨Z460,(R (R Z5020 u63 63) u127 127),Z460,Z460⟩,⟨Z1387,(R (R Z5637 u63 63) u127 127),Z1387,Z1387⟩,⟨(R u121 Z2535 121),(R Z6364 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3609,Z7639,Z3609,Z3609⟩⟩,⟨⟨Z695,Z5269,Z695,Z695⟩,⟨Z1720,(R Z5805 u107 107),Z1720,Z1720⟩,⟨(R Z2716 u84 84),Z6580,(R Z2716 u84 84),(R Z2716 u84 84)⟩,Z3839⟩,⟨⟨(R u20 Z919 20),(R (R (R Z5381 u63 63) u90 90) u127 127),(R u20 Z919 20),(R u20 Z919 20)⟩,⟨(R u71 Z2018 71),Z6032,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R (R Z6867 u35 35) u99 99),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,(R Z4307 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4441,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u20 Z989 20),(R Z5418 u93 93),(R u20 Z989 20),(R u20 Z989 20)⟩,⟨(R u121 Z2126 121),Z6080,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R Z3097 u28 28) u64 64),(R (R (R Z6994 u28 28) u35 35) u99 99),(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R u102 Z292 102),(R Z4946 u90 90),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R u71 Z1174 71),(R (R Z5553 u93 93) u107 107),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2346 u110 110),Z6248,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3447,(R (R (R Z7470 u35 35) u80 80) u99 99),Z3447,Z3447⟩⟩,⟨⟨(R u76 Z575 76),(R (R Z5056 u63 63) u127 127),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1553,Z5680,Z1553,Z1553⟩,⟨Z2589,Z6416,Z2589,Z2589⟩,⟨Z3703,(R Z7739 u28 28),Z3703,Z3703⟩⟩,⟨⟨(R u71 Z748 71),Z5301,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1762,(R (R Z5852 u63 63) u127 127),Z1762,Z1762⟩,⟨(R Z2848 u56 56),Z6660,(R Z2848 u56 56),(R Z2848 u56 56)⟩,Z3881⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4587 u63 63) u127 127),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1073 u93 93),Z5444,(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨Z2177,Z6128,Z2177,Z2177⟩,⟨(R u62 Z3191 62),(R Z7133 u28 28),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4965 u63 63) u127 127),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u57 Z1248 57),(R (R (R Z5586 u63 63) u93 93) u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2425 u63 63),(R Z6300 u80 80),(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3517,(R Z7528 u28 28),Z3517,Z3517⟩⟩,⟨⟨Z609,Z5212,Z609,Z609⟩,⟨(R (R Z1603 u93 93) u127 127),(R Z5756 u107 107),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨Z2657,Z6472,Z2657,Z2657⟩,⟨Z3742,Z7794,Z3742,Z3742⟩⟩,⟨⟨(R u1 Z827 1),(R (R Z5327 u90 90) u93 93),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R (R Z1867 u99 99) u104 104),Z5964,(R (R Z1867 u99 99) u104 104),(R (R Z1867 u99 99) u104 104)⟩,⟨(R u57 Z2938 57),(R (R Z6772 u35 35) u99 99),(R u57 Z2938 57),(R u57 Z2938 57)⟩,Z4107⟩⟩,⟨⟨⟨Z88,(R (R Z4689 u63 63) u127 127),Z88,Z88⟩,⟨Z1104,(R Z5475 u107 107),Z1104,Z1104⟩,⟨Z2248,Z6170,Z2248,Z2248⟩,⟨Z3331,(R Z7253 u28 28),Z3331,Z3331⟩⟩,⟨⟨(R u65 Z418 65),Z4987,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1365 u28 28),(R Z5618 u107 107),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R Z2477 u64 64),(R Z6342 u80 80),(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3569,(R (R (R Z7590 u28 28) u35 35) u99 99),Z3569,Z3569⟩⟩,⟨⟨Z654,Z5237,Z654,Z654⟩,⟨(R (R Z1658 u80 80) u128 128),Z5784,(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨(R u20 Z2682 20),(R Z6534 u28 28),(R u20 Z2682 20),(R u20 Z2682 20)⟩,Z3789⟩,⟨⟨(R u20 Z878 20),(R (R (R Z5351 u63 63) u90 90) u127 127),(R u20 Z878 20),(R u20 Z878 20)⟩,⟨(R (R (R (R u102 Z1971 102) u104 104) u110 110) u118 118),(R (R Z6002 u35 35) u99 99),(R (R (R (R u102 Z1971 102) u104 104) u110 110) u118 118),(R (R (R (R u102 Z1971 102) u104 104) u110 110) u118 118)⟩,⟨(R u121 Z2955 121),Z6835,(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R (R Z4251 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4928 u107 107),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1137 7),(R Z5511 u93 93),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2289 u107 107),(R (R Z6208 u35 35) u99 99),(R Z2289 u107 107),(R Z2289 u107 107)⟩,⟨Z3382,Z7392,Z3382,Z3382⟩⟩,⟨⟨Z473,(R Z5027 u107 107),Z473,Z473⟩,⟨Z1391,(R (R Z5646 u63 63) u127 127),Z1391,Z1391⟩,⟨(R u121 Z2544 121),(R (R Z6374 u35 35) u99 99),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3614,(R (R Z7669 u35 35) u99 99),Z3614,Z3614⟩⟩,⟨⟨(R Z703 u110 110),Z5275,(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R u102 Z1739 102),(R (R (R Z5816 u63 63) u107 107) u127 127),(R u102 Z1739 102),(R u102 Z1739 102)⟩,⟨Z2732,Z6596,Z2732,Z2732⟩,Z3858⟩,⟨⟨Z943,(R (R Z5385 u90 90) u107 107),Z943,Z943⟩,⟨(R u40 Z2035 40),Z6040,(R u40 Z2035 40),(R u40 Z2035 40)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6891 u28 28),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,(R (R (R Z4312 u63 63) u90 90) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4467 u63 63) u127 127),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1023,(R Z5423 u93 93),Z1023,Z1023⟩,⟨Z2141,Z6096,Z2141,Z2141⟩,⟨(R Z3118 u128 128),Z7032,(R Z3118 u128 128),(R Z3118 u128 128)⟩⟩,⟨⟨(R u7 Z314 7),(R (R (R Z4951 u63 63) u90 90) u127 127),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u20 Z1193 20),(R Z5560 u93 93),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R u62 Z2358 62),Z6260,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3458,(R Z7491 u28 28),Z3458,Z3458⟩⟩,⟨⟨(R u76 Z582 76),(R Z5196 u90 90),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨Z1558,Z5691,Z1558,Z1558⟩,⟨(R Z2608 u118 118),Z6434,(R Z2608 u118 118),(R Z2608 u118 118)⟩,⟨Z3712,(R (R (R Z7748 u28 28) u35 35) u99 99),Z3712,Z3712⟩⟩,⟨⟨Z761,(R (R Z5309 u63 63) u127 127),Z761,Z761⟩,⟨(R u40 Z1831 40),(R (R Z5862 u63 63) u127 127),(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨(R u120 Z2854 120),Z6690,(R u120 Z2854 120),(R u120 Z2854 120)⟩,(R Z3939 u107 107)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z4620 u63 63) u107 107) u127 127),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1077,Z5450,Z1077,Z1077⟩,⟨(R Z2188 u110 110),Z6136,(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨(R (R u126 (R (R Z3210 u110 110) u118 118) 126) u128 128),(R (R Z7154 u35 35) u99 99),(R (R u126 (R (R Z3210 u110 110) u118 118) 126) u128 128),(R (R u126 (R (R Z3210 u110 110) u118 118) 126) u128 128)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4971 u93 93),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R Z1310 u28 28) u30 30),Z5592,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R Z2449 u107 107),(R (R Z6310 u28 28) u80 80),(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3524,Z7535,Z3524,Z3524⟩⟩,⟨⟨Z625,Z5217,Z625,Z625⟩,⟨Z1614,Z5761,Z1614,Z1614⟩,⟨(R Z2663 u99 99),Z6488,(R Z2663 u99 99),(R Z2663 u99 99)⟩,⟨Z3759,(R (R Z7827 u35 35) u99 99),Z3759,Z3759⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z5333 u90 90) u93 93),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1871,Z5976,Z1871,Z1871⟩,⟨(R u57 Z2942 57),(R Z6791 u80 80),(R u57 Z2942 57),(R u57 Z2942 57)⟩,(R (R Z4118 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4715,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1113,(R (R Z5487 u63 63) u127 127),Z1113,Z1113⟩,⟨Z2256,Z6178,Z2256,Z2256⟩,⟨Z3341,Z7262,Z3341,Z3341⟩⟩,⟨⟨(R u65 Z428 65),Z4995,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1372,Z5625,Z1372,Z1372⟩,⟨(R (R (R Z2505 u80 80) u104 104) u128 128),Z6350,(R (R (R Z2505 u80 80) u104 104) u128 128),(R (R (R Z2505 u80 80) u104 104) u128 128)⟩,⟨Z3575,(R (R Z7605 u35 35) u99 99),Z3575,Z3575⟩⟩,⟨⟨Z663,Z5242,Z663,Z663⟩,⟨(R u65 Z1694 65),(R Z5794 u107 107),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2695,(R (R (R Z6544 u28 28) u35 35) u99 99),Z2695,Z2695⟩,Z3806⟩,⟨⟨Z897,(R Z5358 u90 90),Z897,Z897⟩,⟨(R (R (R (R u102 Z1976 102) u104 104) u110 110) u118 118),Z6014,(R (R (R (R u102 Z1976 102) u104 104) u110 110) u118 118),(R (R (R (R u102 Z1976 102) u104 104) u110 110) u118 118)⟩,⟨(R u121 Z2959 121),(R Z6844 u28 28),(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R Z4263 u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4932,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1145 7),(R Z5516 u93 93),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2302,Z6224,Z2302,Z2302⟩,⟨Z3388,(R Z7407 u80 80),Z3388,Z3388⟩⟩,⟨⟨Z484,Z5034,Z484,Z484⟩,⟨Z1427,Z5664,Z1427,Z1427⟩,⟨(R u121 Z2551 121),Z6386,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3620,(R (R (R Z7690 u28 28) u35 35) u99 99),Z3620,Z3620⟩⟩,⟨⟨(R u7 Z710 7),(R Z5280 u107 107),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u102 Z1744 102),Z5824,(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨Z2743,Z6614,Z2743,Z2743⟩,Z3862⟩,⟨⟨(R Z966 u84 84),(R Z5392 u90 90),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R (R u40 (R Z2055 u8 8) 40) u56 56),Z6048,(R (R u40 (R Z2055 u8 8) 40) u56 56),(R (R u40 (R Z2055 u8 8) 40) u56 56)⟩,⟨(R u57 Z3022 57),(R Z6922 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R (R Z4367 u63 63) u127 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32445 ok32445)
