import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def s38238 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 109962705862663) (lf 57349) (lf 57349)) (node (lf 15100813469) (lf 9150620974244193681436) (lf 15100813469) (lf 15100813469)) (node (lf 8412670172895966150788) (lf 1026943873228505152) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 60480320979018) (lf 16845946950) (lf 60480320979018) (lf 60480320979018))) (node (node (lf 13490069641) (lf 1116992772475125814) (lf 13490069641) (lf 13490069641)) (node (lf 11812520100) (lf 1116991671687921716) (lf 11812520100) (lf 11812520100)) (node (lf 1695823) (lf 9150611993433217990732) (lf 1695823) (lf 1695823)) (node (lf 1859795) (lf 7453376393276635529224) (lf 1859795) (lf 1859795))) (node (node (lf 1220629) (lf 1080976068271767563) (lf 1220629) (lf 1220629)) (node (lf 12953460881) (lf 7822284278442500816950) (lf 12953460881) (lf 12953460881)) (node (lf 189124053770326) (lf 9150666049822886068324) (lf 189124053770326) (lf 189124053770326)) (node (lf 3260675) (lf 7305676349792728727578) (lf 3260675) (lf 3260675))) (node (node (lf 120407194820755) (lf 131950724382826) (lf 120407194820755) (lf 120407194820755)) (node (lf 532527) (lf 1080969471201902650) (lf 532527) (lf 532527)) (node (lf 9445746397716005191840) (lf 1130534358420930582) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3195205) (lf 8781650071668893925418) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1204357) (lf 1080958477897957420) (lf 1204357) (lf 1204357)) (node (lf 11476967587) (lf 918828887084318764) (lf 11476967587) (lf 11476967587)) (node (lf 119310502125765) (lf 1117004871196672076) (lf 119310502125765) (lf 119310502125765)) (node (lf 7584211047) (lf 1103503967784779846) (lf 7584211047) (lf 7584211047))) (node (node (lf 9887797121270128132100) (lf 9329000506) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 94569476931722) (lf 1080973873812209716) (lf 94569476931722) (lf 94569476931722)) (node (lf 16040845519) (lf 1117015867118256212) (lf 16040845519) (lf 16040845519)) (node (lf 7986798647) (lf 7231862344203410636812) (lf 7986798647) (lf 7986798647))) (node (node (lf 10537312389) (lf 1117009264881107028) (lf 10537312389) (lf 10537312389)) (node (lf 12148170899) (lf 109963377459254) (lf 12148170899) (lf 12148170899)) (node (lf 50033349713947) (lf 1130514566271811592) (lf 50033349713947) (lf 50033349713947)) (node (lf 3162383) (lf 130852622024736) (lf 3162383) (lf 3162383))) (node (node (lf 88521223397525) (lf 7084369465202851627036) (lf 88521223397525) (lf 88521223397525)) (node (lf 1153027620096835744) (lf 1117009263874179130) (lf 1153027620096835744) (lf 1153027620096835744)) (node (lf 57731139264549) (lf 1130496975696117792) (lf 57731139264549) (lf 57731139264549)) (node (lf 3244369) (lf 852048) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1409359877) (lf 1035926877187244043) (lf 1409359877) (lf 1409359877)) (node (lf 11611185315) (lf 918828887755554860) (lf 11611185315) (lf 11611185315)) (node (lf 58829979607107) (lf 123159933681754) (lf 58829979607107) (lf 58829979607107)) (node (lf 62129856913489) (lf 1103512765488545886) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1695889) (lf 1026926277485690944) (lf 1695889) (lf 1695889)) (node (lf 130304007577741) (lf 98963160743988) (lf 130304007577741) (lf 130304007577741)) (node (lf 14295916739) (lf 1035953265466703958) (lf 14295916739) (lf 14295916739)) (node (lf 2056411) (lf 909804097522712588) (lf 2056411) (lf 2056411))) (node (node (lf 12282159251) (lf 1035947770391609434) (lf 12282159251) (lf 12282159251)) (node (lf 1098981675319459988) (lf 981884780365398070) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 15101305051) (lf 1130512367516958732) (lf 15101305051) (lf 15101305051)) (node (lf 3326231) (lf 8781442903887011250214) (lf 3326231) (lf 3326231))) (node (node (lf 1302559) (lf 1116978477548388380) (lf 1302559) (lf 1302559)) (node (lf 8338874188302428700867) (lf 1080989262411497530) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 61029942616103) (lf 1130525563267301412) (lf 61029942616103) (lf 61029942616103)) (lf 3309929))) (node (node (node (lf 13221666949) (lf 109963377033227) (lf 13221666949) (lf 13221666949)) (node (lf 1368103) (lf 9150620983040286703660) (lf 1368103) (lf 1368103)) (node (lf 44535388921869) (lf 1117019164847833190) (lf 44535388921869) (lf 44535388921869)) (node (lf 974899) (lf 6272613635771236352008) (lf 974899) (lf 974899))) (node (node (lf 1812111379) (lf 125357748158475) (lf 1812111379) (lf 1812111379)) (node (lf 385063) (lf 1116991671688314932) (lf 385063) (lf 385063)) (node (lf 9003002018649834406084) (lf 8855473103149164445786) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 974959) (lf 91269531746326) (lf 974959) (lf 974959))) (node (node (lf 118757994446996) (lf 1035953267949748324) (lf 118757994446996) (lf 118757994446996)) (node (lf 3959840795) (lf 8855464076158700388406) (lf 3959840795) (lf 3959840795)) (node (lf 123710025195679) (lf 137998642053140) (lf 123710025195679) (lf 123710025195679)) (node (lf 3211559) (lf 7305703380186586021930) (lf 3211559) (lf 3211559))) (node (node (lf 14966579351) (lf 8855392004271011168284) (lf 14966579351) (lf 14966579351)) (node (lf 125907840311491) (lf 1008918479602548800) (lf 125907840311491) (lf 125907840311491)) (node (lf 1071983720075411622) (lf 1130512369530224682) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 954848892238331932)))) (node (node (node (node (lf 548869) (lf 954857684640038923) (lf 548869) (lf 548869)) (node (lf 15100813457) (lf 6715425585324827770924) (lf 15100813457) (lf 15100813457)) (node (lf 12027736546106338197510) (lf 8855464081656258527296) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16175177957) (lf 16443490398) (lf 16175177957) (lf 16175177957))) (node (node (lf 221195) (lf 13422911546) (lf 221195) (lf 221195)) (node (lf 11812503688) (lf 8043645206227906461748) (lf 11812503688) (lf 11812503688)) (node (lf 7449747535) (lf 1117004865827848268) (lf 7449747535) (lf 7449747535)) (node (lf 2040053) (lf 6272559594774731063308) (lf 2040053) (lf 2040053))) (node (node (lf 29139004465157) (lf 123159530078215) (lf 29139004465157) (lf 29139004465157)) (node (lf 1080969475564863632) (lf 8412580088802280210486) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 15101272277) (lf 1130480481410842632) (lf 15101272277) (lf 15101272277)) (node (lf 3178761) (lf 8781442897289941483546) (lf 3178761) (lf 3178761))) (node (node (lf 981870491076804746) (lf 1117024657037197323) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 483375) (lf 119860189937722) (lf 483375) (lf 483375)) (node (lf 1859683) (lf 1130496975293464602) (lf 1859683) (lf 1859683)) (node (lf 3162439) (lf 8781541988576371720240) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1204359) (lf 98965375107124) (lf 1204359) (lf 1204359)) (node (lf 12013854883) (lf 900825490133614636) (lf 12013854883) (lf 12013854883)) (node (lf 118760746303684) (lf 1026937276695609428) (lf 118760746303684) (lf 118760746303684)) (node (lf 7449960551) (lf 1130534361642156102) (lf 7449960551) (lf 7449960551))) (node (node (lf 6346382602072256233604) (lf 136347495383051) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 26941055131661) (lf 1008918478797242420) (lf 26941055131661) (lf 26941055131661)) (node (lf 184723389923404) (lf 1035944469642133588) (lf 184723389923404) (lf 184723389923404)) (node (lf 16577781943) (lf 8781397853597086302220) (lf 16577781943) (lf 16577781943))) (node (node (lf 14295408773) (lf 15033524310) (lf 14295408773) (lf 14295408773)) (node (lf 1482805) (lf 918834385313693750) (lf 1482805) (lf 1482805)) (node (lf 50033282596890) (lf 1103512759717183496) (lf 50033282596890) (lf 50033282596890)) (node (lf 3293455) (lf 7305676355290286866468) (lf 3293455) (lf 3293455))) (node (node (lf 103914386186389) (lf 819740899860201500) (lf 103914386186389) (lf 103914386186389)) (node (lf 5570601027) (lf 131948912230458) (lf 5570601027) (lf 5570601027)) (node (lf 57181383442468) (lf 1130514567882424352) (lf 57181383442468) (lf 57181383442468)) (node (lf 3211609) (lf 14899019870) (lf 3211609) (lf 3211609)))) (node (node (node (lf 2483134469) (lf 98965375500340) (lf 2483134469) (lf 2483134469)) (node (lf 125905692565667) (lf 8855355984270085161004) (lf 125905692565667) (lf 125905692565667)) (node (lf 99740291233317385788735498) (lf 1117012567778066522) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 62129789796432) (lf 5682227753418909384712) (lf 62129789796432) (lf 62129789796432))) (node (node (lf 1695879) (lf 105560230330379) (lf 1695879) (lf 1695879)) (node (lf 8707709976289488486564) (lf 1026943872423198772) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 981901281160872082) (lf 1117019159478976598) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 2056381) (lf 8781343814799604269076) (lf 2056381) (lf 2056381))) (node (node (lf 10805764245) (lf 1117012563684425818) (lf 10805764245) (lf 10805764245)) (node (lf 3691307031) (lf 1080963973643943990) (lf 3691307031) (lf 3691307031)) (node (lf 15101305045) (lf 1103512759985618956) (lf 15101305045) (lf 15101305045)) (node (lf 3277083) (lf 11140726822) (lf 3277083) (lf 3277083))) (node (node (lf 6375612447) (lf 9150449837458353291292) (lf 6375612447) (lf 6375612447)) (node (lf 55531042021443) (lf 1117019159478976570) (lf 55531042021443) (lf 55531042021443)) (node (lf 65428391780391) (lf 16443031590) (lf 65428391780391) (lf 65428391780391)) (lf 3187075))) (node (node (node (lf 319495) (lf 954863182198259723) (lf 319495) (lf 319495)) (node (lf 10847144912193109417990) (lf 7527091336166825705524) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 42336164282380) (lf 1008922878454431820) (lf 42336164282380) (lf 42336164282380)) (node (lf 64877763379250) (lf 7453232278088559411208) (lf 64877763379250) (lf 64877763379250))) (node (node (lf 3422773267) (lf 13422911594) (lf 3422773267) (lf 3422773267)) (node (lf 35737416622125) (lf 918834384642457654) (lf 35737416622125) (lf 35737416622125)) (node (lf 9003002018649834291348) (lf 1035953273654001764) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 17249018097) (lf 10067181590) (lf 17249018097) (lf 17249018097))) (node (node (lf 1269787) (lf 1080989264223535204) (lf 1269787) (lf 1269787)) (node (lf 12953559213) (lf 9150620988537844842550) (lf 12953559213) (lf 12953559213)) (node (lf 1008928926708908190) (lf 1130491477466808342) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3162411) (lf 118758665027626) (lf 3162411) (lf 3162411))) (node (node (lf 158331889238044) (lf 1080949679992782876) (lf 158331889238044) (lf 158331889238044)) (node (lf 112713432342661) (lf 8486457142587358347328) (lf 112713432342661) (lf 112713432342661)) (node (lf 62129454243941) (lf 138000118644778) (lf 62129454243941) (lf 62129454243941)) (lf 123155772432412)))) (node (node (node (node (lf 286731) (lf 981879286095626284) (lf 286731) (lf 286731)) (node (lf 1335331) (lf 9150395803058917769260) (lf 1335331) (lf 1335331)) (node (lf 127007083520195) (lf 9150620994035402981440) (lf 127007083520195) (lf 127007083520195)) (node (lf 15906676909) (lf 16443621486) (lf 15906676909) (lf 15906676909))) (node (node (lf 1269899) (lf 9328836666) (lf 1269899) (lf 1269899)) (node (lf 58826892337187) (lf 8855301945472603127860) (lf 58826892337187) (lf 58826892337187)) (node (lf 6375989319) (lf 1117009263874195540) (lf 6375989319) (lf 6375989319)) (node (lf 2023543) (lf 5682272791614206427148) (lf 2023543) (lf 2023543))) (node (node (lf 10182836931262867980292) (lf 1026937272601968724) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 3557187619) (lf 9150449851752004452406) (lf 3557187619) (lf 3557187619)) (node (lf 15101272265) (lf 1130491476527284232) (lf 15101272265) (lf 15101272265)) (node (lf 3293449) (lf 8781541976481743814682) (lf 3293449) (lf 3293449))) (node (node (lf 18143888236557) (lf 7822194192156302082076) (lf 18143888236557) (lf 18143888236557)) (node (lf 1581121) (lf 13422641210) (lf 1581121) (lf 1581121)) (node (lf 7181492323) (lf 1130512368456482842) (lf 7181492323) (lf 7181492323)) (node (lf 3293511) (lf 130855037943876) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1335435) (lf 918833289358835764) (lf 1335435) (lf 1335435)) (node (lf 1351717) (lf 9150449846254446313516) (lf 1351717) (lf 1351717)) (node (lf 118760746303624) (lf 1117009269243183188) (lf 118760746303624) (lf 118760746303624)) (node (lf 132507192058063) (lf 138002266128458) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 7527046286980775231620) (lf 109964048818240) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 26391299309580) (lf 8412670159695316156468) (lf 26391299309580) (lf 26391299309580)) (node (lf 184725470322764) (lf 1117009263874359380) (lf 184725470322764) (lf 184725470322764)) (node (lf 66528373178456) (lf 8781415867995595816972) (lf 66528373178456) (lf 66528373178456))) (node (node (lf 117110136283269) (lf 131948912230411) (lf 117110136283269) (lf 117110136283269)) (node (lf 29140413874196) (lf 918834386655871030) (lf 29140413874196) (lf 29140413874196)) (node (lf 122610245066907) (lf 1130488178260787212) (lf 122610245066907) (lf 122610245066907)) (node (lf 3227925) (lf 11006705700) (lf 3227925) (lf 3227925))) (node (node (lf 103914654638221) (lf 819740901202378780) (lf 103914654638221) (lf 103914654638221)) (node (lf 13624713411) (lf 119853881704506) (lf 13624713411) (lf 13624713411)) (node (lf 130307497435301) (lf 1130494776941264932) (lf 130307497435301) (lf 130307497435301)) (node (lf 3162463) (lf 8781560015069509140550) (lf 3162463) (lf 3162463)))) (node (node (node (lf 4630814725) (lf 1116991672695062580) (lf 4630814725) (lf 4630814725)) (node (lf 15369347237) (lf 8486457131592242069548) (lf 15369347237) (lf 15369347237)) (node (lf 120410416439491) (lf 131956429357168) (lf 120410416439491) (lf 120410416439491)) (node (lf 140753663541484) (lf 8781280757807751200776) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 10805715085) (lf 112163608944716) (lf 10805715085) (lf 10805715085)) (node (lf 8707709976289488437388) (lf 1117015864970772532) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 48384216547396) (lf 1026943874973335642) (lf 48384216547396) (lf 48384216547396)) (node (lf 2105533) (lf 8781370836397368541204) (lf 2105533) (lf 2105533))) (node (node (lf 14563942551) (lf 126458870685798) (lf 14563942551) (lf 14563942551)) (node (lf 135801968320663) (lf 9150566945342316298294) (lf 135801968320663) (lf 135801968320663)) (node (lf 14832803997) (lf 1130491477332590612) (lf 14832803997) (lf 14832803997)) (node (lf 3211553) (lf 130853024677926) (lf 3211553) (lf 3211553))) (node (node (lf 253975) (lf 1026930676673052700) (lf 253975) (lf 253975)) (node (lf 55531042021381) (lf 954873085050912832) (lf 55531042021381) (lf 55531042021381)) (node (lf 4353927053985891008550) (lf 1130514568285077542) (lf 4353927053985891008550) (lf 4353927053985891008550)) (lf 100064886702087))) (node (node (node (lf 1368199) (lf 123157517230134) (lf 1368199) (lf 1368199)) (node (lf 15503646887) (lf 8412535051706494795828) (lf 15503646887) (lf 15503646887)) (node (lf 121509793800333) (lf 1080976068271849548) (lf 121509793800333) (lf 121509793800333)) (node (lf 2007251) (lf 7305676339897124077576) (lf 2007251) (lf 2007251))) (node (node (lf 12013707411) (lf 954875280517398604) (lf 12013707411) (lf 12013707411)) (node (lf 1369155862660497452) (lf 123157516599350) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 48934106488855) (lf 126458870448230) (lf 48934106488855) (lf 48934106488855)) (node (lf 17248952513) (lf 7453205266386399789082) (lf 17248952513) (lf 17248952513))) (node (node (lf 50031738707987) (lf 126450951569419) (lf 50031738707987) (lf 50031738707987)) (node (lf 12684992669) (lf 109964048203834) (lf 12684992669) (lf 12684992669)) (node (lf 123710025212065) (lf 1130500273559961622) (lf 123710025212065) (lf 123710025212065)) (node (lf 3178801) (lf 7453367404769078444074) (lf 3178801) (lf 3178801))) (node (node (lf 10805829789) (lf 1026943870812586012) (lf 10805829789) (lf 10805829789)) (node (lf 125908377247941) (lf 123158187917376) (lf 125908377247941) (lf 125908377247941)) (node (lf 1621357445551800420) (lf 1130512369932877872) (lf 1621357445551800420) (lf 1621357445551800420)) (lf 85769020735499)))) (node (node (node (node (lf 548899) (lf 1035922481624170540) (lf 548899) (lf 548899)) (node (lf 3422871587) (lf 7822239236948668891180) (lf 3422871587) (lf 3422871587)) (node (lf 8486430125394151096454) (lf 954875284611039308) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 62129856929895) (lf 1130525565414785092) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 24740957888517) (lf 125353654517818) (lf 24740957888517) (lf 24740957888517)) (node (lf 90068884532267570048622602) (lf 123158725558324) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 14966972619) (lf 1026943874570682452) (lf 14966972619) (lf 14966972619)) (node (lf 8121147447) (lf 8781343810401557757964) (lf 8121147447) (lf 8121147447))) (node (node (lf 14295408787) (lf 116557561544788) (lf 14295408787) (lf 14295408787)) (node (lf 3959840787) (lf 981894682144096310) (lf 3959840787) (lf 3959840787)) (node (lf 1794139) (lf 1130500272620437512) (lf 1794139) (lf 1794139)) (node (lf 3244301) (lf 1071941381092343834) (lf 3244301) (lf 3244301))) (node (node (lf 17594132414484) (lf 810733698726395932) (lf 17594132414484) (lf 17594132414484)) (node (lf 140750441906352) (lf 1035940071326974010) (lf 140750441906352) (lf 140750441906352)) (node (lf 15504007363) (lf 137999044902938) (lf 15504007363) (lf 15504007363)) (node (lf 3244363) (lf 118760812511306) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1597603) (lf 123157383012404) (lf 1597603) (lf 1597603)) (node (lf 55528894341157) (lf 123158725492780) (lf 55528894341157) (lf 55528894341157)) (node (lf 50032947060803) (lf 126457259802710) (lf 50032947060803) (lf 50032947060803)) (node (lf 16108085454) (lf 134706147213392) (lf 16108085454) (lf 16108085454))) (node (node (lf 9961593105864873558022) (lf 981890281211904064) (lf 9961593105864873558022) (lf 9961593105864873558022)) (node (lf 97318390292621) (lf 9150539922645040398388) (lf 97318390292621) (lf 97318390292621)) (node (lf 5704933443) (lf 125359358771286) (lf 5704933443) (lf 5704933443)) (node (lf 1153058410315284696) (lf 122055186694156) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 10256777031044682629126) (lf 123159932780555) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1098981675319574692) (lf 8486457137089800208438) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 9224371956933029675162) (lf 1130496974353940492) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3211543) (lf 7305676356389798494246) (lf 3211543) (lf 3211543))) (node (node (lf 8117414157133615939732) (lf 918820090991296540) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 14161600707) (lf 126458870415418) (lf 14161600707) (lf 14161600707)) (node (lf 9003074083391570215076) (lf 1130512369127571492) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3342687) (lf 1071978764487688286) (lf 3342687) (lf 3342687)))) (node (node (node (lf 10000375941) (lf 864791188308672523) (lf 10000375941) (lf 10000375941)) (node (lf 125906229502117) (lf 9150566939844758159404) (lf 125906229502117) (lf 125906229502117)) (node (lf 981896882577490058) (lf 1080989268317175908) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 140753663541424) (lf 6272586614173472079880) (lf 140753663541424) (lf 140753663541424))) (node (node (lf 11879587985) (lf 119860190339162) (lf 11879587985) (lf 11879587985)) (node (lf 7449485359) (lf 9150611980239078457396) (lf 7449485359) (lf 7449485359)) (node (lf 119311307530437) (lf 1117015867520909402) (lf 119311307530437) (lf 119311307530437)) (node (lf 1941725) (lf 8781442893991406600212) (lf 1941725) (lf 1941725))) (node (node (lf 14563844233) (lf 15033524330) (lf 14563844233) (lf 14563844233)) (node (lf 1107986125593821334) (lf 1080987068085960758) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 6376087631) (lf 1130500273425743892) (lf 6376087631) (lf 6376087631)) (node (lf 3178789) (lf 8781559997477323096102) (lf 3178789) (lf 3178789))) (node (node (lf 10805829783) (lf 1117002669220626460) (lf 10805829783) (lf 10805829783)) (node (lf 112713432342723) (lf 1035937878343729216) (lf 112713432342723) (lf 112713432342723)) (node (lf 131407143297191) (lf 137999850209318) (lf 131407143297191) (lf 131407143297191)) (lf 85771235573788))) (node (node (node (lf 145136138895364) (lf 1026920779927552054) (lf 145136138895364) (lf 145136138895364)) (node (lf 11208532105) (lf 109963242848308) (lf 11208532105) (lf 11208532105)) (node (lf 1062962225558880396) (lf 1026943874033811532) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 2023635) (lf 108860778528776) (lf 2023635) (lf 2023635))) (node (node (lf 14161207443) (lf 1026932871938015243) (lf 14161207443) (lf 14161207443)) (node (lf 11879686289) (lf 1080963973643714614) (lf 11879686289) (lf 11879686289)) (node (lf 4353827965996922093590) (lf 1117024664016584816) (lf 4353827965996922093590) (lf 4353827965996922093590)) (node (lf 3187075) (lf 7305658335394219212826) (lf 3187075) (lf 3187075))) (node (node (lf 85232590957989897410068490) (lf 1117019160485757030) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 532539) (lf 123158187737146) (lf 532539) (lf 532539)) (node (lf 123709890961569) (lf 1130514567211335702) (lf 123709890961569) (lf 123709890961569)) (node (lf 3277107) (lf 909820590197129258) (lf 3277107) (lf 3277107))) (node (node (lf 15100813471) (lf 8486529180390187106332) (lf 15100813471) (lf 15100813471)) (node (lf 8412670172896167502018) (lf 1008926176184057920) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 61030076801099) (lf 138000521297968) (lf 61030076801099) (lf 61030076801099)) (lf 810742500255236140))))) (node (node (node (node (node (lf 90117) (lf 109962706640940) (lf 90117) (lf 90117)) (node (lf 123705863938193) (lf 1080949679992946716) (lf 123705863938193) (lf 123705863938193)) (node (lf 8412670172896167501956) (lf 1035951072483262528) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 60480320978986) (lf 16845979722) (lf 60480320978986) (lf 60480320978986))) (node (node (lf 1646729) (lf 105557411708939) (lf 1646729) (lf 1646729)) (node (lf 96768164659336) (lf 900825490670485556) (lf 96768164659336) (lf 96768164659336)) (node (lf 5436465227) (lf 1035940071595622476) (lf 5436465227) (lf 5436465227)) (node (lf 1859763) (lf 8781541966586139164680) (lf 1859763) (lf 1859763))) (node (node (lf 29139004465171) (lf 1080976070084001868) (lf 29139004465171) (lf 29139004465171)) (node (lf 16174817457) (lf 864791189785149494) (lf 16174817457) (lf 16174817457)) (node (lf 189124053770324) (lf 1117019159479009382) (lf 189124053770324) (lf 189124053770324)) (node (lf 3293443) (lf 7453250302382673575962) (lf 3293443) (lf 3293443))) (node (node (lf 711654513434574986) (lf 136347495776267) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 532511) (lf 1116998268757737530) (lf 532511) (lf 532511)) (node (lf 1153045214564941984) (lf 1130491477735243802) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3227973) (lf 1071950177185366058) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1335429) (lf 1116987274916986924) (lf 1335429) (lf 1335429)) (node (lf 12013838499) (lf 954857684640153644) (lf 12013838499) (lf 12013838499)) (node (lf 110514274869385) (lf 116561655021652) (lf 110514274869385) (lf 110514274869385)) (node (lf 62129856897071) (lf 1130525565549002822) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 9887797121271134789642) (lf 131950724382778) (lf 9887797121271134789642) (lf 9887797121271134789642)) (node (lf 11476942986) (lf 1117002670831239220) (lf 11476942986) (lf 11476942986)) (node (lf 1071978770998051014) (lf 8486529211176512684116) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 7986667575) (lf 7453223273088327909388) (lf 7986667575) (lf 7986667575))) (node (node (lf 12147990677) (lf 1117009265149542484) (lf 12147990677) (lf 12147990677)) (node (lf 12282388643) (lf 1080973873946427446) (lf 12282388643) (lf 12282388643)) (node (lf 51683154083914) (lf 137997836746760) (lf 51683154083914) (lf 51683154083914)) (node (lf 3211535) (lf 8191327234213792120864) (lf 3211535) (lf 3211535))) (node (node (lf 88521223397517) (lf 900819991501651996) (lf 88521223397517) (lf 88521223397517)) (node (lf 1597507) (lf 119852807929914) (lf 1597507) (lf 1597507)) (node (lf 55531981545509) (lf 1130500274231050272) (lf 55531981545509) (lf 55531981545509)) (node (lf 3260753) (lf 122060286967896) (lf 3260753) (lf 3260753)))) (node (node (node (lf 2483101701) (lf 1035926879670681652) (lf 2483101701) (lf 2483101701)) (node (lf 12148056227) (lf 1008918478260371500) (lf 12148056227) (lf 12148056227)) (node (lf 99739700883462732043010058) (lf 1026940575230492762) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 62129856913457) (lf 1130534363252768862) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1302667) (lf 1035933474257109003) (lf 1302667) (lf 1302667)) (node (lf 103915460010125) (lf 1080962874132316212) (lf 103915460010125) (lf 103915460010125)) (node (lf 14295916691) (lf 1080989262411497558) (lf 14295916691) (lf 14295916691)) (node (lf 2105595) (lf 6272586620770541846548) (lf 2105595) (lf 2105595))) (node (node (lf 12282224791) (lf 119853881704459) (lf 12282224791) (lf 12282224791)) (node (lf 1499191) (lf 123157516828726) (lf 1499191) (lf 1499191)) (node (lf 14832853205) (lf 1130514566540247052) (lf 14832853205) (lf 14832853205)) (node (lf 3162395) (lf 107763280150566) (lf 3162395) (lf 3162395))) (node (node (lf 2214846491) (lf 900825489059872796) (lf 2214846491) (lf 2214846491)) (node (lf 1613893) (lf 1117018059967332410) (lf 1613893) (lf 1613893)) (node (lf 57731273252903) (lf 1130534359360454692) (lf 57731273252903) (lf 57731273252903)) (lf 3342697))) (node (node (node (lf 13221798021) (lf 109963377729590) (lf 13221798021) (lf 13221798021)) (node (lf 10846928735012479320070) (lf 1116987273641803820) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 42336231399437) (lf 131954818023530) (lf 42336231399437) (lf 42336231399437)) (node (lf 811091) (lf 6272640657369000624136) (lf 811091) (lf 811091))) (node (node (lf 3422724115) (lf 125357748478052) (lf 3422724115) (lf 3422724115)) (node (lf 7449468967) (lf 9150666023434607001652) (lf 7449468967) (lf 7449468967)) (node (lf 9003002018649834406036) (lf 1080983764853407834) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 974943) (lf 6494019608349008805910) (lf 974943) (lf 974943))) (node (node (lf 118757323341960) (lf 125351439925259) (lf 118757323341960) (lf 118757323341960)) (node (lf 3959775259) (lf 9150611981338590085174) (lf 3959775259) (lf 3959775259)) (node (lf 123160269373646) (lf 1130525562193559572) (lf 123160269373646) (lf 123160269373646)) (node (lf 3227943) (lf 7453277332776530870314) (lf 3227943) (lf 3227943))) (node (node (lf 999887088878043286) (lf 9150539909450900865052) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 125908377182403) (lf 9150503900445091135552) (lf 125908377182403) (lf 125908377182403)) (node (lf 1108012517094375590) (lf 1130514568553513002) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 85771235803164)))) (node (node (node (node (lf 155655) (lf 954857688331354156) (lf 155655) (lf 155655)) (node (lf 15101075617) (lf 7084360466799689891884) (lf 15101075617) (lf 15101075617)) (node (lf 12027736550504854511622) (lf 9150611986836148224064) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 16175177933) (lf 16846143582) (lf 16175177933) (lf 16175177933))) (node (node (lf 352267) (lf 112155286781959) (lf 352267) (lf 352267)) (node (lf 1400875) (lf 1008911881727377460) (lf 1400875) (lf 1400875)) (node (lf 5302214727) (lf 9150666036628746534988) (lf 5302214727) (lf 5302214727)) (node (lf 2007269) (lf 81373255860236) (lf 2007269) (lf 2007269))) (node (node (lf 46731190509573) (lf 123159530496084) (lf 46731190509573) (lf 46731190509573)) (node (lf 1466419) (lf 8486367065097252634678) (lf 1466419) (lf 1466419)) (node (lf 14564368585) (lf 1130484879457419272) (lf 14564368585) (lf 14564368585)) (node (lf 3211529) (lf 111061009776666) (lf 3211529) (lf 3211529))) (node (node (lf 981871590588432522) (lf 1117024658312331376) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 483359) (lf 15034023994) (lf 483359) (lf 483359)) (node (lf 6913040483) (lf 1130500273828397082) (lf 6913040483) (lf 6913040483)) (node (lf 3211591) (lf 8191327243009885143088) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1335431) (lf 864790093830291508) (lf 1335431) (lf 1335431)) (node (lf 12013887651) (lf 7527136367765052981292) (lf 12013887651) (lf 12013887651)) (node (lf 972888033719779464) (lf 1035944475950366804) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 61030076833871) (lf 138002265931850) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 7526974222789667537028) (lf 136348770959418) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 24741897609229) (lf 8855355988668131672116) (lf 24741897609229) (lf 24741897609229)) (node (lf 1513271052884099148) (lf 8855473099850629562452) (lf 1513271052884099148) (lf 1513271052884099148)) (node (lf 136356019617974) (lf 93467883945996) (lf 136356019617974) (lf 136356019617974))) (node (node (lf 14295670933) (lf 125353654517846) (lf 14295670933) (lf 14295670933)) (node (lf 29140480991253) (lf 8043699250522946633782) (lf 29140480991253) (lf 29140480991253)) (node (lf 423388398255423514) (lf 1130534357481406472) (lf 423388398255423514) (lf 423388398255423514)) (node (lf 3326223) (lf 7453250307880231714852) (lf 3326223) (lf 3326223))) (node (node (lf 103914386186381) (lf 1008906382558543900) (lf 103914386186381) (lf 103914386186381)) (node (lf 5033746499) (lf 136347495612474) (lf 5033746499) (lf 5033746499)) (node (lf 55531914428452) (lf 137999447359520) (lf 55531914428452) (lf 55531914428452)) (node (lf 3227993) (lf 130856782774366) (lf 3227993) (lf 3227993)))) (node (node (node (lf 4630618117) (lf 1080962874132037639) (lf 4630618117) (lf 4630618117)) (node (lf 125906229436579) (lf 9150503889449974857772) (lf 125906229436579) (lf 125906229436579)) (node (lf 113813212455107) (lf 125359359590500) (lf 113813212455107) (lf 113813212455107)) (node (lf 62129789796400) (lf 6124949611188743929864) (lf 62129789796400) (lf 62129789796400))) (node (node (lf 1695903) (lf 105562445267008) (lf 1695903) (lf 1695903)) (node (lf 8707655931444491223180) (lf 1035951071677956148) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1744981) (lf 131948912394326) (lf 1744981) (lf 1744981)) (node (lf 2105589) (lf 6272613642368306118676) (lf 2105589) (lf 2105589))) (node (node (lf 10134659209) (lf 125359359058020) (lf 10134659209) (lf 10134659209)) (node (lf 7986405399) (lf 1008926175512969270) (lf 7986405399) (lf 7986405399)) (node (lf 15101305037) (lf 1130534357749841932) (lf 15101305037) (lf 15101305037)) (node (lf 3293467) (lf 118758396592166) (lf 3293467) (lf 3293467))) (node (node (lf 2080595991) (lf 954873082634993692) (lf 2080595991) (lf 2080595991)) (node (lf 55531042086981) (lf 131948912394298) (lf 55531042086981) (lf 55531042086981)) (node (lf 61029808136231) (lf 16845684774) (lf 61029808136231) (lf 61029808136231)) (lf 3219847))) (node (node (node (lf 581639) (lf 954863185889493046) (lf 581639) (lf 581639)) (node (lf 88859811120685952352403462) (lf 7822239241346715402292) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 43985633050636) (lf 8412670172889455689804) (lf 43985633050636) (lf 43985633050636)) (node (lf 2023669) (lf 8781397851398063046664) (lf 2023669) (lf 2023669))) (node (node (lf 5570256915) (lf 131954818244720) (lf 5570256915) (lf 5570256915)) (node (lf 62126769446959) (lf 954863182198292534) (lf 62126769446959) (lf 62126769446959)) (node (lf 48934106587207) (lf 125359358820452) (lf 48934106587207) (lf 48934106587207)) (node (lf 17249018081) (lf 130851950936086) (lf 17249018081) (lf 17249018081))) (node (node (lf 50029725442067) (lf 1117018060974129252) (lf 50029725442067) (lf 50029725442067)) (node (lf 12953559197) (lf 1080963973644107830) (lf 12953559197) (lf 12953559197)) (node (lf 123160269275294) (lf 1130493676490096662) (lf 123160269275294) (lf 123160269275294)) (node (lf 3195179) (lf 122057199960106) (lf 3195179) (lf 3195179))) (node (node (lf 1297071879269629980) (lf 1116978477548617756) (lf 1297071879269629980) (lf 1297071879269629980)) (node (lf 125908377215173) (lf 954868681233039424) (lf 125908377215173) (lf 125908377215173)) (node (lf 66527500755045) (lf 1130534359763107882) (lf 66527500755045) (lf 66527500755045)) (lf 1026906486276390940)))) (node (node (node (node (lf 548875) (lf 123156846174252) (lf 548875) (lf 548875)) (node (lf 2617548835) (lf 7084369473998944649260) (lf 2617548835) (lf 2617548835)) (node (lf 127007486189767) (lf 1080969471202246720) (lf 127007486189767) (lf 127007486189767)) (node (lf 15906480301) (lf 16846274670) (lf 15906480301) (lf 15906480301))) (node (node (lf 1400971) (lf 119852807700487) (lf 1400971) (lf 1400971)) (node (lf 58827831877675) (lf 9150449850652492824628) (lf 58827831877675) (lf 58827831877675)) (node (lf 7449731143) (lf 1008926177526235220) (lf 7449731143) (lf 7449731143)) (node (lf 991351) (lf 6272586616372495335436) (lf 991351) (lf 991351))) (node (node (lf 10182981046450943836164) (lf 1035944469373550603) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 3557187603) (lf 918844287360794678) (lf 3557187603) (lf 3557187603)) (node (lf 16711950553) (lf 1130493675550572552) (lf 16711950553) (lf 16711950553)) (node (lf 3326217) (lf 8781559990880253329434) (lf 3326217) (lf 3326217))) (node (node (lf 15944730714125) (lf 1008900885000323100) (lf 15944730714125) (lf 15944730714125)) (node (lf 4362477601) (lf 131954818023482) (lf 4362477601) (lf 4362477601)) (node (lf 15504023779) (lf 1130514567479771162) (lf 15504023779) (lf 15504023779)) (node (lf 3342663) (lf 118760544075846) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1597579) (lf 954862086377865268) (lf 1597579) (lf 1597579)) (node (lf 29140078338083) (lf 918844286689706028) (lf 29140078338083) (lf 29140078338083)) (node (lf 118760746287240) (lf 119860189937750) (lf 118760746287240) (lf 118760746287240)) (node (lf 131957436235982) (lf 1130534361910591562) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 253963) (lf 918839886428602432) (lf 253963) (lf 253963)) (node (lf 24741830492172) (lf 8486457135990288580660) (lf 24741830492172) (lf 24741830492172)) (node (lf 1728595) (lf 9150666041026793046100) (lf 1728595) (lf 1728595)) (node (lf 8121139304) (lf 7453277316283856453644) (lf 8121139304) (lf 8121139304))) (node (node (lf 7822230220957683957892) (lf 131950724382806) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 3557064724) (lf 954863182332723254) (lf 3557064724) (lf 3557064724)) (node (lf 122610245001371) (lf 1130491476795719692) (lf 122610245001371) (lf 122610245001371)) (node (lf 3277077) (lf 130852890460196) (lf 3277077) (lf 3277077))) (node (node (lf 103914386137229) (lf 8855256896282189807644) (lf 103914386137229) (lf 103914386137229)) (node (lf 14161584323) (lf 1080983764853276730) (lf 14161584323) (lf 14161584323)) (node (lf 1099008066820260036) (lf 1130496975964553252) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3211615) (lf 1071965570347958342) (lf 3211615) (lf 3211615)))) (node (node (node (lf 9463472261) (lf 1116991671687872523) (lf 9463472261) (lf 9463472261)) (node (lf 12148056197) (lf 8855392013067104190508) (lf 12148056197) (lf 12148056197)) (node (lf 8043708269824413548682) (lf 136354475868280) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1153054011731837104) (lf 6272568599774962565128) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 11879456909) (lf 116561655005191) (lf 11879456909) (lf 11879456909)) (node (lf 3288719403) (lf 8486529193584326639668) (lf 3288719403) (lf 3288719403)) (node (lf 48384216547348) (lf 1035951074228093018) (lf 48384216547348) (lf 48384216547348)) (node (lf 2007277) (lf 91269397528596) (lf 2007277) (lf 2007277))) (node (node (lf 14563860617) (lf 126458870415371) (lf 14563860617) (lf 14563860617)) (node (lf 100617260679318) (lf 1026943872557416502) (lf 100617260679318) (lf 100617260679318)) (node (lf 14832738461) (lf 1130493676355878932) (lf 14832738461) (lf 14832738461)) (node (lf 3244321) (lf 7453376409769309945894) (lf 3244321) (lf 3244321))) (node (node (lf 6375596055) (lf 1035937875927810076) (lf 6375596055) (lf 6375596055)) (node (lf 11953868503918561476612) (lf 109964048384064) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 131407143526599) (lf 137999850012710) (lf 131407143526599) (lf 131407143526599)) (lf 774704907143184412))) (node (node (node (lf 1630343) (lf 123157517262902) (lf 1630343) (lf 1630343)) (node (lf 127005875298467) (lf 8855256909476329340980) (lf 127005875298467) (lf 127005875298467)) (node (lf 130305886822541) (lf 1117004865827684428) (lf 130305886822541) (lf 130305886822541)) (node (lf 2007219) (lf 7453250292487068925960) (lf 2007219) (lf 2007219))) (node (node (lf 14161191059) (lf 112159514869836) (lf 14161191059) (lf 14161191059)) (node (lf 11216124835161333678124) (lf 1026920777309962294) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 47834326425623) (lf 1080990369439416422) (lf 47834326425623) (lf 47834326425623)) (node (lf 17248821441) (lf 6272631660065350516762) (lf 17248821441) (lf 17248821441))) (node (node (lf 85231410240267290920763402) (lf 126453166194790) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 864795044384964764) (lf 954868679756480570) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 141302345490649) (lf 16442900502) (lf 141302345490649) (lf 141302345490649)) (node (lf 3211569) (lf 7453376411968333201450) (lf 3211569) (lf 3211569))) (node (node (lf 106113677910173) (lf 1035951070067343388) (lf 106113677910173) (lf 106113677910173)) (node (lf 117111747289221) (lf 1026926274868330560) (lf 117111747289221) (lf 117111747289221)) (node (lf 1621361843598311524) (lf 1130514568956166192) (lf 1621361843598311524) (lf 1621361843598311524)) (lf 85771235967004)))) (node (node (node (node (lf 77978150488493595035746308) (lf 94565113888779) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3422904355) (lf 1008906383632285740) (lf 3422904355) (lf 3422904355)) (node (lf 1035937878814244998) (lf 123158994157644) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7584211051) (lf 1130534361507938372) (lf 7584211051) (lf 7584211051))) (node (node (lf 42334217805837) (lf 126450682773515) (lf 42334217805837) (lf 42334217805837)) (node (lf 90068884532267569981440010) (lf 1026930678283665460) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 16040714443) (lf 1035951073825439828) (lf 16040714443) (lf 16040714443)) (node (lf 974951) (lf 6272613637970259607564) (lf 974951) (lf 974951))) (node (node (lf 99516339626131) (lf 1080980466318344199) (lf 99516339626131) (lf 99516339626131)) (node (lf 92484965266054652776169490) (lf 123158725574710) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 52232909905995) (lf 16442785800) (lf 52232909905995) (lf 52232909905995)) (node (lf 3260685) (lf 91270202834976) (lf 3260685) (lf 3260685))) (node (node (lf 17594132414476) (lf 7084360458003596869660) (lf 17594132414476) (lf 17594132414476)) (node (lf 140750441906336) (lf 112157300195386) (lf 140750441906336) (lf 140750441906336)) (node (lf 15504007331) (lf 1130534358689366042) (lf 15504007331) (lf 15504007331)) (node (lf 3293515) (lf 122059347443786) (lf 3293515) (lf 3293515)))) (node (node (node (lf 7158066364012550996100) (lf 123157383045172) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 55528894275589) (lf 1035937877001551916) (lf 55528894275589) (lf 55528894275589)) (node (lf 58829040083011) (lf 13422641238) (lf 58829040083011) (lf 58829040083011)) (node (lf 131957436235982) (lf 138004682096720) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 1187979) (lf 123158188318784) (lf 1187979) (lf 1187979)) (node (lf 95119232770189) (lf 123157382610996) (lf 95119232770189) (lf 95119232770189)) (node (lf 6107619411) (lf 126458870415446) (lf 6107619411) (lf 6107619411)) (node (lf 140754200477940) (lf 9396092940) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 10256777044239291965446) (lf 123159933182042) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 1098981675319574676) (lf 954863183674900534) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 9224371956933029609626) (lf 1130500272888872972) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3227927) (lf 8781415882289246978086) (lf 3227927) (lf 3227927))) (node (node (lf 8117414157133615939724) (lf 981870486714007580) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 15235342531) (lf 15033253946) (lf 15235342531) (lf 15235342531)) (node (lf 1099008066820014244) (lf 1130514568150859812) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3178857))) (node (node (node (lf 11074117765) (lf 864791193341919286) (lf 11074117765) (lf 11074117765)) (node (lf 125905692565637) (lf 1026943871886327852) (lf 125905692565637) (lf 125905692565637)) (node (lf 981897982089117834) (lf 1117018065336205412) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 140753663525040) (lf 84671522357256) (lf 140753663525040) (lf 140753663525040))) (node (node (lf 792721505079361672) (lf 15034023943) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 3154468903) (lf 8855473082258443518004) (lf 3154468903) (lf 3154468903)) (node (lf 117112149942421) (lf 8486529214475047567450) (lf 117112149942421) (lf 117112149942421)) (node (lf 1941693) (lf 7969876226739257507860) (lf 1941693) (lf 1941693))) (node (node (lf 14563942537) (lf 131956428857456) (lf 14563942537) (lf 14563942537)) (node (lf 135252212498582) (lf 1117015865104990262) (lf 135252212498582) (lf 135252212498582)) (node (lf 6376054863) (lf 16845537300) (lf 6376054863) (lf 6376054863)) (node (lf 3195173) (lf 1071947978161913894) (lf 3195173) (lf 3195173))) (node (node (lf 14966595743) (lf 9150503880653881835548) (lf 14966595743) (lf 14966595743)) (node (lf 117111478853827) (lf 109964048547904) (lf 117111478853827) (lf 117111478853827)) (node (lf 135805189808295) (lf 1130534359494672422) (lf 135805189808295) (lf 135805189808295)) (lf 864776899690758172))) (node (node (node (lf 145136138895364) (lf 1035927979182309430) (lf 145136138895364) (lf 145136138895364)) (node (lf 11879637129) (lf 954862082686664756) (lf 11879637129) (lf 11879637129)) (node (lf 1062970472097464460) (lf 1117015866581385292) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 2023603) (lf 118756383326216) (lf 2023603) (lf 2023603))) (node (node (lf 12013756563) (lf 1035940073810214988) (lf 12013756563) (lf 12013756563)) (node (lf 16174686381) (lf 1116992771199549494) (lf 16174686381) (lf 16174686381)) (node (lf 1777753) (lf 1035953265735155812) (lf 1777753) (lf 1777753)) (node (lf 3195139) (lf 8781397861293667696666) (lf 3195139) (lf 3195139))) (node (node (lf 87421711769747) (lf 1117019159478976523) (lf 87421711769747) (lf 87421711769747)) (node (lf 4362526767) (lf 1026926274868150330) (lf 4362526767) (lf 4362526767)) (node (lf 141302345441441) (lf 137998776270870) (lf 141302345441441) (lf 141302345441441)) (node (lf 3244351) (lf 8781559999676346351658) (lf 3244351) (lf 3244351))) (node (node (lf 123708011454623) (lf 8855464061865049227292) (lf 123708011454623) (lf 123708011454623)) (node (lf 7822338331541218279556) (lf 8486484164185122619456) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 61030076801067) (lf 1130534360165761072) (lf 61030076801067) (lf 61030076801067)) (lf 819749699509993516))))) (node (node (node (node (node (lf 155653) (lf 918828891043889196) (lf 155653) (lf 155653)) (node (lf 123708011454621) (lf 1116978477548781596) (lf 123708011454621) (lf 123708011454621)) (node (lf 1630279) (lf 1117015865776078912) (lf 1630279) (lf 1630279)) (node (lf 60480320782378) (lf 2007120) (lf 60480320782378) (lf 60480320782378))) (node (node (lf 1138699) (lf 105562444922938) (lf 1138699) (lf 1138699)) (node (lf 11141415048) (lf 7822284277342989189172) (lf 11141415048) (lf 11141415048)) (node (lf 5436465223) (lf 8855473095452583051340) (lf 5436465223) (lf 5436465223)) (node (lf 1728691) (lf 8191264170624869285896) (lf 1728691) (lf 1728691))) (node (node (lf 46731190509587) (lf 1117004867103031372) (lf 46731190509587) (lf 46731190509587)) (node (lf 16174686353) (lf 8043645207327418089526) (lf 16174686353) (lf 16174686353)) (node (lf 123709622493385) (lf 9150666050922397696102) (lf 123709622493385) (lf 123709622493385)) (node (lf 3318163) (lf 8191120065332397817882) (lf 3318163) (lf 3318163))) (node (node (lf 8043492070650799079562) (lf 136348770959466) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 3959873583) (lf 116561655005242) (lf 3959873583) (lf 3959873583)) (node (lf 1153045214564909216) (lf 1130493676758532122) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3260741) (lf 118759067680816) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1597573) (lf 819754091852234759) (lf 1597573) (lf 1597573)) (node (lf 15235063971) (lf 981879282807029804) (lf 15235063971) (lf 15235063971)) (node (lf 119310502125705) (lf 981901280421822548) (lf 119310502125705) (lf 119310502125705)) (node (lf 7584211023) (lf 138001997692998) (lf 7584211023) (lf 7584211023))) (node (node (lf 95118293049477) (lf 136347495383047) (lf 95118293049477) (lf 95118293049477)) (node (lf 1417261) (lf 7822338320538517733428) (lf 1417261) (lf 1417261)) (node (lf 62127843434573) (lf 8855464092651374805076) (lf 62127843434573) (lf 62127843434573)) (node (lf 16712130791) (lf 91268860657676) (lf 16712130791) (lf 16712130791))) (node (node (lf 14295474325) (lf 15033491542) (lf 14295474325) (lf 14295474325)) (node (lf 12282388627) (lf 1117002670965456950) (lf 12282388627) (lf 12282388627)) (node (lf 51683154083866) (lf 1103503963624030216) (lf 51683154083866) (lf 51683154083866)) (node (lf 3244303) (lf 91270471270436) (lf 3244303) (lf 3244303))) (node (node (lf 103914654638235) (lf 7527091322972686172188) (lf 103914654638235) (lf 103914654638235)) (node (lf 4765294659) (lf 15033090106) (lf 4765294659) (lf 4765294659)) (node (lf 57731139018789) (lf 16845635616) (lf 57731139018789) (lf 57731139018789)) (node (lf 3342673) (lf 14496366680) (lf 3342673) (lf 3342673)))) (node (node (node (lf 4630585349) (lf 98965107064884) (lf 4630585349) (lf 4630585349)) (node (lf 15369281699) (lf 8412634126500250615852) (lf 15369281699) (lf 15369281699)) (node (lf 99740291179273090748661770) (lf 1035947774485250138) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 62129856716849) (lf 134706147213416) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1695883) (lf 1035933476740448320) (lf 1695883) (lf 1695883)) (node (lf 130303739076749) (lf 1116991671688151092) (lf 130303739076749) (lf 130303739076749)) (node (lf 14698569923) (lf 1117018059967332438) (lf 14698569923) (lf 14698569923)) (node (lf 2056429) (lf 84672327663636) (lf 2056429) (lf 2056429))) (node (node (lf 100615985488019) (lf 119856096428122) (lf 100615985488019) (lf 100615985488019)) (node (lf 3691405351) (lf 1026920777310191670) (lf 3691405351) (lf 3691405351)) (node (lf 14832853197) (lf 137998105182220) (lf 14832853197) (lf 14832853197)) (node (lf 3195163) (lf 108862791794726) (lf 3195163) (lf 3195163))) (node (node (lf 2214846487) (lf 1008911880116764700) (lf 2214846487) (lf 2214846487)) (node (lf 46734412128323) (lf 126450951569466) (lf 46734412128323) (lf 46734412128323)) (node (lf 61029808365607) (lf 1130496976098770982) (lf 61029808365607) (lf 61029808365607)) (lf 3285391))) (node (node (node (lf 73735) (lf 918834388870463542) (lf 73735) (lf 73735)) (node (lf 10847144907794593103878) (lf 9150666019036560490540) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 44535388872717) (lf 136352864600170) (lf 44535388872717) (lf 44535388872717)) (node (lf 811059) (lf 91268592222216) (lf 811059) (lf 811059))) (node (node (lf 5570207763) (lf 126457260105830) (lf 5570207763) (lf 5570207763)) (node (lf 909359) (lf 864791188308705334) (lf 909359) (lf 909359)) (node (lf 9002984002601856041108) (lf 1117012562409242714) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 909407) (lf 118757322850326) (lf 909407) (lf 909407))) (node (node (lf 118757994446984) (lf 125353654567012) (lf 118757994446984) (lf 118757994446984)) (node (lf 32438948806682) (lf 1035927976967716918) (lf 32438948806682) (lf 32438948806682)) (node (lf 1008928926708908190) (lf 1130534358286712852) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3260711) (lf 8781442906086034505770) (lf 3260711) (lf 3260711))) (node (node (lf 1318945) (lf 123155771998236) (lf 1318945) (lf 1318945)) (node (lf 117111747322053) (lf 1008922877649125440) (lf 117111747322053) (lf 117111747322053)) (node (lf 1108016365720617126) (lf 138000118448170) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 981870490002604060)))) (node (node (node (node (lf 548871) (lf 94567328825388) (lf 548871) (lf 548871)) (node (lf 123708011454609) (lf 900818893063749676) (lf 123708011454609) (lf 123708011454609)) (node (lf 98531217821735768159698950) (lf 1035933474525855808) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16175177901) (lf 2007144) (lf 16175177901) (lf 16175177901))) (node (node (lf 614411) (lf 112159514787898) (lf 614411) (lf 614411)) (node (lf 58827026571307) (lf 8412580087702768582708) (lf 58827026571307) (lf 58827026571307)) (node (lf 6375989323) (lf 123159530094676) (lf 6375989323) (lf 6375989323)) (node (lf 2007253) (lf 7453151215494289850380) (lf 2007253) (lf 2007253))) (node (node (lf 46732801187861) (lf 123159530078219) (lf 46732801187861) (lf 46732801187861)) (node (lf 3691421747) (lf 864791191127326774) (lf 3691421747) (lf 3691421747)) (node (lf 16711885013) (lf 1130485978969063432) (lf 16711885013) (lf 16711885013)) (node (lf 3227913) (lf 122056126218266) (lf 3227913) (lf 3227913))) (node (node (lf 1286173) (lf 6715389547731715719196) (lf 1286173) (lf 1286173)) (node (lf 450607) (lf 125357748158522) (lf 450607) (lf 450607)) (node (lf 7181475939) (lf 16845586458) (lf 7181475939) (lf 7181475939)) (node (lf 3227975) (lf 122058944790596) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1597575) (lf 109963243479092) (lf 1597575) (lf 1597575)) (node (lf 15235113123) (lf 7822284272944942678060) (lf 15235113123) (lf 15235113123)) (node (lf 110514207752328) (lf 116561655185492) (lf 110514207752328) (lf 110514207752328)) (node (lf 7449960527) (lf 1103503968053215306) (lf 7449960527) (lf 7449960527))) (node (node (lf 7527046280383705464964) (lf 109964048785472) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 26941055082509) (lf 9150503893848021368884) (lf 26941055082509) (lf 26941055082509)) (node (lf 1513271052884099148) (lf 9150621005030519259220) (lf 1513271052884099148) (lf 1513271052884099148)) (node (lf 2039929) (lf 7305676342096147333132) (lf 2039929) (lf 2039929))) (node (node (lf 99516339626117) (lf 126450683002891) (lf 99516339626117) (lf 99516339626117)) (node (lf 3557179428) (lf 8412634131997808754742) (lf 3557179428) (lf 3557179428)) (node (lf 122610379350219) (lf 1130484879725854732) (lf 122610379350219) (lf 122610379350219)) (node (lf 3178773) (lf 8781415881189735350308) (lf 3178773) (lf 3178773))) (node (node (lf 88521223348365) (lf 8412535038512355262492) (lf 88521223348365) (lf 88521223348365)) (node (lf 3615931174303144902723) (lf 123159932780602) (lf 3615931174303144902723) (lf 3615931174303144902723)) (node (lf 57181383196708) (lf 1130525562998865952) (lf 57181383196708) (lf 57181383196708)) (node (lf 3277145) (lf 15972810856) (lf 3277145) (lf 3277145)))) (node (node (node (lf 2483200005) (lf 1080962874132037643) (lf 2483200005) (lf 2483200005)) (node (lf 12148121765) (lf 1008922876306948140) (lf 12148121765) (lf 12148121765)) (node (lf 120410416455883) (lf 126458871218278) (lf 120410416455883) (lf 120410416455883)) (node (lf 62129789599792) (lf 6272523563778688778248) (lf 62129789599792) (lf 62129789599792))) (node (node (lf 927828394321723526) (lf 1080969473014235200) (lf 927828394321723526) (lf 927828394321723526)) (node (lf 8707709976289488486540) (lf 123157382774836) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 48933972369429) (lf 136347495776342) (lf 48933972369429) (lf 48933972369429)) (node (lf 2105581) (lf 87970862596116) (lf 2105581) (lf 2105581))) (node (node (lf 14563860629) (lf 125359358771211) (lf 14563860629) (lf 14563860629)) (node (lf 531454995955236886) (lf 8412697182392592056374) (lf 531454995955236886) (lf 531454995955236886)) (node (lf 15101304989) (lf 1130485979774369812) (lf 15101304989) (lf 15101304989)) (node (lf 3326235) (lf 122056931524646) (lf 3326235) (lf 3326235))) (node (node (lf 253979) (lf 109961632464924) (lf 253979) (lf 253979)) (node (lf 46734412128261) (lf 136347495776314) (lf 46734412128261) (lf 46734412128261)) (node (lf 4353927054535982596166) (lf 1130511269750145062) (lf 4353927054535982596166) (lf 4353927054535982596166)) (lf 85771235328007))) (node (node (node (lf 1122439) (lf 100064886964278) (lf 1122439) (lf 1122439)) (node (lf 12282290339) (lf 819754093999734836) (lf 12282290339) (lf 12282290339)) (node (lf 121509793849541) (lf 8855392030659290234956) (lf 121509793849541) (lf 121509793849541)) (node (lf 2056437) (lf 93467615510536) (lf 2056437) (lf 2056437))) (node (node (lf 10134659219) (lf 136352864723064) (lf 10134659219) (lf 10134659219)) (node (lf 62126769446957) (lf 100061329965110) (lf 62126769446957) (lf 62126769446957)) (node (lf 52232775721031) (lf 1080989269927788644) (lf 52232775721031) (lf 52232775721031)) (node (lf 17249018049) (lf 6272613645666841002010) (lf 17249018049) (lf 17249018049))) (node (node (lf 50031738724379) (lf 1117018059967332363) (lf 50031738724379) (lf 50031738724379)) (node (lf 12685058221) (lf 1116992771199942710) (lf 12685058221) (lf 12685058221)) (node (lf 122610177917086) (lf 1130494776001740822) (lf 122610177917086) (lf 122610177917086)) (node (lf 3244331) (lf 11409358890) (lf 3244331) (lf 3244331))) (node (node (lf 158333969637406) (lf 1008926173768138780) (lf 158333969637406) (lf 158333969637406)) (node (lf 117111478853765) (lf 8855392024062220468288) (lf 117111478853765) (lf 117111478853765)) (node (lf 66528037642343) (lf 16443113520) (lf 66528037642343) (lf 66528037642343)) (lf 1035913683047514123)))) (node (node (node (node (lf 286739) (lf 1026915279751708683) (lf 286739) (lf 286739)) (node (lf 2885984291) (lf 900819992575393836) (lf 2885984291) (lf 2885984291)) (node (lf 127007486173379) (lf 1116998268758081600) (lf 127007486173379) (lf 127007486173379)) (node (lf 1080994217999302828) (lf 1130512371275055172) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 1663115) (lf 119856096297018) (lf 1663115) (lf 1663115)) (node (lf 90067113590792198824411146) (lf 954873084245606452) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 7449862223) (lf 8855419056655101018196) (lf 7449862223) (lf 7449862223)) (node (lf 8121147495) (lf 84671790792716) (lf 8121147495) (lf 8121147495))) (node (node (lf 10537312403) (lf 1035944471856726100) (lf 10537312403) (lf 10537312403)) (node (lf 3959873587) (lf 954873084379824182) (lf 3959873587) (lf 3959873587)) (node (lf 16711885001) (lf 1130494775062216712) (lf 16711885001) (lf 16711885001)) (node (lf 3178765) (lf 972862188887408666) (lf 3178765) (lf 3178765))) (node (node (lf 18143888187405) (lf 9150359765465805717532) (lf 18143888187405) (lf 18143888187405)) (node (lf 4362469408) (lf 136352864600122) (lf 4362469408) (lf 4362469408)) (node (lf 15369789635) (lf 137999044706330) (lf 15369789635) (lf 15369789635)) (node (lf 3162443) (lf 13288407110) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1335443) (lf 98965375336500) (lf 1335443) (lf 1335443)) (node (lf 55528894275619) (lf 954873083708735532) (lf 55528894275619) (lf 55528894275619)) (node (lf 1663051) (lf 15034024022) (lf 1663051) (lf 1663051)) (node (lf 16108085478) (lf 138003608223824) (lf 16108085478) (lf 16108085478))) (node (node (lf 647179) (lf 954868683447631936) (lf 647179) (lf 647179)) (node (lf 26391299260428) (lf 954862084163272756) (lf 26391299260428) (lf 26391299260428)) (node (lf 5839167571) (lf 1080983764853276758) (lf 5839167571) (lf 5839167571)) (node (lf 8121139288) (lf 111060070252556) (lf 8121139288) (lf 8121139288))) (node (node (lf 1237015) (lf 136348502523990) (lf 1237015) (lf 1237015)) (node (lf 99517816152213) (lf 1008922876978036790) (lf 99517816152213) (lf 99517816152213)) (node (lf 120410684874907) (lf 1130493675819008012) (lf 120410684874907) (lf 120410684874907)) (node (lf 3326229) (lf 8781650068370359042084) (lf 3326229) (lf 3326229))) (node (node (lf 6936696433977169445004) (lf 9150404801462079504412) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 15235326147) (lf 1117012562409111610) (lf 15235326147) (lf 15235326147)) (node (lf 1099008066820260004) (lf 1130500274499485732) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3244383) (lf 8781650087062056714310) (lf 3244383) (lf 3244383)))) (node (node (node (lf 10000343173) (lf 1116991672963498036) (lf 10000343173) (lf 10000343173)) (node (lf 15369412773) (lf 9150539918246993887276) (lf 15369412773) (lf 15369412773)) (node (lf 927853687049044106) (lf 1035953272043389028) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 132507124990128) (lf 7453160220494521352200) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 10805715081) (lf 116561655005195) (lf 10805715081) (lf 10805715081)) (node (lf 3288719399) (lf 1026919678201331764) (lf 3288719399) (lf 3288719399)) (node (lf 46734747664404) (lf 123159932911706) (lf 46734747664404) (lf 46734747664404)) (node (lf 2007261) (lf 6494019607249497178132) (lf 2007261) (lf 2007261))) (node (node (lf 10805747849) (lf 126458870718566) (lf 10805747849) (lf 10805747849)) (node (lf 135252212596902) (lf 1035951071812173878) (lf 135252212596902) (lf 135252212596902)) (node (lf 1826911) (lf 1130494775867523092) (lf 1826911) (lf 1826911)) (node (lf 3277089) (lf 891803991053746214) (lf 3277089) (lf 3277089))) (node (node (lf 778271) (lf 109961632628764) (lf 778271) (lf 778271)) (node (lf 11953940561512599404548) (lf 123158725656640) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 127008828350631) (lf 1130522264866586662) (lf 127008828350631) (lf 127008828350631)) (lf 810733704162213916))) (node (node (node (lf 1122313) (lf 1026920777309929479) (lf 1122313) (lf 1122313)) (node (lf 1035927981061849222) (lf 9150404814656219037748) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1062970472097464516) (lf 1008926176989364300) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 2056439) (lf 8191120055436793167880) (lf 2056439) (lf 2056439))) (node (node (lf 10403111059) (lf 981896878281670732) (lf 10403111059) (lf 10403111059)) (node (lf 1369155863667154990) (lf 1035927976698921014) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 52232641372183) (lf 1117019166458445926) (lf 52232641372183) (lf 52232641372183)) (node (lf 1157561459784024256) (lf 7453223280784909303834) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 85232590831888008332066826) (lf 1080990361923141643) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 4362559543) (lf 105558888153146) (lf 4362559543) (lf 4362559543)) (node (lf 123710025179297) (lf 16845553686) (lf 123710025179297) (lf 123710025179297)) (node (lf 3244337) (lf 891806190077001770) (lf 3244337) (lf 3244337))) (node (node (lf 123705863954589) (lf 1080987066341130268) (lf 123705863954589) (lf 123705863954589)) (node (lf 125907840311429) (lf 1080969471202082880) (lf 125907840311429) (lf 125907840311429)) (node (lf 1621361844068098150) (lf 138000521101360) (lf 1621361844068098150) (lf 1621361844068098150)) (lf 1080949681804935196)))) (node (node (node (node (lf 1106053) (lf 94567328989228) (lf 1106053) (lf 1106053)) (node (lf 6644129827) (lf 8412535047308448284716) (lf 6644129827) (lf 6644129827)) (node (lf 1035941177416278150) (lf 1026932878649098316) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 62129856929871) (lf 1130514570432561222) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 9887652997285959254020) (lf 126453166161978) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 94569476931722) (lf 1035937877538422836) (lf 94569476931722) (lf 94569476931722)) (node (lf 14966972615) (lf 123159530258516) (lf 14966972615) (lf 14966972615)) (node (lf 974935) (lf 87970325725196) (lf 974935) (lf 974935))) (node (node (lf 117108525670547) (lf 1080980466318344203) (lf 117108525670547) (lf 117108525670547)) (node (lf 12282405043) (lf 1026930678417883190) (lf 12282405043) (lf 12282405043)) (node (lf 52232909905947) (lf 16845438984) (lf 52232909905947) (lf 52232909905947)) (node (lf 3293453) (lf 7453250305681208459296) (lf 3293453) (lf 3293453))) (node (node (lf 15944663597068) (lf 1008905283046899740) (lf 15944663597068) (lf 15944663597068)) (node (lf 1153027620096835744) (lf 1117004865827602490) (lf 1153027620096835744) (lf 1153027620096835744)) (node (lf 1035953273856082082) (lf 1130493677161185312) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3178833) (lf 13556842570) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1089541) (lf 1026919677798285323) (lf 1089541) (lf 1089541)) (node (lf 10773132750418740527108) (lf 1117002670294368300) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 58829979623499) (lf 131954818023510) (lf 58829979623499) (lf 58829979623499)) (node (lf 16040902862) (lf 1130525566756962392) (lf 16040902862) (lf 16040902862))) (node (node (lf 1187975) (lf 123158187737099) (lf 1187975) (lf 1187975)) (node (lf 103915728511141) (lf 1026919677798563892) (lf 103915728511141) (lf 103915728511141)) (node (lf 6107586627) (lf 131956428636246) (lf 6107586627) (lf 6107586627)) (node (lf 136905708437720) (lf 130851279847436) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 84023517546408279781031942) (lf 1026940571136852058) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1098977826827436180) (lf 8855392018564662329398) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 9224362949183415074970) (lf 16845471756) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3277079) (lf 96768163708966) (lf 3277079) (lf 3277079))) (node (node (lf 8117414155484147122316) (lf 123155771768860) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 14161633475) (lf 136354475212858) (lf 14161633475) (lf 14161633475)) (node (lf 1892455) (lf 137999715794980) (lf 1892455) (lf 1892455)) (lf 3211625))) (node (node (node (lf 13221601413) (lf 109963377033223) (lf 13221601413) (lf 13221601413)) (node (lf 125906229436549) (lf 1117015864433901612) (lf 125906229436549) (lf 125906229436549)) (node (lf 1679437) (lf 126457259835494) (lf 1679437) (lf 1679437)) (node (lf 974947) (lf 7231817306008113594376) (lf 974947) (lf 974947))) (node (node (lf 1204243) (lf 15034024071) (lf 1204243) (lf 1204243)) (node (lf 385067) (lf 9150620987438333214772) (lf 385067) (lf 385067)) (node (lf 119311307415701) (lf 9150612001129799385178) (lf 119311307415701) (lf 119311307415701)) (node (lf 1810621) (lf 6272586621870053474326) (lf 1810621) (lf 1810621))) (node (node (lf 87970997764232) (lf 136354475335800) (lf 87970997764232) (lf 87970997764232)) (node (lf 1107986125593821334) (lf 8486529194683838267446) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 12913148743045081579550) (lf 1130512368053829652) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3227941) (lf 8781650069469870669862) (lf 3227941) (lf 3227941))) (node (node (lf 10671579287) (lf 1008922875233206300) (lf 10671579287) (lf 10671579287)) (node (lf 125907571876035) (lf 1080973874617516096) (lf 125907571876035) (lf 125907571876035)) (node (lf 1108016365720846534) (lf 1130500274902138922) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 109961632899100))) (node (node (node (lf 17716813830) (lf 100064887128118) (lf 17716813830) (lf 17716813830)) (node (lf 11879620745) (lf 123157382381620) (lf 11879620745) (lf 11879620745)) (node (lf 8707854107422429315212) (lf 8486529206778466173004) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2056419) (lf 9127657480) (lf 2056419) (lf 2056419))) (node (node (lf 14161240211) (lf 112157300195339) (lf 14161240211) (lf 14161240211)) (node (lf 132504104607917) (lf 900825490804703286) (lf 132504104607917) (lf 132504104607917)) (node (lf 66526426882133) (lf 9150621013826612281444) (lf 66526426882133) (lf 66526426882133)) (node (lf 3227907) (lf 6494019610548032061466) (lf 3227907) (lf 3227907))) (node (node (lf 120407194837147) (lf 1117019160754192486) (lf 120407194837147) (lf 120407194837147)) (node (lf 4362526751) (lf 1035933474257109050) (lf 4362526751) (lf 4362526751)) (node (lf 1153045214564942040) (lf 1130525562327777302) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3350935) (lf 1071950177185169450) (lf 3350935) (lf 3350935))) (node (node (lf 10805813393) (lf 9150611967044938924060) (lf 10805813393) (lf 10805813393)) (node (lf 8412634141899923931268) (lf 8855419045659984740416) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 61030076604459) (lf 16845930564) (lf 61030076604459) (lf 61030076604459)) (lf 94567328596012))))) (node (node (node (node (node (lf 286725) (lf 918828891312324652) (lf 286725) (lf 286725)) (node (lf 12953329809) (lf 9150666010240467468316) (lf 12953329809) (lf 12953329809)) (node (lf 12027664488512300269574) (lf 8486529200181396406336) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 58830449360938) (lf 2056272) (lf 58830449360938) (lf 58830449360938))) (node (node (lf 106507) (lf 13422878778) (lf 106507) (lf 106507)) (node (lf 11812520072) (lf 864790090273521716) (lf 11812520072) (lf 11812520072)) (node (lf 6376005711) (lf 9150621000632472748108) (lf 6376005711) (lf 6376005711)) (node (lf 9224480056518695862450) (lf 8781650052977196253192) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 46732801122323) (lf 981901276328181844) (lf 46732801122323) (lf 46732801122323)) (node (lf 132504104607889) (lf 1008911881861595190) (lf 132504104607889) (lf 132504104607889)) (node (lf 136904298930389) (lf 1117024657037197418) (lf 136904298930389) (lf 136904298930389)) (node (lf 3350935) (lf 8781415875692177211418) (lf 3350935) (lf 3350935))) (node (node (lf 981871590655615114) (lf 1117024658043895920) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 483383) (lf 13422477370) (lf 483383) (lf 483383)) (node (lf 1153045214430691488) (lf 1130494776270176282) (lf 1153045214430691488) (lf 1153045214430691488)) (node (lf 3342661) (lf 130853695766576) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1138823) (lf 819754091852234763) (lf 1138823) (lf 1138823)) (node (lf 11476983971) (lf 1116987273641410604) (lf 11476983971) (lf 11476983971)) (node (lf 119310502109321) (lf 123159531028564) (lf 119310502109321) (lf 119310502109321)) (node (lf 7584210991) (lf 1103512763877933126) (lf 7584210991) (lf 7584210991))) (node (node (lf 112711552966797) (lf 136348502523962) (lf 112711552966797) (lf 112711552966797)) (node (lf 26941055131685) (lf 918833285802065972) (lf 26941055131685) (lf 26941055131685)) (node (lf 1513271052884099148) (lf 9150611997831264501844) (lf 1513271052884099148) (lf 1513271052884099148)) (node (lf 16712130743) (lf 7305658327697637818380) (lf 16712130743) (lf 16712130743))) (node (node (lf 12147925125) (lf 15033090059) (lf 12147925125) (lf 12147925125)) (node (lf 819754100241744018) (lf 7822338321638029361206) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 51683154018330) (lf 1130525561388253192) (lf 51683154018330) (lf 51683154018330)) (node (lf 3260687) (lf 93469494558756) (lf 3260687) (lf 3260687))) (node (node (lf 86322065875085) (lf 7822239228152575868956) (lf 86322065875085) (lf 86322065875085)) (node (lf 5033730115) (lf 125351037157434) (lf 5033730115) (lf 5033730115)) (node (lf 57181383442500) (lf 1130512368859136032) (lf 57181383442500) (lf 57181383442500)) (node (lf 3178841) (lf 130856380121176) (lf 3178841) (lf 3178841)))) (node (node (node (lf 1409392645) (lf 98963160465419) (lf 1409392645) (lf 1409392645)) (node (lf 99517413499043) (lf 8486421102795223040044) (lf 99517413499043) (lf 99517413499043)) (node (lf 99740291233317385855918090) (lf 1080983770759037018) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 62129454063665) (lf 138004682096744) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1302663) (lf 105560230330375) (lf 1302663) (lf 1302663)) (node (lf 6936768500368374268044) (lf 9150566944242804670516) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14698569875) (lf 1080990361923141718) (lf 14698569875) (lf 14698569875)) (node (lf 2056413) (lf 7453178241490100633620) (lf 2056413) (lf 2056413))) (node (node (lf 819742003734659206) (lf 1080983766665396314) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 3691405335) (lf 1035927976699150390) (lf 3691405335) (lf 3691405335)) (node (lf 14832853149) (lf 1130525561656688652) (lf 14832853149) (lf 14832853149)) (node (lf 3244315) (lf 111061815083046) (lf 3244315) (lf 3244315))) (node (node (lf 270367) (lf 8412580074508629049372) (lf 270367) (lf 270367)) (node (lf 55530505150531) (lf 1080990361923141690) (lf 55530505150531) (lf 55530505150531)) (node (lf 65428391780423) (lf 1130500274633703462) (lf 65428391780423) (lf 65428391780423)) (lf 3252619))) (node (node (node (lf 188423) (lf 954863182198259719) (lf 188423) (lf 188423)) (node (lf 10847144912192639614982) (lf 900819993112264756) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 43985633099844) (lf 1117024662405972080) (lf 43985633099844) (lf 43985633099844)) (node (lf 679987) (lf 7305658325498614562824) (lf 679987) (lf 679987))) (node (node (lf 1812127763) (lf 13422641163) (lf 1812127763) (lf 1812127763)) (node (lf 1450033) (lf 109963377066038) (lf 1450033) (lf 1450033)) (node (lf 9003002017000365523092) (lf 9150666044325327929434) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 7919747166) (lf 122055857782806) (lf 7919747166) (lf 7919747166))) (node (node (lf 118757994430600) (lf 1080989262411497483) (lf 118757994430600) (lf 118757994430600)) (node (lf 12953559221) (lf 8855473083357955145782) (lf 12953559221) (lf 12953559221)) (node (lf 123160269373598) (lf 1130488178931875862) (lf 123160269373598) (lf 123160269373598)) (node (lf 3309863) (lf 108863060230186) (lf 3309863) (lf 3309863))) (node (node (lf 1297071879269629980) (lf 1035913683047989276) (lf 1297071879269629980) (lf 1297071879269629980)) (node (lf 125907840344261) (lf 8412670166292385923136) (lf 125907840344261) (lf 125907840344261)) (node (lf 9076870067985174806694) (lf 1130525563669954602) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 123155771523083)))) (node (node (node (node (lf 155659) (lf 981879282806915083) (lf 155659) (lf 155659)) (node (lf 8265006124671624773776) (lf 1008905284120641580) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 113812943986883) (lf 8855473088855513284672) (lf 113812943986883) (lf 113812943986883)) (node (lf 15906676941) (lf 2056296) (lf 15906676941) (lf 15906676941))) (node (node (lf 1155211) (lf 116557561364538) (lf 1155211) (lf 1155211)) (node (lf 32438613270563) (lf 864790091615698996) (lf 32438613270563) (lf 32438613270563)) (node (lf 7449731147) (lf 1080980466318360660) (lf 7449731147) (lf 7449731147)) (node (lf 2007221) (lf 8781316788803793485836) (lf 2007221) (lf 2007221))) (node (node (lf 46732801122309) (lf 123159530528852) (lf 46732801122309) (lf 46732801122309)) (node (lf 3959857203) (lf 8855301946572114755638) (lf 3959857203) (lf 3959857203)) (node (lf 136904298930377) (lf 1130488177992351752) (lf 136904298930377) (lf 136904298930377)) (node (lf 3260681) (lf 130852219371546) (lf 3260681) (lf 3260681))) (node (node (lf 18143888236565) (lf 7084324429206577840156) (lf 18143888236565) (lf 18143888236565)) (node (lf 11732417493144888000542) (lf 126457259802682) (lf 11732417493144888000542) (lf 11732417493144888000542)) (node (lf 6778806307) (lf 1130511268944838682) (lf 6778806307) (lf 6778806307)) (node (lf 3260743) (lf 13154189380) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1204363) (lf 109963243511860) (lf 1204363) (lf 1204363)) (node (lf 8338730055520019054755) (lf 1008911881190506540) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 972888033719779464) (lf 1080980472224153684) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 7449927759) (lf 1130525565817438282) (lf 7449927759) (lf 7449927759))) (node (node (lf 7527046286980976582794) (lf 109964048203787) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 26391299309604) (lf 1008922876843819060) (lf 26391299309604) (lf 26391299309604)) (node (lf 184725470322766) (lf 1080980466318524500) (lf 184725470322766) (lf 184725470322766)) (node (lf 66528440295513) (lf 7453250294686092181516) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 117110136348821) (lf 9329000534) (lf 117110136348821) (lf 117110136348821)) (node (lf 3557179412) (lf 8486421108292781178934) (lf 3557179412) (lf 3557179412)) (node (lf 122610245066955) (lf 1130485979237498892) (lf 122610245066955) (lf 122610245066955)) (node (lf 3195157) (lf 118758262374436) (lf 3195157) (lf 3195157))) (node (node (lf 121506840682645) (lf 8486322014807327686684) (lf 121506840682645) (lf 121506840682645)) (node (lf 13356277955) (lf 1035947767908483130) (lf 13356277955) (lf 13356277955)) (node (lf 125909316706469) (lf 1130534359092019232) (lf 125909316706469) (lf 125909316706469)) (node (lf 3342681) (lf 1071964470836527172) (lf 3342681) (lf 3342681)))) (node (node (node (lf 4630683653) (lf 1080962875944468532) (lf 4630683653) (lf 4630683653)) (node (lf 11611185285) (lf 8412670155297269645356) (lf 11611185285) (lf 11611185285)) (node (lf 120410282221763) (lf 15034024042) (lf 120410282221763) (lf 120410282221763)) (node (lf 141303419363505) (lf 76974940848136) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 9731940489) (lf 1116998270033264704) (lf 9731940489) (lf 9731940489)) (node (lf 8707709974640019669132) (lf 1080987067951743028) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 48933972254741) (lf 1117024657037197398) (lf 48933972254741) (lf 48933972254741)) (node (lf 2105565) (lf 7453205263087864905748) (lf 2105565) (lf 2105565))) (node (node (lf 10805764233) (lf 125359359090788) (lf 10805764233) (lf 10805764233)) (node (lf 100617327796375) (lf 8486484158687564480566) (lf 100617327796375) (lf 100617327796375)) (node (lf 14832804045) (lf 1130488178797658132) (lf 14832804045) (lf 14832804045)) (node (lf 3178785) (lf 11140923430) (lf 3178785) (lf 3178785))) (node (node (lf 6375596059) (lf 123158725361692) (lf 6375596059) (lf 6375596059)) (node (lf 55530505150469) (lf 1117024657037197370) (lf 55530505150469) (lf 55530505150469)) (node (lf 4353927054535982596134) (lf 1130512369261789222) (lf 4353927054535982596134) (lf 4353927054535982596134)) (lf 94567328481287))) (node (node (node (lf 1237127) (lf 981884783653765174) (lf 1237127) (lf 1237127)) (node (lf 15503515811) (lf 1008906384169156660) (lf 15503515811) (lf 15503515811)) (node (lf 112713566560397) (lf 9150539935839179931724) (lf 112713566560397) (lf 112713566560397)) (node (lf 2007267) (lf 7231889363602151653384) (lf 2007267) (lf 2007267))) (node (node (lf 10403094675) (lf 136352864755832) (lf 10403094675) (lf 10403094675)) (node (lf 1369129474381430828) (lf 981884780365168694) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 52232775720983) (lf 1117018066946818148) (lf 52232775720983) (lf 52232775720983)) (node (lf 17248952545) (lf 87971265249306) (lf 17248952545) (lf 17248952545))) (node (node (lf 50031738740763) (lf 1117018061242564708) (lf 50031738740763) (lf 50031738740763)) (node (lf 12685058205) (lf 9150666024534118629430) (lf 12685058205) (lf 12685058205)) (node (lf 123710025212121) (lf 1130496975025029142) (lf 123710025212121) (lf 123710025212121)) (node (lf 3309867) (lf 130853293113386) (lf 3309867) (lf 3309867))) (node (node (lf 158333969637404) (lf 9150566931048665137180) (lf 158333969637404) (lf 158333969637404)) (node (lf 125907571875973) (lf 9150539929242110165056) (lf 125907571875973) (lf 125907571875973)) (node (lf 66528037642341) (lf 16845766704) (lf 66528037642341) (lf 66528037642341)) (lf 1035913685531148316)))) (node (node (node (node (lf 548883) (lf 1026915282369413164) (lf 548883) (lf 548883)) (node (lf 2886000675) (lf 7527091331768779194412) (lf 2886000675) (lf 2886000675)) (node (lf 927851487757353094) (lf 9150666030031676768320) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 1957999) (lf 138001863278660) (lf 1957999) (lf 1957999))) (node (node (lf 1155085) (lf 15033524282) (lf 1155085) (lf 1155085)) (node (lf 90068884478223274941366282) (lf 109963243077684) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 13893198023) (lf 9150566961834990714964) (lf 13893198023) (lf 13893198023)) (node (lf 8121147479) (lf 7453178237092054122508) (lf 8121147479) (lf 8121147479))) (node (node (lf 12147925139) (lf 116555346771979) (lf 12147925139) (lf 12147925139)) (node (lf 3959840803) (lf 109963377295414) (lf 3959840803) (lf 3959840803)) (node (lf 1117015867454554312) (lf 1130496974085505032) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3195149) (lf 8781650062872800903194) (lf 3195149) (lf 3195149))) (node (node (lf 144131132739452940) (lf 6715425576528734748700) (lf 144131132739452940) (lf 144131132739452940)) (node (lf 106115489988768) (lf 981896874993221690) (lf 106115489988768) (lf 106115489988768)) (node (lf 15369789603) (lf 1130525562596212762) (lf 15369789603) (lf 15369789603)) (node (lf 3195211) (lf 130855172161606) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1597587) (lf 981883684142137396) (lf 1597587) (lf 1597587)) (node (lf 29140078338053) (lf 109962706206764) (lf 29140078338053) (lf 29140078338053)) (node (lf 58829174317131) (lf 125357748158550) (lf 58829174317131) (lf 58829174317131)) (node (lf 131957436235982) (lf 16845176912) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 647215) (lf 105562445103168) (lf 647215) (lf 647215)) (node (lf 97318390292645) (lf 8855392017465150701620) (lf 97318390292645) (lf 97318390292645)) (node (lf 6107603027) (lf 1117012562409111638) (lf 6107603027) (lf 6107603027)) (node (lf 8121024600) (lf 118756651761676) (lf 8121024600) (lf 8121024600))) (node (node (lf 10256632915856606773254) (lf 136348770959446) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 103915996881045) (lf 8412670160794827784246) (lf 103915996881045) (lf 103915996881045)) (node (lf 9224371956933029675210) (lf 1130494775330652172) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3162391) (lf 93469628776486) (lf 3162391) (lf 3162391))) (node (node (lf 8117288054694580748428) (lf 864776894657544220) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 13624729795) (lf 125359358771258) (lf 13624729795) (lf 13624729795)) (node (lf 1099004218327990436) (lf 16845668388) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3318163) (lf 8781650096957661364312) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13221568645) (lf 100064886734902) (lf 13221568645) (lf 13221568645)) (node (lf 15369281669) (lf 123156845740076) (lf 15369281669) (lf 15369281669)) (node (lf 981897982156300426) (lf 125357748207716) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 1153054011731837104) (lf 8191029983444245594120) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 11879456905) (lf 116561655455828) (lf 11879456905) (lf 11879456905)) (node (lf 401455) (lf 8855464075059188760628) (lf 401455) (lf 401455)) (node (lf 48384216432660) (lf 1080987070501879898) (lf 48384216432660) (lf 48384216432660)) (node (lf 2007229) (lf 7453277320681902964756) (lf 2007229) (lf 2007229))) (node (node (lf 14563942549) (lf 15033253899) (lf 14563942549) (lf 14563942549)) (node (lf 135252212596886) (lf 123157516992566) (lf 135252212596886) (lf 135252212596886)) (node (lf 6376087639) (lf 1130496974890811412) (lf 6376087639) (lf 6376087639)) (node (lf 3326241) (lf 8781541983078813581350) (lf 3326241) (lf 3326241))) (node (node (lf 10805829787) (lf 1080973872201596956) (lf 10805829787) (lf 10805829787)) (node (lf 11953940565910645915652) (lf 1026930679088971840) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 135805726941383) (lf 1130525563401519142) (lf 135805726941383) (lf 135805726941383)) (lf 819740903416971292))) (node (node (node (lf 145136138895364) (lf 1026920777309929483) (lf 145136138895364) (lf 145136138895364)) (node (lf 11879637157) (lf 864790088797077556) (lf 11879637157) (lf 11879637157)) (node (lf 990904631520952460) (lf 9150566957436944203852) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 2023651) (lf 8781415865796572561416) (lf 2023651) (lf 2023651))) (node (node (lf 12013723795) (lf 123158993657932) (lf 12013723795) (lf 12013723795)) (node (lf 12953460909) (lf 100062672142390) (lf 12953460909) (lf 12953460909)) (node (lf 4353854988144777773126) (lf 136354475212906) (lf 4353854988144777773126) (lf 4353854988144777773126)) (node (lf 3162371) (lf 91269800181786) (lf 3162371) (lf 3162371))) (node (node (lf 85232590957989897477251082) (lf 1080990363735162982) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 4362559535) (lf 981890277923356730) (lf 4362559535) (lf 4362559535)) (node (lf 141302345490593) (lf 1130512368188047382) (lf 141302345490593) (lf 141302345490593)) (node (lf 3309873) (lf 8781541985277836836906) (lf 3309873) (lf 3309873))) (node (node (lf 12953329823) (lf 1117015863360159772) (lf 12953329823) (lf 12953329823)) (node (lf 125908377182341) (lf 1116998268757917760) (lf 125908377182341) (lf 125908377182341)) (node (lf 1621361844068098148) (lf 1130525564072607792) (lf 1621361844068098148) (lf 1621361844068098148)) (lf 1116978478823964700)))) (node (node (node (node (lf 1138821) (lf 1080958476085461003) (lf 1138821) (lf 1138821)) (node (lf 11208532131) (lf 109962705977388) (lf 11208532131) (lf 11208532131)) (node (lf 1035941177349128326) (lf 1035940077903855692) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 62129856929839) (lf 138001997496390) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 9887797112474035109892) (lf 7114014727) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 11544125578) (lf 109963243241524) (lf 11544125578) (lf 11544125578)) (node (lf 16040714439) (lf 1080987070099226708) (lf 16040714439) (lf 16040714439)) (node (lf 7986798679) (lf 7453205258689818394636) (lf 7986798679) (lf 7986798679))) (node (node (lf 117110136283283) (lf 1080980468130512980) (lf 117110136283283) (lf 117110136283283)) (node (lf 12148170915) (lf 1035937877672640566) (lf 12148170915) (lf 12148170915)) (node (lf 52232909840411) (lf 1130512367248523272) (lf 52232909840411) (lf 52232909840411)) (node (lf 3326221) (lf 8781415878990712094752) (lf 3326221) (lf 3326221))) (node (node (lf 17594132365324) (lf 819740897981153308) (lf 17594132365324) (lf 17594132365324)) (node (lf 140750441808032) (lf 123159530078266) (lf 140750441808032) (lf 140750441808032)) (node (lf 1876069) (lf 1130494776672829472) (lf 1876069) (lf 1876069)) (node (lf 3211601) (lf 130855440597066) (lf 3211601) (lf 3211601)))) (node (node (node (lf 872488965) (lf 1026919680415924276) (lf 872488965) (lf 872488965)) (node (lf 10773348923200854310916) (lf 7822338316140471222316) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 58829979639883) (lf 136352864600150) (lf 58829979639883) (lf 58829979639883)) (node (lf 1974385) (lf 138003608305758) (lf 1974385) (lf 1974385))) (node (node (lf 1302673) (lf 123158188351552) (lf 1302673) (lf 1302673)) (node (lf 97318390243469) (lf 1035926877187522612) (lf 97318390243469) (lf 97318390243469)) (node (lf 14698586323) (lf 136354475212886) (lf 14698586323) (lf 14698586323)) (node (lf 140754200461528) (lf 8781541968785162420236) (lf 140754200461528) (lf 140754200461528))) (node (node (lf 10671546515) (lf 1035947767908483083) (lf 10671546515) (lf 10671546515)) (node (lf 9002857884217955877012) (lf 9150539923744552026166) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9224371956382669815962) (lf 1130511268005314572) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3293463) (lf 7305703377987562766374) (lf 3293463) (lf 3293463))) (node (node (lf 8117414157133615890572) (lf 85769020981276) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 15235375299) (lf 1035953265466703930) (lf 15235375299) (lf 15235375299)) (node (lf 61029942616135) (lf 1103503965503078436) (lf 61029942616135) (lf 61029942616135)) (lf 3228009))) (node (node (node (lf 11074183301) (lf 109963377696822) (lf 11074183301) (lf 11074183301)) (node (lf 8412526040113556504708) (lf 9150611975841031946284) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 44535388921925) (lf 1080990367828803686) (lf 44535388921925) (lf 44535388921925)) (node (lf 974931) (lf 7453178234893030866952) (lf 974931) (lf 974931))) (node (node (lf 1543675923) (lf 15034024075) (lf 1543675923) (lf 1543675923)) (node (lf 7449468971) (lf 1080962874132480052) (lf 7449468971) (lf 7449468971)) (node (lf 121510330671253) (lf 1035947768177016922) (lf 121510330671253) (lf 121510330671253)) (node (lf 9445858999802391134396) (lf 8191048005539336503318) (lf 9445858999802391134396) (lf 9445858999802391134396))) (node (node (lf 972865490509791368) (lf 136354475368568) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 3959840811) (lf 1026920777712959542) (lf 3959840811) (lf 3959840811)) (node (lf 123710025195727) (lf 1130514567077117972) (lf 123710025195727) (lf 123710025195727)) (node (lf 3162407) (lf 96768432144426) (lf 3162407) (lf 3162407))) (node (node (lf 14966579355) (lf 8412670146501176623132) (lf 14966579355) (lf 14966579355)) (node (lf 117111747289283) (lf 1117002671636545600) (lf 117111747289283) (lf 117111747289283)) (node (lf 1108016365720846502) (lf 16845717546) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 918820095219302428))) (node (node (node (lf 1187977) (lf 1080963975456096310) (lf 1187977) (lf 1187977)) (node (lf 96768164659336) (lf 98963160514612) (lf 96768164659336) (lf 96768164659336)) (node (lf 1062970472097415308) (lf 8855464088253328293964) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 2056371) (lf 130851011411976) (lf 2056371) (lf 2056371))) (node (node (lf 7748434236364146507923) (lf 112159515033676) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 132503030833297) (lf 7527136373262611120182) (lf 132503030833297) (lf 132503030833297)) (node (lf 189121973370964) (lf 1117018059967381604) (lf 189121973370964) (lf 189121973370964)) (node (lf 3252619) (lf 93468823470106) (lf 3252619) (lf 3252619))) (node (node (lf 120407060603027) (lf 131948912394251) (lf 120407060603027) (lf 120407060603027)) (node (lf 532535) (lf 105560230330426) (lf 532535) (lf 532535)) (node (lf 1013431976714764448) (lf 137998776467478) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3178821) (lf 972870984980430890) (lf 3178821) (lf 3178821))) (node (node (lf 12953329821) (lf 8855473069064303984668) (lf 12953329821) (lf 12953329821)) (node (lf 8412670170696942895236) (lf 9150566950839874437184) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 58830516477995) (lf 16443293766) (lf 58830516477995) (lf 58830516477995)) (lf 864785695783780396))))))
set_option maxRecDepth 524288 in
private def p38238 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x455e8808718a2ab039c09b515386c60a5263eccdb087a31f28a8c08b0529453e81280ef037d453603281c503ce04dc8a5d0ab0ea545263d291478efa1c7a8a2c76f0f6e1c72871c08f01a60afc87151438416161a8a0c7b70e0544fe81c80cb03be18e489ecd7d22771b946c05033a06601e289cc729017144de187832ea25f1b0c3629118a2570e44897912aa26b44bc5bf513380d240f413190bf1b1144c61388354a25f0e1c1bc8b0c9777177c2f18b57893e18e20c3cb571b1a19fc33a903906ae2bdc0c3837f16fd061e45086c10d921b0c1cd81d7030e08145dd512d96fe44ae1bf8af6a25318fc319512781220a7a5abcb571b194496022807a96af0e1c1bc903901221b24360867f0cea1b0c1ab8b0d0736075c0c3820516ad448e2f586b2a073077481c512181221b0407781a70311447e248848d090e42a46c9509981a24262397c72f0f961c2a88ecd890bfa364a2b3c5671a1d446e36186c50942446632d8638a22f19f433a85e30c79445616982d51b89444e1738286a22312842b4510f8756006a87cc491091a43e2886c0cf21ad40b605f80c320594416882910d1a5a063c698510d832a06446a751059aa2360c0c98d32a1430c3c196462fa14201a43938765017218bc13547698f921da2879d10521e634e2885c03f00ed44263608de31ff63782883c1371add441615682a91b65440e3a991018f8e1c3287fc06921dd43f62fe8dd0a1f71b04247849321f337447fd8dcea1ef019c05c90a7027943d636084f50ada375a854c6c11ff6387a606cc0d0c4242a2879c2a71a6943c65b5862116c943be0208076a1db37442e58e1ca1d71f2c38b5035a06a0bc2874cdcf0b7e3762712c5cb0b823892873c6c11b0e364c2e58ffb1b21439670f90dd1c69438e02d80a8a1c31f2c3b550a5a14a1d8a86fc0692179437624e90b4a1b71c843e48714a1b3017405650d7811e014c05450d58c362f12869c14b0371434636486c700a601540de46f9807e1c1403d82650e12006437c87890811433e24784931c391c1e3c980b90e0e1caa382c75f0ece1be438287090f22427a866c7250171432e16c86c1213636246f08de51a2e124c3228ce1178e05bc37fc0b90e421c9437c86ff0e121e3484fd09f00f5432605c84090e4a431e3e3878ca18b1d9c3db8790a18701a40358dcea183099485fc211054542f610b8264a17742843b2440d875613d420650b9806a0a8a85bc6c1091e124c6f98ffb1be140e60489038a16b1b042b650b39ff6388a858c73b026d42be03b8005026d0bce17980b88ee71c5c3e58772a15b429c05c50a3a14602e2855c7c70e7542a66098629181d429e39d90a58f8e1c92851c72721433fc409b42f38e520bcc3bbc7050eed427e0048408a13b17f46bc509b8112022c6c45097a12e36da84cc08f035a40b284bc2a71bbd42563e48736a127023c0c6818f015201646a9509180ce423e021908d80ee02e4819d0330e11422e3228e068e931f143a44227844e0a8a827d04f0ebd42260e58136a10f068c830508580ee01046b250838f921d7a840c7cb0e8941fe36486c5059a0b4483ec09320f141ee168907984420a8a83bc45d0d823fec7148e3b20e2390c83ac4990ad941ce3e48788a0e3121403581cf20df02e439086f920db1e74254506b8e8a41a63e58722a0cf05cc82dd05b0e8541960f380b920c740cc3a750618d82417e0488186a05f40bc0c8808f1a95417605c872120b71be43a781e8a0b31bfc386807ca0af001403b505584c61cf43e28764a0a704dc03b90518e6e413e3e48708a09b1d44825c7cb0e5d4126049829e9fd702547f550478e7e085c13190458e0a1d9a821c58d0c0141063b380b90e0a1ca281cc6c1207140fe0489038a07b085c131503b8ada390a81cc0f5031540c68188e3aa06f0bbc81ac0b90ee240ce3e48720a0631b0417787710df21c8405c8483090a40a2817c18d031e06446b28d4b205b0164054502b8d82124424690299c523fec719502784aa3212812c6c1204702440c55021893a15b280fc6930d65407633e86750bbd406e181865aa0331a341f2854f09c1405e0b68198a0271a3c8095015896a134a809c31d0675404634486e90d75403e34486e90d711af634486bca01b089401d500b83fa04940dc5009810610c2803c0fb0d0d401634486b8a00708142c34307860e0332800c68b0b661b642704fff896a13427fec021006e0fea7e7c3b71f9d3fee04a8497076e116a642c68f06ce0ce263fcc7f190a17a42f78c86990b322c2f58c8498ff320463f85ed18f91afe37586be9ff31d7c3e487709fef12740f085649feb01cc20b4ff380120014000848509e2101c09c878f1fe31f1439e4fef818a032401d4225844608943434fed80e6125c20b4feb8932116a7f4c6511fcf12840664fe58a9611ea7f1c1db0ac93f8637686be9fbf1a9435e4fdd890612b23d8c7c90f613f6e2a5847e9fb3143c35f4fd78d121afa7eac0d906113f4e3c48fd18f921e72123c117048e00ea7e7c095092e114a2b3cd210a3e349a2b1c68f04aa16ea12ec5670196158a125c25d049600ea7e6c5530dbd3f2e21e8522853b089c14e4fc9887a18127e3c54b0dbd3f1621e8528993f327c27e8cbc9f871a6435a4fc18982130c01d4fbf8d6a19841964fbd8a162a8230ec61d0c3e02e27ddc22704e9) (ReplayFast.packedGroup 6 0x4d442c867f0cea0d748959183234e1d941a482e10382032c03291b50f6e1d9c13485bd0c5218f472151b580ca1cfc8aa476586920b840e0806503b61d948aa51b3842e0d8c8d7c2a505291d9639e87c50eca46228d3cd9703b6360a8c1c34923060de48cfc55715d9462e1bf8aeca2ff0dfc8c14b058d822c141c38b76a2c3155c5ba50af854a40b23bac06522151cde0e090fb231643ec42c8737038201946c380e722aa42bc8a6873b1a6e06340c787c71aaa1dec81687751b8a0b741b1838ea1f70d246e54775854a01948b482bb1b8e36c416b804305de01dc8808774a15f21646c380890e6e0704061819103ce419c3aa83630f8a371438d829f054a00fc04e506781ce02248334dcd83d21d4c441c7c70e1a01f220bc3af082d01f6032807c8e6f0dfc09a8859038201944418dcd1b0e02248aa87370e7a1f243e287090e4e42bc05c90fb222b36c4885c04300ed43ee05f80c300ca01dc01e803f1a6e438c0548dc705764452858c03f22fd42be06586c10cfe19f433a90fb1bb618f41ae9183225610fc6e88ffb0bc5373642c81c1234e37346c590af1b0a0adc8588d88a15f21640e080cb00ca084c82990af05c61edc6cd8767233d37360e091a71b9a01948aa87370f921c248b0910b1a75469e16a9052a2c301940e091550e7a1f143b287370f921c24065916120a601dc1718007008645c48cfc2670b7a18f28bfc191013945c66f582b71b8545860e090b185b6414a84fc63d1bf5220e44186c90d8e079442c81bb1b9b01940e08dcd22aa1cdc3e487090e7a1f143b281c101960194829807705aa0b6c1718007008645c413391690b7a18f46f54dcd90b2070482982d505b6362c8b48d8891071b2436381e510b206ec0c681350382032c06180650d82361c04480e722aa1cdc39e873b0f921f143e387090e4e1d1c0b981751106374422b846f224a3732441c089038219fc33a835d22560ddc21f80b890b3070406580c30d82077c0eb88591106427c8588dd71b3e468c8d38dc5224e0a8c15280350072062422d818d1ba202348b083931b8e45fc8b487c51a6e1c6c04e5161a346079c8a6875522c21f146aa871b2242027469b50b19106075c0ef80cb22ba46bc8d2919f2161469636386c30116023488484f50b06249a858d1af213e220c0eb81df038201948d291b301721c9481987c7000a42c28d9d15d01961b1c36182e51bd618f42ec85831bc213d41c48ba4a34b427c44181c100ca4694002813705ba42b28d8c065211946960e08065234940ce0329032a35f077c705509f83be427c70551ad8196122c2478e231c8646ae2ec863ca35317f4717509f90b2075c0e080cb01860194360909f1b3e43e48d191a71b8a449c15182a5006a00e40c4845b031a374404691a90f961c5c04e8d3722d2371c1c982d7206d46a6391875101720dec0f351a790b2468c87c81c100ca022c8d2c2dd2119468e01f80411a6e44846aa51a180ca449287cc6c121f1427e065909f233f125424384912056467631e85d91c3d1e263c487c90e12466e0328076a3330b946f5509fa13e1e343e38725038201948c7808b05ba02e28cbc39305e94656361913b8d8a196a84fc3431106032c06380c300ca1b0489d909f2322087c13a8e030b7a3fec22d8e0123270e8c20451918196030c03286c11b763fec22d918d1b71463e8ae8ddea13f220c032913b22ba032c06186c1213e378c884918d08b5427e04588830382427a8c6c3a309ea101a89dd15d02d2061c89d85fd1bbd45ee8488db2a2770d0c4418065227645ec2de840d1c261764700517b8196031c13a863d043e370a89dc08d22ba220c0e080cb227618f4046915d00ca16f420685d9213e378289dcdeb213f0b748484883a072077c6be917910b235b48ae8d6f05ba0704032808b01721c943e3878d0e421f24384913b0196019431e85d90b7a427c6bb485983be40e40e08065110646346be82e122f221648bd80b90e4a1f1c3b190bf818640f413190bf1add216681c918d05c2075c6b488830cfe19d4130835d00ca1b24361839d1ae20e4c42c913ea31b220c0e0918b85c2414a8c4c0c3207a098c85f8da0a0a7019485787b70ece098c00a800720a5461e85f8de6a15f0194388873f215d461624a902aa14b429413451838d820de457751819b523fec6d3517f8eaa1cf40e080c300ca1b0409b80dd031245f60c681e891070d2444150638172418c0f6488383ae40e403286c90d8635a4170917d073a45d41c9913f070e220a89fd03903ae35a41c981df1afa45e40e080b90e421f243b882f50c7e44fa8bed03922fa34bc01f81df1afa45e417081c100ca45ec846517da072077c6be917905c20704032917b01721c843e48709224243bc6a6517b8116021c6b791691a5d45e6360848d092235e47fd8d76a2ef123405c5175869235c28b9c0e70396022c1b1834902e645548558746a0d3006c05c90690df51dbe3db876ea2e336d483e8ddca2df45bc6cd42b784420ada8b7c3631bd545b622d8df28f071f1c3c1516b8efa1e4a8b4c08f05720a7a8b3d0db017145963e591638e4602e2835c363017241ac0b94fd1817212bc7e88720a2c3038406f8d87207235b28afc3631bb945760498226856f024c15b82a0a2b7440c0f351598cfa19d45dd4d5386c605ca696c03f0082354c69690e31ab1)) (q (ReplayFast.packedGroup 6 0x1f2c3b586ff1be23fec6f991ab1bf617f45d8821d85361b84290821c981b0b741b18017003205e4220829a8dff21640fd915d21360bcc6ee82dd0382019405c87250f8e1e3406580c30d8237e437f840907460eac8b646ff819616f42df909e85e7032c36186c522320bca24ac0650dfd0bce60681fb22ba0b5c17988592136070403286c90d86384c1a580b920561c946c18da1073a1f1c1b18b7f0f1a17f424a434b891e0d2a815c1db1c261b947054c0d83f6457416b82f310b2426c0e080cb018601943608c0d1b3636bc8b781d903b6360472180e7205602e439187250f961f1c3a2878d02f2147c7198ffb08b646347144c0d80ca21640fd82f322ba0b5c84d81c1181a45342fe834b01721c943e3878d092b0d2c06580c300ca1b043728629092a076c6d48ffb08b6464c6d344958196030c03286c11c5e3fec22d91931c450d2e3609181092a447a1a3c34b068e19a2606d09b030e30348a6cda1226b076c818c6e51bcd30360e086c106c61b843728c0d20621dac3e587230172460488fc49303b642c287ccffb1c5d40c636186c505320bb43298bca981b1b045d8848f0a4202e439187cb0ed60a6c10ec21d043619a2312c4f521ed0bce1c9919503f6032c31c86c30d9207941ce82f3181a457416b885921360704032903110b207ec8ae909b038201943129036981b0bb4065863903f6457442c90f916fe44d48b78271181943e606586390c36384a179c6c30d9207940fd80cb232a18e41ce915d10b21b04179839317fa2e0460982931bd63624372817102da0e1c6f381e1229a35ba179c1fb22ba032c8ca863905ae1b0c36481e5073a21640e080650726426c1798b81182618b48b750cfa19e38a42458e32a17f1c8405c438f800e01ea0fdd11f10b2361c04490bf038201941c78dd721f202e439087c90f3a032c0fd86390c7e12bc6e9511fa17e032c0fd863d0b7a0e3c42c8065223e365c0449187233f032c31e86c10cfa19d42f18e351ff6120c7175187838202e439287c70ec6030c39b90bd230d447e85f80cb03f618f42de88590382030c03286c1233e447c8da82a30072084422d8737011a364a8dad09b1b12469e10b8736a33f022485f80cb03f618f42de81c101860194360867d0cea178c2028ffb233e0844003821705464424246908ca33f1cdc2439183891a38aa8bcc363175942fe17080cb03f618e406182dd05ae37146e38ff985f60a7a0fdc1fb0e530b941708dda83f707ec0ec838f10b2070406180650e52376c6cd8daf1c8640ac04480b90e421f243848ff91bd642ce15182212216370a7fcc8591b3602240e08065205602e439187cb0ed61d1406580bf01861b041b18217052a0a9481781770a3e38cc7fd84571c5211748388e3a8e530e3c42c86c10dca375c6cb8ff91bce0d8c394848f092642c68598e2e8e533fe46f3821710b2365c04481c10196030c03286c101721c8c39287cb0f8e1dac3c6829b0bfa38bc7fd845b1c460e8c3944ff990b2365c04481c10196030c03286c1054600e4110845b1b8238bc021848f21191ca62e58408868b0d14334461d8bfa2ec20fdc38f03f621640e080c300ca359c6b68d7d011218748bc87291ade0a8c01c8ff91b020b8c39b80cb018e16f42e5841f1aed3fe60fd88591ace0e3c6be80c301961ca46b78d6d053e45e430e80890382019431e86390b7a1cdc16a82fb1ae11ca60fd838f1afa45e46b6861d10b2359c04481c10196019416d87291b021dee31e87658b7a1cde82082648e5307ec1c786e51af918ae6c086c10cfa19d414d8bc50ed6179c3e58ffb0e4635e424780b8871f07ec0f08d6d0c3a21646b3808905c219fc33a835d0382032c03286c10cfa0e3c895917f0c56360431e85bd04ca178c6bd87671ff61edc6bc87290e3b120c05c462b8c3a21646b3808905c20704032862b0ece1edc39480b9087e122424990a91af118ae17082650b8235fa1c7c1fb03c235b430e88591ace022417081db0cfe19d41ae81c101960194360838f04ca16f4315863d1ae236042e58d771ff635e424780b90e421c8c3e487cb0e2a1dac39b8d6f06c617f414d462b8c3a21646b380890382019436486c305ce0e7489a8ff91b0218ac8da461d8186084410b82a31add0e3e03281fb03c221646b38d6d03b60e3c04482e10cfe19d41ae81c101961b2436187670ebe1edc3e487290ee21c748ba839d05ea44d431f861d0c72360238ec1e103f621646b380891ada0b840e080650ece1edc39480b90ec61f1c3b6871d01961b0433e86750e6e35bc10b8363053618b46c0863d0bc635ec7fd84831af11cde42c81e11ace02240ed8d6901860a7c8b482a5216234ba1c7c08905c2070406580c30d8242fc3b387630f6e1f1c394877b01720e3c1b18d6f054600e422d8d79090635ea0fdc67f0cea04d439b8dcb23060d241ae91a70eca04d442c81e31c16039c1a482e10196030c032919f06c607ec13482630b7a084431e82a30e7f1b946f541fb83821b043b387b70e7e04f42ab8b0503f62d2a8c0c6c1091e124c8c0476586921d948d3c2e110b2030c8d391330ece1edc394871110b207040328d95090e02e4001807aa33f1b048cf8aeea36b0b8c03280b90e421c943e487c70ee21d8c17a82650c7e18642de8c0c9ff30b54065863d0c7216f431f82651ff20bd28c1cdcb0e6e) (q (ReplayFast.packedGroup 6 0xd2c7008ffb1aa6416c849c6e51c5d416e1b1821d8bfa0872814cd7d0a3e35e26a9ce430a3e385a1a5c85903f6457484d80cb1a5a02dc81681c100ca076c88580b90e421f243ce80c30d8218e48d5863f1c46387c28f84ab2126387205bcd2d03f6070406586c12052078405b902d1aa642742fd8ffb23560d8c6d390670695369e6c0848f1af117ee0f08d2d10b207ec8ae909b0382369c82d85faa13b45746f091ab20b140b616e915d1bc246ac88f4d53816e40a40f08d2d10b207ec8ae909b0382032c03286c101721c8c3e587450ed617ec7fd91ab0e1a354c0b9801501ce0a6c84e8d809aa740a405b83630e1b1c943e3873b0e421f243a781fb22ba44946d045fb9aee37840738d52816f05b42fd80b71a661c341a5c34b1b5d1c360fd915d1a5a416405b816d031a0bcc42c909b00ca063c0c8914d0912123c8548d5f1a86438c8168dbb054a010c10a82950eda1f1c3868078a29b385c89ec4831c7542463e386fca0b344242478dea9a6734b4179885903f6457484d80cb00ca46ac6f0913520b21db22fdd02903c207ec8ae9091223e40a40f0909102da063469682f310b207ec8ae909b038202fc06180650d8202e439087230e4a1f243e587c70e121d3c3a2876b0f2e1cec85b91351ff617ec6d78da9181a17f4222829908ba026c15280af1a6517ee0b5816d031a078469682f310b207ec8ae909b038201940c78191227a47048aa84bb03da45348bd85fb068d45ee42c81fb22ba426c032838f053545361a18e17225617fc1a3513d9a9a34bc87191c2a26b06346d3818f032235746a090e3205a46bc6dc50b790b207ec8ae909b0382019405c87250f8e1cec39087c90e9e0bcc6b78deb229a438c8bd5091831a34b4179885903f6457484d81c1019646ac6d38d771bc2064416e8d4121c642446dc502983f634b4885915d1a7e216484d81c100ca1b041b182dd017242dc39087230f921f2c3ce87450ed636cc0b98015053640a47118e431ff646a2814cd2d2051442e06586c12216461471191ad21f1442e8d58e23090e387a85bc18d03f645746968d3f05ba0d8c42c909b0382019436080b90e421c8c3e487cb0f3a1dac6d990291c46390c6d68ffb031e06447178d631a8e17f481682a5053140a628f86e51c2f1b048144db39a5a07ec0658dab8c7246ac31f84af1c3d34fe884851f1bcd34b670b8dab05e621640fd915d21360704032911f01721c8c3e587450ed636cc69681d903b6370c69f90b702e642bc00a80e101ce0a546a682a504ee42646b582ab1a5d42de0fd915d10b245bc1b191349b87426c6e1817901ce44f26e1d16f06c640c269fc18d10b207ec8ae909b1c2e07040328dab223e02e46d98d2d03b6076439287c70f1a1c8c3e5876b0e8a0bcc0b690af1a7e42dc13b910b22da0a9414a8dc3042a35aa8b6c0cb017e030c36386c10d8a02a4057802500ba116c23a510ba32a1b946a550b7812e064c8ca86e51ac934fe0e081fb10b2457484d82f31c2e36ac88f8065017236cc69681d903b642bc88c87250f8e1e3439187cb0ed6032c06186c70d821b1413b90b72376470c8de8dc3054a40b469f91b908f5370e42c81fb22ba426c14a8299042a370c6e085fd232142de01f91c4a15f40c46f54db39b56216406580c30d82464c22d90b70762363a696c85903f6457484d8e17038201946d5911f01721c943e3873b0e421f243a78d2d1b6637ac8b68da09b6734b442c81fb22ba426c70b81c100ca36ac88f80b90e461f2c3b5874506c636cc0b9509388ba115a69acda1031e355a696cd2d10b207ec8ae909b1c2e07040328dab223e02e439187cb0ed61d1469a836302f236ce00a8295054a424a69ac18d10b207ec8ae909b1c2e07040328dab223e02e439087c90e120bcc6d081911a72438c8858db29a5b063442c81fb22ba426c70b81c100ca36ac88f80b90e461f2c3b582f305ce05b48db91bf238a001c0218d2d1b6634d48578294a38b21640fd915d2136385c0e080651b56447c84651c39ade34bc6b5902d235f08548d751c180ca04e28dfc1911b42367410a82ab052946f606580bf01861b0422b80ab1a86147c6a351bb83f645746d5911f1c2e216484d81c100c2016488c8d3ea3730ec422d51b784ee07ea849c85903f6457484d8e17038201946d5911f01721c8c3e587450e421f2438482f3017e09dc03d8005007e010c0b98d9d212634d288cc06522314666032803d00f546566be8d631a8e039c0c98172a32707ec8ae8859231b061c88e8d9aa30f17f422451818dca38ca8b6d031224b21640fd915d1b1207040329124a29b07ec8ae8da110b236240e080651a7206443728de7224b07846b7915520ce0dd40f3511f85ba466288cc0b9216f1c843e487092341427e8928d8e9c2f36ac24984851c7536ae20282f303f6457442c81c10196030c03a86c70cda1b0433e86c5213e124424584851c6a37946ca8e371c56076c0f0845708b636ac6bd83b106c610b42d98e1708fe419c5c6818d0b4a438c6de509f80ca030c06581c103f6457442c909b0c7a16f481586390c7e12bc6f282dd092940ae36087a10f4a1f1c3be878d0e56102405c83a307560b746c1c45b1bc51bfe88087a085e70bcc06586c30d8a1bfc85b91191bf51bfe0fd915d05e6377416e88591b160d8c84d81c10196019436080b90e46) (ReplayFast.packedGroup 6 0x37148d491ada04237828d4c5cb20ce3792113c02722f602dc1139195a1ba433a113cdeb0126089c39481cd0112019405c87210f921c24859c09300ca42ca8c9c7210f921c243ba9170a0a70d248295191a32238742418e1ea323122c2428e2aa3030b5c1708dc6a18301946e78de1012643028bdc6c1016e43628aac6c121b312842b6473f81ce05ae1a490f6804f009c39f816b221643628a6c217226b172c39b510b811207341b1910aa21f1b0c36286450cae18a45e5510b8d823fec7218e2309260b7c03280b90e421f2439287c70f1a1c8c3e5876b0f3a38d48858da70b7e38fa885c2df012a1b041d1801908b20a6c22e861b09554366013873f1c861b040b58ffb1c46124c04a80891bce089c6eb82e30b9607343608ffb092a388a5e2c5bf1789416e6eb8e430cfa19d471185e7068b172c5e2416b8e7e38bc013873f1c86123c0448065039a0b9405c87230f961dac0b5915d20b6379a0b5c0270e7e390c2478089039a019417280b90e461f2c3b58dd702d6379c2fe8363042e0a6a0b5c73f1bae009c721848f0112073403282e5017214840b58df7068a190c71f45c98bf219a22e2c6a30cd10d1604982e501721c943e38763206a0a9415082110e6e098c2e485c5068905ae04987230f961bec39087c90e2a1cfc044806522d20a7c1518d47054a084401f908f013a10e40b5801aa0e3191c7234fd38dca38ea39fc0271fa61cfc0e780890dca0b748c2806501721c8439287c90f8e1e743c686c11ff638a48c28e3b00ca41c285bc5c31c8d41c604a86c10aae101c25483a308ba116239fc02720e2457439f509d8b7e37a2838c0270e523f4c3729070a11f00fc05050778b961252838c095011202dc3608deb054600e483b84589fa7009c28f91809c6316fc71841718b92171433440278d8205c401380951ff6126c22b845b1c4611741d18e35090a18e431e863f0b7a12ac7e98da69a87122c24a402782e238d40138d431bce07340b88e191c5d419e24180650756102270cc63d0b7a120c044806505ba02e439187250f961f1c3a2876b0f1a1d8c6068da71c4646ac85e8dd69b4f01942044d438c7202dc36186c501260a7c151802b019a0bfc32d402782e238bc71a8171093e388c1d580c1018a120c013808900ca07346998de705ba02e439087230e4a1f243e587c70f3a1dac3c684090b7a18d431f84ab08ba10f422f8461053238646a382a521b134ce03282270546375c11082e1211e3702395c0b90e421f241c7c79d095505c605b86c70d821b140b880950936115c22d802d1a6505c60b882dd1b4e147c0e78027011201948148e2b01ce121c05c87210e461f243e587090f3a1d143b5817320ce0314060838f1a860a520b8c51f039e022436081710e56025424d802d08b5369e0378027016e1b1c36086c50e560b746d380950936115c22d8d33819a0ec4699847e9b4f147c0e7808900ca38ac24380b90e421f243ce8da720cf18e431f9059890e12ba6d3c0890a3e38ac0e78065090e02e439187cb0ed61d1439087c90f3a1c2406280c1071e0a546a1905702e50e3e032838e9a87063436386c5054a350c05480af00ba11d26a1ce2b090e350c04d84a88e57147c0e7808902e236ec395910882e338ac243870c804f05bc0b880271b4d360e31f82f49a67034c89740278a3e1b041b18d330056009c01680c90546360a6d3c08906c6379c04982271b760a8c6eb8e2f042208841708dc1008638d403284830e6e02e42de87230c7a1f2c24f86fb221e388a699c51f02de02241b18d331a7e024c11382a30422369c6ddc093054600e4360849b08b5369e0328e1d1c56374424f848705c21dea699c36302de1caa42cc0d101991cae248851f011202dc36386c10d8a1c3404a849b08ae116c22e8039076211fc39588591a5b0a8c6f24859811241c2395c2d7019a0a8c0698ddc8e1b01946f18093044e0a8c6e8822105c2423c6dd45fb9c8613d46c042f39c761b9471a41fba12638ca05bc1fb10b2032c3608d2d016e36447fd91ab232502de696885903f6457484d81c10196019405b82f303b2076c816910b01721c8c3e587450ed61e5c2fd91ab0d8217ec7fd90af226a45546c045fb9aee45546f042f3816e34b442c81fb22ba426c0e080cb00ca1b0439581e1205a34cc17985fb1ff61c3482c87450f961c8c05c8da706c62ec4833862d1b5d41661b181768e1b032c0fd8d2d205a21648ae909b0382019482c870d01710bce69980b71a5a1b040c6909d05e60d8c5d8862d22990bce0c6909d1a66032c0fd8d2d0e5640b40f080b705e621648ae909b038202fc03286c101721c8c3e587450ed61e5c6d990b71ff644d689a915581ce0d8c0bc51359af230348c350b786c644d284ecd33019607ec696872b205a07848ae9059216d34ce06581fb1a5a1cac816915d235637842fd83631a651cae0fd872b019634b4816472b8e5607ec1798d2d221602dc42c915d21360704032909d0171449603290a9801201ea84ec7230f961dac3a2909b038242740bb8363215d42760e080bf215e36cc3608363226a2ec47fd86e5235136ce6d7902f06c60a940bc801505291cae0fd8d2d221621648ae909b0382032c0328db30f4a1df4816834b8e5602e205bcd2d10b207ec8ae909b0382032c03286c1016e076c8168d3f221602e439187cb0ed6)))) (q (q (ReplayFast.packedGroup 6 0x3ac0748668a24b0734016808900ca126c24f8e2b1ba6387c1d582e101721c943e3878d081238de2e18e36a0ef1e2c224c7cb0f2d00b601680b708921204242848909061d6470b4449805a02dc36084490ad9385604a84568e1b0d8c44a4449839a00b4013808900ca127425084990e5202e439087230f921f2c3ce87970892373c6e88ddb0756451c25444498112073403280b90e461f2c3cb876b0e421f2438484a1093a1264013870d1c3a112489284428e1b02240e6806501721c8c3e587450e421f243848027236602240e68065017241dc8c9402d805a1c34699c6c1090e120c858470d8e1a00b48d787291b8602240e6806501721c8c3e587450e421f2438481cd004e02240328e151a6646ce1b19057a0ae05e2699c6c11ff61c8c3e58797004e02246999192a35f073404480b700ca445c31c863d00e618fc2de82ff235e371416e8fd0a35f073404482e11c37019405c87210f921c2403d80070e6d0bfe049829f05fe0332699c6e51c5e379c221916908c2351a386c02d00ca009c38684810112073439480b91a66370a606c7230f961dac3a281cd0112385c8c98c0d1c3545e66eb8e3f8dca376a699c6c11ff61c8c3e587971c2a386c37281cd0902031401380891a65386e39187cb0f2e1d140e684810182031401380891c2e464c221836308ba117c23081771c36352c0c6805d015534ce6998e2f230e379a70ac7210f921c248924dc39c461b94714470d839a120406280890936127c70e8dcf05c202e439087230f921f2c38a87450ed61e5c2248443001230346f09169053e350415280a088930b8406080c50112117422f84611c2a35048b4805d1bc246cc056402d880a1c3488b8729090a022405b80650d82073405c844901b2370c04a845b005a03326e1c7250f8e1e3439187cb0f2e101424280270112370c6d38e3f21da172c2219147a30e1184854cdc522d234da71fc7250f8e1e342428dc31b4e375685b8dda9b870eac0fd4449890a101488b87250f8e1e3439187cb0f2e1c843e4879d0e121b046aa8449012a115c22d845d074612ac3108da6889312142028027011244946d390ed089218642574d558d861b1c2c180270d8245e48c9470d890a022403281cd0e1a1ca405c87210e461c943e487cb0f8e1c243a2878d1baa370c71f814900f200240208da71aca172c6aa4e3f8192009c05b91da9b8702240e6806501721c8c3e58745018a009c0b48dc30bf634cc15184f5042246bc6b64dd58e4a1f1c3c687210f921c242428c7580ca42a2386c1cd090a02240328c750e1a38fc05c82e11bae13d42768d6d02a2375271fc49b090a34d639087230e4a1f243e587c70f3a1d143c691d71b4e1e4e2de86350c7e12ba386c49b039a0314242808900ca34d405c82dd05c21c346e283ab22d20a7c2038d37054a1e4c2309147211d34d603287230e4a1f2c3e387450f1a475c2034c758936073424280270112019436386c10d861b142c18d3501720b74170870d1b8a45a423d8d3708c231d269ac49b0192121401380b700ca19fc33a87230e4a1f2c3e387450f1a475c2038da71a6a35fe6bf85c31bae13d46b64d7f9c7e13d46bf51dd8192476e33f86751a6b34d48ecc355028d34d60e680c5011200d406e80ed054605e40ba83631a69475e0e680270112005c1d5817906c61c328eac0b9214e04e28e9c3a30756474471550a9a152101a8e8c6c1239f025422d51cd8c7e188488a51cba22a18845e551c98e4a1f1c3c687210f921e7483385cb1b8e471e32284aea22b43545e350cba22a0b641718dc69737019403a8ddd1b8a172c8654b998d8e1b1404b846108f62e6c3148b98a38b00fc230809f23871c5c3e5879f095146fe1a491bd8bfa2bda872c55521c946ee24e8e1ea37301c4066421d9bd645a46a541718ed60872013c6c1004e02dc83a8170a16b0254360845b076200b422b86c5019a034c7ed4171804e02dc3608171090215b2718c39316fd1d6633e86750c7a43742f1417182e20b740e68027011202dc03286c101721c8c3e5876b1c6242d410e8758a35b469c2b6476580ca1d9239fc1cd01121cfa3bdc0650ef5469e24e84a11c5138c60b882dd0112073403280b90e461f2c3b590b5043a02240e6806501721c943e3878d0e421f2438491251c62369a10ec36305ba022410e51998dc219a28cad0ed234d42d60b882dd0112073403280b90e421f243ce8027216a38cc25086390c7e12bc71550b582e20b7404481cd00ca02e439187cb0ed61c843e4879d0e120d8c01380b70d8242d4254845d087a11848cc88a1053215b415280c1094202b46a550b5816e1b042b68227894238ea0b8c027044e05c24e1c3931385089e36080b720e905c601380b722f6465411382e5039a009c04480b700ca1b0405c87250f8e1e340b8915d1bc636e48d6509d816e42d26dcd15d1bca42748334171844e009c05b86c1235246e40b88759a04238720b8c027039a02243ac852102e11d6605b86c12042373a0b8c2e500ca02e404980b70d820a7c15182a50422088481087250f8e1d8c39087c90eb20b940328db9008608f41328263061a05c28dcc2e5039a44560448065017246e404987210f921c2403282a3044244528dcc09300ca172c8dbc2a304221cda8d7c065226946a61728089039a019405c87250f8e1e3405b86c11bc6) (q (ReplayFast.packedGroup 6 0xb8404982a3053e073410882a521691e5e0168df501d303a42428489090634cc8bd8e1685eb0d8c1a48aee81d303a45cd8027016e1b046f882f522ba1e5c372902a8f2f03a417a915d223e022403281cd01721c8c3e587450e421f2438481691c7d0bd60e680e90e52022403280b90e421f243b88ce3005a1b0c3628657004e1b043cb864517660de417a47979fa6024c07487290112019405c87210f921c245cd8ce31c2e376c03d808900ca02e439187cb0f2e1d14013803d00120014003803f088605d485a8d4b08ba063415280b09fa703a439486c11be202dc2b690569be3338c0748df122ba447c0e6808900ca02e439187cb0e8a1c843e4870922ba00b436186c501d2195c5cd802702d2430424e8fd2a1831b047148de10c8a0d8c5d94df1839a03a46718729004e2e6c074802d0d861b1432b8df1093a031482b82a3053e08441529179216b022403280b90e4a1f1c3b18027206e098c1a1917ea0af022403280b90e461f2c3a287210f921c240748b9b004e05a47e9c61d0dca38fe8b78fd29be319f433a8e290bce415a671c02d01d22e6c6f88dfb1c7e42746714e3f805a127467140e9973600b4013808900ca1b0471f90b522ba44bc16b84a10936127c0e68e1d1c4603a46f050b5805a1b0c362865b173638fc31c802701120194062849f039a373c17080b90e421c943e487c70ee21d8c85a85bd0c6a18fc81a82f5054a45fc14f8343207a378285acdcf00ca42f48604e3f805a37c424f912e973707345cd90b522ba447c044806501721c8c3e587450e421f243ce8709004e00b436186c50cae38fc81691c71bd542d65cd808900ca1ca485a81cd017142d639087c921671c2403e50578c8a33826d3cdfb19c71b946fb4b9b805a44bc0e68027005a2e6c8ae8da7223e022403280b90e421c8c39287c90f961f1c38487450f1a338c816c3631fa7009c044806520ad38fe360915f1bf62ec470cc61b1765338e36186c50cae1b046ee8deb0c8a338c37286291bce419c24c8de29b4f07346d34dc39bee13d46b84da7893600b404480650d861b146e182dd1b4d370e24d8b9b22ba00b404480650d861b146ee82d71b4d2e6e0e68b9a99c31b04671862919c12e6e0168dc30e522e6c145808900ca02e420286750cfa179c36186c50cae38fc70c8dd71bb612641b191c921da445271fc28b0e5238fc70cc08900ca02e439187cb0e8a1c843e48709004e05a470d807b0b9600148b78178973700b40b48dc31736022403280b90e421f2438490cb21652e6e20286750cfa179c36186c50cae2e6c6f54dc3839a370a3c9c0b90e4a1f1c3c687210f921e743c990669b87126c016808900ca1b0c36291811b4f02e46d38db98b7a2e2632d8634805b02dc016915d171212046068db9233a461401380b721ca18726dccc0d0902122c24886c11c6a38ac85a8568981b120436084850912120c6998e170ad246ac85a8e1c971307346068b89005a45740138db9233a3f4c8c14db9a37636ac6dc86e50c3936e671d8dab893e387a606cb89005a45740448065181a36ac88f80b922160224016915d171230347e98dab80ca18f46f285bd23a60b748644c0d971200b48ae808900ca30346aa911f01721c8c3e5879717123554016915d004e02246dc8e190932089c87c8e2a9aab128471a4c0d971200b48ae802700ca30345c48fd2981b0224360849b1c56370c6f240e986c603a25c4c1cd181a00b40448065171240b405c87210f921e746aa8dab2307457401380b70d8240ae2b6861d8d82388c6f38e431ff60d8c30e8e2e9aab02240328c0d005a2e2481680b90e421f243ce8d55181a36ac0164b89981a00b48ae808900ca40ac5c4911f0172442e39187cb0f2e00b48ae80b70d8215b470cc0270112390c6f3910b21f238ba5c4c405005a457484e802700ea1b046f38e1906c62e24717502b805a457404480652056447c05c8d55981a00b48ae8071004e05a405b86c11aaa036406688950dca45ba6aac5550dca35528a3c46111e940ae0168c0d0c7a16f431c863f22ba01c40138089016e0194360902b01b2033404a88951b4e0e2405c502b8aaa009c04480650d8e1b0c2c1902a971322545c4845708b644961ec842ca0571b04257893b205543e61d59186a14b1b045d64d3589ea04e2606c1cd005a457469a911f0112019405c90a5004e1b0436186c5181a1b9487c83631762186c3288bb2a1f3379c24e8de0a14b0734016915d1a6a447c044806501721c8c3e587450e421f2438490a5004e46cc6dcd15d1bce126439287c70f1a45748c98db91bc5429669a808900ca02e439187cb0e8a1c843e48709004e46cc37291929a6b00b48ae80270112019436084a10936127c0e68d351bc2388c70e8dc386c60b74074cbb1017217fc37187230f961d1407481789a6b02240328d3501720b748c7802c9a6b126c69a4da78e4a1f1c3c687230f961d148eb8da699bf0c0c31c4bfba14a02e2075c2db207900b601680b70d8203ac240856d0d822fec8c28e430926123c87c8dc297f7120436091171ff6460c71a40eb81d600b484e80270d8219f433a80c5093a128424c82272376374c71585e70b96337c5d785fd06f2186c8d48bfb19c21dee17e829e81d70734044802d01d60bcc05b91170c7201cc17f8dd31bca0b8410b877a81d700b489282f281d3) (ReplayFast.packedGroup 6 0x115c1c7416b8d82024405b818b01ba40e40138d451b0217ec0b58dda88af1b2436386c108ad34b6013918c87130e246be8227818a009c0c380b70d82089c24c8d951c56062c2fe80351a5935f603c82f30713031403c8027016e1b041c48d7d1a8a3f4c8ae911f1c32062c077915d223e009c6a28481030e0194857808b01721c843e48709205617f4074c6e501d140ae03290849fa7009c1c48d7d1a8a01e43948fd29afb03140138187016e469c86e84991afa17f470e4fd38902031405b80650d82386481c818b006a03741518d83086a3fec8848dcf1aee022c71fc3492145360e2408027030e01946c1808b01721c943e3873b1c6e17f46e88d551af138de0328d811aaa376a6c1c481018a01946c18dc51ade02341a480b9214e441a70cc481018a009c0c380650d8236446cd8ffb223a364c15b9169053e02346c28d31054a02e4021846121b602825d9c481018a01945d98d831b57357c6ccc08b0eb3010484643898cea01e41c490390c5e032436080c5016e062c01a867d080a17746cc462f818a1b0405b818b006a0a8c06e9039004e061c3ac84990c5e35fe0e88d811af2338e2fe8d6e8c5f447c2408027030e019431786f9011602e439287c70e76338c03285cb1b0235561a481368c5f12040628065176638cc6e88d830c5e35e23acc405018a1b0405b818b006a0a8c88f80370902009c0328d450946116422e8759215d2e8e6d790871a9518be0458217069218ba3acc08b20dd1be66f585cb1b890e2601381871b361be48ae83888df3009c6cd82e50902061c6c385cb0df20e2688e849907111be6013806522d21be4698438f804e366c1c4c6e51b2d01e601380b70d921b1c36083890eb20e2403c8027016e1cf45d1838f222e355486e8d32871f0e3c31c4d55871218e431e85bd00f2009c05b80650cfe19d488b807321ba0bfc1838d45005a0d7481c8d8705c246d25d1c639080a0e3c88b473d8d8e1b043628091011e0254698847b228e364a1c7c0b7060a46e21c4c079004e02dc36080c50902126c2508d451afe0e3c6ca8d551c5640e40c5808d1af6037427a8ba307121cf26bfc0270942351424f8481018a01946be808b05ba02e439087c90e1238fa1c7c0270942351424d8481018a01e405b86c1071e360c6c98e2f01160b7481c818b1af2037427a8ba30e7b0e1c87b438f9afe457401384a11a8a120406480c5016e0194360838f2072062c01a80dd1b3216f48338bb30f1e0b743e28de71ade1cf469a4d998cfe19d41ab8274871f35fc8ae80270942351424080c1018a362416e838f1766117422f84610b7a363c698863500ba0bec0564d7f804e12846a2849b0902031405b86c11afe37446c18d931c5e0b840458daa9aff009c2508d450902031405b86c11b3240e40c58035054635fc6f8c2dd05c237126bfc3ab011a01945d980b90e4a1f1c3c68d7f080d366601384a11a8a12046c382e1176635862e18d9880f3009c05b86c90d8e1b0470c80790eb3365422bc09120c2062c01480ef1be2033203cce19004e02dc36486c70d82115c03c91ab1b220244830818b237203bc6f840798d82386488b8ffb08ae18e431e85bd00f20b740458027016e01943ac8d451a6602e439087c90f3a358470d8dd09ac318fc0138187087a3f7222bce190c7218fc03c82dd0116009c03286c1090a42746a280b91ac21c843e4879d20b212ac6cb8e2f08ba024422b4e19804e12846a2849f09361204062807905ba022c05b80650d8202e439087250f921f1c384873b1c7e38dc6ca8d552072062c70c8d7a9c7f009c05b80650d8236440c580ef21de357271bc027016e01943608d611b2638bc81c818b1af2386606e8d349b5740e40c58d7901ba30361a4862480f3009c05b86c90d8e1b046d5915d1bca3624606809120c2062c0778079237237c606980d9037d01e60138d89207235bc3608091016e062c0778d570082061c032849b0942127c6c18de71afa110427a8079080e36f683987089b57009c05b8dab222e18f431c8073080a16f417f91091bca3714046848305c243746a28e1a9b57009c062849b0942127c6d58d7d1b063514170808d0902009c03280b90e4a1f1c3c68d611b2a355471b9039081a35ea6bec027016e1b046c88d7d1bc136ae01380b70d82361c6be8dc49b07009c05b86c11b26378c6bed0b9031535860138187087a0e3a6a2c1d103aa35f481c8d96871f02340328bb3017216f439086350f9218fc1c74bb380ca023438390669737376c85b8e28960b42043c5479787262dda016d17f1609009e016802681d31b048584027804e03a43608e3b0926123c70f8ffb1c5500b6013802d0c67120489740278c661e5c074802d004e0d8c3608bb10d861b1432b8e191c7518ce319915d01d237923cbc0e9039a022403287970c660b5c05c87230f961dac3a28b9b01d200b401380890d820d8c44a817902ee0054070818d052a0a9415482a71ac235146de912f00be03040544b9ba2ba3792319c1cd01120194319872901721c8439187c90f961c243a28bb31735338e87e8dda97670734816476585420a9481a463381d20734044806517360b7405c87250f8e1d8c39087c90ee22ecc6d58797004e374c10b903d0eca0d0c319917f1b052ece5cd82dd01d202240328dd3042e073471b873697371e5c0748dd31bca))) (q (ReplayFast.packedGroup 6 0x19f433a8d151a4234ac1b185fd1762159c86e85e7068a347a03ccddf00de004403c80d9016e445c06690dd029e343c00886c10ace1c3205bc079002202dc0a78d0e816f128403c80111c0602dc0a78d26816f01e405b8dde85e7178c31a40b78a3e128436386c10d860d8c5d681510af901e60378df100221b1c36186c5016e061c6c98d0f1b2a035c03c9117019a4374047873d0b0611ec21e88f6816f377c05b91170d861b1c86e858300de0044179856701ae0d8c44b80cc85e71b0c36390dd0b0609a61b190a4816f37c403c407b86c61b0c36385830a3e429203cc49f21861284240909b017201e403d80b71b1a1284113c343005a380c0b5c51f1c1502de240849f218602e439287c70ec6031405b91331b0d02de240849f218602e439287c70ec6128433f867506aa40f46e88dd70a3e00b203dc30322b218d203cc7230f961d146f18d891bce147c8ee403d8f8a1cca013c4a1222d004603c8027016e1b0401e801122ba350c113807b0d823fec04a8435004e02dc0b58e171b22062c01b845b093203a20b5c6c1012a02dc032826902d6062c01b80dd01de116c22c8481093211746d382f3071e02e404580871ade379c69c908723490e3e03287210e4a1f243e3879d0e760e3c6bd8d351c690e3e32284aa85e701946f58d991ac905ae01380b700ca1b046b3909b1b36124c05c87250f8e1e340b591d10746101c27a856d1b2d09a601380652072426c6cd849301721c843e4870902d647441d8909e844f126c89740118d8200f401380b7002201ee83a8d44802301e48c086c1007a3fec01380111b22373c81c9052802301e401e918100f61b0404a80b70022062c01b845b0c5e12641794011a30201ec21a802700ca366c6c390e70926386c382801104c905ae24c838e80f71b047fd8027016e019424d8dbb23a200dc1d890251b1e36446c38d89008a01ec38487c90ebe358485e403d804e061c3c9803d22ba34b481c8d7f0f2600f48ae8d2d0d82024405b818b01de447c032816b1abe378c020808b206602e424091850ada38ba0b5c793007a457469686c1012202dc0c580ef223e0194046816b01721204246848f207505ae013818722ba019439087c90e1205ac2fe8fd282d71c843e48709205500f60b5879300f2009c05b86c10e5200f481c822703a235148108d76844f01e43c9816b0e5200f481c90470f261ca403c816b007a40e433f867506ba089c1348457891e44f2134d127011a1b0404880b70316037481c806501721c8439287c90f8e1c2439d8e3708ae09a48d1807684d3023403280b90e4a1f1c3b187210f921dc438a82a5004e061c17890370c3245fc39b8269087a001c1098349014235ac15d8d2e88af01946b88d551b8d089e3608091016e062c06e90391afa386201ec027016e366c6968d8b1b2636446c3808d091e00f486e8d44807b024c013818700ca02e439087250f921f1c3848763007a359c1a48bfb04c618641088764807b009c01e80ed21fe353a01ec0730126009c032877500ee361401e8045044200ec1d78d8e82d71e4c03c8027030e05ac8ae8d2d20720e2c6bf8d2d0d82024405b818b01de447c20290cf00ca115c1138dab1bc5089e36080b70ada447c032808d01721c843e4874f0e12009c0c386c1012202dc0c580ef20c20634113902d238a17f45d18bb38726079a22bcd2d0d82024405b818b01ba40e420290cf004e061c0328457011a02e439287c70e7612545d985fd0bf604e25d9c0651a6a379a24acce31b01115e0328de31af238bc04584f523a90e2e6f98ddd0bfa37ea0b5c79300f2009c394838b02d635146a6862f044d05ae03c87930e520e2c3608091016e062c06e8035207212542b687930e5201e41c5809120721b0405b818b006a037424a8405219e01946c180b90e4a1f1c39d8d5d0f2601e4394838b2072360c3608091016e062c06e8405219e115c5d99127054a05aa6c1c675080a19f42f3808d1c6635e471790ed09ea24b20b5c4050cea19f42f3806502d640dc81a85cb21aa0dd45fd4bb39be645d46b88dc3011a43da22bc38b012240e436080b7031600d406e8495080a433c0328bb3215e115c0459194892b0a8c6c1438b880a19d433e85e7219e009c36186c51b36364c6c385cb092a195c1c59114892b172c04684948f2701e43c9912ea0a7414c6bb451b8a3619a2823cdd120a635e26a6c027016e1b042b68d4497670eac245808d23021b0404880b70316037481c806501721c8439187250f921f2c3e387090df61cec3b18bb31a9a35766b690f5027135363608091016e062c07780dd2072019410b801b008235341a4903c97671b0404880b7031603bc6ab90ff1b891e4e03c8027016e019436080c50902128424f8d450f26062c01a80ef0546350c5d98e1d1aba02343ac4bb380f2031436080b70f26062c01a82a31a8603bc01384a11a8a411c2de8bb29a870b7416b8ddc97672ecc6f28e2b0116350a823c6c30d8a2e22816c0651fa743bc6ab4793804e12846a2849f090201946c58d931b2a364416b808d0f2538660328d811bd6376c0e88349208e38da6bec6c1012202dc0c580dd2072009c0c38065011a123c2fe8dc51c7e35ba22bc0271a8a1b0404880b70316037481c80651bd6390c71b808b230a42b21c4c727017101e61c480b70d8215b403c8389016e) (q (ReplayFast.packedGroup 6 0x1b042b38bac83f71b0457b8aef087a2ba2074c67f0cea0d5205bc675004e032c88b867d0bce030c33f80b71ba238cc87681fb0196445c71981e1212502de01380cb222e1ca433a867d0bce433c86180890382030c36486c70cfe089c1ae82f503b60d1405b828b056e45a414f82a303760a9410880e906c2373c6b68d9f215236c41d580e70322012400d870d01390d861a491351aed03a607490e91c4a03a63608af5169e05b44d740b78cea19f42f380b701d2373c6e28dd906c617f45e243458cea19f42f386c90d8e1b046ed8d811c520d2472385c315ea2d3c8b7816d22d206ec4d742f58cfe19d4113835d004e032c88b80c3071e42bc1b0829e844f19d401386c90cfe1b0c0ec81e106aa0e6c0b5c16b005907ee1ae8d7906922bd45b2836306f2186c6f18b0b0ef62d9a074c349068a0d8c6b740b785ea0d8c8de40798022345c1b185c8804f3634044802700f2024c14f82a522d20adc145867f0cea07340fd840521ba089c05b835d203a08740748e32843b1b0c36286510d8e11ec37c821d0a361b8c1a48ce11ba619046ec451b8bf218a4878421d9bb60d243608e3b043a354c2308b2a844f004417f8d20816f01e40fd90dd22d21b24363867f0cea1b0c1aa814b029e06f41cd9105044e02da17fc0111a56123c68a80690a3507ee013872900f245a436386c10cfe19f433a86c5219e179c17f835d03f6155423d85211ba235e471990ed06922d3c5b28b2f0e7e17ee25d8fca8a431b14363916908f6024c14f82a5054619d433e85e72186084414585210bf6372c1a48d7b1a5e0e1c5cc45fba2d20a2c2fc86e1215217ec6e945f98d8217e45a746e18b96387c6a085fb88c218a459845f996ca10f459745218112360471d821d22e238a4073873283f7009c0fd807901260a7c013867505fe19fc1ae836186c21b8c3af43618cea19f42f386c106c2376c6e78dd71bb2147c2df8b4e86c31b041b08b4f168238942fd8e2886c3147c2908e431c4a2d9457a85f906c2466217fc67500f2024c1518035005619fc8ec40b7933e0de44d0402780f2024c15191690d8e19fc33a86c508f602dc250849f004e365c6c88d931b0e365469886e108c20d746b3834909ea2ca2013c079016e127c01340b781260a8c01582ff0c71009e04480b700f2024c151802723221b8439e8dd11af2387471782e10692039c312473d804e19d433f835d218602248b480930546084414f82a5056e1be4073873d0a3e1d7e17b802c8e7b38d47118dc11a8e1cce1d5804908c2028400d870da1221c6237cc6c50d8e11ec36090291af634bc2308b97070e2caa370c035005619fc33a91d88a37004468a8d231a263424170804908c2116e8b380a080f301e405b81cd231902de0e68d4521ba009a03cc079016e463428d845b0d821b8471986e5204238ba370c363080a19fc33a835d0d821b8437c870d176212542fe83491bb51c3620286e10d8215b437146f9880a127430ec6e30c3a1b9470946e38a3e40a41a48dd68dc30d8c3608aef15ee147c2fe91ad1c85116e33a80b70cfa179c28d918d0cfe01e41ae836308b637446bc8e3321da0d2457a445b8a3602dc8c6867f0cea01e41ae8df12136116a315c99f06fe26da1a2c3491aee360424a834488b70d8c360845b17622bbc2fe862b1bb5116e1b190cf21861b84315845b1bb518ae8618217069235dc6c084950b9618aa370c6750cfa179c57b8af50bfa2e6a2e4c0111a2a34348df8d2a8a3702dc8c6867f0cea01e41ae86c11bc637146b78deb06920bd4810903085eb37ac360867d0cea37842f386f915ea2d3c5b2826986c2148437085c8816f19fc33a807906ba004436386c5016e061c6c98d0f1b0e36246b38d9500da035c1a482f5093e033404782690e790bd66c38d670692061c2ff86c1004e36446cb84f515da2d04371835f0a3502de03c80b70e1a01cc24f90dd0cfe19d41ae86c70d8a0bd406b80cd011e11ec360836310ae2254450888d205210f41a48dd08e1b19fc33a835d1be2426c01382f5004e445c1b1870d0ebe40a43998dd11c3a38bc1a484f515d91d7e016820b21491cce814851f1bae388c1a48aed09e2056c71e470d8902430c36386c30b064294814870d01ce374470e8c0d1c5d1c36240851f2052375c0738e3e85eb19fc33a835d00221b0468a8d0d0ace0bd205bc67f0cea0d7400886c70d821b1468b8de31b8a35bc03680d7069202dc24f80cd011e21f4437826988f610f443240b79ade1b040138de11bce13d428f8b4080f3377c03c918d04d21c3405b90dd080a463439980e906c6035c03785fd11420332399c36321ba101406b806f0d82354c44a80cc8e1b02dc33a867d0bce035c03783630e1a374470e8e330b962274066470d8d8215b41c7c363071e17f4372905a871f19d433e85e71c52390c28f838e84d301e46ef80b7029e09a2317c5fd239509a66ef8079090237c484d826921ba430c3178dd11c3a4534719462f80f2426c6ef80b704d243746f890c30902030436083630c5e2ec42fe80b90e461f2c3a2876b1b6605da317c3632186120422d84810182376c6d7821701721c8c3e587450ed60a54152902f02e603840a58d6484d3128c20281fb0d861b1c2c184811be209a46eb8e430c3a01a422dd16502e109a628f8268871f1b041b186e51baa2eba05bc0110d82) (ReplayFast.packedGroup 6 0x1b2436381b90d821b0c0ac85f884d319f433686c50b6a1b1c23d8345239a0bd20f9c6c30d8a195c3608ddd1bd636846f283930c8a304c5fe8269170101ee0f9807b06c637dc6d6839305e5105e0358e0085eb02e439087c90e2a0bd46d18db51a76064402482ab01390bd6879903482d71b1c36086c500aa014c8688057220a11f44dd89bf087a26e2074c02702e21b0c364839d0d8a44bc2508b8904e205aa05bd15d0022346405b911b01d105c60138011082e0bd4013915d213609ec0e6915d223e00443608d2b1a2e123c2fe836302e22ec217ac02705ea128431c863f06c2457484d81cd0a42378c7158e1d05ba01ac2428fd08a43073401382f5094218f42de836122ba426c13d80111a2e348c68f82dd0906146e03583ab2191105e13d8d2085eb009c8ae827b05e90d8624f91aa85eb004468b836305e9009e0138d8c80f3128431c40279c0601e401386c30d8a195c8c081cd011219fc33a84171c2637bc1aa83610a3644ac6e58e07087a01a4322871d0e421f243ce8fdc8a37422c5c08387161d07ee1bc81fa84d70d8c13544178d861b241cc42ff8716457c89642f38d822ddc5bf851f0bfa390a14fc61b0cae2e02132c06904c9089e04986c90d8a41ec14f40e9802234ac68b8d110bfa0d8c7184079804e1b24362807901260a7c151802b04420b4407480d1044e033424f867d0cea1b0c362865b05e503a603c8093053e0a940139181039a02240748dd11be636a403483930c6640da074c02700f203a4065912e81d31b143648093053e0a8c11082d1042200ac1529181039a0224008863301d2128406680cf0a363462074c6c30d920e748c081cd01121b1c36084170a36033c066849f0b06430c17f8d9f01d2375a17fc089039a460417f87250f8e1d8c36186c51b72099228dc0111a2a34440348393206d105e36386c10d8637dc28f8583052b2fe41bc8bac80f301e4113c0cb0c721b0c013913a80f301e470141778d822ddc8b08e2e816f00443608d171a3234442b383630f2d01e66e5802700f202dc8aa8069230207340bb822706c6085c20b8e3509060a5220bc6c70d86147c0ad857d21490a5606a808901721c8c3e587450ed60a5415290d7213206346b180e102e5089e20b8de682ef1b2436386c10d8a0b3423d817706c6146c1138df51c6a0aa428f8a248a37351c20bc51f06c31b2433f86750d860d541cc802c844f1b042308a21172e0aa428f8df682ef1b0433f86751a72379c6f2851f08c22e5c1c38355165502de013807923021b2436086c3073a02dc86c80cf00d2073404481f306c6085c17f87230f961d143b58295054a435c113818d02ee05cc073902885ff1c748bb8e34844f033c36486c721a6435a0f9c6c30d8e160c3608ddd1b42379c074c3930a3e2fe205bc6c30d92009c1ce86c70d821b1423d81bb21b21b1c36086c30b0602dc1b183610a3e2eb205bc6c30d8e160c6ee8d391b423794230839317c101e68c081cd0112004468a8d231a2e3464034848306c6085c05c87230f961d143b58295054a0aa41538d091a26023c02d80792132034468580a901c206340b9407986c61b0486c82f4804f009c06181c100f2364c6c3808d00d20b8405b918d1b360adc8b4829f091e361469882a50092116c2308d94816f361c17080691b2602340e080cb018618f46ca85bd090646dc6c98d950906032c31e85bd1b0e07041708069236901e67018027018601e41518039053e0a9436486c703e6076c8b481bb056e0a2c33f8675044e0d7407480b70112070406580c70cda19f436186c505fe11ec32885df0b6a106421286b9068a146c1c384170692374c5cc90a8868b1b0c36286511c76352c723846118fd01e6013867f0cea089c1ae80e90e5201e405b426b8bfa44b210ec06922e501e603c867d0cea1b0c36286510bbe08741b1862f0d8a1b1c6ed8d81069207ec23a842315cd08766f58dc50a4217046f441f38cfe19d4113835d01d202dc20281f3051645a4202867d0cea177c10e41f3a15e0d8c30e86c115ee2bbc2fe8d5282e305c43e58723113e02e2074c0b70112009c0e080cb018618f431c85bd0c7e03a46e8806905c207cc6bc80e706920d1410b90bb04d50d167fc8de283e738ac20281c103c234cc7e840e9804e032c31c80c31ff219fc33a80e906ba009c065863d0b7a18e404481c11be207cc0ed83450a420d8c2e48d6d1ba6019c073848301721c8c3e5874502e6063417d916c8b9317241a48d748bf3161c12e45c9842e01a4065863d0b7a07043608af715de09ac21f90408a4302240e08de51b8a35bc241806906922fea1c7c5110b0d0d1636486c70d8a11ec0dd838f06c607ec20b83491ba6367c1a28d36882f35a46bd83451a5d0e3e6f28da11b8a34e46b7846103220d244d241f38cfe19d4074835d016e101401380cb018e004436386c503c60e3c0f9802d0ace34fc371836303f611d4211841683e7032c31c81f305fa45b21c7c6c70d8a1be423d838f06c643ec0fd438f8d8237946e28d391a7e11841a48b2a81d3009c065863901863fe401381e103b202dc20280891be203a41c785c91bae085c29045c983b21b24361851f073600b2290c06903c2032c31e85bd0382467c39b438f8d861b1c2c186c11a7e2d2c1c38bac86c3351c6d68e35068b064423089b885eb1b0c36385830022))))) (q (q (q (ReplayFast.packedGroup 6 0x234222440780d6101a205c06b0815099e0348266827b019c09e413980ce04e209dc067027504de0338136888702342214447811a111a04fc087013d028e04380a28537022c14d429981160a622d9c7c70b651bde3e387be8dc71f1c3d546e18f8e1d7235fc7c70e611aee3e490be8a7f1f2429f46b98f921e52336c77d0f8518ce3be87b88c5f1df43d746258efa1e9230ec77d0f0d17e63db87c086371f1418d45c98f8a1eb22ddc7c50ea9159e3e585668b731f2c3c045b78f961d6a18dc7790635006e381801a8b6b1c0400d45b38dfa006a2b3c6fb003514fe37b801a80ef019403b40eb80d203aa29ec0e700ce422229dc55120150bce0e182f28a731a2435f45378d123f7a290c6891fc1114e04a84528163023c05840ad811e02b2274c68b0b690cf6347833c867f1a3c19f4455812a115222cc09508b109d603882748547024c151429d81260a72150c0930541138e34684e289cf1b0429c44e58d8214ea270c6c10a7912563608536883301cc20c414780de051a055c08f015502a604780a8815f023c057445b8d1616ca22bc68b0b7510fe34585b6883f1a2c2dc441d8d1a13a220dc68d09c9105e34684e0873f1a34273433b8d1e0cea1a0c68f06810ce63478338873b1a2435d4185812206120c1c091030506260488188872f1b0429f438b80e6106a1b0c07308390d7621a8026868b1a9480742ff876e3fb217ac0711f7500460088d2080ef456c03b42f3811203840c78172836f1bbc32d41b5836e1b740da429f86da184c164426984d206440c78e8c84d33a7c0c98ece844f184c23a41fb80e6107a0c5c1db0ad9061e2ba817783b615aa05cc6cf0dba0e62016c39f0da20e5a014c7c90e85009e70180b9004e075c83081a1210e02340b4867f0cea40e41ab81870d8600a43648399068a00b421f843d02ee45746a18d7500ce07440c5827921e636dc6ad8d3d009a116a0c5c0291bdd05de01381690cfe19d481c8357030e1b0c01486c9073202e40eb90870d8e1b1414f847b03f502e6013802901d202340b4867f0cea40e41ab81870d861b241cc802d087e02e48ae82791a8605dc6a18def1b4a07440338393212e40da0bbc08d207235a46b8836107260bfa05cc02702d219fc33a903906ae061c36180290d920e64016843f011a02440bb829f230209a4113818b03820bcc6f782f51b4a41e41c9903701722b9439282930f8e355c39d826a85eb009c36386c5224211ea179d039227e35c20c5d03902d2061c8c0829f02ee00b421f80910d82062c06e8d7503a204dc85382f2844f1b0c364839d207205dc33f867506ba0bd40468169030e4604016843f088210f41b081d1082e02fc1138d9f069241048c4422783a2460481c8177044e44841c58393017240dc39082a50f92435c3a7818d03cd089e1138457072643cc81b44579a7636d46ee82ab0092116a20bd03902ee46041b080910d82062c06e80ef082e367c6ce8d510692084c0268263003645043b344178d8202440c580ef20c206340e89181207205dc1c5839320c90e2e0bb8dc71ab236d48ba821320aa09aa1b0d0391ad235c46b581c7072640dc15282a7224e35ba17ac0111a320d1416b82f4868b02340eb9061034206348439039002234646868d091a160b5c03381d1008e0d1404e87170f961c8c38e8d22868b004415282a9224e345a17fd15d00d6231c6bb836109290bd60469039002234646868d1100ce07441c982f503be349c246906285eb004481c8d0d00ce02343609061031a079c3aa87c50e4e02e4240848d0ada349a179c08d017109ae06f813680530044014827b1a3907ce01b84008053009c81c80910d8219fc33a835d04d6075c0c58035054637c404886c103ae062c01a82a301b2421c0b4818720720a7c17980290d8e1b1423d81f285e7075c0ff906080531b04048818b01ba00a40b4818720721b1c36280cd08f61204250849f1a8a07ec6f18d791c5e3874045862483f707ec016429fa1f635d2135c02702d240e433f867506ba061c36486c307360a7c8b486c70d8a11ec135426984d200b20f9ce03005a125421e81f3069237142fe8dda853f1b24361839b004e40e433f867506ba37c4701802d207205dc0b48187011a10fc6ef8d7503a243ec6e59041207909ae0168e0304d310f46ba90fb03e507ee21e81f383f62bfa0bbc06700d235b2013c0271b1901ee1878668804f01ec013915d0d921b0c362817703e60d8c07482790592380c134865b223609ac36186c50cb6076c33a867d21ba17747098e07221e4452135cdf9071637ec6fa8641179509a61b186c11bde382c28f8a25054e36da0f9d18f004d05de013827b01d105c60ec80cc82d700e420040e98022347203dc6c30d9205c41ce802722ba1b1403d8df31b52378c1c9836316fe05dc88d829f1c6502de0a080fe80f703a401381710d861b241ce80b7039a45746a1866d0cfa1b1403d81f306c605ac13c82c90b6a0bcc22b8269019e1b2436386c5011e02b486b84750372108c1d7812507fd09a6013915d02e21b0c364839d01d207cc1b186c70d821b1423d82691126227c21e888a84d31b24013915d02e21b0c1ce80b704f219b433a86bb01d207cc1b181cd1a86426c13482f504e20bfc13590711c0d0bce364866d0d8a0b2436186750d76426c33e90cf0bba105c13480cf21ae) (ReplayFast.packedGroup 6 0x42c08282c504d50266246816d0fa2023c0428093012236c443f887d052611047498edd06ca02640e9866506320c5c30185670c3e458a6d8c54b1b61376e6cc886f02da376604980911dfe0a4c43e4dd784160e826eac4fb2285374e04181649ba3082c1cd4dcf8796169a6e0cd9f1b8221ca6e3c3cb09a1371630486de9b87154c23d4dc1862a023c04881ff036a0404091832f107536ee1b5808f012215440ff81ba9b73026c6dbc2e7056136d67668ec503223a2a6d9c7fb1b121a6435a84fb1026082c0b28083100536c63058da29b5f141420b4dad8d321aca6d5c251058d36a61b4808f01260bf46cb4da7861a0cba6cfc36b011e02446cf4da5847242826d1c095011e11ea6d0c58d0b5136560498d951b4206440c98eca9b43365404780931d12063c74d4d9f8a9a08140dd4d9d887a18026ccc0950122150c6cc4d9b82020cba6ccc4bf09c1363e1b68d8e9b2f18341664d95811e024c0488e931dda06547614d9386ea21924dcc48b1371364617b82cc9b1f09341674d8d807e466c8ab86fa9b17023c048854d040206ea6c4c02f0186051a69fc3691a7d361e25b84d29b0b468482881369b0701740564d81845608b43434d5f81ce357a6bfc08d091a1aea6bec127068135ee06982b9015935e606c8d7783b603326bac5ef18bd31662f685eb18b135c63108c669adf16342d54d6d9dae3b642fe8ed49ad71e242034d69807e118404f4d678a3e110a178c2a9013a45148a8429b8396039c0b9416f80920bc2006c48f0bfa0b7c230809f0e2a1da435c8445088e003400c8aef02de0a6a6b2c6ff09551d0e02787429ac7151c0de472f899e466c39781129ac3159c3854d5f80ce47526aec0630075356e10a82ab22a135662cc8d578d521a1a3b9c4930b7e1022178c461055a02843b982f09aab077407a81469a67125c6994d53863a0dbc19d4d51813611aa6a7c65d0dcd0b06160862d81a602b22acc5590c5a1b9a6a6c553014e06fa6a5c5130a71351e10585490b0d35162c586689a87162c2d44d418a2615342c04d3f85ee0e8269ec12306752d06126833892eb04ac19d49718dda1b7a4a9c5490dbd226e2a48416908303bc0c147ed92e225d444d808710821fb4044819b03ca254c5a08ce2908321044a94d3b878613424bdc68108b5226e44d897b0a26254a69cc3c309ad34de25f90189a6b12fc20b4d33876e1062698c6e90dbd34be043808b1a5b08e41594d2b8cca16aa693c6090cb5100e046808708d10fe61fc8025080524fe02e846f125b0ec41fd4913a00a19dc274489b913624b4489854912a5226e44d892d12262eb427d893f09c5348e2a184bf09c524b6349892d0d6914ae2ab852a9a4312fc1cf4b7f810e022c5bf4d1f814e11fa68ec6170dcd346612a833c9a2f1bc418186529a2b09541444d1387d61072688c6931711343e1b3825506813436379857c9a1703642be81db1fd1342637786de99c71bbc2c34ce18aaa1b9a609c68109d2116c03183b307f524b627e892c981b0c7419e489b92a604040448087033a1fb4420c841113525c6046808b12e12ff62f786b297f713f4269497192e2230e30d8604908302240458365061e0de442088c317c30dbc3798bcb840a0e6a5e2c59700752ec636d86d10ca124fe044808d096612fc49f4baf810610ca5d6c6930d692e8e378830307412e6e269865f0d692e662cb859500752e5e25f8494927f14a449f42038d2e1ad20fac20303ea03325c4c4fb0d692e0609284e296ff0bb41584b77821a06725b3c4fd0d692d9612a8338969f185c3024b41811202342a0854912262bdc49f4b31861e0d92595c22105412ca6046808b161f16343034af7896e14a2577c08d091e1aea42cc08f10b12bb636d86dd08e92ba62a284e0944b0ebc2108ff49443017405549bf9c2a473c1d88fda937707440e681d51dbd26e61d5899e936f15340df49af808a267e3c48408918f15042a58185004202aa44fc0530155224e0ee80f50305222e06086388b0b14442bfc5850d9e15fa3e5c0fb03051f262908539041d089634382250076165412f47c781de075c0d081828f8b012c23280a08f87060c82f80fd09291f0601b80f101e607ec2e9c5d30bae1a1a3dfc3bb07721a1a3dcc08b05ba41aa3dbc36f06711ebe39183fa8f5b19dc1ce47ab863a0ce23d2c4870d751e5e01f84650f2b466c8ab809e82e301bc0b8479385be43323c6c3a5080d1e1e07681468f0300dc7fa477d83d2027c3bdd0eb0ea11de639183fe8c77128431d4775893a07ea1b0c49d06c11dc635f87188ed701f43b3c6ff09511d9688181e88ec70ebc3afc49d1fe91d76232809e8eb700fc8cd42c59fe216d2161c2c505861b7a3aac3af07f51d1627781e9229604e23a1c4cf02251cfe1d781fa8e7b089412f473ba09e03aa39bc3a508110b2e24f80cc858f0b2c36d82c6836306c40544733806a03dc19d825e8e630274394c7190e4f44048cd4725875e0ffa391c3b507661a1a390c1cf0d751c76186832c86b71ba47eb435386a619ec1ad4717a18a1022382c06b0e09091e09382468e1b022c8a9470385ae465a380c08d230d1036246840c84d7071413546fd838a470237dc087211d1be63448fd882e702240b9426380d2098a050c08701410a5e045829682eb02240ba4179811205e2204c06b08110276043809c888b)) (q (ReplayFast.packedGroup 6 0x205422a84970542207c201c8c30db21b34044808b0c12100c4048ef30346160c4a683cb1219202621688e104722022480c81b0cb3021c045865891cf02240458b30902b009402c8d2108b11fc606082a100721152009c527107a021c04580130cb325fc3f886091a5a258a009c83d0a4e021c04588e70026240432c82310566205232cc089011a022c78181df010e3abc30488c3103611740428f2b0cb2034c1608f791b0600740298f710b4a23842168917893a033232cc08b011a1b345a786589203149c40d9048816b117405680230541004e41e85271186206c22e8013000602d4044808d010e022c24c84551c2a00e401283b70a660a847498f01015a033c72c919b0e1241cc20488fd8b22181a473c8c31036117440fc81f0c2a0234043808b056611a430382310786162421f48c9893a289240ac81b103e1824594881490371844306880f9652259a3f8c97f0c1a206a293c83d20be415c04485270db21b34043895711ce161c0f2820503361fc2404c3cb1011149e82b8555118602240468087101e23f4234852712ae0f0c1e5894311ce414c48b480f9192415c2aa88c3011202340438b7f1a5e11a4293895707860f2c40788091202414a464d0571191417e82b86d90d9a255c473857ca0b7082c2c048e7a0ae14444734d2f91fa206a480d0570a0a239a47ec61112c523e6282857c9187023404588f90c12183c47e88c3120123e669788f90c16259c4b19057811a022c4614d2f9a5e416c3099056a0b72ca440d5057965223f2423c69d0dcd20f682b884d0c12211c594883ca0af023404588c3108d41561e1842ca0a712fc44d41b181a206c2828c6a906b2413e34185e2a08f0cb433384d08e0b1e1c0b3401980321c12820c05f02652efe2f785ed177d40f62f785ed19f540ee1e58d6e89f313f425a84f8a07315242714c839a8616a42c68c828bf7155c2fd50378c42186c62e5033953630a408689d0990f32b41e58c8698b317a42f78c608e63316c62c8c5485e300fc39840fd81fa0bc2131c21305c2098a44fc0cf113d40c625f84e6a05f166c01d502d8de2195a815c3a708be110a6c0cd81054540a602885a507a93a4624c8e909d9b15341b886ef1d99087e10f8274a04b0ae480ec05d0151406634a86b29217242c27e892485c7172c171500f8a9e0e7a805c1a301551df6023877c84cb1d841324ff98a660612264c4c90d0d3fb67d58f9b0bfa3daa7f0c1d309ea04e27efcd2307f53f6617683949fa7132c1fd4077838a01da7e6c54508f53eee0e281e88e4f1c9c3a94f9f832a027a10bc08b042e159a3bec1950ef91dc602387709e1f153c1f88eed92f60e7a76fc76523353b7615680a09db318246f54ed78426098a76ac23906653b3e16d90de9d9b183436f4ecb86d20b421aec1c503d900461ae80109d8b19841974ec38f1e431c7f890cd001e04e2714c59309d117963478e288bc3179433b85e09d3f01048cd4771832a1dc274dc6930dcd3a4629985689a3f184c68f4e8d8756110a6afc1cb1abd3a2625b84d09ac304cc0ae4771813e1dc4089499f9ac2466a00cc019000e267a723c60908b5390e022919b07aa38fe2dc870a9c7b1c2483984069c771a9c0ce4e378c221b7a71ac07300da10c24d7c3a5135d38ce2dc83d29c6318e42f24e2f8d3618843734e2b80e201bc1a94d4d86e235322e2c30d096a1712714c36f1f9938962a386de9c47164c2f14c758e1e1e3c63a47058e0a099270fc6810d0a08ba171c2e304c938762548e1b8e4e1e823ccc48308be110c1e987830f311d2e060863c8e1b11bc298c3b108a50bc6298902282e70d8c154870d02e6001400a82f08e1b1d2c3a4876f0e361c34003809c9c33147c0bc42f185a60bc209ec1cb01ce04f270bc3bf0d0d02f605e80bb0762018401d4e1380c20ff420084dd0861195632a86cd0cb1382e07c81469c0f126c1df84549c0710d4300452582da1492700c09b033d37ee2f7901e9bf313041fe4df78d4e40126fac6630b5537ce2c685a69be315342c14def8d261ac26f5c59308b524b6274845b00c624b26f3c321023e0cfa6f2c03b1f8204642714de38c3216443004de187ba0fbc01d4ddd8106058a0f9c02103e5376e2848d229bb301740584dc1896619a26d9c6a503392bde04c8369011e024c17b82cd0d9a0e62439c101066121b62ff809884b3023c049861104b20b3a2ffc08f01260bdc12682c68a3b09341a043478dda1434802410b811e02440ff81b48133026408588ab10da215c6c488a30d32031404a80930122228431c861b1dd63dbc7cf8f0f0dce17fc1a385550a3a12cc1cb889490db0c0c04c802d0416225a3e8c0830511042e04c86ed0882042c1ce46a18c522282085c0c50d4a042c12e8891113a09ac450863d0c523eaa220c5130a4110e635085910cd10c661568eaa862f0254048854709c90a3e352839c81330e1c04c426b8aae24ea0cec6ed0739042e06280c3012a024433c856b072d026643980991102042c6cf87d702da37643fd410b8dda0254048886f0a82138433c81058a26401204ccd89012a02446d98dc1070e1f5c4398ddb10d60264437854109ca13844368555096619e4340869709fa13dc37386b1080a16fc30b85dd10f5026643587d1011e0214049809102da12dc57b85250132219404d84391d263a440ce819b051e) (q (ReplayFast.packedGroup 6 0x484624c8e14a41f0f0c906c255087d1e2e825878aa41747b402e81bca4131b341ce52079bc2116a902c69b1871480e30c920185da192a8ffc3ef087d47f61558468a3f70c2c86e51f98c361b9a8fbc49908a947d67e18a72a23f447c21c51f384de178a8f8c6091c5147be3048456a3db06e40de80d1015947ae011803907f547a635a865f09a1355e3458d56a3cf10f42334d578b26355a8f2d13f1759478e12b8456a3c31a6434a8b38a27f309c89f8c52a3bf3fd42f0453b8aa2049429d8d83037947762ab8fcaa3b7164430c8602a3b312642b551d78c7217728eac6cd09d1474e048808f0379474634b869916854736089904d03d13e6e1d884549f1b1544092850b08393ae67cd8f8d08c63ae28e5c6a904e2164c2ef51c9887a4422423c557108d47160808edca383178c2ef91bf893e3fd2853c60f214d46f62ab86e6a377183c1f88deaa373145429b51b785da19328dac2312367164c21f51af87e2183c8cc51ad876211628d5c2451f8146a634b86b2a34f016405451a58c1e116a8d1c50d0a41467e36c8650a33b1aa42cd8686997f155c65f51998b2e116a8cbcfc314cd3bb60928eeca32b13ec35851938202369a8c8c597048a13a2762cec50d69463e2cb824909d1463617f85e0a3130f0c6b751878a16138a8c2cda71f86040427d84e2a307017c1cf51818c1240b2882c609220945fe378901a9e031834780517b8c1240b422c51798caa178413d8430a2ef12ec6485175896e45ce25a8cb69be308046f84d2b9a560cb28b8c6290d361b9a8b7c557197145b685b8baca2d308e47df516785160b3a8b2c19308d145861e584d4a2bf13ec21851598cd619bc2ee51578a9615f287cc67b0d061772531d0f914c5455628a8fd68f2317e43c851538cce0cc28a6c3030ca9452e28a8520978b115c27483f51789451e1818398a2771bc489d514587862eba8a0c6a906b144fe27e8c34a27b164c877c6a921dd44ee18188c2a26b08e46d751338dd244aa897c1e5072944b618280cca2571a9c1ce512189fa2aea88fc4cd065d447627e8b44a237016c058511784721c7276aced5175a133c6b7511587962c3c23482ab2075385e1de8e16a21f38a42f082770ca9442e1188e28a1cf407c199832f0b4a439a884c5910c521802883c49b176144163748650a207126c06650ff847240ea87ec4b309a943ee04d82b2a1f30f2c87bc09b08d143d602d80aaa1e70c3486e50f18d2a1ad2877c2710bc543b617d90cea1d304344b350e78cce1352872d0cb175916761df859ca1bf126c32850dd84620cb2768d0c108a93a3e7648ed103223a3a86dc6f10cb54366041828292cf259c26a50d78796135a5cdc10d1735435625a8dc6a1a70edc24b8454a1a3126c31e50cf84a20b22865c4fd13c91f9e5bb87e6a1931bb45bf45e78d4a179a862c5ef1541430e35386bca183126c32a50bf8aae3a6a85ec50d09c542ee2848580a173040489b50b789fa32e285ac1f1019942c63778650a15f0f0c3f8509d821a44da816c3bf213908b6116902ca15b13f461d50a98bda407a853c3e71bd5429634986b509fa2b0a84cd0991759427e0ee80f5030942761d8845aa137126c31c509989fa2b0284bc3e71ae9424e2c9908aa123162c2f485a6a11f043425b84d49a5f0bdc6975089a11232ba846c2750509422e35285dca1131884654508795060dfc53350858c3618a462f507b83ee0e6a83cc61b0c5233ca838c61b0c5232aa837c61b0c522b6a835c5571975419e086819ea04b12d48124d318d1234c2832c6ef0b05418e17e865a97f712d45fd47058e0a05924b8c68912e12ea61bc8ba8a0c31a7c334505f8c363a6a68ec69d1a39414e81b8c62a05b0884274502b89fa080a812c10d17f540660868da69f3f04342694f7984b6107a7b8c3e708593cae332832e9e3b281c0868cb29e07075c0664f0185fa40b2779cda710e13b7611883329d2304341974e198c423a6a6d7c10d066535d612884569a83276469ec5ef13ad34be12882d09a3f020c0af4b7f85ee0da41cc4b4f83ae083a4bfc2fb0cb525d626989678cce0cba0b9c2d702e5258e0f081468e8b07243a247b9839a1ee2399c0ed0e65255e2f590188f330e9c3cc47c1893e1f0227cc69709f125360248edc842f01a410b4943839e3862480c2011a8123862f58d74918f1534463452b897614aa461c60b0cb51c062478700881b01ac206483d8a9236ba40fc4832055206e0ef8e90902b077c7fc480f81a64092404c0471f3d1fc62a98d1e8fdb0d9c4ba46f986de34f232cc5e91a85149e37586f881fb077c07e425986da0962059c1231aa5004e293883d1186117432c8013103e18444074013810e004c045808d01663abc30690488807385422a84bf07620e7a059c0b30026021c0458eaa816b020c21640b3907a149c4808659053a230c22e82a10072115424d8497011a022c2f088fd0fd9004e41e852700261964461845d0806206c40f80b30db21b3406885830cb21824594894c8167196440d88c308ba02b402980af031a000c0598089011a022c05a8f031ce6068c76f8f1c880720f429380130cb2230c22e86d9101203040678e1508aa00e401283b1077a0edc273881b0fe202c40d3839f103e20f4461845d0162182412f840290131964461845d0db224046c180af015a008c012805300b6) (ReplayFast.packedGroup 6 0x1a2c0af8e7b04ae091413e80e9046220b41f185af0d5614ec36892c704ee41240c68687252e0c9c07d80f710be087229dd2cd0a7600ec7e090069cf70c140af85510c12115c2748d830d02165c13a81251cf6138c36884fb01fa0c0c5d68f93a4de301273dc551024a138c0df815b0509057e3048e7b036e44fc0af4f69a56a02b20afc60902be39ec32d868b182646648f1845708b616547c9867d0cee1a0c1508e2b2046045401d808f1ed1408e71586d10d9e474c1128f9982820d5a7c9c231036e4b427c2d0810e1539ee304815f08ae09dc22d86770d060d54304815f23c60c14056845704fa116c2ca823123323b6496886ef1cf604547f78f2f8c7a194273dc201199306d4496cd5502b90bc6061856a82bf0bc4304815f036d06a63498cc882fb15542c0415f85e2057c27d8f8482bf0bc41828d83125a057c2a68ffd078618247158f2f07f600cc2ca918109d208c413e817d035239ea0bec20102f93cbe100801f00ae01840bec15d036a050c0be9022925b1534304868b229d057e1788ffd0c12304c345815f04ae16bc122827d04ee0fec496832700220ebc79786869f0b1bbc9314f2f8d22153435585e10c2e0804670906482bf0c146c1830305e2182434584e90cfa1a0c33b87af00ae018410081b51aaa057c27d8f2e82fb15340be80cd0abe419273dcbad252645cc26842f1a5a61d5417892b505e2360c73d8245054644fc7b4c5171f0a2eb452e4e7b8c12196c361868b09d21a0c33b87af00ae0a22178c3051b06412417847558c1238a42c982711d6e095c3aa42f18c120bc412b85af04fa09dc1fd892d075e145c89f80199f4a3e4c7b48e7b1f323d2c24585c305b60062178c609031a1a2c274867d0d0619dc3d7805705e14b4e96a92d30d16182471484e90cfa1a0c33b85970f5e015c96bc27505054a8635a92a0a5ab0c0c89f8f2f975a49bc5ef4eb78d52178a178c517227e3adc1788f6905563cba969c23125a32a6438e8b1a90bf2eb494f482d905a1c7442f4de787ee379a7f6cfed25514b3e25f84c320454b362a8812523a54b2e341867706a94b26304864f221d4b1e32884a10c79453e37782011a12453c36080cb258b385401352c38b2e3c9a960d023018e00ea95fc2a3059d03f609282010a1216040da80fd09c54af618e8d58a5770c2c19d41a980c206a41fd83b309c14ae65e884fd17a54ade0928dda9e4f182427443199ebe0c647934f859ed23e141548eb6a56b1d2c32a52ad812a4ab2860d1812182473a959c6792381499e0bf9266a29f1b7c8a781baa56315ac27252afa3021152329c74b0ca51d76025875c999b0a4c1574cb785262cc2639ccb718e63332956c3b100754aae3048650a5532ed4953c38716a1003e09c800f0d754a9606f8138a5074a0c50852a38bfa0a5a950cad121422ef294fccbf19b14a768508bb49fdb49bc65f8fed1829490605f924099931a746644419893a10626afc4f51abd4a6e22784749f170a4c1594f239e460e4c7c552998a8e4a627d1cfa30dca3e9a94cc4c702fe4a5c8fb84e0a2e745dc8b952978a8e49a4273845502fe3fba94ad17722e6325a949cba121422ae2948c6a91dce1a1a947d26f16214a361bc8ae6a5170ebc7bf496392c60572944c4bf24d14a1e5f7837917414a161ac80f90d0d4a0e540829315c14a0627486830671046e08d803a9eff0c7c190803a9bcf0dbc1f18de69dcf0c8c7734f6b83c20592786c25d097e4a02773c325007508767b58f4d1dce08747864f159efe0d8c78a528184ba151c270817d0ad6128432a527f8dce1a6c5e4927d86f230426f3c12f1bcd2c465c183871621128e01d927f24fa128a93fc03b019a07c40bd81b8a4fb097493dc17f09c1379e6f3833f063e00ea116c609045a0a8a93cc5511f8200ec08e84e29a1315346845277837e06f40f89022a4eb0dfc1bc8af09b87029c6e142f19cf60bc475b527382460d02938c68506a9462e1bc918a992708042bf4c8d991a155c6494b0196e60e1c580526f86fe0de457d526d83c20d4a85ac0f101e61a1a0fec1fd216949ae0dd8157037949a62a38494a4cf131c27352658ac21612856c251059d3f961008584937f1274218444b9fca26fc2258fea986742b46164c25984a13f461952638a9a495a930c54d0de6400a92fcd55037149762f585ef15b5496e322872a99931a6c66452598cf22e0292bc2010b0d49561d7838a98e710f46395253a4560ce2928c3cb1841493e2888ce2a49b15542be524b999a435464452498106491e2888432908f186c423524588921e7a287c6a50a1d490e28985868a1f1bac2879004a48303042b6431b863616d2911cd6f196145de25b9176a16f17a430c9222993342dc64c523f8b22180a91ecfc3168948ee1e18466a47313ec7e152378c8e40d2817c599205d48d630583e508e948ce11c85a8a3e7166c8f9519da33a00ea918c3df073d489630d9224a45f1bc48a3522d81060a1290fc23906660cb40808665243e0e7a915c24304a600ea914c6a904e2166420885e2a2db45b464c52278bd6350a912c5ef2447368432582a7243148862a98d309a9f353c3015115887a445290fc3c30b55487634e91f8a437186c90c50bd824a42f2698c60b1a6148662c68602a42f0f947c642cb80e60b2a90ac65b04fa10b28ecd1d909c1484e3498c9f0d69)))) (q (q (ReplayFast.packedGroup 6 0x3e8e6d9819d13e619ec33b8c8509d226744f882390bd23cc23cdc231217a27cc86589f51f4627dc4ab89f104aa1e6a7d1c3030462416c7d150cba17a27cc11890a913ee432c32c89f0a19708c412a899d1c76430638e89aaa17b36cc4fb901f175a45fc4fa85ef139e27c46f583eb2147432c4ee505b86ce1e6e4de90a113391da61b482f70f3627c47d1876913ed3e8e37683988ed3407c2f787688f370bdc1b482510592123c4fb901f09d2164c4f985ed0ed3436c4fa448f9b6638ec17a8280888f07fc01642998b1a3e8c2d442978a3e3bda006c1d70305001e2fe82d9091e118400682a90012001c22282970ede1e6a006c461055217f416c848f001a028438a87690d720a640b684468b6b0e9c02885b49f0b0104070818f02ea3e148cd505188be40a2818c1d309de4a92811c4910f193fb624284f10f193bce24583ab080d3b9607081c302e938d60e481e8970303d440a495d8156009422a472f80821cba4a8c3a51297133c1e949258a8640c2141c25f0505242e71a88ec85c7124c10982e291bb15445c048bb8aa204948c348718a16348a41cc6171d3503262a19184818f249445d8951018e3b9443840c790720324063856b069220e403980711e8a13d47a648bb9176257434b86b31176257446e85eb1296080c03684fb121638ae1f58432907320e427d8e2a9dcb01cc038806f20a138ae45d820312b920e645d895d00de20e44858ee4907301bc0368163020204ac41c8e2b1de522ee715887111ba452c1bf88ba9f474864118828b05913e4e3048f6987d637aa791c36d202534be1b48d2e9e1b0dbc9394eed86ce2e8a761c551217935ae2a792349a8f18248f14d358c2235d2480c6eb120134262a3926698eb18448c74b418a8634d2082c6a70dd6041238bc0672145172e3798d4688f3019c761447788f21b6423b42e38b961c5c1714b11838a4a9237ecc751fe21bf400b80051ad524fe1288e28915b0db45a046ab88b646446f0464f86da1b7a2b4c06107f511f60a38321067505fe284903882f7142482d413f819618e200cc60900320dbc12a9280803300642a9817f045a05ec443813e82f7182437786511db2434423a413f8c1200642a9817f1b620fd48c883e100761824377865b060a1944100811520ca3fa4250817b027e193c31e8e290b2609dc8e04225811e025423e41ab81220254270417f8032154c304817f07e23bb20bfc8dd0c1205fc22d85950d061a048c88019045a0fd42a9847f011e00ec08a913f044a0454304855308fe03d40d1851702c105fe00c83f50c1246441f086ab0d021a0c0d5817f255a00ec0488ae882ff154c08a926702fe03fc270813f089a15aa0d5c6ab0b2606ac06180c50c7a15a428b913f1f4506ae89f81aa8d2305041ac41ab8c12006435585af07c22f1408a86830d0208b40d5822581fe05045d6928e8357182400c86ab0b5e0f845e285930cee1a0c33e8681045a0fd42a991910d1603d4348847b0356068c36f8357022a09741c582250a2e2eb494f8f2316211a4608a801907c208b42a9893f21821a4417381bf03ca0e545ea46ab8c121aac274485f866620b626b88328d5708c454c90a117151a4688391ce8c9f19e433d80fe87eb18241fa91e2845b18248bf40198c1200641b8822d21d914ee2c984d98d5209c48e044a3819e02b2193c59507c6116a112c3050945087695684e082bf115c274859507f504761bc8a788033182400c81b70c120474714823102be3b641f1859301fa00648c8821d044a49e403880731d6e20b2112c1a5259908760af811d1db20f8c07e80190c12464426c821d0c624abc1128f0d252d089608e821d0c624abc76c815f09ba136427d86090032436c1f180fd232206942c985510d164b348f68027258203ec3438d570d221ad47c9421d8032195208ec0190c1206dc00c8609232204740d2c6d10cb50476345860902be154400c90db259a221c32d86c301fa3f040d2845708b60e7c3418677023a08920d2c60902be006486d92cd110e03f41f192790032057c1f1868b0c12154432d86c301fa3da427d84dd037e056c143828900e208c42d7853b0d224a8207ec60907ee478a00cc15f0c12006476c8e290b260f8c13b80fd0aa249648e040fd864e1b4400c83051db2360c0af855101fa006476c815f09ba136419386091c5209dc13e824504620c146c183f707c6164c824818d238219ec354882d199206940a880ff1fde00ec0c38d99043a09ac49443278c120064714827d01d209dc1228ed902be0fdc1f1859320920c0c2a8868b1a124b3436f864f2592177c8ef918d00e6127434886a924f24a2427d86b51fd9006618286090032217c6c1815f0aa20c9c355485f88ae116c13b92ca8d570064824815f10be2ec409286aa910f22b41bc888690bf0fdc1f18609018a0324773885f07c60fdc7f79007828239ea5d8c63d176139ee1a9827709d23796341867706ad1aae1fb83e320920c14966838b1c563b9c355885f8b2e0914136822e8d5715441fb8d83037e4b341f186090d16379401d8fc102b64a64074917b0dbe128e32784a280330c140af85511cf6095c0568019064f1bbc07e401982be15443048eed02be0f8c73d8231105a09f41228257024a006427d92791b12058a00cc15f07c60e2c73d827704fa412419384bf09b245ec00c43278c12) (q (ReplayFast.packedGroup 6 0x392400f80311ca617a472a898b1cae0c0c6d48289228e097a72bc8ab06f2233a72ace3b226623341bc88a29ca725bc44c8e3b06f22302724c13d069239e2718c0c50c791036062863d08192c161b18707910a146e1bf8856881b00c413a80951cd2024c2068e6b0b7e25ca1a4c34910fa0e1c45043499b1200c413a80c5012618f41a4840d0b8621ec1c3889c881b398c2fe8e6a869300c413a80951caa39a47a9834910f50bc60628e3083a306440f4413d8b7a39e404a80850126024497492eb1b1207444dd813d1ca6395c72a82dd0922146a0e8c0c501863a0c6cc81d105e215ac04980951ce6023c7268033003e143c1ff92ef1cdd0bc67418d99012a023c019801f01220d8c7248e5f05e2143c1ff92ef1cb9074606280c30ad6143c444413da5d636240e885bd00d602540428093027a3a1473a848b05ba1c1c04a8a491d0904f60e885bd012a024c24884f5027a39cc16e840b092201ac0428706827b16f4979840d0f1e3fc427a809301223964073813d070e2c12979c5bd081a431c24881d100d60214978c2dd21994bbe23b846311a10bc606282f0a5db462c45b4e6d812639b2975c6a525c94ba697386a925c94b9e440837f15ee233a972c2710bc61a0c1aa4b058126024472c8e531cea10345828942a5c720844c0829311453a0e06280c30ad9399e74185c11ccd4b860628639068a18f2740c0931ce202547408e830bfa26148498972978b183c5e2497f8da21b6c4bf50dd8cee19ec86e4d339a6611ea96fc24d1e19290e01b84c515d2290c24a4f798c220fdc7bc52dd859e034c05543138626040c19752dba33e15f296cc2b922192ab65568ab8a4bb36a404c4ad78d961b4c32d4ad3a4ba2b4c2f68ad6955b0f2c55642198a663f8a109c21304320cb296ac665065936f68cd8dbd1de54b4e613810d139d4b46839877ea59b11bc20052c983a24a928afc08322bd4b1e01981faa5831b54365857ca57b118470e52af84162e8a950c9f7021a328294bc0cb0d961b4c7f45293985217bc61752898d161a243468ca7196617a4656527983fe059a939c231214149c6345868d24e217b42f78ca2a4e31a2c3468ca524df17ac6555267882610c2931c6cb0da6194424f8430a4b31b5436586d31a1548d675386509a1706dc6858ce2a44f1b5436591d58412161a4a8c04f12a1473630b921885330b9c14c51ab877a14bc8e7519980b202c2765c2510c223b2a8c7c2511eab18442744f3f8a9e0fc420b4ea7894235e2003cf551eae3cfc0038ea6a31b00fc8d8518786220cba16dc2df05b60b4c7a0517b8db21b6c0dd4eef81be07148e644a380a6128a49fc611127d3a768bd8eef1d394606307845681e703bc07984e6a2ff15441cf517b832a3a725bec67924e12c2e5be838716153ec60e3834a850309c41404f598a9e1072283c6eb0a0e40125d4cba917e93d4e7d88f530b7e3d627d8c5c30b823ec274ece9d031e3a52777c1931ddd38664b78823047221523bdc8eb11ca386447741ef832a20243bd81eea2e700fc393514f81ce04e285ec0e702e9400624c85330a612d9624c853085df0aa416982ee94930eac2458408948f1a6434b8b16948b060c51fc021147d290e0ef8182948314242c34a3f806e0ff2519c14b1da5187630e871e942f1bac2c349c5892e0edc0fd434d876247da132c6091a2d085e10b8264858b0d344e280670589245e0958340900b285c52588051759201e0ff836b174520165208a17149613f451f8a430a9228cc27d8805100e245c52485ef0bda2914523859307d6344c21f9001025246aa48bc0830dde338c2be843103f2082448b4a2b80c6097a50bca170dd6290a399c73314961eb45228a2b0dd229242f48a47237228ca515c7331496285e7eb851514651eb612a8a1706721b6c36887ad09d1285e33d868323aa0e72399c733142e28ac52385eb0bda29145198a490c12158c1f590bc94571ccc5b28a450bde28ac52451319efe00ec08b833aa1833f048604a2ba26228ac8a3c367245d44c61bf8a16a17b42f451f48f98a921bbc47c50bd9f8613f45204b65900a201c12a8593087e13a436d8a3307de0f747bf83388e6742f452586a7073a1b443d5901300be4044524831d100a201c5b28a450bd228cc523922904e248ac3998358a17b441c52385ed217a2922883c31d0d5244c2872c2550b26437619c86db09d14306095850b083542f68998a4b063a20144038d53148a17ac5238a330d5209c4914808306b20a140a0922a9aa7182412a91910ac613a419e83b500c2045c01d4bfd825e354a4fac68109ce13841df91f6938b0d340e88138937b1264229499d8d1e4af23d9c55d02ea42043d94769938a1da44fb8e3b13560e1c4de4769933a27cc3b48bfd215227d25fec60912ae27c24cec769133a27145fe83030512020c4e74bfd938a1da44ce89f51b6627dc5fe89f1139e164c21f83eb21ca27725fec9f70bde407c4fb499d938a08c486e89f1133a27cc6d989f70d2642f45fe89f4a17b1b6c3669146933b19644fa922713ee42f489990c11339437612a899d21ba0c3c4de50dd84aa43744ce50cb84e21aa475b8b570bbd42f636d8eed033a148433d81570675416e0fb802c9f470d9c3d547698ed227124c9c3670f3709543d547698ed2264c3cd917f13ea3e8c4fb901f215217bc4f98e2913e1) (ReplayFast.packedGroup 6 0x3a4e003891f0bde2442670c00719c225a42f6896099c333840034e85a0561f8a465c367202621b2442c7db119622e44598e831109363e04780930c1a363a741c2931d03025404780930122026c7578e93087a05b44504e798fca204470c8d949ce309548f84269812a023c04882691ce23bc40ca8e969cef14146714e759ce23654062808f012217f47478333046247c431e4e71812a023c04882691d8d39be36c83eb018a00cc6f581fb085139b62a783f1044939ae080832f061e0ccc44e910b1ac139a676280069cb3001c42785ef0bda20fc41790a71085395600389470bde24f2729c5490a0a344a440c01f00622202724c32f061e0ccc11c88989b57141481c4d91800e23042f788cc9ac3001c44c85ef114533862f585ef12ed337e4c9886c92ab001c2f588e4917f001c3f785eb0fd505be00388210bde205a003c16f000e257a440c2fb04bd21ee30586508e0f0314061809501224ac2003c007018a00cc0fd8007018a00cc8dc8ff48a1f093418442cd859a1c1a1a4c5150d790a0e419883121ae20fa0b7c007018a00cc0b78ff50a1e07ea0b7c16f0506453472b428382de185c6d88905130a24dc34e82830bf62522141c0950122150467084e482df05bc14188231cae0da404992e7011e36444c589850c36024436c86110c2625bc4829043219610f44fa89488507395c45589851b3e1fdc4c580c5011e024c04882930c3618e47838eb10322082c78f416f800e0314963413d85f625fc43d4007850604f40b78349050604f4003897d119e264c1b3896f0bd248bc4c54349850604f472a816f863a1a9c89590c306ae1b440a69012827b0a0c4368707050621b41664007800e05bc352813d073a09c43758897059b0d247244007800e01d414192e711560c7413888ad050e0a1441182e7046233344c24283800e01d406282cd110222fc46789551ac209c41418cdf0bc1358600382cd12aa208c45f88cf115601d400f803112fa3584181828904be09944c286171b2f16445824d61800e0b344be8955104622ac4c589851a5f164430c8b058526180a4aac881000e0b3445f88cf00ea023c17b8da91d960a1c4c5896f04e217a44be48bf800e0b3472a4283803e00c435482711c460a0a440c007059a4b9a43dc08f0126365a206c36901310b36166816f05e20b341a4c3790a350b36166816f018a1a9c895913325ca1bac31c88bf12b60d241bc889c869302540478085012602443108f071e223a6478982dd0706122c8c642cd82de0b3417890c30a2a22c2178ce4911090b3616682db86f220a2166c075059a430c082851511bd0b360b780c5012600c46c482cd0d4a09d431e828504620b6c5828d2e85b71c7443d42cd818602ec047802f003e024435e839d0a26143436786d124d6083c6b0416f9c762bda09ec6a520220bc2003c88106920b3409e80c501861034353912b22661bac35e856b12aa36ac04a80c5000e18dc047809305b6394c2df82e51ce23dd47b08ead1ee609e4320816f1e51394e04a808f010a024c0488f651e0e3ac47bb8f7b1efa0b5c0e6806b0916191c230872a85b74b8c729862105b5394e28a880285b7023c04882db1d320aa47844e19912a0a4c4a242db86c6225a003c091012a031431b808f010a024c4aa8f531a5e0b6c0038e191ca601ac2e1848b1df63aa47ae8f5b0552073c91b4e53811e02140488f571e223afc7da8fb300d20aa40e7848d246d001e0498d2f012a3d4c04780910b8216fc0038ef89a5f34bc2e085bf1e71103609e88811b560d24049898512fa208c72988ab05261032729c13d110236ac411898511560a4c736808f0126394a697cd2f1eed22061a482cd018a024c4408e3b06060bdc4c2897d115618dc4c588230526186473b8f7704f634be2e18f3a91030d24166813d012622044c2897d1a5e0bec41188ab0526396413d840c9cb303140498e710b7e18f473b4d2f910225f44c280c50176023c017801f0126024431b830913160964308918f04a2186442a88ab059e115c47786dd06e20f9c1f589f50fee04cc4918949021a05b476448818176023c049912b22661b3436890ad0611103679b85c31ecd0d26166913d02790b3609e82cd0b260d248c780988693396444042cd827a0b3469780c50c7a10341a48e809a5f023c0498e690c2234bc8c782510cee0b3c368839d110139a613e80bb01320c2430484e90cee40444404e678c12436a731c67b23ad397e87984e8859b0b3409e440d818a18f40188275081a399a72cc0c5212618e4374828e881b170c20642cd859a0de428d82cd859a22141668e49870e216a166c08f01260264308836905992206467888106ea22aa6d5c08f012636aa70ccf410b863e2209ec13d1c3239647244e5d8cf6413a72cce5901064974431888906ea22c272cce591cbe1a9429c8e5c9cbf1a942898e5c9cb3007c04880c3033a00cc1ce80c50dd60254367856b09ca1b346d1808311a20ff404a808f25da09ac75c4e199c3244cc353912b0dd6396472ec95512b617a44a74e1992de38644c585e912fa1aa472cc27105e1386670c8e5586f222aa70cc985018a007c0498031119e0c0c6d488ab10460a4c72a8e1904be0a044be863d0c523cb272ac8cf027a0d9c77681552025394e13c83189c93020c477413d9c9204f4729897d113a38ec1bc88c49ca7))) (q (ReplayFast.packedGroup 6 0x24442b87ab181a1b7408084e11cc212cc269890e90af20e41ba8896907321f414988568ffb043c0d787e905660b9c47a87e50136386415847e986de048c6c58d6312750ace14180070bfa1ccc15983790fb11cce1bc87fc8bfb22d481588b6856705bc2fe8007012a0244159854109ca0c662aa8838856706bc47a809b011e024c70c82b304620c622fec7330d9e17f2399c7330462023c049881312b2225c14983188e67043c0d7816f0fd2207440587332076349c40b47e9835e23dc4ac88970fd21c5e04d8f8a8507043c0b783670de20e64181816f835e043c05d816f04b20a0c18485ff1b1220dc42f886f120e0ddc38b8802920f1c5c4584377812a0214049809105da0ddc6c9486f8e2e222242fc8e90e2f020c68a437785263d8c77e8ee3086e072c073837706ea1c5a41bc8cd11461dee1ba887e8bff02ec12c8309011e024c059831712061fd4971882101363aaa18bc31d000e024c2f683170bfe1dec176882d05263d7a416d0e511391dee12c90e5103117fe8728972862f4394462428399be05be0038ce11d263584715883706ce21b42ff88cb0f5605bc0808231010609c414382e717f6333449741af85060c5c0d781010ef60af441688379b220de46b0477b811e02444b28911036a04f473c4317821e0c5c4888eec862f043c436831d062e409c72a4317812a02442a284e50e0e155410586f30ef50a0e0038283062e20b474984fd126617bc495482d812a023c3078fcc862f0a0c15ec0071caa251c2f688d9214e2502141c9651b6224ea0d7c095011e06bc4b289071a7211da0d7c10f035e1b642a2886f04aa39520d7c08f035e3954307847f07ce23620d7c09501222ba425981af0c1e134c74941af812a023c7e6410f812a023c017801f0122043c08081af057a04cc8bd88370a8e13843408283062d1dee048809509c21a0433c80070d5a0314019838f1fea18e42ee877a862f001c18b8829226e223c27e8890905320a44194317800e39a4427882d0bde0f0c22d883e8507007c01781330a8e0c5c06280c300660a0c7fa924f0ad5203640680068507007c01781330a8e024404a808f22f61384340800712ca217c08083170aaa0a0c33c85dd0c2e3a6c003485f803e00bc099808f0122151c04a84e10d0245ec080803307861004274823110be13ec6718e6085072594003845b1102020c9238e61050644dc44b488192aa238a437c0071caa251c71485ed128120de41b810f0202220215ec10f0202001c6cc8837057a24f42f588d91282020c197830d066621bc118892984e20a1215ecd99021e040441b82bd1dba1f6e3048d9908ae0fac46c42bd9b32001c72a89470bda23644a083eb236608c4198830f112906be08782bd040206bc2fec70712750af60878101005e007c0998d99110220da087c10f0bfa0af46cc8929000d0af67268d9503ca001c04a809104160804377854109ca15d4048809509c212cc27285551b320af43ed8833107e20d441883cb09fa13423edc01f1b3200cc2008e73116a230445b88b30fb60f2c27e810d1db539ce1ca82e7107320e432a42bd8122025427086810ce21b0430484e91a4e1b7c15e83729c9b36640038e4d123e40ac4994e4d800e366472689299cc2080c4944d63811e02446b14e61921e13f44944e4d9b2a001c2f68d99018a025404882010a8218e427284e113ea15542ba84b30cf239345d783c31cc21f8442184d09cc3398482f89189cc340ac26a810d10693936062803311ca3fd42ee4e2b800e23ac2f788e29b2b02540478fcd12ca15143078d610e0e082c1bc8d9092cb15146d887069223182c6d880c301760254047913b08f6154c107486b812a35ac46c45fd8bfa24ec087883710d6031406186ef0a1215242b6857c8bfb20dc48385fd0fca0434440d137112917f62fe810e90d707940038e55128e17b446c89410106429c2c988f5231e20440f3890705b61f942fec20112750b6e04d906683cf142c715410f821e001c46c8083175a13ec0b3410f811e02440da810f03ce17f43ea884905b63652414c4fd10690b6e16d882b1b521fe41498828908736643f084fd0fc51f3627e892e8bfb001c0478091036a17f40038d990fe624645cd895909f6150467145fd811e02440da87cd1d3a39d20f3c08f012206d46cc800703ce023c0488e9d0bf9103600f80311b522e8c181825f050210322fec0070bfa36644198bfb106917f60878d99000e17f44888da70bd621ac46b891504e2020c1438881050917f65fd90e71255043e6cc808f012206d400380c5021e3a4c42185ef107e1fac2fe89649087023c04881b5018a213c4c085fd0fe9043e6cc808f012206d4062810f109e26043fa891f0bfb3654134810d0bfa3982087cd99011e02440da8007018a17b408786370fde25cc48a88431b2a09a42fe810d1d1d043e0878e4c9cc318e47474e4d9112020c0b38511112d2036405902b10191f366cc81e79d0a1f82087c5931b32023c04881b5012a02140498e990fe61f543e687e10fba0c3c8c78083214e1f4c3ef829316620734197810f020e05d43a38749005244043a7919b1cc239cc726843708c20e240f382e5236d3a662c98d951d320c3c6ca8d99231e3aa41498e9112313aa66cc8e9110153a66424918f05261fe274bc3eb23653a0641092e31d02240a736c60f1cd9) (q (ReplayFast.packedGroup 6 0x6d68b48239065a19942d583c3248e3982042c01f0062042c0d7825f021e01ec04c80950122020c2858d6b036a09643fc87d3100a0c4c40e843d161e410c16f8269010a05b47854269812a023c04883331d46064c77a4085821e042c04c881d087a16343e780850b4a08d411d91510eda10c42d98405097a0eb212cc10f00f6026408581af036a02546b5801f0062097c06180bb011e096441888490faa026c21e84690b4a3a8a12cc50b01060e4411c832d0666199408085ab0786491c12c41b58132042c0478091024a06d4100883b1026369444b41af800e02642f58379113a441c28d416f8216026406280331102200c44488e9052648641ba861710c609c48ef413d825e06ba085c13d00f5026603d808f0126026441f810b05f60b1c11890a11131042e40b801f0062026412f883f0216230400388e3010605bc1bf887882df0a14144827105ce25841ca90f103ca13ec0b381011c91042e04c807b003e00c46d4830304be0a240418881081a082c4a74099913201ec087809911963bb4080812303ca405c3f5409991820de444c407b800e01ec6708e2b021617bc04180991ac205bc6c8826904e20dd443c426981760a14287828682df01ec04c8007021617bc465812b1d2640ac495409980f638ac0418ce102de364404c827115ed026600f8031013105be03d8007021617bc41f807b1c56001c08585ef010633840b782311ac20dd4494887882df01ec8508d60821705bc42788a304d21fd409180b3021621fc1ba88cc84d305bc42788a300f638ac041800719c216f4087808f012602440b68e951dfe396c01f919b0e12420c76789331dee40ac1018271123e13ec6c4812b1bb905be03d8e2b12d2020c670816f0fea0a9c48f82690202369c43f82711dba0a12153c007021a439a134c07b1c56142c04182691b22059c105895a84d301ec715850b02de001c4b4808304d240e425989330d2e228c18790a10b4219a2134c391018602ec12cc20f02cd05be03d8969011e02440b781b50402256a0b7c07b000e040409290e71d250266143828505ee097a03dc10f01760254047809304b201ec22e80991302208421e8e8125c61fd47578269109e05bc1568f630612367c4ad4269824602cc085883682df026485088a28133043c003825900f609a421e85ed02de0acc18b8099057a0b9c1538293199a3f2430382310c82162491d843e854f0a9c40c42bd800e17b415e829310062064233c08306ef09c41434317800e05bc12c807b04d20acc05d8309057a0a4c40642bd821e10f404a80931f92190c7b142b3911e40ac44842a7818a026431c91ca84d30a9c087816f1232001c13483c30f9a3a22134c593241a46cc42482312142228203dc07b11fe0a9c85388e880f709a447588a304d2001c481860f021e05bc48f84b7214e0f9c4bb85630d2a164403d82bc84d3096400385ed04d20acc18b83771112429c44e4377800e17b42338231021e0a4c66682e70c86180c2c48665234a0d941f3816d088e1f7218bc2b3000e096413485ed11a223ec04183170462026444682712226333218bc00711a2020c2f688fb04b20a1413880988567001c12c82690bda02ec184837705da0acc4378ccd06ea08c4233831710c9119e30791811c520f9c4724269800e17b4134881886ef22cc46290a711610ace003816f056623c481588f28567001c08782bd072a07942f6816f011e024430782b31cd606d2159c0c5012a00bc00f809302660acc31b89150fde04346b642b38b260acc85391a511ae0f0c84742bd9cb220c2159c7dd214e1f7a134c805214e200a12cc16f000e023c04982590c220ddc128918f059e38a422b858906e20f0c1f382a704d2240c2f688fa854f001c4c085ed12e509a6087843d0c02119c320884f123e228c84e87f482df09a40b782a703ce22c2153c1e71b7623a40878e6d11a210f440187dd012a023c04d8eb482df05bc134c1e706ed05be134812502020e440b78e6d021e02ec04a808f01260c24159884f1206260441087f5087a026c7598eaf054e0cca159c007021e17b415987f91006206419983eb23690ace73682ed05660ccc89b823111123a5c44e42b3812a023c42488310faa10f404d8eb284d3023c04882bd06ee0acc13481b503ca3f644754269857a0ddc13487dc86ef001c47585ed127e2392134c10f057a39b415988eb05da09a215ec50b1cde344a134c8d111d20e5421e81e504d10ace40181e78106079a0b7ce6d021e146405d82590256232c2ff83091b12217c43781af056605bc1ba87fa856722143ff41af86de15448e9416f86ee1dea087c0bb021e05bc6cc812b112a232c45c81af057a39544a382590bfe251440883091b120dda0d7c10f02de3664095800710d623d40d78811056624f42f588d91282142c0418ddd1c32362405982710fca36e414342b382de043c12a87da835f363c087416f821e05bc6c781ae8507048c8e941af850606bc39987fe835f0a0c003810f035e05bc3f482b305ce1ff42fe8007105a1f5c04d86a08faf210c3f087d90fe63f0c66687d7046230340808bfb0fc520b647888ff111a33341ba823110ca30340808bfb11e51a86003809501220ac415a823110ae150427284e106fe155433c868510723a6c19e835706aa0de40a482710d4220b4927888090af0ad411882b1012a) (ReplayFast.packedGroup 6 0x7460e181d096f3070c7c24b0b808a1c9a521c44f1485267601a899c93031a044c04173839a05ca581c48b1d191fa622f87e8921f142c487438b8cde0e2a0bdc6f302f52bde309909695eb12143c646378bb218da39bc0950e6d2bce2a7923095c349c49444adf8a22489a56ac4ed20452b360c78ee49583150c5cb4897835a225a0ebc1a103ad2ad60ee903e953f3a6c93f4a8f8922357a53fc325250926e61b492be8b9714242e5499d80424a624c0c4c5256525de2a2929a871f152c1c749738c2243b24b4c2ff08f5087e10f828692cb0344510496181a2402a4adc05f201925660e5914e92ab123422f8953903e4914254435186a21efa4a7c54b1052161a4a3c05d076211bc1fe49458a663faa4a0c6090c62104c887438b8cee1a0c33e838a927b152c30783e708e924ee377915692671f24382492f89fa3ffa495c2eb0c46192a422c8451599247e3458dc4923310cc39f8430922b12fc45d4911893a4022487c12907da106a422ca9f108a149c57049079c161e1c271490387b6105a46ec50911b921262a69002908b212480f8adf153e17bc4228ad491ff0bfc11348fb8c421922479c68b1c6d21264248a9e8eab1d5476c48498a22149c37788f30afa152455a909915c121165d6884510922b0427e8ab507d6394c41e812902323f04122888e82f715240bd48898d1a222247bc6ef0a96160a47ac3f11db123ce47985550dde2b0468e865091e71bbc36c88f311ea490c57048f5958223d454f850520562ad247ac6d919c523ce1058a8f06f229fa478c61106d20bdc867421d8d0a0c8c0c1821c91d723ac68286291a0d23ae30d86211a0523a689881272025239604d82b491c70f9c72348e1a46a196a46cc54f082d0cc618783309197162c6e74207840e232a46bc4850955187602583d30c3a027a468d2d50b512336314923e91970c041d046fd890a1bf2462c683064a0c8c6f08e4691830f9c8c048bf80e64a2a45cc1830312077c24a48b78f7e3fd245ac035007247ac5e283fe8ef301843bc48b381a202ba1ebc5a5233638fc1eb47278e4e38d2458c1e9209a1d0a451c48d1acd22868cd84851c7902662a4812b09c61a1426084c30131227618e899d23392266077818483af03bc0eb8184912f034444ac05901550e2e3df838a9123462c581488f973210fa1dfc3bf08b1223630586ef1f8d22263778952910b130426c46ab8d5646445cc8de123c5220628a90c290ff1bc43069062867f10fc22b86830db60cfa1f9c3f3201d21f61b3834090f3164c8ff486f863a049c19e486b81a60a1a432c3710371217e27486db0f55216e1b6824d0f55215e23f847b0762473a427c2090b09210e04a8071220520fe04a84991aed20ee36e839a90731bcc41bc36b1795193e347864e906b0f947ac48338d7e044a418c4fd21a920b692f815c90571b3c414c6cd08e920863098dc2903b4a7c3734819890e075435d481786ce404a398c73111c23164633481380ba4ab210cc57504311f7e02191b08bfb01142fe473789361f7a1a7c4850e6d08a6114834f04e920460e48d7e901b14cc2b6421989320862405c519248120160bc8519239d176e8e784550a8a139a2eac5d50bb61a1a3f0c1c90fc1200e24184a88fff0b7c95147fd884a0bfa3fdc62509511fe636c865a8feb1d048b5840a8fe715241cf47ef8bb207ee24f81fa8fd703640b847e989060e9c2224637893e18da3f2c64705e11e463c885f48fc70e9c82847e1890e3f42007c7a10f3a42ac00747df80da035c06647dd838e0b5c35d47db81164bc23ecc7231ab91f5e02189b88fab191c25747d3893246aa3e7c5331ff51f3622e90d28ef7138c46e88408edb3a746da47338e662c241c38b7a8e670dfc1bc8af28d432c2c1bf837915e9087e10f82888c8749d4583838716f1181e5f789c9021a2a4a2ffc55308e917f670d82f08a5b321c67e451b838a13c409d450f890a12ba236c1ad081b0164099431780ba1a2c3468316875b0184099431787624b32178c45f1fb905ae345868d004605aa166ce1b095d0af68a484aa85670ec41ff42a7802e101a134c1f90afd09660fc8580835f29bc50d823916a5043e1bf928c82171a749024099a4560cf203dc51304b9007e236852d16c9001e04c800711620de44444007800e007c03d80c50c12095494091f10da23cba003c007175a043c041801f00f6001c0628033021613ec0418609018a398437784311e5e4aac2ec91f10d5220a48fd8354821f0264166410b87d6142c76c81fb085d026603d822d003d02161818d26803f01ec003801f006202642f5810b010a043c3ff880310320c0c0418287051209c4436825e821f007c018810b021e0ca412f80990472021400385eb035e23144588083050a09c438e885a835f007c018810b021e0ca412f8099047201ec181828901062204140871d10c5043e042807b021e2204458882f119621b4776830304e20554143410f810a042c03d801f0062020c087825f105605be1818288821f021400380990bd6043c462910705e1043e0418007013217ac03d88cb10da3bb4181913b0202048c0f2828704e222fc70088fa810b01ec04c810b035e05bc042810f10161fe415387d3102606d62a68201249d043e0b78085010606bc003810f0132025404781b5109220cc88a883108ee0f0c4148fff1069)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x23b477d8c291dfb221446e48ed9d7223b477dc20104e21aa400392290a22020c0b381211bc20d5277cc083024a142c93c4ef584e24b2c778c2711de93ae675c8ced0bda33a275ccc4b04e21aa49148bb71d722b2418e83591dc7001c041886f1de1205e18e88171dc603b41ac4ef58d52177c75b84130c713bc6773814100753b9e1368243050921be129886e9dc735e47d14eb9a14208c4916424786da0c74791824706713ad681592929a1b1b6420b4b719d2230c24b1c32112c5255e75a88a79d72229c1c38b8a914f229c0878eb916e22eb41c384fb171a255c2a485551a19255e2a48e9b0c2e3c048a3895696e33ae4453810f1dc63b9c5b88387170a2e2c10590191dda29e2773cfc31d713b2e105802c9d73229c0878b1d15ce3b2c1a38a6710fe3ae20bdc55502f53b96377854b0b0d3b8e0878807114d258e2a68201136e3b3444684a312c6419276dcc410aae30d2767c371014e154c0dd4ecb962a40ac58b4a418a861bcc1058a409baf1bcc6eb48a7914e3ad659283871729229e75a88d9070e229a327c54b0c9d3b2627d92611635229e4538b1c9d8f153410081b9156a0582757c37f17a12dc675789ca821f043c57e810f070e2dc268bd1cd1a2d3b1654e8ebfa22e28ea75ccda51429287e38e8afc92af255c53c8a1f171e445c90f888515cd02662848098868f04ac1a34eb5948e1aca17cc2f9019907c60b3816303e2051a167c371059d3ace4b5826f2381236646c8b94910b1a044424eb186020332757c9d909fa273270cc0d3015d007600e8e188127007404946c7803a1b1a6e2c01d1b8936ee00e8dba9b9f00746e7495b803a256a68ac01d1a292dee00e8b7a9a1700746854ccd803a333210ec01d043923a600e88e891c300744704ead803a44b204cc01d0131223e00e888e918b0074462483f803a20fa45ac01d11693aae00e902e913b007444e4813803a204a3ecc01d0fb13aa600e9290973300745cc4ea7803a4a5a751c01d24b1354e00e8d529d3b00748984e99803a3a9a355c01d0d5507f600e81fc9d2f00749564e95803a3dfa6f3c01d1bcd378600e8ee69af300749154bc5803a2f12598c01d1bc1261e00e8d7890b3007442c41f5803a07d2183c01d060d25e600e8fe8848f0074123424b803a092a066c01d019900ee00e803a92d700747e0464f8c26193a49ad133162d24868198bfa8f871f0c272490b82d20a2c59848eda05630da46ccb8d0bde2e4a167c613014e0b3a14cc2990c95229e59185ef1649221e8158c3890a324bc61e47ed87964242198cc3124a2316a08dcb17152e273480c8c22818f007492940738c163f6a038c01d011e103401d8fc100df0f7c46c406d803a04b408d401d803a3a5c063402b874a0f4a00ece9500e201b4142801d04aa2144118802b02020cc4453402b80de031a00ece951d32221c181898705ee01c40368285046201cc00e802b12d6097c1b3890b09f623b43f68935124212d426981010cb20cec72e89789217242c74acd111d2a031a6e8c3670de6374274cc07100da0a1a037c88700de01b4105815c9d2f144c74ac88700de01b410581649d2718a490c4d218a863482747c485080d3a361b880a70c260b4249ac51512691fb6285812b0fd9221e0368887018e144403984309d1734440b24e85825e0dbc8bf868506753a06284889a8caf1bbc32b4e778a9215f2487c5491ced0d1e1a3850b0a12243c8a38e8118a217bc625490f921e3a061a3850d0a161424629490f868e14241b3901323a246541a3c3670256404c3f6886d068d1fb6036806f02c50d1e095887d0fda1a1420d8063117e138c36786d9064205fc33d834706ce3a04487803b07c6406c1e182310d0619ec1cc82770bc6312c39885ac921f243c89883db21813a0618f87ec9cf3183c7874e758aa21072739c6191cdf363c3244a5794ae13f452646fb88c21bea735cceb05262eda734c6d30d96194272dc89f221a152c11346c781223c0a2eac4e30d8e175272cc3ff07f639563078e289c9b0ebc21180c11fe91fd63fa81389c93022c0448f049c7f124c2054e3d890611842549149014138de30681b69c5714142a4841c9c333f041cf4a8f81122a3a700c41121f1373e5bd841a9b8b1b043438dbb898e36ea6e1c2010a9a21926ddc4c5007536e624491c69b6b161c0ed857c9b5341041d6841e9b3f11c45104d99993e33e26cad19b0eb60104745451d86da14726c9c49b08a9024e0498fe68e4302243904d9189de2562408c483102241b26c7c45f0c013626244925a9b0307640a34d7f81160b4c866478d8db21b3492b47898f1a01143c44d778dde152c32d847b01a611d26b6c67b0d06177a23ac47b203a11d2685c6dd0da21b6c2888d0a93d7276c4f789eb0bf628126b3c49b0a61358e28490b9207135861b889c106d2357e1bc89c89abb14145d74d3d87ca2eba05bc325016d34e628588349a6f142c69b4a8985f634e253bca89133605b453b48578dba1b6c42b4d398da2349a68ec2fb1a4d268601b8025026518ae4d0862a9a2b0904127803a93430de44d04ce19ffa0eb24d0c3871341337e8628aa2999b1a0c1929206990f33d48b88cf698b31b7436d89f5083d28fe51f8b9685c30b8416e8f36979719ec3398bca93f734f44fd4bcb8cfe1a146c0426b9b3209aa5cbc8b909c12dee08c81290075) (ReplayFast.packedGroup 6 0x3e1c5b385b105820a147998ebd053a0aac7b74b67800e401c35549e78bda30ac04192471935221e13088c50d26221c5d48b670bda020c2888baf0786259c874810113ce08040b34c8f89fa32ea5d4c261118a1a4c5b385ed1975221e2f6888696fb472c354827116ae388a5a7c13f0199098600888c50c6a1a4c1148b4f175232ac6579071191e30bc288893d18da3e9c2c891c9192a45c46ec91090a8215542e8843504c22df424a4ba980222eb427e8c3d0eea2ea25c4c6db0d5524f649e83e7138a02d25a7c011242525066dd8494918b004411480070d5209c48e58e23111604fc165489b84ae091401d47ef800e1efe714919104ae00ea19fc96b02fd051621f84570d02343200ed0130dba007207fc007087e0cfc2ca8597023d00461148609002203fc0db8007118a1cfc18286090d561aa44a08271028a03323aac5410ea905fe5bd817e8eab15842c140ff8452004407f8609064e03f4003919112d61a4c3aa8b8920711d560038b7a81ff08a400886ef1a3a08a400886ad003203fc37787ef0c12196c13e827705ce300c12b8b4f0eaa226c3df8e46913708a400386770d222e620a2c14506b11fbe11480110dde349c114860900221ab400c80ff18062d3c3aa82e70d5a0064304845702be015c3dfcce1175a13ec95c912f02cd1d56377808481ff1aa476c859304e21d541f091c08023004411480ff0c12001c3558083028204546888162804329f41bc8a8a802303fc1148609000e1aac0a08083045a00447458cfb1135004607f82290c12001c355802123221fbc462868b1bd61aa48f88593128209c46e28e030a62388c21080110f7d3ade1f58f8c83f707ec3284eb587d6142c6bb4e379442034c95a489b91361952709c14306a5380e21182791c45373e5f884fd17c9238e85a81628fdf182400386ab11c6165433b88c101063dc434882770fde19525a7d191000e0c7412a856309d20cf42ca811f0ad103fe114860923221ab400c8007045a373c19380fd12d62dec6f0803b028203fc688816102c601fc5a74dcf8d5a479244dc74b113618f26bbc327000e116c34085971b9d25ee1f8897b1e7d33ee3048e7a99c7001c19383f11cf2116c2cb8b7a9773030444dc0cb041d0d4643d860b177235da114ccfb0452338c44d83510e7e3c126ecc5bf09da1b9a67dc3511136338c11485eb0e7e2f641bc8b8e98fb376425184328e7f1bbc2889009175e1cfc24e849f25b5300e43d860b21a235da5dcc6171c05296e63e8cfa8d1b40ac4f342299772300c52d8c4b0d1a226c2858083024a3e3445d80e90451296e5dc89f11896300c44d8351000e142c0418cb91a7a31e47098a5b04da38dc66884bb1f9633aa71bc50b1a463c045a04a5b850e0a1417382fb0462239452d4e138aaa45bc66884bf0a86348c5a0849507b627147094c03a2da2ee667185eb1136300c1bc8bb88453058c1f686790d0a130c11483549adb150436f4d418a164022671c351188f0c0c6234cdfa2de3342660c9250932303a651c845155e2b2481d8aa8948b34845228924988f1bc40d28398981f12fc2a18b97972e03bc27045dd8c6217720d2c6db034910761f6843300aa107227cc40509f104c6377919e823f04c408f4c07875e46fa5e0c59b17812f1e2b581df09c12f06340859916f6138a43dc6ef10f51fe63fc857c94831bbc003860b1276238477249fb85f638da0fac54d03ea338a44ec4351581226e1a882710d52001c1aa92e506a635b424f8143019a3ab403f837686a31ab41a8889b0e621dd444e85ef113617ac6078379178d2746288914509a1226e44d89d1031a0d4444e86ad13f63bc46e88cde93f709c43548ca319be236618e8354913722742f78351113623647788c3c930303bc0c448d991360d444e8818d04e21aa444e85ef0d5a1a4477888d9148226044908c46913727440c68351113a17bc44d8ca31879226e4e8889d0bde0d440c682710d52001c3488ca3204a30bc284888502fe226c0948eab09b20ebc75b49d193a20d4444e86ad1de2350441c835093a30d4444e85ef13a227a477d8c3c93a30d444e88efb1dfa3ad24e8c351113a17bc65189fa86a322742f585ef13a233ca114c00704da08a401d83db06a210ba5dfc4a10199274644e85ef1dea31423ecc4bb19ad1efe04180070d220a143ec803b0f7e10ba44eceb90d5a227439889d10eea30241bc8bc0823f047c01d49818a8226045cb4a4185fe426c2f049d1913a1ab43988eb913a21dd61058511175e40242c28775081e1cfa4e8c5ed180e0de45df489d9d72330444e8ef1186d23b62a08586913b33044768eb90d5a3bc44e888d9113a310c490c4bb0aae149244ec8ed1d723bc413880070d822604520889d12424a4a778c6a904e21a44105800724523bc428880830d0219f4337828512b6059a651cca31dfd33066608f0597ae3c0e1bc8b8c913b1aa413886910d1e21bc44e4f0187b62dea660ceb919823bfe91482710d52001c041869106ee0a1468a8309109f49044274cc191da3ae4651d22904e21aa4003851101060ddc1428ca30d2235e468a90411faa059a348c3250d21328e360868d097e376c08c895a91db23b435687311d72328c6618eb9040214440418167020204945fd8ca4994717b466085ed040214440418167020204945fd8ca29853144493048ed9d72)) (q (ReplayFast.packedGroup 6 0x94471b82d093af18341f88d7492e715248c244cd8c12338c132c08500221ab4132897312ae08a448b83e304a2275c35784cd05ee279c2f6837f17b9279e042891706fe2f62266c3710c2213324ebc0852032245a453c0110d5a006445349d5989a17ac625497384ca27ec1328085189a17ac625893d98ea2a241518972899b3a3416880a502bd0cfe58f8ec518a90996132833f099a2a5427e8a96899b13ec04284cd122e274418683e31d221abc930893d0bda0dd45ee493d86ea2f62357c9d30bda275a266c6af00221ab44538019099a2e141c38b14899b24f411891ef1e4e0f0c2c48967099a0cac33449d1972617b45c7491780222c7c2f68b2284cb021400886ad114e28e458d8b8b189e09941ba8bd5100e1fbe62885ed189909961498a9900222c6c18689cf189a3a442f6859106ea30bc301826517a90cfe7e1833e87c730ac2f68c2e867f021400890f1163d099630b8264810b021449f888682f718c40664085810a0044356895702f60cfc12a8916867f2744042817b00221ab43f7895682f7021419f89d502f6004442f433f867e004404286ad12ae274452385490d6a13ec51a817b07c60dfc541433f8022021419f86ad12ae46ec0bd8b21142a2c8c57e89a316260bb404d82b105262b9a4e8c01113a22c6a48bc0071bce46ca0bdc08500221ab44ab80ff13ce1bcc042817b0d32004435689570d6a13ec48b8a358a92051248bc33f010a15241f188451542493482f43e3810a0044356895707c60fdc2c9891693cf05ec4e8c9d1046228d24e8c08500221ab44ab8593236638a41fb83e30db22a6448bc917230905ee0428011067e2c845918b1b02f6417a19fc88723e209540428887237647c41188ed907861ab400c89d113ce0cfc51a49e780222c8450a885d10c22bf44d18a67162643dc87d843b086e0a44199831307061f6c08485b293a3221c04291bb23e208c400889d113cd29466078d2293a31c744e849e78d5a00644f34a358e3a2a624f3ca1513462c4c47282e71ccd27560038098833f0794080819e8fdf235446e832709861fba48bc0070cf23aca46ac5090f19234e12a8f0c81ff001c07f8d0f204e0f8c18f811e9093095448b433f9db20fdc3048327000e464419f437d83be15aa08dcfc316a50216443893f0022046c58a8eaf010a046c6e88c26810b046c0088b15152a43cc08d8a35152a004458a8085185e1a646168887236638a41e186cd0db2183c4248bd1184e0df47e184fb0f190df61768c19061a235446989cb1aa2239487b832f090608cc11b837d06f610ec08190689093309c6ea86b48237221c08d825510923c3408d48498236221c12a811b110e46cc714860f1ffa47ac36d86d907860ce41a086850202018426b84d51d2e12dc5cb8c2482fb095472a411b909213f454b884909fa13ec443817d0236004442f8b170e3a08c43c68e2890bf2c6c5ea8375171521260088849232d046e008885f09fa046a424c849110d2316684889a909321247df485fa32e2314424c23110bd05f65d684fb110e05f44ea884924c22a62424d0f3109127560088ec8909346cc71486cd0db2183c1e1836b09f6259c080920b02d2212451c8c4f196e2e2a0becbad010a221c008817d14ce27461c38a7882fb05f4118893d9b5e1c744d1417d89f646cc71483c30d9a1b644b390e925a6275c4ea820b02fa417a462cfc31346230e08691531f3d217e46291b2810b221c8f88255110e02148f882310022230a042c085002224f442f92b8927b24f4443496389a2135c25a810d14d924f676c88c5878647a2461cb150e3a2a52042c6f1010a221e00886ad114d217e27e884d86fe2c5a425c6ef118519fe34786f906de048c33f89628eeb055c1cd45b186e223ca29dca8912e50f861f091a4873f164c71183af23810c6e1828d2685830fac2a48505028908a655085ed153903fe12a80fe828b001c0a2839f082d038e11881448023038c11481e7063617b4071822900220f8c29d8c390bda001c62e903720be42fc2aa8c4d188a142425f817f1cee1b348c8401184520044071831b0bda001c2d882c1189a095c12285490a1225ac20b45b1800e1aa42c9827123961364711888b027e1054066443f82d232da18dc0e30452079c18d439f8982130c44d435f8106142c219431b8022231431a80e30452001c18d8c630c520d7c1fb83e324aa3e5c62885c31ea209b419f435f8022038c11480070582095c122896b1d02314218dc011118a317a160c007087e115c34085950b2e1b645bd839e855740ac55f4261a14a2ada071c261002208a446280e3055617b410d8ab28557086c55b40e38452086c1148261118a038c2f682ab157e13f425a89d115950aae54e821b90de086a071c2290022098416080e3002208a413083c307de086c4978ac28437001c12a82aa81c708a400882610eea2b0c27e8261108a004456184b5118a41bc11485b105821a4c1a180e3127a2b3a071c8450b22212c4268aab09a619a430184d1009e0d7c10d80e3078a0c6a3bac00704aa21bc6068117111d0b0600382c1154116c60038adb0583095443782ab981a217c14ec1171731098644382610bda08a400388c518560a743088c75231e1aac66686771f310a7644382610bda231461580831952186c0088635045229444f383ef07ce326c3ba8be905da) (q (ReplayFast.packedGroup 6 0x94c121806c8193032407f8085000e2eb427d81f50c62104c8bc40ff81fe0662096c36f0f6e0d040968e9480db0dbc0368e95067503fe40380c9819239c407f819b002218aa0cdc0c90336067c1bc837f0022001c04c8aeb2056462a0cfc19b01fe00440cf80c90022001c04c8b01070e40ac5ba419f95ca2c245868a130b1a0a4c1a8860315fe185c04d8db70ca9066e07f81998022190a0bfc0830256142c0b3816303b2083a0bdc12b10e105e602f803a81ff451c064c011010a03fc8538ed9078647c411885bd0c7e167c2f887bb0f7a11240bd884502fe03241c389988193004404280ff1f26429c76c83c323e208c42de863f0b3e17c43dd87bd089205ec422817f0d3218240bc80c906fe282a0bfca69132e209c4128a09013611ac87b88e521f610f421d870105a6206474d417b810a03fc8f882311f2600440bd871d134e40ac4d4417b810a03fc8f88231214e3e4c304871d046200440bd81b705ce36bc50c88e5164d05ee0088daf166905e611680ff988e05e400880ff13360dfc4cb40ff810a03fc0bf8179188e05ec34c86b509f6066c48788f90a9208a40f281011aba06641ed84db02d247dc270837f14ed066e1c38a7c82f700445348a0901362eb427d8a6f121e067c114417982f205fc0cd817b061a02140d78fc3065e040427d822913e106be88b832682f705e4042817f02f60e443b4419b82f205fc0428011135a26c44c682391ade0ccc1e181011c5626aa0bcc17902fe066c1868085035e3f0c19784fb02020834114cd230dde243c47c85491b6a36ac0c590210cf21a042ee420d86fe30020d7d117061a1a647e1832f09f6040419685a10cd212cc81c837f145d066e042830302f20c34114832c82f3311c0bf80ff0b7a18fc0428011035e17c45968a1d16be21dc43a8b090f7a19b4349831301364204106839506f2066c174838302f215641a5420d83ca243c5a941af8022311c0bf8085035e284c106839505ce286c18c88f8841b07944878a1a835f0044042817f188e08e4199832d020219942d583c31c5649d4583417b86061bc40038505121e15246da8655041a05ea0bfc17f035e0044535838714f506be0bf8011035e269c4ef9117132106be0bf80ff0b7a18fc0428011035e17c46358a4f166e19b404d830d175a1c4c19784fb021231f48cd841a835f05fc07f808500220f8c148871d06fe06ba148c31314322c9c59d886910ce08e404d8d2d1f7e35bc14884fb079e0f1c63e899f0837020c72743e382fe03fc042830304521c740088a19164e2cec87d829315d508a611887d082ff0f8c008808501fe05fc114841b09fa0cfc0038ca31a164aba20dc01101fe05fc7e1822887c7004407f817f04522eb427e8231010a099419fc37f150d099618187d0845329a4538883114d905fe0bf80ff002208a438e801101fe05fc1148265064e08e41bf89c6864f0dfc4c7426587220c0c3b481a5255d08a64d289ad136243fc4c6417fa03204340088b9b09fa439c5a240ff810a05fc07f41af945a08e45f3417f8c16153c1f28d6b08fe44342168d371ff503fe07f817f22763f0c27d8a4106fe373a0bfc0850022286459b8b3b14d608e42c68bad09f645142d540ff81fe0f0c0d791e909f613f452089e481ff05fc07f41af81fe021480c8845035e08a41e1892f1ade2af2114d239175d06be422817f078624bc55e85a106a22aea0bfc08502fe443491c843281ff004407f81af132e26b44d88ed5131906be07f8011035e0f0c11488451ade29c2114c011173613ec27e8a41168506be042801102fe443421984fb1736080c53640ff802203fc50e8a09131a169487440ff802203fc4cb8239135903fe0428011035e0f0c07f910d0d261ad427d8432835f43a44228a710b1a0d440d7417f8c1611dc23f85451ff602d207fc011078616940398b5281931ad40648aa511ca0b9c0db8aae819313f455d8aa7036e0b9c4724085845217b40bf8085122e03245ee837513a1032606480850d5a05fc398902701fe1a0c1f1920f10a108a6042817f0192313448b89d106ea37445ec417f8192221c00380fd84aa3c9c3418d5281930214064822904ca0044356895701fa463c340891702fe17b44b98c5082ff46142a48c4c81fb099406480fd010a08a40bf8551122e00443568957000e461434084c10986226c46a84e881fb09940bf8549010a0324114891701fa17b419f8c6281fb09940bf854901fa021406486af0452245c34c80110d5a255c62e8a3b183e1ad48c284fb097e05145238c4482ff021406487ee81fb0044356895704ca183c67140c9819209940428a9d0bd62a6c07e80070c1246444b5832702fe2a64064c8a701910cfe186843909664612064c265010a03244eb80c9010a27ec4ea40c98192099419f854913ce4614340871d04623c9a19fcc4f099a279c1868265067e3f0c197843909f60404259871d1a46106c1e18c1b147228d48fe88fc946b10f462049e784ca03243048327000e03f48c8896b02fe004458d44cd899a032619f85eb04ca02140088c57163a0c344f38c1d0872472425980c91885279e6018c4a867f09940428011163e317451d89d3061a0cfc30489e7183e28d427d832f0202348c6228d77148f10f41e190f6946b02140088fc3163d279e0088085099a0cfa4ebc9d705a3183417d8a891aea) (ReplayFast.packedGroup 6 0x241c0f0826884c3021410681f1016209841868d9b046f020c100851102cd07c60428511002207c409182010a9a0dbc0dc8d551bb907c61488dd1010a14441068011000e0264041811b03e22ebc804891907d222fc06088ad0612087a0f8c11b041a08dc00881f1205649bc2ac4291810a001c146c255051a0cf419c811717110a36341831f06422cc4906423b857e18b211bccc30bd6331a08dc0b1010a08dc058823b0236095e04285110bde08346e8825706a20f8a12bc5ef010a020c00882570ac213f45f98375174d095e146923c823708ec0428511016237440428083041a046c12b83c707c5095e106801109fa0a4208dc20d010a004412b811b051b2fec7ff81010786058c217813509f1095e7e18b48847702c404284cd046f164c0038257241a43941ee8e948467094c093887c842f17e400d40b181620834119808501c62b4c16082170bda0aac5594233810a038c11b80b10582004412b8511010649241e1823304760a34497833e851b0dfc542423b94d624bc53642378162038c04282170bde08dc5588549002229c4081837f151908de92483c3125e2af210bc0b101c6085c2a48011041a29cc042810306fe2a4210bc0b1041a2adc1068ac309fa1fba081c511020502c611b82170bde17b405880e3010a152410680110d5a0b046ae903d13f22d741e183e51b4e461463f84b3097e336c52d91651f8908de07180850162141410b85ef0582152420e8d5d07ca00446a0841321a608dc00380850a0a15245e0820d230a19e44b5826f0c72177a11bcb5f168a186c82f90bf0aaa2b045a642178162021407182c1041a14142a48d5d078600440818109061a0044106808505821a4c2a4918509661c7433485a1087104263498b6b16c216346b7846b02020cac6e08daa816302c40718085002204242f6821723c22ce435a8da709f60404041865f06fe2fa210bc5ed01c60214924868d078643a2084c20d0d2602c408482172032280c4ff830d223e1ad210bc109010a038c10682168467082c1934217861a1444041832f0202197c1e34109810a038c92483c30022083459e90e91365040e3799142816308ec27d8109020624fc04290a704ae02c40718011042e08cc3dd4217810a49241e190090106429c49f85bd21d2085c119c0852012104c003871d046238a436686d90b0e36d410480cc842f0834008886710d22cec5938a19013643dc6a8843b0c82191c15a82b1062608dc119828d042e267c72586371ca108ee04280e3002249241e182c51f8608ea162c10300220b12193c65f08fe04ca162c5bd0d290426081893f010a429c2cf85bd01c6083400885f10f7a49241e1810913c240ac4f44109862643a459e891b195e24746368a531b4e1c7487b8109046610ec2b3425784ae21e208dcfc307c5040e08180e3041a021419386f304160e3a081c10303e60eb407180850a22020c32f841a82071a4c04282c50d69038e042810303ce046c07185ef1591046e081808503ce0044042810301c617bc31880e30bde27c408d84fb0022021408180e30bde2d4c63c8ceb1b4e04046918cd1175e10f465c83c3097611a40c985288237046c0714103975a1edc07185ef0bda0214081835f0d5e1a6435a84fb19d20f9c5d7435f8206021485384cc8207038c2f6801102062d541868c9b1d2227ca081c4cd010a24fc357830d1f8613ec63e835f193a24244ee890d18d2293404d871d1b4e08c40268233020646cc1e1808321ee10ec4cf8e4e86bf3a44851422984522cd211dc9a71ffe26a2072c2411f85038e04280e50ed20fac071820d04760212071c0e50ed20214106801101c508ee7de8bae81cb083456780e5041a1772072c085099a03941f2823a858b13ec5d7423b86be0212072c4cd104e20c41068fc309f60c3434c8da702021c74691823b046a168433487d902020394691830d0d3216f41068ccb18e224c465a843d097a2c3c82182c505be085a418c20d00222d62413c20d19d92096307897a8c6318c45a940e387d6038c5ac47ef841a00448fa47bb934e13f44d446959f861a541018b328f6f44845574769841a00445ac8701993e3f0a071cfc3061a13ec071832c8d5f004459a89ab021a2fec5a1469592c6043446183c317f608c48d98b468c633f0c27d86308cbf082c0b34631a32620d2315c36905ee375a2eeccf30bd633b208dc5ef0022046a2b0d11d166d156665284fd198513361068241175911fe0b380ed02c911ae1979137061a2be221ccc0906fe2d8220dc20d064f2eb419383cf07c7004459e85ef166d0f3e1a885ef078f0dfc5f6435186fe2f9a193c4fd049f004412785ef05232fd41bf8b48849f2fcc1bf8b448483327c2f78c98841b093c10680c90c1a0214008800705f625fc32d82910d9e090218cc50b1a79093e06482fb0caa183432d86cf010a083400383190483093c120896b05eb142c17a84e2863343642ec8d4085eb142c4818b7a8523436417a82c8845313f45a1420f886210cc2088400841b032400889fb10fe2eb493a8dce83e307c435a41f5991e326a0f8c65f0d321a548f08b2f1b8e2d720d7d06b19a5066630583d90bfe25dc7fd842c819303240cc873f010906660cc80c9010a0044041819f8606087a0cdc12f06de3a1419d83ed07b63a52096c1250a1622ec26181f081ff1584756406d825a)))) (q (q (ReplayFast.packedGroup 6 0x21b41198367018e00e46dd9147082216641f9833b0cf638041cc8e5d23ae222c09f884309421b3c3e143f382ae1dd401686cf04ee2e5c1d8846a877b21b41198367018e00e40f18dbb01920d0478680830eea1b3c5cb83b7041b0ec421641e383c6093410680b18466032404180b0841b451c064886d051a097428a84fb041a18d45d68525253e23ac2ea8fb8841b0904064886d051a078c28a84fb04660d9c06380830822039494f820d0676380430b91250a5210b463983c31ffe0fca106c0c90a2a0394119836710da031c2cc8411228e090427d810102ae18c401683c304ee08341de846a83c709747868367068226040808241019221b428a84fb0466031c04181e3081e039482a863087e315841f8467f9cc2257a0f1c157029a00b40f18eb08cbf325c6ce8c6e8733104472e8277073118de93380cc8c63135c64889e3192e24845d0462da53e17c64758fb68ab3156464445eda3b2139a2f5cc8b1a0234144658cb28bbb0f2c65945d58b6a11f22e1c5e90bde28044728a608b83281c4728a648b6b17a42f785a196d20e1c5e44561835e17a466f42c78d9a0b1a2acccb11a061fb467f452987da410c6774525979e0e1c5b744fd8526270223ecbc3070e2d8a1f6c3ed16d909d66428285063e09d209ec03f114103260648123027a03241b3834104fa111a09ec0c909fa1bb423e411b827a046c74244fd89fa03245f082410a2d13f626680c889f3412411744cd824649e2261c5510aa60fe223ec1ff0999032612080c887db0e1c5e642c78742225c5e582c6840f421482941f783ee17042e18f9683ef3d142df8f5082df01841ff40c987da0d9c06484c30de20d9c13e839881930fb40b783ed08fa1bc41b38335115a4abc776820703ee055c3e4913f1f4a0324629447d8de20d9c19d867b202213340fb820b0a2e11f2266c3670735130e1a08155174511f6809847c87db37441f644bd986631921f6c3ed189d11f623e81628967135c65843ed81ca0e441f6446b8b32178484d83c087bf333c2ab8ce6823713741ef811a88731a0c1e0441d963e17a458e43ed9ba20fb220dc29314a90fce4f18ba1192e45dc29243ed98a614846d9863507d90fc665e855719ad0fb683c86ed06ce067433d8c850676055c0ac814d07423c8473f8eeb21c6071475e917303d90fa6360854711e5029609280a4871f35647558ea883630ce419e86db0da2049c7ed81b1071d0f8e28b8f4a8333020c0cc42d1927e0b420dfc53303be41d2052c2010a9a0dc40df80a51a9a23742848df91ce9046e08d833a87c3026c75d43d785263a4a1e7ca2d17da2fa46978b72878f0954460435f8c12158a1a8c3f12301046e342811a855702cc33f403180620aaa1a3c327178909061b38240833704f40cd433f8a8a290a127c0c1049d0cae01b899c864f16541f0432589822bca10ec3250439010e02183d6801f019c00742c585b2362215ac1cf0f650aae01188b4853f07243d24291a59e1dea137c485095109860e481ea84af02342da424f818a3a9a058c123016109064248346845322b412682f717960a7a106c3c10cf2178a101cc0f08aa032c4208cc083eb018420041f1819629120bfc685098613046bc833c82db094c0308340823f11cc4db411b863e047c1f98e94818f3a540634109810a36b2072c085203d038e12882f7051102c60a2855304c10266092855110c9021600881090bda038c0588085167240ac5a34085810a039404c80b1023614440038237022a1e3435540e5802202c40718229175902c604c80851d6e3ad40f880b08133038c08485ef002202645a285610405026607280e3021200442f78b5f010a001c04c8b450162485c95b88bb165a2d3425991dc81cb004408485ef16a6038e072808502da02c47c683ed000e22ec4b586810cf2038c90b891502fe04242f685ef19d209bc2ef8617159233ac63c8cd10e3a3f24118828b1c3d05b60728085025634e40bd80e302fe04242f78007033627c46758cb918f2334425d8fc502da2eda0bfc0e5010a004400385050a920264058812504020aaa072c20d1f86038c1208fc309f6039405880e3041a05fc93083ce82ff3f0c27d80e50162038c10684fd24c2093a0a2c36b03fe20b2072c0e3041a039407182570211038e071808503ea3da436c83eb0289038e042817f0522038c7e18083056a0b061c38b9e856b40ac27d9121174a369c1ba810124f2373a130c1ff06d633240ae80ad1aaa081c36791ec83eb02140bf829101c607d41f58551028b48e40a241f5821217b40bf81f51f8507c6285812b0db2344a0bfc085052202c42a68109000e144410082370202045435586cd0b0215546d3905f10890426106801102122d6415a826102fe1a64084820d010a07c445d84b3159e0c3467686690b420cb215ac26102fe04241068085000e066c0724261810a05fc75b81f182120834380417f8212021400880b10d1e07c413087690a1604ac1a3808302fe37740b380bf01b2382c0a3828720120c842ea426183e2083408485dc818f3a7401a80c683e3001c042828d01610426106801104c2042459e902b16910426008820d03e202140588261056a29cc0928e2b0786042215ac1f1016200441068261010a2d2400882b520562cf215ac1251ca509860428511002207c405882010a9a098409282ab9a3e) (q (ReplayFast.packedGroup 6 0xc1413c43c18152034c13c41a584ee06921b7c14106a50db600886b283171b7436885870afa10ac24e818a845f09b482492cb045d0d9e06681f911d90d56019833d8022407a19dcdc504da0d52190c59d172d0b1e2c585ce8567188490042ab879e2faa08dc11b24020de4511428399fe320467e91c919b909e63a5865684eb361c26b83cb18ed0936632862918c108ce60a90b71461083660887ed17c5047e08f8a3e83fb3f6c159847483e309f432d419b84aa3c9c341833c8173144436e86d123a900ce13a800d00660db41b782330a4e02e20ccce17007505b67b5870482472f0c1498a5e823f46b41a681f1080501b60728c5280670b1c01982ab058e00cc08f8d8b00d9047e00680e50066047c293928e823f066401982c70d1e08cc3d686eb03361314063816d0246147419d86150cf6113c8029269078215d408f412382460b1a0b6c16d06c249a20cdc23300660b1c09185131d8d06660198199058e15344698123040206e46aa815d0106255a0ccc6eb051d00ce163800d006601b414186cf01ca09d48aa928e825f14541ad4033858e00cc097800d01ca066c947835b202213ec33d83f3067504be163803308d600644ab40b59be6340a019c00d00660c841638e8500660c9c05a800d01ca4a3c350873306ce162c1f6869f049a12d480a812f0cd105f6658841b1741046e8389088816b046c1638199023600cc0be82c712ae16642a9908b051e05b41d78828806702d41d783bb241a00cc163800d01ca4a3c12686a107da1a7c7428367096a1ccc2148d45025f040495d4033816a0eec1d7920d058e046c2088957082a0eec0128033051e1a9436785df25be048c78681fd23da09e449640b5858e08cc10680b50a2a08ca05ac2c711a60b1c00680b5004e10e41d9868f09860fe4097851d0c2a1b7c76186f4887302d416386f907831a1421c40b5876202d413a430b8d823892126c4fb041b0c2c35e41999c021be208dc11b093e066411990110d4a18f20cccb57023505b604a83b700d9046e163820d0aa60664013811b0c1634c423d85ff011e01b41ec832712ad046e0cc820d058e09343d68635051e1a9429b86cd023617fc0b683c106920ffa1e0c2c7041a06641268635051e1b342ff800d06430f64087424d801a066401382c7041a154c37a85e50c6a093423986f902461a1433d8683064249dc93484a123ad093616386f902461a1434191d3078201b20ccc20d058e426c0cc92210cea40420ccc2c7012a01b4106909b11a606644ab420d858e0934106846ba0220c2e33d86f8841b09343d6820d058e0c2c37c86850cf61a0c18f83211d860d241fc83c11fde18e21f9c1010851093616388d3049a40244ab424d801a0b1c07288d31e1a08c427d83f30106142c399842d07860932217c5ad072d0fce4698956841b0b1c37c867b041a404424d8e071cc618d2106c2c711a6025403683b107e60b1c04a806d07623a1428b8083041910a61b3901507d90fce214895687db22441c3918b16e90b1e16388ad0466003433d8349021d0e661518398877b1cc447586351f5d0e6696e82c8849b35bc12642c7801a0b1c3d6820e872f2f0c1bc8c0a858f0b1c00683970a72083a1cbc2c70a22144c4ab436796020de41bf8aea868345d426a430b84a635f2163c233001a09d405cc083237214541ad80b90e0a2ee448c42af870e2e3213ac00d021d09369258cb0848308a419f802f1d3908ce006820f81ca4a3a0f1c4e7072e1b6486f85da817302e410f40c78d8235b205cc0bf061102c68ba84d2801b374411983670162216c4c987ab0166404c71d82310486045c06380e503c608a410780071b7648bc63f800d05ce02e42e0420f816202cc42d823306ce1eac1219013022e031c11481e31c7603941208231132648bc1074229867e1514383803a841f08a42f541e3863a0324138922903c63b8c8a040c786ce48bc05880c91c7603941198367041e001c063922911d606a440e420f816238ec072929f04ba078c31a88eb1f55078e0648e3b063a0d9c80982410d5209c4914881706b219fc0a68fa4816302c417b824d055d02c61079147019221b4146823306ce031c04180b1099a078c19f8241007236ec290803704ea08c40728525045231fc00682e7017109d610780c9010609d2157c20f10da08cc1b380c70072032404192d6845308a452e8bc319fa34bc67f42299b4216b46418d43079632a2107c23306ce21b406380c9010602c426681e3067e0a34120820e83c7451c06480b10a420904436828d010608cc1b380c7045208c412682af03c614941f6847d0b6a36820f1c0850d261ac46cc8c9903c619942d442af8822039421783ed231211f2114cc8506ce0d04119886d018e00e415782f704520b1c4dc889700590abe0648083228e08cc1b3886d018e02c464282af06161484120828d099a0e6404285d50a490e6612e8039054218d401b8189073236640f1929f11d6392479a85290c923e0478b8e8709060b740e687de83c732643498a57244a078c66a81af191a12dc6a2439984ba18d46f7862c855f104421841e3a0be38bc67840b1a28e032428a886d051a0ef412680b104660d9c06381e3067e13ec1188bad0a4a00e46dd8037073223ac00682e70c9631fc05cca5d0b8639ac157400d805a02e482d800d0bd90e66064824d0162) (ReplayFast.packedGroup 6 0x49e0418928824718a46cb411f873605b436e85808237059c6c08162818f1bbc06341178de6031a07ec54109cd02d636789f4816318240db405b81961152019c05b0475003600691070065007602e92be801b00343d6801d0d1e00cc18e86a7016204ac4378349022e44ac35e86c30d9e05643bc8ee7023d02c60bf800d816a046c006803310b60d5400e815f020203f41218253066e300c1828241016103f60af810102360034019885b063a0d5400e87ab01fa048c1828117024e02c4114826d11b219dc27c40b181623282091c03310b60074093812281fb00cc0af811b003a003442d8355078e3c9c1fa8597180641241828517022e03f410d8229031206620afc11b003a0034019885b202630340cd824304a60694091815f06de08a20afc6dd0da2182c328874b015211d424d885682471b74305827907821cfc0fe411b8066216c00e83cf001b0d54006803310b6048c0d48033063a216c00e8355001a046c19f8117024e08bc72b803a8237046c01987ab0dba1b6c0d4835511d6216c006831d003a260408b8127045e0a840af82030362213c74b847484074a7c54f415f91d618d43988f191f060d8c5ca411b806606a41aa88eb10b60c7400e800d02360cfc08b81270436057c01d8823119e48044c5415f84da165c27c411b80661eac36486db040606a4080835510b6003408b821b02be19dc20f83c306820aac08d8cb2840704ac0d4c00d0066216c1aa8c0d024708c412a823306f2048a0cccf151155062e756865a82f7438c32d415f86aa21bc18e801d001a1a3c12a860f0436057c5cc8985104625f446792031315057e1ec841e82472f245e18659179d047e366882b044a0662011c0230151007605a801c817326fc48c40b5816600ca00ec123003a2204019401d82460074006803306aa057c08080b50dba150c2a0879b0f5608c4121842919de33d421c8d430786001c04188e9085a1b3c36c840f1e5d02d60af810106aa048c00e86c1001a00cc18e868f016a080c05c82310486095412984290e7e06a205cc3550d1e00743608033063a057c05a820302461eac46c86db04da02e408f868110de0cec0d4873f0829047e3608b970b3a1a1a05cc56309d20f74340817a816b0d54019885b02be0404091801d001a19e433b8b97086a05ec1d880b9241a08c408f80b50e7e10a205cc01d02be19e45cb817b08a210d40d581230066216c1aa87ab023e437405c80b5816a33d48848cb1140a298c64440b98da2144405c836682f72e5c22a91f701962104273415f824600740068033063a0d543479013181a1b74118824304aa094c0bd82f50e7e06940af870706b2062c6e2415f8066404c606800d06aa08c412a801d024605ec17a81a50e7e1b7433c83531126139c0f085ec824700cc09186a70f5a007418e868f02fe057c1218253020a06a4367912a83531c1c6dd83211b89057e01981230d4e0c740bf87ab0da2057c6fb417f82fe00ca0c5c89313e905fe23f901282470d5400e8033023e048c198817f0316045c0808355023e00cc00e8123066221bc360831d0d1e1eac36e81a904da08341ab889313ea371434390fd1245083613686dd06620fe41de8679172e06ac01d8451176106a601987ab0dba0d5400e811f02460cc41fc83bd0316236433c8b9703560d4c449814b0286139c13f84991d59062e1aa8033003a047c0918331181a05fe118827518b5048e43786c1063a1a3c12a879b1a32045c23983390f5d047e00e8033063a04ac68c811e816b33fc67e812311f9007601980b50d4e1af401980b5003a0c74353815f829a0d5a05ac01d020200341aa824d016a08c412a8429085606a205ac355001a06a405a873f253e33d48b8817e816b00341aa803310b60074080824d02be06a414187ab08060c7431a88eb041a020c4378117045e00ec1468f9108d6113c05a83ed09f6062a146c10103520f0c1d7915f072d057e019835510b6100c14680330f561b6c126801d053a057c1af429d80661eac36d8355049a216c201801d0202106c1e1841f10de0a7220dc8eb072e12f41a0841a872f23ac058841b09650936095801c835306a4126847c82ff30541bc8bcc803b00cc80986d1225600cc606825506aa05fc00e839708571cfc94f8c86872f08c41988396803b00cc606835510b6100c12a8253048608c400e83c3072f09d4141417f8066303412a8231001a0d540bf82f588560e5a0bfc00d06aa00cc42d8c0d04aa100c12982430462404c36e801d02fe0bd41e18731085d10a6214839688ff1b44895447d987e46f462444738db6316420f809117310ce633c867b0cee0ce436d86dd083e2e5c8f58e96885310a421c446b8bba322a227c52d18fe17a42ee44398b56198c2c584d5195910ae13a84298a5a19646838c8b207632ca091c12319fd047e0bd84bf0a86047c690441b995a164432f4415924625f4482896f0fda262a101c2031c2e303a201c9850fee22ac41189051d062522106c20d182d0fce3208600816b02d42f480b1195909d62d58d6f0b16340a05ac5590b1a02d429682751ce631ba05ad091016908ce60b8c0b046630421f6d20114b90836605820d17dd057e030815e87b31c8c26443cf8256404c368854f17fa182c328874b21a211d2182c4fb001a44fc059886f01062ebc773891907b22ee423f8fee84f3))) (q (ReplayFast.packedGroup 6 0xbfc211839c885f3b4c215c4151e8d10a68b1841f838a106e0a98ee0882b06340c88ef701de3fe2207cd8d129a0a94201c2a91e4a2cac79b439d8eb639921cbc6351f5906f648581bc86ab36ec93d803a868f429c00c4327864e226c1a3429da14e0a72129c253231e19dc1ce825106a22bdc00680e50805094e308868b072e1b7c2a28355231e19dc68e80e5073a09441a8893f15ee4a7c89f851704ba094a201cd61154630c484e8b9487ef029c1b8861104a231d495f4269979209a493e4395a58a1b7a134c5a1072a0fdc53086cf179209a40598add061e07fc1b5832f020206e40b48cb71a050fde13482f7088d0e5667a883704d32f24006826915b90cc631a8f6e84eb41f47d1426994020c3c7488cad0b9633d2104cf2b0c0506c6006817381ca14e410486ef0afa15042a68e77127605cc2cf833104d206c44ed8c77211e31ba0d8c2690dde39dc49d820902e6167c19881b1046215f42a68275244640ec13c42db936a043459f4275a44637d48b0417382e609a61048aa282e71bbc73b82090afa15042a6893b04d205cc1e18ed918920b6c13a8395021a27621cacc6f239209e216dcedd036105ce0d886ef0afa15042a68e7702e6325c4f7810d1db905ce3778e77036215f42a6893b0afe079430b8edd0416181c16d810d096e276c13c843d1f8a0e54302817308d10b6e105928684d30cc44fe8cdd211e329a0d8c2090dde15f42a086d91276185c0d8891304d213a20d8c35b0dde15f42a6893b0afe0b6c17d88b3041239dc1fc81b085b71bbc3fc42698b1230846248d9d18c906c68f78aa318b630844ec8a3d066206c2104c93b0dde15f42bf854d041209a40728e7703ca27ec1ad9009093e03343fb890510aa248c16d882287d313b41f443ed9732463a1f4cad50f1e172428043e78a6626f21ecc193008e0384044806b09260b641c491630e9243ac0ba809f0a32117422943cf959e17a456443c7953a17a454d408b81161e4a171d15b00f909ee20283c704f609f40fb8f311e9e0b8c7d643c79cfe16fc73e43c18c8212aa14dc53d070a0a6a1cfc51904b90bd662d8c2919dd09b6250858284b73e742308eba849309b45084181830205fc0428c66844b1acc34b810a830305fc80f8c6682ff06040bf8fd683031bac628417f8a26314208ecd7118c1042e112811d03022f4c181810b1cce30da08ec11d187230f4310817f146e30ec2c88b05170d05fe12d818117a620e40c08bd304921bb40858c3704b605fc08e8c39187a3b6c7174249987a092461f425b84b6308c08e8c39187a0bd48548c3e85eb06048d18bd284b7273461e810d03022f4c08e8c391b4e2c5c8548e3b187d092608e90a9187106061bc8b8682172e1c1bc811d021630e45e98181023a30e43768249187a196411c8b7f146d0926124811d2266067a124cb8706d2369451b419f833e14840ad8ba28303448c61f411d830204746d98bd2823b04744264225801a2a5a08ec11d030308940c08c3d186e37ec61f4181830236cc5e9837f126908960068a97044a1aa4138839f236608c48508b86844b2c5c112859309d2039461f86a52411089600690f3152d06060728c3e823b44ac3758c3481ff2f7c1bc8b94816b182481684590c1240b405a8ed081fb047454140b5860603fc05a80fd103618248168095118a06020c1c25b049200ea0c0c0ff016a18248168095030221044498609205a03f422a8bb904fa057207fc0b501fa182404a8f2708ae381c32886f101fe0fdc5cc80f51bca190a07fc6091e4e381c32886f1205a1154065910521a6115c05a80fd01fe3ff400c818281ff039422b83c305ea457c7ff8ca0816b182405a80ff09d1078e85189f6816b1824816868123ee02d40f140ff81fe18248168d9281ff182481680950ca21154367849909ce131c44d40fd812a18243778d270ca2126c7038e4709d214c403180fd0a8214cc112906481fb03fc07e42459abe270207ec0fd048a36ea0c0c18111350ef6035808d0916433216ac2d51dad0076031801c8743039494f41fb83f610b21cdc3e700310e662d883978cfa463a1aac68b06a90dbe1b19245103d0d9e23b8aed044e06e4054436389060d7e22f84a886b340d439582a508ba128a153d09520e613d424882a71fc10d563078fc686831b3c1ce433f8a8e17b219dcf4509223d3219cc33b067220f219dc6110b2e092420f43398d023de44b543378516476a190d26d12f10c2e1f5883c8513443470c911b05110c1610586f30dce15542c142aba35e0aaa17acbab06f22fda155c32716f639e214ec593064e1362146c6a7073a1b346f58e290d86164c34482711c4629fc141c3af11350a0612f8a2b230509e6502810d196109d6656810d140109b652a810d1329095636686db0741094e31a85f08467020c00686a904e208cc1bb81271c263ac420991f3145610b2126c6cf1075090e70f84168483143429b423b8a1a430a119c6a904e21a449148d15024d08be065863c84530b248ae827e844b0364363421b8dfe01f2106d0771491080e385919a825704ac95f409b813610f476041fd8b1648ca0dbc2f70fa106c611c809b1d4106a61818280823f082c37980830a22047a037c4c100dd0696006873c80e30164038419b8c3639ba0ccc2d924b506261b5830a82ff0dc41f4415f9d2e2502095c0590731) (q (ReplayFast.packedGroup 6 0x16ec0f480f300fe3d0c05d80bd1cca468438486b901ae3c6c0018f49017e06440408ef71e8e03ec0c281a58a32207a05ec0d701763c6c00180bf019e3a9405e81910f963bda06bc18d00fe3d0c7a480d71cca1e5c07940d7831a02f603f8f4301763c6c0e38f4901ae033c79e8ea50eba1c6c2dd8bb280ff02f403f8e6482f33cf478d802d138502f605d8f1b017e01d405e8ee1038a036c38787130b7618940f481791e8e02044358ea48103065404041799e92120c22340f796f23bda05ec07500ca02ec78d80031e9202fc07b8147064602f47698167008223248cd8f450e12121422a80d310263cf47a3808d0fb902f600180bf01ee051c18e832301763c6c0a680bd02f206341d68a51248105e60e38dcc817705e47a180bb0182261c79e80bf10b23a9406a8e651e92069422e8461069a3d1a0d2c75b0e1643ac0018d8d129a0a941548f251e6e088c1504179817603044c38f3d017e216475280d51cca000c33d86851e9237246e5846502f23bdc3cb8d8d03260a941568ed31e4a03c402f895b034a0e8c2cf8e4282f302fc06088591d4a3d2423280bb130e3cf406a8e651b1a0a9415491271e6d036e03e8e64801306340068132800703cc0bc80bb0182000c06d8f1b130e3cf40048e65080636320bcc0031e92117423084651e8e0d347a140db8012399401f80031e92466c385870f0e2643ac2dd862503a23bdc06d8f4302f21174230847282f33d2405f8809013e12a476984830855036e0048e65007e466c38986250e1643ac7a48003017e11943ae8363101210ba040c4151da500260018f49017e033c06a8ea51e3600247a18465010206340ca81911da63bdc20a88991e8e146424189528103033c7528f4900123d0c23280d71e7a1d7438f862502f212c2004c0091c9a3d12004c0cf1d4a021c06a8f1b01ae3cf40408f4b00063d2406d8f43001211742308f4707622d941f385191dee06440e181eb159a05d476980e708b107ae242806b0e9a1d24014862507121d3c28782eb03d500267a4848501aa3c6c0678ea501023d2c001826f0f421e7c863844921d6202476983d90012101c234c4f108b3052c77043d9819e3a9406a84591e35061e44c8ef681b7033c7528f4908ca09bc3d090c70f063fb44a88a331dc102060018f4901b63d140408ea5030e035c06a8f3d1e360f647a1846500963d3c32388d70f3e11248758459901611aa1ecc18701aa3c6c06b8f3d01023a947a480db1e8a000c0608057084e116422e84611e8e0ec41f383fb1dee13740e18ed307b211a47a84459830e020475280db1e8a035478d8f49090a12a43cf90eb1012056476941878006020406080db1e8a11540c38f1a88ab3a947328f49090a13ec22a87190ea61e8422c8f430952074422e846108fb3bdc239d0011e8d11ae05f8809013e2c0c21744598eb61c2c2dc870920e600fc2328af5101240540154081819e399403e8f4901b63d1424287130c4a0202229c1791e9110e61c987dd005a22ba06dc0db01e703cc75240db8182000c7a788c91e863d2423280db1e7a035c732845907823d4421c89c51e8e44a417843c189120f0221ccf431e9211940018dc91b96174c3e982d390063d1a06dc00311923d0c7a48465012e372c6e480c11e9e0b9c3238439084a399406d82d30aea3f8c2fe84891e8e3d444e2852f0ba510e61b088b70302175c32a42d39e923d3c3ad86471ac9000e7a680031e8a03cc75282d31e3603541a5c34b08723d1a1a5c0d51cca00fc7a484871c3a3d24060845d08ca3e6c7a142d3810e01ac7a4848703920b4c3f090cd08aa399406b81791e790b4e2298f49090e11ac73280d71e7a0b4c79b834b0f421e7c863844921d611cc7a383ab08c23bcc451844309ea3bdc28c8ab51dc111ce7a48469129a41f4792446988ba1194234446b88a63d2424384550f4212a422e846108ca3d1c234cf430762364a229cf5108a63cf406b8e6501b201ac7a484690c4e116482c44699e36021c7a4829f0e120e72229c08700d63d2416c86451b721f843d08f1b08a3440406a839c82f3191c7a740f381a6033c14340039e923d34243800308a23d1c1db80f31d4a033c0698e651e7a0b641a58f510f42364c880846f089d03ce7a68f49090e03cc38c871f220218941a58f3d01ae0e72079cf4d000611447a383b70176114c73280d701aa3cf478d82d905a63d4479b8d9308ba3fec4a688090a8a3c9476980f3044205e2229cf49090e11a479e80d908a511a61a584598f421156880875a88a711447a38f49090e37246e58f1b0eb61c3c38985bb0c4a12a4257845d1f9e189c4e28f510ba614d471a81911ded11467a48487088e1e8488082d71e7a034c06b839d1d49113e8d08f42888f3d2425484611d4a020606984471e79000e7a48f4d090e020475280cf01a6034479e84471cca3c6c7a480650f421e74880829f0006466a1a5c4471e9102067a48f4d090e030404380811dc2019c0e986bb06961e7431984a908ba11942308f431e8e3f3c28c855d09de28947a540819e923d3424380c10176020478d80d50fd6399479e803f23361c4c31284478faa3d3a21cce65007e3d2424392bc8103021c7a48f4d090e10e414f80650002399406b8f3d01023d1c71e8403854a0ab4201408180ca399404082fe88733d24384879d095211942308f431e8e) (ReplayFast.packedGroup 6 0x1e425487a1001e42ac1c6813a817706340d380bb1d49055e7a4807b1e9a121c0228f4b02923b84277815703a63bdc0eb85190aba05543da8e65220246820abc07b1e9a01147a581491dc236447f8870f234204860aa8e6480f7048478d8155008a01ec7a441218786011401881211dc2052c2194121806204840418e64824304d402281e500bf01d40b240459e9200c427d815702b2053478d8e651dc205bc7a284211e863d3c8d087090e221ae43bb81211e9a017c77b80451e7a191c3814121a3421c4c312870f0b76121c7dd84a9031a01e202fc49d1036077c7a381a50ac901168d0870b0b721c2484a8007008a3d140e280651b92372c04480e712b214f43518197053e1aec24484831ea23d1c3e083b7043a159c108803b00be04847928079205108761d484f6832f468438490950a7a0114000837b05c201dc0c681911d4a0ae48d3416f82ae3c6c0a68ee1038a056473280651e92121437e84f509e63d340b78061032e3bdc04481eb0e321d1c86682d71e7a08747528191217a35a4291421d82b2399403281571e36053477081c51e921bf427a8f4d02de01840cb8ef7011212140f590cd050a01f438490950a7a0714871818d06f60b8a0f5c8831cc9065e7a78e6500ca206c0ef8f4711060616003848500021e841de80cd09423d441e0808b05b211742308f371e7a35ec752416f82b21014216803081e30a9c3a78fba80f3000422e8465112a3a92018c0790062055c78d403182de03c40188f430002117444a8ea502ff11947a440f1821600c47a1817f074a03c20bfc07902b239940188f43008a466c38585b909f6040480a83d282df01e40ac8e6500623d0c0c68f4902561e5c752412b831a069c77b81c302b239943b291a080f300ac03c913f1e9501e67a580311e8601e47a4810b00f611a47a2853706c101ee12e85191cca468438486b9103e3d1c24c81771ed615aa03ccf4d0d5a3d2c0188f4307d23d1417f8f471db614644aa8f48806301e40158f4b00623d141e18101021613ac26a8c2680f304ac22e802b02ae3c6c0a68ee102b2399428b80311e8a3d2424286fd09ea3d3403c816f07660ed41d8807b1e8e14645748b0303be1ae42b5879d094212ac7a885e7206d01e67a480790a2d04ae0ac8e650056055c78d814d1dc2145c0188f4507f23d2437e84f51e9a01e6094817f1e9e190403c8f508253182488286e9023312841478f2e806301840158dc91b961c9401880cf24aa164c85a86a5227e0f8a067c00d075900c606781150056018439283af00760a0c01840d780c21c9404880ef17320ebc1fd860f01ae154c0d387bf1a65035e0308725075e0fec307800d1b5100ae08084cb00563d2c06b81291e8a04ac77081191cca06141d7812502ca273c0f2818709fe1e9c2e490950e1e25643ad8196830f13bc3af8f4c830b04647328f4901ae04a47a28f4302e34684389862506c6036208cc02b01ae015408c81711e923d3c0c2827d1e7a191c0c0835b00d906167a78f4311be3c9444785a5189505c67a4802b01ae04a47a28f4f180e3d44320818106b60214629412b8056035c0948f4502e2049417f812a82e31d8c5a08ff682573d1c7a68ac11882427c14b412980563d2c06b8dc91b96042c27684f11e9a3b840948119024a07843c388df04ba2d042a184bf043a0e3c626856b09423d443148c4e81f71d6c38787130b76189407d84ed09e23d3477081491e3607441378ef708c20f9c7a340fb8eb61c3c2e484fe81af00ac804802b01ae2eba079c477044e443206bc125005600041f28a2108463a94732875b0e1e17247a584cb01a900ae285802b08ba035a015c4dd1e86132c0ac8e65008a468438585b900560f4c078cf45074e036617f8f4681af13747a18f49099603647a2815905fe39947a380452342117c1d380d681b313747a18f49099600041d2812502b222547328ea5008a468423280d79c661c2a06ac0e50a0503460198284819f001c7a740bf893605c205ec2bd013d028e0a88ee0814312242438f511d323d3203fc4650c3901267a887371e8d00b67a28f5103ee1dcc3208790801311842544001800203ca001c0650392121c4418d7e800301fc7a680031e363d242438087005a12a43cf879d0f4643ac2dd800904c2027c0008049007e0a7c7928e6504fa3cf417480a28013028476980031e36002405f818d0322061a016cf4908ca00b47a140a19e9201fc7a680031e36121c023819501763d0c0168081a386027a016c0091e92030422e84610a623d1a001c003018202fc42c80d91d4a3cf401682a505523cdc11582a0805b00b438c80bf0182216475280d51cca00fc0048f490f8a1bec0508f431e8e1174298402d817e030442c84511d49002601680811dee02f4752819103263c6c76980d501b2002402f827e8013000c01680811dee02f475281931da603c403f8925001102f603f80030d0a020427385450dba1b644928ef7005a06340688f1b031e3b4c0789199081a0cd418f812a810300b40c68003017e1f2a016c0811e3603540168ea500fe0d2c7a640bb88ca470c3ae408180fe3d340e481e900fe3d347a487570c4a4164372863f11163d42016cf4900fe3d3424380cf01a603447328f3d1e360194016839305ae09843a784391032161445e407f81763c6c0e3807f1e8602f473291a10e1e))))) (q (q (q (ReplayFast.packedGroup 6 0x3c2428079008a12a473287a10296431c7f68ee08013000c7a580050012152c2a0802f1e8a02ec7a3801f1ace3d247a6857f06763d4427681d702923bdc4dd8ee1151e039c01587f50f3a188c257402f800a00242a584df0dba1b64030800f075e00bc20083ad25023d3c003806e8177000c7a5848b075602ec732814b1dc205542788f1b080e07143c784791fe216ec28d837b06b902ee245800f000200246cf8ea50eb61c4c31280bb1e9100260048f4880df092c099400980123d140018f4b001e0004242806f0f421e7488080f11e8e03ec752875b1cca052c0aa8ee11e3613c40e2802a81f711bc44a406f80123d1403780fb0006121409584a908ba10c42b4412b80123d1403780fb04de1174041856881f7003c00689a0817702ec10e84a881e3000c7a5800f218e440477984691cca1d6c0ab8ea480df000c007800101f600dc1d8806f1e8e28847528461014203c473240fb89963d140788e65022a000c7a58485017612a4752845d01f503c62658f4500063d2c242800508d2042c27f83e50f4e1b8c7a790730f421f54779840b1e7a3d1c0fb87371ace055493240db937a1174254400980063d2c1d780091cca108c0a580cf9dc2061c08540099e92033c752802f01421174230800881b319047a740a18eb61c4c312870f0b761c2c875800f0952121c2418f4d1e8e205404a840f1dee3cf40e880a11e35033e0678e65043602ea067c00f075e0184017808f0002225400180051b92372c2118155019e15fc50b882509b610647558ea912ad00be1d780031e96003c00080dd01da03bc7708ef7039600bc75288951e9200fc0c381390e82189405dc00f1e9200040188894807f108c09d8e64805f03b477080ef1dee00bc1d780031e96000405d84231cca3d3c7a4875b007e1c240c890951e3636447a681db093a033205dc0ed1dc203bc77b81cb01ba000c7a58187027242ac7f887530e1e074478d81550739000e00280db000602ec06c8f4300c213741d787250ad2152c307896881b33d2405d80db02b23994022848301b1000e0028001001e22542a591a701b6000c28284dd11fd000e0028001001e22542a591a701b6000c11380598a220bfa001c00300b2036c1d784211cb24952001c0050002003c44a854b234e05647328dc91b96438c15d80f105863cf479b8f4d0af63d240018f1a81b705647328f4501763d2424280451e86137406d845d095204560f587a081e315bc2b982c281b701147a1800f000228842b48ea507621d6c7a3871308c21fea05dc5110009011600780790ece4682007c18d001e3a940d681a71e363bdc0e180451e8607a43a991012342399405d81591e9502ee0078ea5017601147a18f49035a3c6c0d38ef7038606340f487532202468473287570c4a431c07880db1e8a11a457a40db81b63f3c254845f1e8d03c60228f43001e3a940d68f1b034e3bdc0e1818d03d21d4c88091a11cca1d448408519217a116206dc483001102ee0228f49001e3a940d68f1b034e3bdc0e18005031a07a43ab8625036637246e5845d111a02ec4a784a90912035e84d8f50817701147a1800f1d4a06b40958f1a808b003c75281ad1e36069c77b81c3031a07a43a9910101b63d2405d8f45090a003c75281ad1e3606340ac80451e9502ee0078ea5035a016404780050a9a0ebc05d8e6502b2108c2c3857f0d9a106409281150f7e1c9205dc00f1d4a06b478d81a71dee070c0c68dcc8063117423782d2801f06340078f430062399405d8f1b1e9201ee3ad807b0e1e3d342dd8e34817700c40078f43031a068477b80f11cca3d2401f8f4e8097072c84a802905361aea01fc1cb007e1e543ad845d08c21c243898f470052189485e85190a62359c2408f510c8212ba018c0bb1e9200140078f4302b23d2c04b854d031a07942c386d1037600c47a28485008b11640e28fbb09e200ac3a740318846049406b400f801e3b840c6817f00961e540a58e64801f0014025818d02fe027c38d85bb1f76080478d4009a1a63d1a002c00f1e863d24018800902923b84002848509063d147a38423012a02841434005800a3d3400480451e9605942788f45093a05da0b2c009034a3d140b281cb02dd08762308ea4834b00147a6819783b6000424e8f4f000e03320b7c7c71ded05960228f4b1e923fcc015870902ca466c732416582aa00260188083001100ae8399095080e005c09c40099e923c6c0028f4d001e3d0c0228e650056055c752875b00f6059438981e10c4a10547a384830011055e0008895027711742378f4709061daa015ce651e923c6c0028f4d001e3d0c0c6807b00563a9203dc03f0eb61c2c38790eb0b76027c6b481d108ba11f2015c18d1cca069c77b81c31b990016015818d000a3b840a58e65027601ec78d413b800a03c60a48ee080f707246e64005805606347a48487008a3d2c0e984ef01e23994859909500f604e478d80050e4d03c6015818d001e3d0c01884231e8a03c405dc1551e3500ae7a48487008a3d2c0158f1b02923b8403d90b3024101ee27781d3212a1ec46c8855d1dee14640eb402b808a00c401581e51ba500ae0078f43005603b4067400f808a3d2c7a4807b1e9a121c0ab8f1b001e3b840a58e6523422c2c05d8712801f072424384ef001e3bdc0738d910e8a1d0405dc18d0c4a01e4254400f8176) (ReplayFast.packedGroup 6 0x121402a8f4b095e1e8437180850a0102067a48f45090a000c7698047010101ee0018ed3008e3d247a38461013e1c7c312880280ab3d240018ed3008e028473280551e8e1ca46b440558142399400b8f490006025c0388f451b2a1c2484a807b1e3601547a68fe101450156001809700e23d146ca87130c4a12141d8857501b6206c02a407b9e9201ec00b40a189f6005c1e18f4900063b4c02b842702b63c6c0a98ee100fe3d140508f4707620714023877d1dde11747e940a1808e118404f87710e3242ac58884f309a101fe00b815b1e36054c77081c51e92000c76980711e8e11843be40179e923d0c3ae87190d7e1e5c732846500063b4c0238097016a3d2c00b84cb00fe04440508f45084a001417f8477183502863ae87190f06431c38a8465010e01ac05083a5069e0f5429f80bd846a196203fc0031da6037c20d40178eba1c6435f804700fe005c08940b58eba1c6435f84cf0e86005c03f40799e92000c769804700f23d2c05a8f43099e1d7403f8719002e20ca05ac63f1e92000c769804701a202d41d780790c7e3d240018ed3008e039c7a68487017a0b3422e8e651f9e015c2118fde81cf02d47a480e71e3601ec73280ed88460bfa073c001107d03660018ed3008e1d6c3ca845d1f9e0f9c02ac51900aa3bda05ac63f1e92000c76980471e8a121405e845d08c23d1c1d880b51e3647dc7a48f45090a18fc7a682cd095e39943ce82a7029e3b8205ac48500063b4c02380bd08c23d1c22e850f0f4616ec0f481d103923bdc1f38f4c8143121405a407980f218fc7a480031da6011c0508f45084a0bfc068cf4708c2120c05e40bb82b63c6a050c63f1e92000c7698047090a02847a180b588ca02f2050cf49090a18fc0018ed3008e02847a384610179028603c842700ae0ec47a484850c7e000c7698047017a117405a83fc80f318fc7a480031da6011c73287971e861d6c3ca871308c218947a380710a1e3d12038c42105fd01be0018ed3032a01ea030c0031da600040e992a50e721b1c87588091e3501560018ed3032603843848029039a05d2016cad50f161d0a015cf49000a3d142428f4f021600ac1d1805500be3d3425081f70bc200b48158c2a80bf13b427a841b1e9501567a484851e9e001c00080550c7e19045a78f5080ab00ac1d883b51e9e001c7a481810dde01541fc845d0a96182c520884b094e11ec0ad82fb1d5a1e8c8868f1b038216ec8be40559a4e09f4793402b9e9e015c7a483ff07f6167c22e802b00aa129c3d086f700b302142fb405580ae3d3c00380011e9219043238f511e7a09f40668e59045d00ae02b83fb07fe183c7a78f490056060432086471ea23cf413e8e590c6900ae2a586ef0ca229040ad826c800b3d240008005075e00ac02b842307fe0fec92a82ff237e24fc3af860f0a9621ec6d18f5108ea3d3c8c88d4b010a3d341aa864107bd00ae00283af1e92000c7698e65008200ac7fa80cb09023d3c70d802e808b0364166402b9e9239940018ed300820004210919b1e9e1c243878713000e42542dd8625005600bc24080cc805f001c00084af0c820b2c7a8402b9e96000c769801f1e9a15fc81881d91dc1007e0018ed303c2076c0ef8ee11e363bdc0c78fba800b3d240018ed31e86001400f81c1005639948d0870f0b7600bc2438f4d0aea077c78d8ef7031e07a2017cf4f1e9239948d087130c4a12a43ea845d08ca3cf40688ea4805707047a18f4900063b4c21282ff1e8e0234241845f02b63c6c0a9877d1dc23a940338e5b031a3eec82e87510eae112431287e9095a187c31f813f1ea1007e0028f431e92007c2ba8f4d090e00ac0ad8e648057468400487131e8e18943e684a8803f00147a18f491e36007c21282ff08363d0c7a48f4708be120c04680031da6000403381c50efa3a940478e5b031a3eec82e87510eae112431280cd0fd212b424f861f1ea1007e732800900b23d1a004d1a10dfe0d8a002c0031da63d0c0278f491e96133c0028ee101be007c78d857f038a1274458818f1dee077c004401f9e863d2400f8201249200147708f431e923d2c0018ed3099e0bfc6118f4709de117c7a68c190ae203ca002c005029e3d0c7a4801f9cca003e2198170800b3d0c7a48f4b00063b4c267804f0afe12740f080050a9a161c36881b9001315b428c85330f323d1a002c57f1e363d0c7a580031da6133c0b380052492272a002c1e100063b4c0008195031e3a9477b80530156231c5c080f280070004002800f000600247a1801f1e8a00ac77080ed1e9201e4017814b1cca02840228ea5090e120c04791a7081a3d347a38149076e091c0b6402f968205242bf81e1204100ae7a4802f1cca00ac00f8f4500123d0c6e48dcb008a12243e08f50805f00ac041801f1e8a001400181550afe12743c0402b826a007c7a280090006003c0028dc91b9600ac0178e6500aa00340998549082e19e4342857f093a020c45b402f8006017a015c0091e86000c0078005000237246e5802b1e9a15dc0ed85711e9201e40aa8e65014201147528489234e22547a8864f0586024c236824300e100ae0158ef700063d2c6c88ff10e1e0484004844e805700247a1802b1e9a00bc0aa8e651e92121c022402f8056000c2bf80048057003c0ef881511323d1c28c80091e860dbc7a4401f9e92000c7a580091e86)) (q (ReplayFast.packedGroup 6 0xc769802d1e86012477b808901c2070c0c7807100f2000417082d71e7a0ae401182a080f3000c76980371e36012477b818f0386038404480611e9211740168f430fe201c482482e080e312141d2806b009e1aec866872b20d21cb43bf90c702220f5405e834e809301c402481df101901260308f49005a3d0c242845d1e9a12a43d0821b218e0124732407180c23d2424280371e3611740018ed3093211347a68071039207a4254818d031e1e7477b82a7213e3b82030c0371e3600b47a18f4900c2120424b849909363d147a680711ea207240f4818d113e39944d7821b0c424162030c061006e003c00180811cca227c25180910ade01e4432409181023994251889f00c200dc001881b10ca151c70a4081805a3d0c8d0870f0b76018404a8001003e0332030c0371e363d240008f4d039201c403081e880e300b47a1800f0ea644048d08e6500e21ff47a24071805a3d0c3a99101234239948638f4d0093017c57a4037805a3d0c007809500023d2401b8e6500ca46843848029009201c47a28497076e054477080cd107e1b1c0e08f4d1dee36142438721070a2012038c00f00e2028a03dc45d1af501c60078049005a3d0c01b8e6523421c2484a80011fc220fc7a6404980063b4c06f80a2806f056c007402d801e000c769802d1d4a01c47a28017032a064c78d8ef702b639946ca870902a23b8415382191e9900b61d8800f08de017401b802d0a161002016c00108de360c63a8813009200b400780711e9e0174000846f0156126424d8f4d1a1207dc2f081ae809311bc7cd402d801e3d2401680711e8a07ac3d084851e9e0174000846f0156360c6e48dcb1d9a12bc32080d6806f00042378d8300ba02ac1d883fb128e167c26580031da600b47328041031a0a9404a919b0e16412c2db811301ba00540c1823f1e4900b602e846f001e0ec421383fb0a121434036400f800600dc752800f00a600b40248f4308de108c04b4049810206340248ef700f63d340e780031da603847a584cf0e861cb439a80290c5e05d42ab84fe810300b401b8ea5001e014c03d8f4d00923bdc7a580031da60004055846f1eb23d0c267808109fe140c27786ad000a3b840f1814f031e3c6a040c0031da603843d487a7209642543a19031031e3b840a78f1a805b00dc752800f00a601ec7a68f4b00063b4c0008f4509da00b4055845d08de3d247a18af525a22542016c07b1e9a3d2c7a284ed0676000c76980491dee038401b8ea5031a00b47a1846f056a14647a78d6703ee17846498cba801f01ec7a68435001d01ee0018ed300923bdc000807b031e024203dc0371d4a01ec2378f4300020204048c83f1e3501ee03d802523ed01ee1a68f430932000c76980491dee038401b8ea51e960004055818d0e861cb401480811e36385428c817503961cbc03d408180063b4c7a580491dee03840e188b080f73b840a78e64809300dc75280491e9a14cc24c870d1e863d247a5807b08ba25140018ed3099e013c1d183b707a63d143c187a104dd01ee0248f4d00f314cc90840499e9200dc7528f4b00063b4c03c807b03463c6c0e481e90ea642ac8188ee103ba07240f487570c4a1d4c371874f012a10d400090590092033203dc079006e3a9421a800f1e96000c769889f08de3d0c7ac84cf0106272a03cc0371d4a10d47a4800f1e96121c0018ed3031a227c22e846f1e86133c25487a10dc60352030c18d12b900de0018ed3006e015478d403780063b4c01b8ef70326005a01bc43500c2003c7a68f4b00f23d147a48017031a2e0401b4079886a01840078f4d1cca000c03c8ef7002e06345c0816280f30edc0018ed303260362030c07901da3d0c24b8f4b00063b4c7a4801708ca064c77b814f1dc201843e78f4c80c313bc03040799e8a3d2c0018ed31e92005c0c681931dee053c01bcee100063b4c03c8f4d0a66205401b8fea80f313c406f848503a60a9c3fa879d0f4e12bc854850080df000c7698055832a005a023c49d076e473a007cf4b1e8e000c7698e6500823d24243919b059a1c2438790730b9201240238f4315aa003c7a24049a0e63d1c24b849b1e8a3d4427686411c7e171c3598500808f3d2c7a48e65090e000c769804123361c4c31284a908ba1c3c2e485310a3200bc17f8f4501ca13b4280402f9cca3d2c7a480031da601048cd8709212a40c477080470e2618942438431005e3d3a023c0031da607640ee80f71e35005e03c8e65002e012403180031da601540708ef70122037c770800b01ba3d2402380010f2a1d6c22e846122023d1c1d88e9707ce08847a68f37090e01bc78d80bf1ea207540454079809201e47a48f4f04fa3cf43238083030101260018ed300aa037c77080e11dee077403c8f4900023c94142807b054a0ab479e83090722020c7a780031da6053c78d818103de1904230804880f73d3c1428f2500063b4c02a80df1dc2005403c8047013a1c6437086e3047a08fc083808302a63d2c0c085ef0a05015600b80031da6011c02a807b0762020473287950eb61174385904b0226132c04f828500c610c41fd409f80063b4c023807b010239943e687948103005c03d80ed0101025e1d88fdf1f9d0206040845d1e8a005c02a8f4b00f60ec404b84ed23ee3d3204bcf4900f6005c1d8808108ba3d3c04b86411b263d4204bcf491e8a) (q (ReplayFast.packedGroup 6 0x3d4416c82df1e7a0ae479b400b8396000c769800f1e8e3d14245806b000a3c6c04692a509e23d2c0ad8e650082466c0258708800b000400281c900de3a9400f8f4300561174510818d03d21d4c00a806f1d4a007c7a180010056117402e80ad00160ebc1fe893f24a900ae00580050aaa0794015806700ca3b8473281530afe236a015c0051e92003c7a38811003e3d0c005802b1dc200b400a8c0705ca3d4200acf45001e3d1c1d59101218e3d240018ed31d1e005474f8e64805b01bc752801f1e86017404780051e9207242aa800f1e8e000c76980010ea61e840f481ed1fba06340c782eb0152367c77b8f3d05720afc07a909f02be387c24a402b80de3a9400f8f43000a07240168f3d05ca3d4401590ab0ea607a40c6880f05c100ae0018ed301be007c7a1800b00560012016c0031da6037c00f8f43001600147a4800f1e8e12340e4808d03323d4422984ad0f4242ac015cfe1180e3d1200fc00b00de3a940028f49001e3d1c24681c900063b4c1d3845f00123994006804f078612a43d087a30f0616ec1e981e9021a063472d8a98801700147a4800f1e8e12340018ed300563d140058f43009e0e9c22f8009095239943d084250f06252c7a5400b80563d140378ea5000a3d240e480031da600042118e65001600fc00f402b80de3a940028f490392003c7a38001075600c47a1802d1e9613b4747878f218e16ec0154031801e3d1c1d580051e92123422f8009095239943d08015218e3a3a016c06f1d4a00147a481c90002109c0f5875300571e8401881e8803f0634510401580be0012005c0411dbd00160078f47000a120c7a44005802a3d440e38f4d001e3d1c04680031da600040028e650082466c8d8870f05c216ec00f8092800b00547a880051e9a07940018001001600dc170803d0125002e0028f4b1e9a003c7a380031da6019c005806b1dc23d147a4802d1e86133c22f802a807b07840b040379e9a00547a884a100063b4c000806f1d4a023c01b818f1dee077c0664037838e003c7a3808d20b9005600a806f1d49005617281c7001e3d1c04680031da6005473280650eb1005600a8f4305ca3d340168f4500d63d240e3800f1e8e02340008fb120ba1894018c18d00622882016c4230ec500560028f4b001e3d1c0018ed3099e0054033800b1dc200ac22f8f488057003c7a383a700063b4c02783d30efe1e1435c803d0886044c28c818d031e427c77b4015800a3d2c0078f47011a071c17291191cca0e9c0018ed3099e013c866916315de1afc3c190e10e9e0f4c22e84631d4a014c44f84a3031a0a945d987431e7a00546bd87ff1e6d00a60708ef6800b000c7698f4d00563994020919b0e2618943848029212a440401b800f1e8e00147a2848b00d602347a4806f1d4a01740238ee101be071409b86bb005a077c77b838505e5011e7a6803700de3a9402e8f49000a3d140018ed300563994020919b0e121c4c312910103c2071c016c08f001e3d1c24583ab20e61024035808d00021aec16b80cd1e7a12847a8808b0c463cdc03d84aa805700dc01680051e8a000c769800100ea107c7a4806f1d4a00ac024818d031e288477b845d03be003c7a3825d0ad614642508b03008e0832015c509005501260378ea51e9200b401b841f00ae01d40078f47000a3d141d5848b00d6079404680491dee077c02a84a11ea2018479e827b1e9e2924863818480c30b64322835880ab023c00080cc8093023c000815300ae000c0b48049144202b4432809909863ff41f6404980063b4c77080df001e3d1c245806b08e201240bc87b925b23cda024c169000606e41b58353021d011e0078f47075601ac0468f5104f60b1479e4037801e3d1c0028f4509160eac7a18049006e1e7c3858047081201ac0468f4923420bc473284290c7e16f4311863b1ea101267a1800f1e8e00147a2848b00063b4c7a4845f001212a4732879f0f4643ac2dd88091d4a396c0c681531f763b82023c00f1e8e00147a2848b218e1e841af8f48806f003c7a38f4908920e7c40f402d806e14440164037801e3d1c0028f450756122c03580031da600042138e651e9e01048cd81eb0e121d1c8399095081207dc0e387db1e6e024c0ef81e11dee3b84070818f05e601dc1ba8136805b00147a1800f1e8e3d2422f8f451e9e10b40168ef703be00dc46b87a10f3e431c224834f103e07dc28c9110806f001c0008641177e3d42016c00f1e8e3d240018ed3009e0eac245806b011a03840c780171d4a00dc3f2802d1e7a3c943f1877f0f7214fc79b821105720a8201bc18f0386038422f804f075601ac04687a10f3e431c35f87830b664204779834f02220f54188858f02ea12ec830402d801e3d1c3f2827d1e7900160f2800f1e8e23247a18f49000a1094011c0091cc9001600188c9093a3fd41dc80230fe60012011c49d1fea0ee41b0800f004600b45e3825c8047008c24e8ff50772009400080031192145c690917f1fee1594055815d03be3a943b6807e805b1b3c147402386c212747fa8001000623240078325000a145c3528341093a3fd4012837d06cd003e0018ed3006e3c6c00780551d49003e0308f49005a3d3424380231e8a117400782ff0952109408a402d80463d1401b8f1b001e000c76982ff0f9e109477b8e6516f214640234023806e3c6c0308f4908ba) (ReplayFast.packedGroup 6 0x2c72010c021007a2b3c43f8036807b211401b802106d200f4564858d01ca2b44020861b053237cc309819b155100f601b893f159601140108e3b0079011e17b88f104a2123a022ca6f00870e1c01540418b3e18fc01083cf1b662b2a01fc4b51a7500f68548ad0806f03945688037007e00f4537403f81ca2b444408a98807b36cc1bf8a8a806f2b2c4228a0f024600aa018d0430c92117c2d3402f8dce155444e8600805b186c422402b8052190c5c5802b00522bc48a58fc3177900ae27d802b177a14840148642805700a40848af0805300a45de8881171500a600891a91749009e1bc8c16804b08c411c88c119b900663528506802f005c2a080250c121bbc2c185870abe196c797801923e23b640d58277119219e47114019802e1bbc3048541004a160c2af87550315005e01785090056182400b867708b603942899295078613ec0144017805e005c01586090a12009c016802508b63ff400684e90a260064820815d213e09441448017004a03943b689ea803300ac00c4027805e144c0158019005a00940138037213e0572013c02f029a19f400b868b0d06142401580310f5e164c1c583bf005a009c01e80851cfa3e747d48f951f1e3ba424684f50f1100f601781010a1200ac28984fb252a134c6184037805e142400b8609005600c42cb85951826144c27d8037007602dc072803d001a2a8a01ecc3113b240645924037800e1adc47740319a8e00bc289802b003208b40178513002e039402e8595005614242b4802d004a057484f876d048900be013802e805b00ac0138017004a182434586ef005a13a48f7867d0d0619dc02b87af0a9242ea016c6090dde07c2015c027004a1612013c0250c121bbc01390b101620c6c250863d23e209dc13e802b01860c84288816c804f00b4013835b0031009e3778609005600b40138030805700ac062856c80631bbc012822f0262161a013d241002e0b4405786090dde08b4016800d2422009476c834501ca00c401581e1004e00dc1b98888806f33840b0402d805a1bbc30481190ca100b6377856f002e182432d82fb0ca21284116800d0d1600641b98394805749044bc401f8c52211200bc02511ee04a4377801f00320e6c1a380171181007e01591f10c121bbc01b801f005a0fd4054403985b629d201bc02b004a1bbc47b860923e2152c23d84991e5d00ae01288f71b62152c304868b0dde00ac364803708f601cc22583b10fa612642d780630eaa212c79783071d52083a01bc6090dde05ea015c02511ee182434586ef018e05ec2254025805615e437786090cb6009413e80e9123e0adc29d8303001a0dcc01586ef0aea37c2015c02b0c121bbc01788e1011e02540038db101ca241412d8fa080070d0c73e8ebb1eda000c000402f8c1200ba018c00710461fdc4c2890501362522017c6ef03621942015c6090dde441428992e111c206c2012c00d0dde4aac012817302b60544015402d8dde094a015d2c323e218243778d271cf64232014c4d1186100968f886090dde009471888e0804b1bbc9554023944e0de4518401f81a6194a00bcd2704fa18247239215077607ea00ac55306e2029c0de82ce801f00e4012825e801718841cb4005800a2f941bc8b9e800b001471d82c1166900266d9819e800b039465040038e761d6a000c00100163d32000c0011e86005c7a4800f1e8e000c2308ea500ba11740028f1b12c23bdc00a80090a3e00ba005c0051e36065c0054003802a39940018ed300823d248cd87130c4a003c169400180063b4c00a8e650082080c0018ed300123d2c26780151cca003c7a383a700823d3c0218f25000a3c6c00085b920960f4c22e84631d4a43d40c681a300521d0a004c017002a3994005800f1e8e10847a480091e85005e7a4800f1e8e005c7a180150045005e0018ed3002a3994020800b075e3fd48df8f49090201147a840158016001478d80151e96005c1d78423029e033a00bc0151e963d240078f4700063b4c7a1804f074e117c26783d30f0a17247a780850a05005600280ba8017001478d800b029e39940018ed3008200540078f471b7a3d1200acf491e8a002c0028f1b002a053c732800f1e8e122c0028f1b001e3d1c0018ed3008200248cd8f430e261894254845d08c225947524015800a3c6c0058151002a39940c680051e363d147a584ed1e9a00ac1008f45002e3a947a4805d003e3d0a015cf451e9613b47a680151cca001478d8201000a3c6c00581d90056002c07c80031da601040c680051e36003c7a38f45075601ac04680171d4a023c0d18ef71e92038400f919b1e861c241d9853f042200ea015c18d000a3c6c12e8017067e068c7524015800a3c6c0a7800b9e8a001478d8ee100160054278815b1e950056770800f1e8e3d1477980031da61e3c7f892c880173d140078f4700063b4c73280411b7a39940058ee11e8a13d42788f4d1e96001478d857503b6000c7698041001e3d1c7a283ab09163d248cd87090e2641cc35c862514922c0c22280150955007e0028f1b03b6003c7a3848b23421c2438989af0d7218943f4881f05e2005630c851922223d42005cee11e9211740078f47000a3c6c000846108be3a947a1805d12ca360c4b0818d1dee072c0018ed301be3d140028f1b001e3d1c0058739215642041de81750a3e3d340ed88590942)))) (q (q (ReplayFast.packedGroup 6 0x1f438986250e12032c7068dff085a00bc01a816b028e11746b983c1054e38442508e08805f1a2c3478a2b211900a606586d50cde19ac33885bd0826178c8ac82770942210c24a80291a4a38846df87d71c5900a634483a0803318d44758e1080171a2431a88eb1c89002624f8e68800300646a5804b000208ec00c4001809600340048029006e00fc46d8021188200141a1800b003209c429b800109f6084c7448d8704ce0f441e4810700de1d82014c00b0052012c006802f153900a6025859f001a0d0c00c828d008220ba004c00b189a002400c804f0a6e13ec02f80048013002c00480190d1200a43768db30312274a014c04b17aa0de4014404b803200fc6d9885e807f3134005c00b007e432400c403f821e00fc5ed8379172100fe02b85bd007e081c0c083430d36164430186e705ba07540208055058e368447d806904c6411403d403fa2660062005c04b007e167c02e800d06fe002a02ec59f07220d0c0208057801a03f2025c0370096200401f801906fe2854899818100aa0174310864b125601e41c1904500d5012e01b804b0472023c00c91330e3a352c58d404b807e0034506804b03020154159404b801a0e4402b8018807f012c064807301162a5401f80370192006434d8e3b14ce042c25a8d45062a29e201fc04b019201cc00c808b152a148427d8009033a19dc22d803f0215022e02591a3003101ce00c804b0a4201cc2898a3880e7022c0048019011e00dc02080730339023e02a81fc8117006437680092035012e00c8a29009600dc0068a8303fa08e402a9133143d012e025859f00820d0c087405d8b16188434d85cd092238ba02bd133210d002600486cd00ae043a018c58d0061015e8958018801300640048d4b189d002602b80c90db6006402e8db300120604864808b0c1e00dc20e83c700aa3afa045c6db00ae002400c8db30216432406485210c2a167c005808b0b22352c01091a30b8a309a045c0190a26313202ec0570db601740c080098012006202ec63f003236cc103839680af38ec00cc0e5172a00640648aa3011627640478a3d012230c402e859f021a369c02b8b248123172c62940578192015a047c62b18a50236187832f196e42840808169046234bc1348e2923661b64307920a811720e46294089927e23c419b826880af0d0c02b4087999e17a4662403b978608e4540401d8b2a31d430881830076007422b4081807a0082005c00b14cd01fe072826880f7121c03540798d3618842f4858b0cb20b542e7407781ca2fbc6a5800480eb49cc8f840738cee397a009c013103101c60098fb080df004c2b3406b802644e200dc013003500ce6448a4b05262e72001c5930d161aa40018007006601ac22d86c504e229fc7118411113501ae2c990ef0d5200cc70180e907ba000c00383ef1bc2355c2c9868b084201ac44d40338006001c2c9868b0d523c9c8d98e2910f20f743628ea9227a1084211806b166209cc5dd40038b2643bc70786a90b261a2c8e585d914fe104407290a721a63e747d0806f08460a141bb8033056e000a037d0a70b26116c8d98f8f0d9a226c22f828f120901ae07c88e280cf166c8e04063801a42845634061810a17d202fce910cce3e7a00ac1010029004e072801280bb44d401b401380ba004c6a588bd06f200aa009c0130882260c0098b2912da005c82b89888027004c044808d127214ac49340138112021c02e86890dda148400680210a1a001400981890fcd0176006885311ce22a202bc041154501562f4818080a70034022404f801a0082026c5ef04d1012e0068a8280930fac19c40479cda0aaa022c0e515c501060058037005f0104082912b0d9a00bc22b8231007b4284015402f805e041411d912b0d9a464486184fb1c761b441e180451c5213a415182070c6a0e5c7b78007007a4afc02e8b990282379201ec02b007a0a4c1bc8bda808b08c4850904717090106036804100220892020c02f172a01044ec854d172a0c3c197804502021b6c3088201037228f421f8c64808b42841188e2904d2047434d8379060a2f7a020c30f16e244dc080810b1bb62484624403d86f228a2017d133045a039407f401986f22f7a005c0370016060400b8b1a801700dc020801900162c4c1fb802e801700dc00c804108ba002c590804716320cac022802f942a2c8430d863f15ce0a4c0878db30c6a41247b7400b806e010400c800b162a2c84356886110ba186c017865d0cc21a6c3018601065a0cbc2f98215087601340838216805f186c373855512022c6a00cc86110ba268c01e8b1306262c8430d8019162a043474890e90412461c3328661079a0f146c786010dce16cc326843703aa35fa00cc0411642186c01e8b13008e2c6400c869d02150066590802f0b220062023d1c900332c7c00c8b1a8083002c0428b248017002c80f8b24801701040058047251a2bf2023c9a308ba011c50a828907c10116431918f04a224fc3088d3506e22e6458f8b2100ba459c8ed400b80162bf458d854d008a1bac1cc4045942a480430d8b20801718fc6d9800b163d01064318b13064e407c5928041007b268c01e8b151cf247141a84041806a183c1fb8553142a2c8430d8ae7054248041498afd1bd20dac4b8403d821a36bc4b382310786460201bcf0317ae0abc58e80371c76316a01bc2af067a) (q (ReplayFast.packedGroup 6 0x35bc02e406380c6043403940918a9a00ac2a68379014501f62fd805c80cb0f2c6954059801a0022022c2011d9e3f940df8820806718d47d680010722167c03f85910106038c73f804503fe22cc75e86030eb61c4430087770bf200cc23082ef0c9a0162022c0831cfe019403f859106863c8434d807d0e124404301908301d61744373849103921f6a020c0390082011202fc16901b9010689b80788073082c22085cb10720034315803900ba00b40208017060600fc12a8d168073017c41c810d00c6172c006862b018601740208387119a00e403f8ecb1b4a0c0c5be803e80bf172c41c800d0c56024402f8ecb05ce01cc072819301c1039641c800d0b9618ac0618cb700b9038606180410561037e047832c819b015406c84e2805b00b4066401989ce006206ec4e50031036e270801881b3150c00c40d7a18624ca054c50b082d0026004804510fe035404b4009815202541bc80d7012e1b3436880090041035e1bc8b7f012d02a602e8019108e02a206ac3790129033604a8387012602fc02e80d500ba02fc5be80cc81ab00b491f807e81a7005c06240d186320002067c37900c5033690c803e811f0c3c1868074810b06d405a405d810a01741bc808e81930a7401f404181ca0102063c0e5254100fe072803e80170394005403b81ca00ea019c0e5006503160728bbc8073039401c402781ca009a011c0e50045030e0728248817f039494140bd81ca3c7205dc0e5155902e60728b94816f039447540b581ca181a059c0e5250d02c60728cbe815f039449b40ad81ca233a055c0e5175502a60728ac4814f03945c140a381ca3012050c0e5182d027e0728be2813b039463d409b81ca27da04cc0e5140d025e0728a92812b0394540409381ca29d2048c0e51571023e0728c14811b039452e408b81ca28c2044c0e519f1021e0728b5a810b03945e6408181ca2e7203dc0e5144d01e60728bce80eb039457d407381ca2e82037c0e5115501ae07288a480d303944e4406381ca2702030c0e51369017e07289e280bb017c41c805c80bf039467b405d81ca0034422805d04f244dc5e6405d81ca172c67b402d805a011202bcd090031015625f8018809f020c0ff824d028901364928018808309240be9283021a13f413c403f809a00fc17a8c0a807f27f401f804f194e0434020404f99de01342e58c0a809b0de45e1404b8de6081469f4041a26e2f0a01fc00d15b100a65f88d4b00510056850913704620052014c0e517ed00260048116804b00247664019800200648a5802517f2352c00c402586fe009400c8d4b169500960008881003303940148cdd008208c401f802519ce183400c837105f60b2414586550c2e48646724025808200a466e804d009600a466e802518ee168c0cd8ce4809b01040148cdd009a2ffc1bf8b51005f00041188127005d01360208001046206dc01f404b9be63392020cce5005233742c68001001a2b1c0128c7700320ccc81d85ab0202325c1e1850b1ce900fe0068ac7004a31dc0148cdd0032296411c832d0cca16ac1e183cb00023e3464b4037847234aa014cce5006e00a449e8ce6805300dc5da8089005100de00c8a59006e339c5da8ce5001a2b1c1bc8bff06d6023201bc019176a00dc13491f104620e1c5a890a101662b1a012c019004a339c5da803f19ba0fdc1a38ce514b2048c134403f976a4a9c004802519ce182c00c8553007e0dac37886df0082296405382fd20fd010600480190aa600fc0128ce706d63394378860b0dbe2ed41498da5158e09d46ef403f976a00a61bc8bfe804b00640128cdd07ee183c6728a59176a00a4714823100c500960068001158e00fc52c8025253900fe0068ac7003200fc1678231253900fe145921b19c900a6697826880330394014801906f22ed2014cd4b0051006600c802901ca352c5ff4029852a006601f80290d260db400c403f9c760062014ccd90c5600a4134803794b22ed40918ce4805300a46738a59176a003456380371b4a337201bc075176900a652c863f001a2b1c00c802919ba33945be82691a5e2ed2014c2392539006600c80e52551006629085132346003401089ed1696406400240098002020c00c800915ad00660148e0d0d12021400c40299c1a00246f680290c8e3812014c5bd1a3601843368028806b02142f9402f8bd20132014c71300f900460728cb28013000400480071c19002e5e7861b1799002636a86890ce2020c00880290016104c0048497093a00ba005c0e5006a13ec04180110d961a24369803f093619448ac842d001623ac1e18317006e2b846948e391c4e352425c84b5027900fe01a84fb010600443458689007e093c250842d22b20f0c1348e0d15c200dc25a8086807f020c00880290daa1a243388495253e382201bc4d115c100d604180110052498c48890090daa1a243388413092e00be24f849501ca4a7c4758e408053032c06085110c6e02e49604011805214447518adf0022020c36a86cb06120be40fc8f6b04b100a601480e50d121a2c17c868f004233bc52e8239010100a633586730052050c1ab402980221a2410740118dae1b2c008907b1d61004636a81031c1a0c0c041868b0d1200a41198011006a09a46ff85bf0c6a3842014ce0d06020bdc1818029005e00d636a868b0ce2271424e849507e23822017cd1b1c0a) (ReplayFast.packedGroup 5 0x1605886e68007001400680030c7e00b402c8005800e00ac002862b0652001401c8011066608c400380030c7e01ec000803b11822df402e80b700650046002811f0001001e187832f000e001401c80c6800f001c0088005009600aa008d2730002001c00282f706d607fc04182550451001e00288390056000c31f800720920374004c387010d001e0048001000600fc32c807f000a0044119800711a100460478873009d0026002883901c200fa001c0110012000c118805a80130014403800880070004001807f00120034002887f00ba02fc00f923e8007003404a8009000a00441188003007e44ec05d80c28007000c1c3809280230024002826500010026044800d0082001600280090026004404c8053017a43a44ba83c309f62ebc00040138012004c0068097016a44dc0534013801202cc009805d019e186c086833306f20e040358e9121d20c4c8c382090cca014430083a704ae006c3a4876f1ab619845bb89430dcd002602e80170012018c0598015007e009430d820f207600bc0184015804a005c00a800900c6008c1bc800700f6094400e40238c36192c00082e706f201ec12887d0802f029c0068016803b184430d83711eaa115c7148589003a0f0c54f80db00ad005e04b91370202000411b80a2802b0054004809f004a0244053805d0c360a4c7e486030c0a353c33284350aaa017c1b24015804a004c00280091fb20e041bc80b3010200542cf801700d601740059201236e129422f80711bc619b401a401786f2259c0808001046e031200ac329007e00ec032401386f2005a004c00d0026008c00a80088047017400980250046009c10780370b1a032201bc013004a186c582402780ba34bc03f401380d6029c002845d004a009c03d82ed001619341c080ab0d3a1b9c2ad801320d9009e015804501710096002802700f1005e0068094800b0014015837900490016012800d01aa00941bc800513f601ec00b8036804b028c00b803f014e003404b8077000a427489b90a100d2040404282390402022c6a6802507f237f202bc55500ad00f600b80a2806f00dc01f4005800a0334051400580e6001401e8001001a06d4010403d800a00f48578063079624f401f406386f2020201ec063019a00f2031c3c3046247bc01f8239004500160318005019a0f0c00680210136023489a8daf007e08c48f74005800a03361e19249000101ce1bc807280c70de44fd802a80b7428403183328033015406c850b019a105c1ed805b003102a61f580a881b710f41f991e68033036c8fb801881c308e4046405b81de22e402d884081bb0174046802b16fa0a4c05b83308187))) (q (ReplayFast.packedGroup 4 0x246406080cb01ad0016001914b0001000e0058003000e002400280490001001600280ad06f201ba005c0070026000a004c00d000e0014004800b002a027a005c0050012001c01e805d0012001404580a1000600a434e809723f217ec2aa804d087e029a004c0070016000c004805506160002005c0030012015406c8007015201b2004c00706f202ac34e85570dce034c0054007800e0044007807d0011004600b80030002004400c40178006015445d80008013001c0088062800f0014053800d012e002400380688013000c00d8009002d006e01f80050116029c0068da5012d005e00280a2801f0de405540098aa2049410085091b86029414881dd1a3d001e00280030052248402a80a31ac6000a002c0030b960014004802a800b000c02e800f000a02bc135921c800b00140038b7d04660002007c089000f0014006800310fe005c47a854f0632001c35481a904e2221400780670501001e00b8005000623d401f8007001a008411c80de802f0004002830308ce0174403800d045a00fc003809d004208e402180750e2e0182003c87f01190016003800510fe023400b822d0009005e003807f00ba00fc1eb80c4802b011c001400580220012009c1e700d9001600380b7000601fc34d80011df2001400c401181a2000a003c5cb0005) (q (ReplayFast.packedGroup 1 0xc120850d000d0016001812f000a000c28a91b90692020c8048677086624644e283af0182032c10f80d70612463c41081f303ea046a003c083025a) (ReplayFast.packedGroup 0 0x200240018001000e0012001d0c30005002628a8002800f)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38238 : (runProg 6 (evenMask 217) (s38238,get4 s38238 0) p38238).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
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
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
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
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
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
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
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
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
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
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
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
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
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
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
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
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3906 := (m.poolC true [21] [2, 4] 0 1 (by decide))
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4253 := (m.poolC true [25, 26] [2] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4329 := (m.poolC true [26, 41] [2] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4345 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4377 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4389 := (m.poolC true [28, 44] [2] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4577 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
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
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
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
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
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
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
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
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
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
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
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
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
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
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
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
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h8 h28 h30 h31 h36 h46 h48 h54 h58 h61 h63 h64 h76 h84 h87 h92 h93 h104 h107 h116 h117 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u20 := (R u84 Z970 84)
  have u95 := (R u31 Z1553 31)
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
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u161 := (R Z3621 u205 205)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s38238 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4205 u36 36),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u76 Z797 76),Z5049,(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1763,(R Z5632 u48 48),Z1763,Z1763⟩,⟨(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R Z6544 u28 28) u92 92),(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z2740 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u84 Z186 84),Z4364,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R (R (R u84 Z1018 84) u92 92) u116 116),(R Z5338 u93 93),(R (R (R u84 Z1018 84) u92 92) u116 116),(R (R (R u84 Z1018 84) u92 92) u116 116)⟩,⟨Z1977,Z5741,Z1977,Z1977⟩,⟨(R u121 Z2961 121),Z6863,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z440,Z4543,Z440,Z440⟩,⟨(R u84 Z1225 84),Z5433,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R (R (R Z2267 u12 12) u36 36) u48 48),Z5860,(R (R (R Z2267 u12 12) u36 36) u48 48),(R (R (R Z2267 u12 12) u36 36) u48 48)⟩,⟨Z3323,Z7336,Z3323,Z3323⟩⟩,⟨⟨Z638,(R Z4712 u117 117),Z638,Z638⟩,⟨(R u63 (R u31 Z1562 31) 63),(R Z5518 u93 93),(R u63 (R u31 Z1562 31) 63),(R u63 (R u31 Z1562 31) 63)⟩,⟨Z2503,Z6232,Z2503,Z2503⟩,⟨Z3633,Z7686,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z4244,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z843 65),(R Z5224 u93 93),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1846,(R Z5661 u36 36),Z1846,Z1846⟩,⟨(R u63 Z2830 63),Z6642,(R u63 Z2830 63),(R u63 Z2830 63)⟩⟩,⟨⟨(R Z270 u8 8),(R (R Z4408 u93 93) u117 117),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R (R Z1074 u93 93) u117 117),(R Z5360 u36 36),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u71 Z2023 71),(R Z5772 u48 48),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z3033 57),Z6951,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u76 Z477 76),Z4582,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u121 Z1271 121),(R (R Z5450 u36 36) u117 117),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2313,Z6008,Z2313,Z2313⟩,⟨Z3382,(R (R Z7452 u28 28) u92 92),Z3382,Z3382⟩⟩,⟨⟨Z679,Z4953,Z679,Z679⟩,⟨(R Z1658 u92 92),(R Z5549 u93 93),(R Z1658 u92 92),(R Z1658 u92 92)⟩,⟨Z2564,Z6304,Z2564,Z2564⟩,⟨Z3691,(R (R (R (R Z7761 u28 28) u92 92) u104 104) u116 116),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4295,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z891 84),(R Z5259 u107 107),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1888,(R (R Z5680 u36 36) u48 48),Z1888,Z1888⟩,⟨Z2884,Z6706,Z2884,Z2884⟩⟩,⟨⟨(R u71 Z322 71),Z4448,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1118,(R (R Z5386 u107 107) u117 117),Z1118,Z1118⟩,⟨(R u121 Z2117 121),(R Z5802 u107 107),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z7025 u116 116),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u76 Z522 76),Z4632,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R Z1340 u92 92),(R Z5473 u107 107),(R Z1340 u92 92),(R Z1340 u92 92)⟩,⟨(R u126 Z2377 126),Z6076,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3430,Z7587,Z3430,Z3430⟩⟩,⟨⟨Z705,(R Z4977 u93 93),Z705,Z705⟩,⟨Z1706,(R Z5574 u93 93),Z1706,Z1706⟩,⟨Z2620,Z6392,Z2620,Z2620⟩,Z3799⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4323 u36 36),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z917,Z5305,Z917,Z917⟩,⟨Z1928,(R Z5700 u36 36),Z1928,Z1928⟩,⟨(R u57 Z2941 57),Z6781,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4491 u36 36),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u31 (R u7 Z1146 7) 31),(R Z5413 u117 117),(R u31 (R u7 Z1146 7) 31),(R u31 (R u7 Z1146 7) 31)⟩,⟨Z2183,Z5829,Z2183,Z2183⟩,⟨(R u63 (R u31 Z3229 31) 63),(R (R Z7217 u28 28) u92 92),(R u63 (R u31 Z3229 31) 63),(R u63 (R u31 Z3229 31) 63)⟩⟩,⟨⟨(R (R u76 Z595 76) u92 92),Z4676,(R (R u76 Z595 76) u92 92),(R (R u76 Z595 76) u92 92)⟩,⟨(R u31 Z1459 31),Z5496,(R u31 Z1459 31),(R u31 Z1459 31)⟩,⟨Z2431,(R Z6152 u104 104),Z2431,Z2431⟩,⟨Z3500,Z7636,Z3500,Z3500⟩⟩,⟨⟨(R u71 Z749 71),Z5018,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1744,(R Z5601 u48 48),Z1744,Z1744⟩,⟨(R Z2662 u116 116),Z6468,(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z4084⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z4215,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u76 Z802 76),Z5193,(R u76 Z802 76),(R u76 Z802 76)⟩,⟨(R Z1788 u36 36),Z5640,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u126 Z2809 126),(R (R Z6558 u28 28) u92 92),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4376 u36 36) u93 93),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R (R u84 Z1022 84) u92 92) u116 116),Z5344,(R (R (R u84 Z1022 84) u92 92) u116 116),(R (R (R u84 Z1022 84) u92 92) u116 116)⟩,⟨(R u7 Z1987 7),(R Z5748 u117 117),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6889,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z457,(R Z4561 u48 48),Z457,Z457⟩,⟨(R Z1232 u87 87),Z5437,(R Z1232 u87 87),(R Z1232 u87 87)⟩,⟨(R u76 Z2281 76),Z5956,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3351,Z7352,Z3351,Z3351⟩⟩,⟨⟨(R Z650 u93 93),Z4723,(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R u63 (R u31 Z1568 31) 63),(R (R Z5524 u36 36) u93 93),(R u63 (R u31 Z1568 31) 63),(R u63 (R u31 Z1568 31) 63)⟩,⟨Z2507,Z6248,Z2507,Z2507⟩,⟨Z3642,Z7717,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4260 u93 93),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z851 65),(R Z5235 u36 36),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R Z1865 u104 104) u116 116),(R Z5666 u36 36),(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨(R u63 Z2836 63),Z6652,(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨Z294,(R Z4415 u93 93),Z294,Z294⟩,⟨Z1079,(R Z5366 u48 48),Z1079,Z1079⟩,⟨(R (R (R Z2052 u8 8) u36 36) u48 48),(R Z5779 u117 117),(R (R (R Z2052 u8 8) u36 36) u48 48),(R (R (R Z2052 u8 8) u36 36) u48 48)⟩,⟨(R u121 Z3059 121),Z6970,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u76 Z481 76),(R (R Z4596 u48 48) u107 107),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1288,(R Z5455 u107 107),Z1288,Z1288⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),Z6026,(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,⟨Z3388,Z7505,Z3388,Z3388⟩⟩,⟨⟨Z684,(R Z4957 u107 107),Z684,Z684⟩,⟨(R u1 Z1668 1),(R (R Z5556 u93 93) u107 107),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R (R (R Z2582 u54 54) u58 58) u178 178),Z6328,(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R (R Z2582 u54 54) u58 58) u178 178)⟩,⟨Z3726,(R (R (R Z7766 u28 28) u92 92) u116 116),Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4300 u117 117),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z897,Z5265,Z897,Z897⟩,⟨Z1897,(R Z5685 u36 36),Z1897,Z1897⟩,⟨(R (R (R Z2899 u54 54) u64 64) u184 184),Z6715,(R (R (R Z2899 u54 54) u64 64) u184 184),(R (R (R Z2899 u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4455 u117 117),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1124,(R Z5397 u48 48),Z1124,Z1124⟩,⟨(R Z2131 u107 107),(R Z5809 u107 107),(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R u126 Z3199 126),Z7067,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u76 Z573 76),Z4644,(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R u31 Z1358 31),(R Z5478 u107 107),(R u31 Z1358 31),(R u31 Z1358 31)⟩,⟨(R u126 Z2386 126),Z6098,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3446,(R (R (R Z7592 u28 28) u92 92) u104 104),Z3446,Z3446⟩⟩,⟨⟨(R u7 Z714 7),Z4989,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1720,(R Z5579 u93 93),Z1720,Z1720⟩,⟨Z2631,(R (R Z6410 u28 28) u92 92),Z2631,Z2631⟩,Z3866⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4331,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z942 u20 20),Z5316,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),(R Z5710 u48 48),(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,⟨(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),Z6812,(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩⟩,⟨⟨(R u1 Z404 1),(R (R Z4500 u36 36) u117 117),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1184,(R Z5420 u93 93),Z1184,Z1184⟩,⟨Z2188,(R Z5838 u48 48),Z2188,Z2188⟩,⟨(R u126 Z3301 126),(R (R (R Z7255 u28 28) u92 92) u116 116),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨Z599,Z4684,Z599,Z599⟩,⟨(R u126 Z1541 126),Z5501,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R Z2451 u127 127),Z6176,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3517,(R (R Z7648 u28 28) u92 92),Z3517,Z3517⟩⟩,⟨⟨(R (R (R Z780 u8 8) u12 12) u48 48),(R Z5026 u107 107),(R (R (R Z780 u8 8) u12 12) u48 48),(R (R (R Z780 u8 8) u12 12) u48 48)⟩,⟨Z1751,Z5612,Z1751,Z1751⟩,⟨Z2667,(R Z6488 u116 116),Z2667,Z2667⟩,(R Z4096 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4224,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z811,Z5206,Z811,Z811⟩,⟨Z1794,Z5645,Z1794,Z1794⟩,⟨(R u126 Z2816 126),(R (R Z6566 u28 28) u92 92),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4388 u93 93) u107 107),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1030,Z5349,Z1030,Z1030⟩,⟨(R u7 Z1995 7),(R Z5759 u107 107),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3018,Z6901,Z3018,Z3018⟩⟩,⟨⟨(R Z461 u12 12),Z4568,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u57 Z1244 57),Z5441,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u76 Z2286 76),Z5972,(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨Z3357,Z7382,Z3357,Z3357⟩⟩,⟨⟨Z654,Z4927,Z654,Z654⟩,⟨Z1606,(R (R (R Z5528 u36 36) u93 93) u117 117),Z1606,Z1606⟩,⟨(R u57 Z2518 57),Z6268,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3649,(R (R Z7747 u28 28) u92 92),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4272,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z864,Z5245,Z864,Z864⟩,⟨(R (R Z1869 u104 104) u116 116),(R Z5670 u36 36),(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,⟨Z2857,(R Z6668 u116 116),Z2857,Z2857⟩⟩,⟨⟨Z298,(R Z4424 u36 36),Z298,Z298⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),Z5376,(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨(R (R (R Z2056 u8 8) u36 36) u48 48),(R Z5784 u117 117),(R (R (R Z2056 u8 8) u36 36) u48 48),(R (R (R Z2056 u8 8) u36 36) u48 48)⟩,⟨(R (R (R Z3092 u58 58) u64 64) u188 188),Z6981,(R (R (R Z3092 u58 58) u64 64) u188 188),(R (R (R Z3092 u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z486,(R Z4611 u107 107),Z486,Z486⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),(R Z5460 u117 117),(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨Z2334,Z6040,Z2334,Z2334⟩,⟨Z3415,(R (R (R Z7529 u28 28) u92 92) u116 116),Z3415,Z3415⟩⟩,⟨⟨Z692,(R Z4962 u117 117),Z692,Z692⟩,⟨(R u65 Z1692 65),(R (R Z5562 u93 93) u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2605,Z6352,Z2605,Z2605⟩,⟨Z3750,Z7822,Z3750,Z3750⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4306,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z903 84),Z5272,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1908,(R (R Z5690 u36 36) u48 48),Z1908,Z1908⟩,⟨(R (R Z2925 u104 104) u116 116),Z6730,(R (R Z2925 u104 104) u116 116),(R (R Z2925 u104 104) u116 116)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4472 u36 36),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1128,(R Z5401 u48 48),Z1128,Z1128⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),(R Z5817 u48 48),(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,⟨(R u126 Z3203 126),Z7081,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u76 Z579 76),(R Z4654 u48 48),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨Z1387,Z5486,Z1387,Z1387⟩,⟨(R u126 Z2393 126),Z6112,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3470,(R (R Z7596 u28 28) u92 92),Z3470,Z3470⟩⟩,⟨⟨(R u31 (R u7 Z722 7) 31),(R Z4996 u36 36),(R u31 (R u7 Z722 7) 31),(R u31 (R u7 Z722 7) 31)⟩,⟨Z1732,(R Z5588 u36 36),Z1732,Z1732⟩,⟨(R Z2639 u179 179),Z6428,(R Z2639 u179 179),(R Z2639 u179 179)⟩,Z3914⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4342 u48 48),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z952 84),Z5321,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1968,(R Z5722 u107 107),Z1968,Z1968⟩,⟨(R u121 Z2952 121),Z6822,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u65 Z421 65),Z4516,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1205 u8 8) u20 20),(R (R Z5424 u48 48) u93 93),(R (R Z1205 u8 8) u20 20),(R (R Z1205 u8 8) u20 20)⟩,⟨Z2198,(R (R Z5843 u48 48) u117 117),Z2198,Z2198⟩,⟨(R u126 Z3305 126),Z7301,(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨Z618,(R Z4695 u117 117),Z618,Z618⟩,⟨(R u126 Z1546 126),(R (R Z5509 u36 36) u93 93),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2484,Z6192,Z2484,Z2484⟩,⟨Z3545,Z7661,Z3545,Z3545⟩⟩,⟨⟨(R u76 Z785 76),(R Z5036 u48 48),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1755,(R (R Z5618 u48 48) u107 107),Z1755,Z1755⟩,⟨(R (R Z2689 u20 20) u36 36),Z6508,(R (R Z2689 u20 20) u36 36),(R (R Z2689 u20 20) u36 36)⟩,(R Z4107 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4236,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u1 Z825 1),Z5212,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1814,(R Z5653 u36 36),Z1814,Z1814⟩,⟨Z2826,Z6620,Z2826,Z2826⟩⟩,⟨⟨Z264,(R Z4400 u93 93),Z264,Z264⟩,⟨Z1047,(R (R Z5356 u36 36) u48 48),Z1047,Z1047⟩,⟨(R u71 Z2018 71),(R Z5768 u48 48),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z3022 57),Z6931,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u76 Z470 76),(R Z4576 u117 117),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u57 Z1254 57),(R Z5446 u36 36),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2295,Z5988,Z2295,Z2295⟩,⟨Z3375,(R Z7397 u116 116),Z3375,Z3375⟩⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),(R Z4938 u93 93),(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨(R (R Z1654 u92 92) u95 95),(R Z5537 u93 93),(R (R Z1654 u92 92) u95 95),(R (R Z1654 u92 92) u95 95)⟩,⟨(R u121 Z2547 121),(R Z6288 u116 116),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3665,(R (R Z7755 u28 28) u92 92),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4286 u48 48),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z882,(R (R Z5251 u36 36) u48 48),Z882,Z882⟩,⟨Z1876,(R (R Z5675 u36 36) u107 107),Z1876,Z1876⟩,⟨(R (R (R Z2875 u87 87) u117 117) u127 127),(R Z6686 u104 104),(R (R (R Z2875 u87 87) u117 117) u127 127),(R (R (R Z2875 u87 87) u117 117) u127 127)⟩⟩,⟨⟨(R (R u7 Z317 7) u8 8),Z4440,(R (R u7 Z317 7) u8 8),(R (R u7 Z317 7) u8 8)⟩,⟨Z1105,Z5380,Z1105,Z1105⟩,⟨(R u57 Z2091 57),(R (R Z5796 u48 48) u107 107),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R Z3118 u116 116),(R (R Z6998 u28 28) u92 92),(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨(R Z515 u12 12),(R Z4623 u48 48),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R Z1336 u92 92),Z5468,(R Z1336 u92 92),(R Z1336 u92 92)⟩,⟨Z2344,Z6056,Z2344,Z2344⟩,⟨Z3424,Z7571,Z3424,Z3424⟩⟩,⟨⟨Z701,(R Z4968 u93 93),Z701,Z701⟩,⟨(R u65 Z1700 65),(R (R Z5567 u48 48) u93 93),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2611,Z6376,Z2611,Z2611⟩,⟨Z3757,(R Z7852 u116 116),Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4319,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z908,Z5290,Z908,Z908⟩,⟨(R Z1922 u117 117),(R Z5695 u36 36),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R (R Z2929 u104 104) u116 116),Z6767,(R (R Z2929 u104 104) u116 116),(R (R Z2929 u104 104) u116 116)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4484 u36 36),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u7 Z1139 7),Z5406,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2164,(R Z5821 u48 48),Z2164,Z2164⟩,⟨(R u126 Z3207 126),Z7127,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u76 Z587 76),(R (R Z4660 u48 48) u117 117),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R Z1391 u92 92),(R Z5491 u48 48),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R u63 Z2415 63),Z6128,(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3488,Z7622,Z3488,Z3488⟩⟩,⟨⟨(R u71 Z736 71),(R Z5000 u36 36),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1739,(R Z5593 u36 36),Z1739,Z1739⟩,⟨Z2658,(R Z6444 u116 116),Z2658,Z2658⟩,(R Z4068 u93 93)⟩⟩,⟨⟨⟨(R (R (R Z163 u8 8) u12 12) u36 36),Z4348,(R (R (R Z163 u8 8) u12 12) u36 36),(R (R (R Z163 u8 8) u12 12) u36 36)⟩,⟨(R u84 Z999 84),(R (R Z5328 u36 36) u93 93),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R Z1973 u104 104),(R Z5732 u48 48),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u121 Z2956 121),(R (R Z6841 u28 28) u92 92),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u65 Z428 65),Z4531,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u84 Z1220 84),(R Z5428 u93 93),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R Z2213 u171 171),(R Z5850 u48 48),(R Z2213 u171 171),(R Z2213 u171 171)⟩,⟨Z3318,Z7325,Z3318,Z3318⟩⟩,⟨⟨Z625,Z4702,Z625,Z625⟩,⟨(R u63 (R u31 Z1557 31) 63),(R (R Z5514 u48 48) u93 93),(R u63 (R u31 Z1557 31) 63),(R u63 (R u31 Z1557 31) 63)⟩,⟨Z2493,Z6212,Z2493,Z2493⟩,⟨Z3559,(R Z7676 u116 116),Z3559,Z3559⟩⟩,⟨⟨(R u76 Z791 76),Z5042,(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z1759,(R Z5625 u48 48),Z1759,Z1759⟩,⟨Z2731,(R Z6528 u116 116),Z2731,Z2731⟩,Z4192⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4208 u36 36),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z799,(R Z5051 u117 117),Z799,Z799⟩,⟨Z1764,(R Z5633 u48 48),Z1764,Z1764⟩,⟨(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R Z6548 u28 28) u92 92),(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R (R Z2741 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u84 (R u76 Z187 76) 84),(R Z4371 u93 93),(R u84 (R u76 Z187 76) 84),(R u84 (R u76 Z187 76) 84)⟩,⟨(R (R u84 Z1019 84) u116 116),(R Z5340 u36 36),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R u7 Z1981 7),(R Z5743 u117 117),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2962 121),Z6868,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z446,Z4544,Z446,Z446⟩,⟨(R u84 Z1226 84),(R Z5434 u107 107),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R (R (R Z2268 u12 12) u36 36) u48 48),(R Z5864 u117 117),(R (R (R Z2268 u12 12) u36 36) u48 48),(R (R (R Z2268 u12 12) u36 36) u48 48)⟩,⟨Z3325,Z7337,Z3325,Z3325⟩⟩,⟨⟨(R Z646 u93 93),(R Z4715 u117 117),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R u63 (R u31 Z1563 31) 63),(R Z5519 u93 93),(R u63 (R u31 Z1563 31) 63),(R u63 (R u31 Z1563 31) 63)⟩,⟨(R Z2504 u104 104),Z6236,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3635,(R Z7687 u116 116),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z4248,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z845 65),(R Z5225 u93 93),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1848,(R (R Z5663 u36 36) u107 107),Z1848,Z1848⟩,⟨Z2832,Z6644,Z2832,Z2832⟩⟩,⟨⟨(R Z271 u8 8),(R Z4412 u93 93),(R Z271 u8 8),(R Z271 u8 8)⟩,⟨(R (R (R Z1075 u87 87) u93 93) u117 117),(R Z5361 u36 36),(R (R (R Z1075 u87 87) u93 93) u117 117),(R (R (R Z1075 u87 87) u93 93) u117 117)⟩,⟨(R Z2024 u104 104),Z5774,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u57 Z3034 57),Z6953,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u76 Z478 76),Z4584,(R u76 Z478 76),(R u76 Z478 76)⟩,⟨(R u121 Z1276 121),(R Z5451 u36 36),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),(R Z6012 u104 104),(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,⟨Z3384,Z7483,Z3384,Z3384⟩⟩,⟨⟨Z680,(R Z4954 u36 36),Z680,Z680⟩,⟨Z1659,(R (R Z5551 u93 93) u107 107),Z1659,Z1659⟩,⟨Z2570,Z6308,Z2570,Z2570⟩,⟨Z3692,(R (R Z7763 u28 28) u92 92),Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4296,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z892 84),(R Z5261 u48 48),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1893,(R Z5681 u36 36),Z1893,Z1893⟩,⟨Z2885,Z6708,Z2885,Z2885⟩⟩,⟨⟨(R u71 Z324 71),Z4451,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1119,(R Z5387 u107 107),Z1119,Z1119⟩,⟨(R u121 Z2119 121),(R Z5804 u107 107),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 Z3195 126),Z7056,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u76 Z525 76),(R Z4635 u117 117),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1341,(R (R Z5474 u48 48) u107 107),Z1341,Z1341⟩,⟨(R u126 Z2380 126),Z6080,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3441,(R (R Z7589 u28 28) u92 92),Z3441,Z3441⟩⟩,⟨⟨(R u7 Z707 7),(R Z4979 u36 36),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1712,(R Z5575 u93 93),Z1712,Z1712⟩,⟨Z2623,Z6400,Z2623,Z2623⟩,Z3800⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4324 u36 36),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z938 u20 20),(R Z5308 u117 117),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1931,(R (R Z5702 u36 36) u117 117),Z1931,Z1931⟩,⟨(R u57 Z2945 57),Z6806,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u1 Z395 1),(R Z4492 u36 36),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u7 Z1148 7),Z5415,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2185,(R Z5832 u117 117),Z2185,Z2185⟩,⟨(R u63 (R u31 Z3230 31) 63),Z7227,(R u63 (R u31 Z3230 31) 63),(R u63 (R u31 Z3230 31) 63)⟩⟩,⟨⟨(R (R u76 Z596 76) u92 92),(R Z4679 u117 117),(R (R u76 Z596 76) u92 92),(R (R u76 Z596 76) u92 92)⟩,⟨(R u31 Z1461 31),Z5497,(R u31 Z1461 31),(R u31 Z1461 31)⟩,⟨(R (R Z2448 u107 107) u127 127),Z6160,(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,⟨Z3501,Z7637,Z3501,Z3501⟩⟩,⟨⟨(R Z754 u95 95),Z5019,(R Z754 u95 95),(R Z754 u95 95)⟩,⟨Z1746,Z5606,Z1746,Z1746⟩,⟨(R Z2663 u116 116),Z6472,(R Z2663 u116 116),(R Z2663 u116 116)⟩,(R Z4088 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4216,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u76 Z803 76),Z5195,(R u76 Z803 76),(R u76 Z803 76)⟩,⟨(R Z1790 u36 36),Z5641,(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨(R u126 Z2812 126),(R (R Z6560 u28 28) u92 92),(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4377 u93 93),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1023,(R Z5345 u48 48),Z1023,Z1023⟩,⟨(R u7 Z1990 7),Z5750,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R (R Z6891 u28 28) u92 92),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z458,(R Z4562 u48 48),Z458,Z458⟩,⟨Z1235,Z5438,Z1235,Z1235⟩,⟨(R u76 Z2283 76),Z5960,(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨Z3352,(R (R Z7356 u28 28) u92 92),Z3352,Z3352⟩⟩,⟨⟨(R Z651 u93 93),Z4724,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R u63 (R u31 Z1569 31) 63),(R (R (R Z5525 u36 36) u48 48) u93 93),(R u63 (R u31 Z1569 31) 63),(R u63 (R u31 Z1569 31) 63)⟩,⟨(R u57 Z2509 57),Z6252,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3644,Z7727,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4264,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u65 Z854 65),Z5236,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1866 u104 104),(R Z5667 u36 36),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨Z2837,(R Z6656 u104 104),Z2837,Z2837⟩⟩,⟨⟨Z295,(R Z4416 u93 93),Z295,Z295⟩,⟨Z1082,Z5370,Z1082,Z1082⟩,⟨(R (R Z2053 u8 8) u36 36),Z5780,(R (R Z2053 u8 8) u36 36),(R (R Z2053 u8 8) u36 36)⟩,⟨(R (R Z3069 u107 107) u127 127),(R (R Z6972 u28 28) u92 92),(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩⟩,⟨⟨(R u76 Z482 76),(R Z4600 u107 107),(R u76 Z482 76),(R u76 Z482 76)⟩,⟨Z1296,Z5456,Z1296,Z1296⟩,⟨(R (R Z2321 u61 61) u173 173),Z6028,(R (R Z2321 u61 61) u173 173),(R (R Z2321 u61 61) u173 173)⟩,⟨Z3390,Z7506,Z3390,Z3390⟩⟩,⟨⟨Z686,(R Z4959 u48 48),Z686,Z686⟩,⟨(R u1 Z1672 1),(R (R Z5557 u93 93) u107 107),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),(R Z6332 u104 104),(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩,⟨Z3727,(R (R Z7767 u28 28) u92 92),Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4301,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z899,Z5266,Z899,Z899⟩,⟨Z1898,(R (R Z5687 u36 36) u48 48),Z1898,Z1898⟩,⟨(R (R (R Z2900 u54 54) u64 64) u184 184),Z6718,(R (R (R Z2900 u54 54) u64 64) u184 184),(R (R (R Z2900 u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4456 u117 117),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1125,(R Z5398 u48 48),Z1125,Z1125⟩,⟨Z2136,(R (R Z5811 u107 107) u117 117),Z2136,Z2136⟩,⟨(R u126 Z3200 126),Z7070,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u76 Z574 76),(R Z4650 u48 48),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u31 Z1360 31),(R Z5481 u48 48),(R u31 Z1360 31),(R u31 Z1360 31)⟩,⟨(R u126 Z2388 126),Z6100,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3447,(R (R Z7593 u28 28) u92 92),Z3447,Z3447⟩⟩,⟨⟨(R u7 Z716 7),(R Z4992 u36 36),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1729,(R (R Z5581 u93 93) u117 117),Z1729,Z1729⟩,⟨Z2632,(R (R Z6412 u28 28) u92 92),Z2632,Z2632⟩,Z3868⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4332,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z943,Z5317,Z943,Z943⟩,⟨(R (R (R Z1950 u46 46) u54 54) u166 166),Z5711,(R (R (R Z1950 u46 46) u54 54) u166 166),(R (R (R Z1950 u46 46) u54 54) u166 166)⟩,⟨(R u121 Z2949 121),Z6817,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4504 u36 36),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1191,(R Z5421 u93 93),Z1191,Z1191⟩,⟨Z2191,(R (R Z5839 u48 48) u117 117),Z2191,Z2191⟩,⟨(R u126 Z3302 126),(R (R Z7256 u28 28) u92 92),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z606,Z4686,Z606,Z606⟩,⟨(R u126 Z1542 126),(R Z5503 u117 117),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R (R Z2452 u107 107) u127 127),Z6180,(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3519,(R (R Z7649 u28 28) u92 92),Z3519,Z3519⟩⟩,⟨⟨(R (R Z782 u8 8) u48 48),(R Z5027 u107 107),(R (R Z782 u8 8) u48 48),(R (R Z782 u8 8) u48 48)⟩,⟨Z1752,(R Z5613 u117 117),Z1752,Z1752⟩,⟨Z2668,Z6492,Z2668,Z2668⟩,Z4100⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4228 u48 48),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u1 Z814 1),Z5209,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1797,(R Z5647 u117 117),Z1797,Z1797⟩,⟨(R u126 Z2818 126),(R (R Z6568 u28 28) u92 92),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4389 u93 93),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1032,Z5350,Z1032,Z1032⟩,⟨(R u7 Z1996 7),(R Z5761 u48 48),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u63 (R u57 Z3019 57) 63),Z6920,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R Z462 u12 12),Z4571,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u57 Z1245 57),(R Z5443 u36 36),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u76 Z2287 76),Z5976,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3359,Z7387,Z3359,Z3359⟩⟩,⟨⟨Z657,(R Z4930 u48 48),Z657,Z657⟩,⟨(R u31 Z1614 31),(R (R Z5529 u36 36) u93 93),(R u31 Z1614 31),(R u31 Z1614 31)⟩,⟨(R u121 Z2535 121),Z6272,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3651,(R (R Z7750 u28 28) u92 92),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4276,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z869,(R Z5247 u36 36),Z869,Z869⟩,⟨(R (R Z1870 u104 104) u116 116),(R (R Z5672 u36 36) u107 107),(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,⟨(R (R Z2872 u117 117) u127 127),Z6672,(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩⟩,⟨⟨(R u7 Z308 7),Z4428,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),Z5377,(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨Z2083,Z5786,Z2083,Z2083⟩,⟨(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),Z6986,(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z491,(R Z4612 u107 107),Z491,Z491⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R Z5464 u107 107),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2336,Z6044,Z2336,Z2336⟩,⟨Z3417,(R (R Z7530 u28 28) u92 92),Z3417,Z3417⟩⟩,⟨⟨Z695,Z4963,Z695,Z695⟩,⟨(R u65 Z1694 65),(R Z5563 u93 93),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2607 u116 116),Z6356,(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3752,(R Z7826 u104 104),Z3752,Z3752⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4307,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z904 84),Z5274,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1919,(R (R Z5691 u36 36) u48 48),Z1919,Z1919⟩,⟨(R Z2926 u116 116),Z6752,(R Z2926 u116 116),(R Z2926 u116 116)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4473 u36 36),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u7 Z1132 7),Z5403,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),(R Z5818 u48 48),(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,⟨(R u126 Z3204 126),(R (R Z7097 u28 28) u92 92),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u76 Z581 76),(R Z4655 u48 48),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R (R Z1388 u92 92) u95 95),(R Z5488 u48 48),(R (R Z1388 u92 92) u95 95),(R (R Z1388 u92 92) u95 95)⟩,⟨(R u126 Z2394 126),Z6116,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3471,Z7612,Z3471,Z3471⟩⟩,⟨⟨(R u7 Z723 7),(R Z4997 u36 36),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1734 u36 36),(R (R Z5589 u36 36) u107 107),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2651,(R Z6432 u104 104),Z2651,Z2651⟩,Z4056⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4344 u48 48),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z958,Z5324,Z958,Z958⟩,⟨Z1969,(R Z5723 u107 107),Z1969,Z1969⟩,⟨(R u121 Z2953 121),Z6823,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4520 u107 107),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1206 u8 8),(R Z5425 u93 93),(R Z1206 u8 8),(R Z1206 u8 8)⟩,⟨Z2204,(R Z5844 u48 48),Z2204,Z2204⟩,⟨(R u126 Z3306 126),Z7308,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z620,(R Z4696 u117 117),Z620,Z620⟩,⟨(R Z1547 u93 93),(R Z5511 u93 93),(R Z1547 u93 93),(R Z1547 u93 93)⟩,⟨Z2486,(R (R Z6194 u28 28) u92 92),Z2486,Z2486⟩,⟨Z3546,Z7667,Z3546,Z3546⟩⟩,⟨⟨Z787,(R Z5037 u48 48),Z787,Z787⟩,⟨Z1756,(R Z5619 u107 107),Z1756,Z1756⟩,⟨(R (R Z2690 u20 20) u36 36),Z6512,(R (R Z2690 u20 20) u36 36),(R (R Z2690 u20 20) u36 36)⟩,(R Z4108 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4239 u117 117),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u1 Z828 1),(R Z5215 u48 48),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R Z1815 u107 107),(R (R Z5656 u36 36) u48 48),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u63 Z2827 63),Z6628,(R u63 Z2827 63),(R u63 Z2827 63)⟩⟩,⟨⟨Z267,(R Z4403 u93 93),Z267,Z267⟩,⟨Z1049,(R Z5357 u36 36),Z1049,Z1049⟩,⟨(R u71 Z2019 71),(R Z5769 u48 48),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u63 (R u57 Z3029 57) 63),Z6934,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨Z472,Z4577,Z472,Z472⟩,⟨Z1256,(R (R Z5447 u36 36) u48 48),Z1256,Z1256⟩,⟨Z2306,(R (R Z5990 u28 28) u92 92),Z2306,Z2306⟩,⟨Z3376,(R (R Z7413 u28 28) u92 92),Z3376,Z3376⟩⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),Z4939,(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨(R (R Z1655 u92 92) u95 95),(R (R Z5538 u93 93) u117 117),(R (R Z1655 u92 92) u95 95),(R (R Z1655 u92 92) u95 95)⟩,⟨(R u121 Z2548 121),Z6292,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3668,(R (R Z7756 u28 28) u92 92),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4288 u48 48),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z884,(R Z5253 u36 36),Z884,Z884⟩,⟨Z1877,(R (R (R Z5676 u36 36) u107 107) u117 117),Z1877,Z1877⟩,⟨(R (R Z2876 u87 87) u127 127),(R Z6688 u104 104),(R (R Z2876 u87 87) u127 127),(R (R Z2876 u87 87) u127 127)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4442 u48 48),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1108,(R (R Z5383 u48 48) u107 107),Z1108,Z1108⟩,⟨(R u57 Z2095 57),(R (R Z5797 u48 48) u107 107),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R Z3119 u92 92) u116 116),(R (R (R Z6999 u28 28) u92 92) u116 116),(R (R Z3119 u92 92) u116 116),(R (R Z3119 u92 92) u116 116)⟩⟩,⟨⟨(R Z518 u12 12),(R Z4624 u48 48),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R Z1337 u92 92),(R Z5469 u117 117),(R Z1337 u92 92),(R Z1337 u92 92)⟩,⟨Z2345,Z6060,Z2345,Z2345⟩,⟨Z3425,Z7577,Z3425,Z3425⟩⟩,⟨⟨Z702,(R Z4971 u93 93),Z702,Z702⟩,⟨(R u65 Z1701 65),(R (R (R Z5568 u48 48) u93 93) u117 117),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2612 u116 116),Z6380,(R Z2612 u116 116),(R Z2612 u116 116)⟩,Z3793⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4320,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z909,(R Z5292 u48 48),Z909,Z909⟩,⟨(R Z1923 u117 117),(R Z5696 u36 36),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R (R Z2930 u104 104) u116 116),(R (R Z6769 u28 28) u92 92),(R (R Z2930 u104 104) u116 116),(R (R Z2930 u104 104) u116 116)⟩⟩,⟨⟨(R Z386 u104 104),(R (R Z4485 u36 36) u48 48),(R Z386 u104 104),(R Z386 u104 104)⟩,⟨(R u7 Z1141 7),Z5409,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2171,Z5823,Z2171,Z2171⟩,⟨(R u126 Z3208 126),Z7148,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u76 Z590 76),(R Z4664 u48 48),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R (R Z1392 u92 92) u95 95),(R Z5492 u48 48),(R (R Z1392 u92 92) u95 95),(R (R Z1392 u92 92) u95 95)⟩,⟨(R u63 Z2418 63),(R (R Z6132 u28 28) u92 92),(R u63 Z2418 63),(R u63 Z2418 63)⟩,⟨Z3489,(R Z7626 u104 104),Z3489,Z3489⟩⟩,⟨⟨(R u71 Z740 71),Z5010,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1740,(R (R Z5594 u36 36) u117 117),Z1740,Z1740⟩,⟨Z2659,Z6448,Z2659,Z2659⟩,Z4072⟩⟩,⟨⟨⟨(R (R (R Z164 u8 8) u20 20) u36 36),Z4352,(R (R (R Z164 u8 8) u20 20) u36 36),(R (R (R Z164 u8 8) u20 20) u36 36)⟩,⟨(R u84 Z1002 84),(R Z5330 u93 93),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R Z1974 u104 104),(R Z5736 u48 48),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u121 Z2957 121),(R (R Z6844 u28 28) u92 92),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u65 Z430 65),Z4536,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u84 Z1221 84),(R Z5429 u93 93),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2242,(R Z5853 u117 117),Z2242,Z2242⟩,⟨Z3319,Z7331,Z3319,Z3319⟩⟩,⟨⟨Z626,Z4703,Z626,Z626⟩,⟨(R u31 Z1558 31),(R Z5515 u93 93),(R u31 Z1558 31),(R u31 Z1558 31)⟩,⟨Z2499,(R Z6216 u104 104),Z2499,Z2499⟩,⟨Z3609,Z7677,Z3609,Z3609⟩⟩,⟨⟨Z794,Z5044,Z794,Z794⟩,⟨Z1760,Z5627,Z1760,Z1760⟩,⟨Z2732,Z6532,Z2732,Z2732⟩,Z4196⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4210,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z800,(R Z5052 u117 117),Z800,Z800⟩,⟨Z1765,(R Z5636 u48 48),Z1765,Z1765⟩,⟨(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R (R Z6550 u28 28) u92 92) u104 104),(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R (R Z2743 u54 54) u61 61) u181 181)⟩⟩,⟨⟨Z194,(R Z4372 u93 93),Z194,Z194⟩,⟨(R (R (R u84 Z1020 84) u92 92) u116 116),Z5342,(R (R (R u84 Z1020 84) u92 92) u116 116),(R (R (R u84 Z1020 84) u92 92) u116 116)⟩,⟨(R u7 Z1984 7),Z5744,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2963 121),Z6871,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z447,Z4548,Z447,Z447⟩,⟨(R u84 Z1227 84),Z5435,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2279,Z5866,Z2279,Z2279⟩,⟨Z3326,Z7340,Z3326,Z3326⟩⟩,⟨⟨Z647,(R Z4716 u117 117),Z647,Z647⟩,⟨(R u31 Z1564 31),(R (R Z5522 u36 36) u93 93),(R u31 Z1564 31),(R u31 Z1564 31)⟩,⟨(R Z2505 u104 104),Z6240,(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨Z3637,(R (R Z7693 u28 28) u92 92),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z4253,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z847 65),(R Z5227 u93 93),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1853,(R Z5664 u36 36),Z1853,Z1853⟩,⟨(R u63 Z2833 63),(R Z6648 u116 116),(R u63 Z2833 63),(R u63 Z2833 63)⟩⟩,⟨⟨Z290,(R Z4413 u93 93),Z290,Z290⟩,⟨Z1076,Z5363,Z1076,Z1076⟩,⟨Z2033,Z5776,Z2033,Z2033⟩,⟨(R u121 Z3046 121),(R (R Z6961 u28 28) u92 92),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u76 Z479 76),(R (R Z4594 u48 48) u107 107),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u121 Z1277 121),(R Z5452 u36 36),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),Z6018,(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,⟨Z3385,(R (R Z7491 u28 28) u92 92),Z3385,Z3385⟩⟩,⟨⟨Z681,Z4955,Z681,Z681⟩,⟨(R u1 Z1663 1),(R (R (R Z5552 u48 48) u93 93) u107 107),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2576,(R (R Z6312 u28 28) u92 92),Z2576,Z2576⟩,⟨Z3696,(R (R (R Z7764 u28 28) u92 92) u116 116),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4298 u117 117),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z894 84),Z5262,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1894,(R Z5682 u36 36),Z1894,Z1894⟩,⟨Z2888,(R Z6710 u116 116),Z2888,Z2888⟩⟩,⟨⟨(R u71 Z326 71),Z4452,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1121,(R Z5388 u107 107),Z1121,Z1121⟩,⟨(R u121 Z2126 121),(R Z5805 u107 107),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 Z3197 126),(R (R Z7058 u28 28) u92 92),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z531,(R Z4636 u117 117),Z531,Z531⟩,⟨(R u31 Z1352 31),(R Z5475 u107 107),(R u31 Z1352 31),(R u31 Z1352 31)⟩,⟨(R u126 Z2382 126),(R Z6084 u104 104),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3443,(R (R Z7590 u28 28) u92 92),Z3443,Z3443⟩⟩,⟨⟨(R u7 Z710 7),(R Z4984 u48 48),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1717,(R (R Z5577 u93 93) u117 117),Z1717,Z1717⟩,⟨Z2626,Z6404,Z2626,Z2626⟩,Z3823⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4328,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z940 u20 20),Z5310,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1937,(R (R Z5703 u36 36) u117 117),Z1937,Z1937⟩,⟨(R u57 Z2946 57),(R (R Z6808 u28 28) u92 92),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4496 u36 36),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u31 (R u7 Z1149 7) 31),(R Z5418 u93 93),(R u31 (R u7 Z1149 7) 31),(R u31 (R u7 Z1149 7) 31)⟩,⟨Z2186,(R Z5833 u117 117),Z2186,Z2186⟩,⟨(R u63 (R u31 Z3231 31) 63),(R (R Z7253 u28 28) u92 92),(R u63 (R u31 Z3231 31) 63),(R u63 (R u31 Z3231 31) 63)⟩⟩,⟨⟨(R (R u76 Z597 76) u92 92),(R Z4680 u117 117),(R (R u76 Z597 76) u92 92),(R (R u76 Z597 76) u92 92)⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),(R Z5499 u117 117),(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨(R Z2449 u107 107),Z6168,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3503,Z7642,Z3503,Z3503⟩⟩,⟨⟨Z758,(R (R Z5022 u48 48) u107 107),Z758,Z758⟩,⟨Z1749,(R Z5610 u48 48),Z1749,Z1749⟩,⟨(R Z2664 u116 116),(R Z6476 u104 104),(R Z2664 u116 116),(R Z2664 u116 116)⟩,Z4092⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4220 u107 107),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z804,(R Z5196 u36 36),Z804,Z804⟩,⟨Z1791,(R Z5643 u117 117),Z1791,Z1791⟩,⟨(R u126 Z2813 126),(R (R (R Z6562 u28 28) u92 92) u116 116),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4380 u93 93),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1027,Z5346,Z1027,Z1027⟩,⟨(R u7 Z1992 7),(R (R Z5754 u48 48) u107 107),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6895,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z459,(R Z4563 u48 48),Z459,Z459⟩,⟨(R u57 Z1239 57),(R Z5439 u117 117),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u76 Z2284 76),Z5964,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3353,(R (R Z7359 u28 28) u92 92),Z3353,Z3353⟩⟩,⟨⟨Z652,Z4922,Z652,Z652⟩,⟨(R u63 (R u31 Z1571 31) 63),(R (R Z5526 u36 36) u93 93),(R u63 (R u31 Z1571 31) 63),(R u63 (R u31 Z1571 31) 63)⟩,⟨(R u57 Z2512 57),(R (R Z6256 u28 28) u92 92),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3645,(R (R Z7745 u28 28) u92 92),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4266 u36 36),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u65 Z856 65),Z5237,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R Z1867 u104 104) u116 116),(R (R Z5668 u36 36) u117 117),(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨(R u63 Z2839 63),Z6662,(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨Z296,(R Z4422 u36 36),Z296,Z296⟩,⟨Z1088,Z5371,Z1088,Z1088⟩,⟨(R (R Z2054 u8 8) u48 48),Z5781,(R (R Z2054 u8 8) u48 48),(R (R Z2054 u8 8) u48 48)⟩,⟨Z3071,Z6975,Z3071,Z3071⟩⟩,⟨⟨Z483,(R Z4603 u107 107),Z483,Z483⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z5458,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2323,Z6032,Z2323,Z2323⟩,⟨Z3412,Z7511,Z3412,Z3412⟩⟩,⟨⟨Z689,Z4960,Z689,Z689⟩,⟨(R Z1680 u161 161),(R (R Z5559 u48 48) u93 93),(R Z1680 u161 161),(R Z1680 u161 161)⟩,⟨(R (R (R Z2586 u54 54) u58 58) u178 178),Z6340,(R (R (R Z2586 u54 54) u58 58) u178 178),(R (R (R Z2586 u54 54) u58 58) u178 178)⟩,⟨Z3729,(R (R (R Z7768 u28 28) u92 92) u116 116),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4303,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z901 84),(R Z5270 u48 48),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1899,(R (R Z5688 u36 36) u48 48),Z1899,Z1899⟩,⟨(R (R (R Z2902 u54 54) u64 64) u184 184),Z6719,(R (R (R Z2902 u54 54) u64 64) u184 184),(R (R (R Z2902 u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R (R u71 Z333 71) u87 87),Z4460,(R (R u71 Z333 71) u87 87),(R (R u71 Z333 71) u87 87)⟩,⟨Z1126,(R (R Z5399 u48 48) u117 117),Z1126,Z1126⟩,⟨Z2140,(R (R Z5812 u107 107) u117 117),Z2140,Z2140⟩,⟨(R u126 Z3201 126),(R (R Z7072 u28 28) u92 92),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u76 Z576 76),(R Z4651 u48 48),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R (R Z1365 u28 28) u155 155),Z5482,(R (R Z1365 u28 28) u155 155),(R (R Z1365 u28 28) u155 155)⟩,⟨(R u126 Z2390 126),Z6104,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3449,(R (R Z7594 u28 28) u92 92),Z3449,Z3449⟩⟩,⟨⟨(R u31 (R u7 Z719 7) 31),(R (R Z4993 u36 36) u107 107),(R u31 (R u7 Z719 7) 31),(R u31 (R u7 Z719 7) 31)⟩,⟨Z1730,(R (R Z5582 u93 93) u117 117),Z1730,Z1730⟩,⟨(R Z2634 u179 179),Z6420,(R Z2634 u179 179),(R Z2634 u179 179)⟩,Z3898⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4336 u107 107),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z945 84),(R Z5318 u107 107),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1955,Z5714,Z1955,Z1955⟩,⟨(R u121 Z2950 121),(R (R Z6819 u28 28) u92 92),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4506 u36 36),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1197,(R (R Z5422 u93 93) u107 107),Z1197,Z1197⟩,⟨Z2194,(R Z5840 u48 48),Z2194,Z2194⟩,⟨(R u126 Z3303 126),Z7295,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z609,Z4687,Z609,Z609⟩,⟨(R u126 Z1544 126),(R Z5504 u117 117),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R (R Z2453 u107 107) u127 127),Z6184,(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,⟨Z3521,(R (R (R Z7650 u28 28) u92 92) u116 116),Z3521,Z3521⟩⟩,⟨⟨(R (R (R Z783 u8 8) u12 12) u48 48),(R Z5029 u48 48),(R (R (R Z783 u8 8) u12 12) u48 48),(R (R (R Z783 u8 8) u12 12) u48 48)⟩,⟨Z1753,Z5614,Z1753,Z1753⟩,⟨Z2671,(R (R Z6494 u28 28) u92 92),Z2671,Z2671⟩,Z4103⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4231,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u1 Z817 1),(R Z5210 u36 36),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1803,(R Z5648 u117 117),Z1803,Z1803⟩,⟨(R Z2821 u117 117),Z6604,(R Z2821 u117 117),(R Z2821 u117 117)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4392 u93 93),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1044,(R Z5353 u36 36),Z1044,Z1044⟩,⟨(R u7 Z1997 7),Z5765,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z3020 57),(R (R Z6922 u28 28) u92 92),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u76 Z467 76),Z4572,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u57 Z1248 57),(R Z5444 u36 36),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u76 Z2288 76),Z5980,(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨Z3372,(R Z7393 u116 116),Z3372,Z3372⟩⟩,⟨⟨Z663,Z4935,Z663,Z663⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R Z5530 u36 36) u93 93),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u121 Z2541 121),(R Z6276 u104 104),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3661,(R (R (R Z7752 u28 28) u92 92) u116 116),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4280 u107 107),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z873,(R Z5248 u36 36),Z873,Z873⟩,⟨Z1871,(R (R (R Z5673 u36 36) u48 48) u107 107),Z1871,Z1871⟩,⟨(R (R (R Z2873 u87 87) u117 117) u127 127),(R Z6680 u104 104),(R (R (R Z2873 u87 87) u117 117) u127 127),(R (R (R Z2873 u87 87) u117 117) u127 127)⟩⟩,⟨⟨(R u7 Z310 7),Z4432,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),(R Z5378 u117 117),(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨(R u57 Z2086 57),(R Z5793 u107 107),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R (R Z6995 u28 28) u92 92),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z493,(R Z4614 u107 107),Z493,Z493⟩,⟨Z1322,(R Z5466 u48 48),Z1322,Z1322⟩,⟨Z2339,Z6048,Z2339,Z2339⟩,⟨Z3420,Z7565,Z3420,Z3420⟩⟩,⟨⟨Z699,Z4964,Z699,Z699⟩,⟨(R u65 Z1695 65),(R Z5564 u93 93),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2608 u116 116),Z6360,(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3753,Z7831,Z3753,Z3753⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4308,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z905 84),Z5275,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R Z1920 u117 117),(R Z5693 u36 36),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R (R Z2927 u104 104) u116 116),Z6758,(R (R Z2927 u104 104) u116 116),(R (R Z2927 u104 104) u116 116)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4475 u36 36),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u7 Z1135 7),(R Z5404 u117 117),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R Z5819 u48 48) u117 117),(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,⟨(R u126 Z3205 126),Z7107,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u76 Z583 76),(R Z4656 u48 48),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R (R Z1389 u92 92) u95 95),(R Z5489 u48 48),(R (R Z1389 u92 92) u95 95),(R (R Z1389 u92 92) u95 95)⟩,⟨Z2401,Z6120,Z2401,Z2401⟩,⟨Z3472,(R Z7613 u104 104),Z3472,Z3472⟩⟩,⟨⟨(R u31 (R u7 Z725 7) 31),(R (R Z4998 u36 36) u117 117),(R u31 (R u7 Z725 7) 31),(R u31 (R u7 Z725 7) 31)⟩,⟨(R Z1735 u36 36),(R (R Z5591 u36 36) u48 48),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2655,Z6436,Z2655,Z2655⟩,Z4060⟩⟩,⟨⟨⟨Z141,Z4345,Z141,Z141⟩,⟨(R Z969 u87 87),Z5325,(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R Z1971 u104 104),(R Z5725 u48 48),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u121 Z2954 121),Z6826,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u65 Z424 65),Z4524,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1207 u8 8) u20 20),(R Z5426 u93 93),(R (R Z1207 u8 8) u20 20),(R (R Z1207 u8 8) u20 20)⟩,⟨Z2207,(R Z5845 u48 48),Z2207,Z2207⟩,⟨(R Z3315 u127 127),Z7314,(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨Z621,Z4699,Z621,Z621⟩,⟨(R u31 Z1554 31),(R (R Z5512 u93 93) u107 107),(R u31 Z1554 31),(R u31 Z1554 31)⟩,⟨Z2487,(R (R Z6196 u28 28) u92 92),Z2487,Z2487⟩,⟨Z3547,(R Z7668 u104 104),Z3547,Z3547⟩⟩,⟨⟨Z788,(R Z5039 u48 48),Z788,Z788⟩,⟨Z1757,(R Z5622 u107 107),Z1757,Z1757⟩,⟨(R (R Z2691 u20 20) u36 36),(R Z6516 u104 104),(R (R Z2691 u20 20) u36 36),(R (R Z2691 u20 20) u36 36)⟩,Z4112⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4240 u117 117),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u1 Z830 1),Z5216,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R Z1816 u107 107),(R Z5657 u36 36),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2828,Z6632,Z2828,Z2828⟩⟩,⟨⟨(R Z268 u8 8),(R Z4404 u93 93),(R Z268 u8 8),(R Z268 u8 8)⟩,⟨(R (R Z1070 u87 87) u93 93),(R Z5358 u36 36),(R (R Z1070 u87 87) u93 93),(R (R Z1070 u87 87) u93 93)⟩,⟨(R u71 Z2021 71),(R (R Z5770 u48 48) u117 117),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u63 (R u57 Z3030 57) 63),(R (R Z6936 u28 28) u92 92),(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨Z473,Z4579,Z473,Z473⟩,⟨(R u121 Z1265 121),(R Z5448 u36 36),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2308,(R (R Z5992 u28 28) u92 92),Z2308,Z2308⟩,⟨Z3378,Z7428,Z3378,Z3378⟩⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),(R Z4945 u48 48),(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨(R Z1656 u95 95),(R Z5540 u93 93),(R Z1656 u95 95),(R Z1656 u95 95)⟩,⟨(R Z2556 u117 117),Z6296,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3689,(R (R (R Z7757 u28 28) u92 92) u116 116),Z3689,Z3689⟩⟩⟩,⟨⟨⟨Z35,Z4291,Z35,Z35⟩,⟨(R Z885 u20 20),(R Z5256 u36 36),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1879,(R (R Z5677 u36 36) u107 107),Z1879,Z1879⟩,⟨(R (R (R Z2877 u87 87) u117 117) u127 127),Z6692,(R (R (R Z2877 u87 87) u117 117) u127 127),(R (R (R Z2877 u87 87) u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4443 u48 48),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1113,(R Z5384 u107 107),Z1113,Z1113⟩,⟨(R u57 Z2100 57),(R (R Z5799 u48 48) u107 107),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R (R Z3121 u92 92) u116 116),(R (R Z7000 u28 28) u92 92),(R (R Z3121 u92 92) u116 116),(R (R Z3121 u92 92) u116 116)⟩⟩,⟨⟨Z519,Z4628,Z519,Z519⟩,⟨(R Z1338 u92 92),Z5470,(R Z1338 u92 92),(R Z1338 u92 92)⟩,⟨Z2346,(R (R Z6064 u28 28) u92 92),Z2346,Z2346⟩,⟨Z3427,(R (R Z7578 u28 28) u92 92),Z3427,Z3427⟩⟩,⟨⟨Z703,(R (R Z4972 u48 48) u93 93),Z703,Z703⟩,⟨(R u65 Z1703 65),(R (R Z5570 u48 48) u93 93),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2613,(R Z6384 u104 104),Z2613,Z2613⟩,Z3794⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4321 u36 36),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z910,(R Z5296 u48 48),Z910,Z910⟩,⟨Z1924,(R (R Z5698 u36 36) u117 117),Z1924,Z1924⟩,⟨(R u57 Z2939 57),Z6771,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z387,(R (R Z4486 u36 36) u48 48),Z387,Z387⟩,⟨(R u31 (R u7 Z1143 7) 31),Z5410,(R u31 (R u7 Z1143 7) 31),(R u31 (R u7 Z1143 7) 31)⟩,⟨Z2177,Z5826,Z2177,Z2177⟩,⟨(R u126 Z3209 126),Z7176,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R (R u76 Z593 76) u92 92),(R Z4666 u48 48),(R (R u76 Z593 76) u92 92),(R (R u76 Z593 76) u92 92)⟩,⟨(R Z1393 u95 95),Z5494,(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R Z2423 u48 48),Z6144,(R Z2423 u48 48),(R Z2423 u48 48)⟩,⟨Z3491,Z7631,Z3491,Z3491⟩⟩,⟨⟨(R u71 Z742 71),(R Z5014 u48 48),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1741,(R Z5595 u36 36),Z1741,Z1741⟩,⟨(R Z2660 u116 116),Z6452,(R Z2660 u116 116),(R Z2660 u116 116)⟩,(R Z4076 u36 36)⟩⟩,⟨⟨⟨(R (R (R (R Z166 u8 8) u12 12) u20 20) u36 36),(R Z4356 u117 117),(R (R (R (R Z166 u8 8) u12 12) u20 20) u36 36),(R (R (R (R Z166 u8 8) u12 12) u20 20) u36 36)⟩,⟨(R u84 Z1008 84),(R (R Z5333 u48 48) u93 93),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1975,Z5738,Z1975,Z1975⟩,⟨(R u121 Z2958 121),(R (R (R Z6846 u28 28) u92 92) u116 116),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4539 u117 117),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1223,(R Z5431 u36 36),Z1223,Z1223⟩,⟨Z2245,Z5855,Z2245,Z2245⟩,⟨Z3321,Z7332,Z3321,Z3321⟩⟩,⟨⟨Z629,Z4704,Z629,Z629⟩,⟨(R u31 Z1559 31),(R Z5516 u93 93),(R u31 Z1559 31),(R u31 Z1559 31)⟩,⟨(R Z2501 u104 104),Z6224,(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨Z3613,(R Z7681 u104 104),Z3613,Z3613⟩⟩,⟨⟨(R u76 Z795 76),Z5045,(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1761,Z5629,Z1761,Z1761⟩,⟨Z2735,(R (R Z6540 u28 28) u92 92),Z2735,Z2735⟩,(R Z4200 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4212,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u76 Z801 76),Z5054,(R u76 Z801 76),(R u76 Z801 76)⟩,⟨(R Z1787 u36 36),Z5638,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z6552 u28 28) u92 92) u104 104),(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z2744 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4374 u36 36) u93 93),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R (R u84 Z1021 84) u92 92) u116 116),(R Z5343 u107 107),(R (R (R u84 Z1021 84) u92 92) u116 116),(R (R (R u84 Z1021 84) u92 92) u116 116)⟩,⟨(R u7 Z1986 7),Z5745,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2964 121),Z6882,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z450,Z4560,Z450,Z450⟩,⟨Z1228,(R Z5436 u48 48),Z1228,Z1228⟩,⟨Z2280,(R Z5869 u117 117),Z2280,Z2280⟩,⟨Z3328,Z7342,Z3328,Z3328⟩⟩,⟨⟨(R Z649 u93 93),Z4722,(R Z649 u93 93),(R Z649 u93 93)⟩,⟨(R u63 (R u31 Z1566 31) 63),(R (R (R Z5523 u36 36) u93 93) u107 107),(R u63 (R u31 Z1566 31) 63),(R u63 (R u31 Z1566 31) 63)⟩,⟨(R Z2506 u104 104),Z6244,(R Z2506 u104 104),(R Z2506 u104 104)⟩,⟨Z3641,(R (R Z7696 u28 28) u92 92),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z4255,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u65 Z849 65),(R Z5233 u93 93),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1859,(R (R Z5665 u36 36) u48 48),Z1859,Z1859⟩,⟨(R u63 Z2834 63),Z6650,(R u63 Z2834 63),(R u63 Z2834 63)⟩⟩,⟨⟨Z293,(R Z4414 u93 93),Z293,Z293⟩,⟨Z1077,(R Z5364 u107 107),Z1077,Z1077⟩,⟨(R (R Z2051 u36 36) u48 48),Z5777,(R (R Z2051 u36 36) u48 48),(R (R Z2051 u36 36) u48 48)⟩,⟨(R u121 Z3048 121),Z6964,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u76 Z480 76),(R (R Z4595 u48 48) u107 107),(R u76 Z480 76),(R u76 Z480 76)⟩,⟨(R Z1282 u93 93),Z5454,(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R (R (R Z2319 u46 46) u61 61) u173 173),Z6020,(R (R (R Z2319 u46 46) u61 61) u173 173),(R (R (R Z2319 u46 46) u61 61) u173 173)⟩,⟨Z3386,(R (R Z7502 u28 28) u92 92),Z3386,Z3386⟩⟩,⟨⟨Z683,Z4956,Z683,Z683⟩,⟨(R u1 Z1666 1),(R (R Z5553 u93 93) u107 107),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R (R Z2581 u54 54) u58 58) u178 178),Z6324,(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R (R Z2581 u54 54) u58 58) u178 178)⟩,⟨Z3725,(R (R Z7765 u28 28) u92 92),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4299 u117 117),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z895,Z5263,Z895,Z895⟩,⟨Z1895,(R Z5684 u36 36),Z1895,Z1895⟩,⟨Z2897,(R Z6712 u116 116),Z2897,Z2897⟩⟩,⟨⟨(R u71 Z327 71),(R Z4453 u117 117),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1123,Z5395,Z1123,Z1123⟩,⟨(R u121 Z2128 121),(R Z5808 u107 107),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 Z3198 126),Z7062,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R Z545 u107 107),Z4640,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R u31 Z1353 31),(R Z5476 u107 107),(R u31 Z1353 31),(R u31 Z1353 31)⟩,⟨(R u126 Z2384 126),Z6092,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3445,(R (R Z7591 u28 28) u92 92),Z3445,Z3445⟩⟩,⟨⟨(R u31 (R u7 Z713 7) 31),Z4985,(R u31 (R u7 Z713 7) 31),(R u31 (R u7 Z713 7) 31)⟩,⟨Z1718,(R Z5578 u93 93),Z1718,Z1718⟩,⟨Z2630,Z6408,Z2630,Z2630⟩,Z3854⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4329,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z941 u20 20),(R Z5315 u36 36),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R (R (R Z1945 u46 46) u54 54) u166 166),(R Z5705 u36 36),(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R (R Z1945 u46 46) u54 54) u166 166)⟩,⟨(R u57 Z2947 57),Z6811,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4499 u36 36) u117 117),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1182,(R (R Z5419 u36 36) u93 93),Z1182,Z1182⟩,⟨Z2187,Z5835,Z2187,Z2187⟩,⟨(R (R (R u63 (R Z3232 u61 61) 63) u64 64) u191 191),(R (R Z7254 u28 28) u92 92),(R (R (R u63 (R Z3232 u61 61) 63) u64 64) u191 191),(R (R (R u63 (R Z3232 u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨(R (R u76 Z598 76) u92 92),Z4683,(R (R u76 Z598 76) u92 92),(R (R u76 Z598 76) u92 92)⟩,⟨(R u126 Z1539 126),Z5500,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R (R Z2450 u107 107) u127 127),Z6172,(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,⟨Z3505,(R (R Z7645 u28 28) u92 92),Z3505,Z3505⟩⟩,⟨⟨(R (R Z779 u8 8) u12 12),(R Z5024 u107 107),(R (R Z779 u8 8) u12 12),(R (R Z779 u8 8) u12 12)⟩,⟨Z1750,Z5611,Z1750,Z1750⟩,⟨Z2665,Z6484,Z2665,Z2665⟩,(R Z4095 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4223,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z808,(R Z5201 u48 48),Z808,Z808⟩,⟨Z1792,Z5644,Z1792,Z1792⟩,⟨(R u126 Z2815 126),(R (R (R Z6564 u28 28) u92 92) u116 116),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4384 u93 93),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1028,(R Z5348 u117 117),Z1028,Z1028⟩,⟨(R u7 Z1993 7),(R Z5758 u107 107),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6900,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z460,(R Z4564 u48 48),Z460,Z460⟩,⟨(R u57 Z1242 57),Z5440,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2285,Z5968,Z2285,Z2285⟩,⟨Z3355,(R (R Z7361 u28 28) u92 92),Z3355,Z3355⟩⟩,⟨⟨Z653,Z4924,Z653,Z653⟩,⟨(R u31 Z1574 31),(R (R Z5527 u36 36) u93 93),(R u31 Z1574 31),(R u31 Z1574 31)⟩,⟨(R u57 Z2516 57),Z6264,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3647,(R (R (R Z7746 u28 28) u92 92) u116 116),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4268 u36 36),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z859,(R Z5240 u48 48),Z859,Z859⟩,⟨(R Z1868 u116 116),(R Z5669 u36 36),(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R u63 Z2842 63),Z6664,(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨Z297,(R Z4423 u36 36),Z297,Z297⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),(R Z5375 u48 48),(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨(R (R (R Z2055 u8 8) u36 36) u48 48),(R Z5783 u117 117),(R (R (R Z2055 u8 8) u36 36) u48 48),(R (R (R Z2055 u8 8) u36 36) u48 48)⟩,⟨Z3079,Z6976,Z3079,Z3079⟩⟩,⟨⟨Z485,(R (R Z4608 u107 107) u117 117),Z485,Z485⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z5459,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2332,Z6036,Z2332,Z2332⟩,⟨Z3413,(R (R Z7527 u28 28) u92 92),Z3413,Z3413⟩⟩,⟨⟨Z691,Z4961,Z691,Z691⟩,⟨(R u65 Z1689 65),(R Z5561 u93 93),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2596,Z6348,Z2596,Z2596⟩,⟨Z3732,(R Z7817 u116 116),Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4304,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z902 84),Z5271,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1902,(R (R (R Z5689 u36 36) u48 48) u117 117),Z1902,Z1902⟩,⟨Z2913,(R (R Z6721 u28 28) u92 92),Z2913,Z2913⟩⟩,⟨⟨(R u71 Z361 71),Z4464,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1127,(R Z5400 u48 48),Z1127,Z1127⟩,⟨Z2151,(R Z5814 u107 107),Z2151,Z2151⟩,⟨(R u126 Z3202 126),Z7076,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u76 Z577 76),(R Z4652 u48 48),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨Z1381,Z5483,Z1381,Z1381⟩,⟨(R u126 Z2391 126),Z6108,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3469,(R (R (R Z7595 u28 28) u92 92) u116 116),Z3469,Z3469⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4995 u36 36) u48 48),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1731,(R Z5584 u93 93),Z1731,Z1731⟩,⟨(R Z2635 u179 179),Z6424,(R Z2635 u179 179),(R Z2635 u179 179)⟩,Z3906⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4340,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z947 84),(R Z5320 u48 48),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1957,Z5715,Z1957,Z1957⟩,⟨(R u121 Z2951 121),Z6821,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4508 u36 36),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1203 u8 8) u20 20),(R Z5423 u93 93),(R (R Z1203 u8 8) u20 20),(R (R Z1203 u8 8) u20 20)⟩,⟨Z2196,(R Z5841 u48 48),Z2196,Z2196⟩,⟨(R u126 Z3304 126),(R (R Z7297 u28 28) u92 92),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨Z615,Z4688,Z615,Z615⟩,⟨(R u126 Z1545 126),Z5506,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2481,Z6188,Z2481,Z2481⟩,⟨Z3524,(R (R Z7651 u28 28) u92 92),Z3524,Z3524⟩⟩,⟨⟨(R (R (R Z784 u8 8) u12 12) u48 48),Z5034,(R (R (R Z784 u8 8) u12 12) u48 48),(R (R (R Z784 u8 8) u12 12) u48 48)⟩,⟨Z1754,Z5615,Z1754,Z1754⟩,⟨Z2677,(R (R Z6496 u28 28) u92 92),Z2677,Z2677⟩,Z4104⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4232,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u1 Z823 1),Z5211,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1813 u107 107),Z5650,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2825,(R Z6612 u104 104),Z2825,Z2825⟩⟩,⟨⟨Z247,(R (R Z4396 u48 48) u93 93),Z247,Z247⟩,⟨Z1046,(R (R Z5354 u36 36) u107 107),Z1046,Z1046⟩,⟨(R u71 Z2016 71),Z5766,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z3021 57),Z6926,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u76 Z469 76),(R Z4575 u117 117),(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R u57 Z1253 57),(R (R Z5445 u36 36) u107 107),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R Z2289 u107 107),Z5984,(R Z2289 u107 107),(R Z2289 u107 107)⟩,⟨Z3373,Z7396,Z3373,Z3373⟩⟩,⟨⟨(R (R Z673 u30 30) u142 142),Z4937,(R (R Z673 u30 30) u142 142),(R (R Z673 u30 30) u142 142)⟩,⟨(R (R Z1653 u92 92) u95 95),(R Z5534 u93 93),(R (R Z1653 u92 92) u95 95),(R (R Z1653 u92 92) u95 95)⟩,⟨(R u121 Z2542 121),Z6284,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3663,(R (R Z7753 u28 28) u92 92),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4284,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z881,(R (R Z5249 u36 36) u107 107),Z881,Z881⟩,⟨Z1874,(R (R Z5674 u36 36) u107 107),Z1874,Z1874⟩,⟨(R (R Z2874 u87 87) u117 117),(R (R Z6684 u104 104) u116 116),(R (R Z2874 u87 87) u117 117),(R (R Z2874 u87 87) u117 117)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4436 u107 107),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1103,Z5379,Z1103,Z1103⟩,⟨(R u57 Z2089 57),(R Z5794 u107 107),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),(R (R Z6997 u28 28) u92 92),(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R Z514 u12 12),(R Z4616 u107 107),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1331,Z5467,Z1331,Z1331⟩,⟨Z2342,Z6052,Z2342,Z2342⟩,⟨Z3422,(R (R Z7568 u28 28) u92 92),Z3422,Z3422⟩⟩,⟨⟨Z700,(R Z4966 u93 93),Z700,Z700⟩,⟨(R u65 Z1698 65),(R (R Z5566 u48 48) u93 93),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2610 u116 116),(R (R Z6364 u28 28) u92 92),(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3756,Z7850,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4316 u93 93),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z906 84),(R (R Z5278 u48 48) u107 107),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R Z1921 u117 117),(R (R Z5694 u36 36) u117 117),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R Z2928 u104 104),Z6761,(R Z2928 u104 104),(R Z2928 u104 104)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4476 u36 36),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u31 (R u7 Z1137 7) 31),Z5405,(R u31 (R u7 Z1137 7) 31),(R u31 (R u7 Z1137 7) 31)⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),(R Z5820 u48 48),(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,⟨(R u126 Z3206 126),Z7122,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u76 Z585 76),(R (R Z4659 u48 48) u117 117),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R (R Z1390 u92 92) u95 95),(R (R Z5490 u48 48) u117 117),(R (R Z1390 u92 92) u95 95),(R (R Z1390 u92 92) u95 95)⟩,⟨(R u63 Z2413 63),Z6124,(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3475,Z7617,Z3475,Z3475⟩⟩,⟨⟨(R u71 Z733 71),(R Z4999 u36 36),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1736 u36 36),(R Z5592 u36 36),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2656,Z6440,Z2656,Z2656⟩,Z4064⟩⟩,⟨⟨⟨(R (R (R Z162 u8 8) u12 12) u20 20),Z4347,(R (R (R Z162 u8 8) u12 12) u20 20),(R (R (R Z162 u8 8) u12 12) u20 20)⟩,⟨(R u84 Z997 84),(R Z5327 u93 93),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R Z1972 u104 104),Z5730,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u121 Z2955 121),Z6828,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4528 u48 48),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u84 Z1219 84),(R (R Z5427 u93 93) u117 117),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R Z2210 u171 171),(R (R Z5848 u48 48) u117 117),(R Z2210 u171 171),(R Z2210 u171 171)⟩,⟨Z3317,(R (R Z7322 u28 28) u92 92),Z3317,Z3317⟩⟩,⟨⟨Z623,Z4700,Z623,Z623⟩,⟨(R u31 Z1555 31),(R Z5513 u93 93),(R u31 Z1555 31),(R u31 Z1555 31)⟩,⟨Z2490,Z6208,Z2490,Z2490⟩,⟨Z3550,Z7672,Z3550,Z3550⟩⟩,⟨⟨(R u76 Z790 76),(R Z5040 u48 48),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1758,(R Z5623 u107 107),Z1758,Z1758⟩,⟨(R (R Z2692 u20 20) u36 36),Z6524,(R (R Z2692 u20 20) u36 36),(R (R Z2692 u20 20) u36 36)⟩,Z4116⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4243,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u65 Z840 65),(R (R Z5223 u36 36) u93 93),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1817 u107 107),(R Z5658 u36 36),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2829,(R Z6636 u104 104),Z2829,Z2829⟩⟩,⟨⟨(R Z269 u8 8),(R (R Z4405 u93 93) u117 117),(R Z269 u8 8),(R Z269 u8 8)⟩,⟨(R (R (R Z1073 u87 87) u93 93) u117 117),(R (R Z5359 u36 36) u117 117),(R (R (R Z1073 u87 87) u93 93) u117 117),(R (R (R Z1073 u87 87) u93 93) u117 117)⟩,⟨(R u71 Z2022 71),(R Z5771 u48 48),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z3032 57),Z6940,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z476,Z4580,Z476,Z476⟩,⟨(R u121 Z1270 121),(R Z5449 u36 36),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2310,Z6004,Z2310,Z2310⟩,⟨Z3380,Z7433,Z3380,Z3380⟩⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),(R Z4952 u93 93),(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨(R (R Z1657 u92 92) u95 95),(R (R Z5544 u48 48) u93 93),(R (R Z1657 u92 92) u95 95),(R (R Z1657 u92 92) u95 95)⟩,⟨Z2560,Z6300,Z2560,Z2560⟩,⟨Z3690,(R (R Z7758 u28 28) u92 92),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4292,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z887 u20 20),Z5258,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1885,(R (R Z5678 u36 36) u107 107),Z1885,Z1885⟩,⟨Z2878,(R Z6704 u116 116),Z2878,Z2878⟩⟩,⟨⟨(R u71 Z320 71),(R Z4444 u48 48),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1114,(R Z5385 u107 107),Z1114,Z1114⟩,⟨(R u121 Z2115 121),(R (R Z5800 u48 48) u107 107),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R Z3123 u92 92) u116 116),Z7021,(R (R Z3123 u92 92) u116 116),(R (R Z3123 u92 92) u116 116)⟩⟩,⟨⟨(R u76 Z520 76),Z4631,(R u76 Z520 76),(R u76 Z520 76)⟩,⟨Z1339,Z5471,Z1339,Z1339⟩,⟨Z2347,Z6072,Z2347,Z2347⟩,⟨Z3428,Z7581,Z3428,Z3428⟩⟩,⟨⟨Z704,(R (R Z4975 u93 93) u117 117),Z704,Z704⟩,⟨(R u65 Z1704 65),(R Z5572 u93 93),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2619,Z6390,Z2619,Z2619⟩,Z3795⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4322 u36 36),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z915,Z5301,Z915,Z915⟩,⟨Z1925,(R Z5699 u36 36),Z1925,Z1925⟩,⟨(R u57 Z2940 57),Z6773,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4488 u36 36) u48 48),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u7 Z1145 7),(R Z5412 u117 117),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2180,(R Z5828 u117 117),Z2180,Z2180⟩,⟨(R u126 Z3210 126),Z7185,(R u126 Z3210 126),(R u126 Z3210 126)⟩⟩,⟨⟨(R u76 Z594 76),(R Z4668 u48 48),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u31 Z1458 31),(R Z5495 u117 117),(R u31 Z1458 31),(R u31 Z1458 31)⟩,⟨Z2429,Z6148,Z2429,Z2429⟩,⟨Z3498,(R (R Z7633 u28 28) u92 92),Z3498,Z3498⟩⟩,⟨⟨(R u71 Z746 71),Z5015,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1743,(R Z5596 u36 36),Z1743,Z1743⟩,⟨(R Z2661 u116 116),(R (R Z6456 u28 28) u92 92),(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z4080⟩⟩,⟨⟨⟨(R u84 (R u76 Z184 76) 84),Z4360,(R u84 (R u76 Z184 76) 84),(R u84 (R u76 Z184 76) 84)⟩,⟨(R (R u84 Z1017 84) u92 92),(R (R Z5336 u93 93) u117 117),(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,⟨(R Z1976 u104 104),Z5740,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u121 Z2960 121),(R (R Z6847 u28 28) u92 92),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z436,(R Z4540 u117 117),Z436,Z436⟩,⟨Z1224,Z5432,Z1224,Z1224⟩,⟨(R (R (R Z2264 u12 12) u36 36) u48 48),(R Z5858 u117 117),(R (R (R Z2264 u12 12) u36 36) u48 48),(R (R (R Z2264 u12 12) u36 36) u48 48)⟩,⟨Z3322,(R (R Z7333 u28 28) u92 92),Z3322,Z3322⟩⟩,⟨⟨Z632,(R Z4711 u117 117),Z632,Z632⟩,⟨(R u63 (R u31 Z1560 31) 63),(R (R Z5517 u93 93) u117 117),(R u63 (R u31 Z1560 31) 63),(R u63 (R u31 Z1560 31) 63)⟩,⟨(R Z2502 u104 104),(R Z6228 u116 116),(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨Z3632,(R Z7683 u116 116),Z3632,Z3632⟩⟩,⟨⟨(R u76 Z796 76),Z5048,(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1762,Z5630,Z1762,Z1762⟩,⟨Z2738,(R (R Z6542 u28 28) u92 92),Z2738,Z2738⟩,Z4204⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38238 ok38238)
