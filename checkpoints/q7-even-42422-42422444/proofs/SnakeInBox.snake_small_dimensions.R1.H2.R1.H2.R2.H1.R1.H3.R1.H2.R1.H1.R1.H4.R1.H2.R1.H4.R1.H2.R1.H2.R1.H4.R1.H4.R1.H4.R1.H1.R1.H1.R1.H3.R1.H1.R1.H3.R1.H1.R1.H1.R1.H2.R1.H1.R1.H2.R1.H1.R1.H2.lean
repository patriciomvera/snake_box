import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s29710 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 131951596797976) (lf 155653) (lf 155653)) (node (lf 1335331) (lf 981890278997311552) (lf 1335331) (lf 1335331)) (node (lf 125908377182341) (lf 138001461477438) (lf 125908377182341) (lf 125908377182341)) (lf 2007251)) (node (node (lf 95118293049477) (lf 8486457122796149047324) (lf 95118293049477) (lf 95118293049477)) (node (lf 58827831877675) (lf 8855473108646722584676) (lf 58827831877675) (lf 58827831877675)) (node (lf 1744981) (lf 855785093397463048) (lf 1744981) (lf 1744981)) (lf 3219847)) (node (node (lf 46732801122309) (lf 123157382692916) (lf 46732801122309) (lf 46732801122309)) (node (lf 11216124835161333661712) (lf 134702523645972) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 15101305045) (lf 855768595756744730) (lf 15101305045) (lf 15101305045)) (lf 3244351)) (node (node (lf 10404369013426501156891) (lf 13691076684) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 1126004372998078618) (lf 16442327072) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 135255904018658) (lf 1071961172301365310) (lf 135255904018658) (lf 135255904018658)) (lf 13690830855))) (node (node (node (lf 1335443) (lf 8412670144302153367576) (lf 1335443) (lf 1335443)) (node (lf 29140078338053) (lf 8412670172889455689804) (lf 29140078338053) (lf 29140078338053)) (node (lf 7181393997) (lf 138001460822078) (lf 7181393997) (lf 7181393997)) (lf 2007221)) (node (node (lf 1695889) (lf 105564659515436) (lf 1695889) (lf 1695889)) (node (lf 26941055131661) (lf 1130493675550572552) (lf 26941055131661) (lf 26941055131661)) (node (lf 16577667223) (lf 7010429357724455305228) (lf 16577667223) (lf 16577667223)) (lf 3195149)) (node (node (lf 6641530511650192507012) (lf 8855355988668131672116) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 3959857203) (lf 134700240994326) (lf 3959857203) (lf 3959857203)) (node (lf 15101321375) (lf 130849266532384) (lf 15101321375) (lf 15101321375)) (lf 3260747)) (node (node (lf 18143888236565) (lf 125359358771296) (lf 18143888236565) (lf 18143888236565)) (node (lf 864796144299262110) (lf 134701180911652) (lf 864796144299262110) (lf 864796144299262110)) (lf 16175177957) (lf 954875280248963148))) (node (node (node (lf 10000343173) (lf 8855473066865280729112) (lf 10000343173) (lf 10000343173)) (node (lf 125906229502117) (lf 8265123246295321624660) (lf 125906229502117) (lf 125906229502117)) (node (lf 129757137707148) (lf 138003608223824) (lf 129757137707148) (lf 129757137707148)) (lf 1121531563521802424)) (node (node (lf 3288604689) (lf 8412580083304722071596) (lf 3288604689) (lf 3288604689)) (node (lf 1062946280693858444) (lf 1130534357481406472) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 15101272277) (lf 855760899712466956) (lf 15101272277) (lf 15101272277)) (lf 3227927)) (node (node (lf 18143619768341) (lf 9150593965840568942644) (lf 18143619768341) (lf 18143619768341)) (node (lf 101716973740197) (lf 1130525562327777302) (lf 101716973740197) (lf 101716973740197)) (node (lf 140752589668568) (lf 101166210678822) (lf 140752589668568) (lf 140752589668568)) (lf 3342697)) (node (node (lf 2214846491) (lf 864793390150582330) (lf 2214846491) (lf 2214846491)) (node (lf 4765294659) (lf 1130522264866586662) (lf 4765294659) (lf 4765294659)) (lf 132507192058063) (lf 7822122132363240767512))) (node (node (node (lf 1122313) (lf 116558702215196) (lf 1122313) (lf 1122313)) (node (lf 11879637129) (lf 1026940568922259546) (lf 11879637129) (lf 11879637129)) (node (lf 62128917192781) (lf 828739306377019400) (lf 62128917192781) (lf 62128917192781)) (lf 7986733119)) (node (node (lf 14161191059) (lf 981879283881033772) (lf 14161191059) (lf 14161191059)) (node (lf 11745452199) (lf 137998105182220) (lf 11745452199) (lf 11745452199)) (node (lf 1794139) (lf 101165002522644) (lf 1794139) (lf 1794139)) (lf 3211559)) (node (node (lf 101715094446217) (lf 12483117114) (lf 101715094446217) (lf 101715094446217)) (node (lf 16711622809) (lf 1130522264061280282) (lf 16711622809) (lf 16711622809)) (node (lf 55531914428452) (lf 8781623053369664536624) (lf 55531914428452) (lf 55531914428452)) (lf 1116976279532273688)) (node (node (lf 999903581552459926) (lf 1080966172667363386) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 11953868503918561476612) (lf 1130534359763107882) (lf 11953868503918561476612) (lf 11953868503918561476612)) (lf 132507192107185) (lf 7527082313574408159256)))) (node (node (node (node (lf 548871) (lf 9150422813661565763608) (lf 548871) (lf 548871)) (node (lf 3422904355) (lf 8486511185782886891584) (lf 3422904355) (lf 3422904355)) (node (lf 1468229558850871302) (lf 16443179088) (lf 1468229558850871302) (lf 1468229558850871302)) (lf 2023635)) (node (node (lf 918820095555379332) (lf 9150593952646429409308) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 10994736881380318609451) (lf 1080990361923174502) (lf 10994736881380318609451) (lf 10994736881380318609451)) (node (lf 46734747664404) (lf 101164197412872) (lf 46734747664404) (lf 46734747664404)) (lf 3285391)) (node (node (lf 99516339626131) (lf 131953475846196) (lf 99516339626131) (lf 99516339626131)) (node (lf 16174686383) (lf 1130511268542185492) (lf 16174686383) (lf 16174686383)) (node (lf 14832803997) (lf 7231979445490303877146) (lf 14832803997) (lf 14832803997)) (lf 3178821)) (node (node (lf 102814874558611) (lf 123159530176596) (lf 102814874558611) (lf 102814874558611)) (node (lf 1564735) (lf 16845176864) (lf 1564735) (lf 1564735)) (node (lf 135255904018598) (lf 118754235842640) (lf 135255904018598) (lf 135255904018598)) (lf 15033491552))) (node (node (node (lf 1089541) (lf 9150539907251877609496) (lf 1089541) (lf 1089541)) (node (lf 12148056227) (lf 9150539935839179931724) (lf 12148056227) (lf 12148056227)) (node (lf 1486237360290627650) (lf 138001863196740) (lf 1486237360290627650) (lf 1486237360290627650)) (lf 974951)) (node (node (lf 1433759) (lf 123156845821996) (lf 1433759) (lf 1433759)) (node (lf 26391299309580) (lf 1130500272620437512) (lf 26391299309580) (lf 26391299309580)) (node (lf 122060287918230) (lf 8191020978444014092300) (lf 122060287918230) (lf 122060287918230)) (lf 3326221)) (node (node (lf 7822230220957683957892) (lf 8412670159695316156468) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12550840499) (lf 1130494776001740822) (lf 12550840499) (lf 12550840499)) (node (lf 1843297) (lf 101166076461092) (lf 1843297) (lf 1843297)) (lf 3244369)) (node (node (lf 17594132414484) (lf 136354475212896) (lf 17594132414484) (lf 17594132414484)) (node (lf 35738356162593) (lf 137999715991588) (lf 35738356162593) (lf 35738356162593)) (lf 15906676909) (lf 1035947770123173978))) (node (node (node (lf 13221601413) (lf 9150666008041444212760) (lf 13221601413) (lf 13221601413)) (node (lf 1324083581831888902) (lf 1008922871877861460) (lf 1324083581831888902) (lf 1324083581831888902)) (node (lf 663631) (lf 138004682096720) (lf 663631) (lf 663631)) (lf 2105595)) (node (node (lf 11879456909) (lf 8265060173910305767468) (lf 11879456909) (lf 11879456909)) (node (lf 4228259887) (lf 1130488178260787212) (lf 4228259887) (lf 4228259887)) (node (lf 1843417) (lf 828744804740546580) (lf 1843417) (lf 1843417)) (lf 3195163)) (node (node (lf 48930482233367) (lf 8855473082258443518004) (lf 48930482233367) (lf 48930482233367)) (node (lf 1098979476296319124) (lf 1130534358420930582) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 7181475939) (lf 855785095679164458) (lf 7181475939) (lf 7181475939)) (lf 3219847)) (node (node (lf 2080595991) (lf 918836585679126586) (lf 2080595991) (lf 2080595991)) (node (lf 811075) (lf 1103512761730449446) (lf 811075) (lf 811075)) (lf 1080995317645164718) (lf 9150287705672744402968))) (node (node (node (lf 1188963496839159814) (lf 10469851164) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 12416491657) (lf 8855473103149164445786) (lf 12416491657) (lf 12416491657)) (node (lf 101553901350691461298487312) (lf 7969660047360073564168) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 7919616062)) (node (node (lf 12013756563) (lf 1026915280154820652) (lf 12013756563) (lf 12013756563)) (node (lf 16040452263) (lf 1103464382010146836) (lf 16040452263) (lf 16040452263)) (node (lf 51683154083866) (lf 101165136347158) (lf 51683154083866) (lf 51683154083866)) (lf 3326247)) (node (node (lf 972861642219094152) (lf 116561118134336) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 34638576115739) (lf 134701180551200) (lf 34638576115739) (lf 34638576115739)) (node (lf 1099004218327990436) (lf 999903583229689918) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 810742499986800684)) (node (node (lf 53330676293663) (lf 8412634137495366893632) (lf 53330676293663) (lf 53330676293663)) (node (lf 14295802051) (lf 1103489672657010736) (lf 14295802051) (lf 14295802051)) (lf 1153054011731837104) (lf 8486313005409049673752)))) (node (node (node (node (lf 9518817198302440767492) (lf 864774698452910104) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 12013838499) (lf 1035933474525855808) (lf 12013838499) (lf 12013838499)) (node (lf 14497120392) (lf 138003608961118) (lf 14497120392) (lf 14497120392)) (lf 2056371)) (node (node (lf 139271) (lf 8855473069064303984668) (lf 139271) (lf 139271)) (node (lf 102816082649251) (lf 1130480481410842632) (lf 102816082649251) (lf 102816082649251)) (node (lf 121510330671253) (lf 5534689831825006821388) (lf 121510330671253) (lf 121510330671253)) (lf 3350935)) (node (node (lf 99516339658901) (lf 8043645206227906461748) (lf 99516339658901) (lf 99516339658901)) (node (lf 132504104607917) (lf 137998642053140) (lf 132504104607917) (lf 132504104607917)) (node (lf 6510338127) (lf 12348686368) (lf 6510338127) (lf 6510338127)) (lf 3162439)) (node (node (lf 120409073901723) (lf 131955623329876) (lf 120409073901723) (lf 120409073901723)) (node (lf 4362592287) (lf 1130496975964553252) (lf 4362592287) (lf 4362592287)) (lf 66528037642343) (lf 15436144742))) (node (node (node (lf 4630585349) (lf 8412724187497681911832) (lf 4630585349) (lf 4630585349)) (node (lf 125906229436579) (lf 9150593979034708475980) (lf 125906229436579) (lf 125906229436579)) (node (lf 5436448781) (lf 16442327110) (lf 5436448781) (lf 5436448781)) (lf 2039929)) (node (node (lf 1187857) (lf 131952938975276) (lf 1187857) (lf 1187857)) (node (lf 97318390292621) (lf 1130507969201946632) (lf 97318390292621) (lf 97318390292621)) (node (lf 135254830104726) (lf 7010456379322219577356) (lf 135254830104726) (lf 135254830104726)) (lf 3260687)) (node (node (lf 10256524826167014998022) (lf 9150539922645040398388) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 12550824083) (lf 134702523662358) (lf 12550824083) (lf 12550824083)) (node (lf 53332622901328) (lf 828755801064947750) (lf 53332622901328) (lf 53332622901328)) (lf 3277145)) (node (node (lf 86322065875085) (lf 136354743648356) (lf 86322065875085) (lf 86322065875085)) (node (lf 106115691389105) (lf 1130500274633703462) (lf 106115691389105) (lf 106115691389105)) (lf 62129856929895) (lf 1035953267681312868))) (node (node (node (lf 1105927) (lf 7084360458003596869660) (lf 1105927) (lf 1105927)) (node (lf 10847144907794593103878) (lf 8855464092651374805076) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 647239) (lf 1130534363252768862) (lf 647239) (lf 647239)) (lf 2105581)) (node (node (lf 1543675923) (lf 8412670155297269645356) (lf 1543675923) (lf 1543675923)) (node (lf 7449468971) (lf 1130496974353940492) (lf 7449468971) (lf 7449468971)) (node (lf 1777817) (lf 101165002129428) (lf 1777817) (lf 1777817)) (lf 3326235)) (node (node (lf 48929945329673) (lf 9150666023434607001652) (lf 48929945329673) (lf 48929945329673)) (node (lf 12953526453) (lf 1130496975293464602) (lf 12953526453) (lf 12953526453)) (node (lf 15369789603) (lf 93465468338218) (lf 15369789603) (lf 15369789603)) (lf 10201653272)) (node (node (lf 6375596055) (lf 8265123232001670463546) (lf 6375596055) (lf 6375596055)) (node (lf 1613893) (lf 1130507971483648042) (lf 1613893) (lf 1613893)) (lf 1974385) (lf 8043555118842196099096))) (node (node (node (lf 1253513) (lf 9150422815860589019164) (lf 1253513) (lf 1253513)) (node (lf 96768164659336) (lf 9150666044325327929434) (lf 96768164659336) (lf 96768164659336)) (node (lf 14698586323) (lf 7969669054559328321544) (lf 14698586323) (lf 14698586323)) (lf 17249018049)) (node (node (lf 46730922074131) (lf 1080958476085968940) (lf 46730922074131) (lf 46730922074131)) (node (lf 62126769446959) (lf 137998641659924) (lf 62126769446959) (lf 62126769446959)) (node (lf 9224371956933029675162) (lf 747680008495218710) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3260715)) (node (node (lf 972878684850651272) (lf 126456722931776) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 34088820293658) (lf 134701985955872) (lf 34088820293658) (lf 34088820293658)) (node (lf 61029942616135) (lf 130854232637510) (lf 61029942616135) (lf 61029942616135)) (lf 12080021511)) (node (node (lf 53330676293661) (lf 8412670166292385923136) (lf 53330676293661) (lf 53330676293661)) (node (lf 125908377182403) (lf 138000521101360) (lf 125908377182403) (lf 125908377182403)) (lf 974931) (lf 105563317338136)))) (node (node (node (node (lf 1597573) (lf 8265060162915189489688) (lf 1597573) (lf 1597573)) (node (lf 15235113123) (lf 1116998268758081600) (lf 15235113123) (lf 15235113123)) (node (lf 14497120392) (lf 138001460543550) (lf 14497120392) (lf 14497120392)) (lf 9224480056518695862450)) (node (node (lf 9961593105864873607174) (lf 98967589650476) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 102266125508770) (lf 1130485978969063432) (lf 102266125508770) (lf 102266125508770)) (node (lf 9003002017000365523092) (lf 6124985642184786214924) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3260681)) (node (node (lf 99516339626117) (lf 7822338320538517733428) (lf 99516339626117) (lf 99516339626117)) (node (lf 16174686353) (lf 137998642249748) (lf 16174686353) (lf 16174686353)) (node (lf 15101321435) (lf 882809985133166624) (lf 15101321435) (lf 15101321435)) (lf 3293511)) (node (node (lf 981886983952629915) (lf 126458467762266) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 106115691405471) (lf 138001058660388) (lf 106115691405471) (lf 106115691405471)) (lf 7449960547) (lf 1116994970222804999))) (node (node (node (lf 2483200005) (lf 9150593950447406153752) (lf 2483200005) (lf 2483200005)) (node (lf 12148056197) (lf 8855473095452583051340) (lf 12148056197) (lf 12148056197)) (node (lf 130305886822541) (lf 16442523718) (lf 130305886822541) (lf 130305886822541)) (lf 8121139288)) (node (node (lf 5435957261) (lf 837764095804915756) (lf 5435957261) (lf 5435957261)) (node (lf 792728653582860428) (lf 137997836746760) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 66526426865689) (lf 828759097855049740) (lf 66526426865689) (lf 66526426865689)) (lf 3195157)) (node (node (lf 10671562903) (lf 8412724202890844700724) (lf 10671562903) (lf 10671562903)) (node (lf 3557179428) (lf 1103489670912180246) (lf 3557179428) (lf 3557179428)) (node (lf 1153045214564942040) (lf 101166210400294) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3342687)) (node (node (lf 120956816408716) (lf 16107044970) (lf 120956816408716) (lf 120956816408716)) (node (lf 140750441922744) (lf 134701315047462) (lf 140750441922744) (lf 140750441922744)) (lf 7584211023) (lf 1117019160485757030))) (node (node (node (lf 581639) (lf 9150395794262824747036) (lf 581639) (lf 581639)) (node (lf 11879637157) (lf 1080980466318524500) (lf 11879637157) (lf 11879637157)) (node (lf 7449731143) (lf 6051162634893771505672) (lf 7449731143) (lf 7449731143)) (lf 1941725)) (node (node (lf 5570256915) (lf 9150539918246993887276) (lf 5570256915) (lf 5570256915)) (node (lf 11879702699) (lf 138001058463756) (lf 11879702699) (lf 11879702699)) (node (lf 16711885013) (lf 828752501322055700) (lf 16711885013) (lf 16711885013)) (lf 3277089)) (node (node (lf 119307280507029) (lf 119859250413626) (lf 119307280507029) (lf 119307280507029)) (node (lf 136901614280857) (lf 1130507970409906202) (lf 136901614280857) (lf 136901614280857)) (node (lf 1876069) (lf 972878686393663536) (lf 1876069) (lf 1876069)) (lf 1008889888475185176)) (node (node (lf 14966579355) (lf 9150566947541339553850) (lf 14966579355) (lf 14966579355)) (node (lf 55531042086981) (lf 138000118448170) (lf 55531042086981) (lf 55531042086981)) (lf 62129454063665) (lf 774702705905336344))) (node (node (node (lf 9887652997286160605188) (lf 8265060165114212745244) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 1400875) (lf 8855473106447699329120) (lf 1400875) (lf 1400875)) (node (lf 1728707) (lf 6272631650169745866760) (lf 1728707) (lf 1728707)) (lf 1157561459784024256)) (node (node (lf 46731190542357) (lf 105565196386356) (lf 46731190542357) (lf 46731190542357)) (node (lf 11215908654132681342992) (lf 1130494775867523092) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 15101305051) (lf 999900282413105174) (lf 15101305051) (lf 15101305051)) (lf 3244337)) (node (node (lf 50031738740763) (lf 119860458373196) (lf 50031738740763) (lf 50031738740763)) (node (lf 105015911276699) (lf 138001460477984) (lf 105015911276699) (lf 105015911276699)) (node (lf 61029808136231) (lf 130854232637544) (lf 61029808136231) (lf 61029808136231)) (lf 1035926879402246196)) (node (node (lf 87045020344130017658339344) (lf 9150539929242110165056) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 15369674949) (lf 138000521297968) (lf 15369674949) (lf 15369674949)) (lf 64877763379250) (lf 123155503644696))))) (node (node (node (node (node (lf 286725) (lf 136349643374616) (lf 286725) (lf 286725)) (node (lf 2617548835) (lf 8855419045659984740416) (lf 2617548835) (lf 2617548835)) (node (lf 8412670172895966150788) (lf 134703329247300) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 2007219)) (node (node (lf 112710479093893) (lf 9150539909450900865052) (lf 112710479093893) (lf 112710479093893)) (node (lf 58827831894059) (lf 9150621013826612281444) (lf 58827831894059) (lf 58827831894059)) (node (lf 48933972254741) (lf 101164197216264) (lf 48933972254741) (lf 48933972254741)) (lf 3227907)) (node (node (lf 83417800140907063963435012) (lf 125356405981236) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 11879702701) (lf 138001058529300) (lf 11879702701) (lf 11879702701)) (node (lf 15101305037) (lf 828753601236353050) (lf 15101305037) (lf 15101305037)) (lf 3277119)) (node (node (lf 10404369013426501148690) (lf 131955086458956) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 1126004372998013082) (lf 16844980256) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1108016365720846502) (lf 1071961172301643838) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 14227767303))) (node (node (node (lf 1597587) (lf 8486457120597125791768) (lf 1597587) (lf 1597587)) (node (lf 55528894341157) (lf 8486457149184428113996) (lf 55528894341157) (lf 55528894341157)) (node (lf 7181295683) (lf 1103512763341062206) (lf 7181295683) (lf 7181295683)) (lf 2023543)) (node (node (lf 1302663) (lf 112161729380396) (lf 1302663) (lf 1302663)) (node (lf 24741897609229) (lf 1130494775062216712) (lf 24741897609229) (lf 24741897609229)) (node (lf 14967005335) (lf 666609715362562060) (lf 14967005335) (lf 14967005335)) (lf 3244301)) (node (node (lf 7822122132367603810436) (lf 9150503893848021368884) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 3557187619) (lf 137998775877654) (lf 3557187619) (lf 3557187619)) (node (lf 14967070927) (lf 828753601907441700) (lf 14967070927) (lf 14967070927)) (lf 3342667)) (node (node (lf 18143888236557) (lf 126458870415456) (lf 18143888236557) (lf 18143888236557)) (node (lf 105565935485086) (lf 137999715794980) (lf 105565935485086) (lf 105565935485086)) (lf 16175177933) (lf 981901276059746388))) (node (node (node (lf 13221568645) (lf 9150620972045170425880) (lf 13221568645) (lf 13221568645)) (node (lf 125905692565637) (lf 8855419056655101018196) (lf 125905692565637) (lf 125905692565637)) (node (lf 1062970472097415308) (lf 16442523728) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 1153058410180837560)) (node (node (lf 5436088337) (lf 864785693569187884) (lf 5436088337) (lf 5436088337)) (node (lf 1433647) (lf 1103463281961631756) (lf 1433647) (lf 1433647)) (node (lf 1777877) (lf 76972793921548) (lf 1777877) (lf 1777877)) (lf 3277079)) (node (node (lf 13745439023113) (lf 8486529193584326639668) (lf 13745439023113) (lf 13745439023113)) (node (lf 99517816152213) (lf 134700241584150) (lf 99517816152213) (lf 99517816152213)) (node (lf 140752589652184) (lf 1071957877524906022) (lf 140752589652184) (lf 140752589652184)) (lf 3285391)) (node (node (lf 2214846487) (lf 8855301948771138011194) (lf 2214846487) (lf 2214846487)) (node (lf 565315) (lf 1130525563401519142) (lf 565315) (lf 565315)) (lf 132507192058031) (lf 8264843990133075312664))) (node (node (node (lf 9739988966106397196292) (lf 123155772080156) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 12416508041) (lf 8855464095949909688410) (lf 12416508041) (lf 12416508041)) (node (lf 53331750395921) (lf 5534689829625983565832) (lf 53331750395921) (lf 53331750395921)) (lf 7449862207)) (node (node (lf 10403111059) (lf 9150566939844758159404) (lf 10403111059) (lf 10403111059)) (node (lf 12819226795) (lf 1130525561656688652) (lf 12819226795) (lf 12819226795)) (node (lf 6376087635) (lf 7969849205141493235732) (lf 6376087635) (lf 6376087635)) (lf 3227943)) (node (node (lf 119307280490633) (lf 131953878499386) (lf 119307280490633) (lf 119307280490633)) (node (lf 1116998273120764056) (lf 1130525562596212762) (lf 1116998273120764056) (lf 1116998273120764056)) (node (lf 57181383196708) (lf 104465953243198) (lf 57181383196708) (lf 57181383196708)) (lf 774704906874748956)) (node (node (lf 35736342749213) (lf 1116994970223198266) (lf 35736342749213) (lf 35736342749213)) (node (lf 11953940561512599404548) (lf 134702523875376) (lf 11953940561512599404548) (lf 11953940561512599404548)) (lf 140753663541484) (lf 8043591147639215128600)))) (node (node (node (node (lf 286739) (lf 8043645190834743672856) (lf 286739) (lf 286739)) (node (lf 6644129827) (lf 9150593972437638709312) (lf 6644129827) (lf 6644129827)) (node (lf 12027736546106338197510) (lf 16845832272) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 2023603)) (node (node (lf 918828891648401540) (lf 8486529180390187106332) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 10994736881380318601250) (lf 1117019159479009382) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 48384216432660) (lf 1071957875511640072) (lf 48384216432660) (lf 48384216432660)) (lf 3293443)) (node (node (lf 117108525670547) (lf 136351522422836) (lf 117108525670547) (lf 117108525670547)) (node (lf 132504104607919) (lf 134700107087892) (lf 132504104607919) (lf 132504104607919)) (node (lf 14832738461) (lf 101166210138144) (lf 14832738461) (lf 14832738461)) (lf 3227973)) (node (node (lf 120407060603027) (lf 125358553464916) (lf 120407060603027) (lf 120407060603027)) (node (lf 35738356244527) (lf 134706147213344) (lf 35738356244527) (lf 35738356244527)) (node (lf 1108016365720846502) (lf 1071975465952673872) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 15301640199))) (node (node (node (lf 872488965) (lf 8265123213309972791320) (lf 872488965) (lf 872488965)) (node (lf 15369281699) (lf 8412697194487219961932) (lf 15369281699) (lf 15369281699)) (node (lf 1486246157188972610) (lf 134703328395332) (lf 1486246157188972610) (lf 1486246157188972610)) (lf 16712130791)) (node (node (lf 1695903) (lf 125355869110316) (lf 1695903) (lf 1695903)) (node (lf 24741830492172) (lf 134702523547656) (lf 24741830492172) (lf 24741830492172)) (node (lf 1108007568621060246) (lf 666609717644263436) (lf 1108007568621060246) (lf 1108007568621060246)) (lf 3162383)) (node (node (lf 7822230220957885309060) (lf 8486457135990288580660) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 12148170915) (lf 1130496975025029142) (lf 12148170915) (lf 12148170915)) (node (lf 53332690018337) (lf 7231979450987862016036) (lf 53332690018337) (lf 53332690018337)) (lf 3293521)) (node (node (lf 17594132414476) (lf 126459138850916) (lf 17594132414476) (lf 17594132414476)) (node (lf 4362584112) (lf 1130534359360454692) (lf 4362584112) (lf 4362584112)) (lf 15906480301) (lf 1117012563415990362))) (node (node (node (lf 11074183301) (lf 94568469331996) (lf 11074183301) (lf 11074183301)) (node (lf 10847144907794593103878) (lf 8855446078252865290324) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 5436465223) (lf 134704670769240) (lf 5436465223) (lf 5436465223)) (lf 2056429)) (node (node (lf 11879456905) (lf 9150503889449974857772) (lf 11879456905) (lf 11879456905)) (node (lf 7449485359) (lf 137998104789004) (lf 7449485359) (lf 7449485359)) (node (lf 16711950553) (lf 7969669061156398088212) (lf 16711950553) (lf 16711950553)) (lf 3244315)) (node (node (lf 48929945346057) (lf 9150620987438333214772) (lf 48929945346057) (lf 48929945346057)) (node (lf 9002839869819446395028) (lf 137999044313114) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 7181492323) (lf 101166478917674) (lf 7181492323) (lf 7181492323)) (lf 702645113813434392)) (node (node (lf 4228112411) (lf 9150503897146556252218) (lf 4228112411) (lf 4228112411)) (node (lf 14161584323) (lf 1130534359494672422) (lf 14161584323) (lf 14161584323)) (lf 131957436039342) (lf 94568200896536))) (node (node (node (lf 1122437) (lf 131951865233436) (lf 1122437) (lf 1122437)) (node (lf 12416589961) (lf 9150621008329054142554) (lf 12416589961) (lf 12416589961)) (node (lf 12396716473473078771728) (lf 675614713043927048) (lf 12396716473473078771728) (lf 12396716473473078771728)) (lf 7382745150)) (node (node (lf 14161240211) (lf 9150611975841031946284) (lf 14161240211) (lf 14161240211)) (node (lf 16040583343) (lf 1130485979774369812) (lf 16040583343) (lf 16040583343)) (node (lf 122610379350171) (lf 855766396733489174) (lf 122610379350171) (lf 122610379350171)) (lf 3162411)) (node (node (lf 972878684850667668) (lf 119859653066816) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 34638576050203) (lf 137999715434528) (lf 34638576050203) (lf 34638576050203)) (node (lf 9003074083391570215076) (lf 104465953521726) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 954857688062918700)) (node (node (lf 35736342732825) (lf 918839884214009920) (lf 35736342732825) (lf 35736342732825)) (node (lf 15369543875) (lf 134701986136112) (lf 15369543875) (lf 15369543875)) (lf 140753663541424) (lf 8855247886883911794712)))) (node (node (node (node (lf 1106053) (lf 8855301930079440338968) (lf 1106053) (lf 1106053)) (node (lf 15235063971) (lf 8855473088855513284672) (lf 15235063971) (lf 15235063971)) (node (lf 1605768) (lf 16443179112) (lf 1605768) (lf 1605768)) (lf 1859795)) (node (node (lf 647185) (lf 9150620974244193681436) (lf 647185) (lf 647185)) (node (lf 837765199746654370) (lf 1103463281693196296) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 9003002018649834406084) (lf 5682263784414951669772) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3178761)) (node (node (lf 117108525703317) (lf 864790091615698996) (lf 117108525703317) (lf 117108525703317)) (node (lf 132503030833297) (lf 1103500665894404116) (lf 132503030833297) (lf 132503030833297)) (node (lf 6510338079) (lf 118759604551712) (lf 6510338079) (lf 6510338079)) (lf 3211591)) (node (node (lf 120409073868947) (lf 136353669906516) (lf 120409073868947) (lf 120409073868947)) (node (lf 4228341791) (lf 1103478676735262756) (lf 4228341791) (lf 4228341791)) (lf 66528037642341) (lf 16107044871))) (node (node (node (lf 1409392645) (lf 8486511163792654336024) (lf 1409392645) (lf 1409392645)) (node (lf 12148121765) (lf 8486529206778466173004) (lf 12148121765) (lf 12148121765)) (node (lf 5167947789) (lf 16844980294) (lf 5167947789) (lf 5167947789)) (lf 66528440295513)) (node (node (lf 1140957193) (lf 136350985551916) (lf 1140957193) (lf 1140957193)) (node (lf 95119232770189) (lf 134699301781512) (lf 95119232770189) (lf 95119232770189)) (node (lf 1777753) (lf 101164465258508) (lf 1777753) (lf 1777753)) (lf 3293455)) (node (node (lf 1252017190694215686) (lf 8265123228703135580212) (lf 1252017190694215686) (lf 1252017190694215686)) (node (lf 837768498751226002) (lf 138001058545686) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 53332622901280) (lf 828759099599880230) (lf 53332622901280) (lf 53332622901280)) (lf 3244383)) (node (node (lf 121506572230805) (lf 15435907174) (lf 121506572230805) (lf 121506572230805)) (node (lf 141300197695665) (lf 134702523793446) (lf 141300197695665) (lf 141300197695665)) (lf 7584211051) (lf 1080989263955099748))) (node (node (node (lf 73735) (lf 7822230220953321111580) (lf 73735) (lf 73735)) (node (lf 15503515811) (lf 9150611997831264501844) (lf 15503515811) (lf 15503515811)) (node (lf 778319) (lf 134706147213416) (lf 778319) (lf 778319)) (lf 2105565)) (node (node (lf 1812111379) (lf 8486457131592242069548) (lf 1812111379) (lf 1812111379)) (node (lf 4228243495) (lf 1103478675124649996) (lf 4228243495) (lf 4228243495)) (node (lf 16711884953) (lf 855765297221861396) (lf 16711884953) (lf 16711884953)) (lf 3178785)) (node (node (lf 48930482233353) (lf 105565599039546) (lf 48930482233353) (lf 48930482233353)) (node (lf 106115288703129) (lf 1130500273828397082) (lf 106115288703129) (lf 106115288703129)) (node (lf 15504007363) (lf 1071950177185366058) (lf 15504007363) (lf 15504007363)) (lf 864774695634010119)) (node (node (lf 6375858207) (lf 8486484160886587736122) (lf 6375858207) (lf 6375858207)) (node (lf 46734412128323) (lf 1130511270018580522) (lf 46734412128323) (lf 46734412128323)) (lf 62129856913489) (lf 8264916047727113371672))) (node (node (node (lf 1155085) (lf 8043645193033766928412) (lf 1155085) (lf 1155085)) (node (lf 101166211170440) (lf 8486529217773582450784) (lf 101166211170440) (lf 101166211170440)) (node (lf 14295916739) (lf 101164196823048) (lf 14295916739) (lf 14295916739)) (lf 17248952545)) (node (node (lf 29139004465171) (lf 1116987273641803820) (lf 29139004465171) (lf 29139004465171)) (node (lf 35737416605713) (lf 1103472078591655956) (lf 35737416605713) (lf 35737416605713)) (node (lf 1126021967399051418) (lf 855785094336987158) (lf 1126021967399051418) (lf 1126021967399051418)) (lf 3309867)) (node (node (lf 1269787) (lf 12885770304) (lf 1269787) (lf 1269787)) (node (lf 34088820228122) (lf 138000520839200) (lf 34088820228122) (lf 34088820228122)) (node (lf 61029942616103) (lf 12348883024) (lf 61029942616103) (lf 61029942616103)) (lf 12080701492)) (node (node (lf 35736342700049) (lf 8486457142587358347328) (lf 35736342700049) (lf 35736342700049)) (node (lf 14295867589) (lf 1103500667773452336) (lf 14295867589) (lf 14295867589)) (lf 974899) (lf 112160387203096)))) (node (node (node (node (lf 1204359) (lf 8412634115505134338072) (lf 1204359) (lf 1204359)) (node (lf 8338730055520019054755) (lf 9150666030031676768320) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 7181295693) (lf 138001460625470) (lf 7181295693) (lf 7181295693)) (lf 2040053)) (node (node (lf 1187975) (lf 8043591158634331406380) (lf 1187975) (lf 1187975)) (node (lf 102266259726498) (lf 1130488177992351752) (lf 102266259726498) (lf 102266259726498)) (node (lf 14564352151) (lf 6272559594774731063308) (lf 14564352151) (lf 14564352151)) (lf 3293449)) (node (node (lf 117108525670533) (lf 8043699249423435006004) (lf 117108525670533) (lf 117108525670533)) (node (lf 132504104607889) (lf 1103512760522489876) (lf 132504104607889) (lf 132504104607889)) (node (lf 123710025195727) (lf 104458973855776) (lf 123710025195727) (lf 123710025195727)) (lf 3342663)) (node (node (lf 981886983818403986) (lf 14630600794) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 864796144299262110) (lf 1130507971080994852) (lf 864796144299262110) (lf 864796144299262110)) (lf 7449960491) (lf 1035933476472012864))) (node (node (node (lf 4630683653) (lf 8486529178191163850776) (lf 4630683653) (lf 4630683653)) (node (lf 15369412773) (lf 9150621000632472748108) (lf 15369412773) (lf 15369412773)) (node (lf 129757137707204) (lf 16845176902) (lf 129757137707204) (lf 129757137707204)) (lf 8121024600)) (node (node (lf 2214731785) (lf 9150422824656682041388) (lf 2214731785) (lf 2214731785)) (node (lf 1062946280693907620) (lf 1130525561388253192) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 66526963769369) (lf 855785093665898508) (lf 66526963769369) (lf 66526963769369)) (lf 3227925)) (node (node (lf 10671546515) (lf 8486511179185817124916) (lf 10671546515) (lf 10671546515)) (node (lf 3557179412) (lf 134700241305622) (lf 3557179412) (lf 3557179412)) (node (lf 123709958095064) (lf 101166210482214) (lf 123709958095064) (lf 123709958095064)) (lf 3178857)) (node (node (lf 990878240020267148) (lf 16643981418) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 140750441922736) (lf 137999849930790) (lf 140750441922736) (lf 140750441922736)) (lf 7449960551) (lf 136348502524010))) (node (node (node (lf 1122439) (lf 102265050841116) (lf 1122439) (lf 1122439)) (node (lf 12416508069) (lf 1117009263874359380) (lf 12416508069) (lf 12416508069)) (node (lf 7449862223) (lf 6124949611188743929864) (lf 7449862223) (lf 7449862223)) (lf 1153058959936815324)) (node (node (lf 10134659219) (lf 8265123224305089069100) (lf 10134659219) (lf 10134659219)) (node (lf 11879702695) (lf 1130507969470382092) (lf 11879702695) (lf 11879702695)) (node (lf 14564368537) (lf 828753600833699860) (lf 14564368537) (lf 14564368537)) (lf 3326241)) (node (node (lf 101715094462601) (lf 123157785346106) (lf 101715094462601) (lf 101715094462601)) (node (lf 12953526425) (lf 1130511268944838682) (lf 12953526425) (lf 12953526425)) (node (lf 57731139018789) (lf 972874282441506864) (lf 57731139018789) (lf 57731139018789)) (lf 1026904286984699928)) (node (node (lf 12819095703) (lf 9150611983537613340730) (lf 12819095703) (lf 12819095703)) (node (lf 46734412128261) (lf 1130525563669954602) (lf 46734412128261) (lf 46734412128261)) (lf 62129789796432) (lf 8855211858086892765208))) (node (node (node (lf 9887797112474236461060) (lf 8486421093999130017820) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 32438747504683) (lf 9150621011627589025888) (lf 32438747504683) (lf 32438747504683)) (node (lf 1728659) (lf 6493992579054663139336) (lf 1728659) (lf 1728659)) (lf 3162371)) (node (node (lf 46732801155093) (lf 112162266251316) (lf 46732801155093) (lf 46732801155093)) (node (lf 11216124826914795126800) (lf 1130496974890811412) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 14832853205) (lf 101165136936982) (lf 14832853205) (lf 14832853205)) (lf 3260721)) (node (node (lf 50031738707987) (lf 123158993305676) (lf 50031738707987) (lf 50031738707987)) (node (lf 105015911211163) (lf 134703328296992) (lf 105015911211163) (lf 105015911211163)) (node (lf 4353927054535982596134) (lf 882809985267433534) (lf 4353927054535982596134) (lf 4353927054535982596134)) (lf 1080962875676033076)) (node (node (lf 87046200935750735069642768) (lf 8265123235300205346880) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 14295801989) (lf 1103512762401538096) (lf 14295801989) (lf 14295801989)) (lf 2023669) (lf 125354526933016))))) (node (node (node (node (node (lf 548869) (lf 8043618169236979400728) (lf 548869) (lf 548869)) (node (lf 2885984291) (lf 9150566950839874437184) (lf 2885984291) (lf 2885984291)) (node (lf 1468216364241534982) (lf 16443179078) (lf 1468216364241534982) (lf 1468216364241534982)) (lf 2056439)) (node (node (lf 112711552966797) (lf 8412724189696705167388) (lf 112711552966797) (lf 112711552966797)) (node (lf 10994520702001000833058) (lf 1117018059967381604) (lf 10994520702001000833058) (lf 10994520702001000833058)) (node (lf 48384216547396) (lf 972878683709308936) (lf 48384216547396) (lf 48384216547396)) (lf 3252619)) (node (node (lf 83418980732527781374738436) (lf 126455917625396) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 132503030849709) (lf 1130507970007253012) (lf 132503030849709) (lf 132503030849709)) (node (lf 15101304989) (lf 855785094605422618) (lf 15101304989) (lf 15101304989)) (lf 3309887)) (node (node (lf 102815008792731) (lf 136353133035596) (lf 102815008792731) (lf 102815008792731)) (node (lf 1126002723126591642) (lf 138003608223776) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 130857387704486) (lf 1071964470836527172) (lf 130857387704486) (lf 130857387704486)) (lf 14228185172))) (node (node (node (lf 1597603) (lf 954846691000483864) (lf 1597603) (lf 1597603)) (node (lf 10773348923200854310916) (lf 954875278302806092) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 7181393999) (lf 1130534361105285182) (lf 7181393999) (lf 7181393999)) (lf 991351)) (node (node (lf 1433735) (lf 116559775957036) (lf 1433735) (lf 1433735)) (node (lf 26941055082509) (lf 1130496974085505032) (lf 26941055082509) (lf 26941055082509)) (node (lf 16577716375) (lf 666609716033650700) (lf 16577716375) (lf 16577716375)) (lf 3260685)) (node (node (lf 7822230220957885309074) (lf 8043735278220454035508) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 3557187603) (lf 1130493676490096662) (lf 3557187603) (lf 3557187603)) (node (lf 14967070879) (lf 7010510435711887654948) (lf 14967070879) (lf 14967070879)) (lf 3178833)) (node (node (lf 15944730714125) (lf 15033253984) (lf 15944730714125) (lf 15944730714125)) (node (lf 105015844126878) (lf 1130525563267301412) (lf 105015844126878) (lf 105015844126878)) (lf 16175177901) (lf 1008922873824018516))) (node (node (node (lf 10000375941) (lf 1080947480969691160) (lf 10000375941) (lf 10000375941)) (node (lf 125906229436549) (lf 8412724220483030745172) (lf 125906229436549) (lf 125906229436549)) (node (lf 1062970472097415308) (lf 16845176912) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 2056411)) (node (node (lf 5436219409) (lf 8855301941074556616748) (lf 5436219409) (lf 5436219409)) (node (lf 3288719403) (lf 1130484879725854732) (lf 3288719403) (lf 3288719403)) (node (lf 16711885013) (lf 1071933684510949388) (lf 16711885013) (lf 16711885013)) (lf 3293463)) (node (node (lf 48929945346069) (lf 8855464075059188760628) (lf 48929945346069) (lf 48929945346069)) (node (lf 101716973625493) (lf 137998776467478) (lf 101716973625493) (lf 101716973625493)) (node (lf 1859683) (lf 7231979452087373643814) (lf 1859683) (lf 1859683)) (lf 3252619)) (node (node (lf 4228128799) (lf 9150449853951027707962) (lf 4228128799) (lf 4228128799)) (node (lf 581699) (lf 134701315325990) (lf 581699) (lf 581699)) (lf 131957436235982) (lf 8412417942723020161048))) (node (node (node (lf 9739988966106397196292) (lf 125354795368476) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 12416589989) (lf 9150612001129799385178) (lf 12416589989) (lf 12416589989)) (node (lf 12396644407632502292496) (lf 666607513789169672) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 7919747166)) (node (node (lf 12013723795) (lf 8855446056262632734764) (lf 12013723795) (lf 12013723795)) (node (lf 16040452267) (lf 134699570495500) (lf 16040452267) (lf 16040452267)) (node (lf 6376087579) (lf 693636808134836246) (lf 6376087579) (lf 6376087579)) (lf 3260711)) (node (node (lf 119309428007061) (lf 136351925076026) (lf 119309428007061) (lf 119309428007061)) (node (lf 1531963) (lf 137999044902938) (lf 1531963) (lf 1531963)) (node (lf 1099008066820260036) (lf 104465953325118) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 810733703893778460)) (node (node (lf 35736342749209) (lf 9150666026733141884986) (lf 35736342749209) (lf 35736342749209)) (node (lf 11953940565910645915652) (lf 138001058758704) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 1153054011731837104) (lf 8264952076524132401176)))) (node (node (node (node (lf 548883) (lf 8412580072309605793816) (lf 548883) (lf 548883)) (node (lf 11208532131) (lf 1026926275271098432) (lf 11208532131) (lf 11208532131)) (node (lf 14564237449) (lf 134704671424600) (lf 14564237449) (lf 14564237449)) (lf 2056419)) (node (node (lf 918828892453732493) (lf 8855464061865049227292) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 102816082665643) (lf 9150666050922397696102) (lf 102816082665643) (lf 102816082665643)) (node (lf 117112149942421) (lf 7969849198544423469064) (lf 117112149942421) (lf 117112149942421)) (lf 3318163)) (node (node (lf 117110136283283) (lf 9150422829054728552500) (lf 117110136283283) (lf 117110136283283)) (node (lf 12953460909) (lf 137998641971220) (lf 12953460909) (lf 12953460909)) (node (lf 1826911) (lf 91264834125856) (lf 1826911) (lf 1826911)) (lf 3260741)) (node (node (lf 120409073885339) (lf 126458065109076) (lf 120409073885339) (lf 120409073885339)) (node (lf 4362592315) (lf 138004682096672) (lf 4362592315) (lf 4362592315)) (node (lf 62129454243941) (lf 1071975465952804952) (lf 62129454243941) (lf 62129454243941)) (lf 15301927012))) (node (node (node (lf 1409359877) (lf 8412697165899917639704) (lf 1409359877) (lf 1409359877)) (node (lf 99517413499043) (lf 8486484170782192386124) (lf 99517413499043) (lf 99517413499043)) (node (lf 1679437) (lf 1130525565414785092) (lf 1679437) (lf 1679437)) (lf 2040055)) (node (node (lf 1695919) (lf 126455380754476) (lf 1695919) (lf 1695919)) (node (lf 26391299260428) (lf 138001058430984) (lf 26391299260428) (lf 26391299260428)) (node (lf 135254427451542) (lf 8781316788803793485836) (lf 135254427451542) (lf 135254427451542)) (lf 3211535)) (node (node (lf 1237015) (lf 954862084163272756) (lf 1237015) (lf 1237015)) (node (lf 12148170899) (lf 1103478675795738646) (lf 12148170899) (lf 12148170899)) (node (lf 53332689952801) (lf 855774093852000292) (lf 53332689952801) (lf 53332689952801)) (lf 3342673)) (node (node (lf 15944663597068) (lf 15301689444) (lf 15944663597068) (lf 15944663597068)) (node (lf 4362584096) (lf 1130496976098770982) (lf 4362584096) (lf 4362584096)) (lf 1080994217999302828) (lf 1035951068658057312))) (node (node (node (lf 13221666949) (lf 9150359765465805717532) (lf 13221666949) (lf 13221666949)) (node (lf 1324114368157466630) (lf 9150593983432754987092) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 6376005711) (lf 1103512765085892696) (lf 6376005711) (lf 6376005711)) (lf 2056413)) (node (node (lf 96766755176584) (lf 8043735273822407524396) (lf 96766755176584) (lf 96766755176584)) (node (lf 3154468903) (lf 1130493675819008012) (lf 3154468903) (lf 3154468903)) (node (lf 15101272217) (lf 828747003763834900) (lf 15101272217) (lf 15101272217)) (lf 3277083)) (node (node (lf 18143619751945) (lf 1080962874132480052) (lf 18143619751945) (lf 18143619751945)) (node (lf 1098977826827436180) (lf 1130493676758532122) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 15504023779) (lf 7231979454286396899370) (lf 15504023779) (lf 15504023779)) (lf 774702707851493400)) (node (node (lf 6375596059) (lf 8855392020763685584954) (lf 6375596059) (lf 6375596059)) (node (lf 15235326147) (lf 1130500274902138922) (lf 15235326147) (lf 15235326147)) (lf 1080995317645164718) (lf 7527046284777389129752))) (node (node (node (lf 10268844169) (lf 136349911810076) (lf 10268844169) (lf 10268844169)) (node (lf 828759099600830600) (lf 1080983764853407834) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 6107603027) (lf 828744803935240200) (lf 6107603027) (lf 6107603027)) (lf 17249018097)) (node (node (lf 1220629) (lf 1035922479409578028) (lf 1220629) (lf 1220629)) (node (lf 1450033) (lf 1130488178797658132) (lf 1450033) (lf 1450033)) (node (lf 122610245066907) (lf 972859988789952534) (lf 122610245066907) (lf 122610245066907)) (lf 3195179)) (node (node (lf 7969822186296669536392) (lf 123158187999296) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 32439015923739) (lf 137999849668640) (lf 32439015923739) (lf 32439015923739)) (node (lf 1099008066820014244) (lf 1071961177267748926) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 1035922481355735084)) (node (node (lf 53328528777241) (lf 9150503900445091135552) (lf 53328528777241) (lf 53328528777241)) (node (lf 117111747289283) (lf 138000521019440) (lf 117111747289283) (lf 117111747289283)) (lf 140753663525040) (lf 9150395792063801491480)))) (node (node (node (node (lf 1204357) (lf 9150449835259330035736) (lf 1204357) (lf 1204357)) (node (lf 11476983971) (lf 9150620994035402981440) (lf 11476983971) (lf 11476983971)) (node (lf 14497120392) (lf 134706147819630) (lf 14497120392) (lf 14497120392)) (lf 1859763)) (node (node (lf 647199) (lf 1116978477548781596) (lf 647199) (lf 647199)) (node (lf 95669055742114) (lf 1130484879457419272) (lf 95669055742114) (lf 95669055742114)) (node (lf 9003002018649834406036) (lf 666609712812425228) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3211529)) (node (node (lf 117108257235077) (lf 8855301945472603127860) (lf 117108257235077) (lf 117108257235077)) (node (lf 12953460881) (lf 1130525562193559572) (lf 12953460881) (lf 12953460881)) (node (lf 6376087631) (lf 122058139484192) (lf 6376087631) (lf 6376087631)) (lf 3227975)) (node (node (lf 837756402579759250) (lf 123159932829786) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 11732417495893935505438) (lf 1130500274499485732) (lf 11732417495893935505438) (lf 11732417495893935505438)) (lf 1621357445551800420) (lf 16643981319))) (node (node (node (lf 2483134469) (lf 1008889886529028120) (lf 2483134469) (lf 2483134469)) (node (lf 11611185285) (lf 8855464088253328293964) (lf 11611185285) (lf 11611185285)) (node (lf 44535388872717) (lf 134704670638150) (lf 44535388872717) (lf 44535388872717)) (lf 66528373178456)) (node (node (lf 2214731789) (lf 7084387488397454164012) (lf 2214731789) (lf 2214731789)) (node (lf 130303739125901) (lf 137997836664840) (lf 130303739125901) (lf 130303739125901)) (node (lf 66526963769429) (lf 855760899175350284) (lf 66526963769429) (lf 66526963769429)) (lf 3326223)) (node (node (lf 1252017190627065862) (lf 8855419039062914973748) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 1482805) (lf 1103486372377247766) (lf 1482805) (lf 1482805)) (node (lf 53332622835744) (lf 855785095410728998) (lf 53332622835744) (lf 53332622835744)) (lf 3277151)) (node (node (lf 86321998758028) (lf 131956831289446) (lf 86321998758028) (lf 86321998758028)) (node (lf 106115624272048) (lf 138001058676774) (lf 106115624272048) (lf 106115624272048)) (lf 7584211047) (lf 1117018060974129252))) (node (node (node (lf 188423) (lf 8412526031313100505116) (lf 188423) (lf 188423)) (node (lf 15503581351) (lf 8855473099850629562452) (lf 15503581351) (lf 15503581351)) (node (lf 909391) (lf 138004682096744) (lf 909391) (lf 909391)) (lf 2007277)) (node (node (lf 1812127763) (lf 954857686116761644) (lf 1812127763) (lf 1812127763)) (node (lf 7449468967) (lf 1130500272888872972) (lf 7449468967) (lf 7449468967)) (node (lf 15101272277) (lf 972858889278324756) (lf 15101272277) (lf 15101272277)) (lf 3211553)) (node (node (lf 84122774184073) (lf 112162668904506) (lf 84122774184073) (lf 84122774184073)) (node (lf 12416622745) (lf 138001058578458) (lf 12416622745) (lf 12416622745)) (node (lf 15504007331) (lf 855785096081817648) (lf 15504007331) (lf 15504007331)) (lf 918817895927611416)) (node (node (lf 10671579287) (lf 981886980462428218) (lf 10671579287) (lf 10671579287)) (node (lf 55530505150531) (lf 138000118366250) (lf 55530505150531) (lf 55530505150531)) (lf 62129856913457) (lf 8412490000317058220056))) (node (node (node (lf 24740152582149) (lf 8412580074508629049372) (lf 24740152582149) (lf 24740152582149)) (node (lf 101166882275464) (lf 8855464099248444571744) (lf 101166882275464) (lf 101166882275464)) (node (lf 14295916691) (lf 855758700152094728) (lf 14295916691) (lf 14295916691)) (lf 17248952513)) (node (node (lf 46732801122323) (lf 9150666019036560490540) (lf 46732801122323) (lf 46732801122323)) (node (lf 62126769446957) (lf 1130493676355878932) (lf 62126769446957) (lf 62126769446957)) (node (lf 1126020867820241050) (lf 101165136740374) (lf 1126020867820241050) (lf 1126020867820241050)) (lf 3178801)) (node (node (lf 50029725442067) (lf 136352327729216) (lf 50029725442067) (lf 50029725442067)) (node (lf 32438948806682) (lf 16443179040) (lf 32438948806682) (lf 32438948806682)) (node (lf 65427989127239) (lf 130854232637520) (lf 65427989127239) (lf 65427989127239)) (lf 954862086109429812)) (node (node (lf 53328528744465) (lf 954868681233039424) (lf 53328528744465) (lf 53328528744465)) (node (lf 15369609413) (lf 1130525564072607792) (lf 15369609413) (lf 15369609413)) (lf 811059) (lf 116558433779736)))) (node (node (node (node (lf 1335431) (lf 8855355973274968883224) (lf 1335431) (lf 1335431)) (node (lf 1351717) (lf 8043735291414593568844) (lf 1351717) (lf 1351717)) (node (lf 6107537475) (lf 1103500668712976446) (lf 6107537475) (lf 6107537475)) (lf 2007269)) (node (node (lf 1302673) (lf 8412526040109193527340) (lf 1302673) (lf 1302673)) (node (lf 1417261) (lf 137997836353544) (lf 1417261) (lf 1417261)) (node (lf 16577716441) (lf 6493920523659648335884) (lf 16577716441) (lf 16577716441)) (lf 3326217)) (node (node (lf 117110136348821) (lf 8265060178308352278580) (lf 117110136348821) (lf 117110136348821)) (node (lf 8855301943827497320592) (lf 1130534358286712852) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 123710025195679) (lf 972881979022753824) (lf 123710025195679) (lf 123710025195679)) (lf 3162443)) (node (node (lf 981886983952621714) (lf 131956025983066) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 105565935583406) (lf 134701180829732) (lf 105565935583406) (lf 105565935583406)) (lf 7181459499) (lf 1080969472745799744))) (node (node (node (lf 4630814725) (lf 8855464059666025971736) (lf 4630814725) (lf 4630814725)) (node (lf 15369281669) (lf 1117004865827848268) (lf 15369281669) (lf 15369281669)) (node (lf 120960037978252) (lf 134706147213382) (lf 120960037978252) (lf 120960037978252)) (lf 1153058410315284696)) (node (node (lf 3288473609) (lf 7527136367765052981292) (lf 3288473609) (lf 3288473609)) (node (lf 1062946280693907596) (lf 134699302060040) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1549304248956297300) (lf 101164465651724) (lf 1549304248956297300) (lf 1549304248956297300)) (lf 3277077)) (node (node (lf 711652314142883974) (lf 1008905279691817012) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 29140413874196) (lf 137998776188950) (lf 29140413874196) (lf 29140413874196)) (node (lf 1153045214564942040) (lf 972878685722574886) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3211625)) (node (node (lf 120956816359564) (lf 136355548954736) (lf 120956816359564) (lf 120956816359564)) (node (lf 140750441873584) (lf 137999850012710) (lf 140750441873584) (lf 140750441873584)) (lf 7449960527) (lf 1117024658043895920))) (node (node (node (lf 1237127) (lf 105563585773596) (lf 1237127) (lf 1237127)) (node (lf 11208532105) (lf 9150666041026793046100) (lf 11208532105) (lf 11208532105)) (node (lf 16040845519) (lf 6272523563778688778248) (lf 16040845519) (lf 16040845519)) (lf 7986864223)) (node (node (lf 10403094675) (lf 8412697176895033917484) (lf 10403094675) (lf 10403094675)) (node (lf 12819243183) (lf 1130511268005314572) (lf 12819243183) (lf 12819243183)) (node (lf 16711950553) (lf 855785094202769428) (lf 16711950553) (lf 16711950553)) (lf 3178789)) (node (node (lf 119307280507017) (lf 125356808634426) (lf 119307280507017) (lf 119307280507017)) (node (lf 16711688377) (lf 137999044624410) (lf 16711688377) (lf 16711688377)) (node (lf 57181383442500) (lf 96764003221552) (lf 57181383442500) (lf 57181383442500)) (lf 1035911486239457304)) (node (node (lf 14966579351) (lf 1035930175990972474) (lf 14966579351) (lf 14966579351)) (node (lf 55530505150469) (lf 134701583761450) (lf 55530505150469) (lf 55530505150469)) (lf 62129789796400) (lf 9150359763266782461976))) (node (node (node (lf 9887797121270329483268) (lf 9150503880653881835548) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 58827026571307) (lf 1117015860944126048) (lf 58827026571307) (lf 58827026571307)) (node (lf 14698569923) (lf 828753600028393480) (lf 14698569923) (lf 14698569923)) (lf 3187075)) (node (node (lf 29139004465157) (lf 116560312827956) (lf 29139004465157) (lf 29139004465157)) (node (lf 91882494649641645491191824) (lf 1103478675661520916) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 14832853197) (lf 7969849206241004863510) (lf 14832853197) (lf 14832853197)) (lf 3309873)) (node (node (lf 10404224882845128286226) (lf 125358016593996) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 102816351084699) (lf 16442245152) (lf 102816351084699) (lf 102816351084699)) (node (lf 131407143526567) (lf 8781532989073698357310) (lf 131407143526567) (lf 131407143526567)) (lf 1116991672695062580)) (node (node (lf 87046201075363972919820304) (lf 8412697187890150195264) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 15369543813) (lf 1130534360165761072) (lf 15369543813) (lf 15369543813)) (lf 2056437) (lf 126454038577176))))) (node (node (node (node (node (lf 155655) (lf 8855274908481676066840) (lf 155655) (lf 155655)) (node (lf 2886000675) (lf 8412724209487914467392) (lf 2886000675) (lf 2886000675)) (node (lf 12027736546106338197510) (lf 16845832262) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 2023651)) (node (node (lf 774704907479523460) (lf 8486511165991677591580) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 10994736874783114616866) (lf 9150666049822886068324) (lf 10994736874783114616866) (lf 10994736874783114616866)) (node (lf 48384216547348) (lf 999900281473581064) (lf 48384216547348) (lf 48384216547348)) (lf 3260675)) (node (node (lf 117108257235091) (lf 12080463924) (lf 117108257235091) (lf 117108257235091)) (node (lf 12953460911) (lf 1103489670777962516) (lf 12953460911) (lf 12953460911)) (node (lf 14832804045) (lf 101165405175834) (lf 14832804045) (lf 14832804045)) (lf 3350935)) (node (node (lf 120407194837147) (lf 119860995244116) (lf 120407194837147) (lf 120407194837147)) (node (lf 9224227823600260169882) (lf 16442523680) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 135255434215590) (lf 130849266532422) (lf 135255434215590) (lf 135255434215590)) (lf 15033171975))) (node (node (node (lf 873787397950718084) (lf 8855392002071987912728) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 11611185315) (lf 8855392030659290234956) (lf 11611185315) (lf 11611185315)) (node (lf 7181393987) (lf 134703328313412) (lf 7181393987) (lf 7181393987)) (lf 8121147495)) (node (node (lf 1695879) (lf 119858310889516) (lf 1695879) (lf 1695879)) (node (lf 26391299309604) (lf 1103478674856214536) (lf 26391299309604) (lf 26391299309604)) (node (lf 135254830153938) (lf 7969660049559096819724) (lf 135254830153938) (lf 135254830153938)) (lf 3293453)) (node (node (lf 7822230218758660702340) (lf 8265096207105371308084) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 3959840787) (lf 1103473178237517846) (lf 3959840787) (lf 3959840787)) (node (lf 1008928926708908190) (lf 855785095276511268) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3211601)) (node (node (lf 18143888187405) (lf 131956428636256) (lf 18143888187405) (lf 18143888187405)) (node (lf 1581121) (lf 134701181108260) (lf 1581121) (lf 1581121)) (lf 15906676941) (lf 1080980466318344199))) (node (node (node (lf 11074117765) (lf 1116976278525526040) (lf 11074117765) (lf 11074117765)) (node (lf 8412526040113556504708) (lf 8486511196778003169364) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1695823) (lf 134706147213392) (lf 1695823) (lf 1695823)) (lf 2056379)) (node (node (lf 9731940489) (lf 9150449846254446313516) (lf 9731940489) (lf 9731940489)) (node (lf 3288719399) (lf 1130485979237498892) (lf 3288719399) (lf 3288719399)) (node (lf 14564368537) (lf 675621310113693716) (lf 14564368537) (lf 14564368537)) (lf 3162395)) (node (node (lf 18143619768329) (lf 9150611980239078457396) (lf 18143619768329) (lf 18143619768329)) (node (lf 1098979476296319140) (lf 1103512760656707606) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 6913040483) (lf 855775195645329446) (lf 6913040483) (lf 6913040483)) (lf 3187075)) (node (node (lf 6375612447) (lf 8486421110491804434490) (lf 6375612447) (lf 6375612447)) (node (lf 680003) (lf 137999850209318) (lf 680003) (lf 680003)) (lf 131957436235950) (lf 8486204919017992585240))) (node (node (node (lf 1188959098322862084) (lf 126454307012636) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 11879620745) (lf 1035947768177016922) (lf 11879620745) (lf 11879620745)) (node (lf 12396716465226540220432) (lf 828743704423596040) (lf 12396716465226540220432) (lf 12396716465226540220432)) (lf 7919747134)) (node (node (lf 14161207443) (lf 9150593961442522431532) (lf 14161207443) (lf 14161207443)) (node (lf 12819226791) (lf 1130534357749841932) (lf 12819226791) (lf 12819226791)) (node (lf 6107586587) (lf 7010456384819777716246) (lf 6107586587) (lf 6107586587)) (lf 3309863)) (node (node (lf 119309428007049) (lf 112163071557696) (lf 119309428007049) (lf 119309428007049)) (node (lf 34638576115755) (lf 1130534358689366042) (lf 34638576115755) (lf 34638576115755)) (node (lf 1099008066820260004) (lf 972881985465417790) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 954848891969896476)) (node (node (lf 53328528793625) (lf 8043699256020504772672) (lf 53328528793625) (lf 53328528793625)) (node (lf 13758931139) (lf 1130507971886301232) (lf 13758931139) (lf 13758931139)) (lf 132507124990128) (lf 8412526029114077249560)))) (node (node (node (node (lf 548899) (lf 8486367048604578218008) (lf 548899) (lf 548899)) (node (lf 11476967587) (lf 9150611986836148224064) (lf 11476967587) (lf 11476967587)) (node (lf 1769668) (lf 138003206307928) (lf 1769668) (lf 1769668)) (lf 2056403)) (node (node (lf 918828892453707908) (lf 9150611967044938924060) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 102815948431523) (lf 1117024657037197418) (lf 102815948431523) (lf 102815948431523)) (node (lf 119311307415701) (lf 1071931485487693832) (lf 119311307415701) (lf 119311307415701)) (lf 3326211)) (node (node (lf 86321931657349) (lf 7527136372163099492404) (lf 86321931657349) (lf 86321931657349)) (node (lf 16174686381) (lf 134700107169812) (lf 16174686381) (lf 16174686381)) (node (lf 6510338139) (lf 104465953177632) (lf 6510338139) (lf 6510338139)) (lf 3342661)) (node (node (lf 120407194820755) (lf 14227947604) (lf 120407194820755) (lf 120407194820755)) (node (lf 4362592303) (lf 1130494776941264932) (lf 4362592303) (lf 4362592303)) (lf 66527500755045) (lf 15435874311))) (node (node (node (lf 2483101701) (lf 981868288764755992) (lf 2483101701) (lf 2483101701)) (node (lf 125905692565667) (lf 9150566957436944203852) (lf 125905692565667) (lf 125905692565667)) (node (lf 5436448837) (lf 134703328591940) (lf 5436448837) (lf 5436448837)) (lf 2023655)) (node (node (lf 927837191354318982) (lf 11543593004) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 97318390292645) (lf 1103486371437723656) (lf 97318390292645) (lf 97318390292645)) (node (lf 135254830153878) (lf 828747003226963980) (lf 135254830153878) (lf 135254830153878)) (lf 3244303)) (node (node (lf 10256524826167014998022) (lf 8855392017465150701620) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 12550824099) (lf 1130500273559961622) (lf 12550824099) (lf 12550824099)) (node (lf 53332287299617) (lf 855774096133701668) (lf 53332287299617) (lf 53332287299617)) (lf 3178841)) (node (node (lf 17594132365324) (lf 131956697071716) (lf 17594132365324) (lf 17594132365324)) (node (lf 4362469408) (lf 1103478676869480486) (lf 4362469408) (lf 4362469408)) (lf 1957999) (lf 1117015861950873696))) (node (node (node (lf 13221798021) (lf 98966515908636) (lf 13221798021) (lf 13221798021)) (node (lf 1324114368627269638) (lf 8486529211176512684116) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 7449747535) (lf 138003608305758) (lf 7449747535) (lf 7449747535)) (lf 2105589)) (node (node (lf 1204243) (lf 8265096202707324796972) (lf 1204243) (lf 1204243)) (node (lf 4228243499) (lf 1130494775330652172) (lf 4228243499) (lf 4228243499)) (node (lf 2040025) (lf 7010456383720266088468) (lf 2040025) (lf 2040025)) (lf 3293467)) (node (node (lf 48930482233365) (lf 1116991671688314932) (lf 48930482233365) (lf 48930482233365)) (node (lf 1098979476296204436) (lf 1130494776270176282) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 15369789635) (lf 855777392386883626) (lf 15369789635) (lf 15369789635)) (lf 810731504870522904)) (node (node (lf 4228112407) (lf 9150539925943575281722) (lf 4228112407) (lf 4228112407)) (node (lf 124258908405955) (lf 138001058709546) (lf 124258908405955) (lf 124258908405955)) (lf 131407076245678) (lf 7822194189957278826520))) (node (node (node (lf 1187977) (lf 8043618171436002656284) (lf 1187977) (lf 1187977)) (node (lf 101166882275492) (lf 1117012562409242714) (lf 101166882275492) (lf 101166882275492)) (node (lf 1745107) (lf 7010438362724686807048) (lf 1745107) (lf 1745107)) (lf 17249018081)) (node (node (lf 29138736029715) (lf 9150620983040286703660) (lf 29138736029715) (lf 29138736029715)) (node (lf 35737416622125) (lf 134700106776596) (lf 35737416622125) (lf 35737416622125)) (node (lf 1126021967399051474) (lf 828753600967917590) (lf 1126021967399051474) (lf 1126021967399051474)) (lf 3244331)) (node (node (lf 972878684850667656) (lf 125357211287616) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 34088820293674) (lf 138000118136864) (lf 34088820293674) (lf 34088820293674)) (node (lf 1892455) (lf 12348686406) (lf 1892455) (lf 1892455)) (lf 1116987274648551468)) (node (node (lf 35736342732817) (lf 8043735284817523802176) (lf 35736342732817) (lf 35736342732817)) (node (lf 125907840311491) (lf 134701986218032) (lf 125907840311491) (lf 125907840311491)) (lf 974947) (lf 102264782405656)))) (node (node (node (node (lf 1335429) (lf 7822338305145354944536) (lf 1335429) (lf 1335429)) (node (lf 12013887651) (lf 1080969471202246720) (lf 12013887651) (lf 12013887651)) (node (lf 1769608) (lf 138004682702958) (lf 1769608) (lf 1769608)) (lf 1728691)) (node (node (lf 647215) (lf 9150666010240467468316) (lf 647215) (lf 647215)) (node (lf 102266259734699) (lf 1103464381204840456) (lf 102266259734699) (lf 102266259734699)) (node (lf 9002984002601856041108) (lf 6051198665889813790732) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3227913)) (node (node (lf 117110136316053) (lf 9150449850652492824628) (lf 117110136316053) (lf 117110136316053)) (node (lf 16174817457) (lf 134700107366420) (lf 16174817457) (lf 16174817457)) (node (lf 12913153249393756454942) (lf 12348882976) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3260743)) (node (node (lf 981871590655615122) (lf 125358956118106) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 106115691405487) (lf 134702523777060) (lf 106115691405487) (lf 106115691405487)) (lf 1621361844068098150) (lf 16644104312))) (node (node (node (lf 4630618117) (lf 8855446045267516456984) (lf 4630618117) (lf 4630618117)) (node (lf 15369347237) (lf 9150611993433217990732) (lf 15369347237) (lf 15369347237)) (node (lf 43985633050636) (lf 138003608223814) (lf 43985633050636) (lf 43985633050636)) (lf 8121139304)) (node (node (lf 3288473613) (lf 8043618180232095678508) (lf 3288473613) (lf 3288473613)) (node (lf 97318390243469) (lf 134699301863432) (lf 97318390243469) (lf 97318390243469)) (node (lf 53332287332377) (lf 828753600296828940) (lf 53332287332377) (lf 53332287332377)) (lf 3178773)) (node (node (lf 10268893331) (lf 9150566944242804670516) (lf 10268893331) (lf 10268893331)) (node (lf 29140480991253) (lf 1130507970141470742) (lf 29140480991253) (lf 29140480991253)) (node (lf 53332220182560) (lf 882806693175001126) (lf 53332220182560) (lf 53332220182560)) (lf 3318163)) (node (node (lf 120956816408724) (lf 136354877866086) (lf 120956816408724) (lf 120956816408724)) (node (lf 1153027620231119024) (lf 1130507971215212582) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 62129856897103) (lf 1080990363466727526))) (node (node (node (lf 319495) (lf 8486313007608072929308) (lf 319495) (lf 319495)) (node (lf 1035923583015338118) (lf 9150621005030519259220) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 6375989319) (lf 5460866824533992112136) (lf 6375989319) (lf 6375989319)) (lf 2007261)) (node (node (lf 3422773267) (lf 8855392013067104190508) (lf 3422773267) (lf 3422773267)) (node (lf 7449600047) (lf 134702523580428) (lf 7449600047) (lf 7449600047)) (node (lf 123709622493337) (lf 81370840039444) (lf 123709622493337) (lf 123709622493337)) (lf 3244321)) (node (node (lf 101715094462613) (lf 116560715481146) (lf 101715094462613) (lf 101715094462613)) (node (lf 16711622837) (lf 1103486372645683226) (lf 16711622837) (lf 16711622837)) (node (lf 1035953273856082082) (lf 101166881570864) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 954846692946640920)) (node (node (lf 12819095707) (lf 8855419042361449857082) (lf 12819095707) (lf 12819095707)) (node (lf 55531042021443) (lf 134701583564842) (lf 55531042021443) (lf 55531042021443)) (lf 62129856716849) (lf 8486276976612030644248))) (node (node (node (lf 42334217805837) (lf 9150449837458353291292) (lf 42334217805837) (lf 42334217805837)) (node (lf 101166882259080) (lf 9150612004428334268512) (lf 101166882259080) (lf 101166882259080)) (node (lf 1794259) (lf 972852292208558088) (lf 1794259) (lf 1794259)) (lf 17248821441)) (node (node (lf 29139004497941) (lf 102266661453876) (lf 29139004497941) (lf 29139004497941)) (node (lf 62125695672337) (lf 1103473178103300116) (lf 62125695672337) (lf 62125695672337)) (node (lf 1126021967331868826) (lf 972878684648833046) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 3211569)) (node (node (lf 50031738724379) (lf 116561923440716) (lf 50031738724379) (lf 50031738724379)) (node (lf 105015911276715) (lf 16845832224) (lf 105015911276715) (lf 105015911276715)) (node (lf 57731273252903) (lf 1071975470918910040) (lf 57731273252903) (lf 57731273252903)) (lf 1008905281637974068)) (node (node (lf 53330676293657) (lf 8855392024062220468288) (lf 53330676293657) (lf 53330676293657)) (node (lf 13758931077) (lf 134701986414640) (lf 13758931077) (lf 13758931077)) (lf 679987) (lf 119856968712216)))) (node (node (node (node (lf 1597575) (lf 8043735262827291246616) (lf 1597575) (lf 1597575)) (node (lf 29140078338083) (lf 8265096220299510841420) (lf 29140078338083) (lf 29140078338083)) (node (lf 7181279299) (lf 1130525565012131902) (lf 7181279299) (lf 7181279299)) (lf 2007253)) (node (node (lf 1433745) (lf 9150395803058917769260) (lf 1433745) (lf 1433745)) (node (lf 26941055131685) (lf 1103472077786349576) (lf 26941055131685) (lf 26941055131685)) (node (lf 14967054487) (lf 828743704692031500) (lf 14967054487) (lf 14967054487)) (lf 3178765)) (node (node (lf 117110136283269) (lf 8412634130898297126964) (lf 117110136283269) (lf 117110136283269)) (node (lf 1466419) (lf 1130488178931875862) (lf 1466419) (lf 1466419)) (node (lf 15101321423) (lf 1071978764487606304) (lf 15101321423) (lf 15101321423)) (lf 3195211)) (node (node (lf 1286173) (lf 136354072559706) (lf 1286173) (lf 1286173)) (node (lf 105565935583390) (lf 137999715713060) (lf 105565935583390) (lf 105565935583390)) (lf 60480320978986) (lf 1116998269764829248))) (node (node (node (lf 9463472261) (lf 9150611964845915668504) (lf 9463472261) (lf 9463472261)) (node (lf 99517413499013) (lf 9150666036628746534988) (lf 99517413499013) (lf 99517413499013)) (node (lf 129756131000460) (lf 138004682096710) (lf 129756131000460) (lf 129756131000460)) (lf 1153058410315284664)) (node (node (lf 5435957257) (lf 8043645201829859950636) (lf 5435957257) (lf 5435957257)) (node (lf 1062944631225090188) (lf 137997836943368) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1549291054346960920) (lf 7231979437793722482700) (lf 1549291054346960920) (lf 1549291054346960920)) (lf 3162391)) (node (node (lf 1253401) (lf 8855446060660679245876) (lf 1253401) (lf 1253401)) (node (lf 3557064724) (lf 137998776270870) (lf 3557064724) (lf 3557064724)) (node (lf 140752589668572) (lf 999900283486847014) (lf 140752589668572) (lf 140752589668572)) (lf 3309929)) (node (node (lf 1302559) (lf 8043645209526441345082) (lf 1302559) (lf 1302559)) (node (lf 1597507) (lf 1103500667102363686) (lf 1597507) (lf 1597507)) (lf 7449960495) (lf 85772107743256))) (node (node (node (lf 1368199) (lf 112160655638556) (lf 1368199) (lf 1368199)) (node (lf 12416589991) (lf 9150593986731289870426) (lf 12416589991) (lf 12416589991)) (node (lf 53331750412365) (lf 6493884492663606050824) (lf 53331750412365) (lf 53331750412365)) (lf 7986864191)) (node (node (lf 12013707411) (lf 8486484153190006341676) (lf 12013707411) (lf 12013707411)) (node (lf 16040468655) (lf 137998105100300) (lf 16040468655) (lf 16040468655)) (node (lf 15101272217) (lf 101165002440724) (lf 15101272217) (lf 15101272217)) (lf 3162407)) (node (node (lf 119309428007063) (lf 126456320278586) (lf 119309428007063) (lf 119309428007063)) (node (lf 136902151184537) (lf 137999044706330) (lf 136902151184537) (lf 136902151184537)) (node (lf 57181383442468) (lf 972874283515314224) (lf 57181383442468) (lf 57181383442468)) (lf 1080947482513244184)) (node (node (lf 14966841503) (lf 8855473085556978401338) (lf 14966841503) (lf 14966841503)) (node (lf 55531042021381) (lf 138000118644778) (lf 55531042021381) (lf 55531042021381)) (lf 62129789599792) (lf 98966247473176))) (node (node (node (lf 95118293082253) (lf 8412670146501176623132) (lf 95118293082253) (lf 95118293082253)) (node (lf 58826892337187) (lf 9150666047623862812768) (lf 58826892337187) (lf 58826892337187)) (node (lf 14698569875) (lf 6494019600652427411464) (lf 14698569875) (lf 14698569875)) (lf 3195139)) (node (node (lf 46732801187861) (lf 119858847760436) (lf 46732801187861) (lf 46732801187861)) (node (lf 11216124835161333678096) (lf 1130500273425743892) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 14832853149) (lf 101165404782618) (lf 14832853149) (lf 14832853149)) (lf 3326257)) (node (node (lf 10404368998033204142098) (lf 126457528238156) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 1126004372998078634) (lf 16844898336) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 135805726941351) (lf 104460584534078) (lf 135805726941351) (lf 135805726941351)) (lf 12482723847)) (node (node (lf 87046201075363972919787536) (lf 8486484164185122619456) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 125907840311429) (lf 134702926594110) (lf 125907840311429) (lf 125907840311429)) (lf 2007267) (lf 10201415704))))))
set_option maxRecDepth 524288 in
private def p29710 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2d4c70b8b2e9d03092c2b98bf89ceb11645f64e698b360f14272842a8013191c1738009037e0e92366c5d70baa3112004ce0f0d9a002432486471cea0b44173864704b6098c1ce83a5074e077c0ed8e811d0639a45658ac7159a38145484e8396e62e545548e05165d39a615080b71cd13a0622d8e7f88b230da366c0091ca238541738e0f0c8e1b341d24e7d80c639ee000812e9cdb39b404c4e7980f20be435086f78e921bda004c00904b639de32486471ceb0ef41ce4e738e8a1b02509ca170b76284a738c6c11cdf1d143574e6d8d660bf437ec68d0df939ae00284069cd30b2c70580551ccf016459e4e65818a02f455c4e6397320a7c5e74e5f8e8e1afa720c19f0342021c0228af49c5301547204e0580aa00bc05d81471753018c476c0991c0a1a4a004c2e70012017c306860511c3160412b46cd83b6077c0df8bcd16562f6c5b782cb00aa116c06080990d5619f437a82cb0c8e0e741d382ff0baa2f7a13ec7430d9900260108e39002e192c1738e1f0576383c32486470c8a094c1ce8dfb074a022c04381bf03be076c216819f077a098c2f2800904fa2cbc5928b1f16820a7c2cd84e511c109f62cd827d11e216d4476427d8b361154322827d053e2d345d28ba909ca1754536427d96e62d4c5548bf5028e02ec13e400996562dbc5e68b5117b6030416580d508b613940044e1f8c8e397a707c64b0c8e387c7078e1305ce38a415d8e5f842a0a6a71bc6471c6d384e7098e5e9cc30b8c1d24e5f9cbe2ff4714c6471c520e7272fce0f1796387c14e864b05da0aec72f8e5301822e3272fc64705c60a6c00e8dfb088e37f405781df18a1394e16380570c8e39747054e0f9c1e06fc7298e1f05662f8415b8bfd058a077c6288dfd03b62d2402a8b8d01820264355867d0dea0a7417c86471cbb0e9c1ce4e0f8c8e383c72dc2e70749383e5c68e531c3e0adc5fe82b317c22f2c02b82c5053a191c707839d074e389a72cc1c9025d395e3a386de9ca72b9c70f8e51171a02d43258e5317c20afc72b81df03b6075c6288b4916ce396c0a38e589cb701546fe8e0f1c7a026416682591795395e70f8e5105ba191c72b4e5984ce2b0272bce29074139563a486c89ca72b9c70f8e51171a02d470782dd053a191c157829b1756008401a8e3916ce068c03c869f0cfa1b1c72983a103be076c6288b4901aa13940bf4e539c3e38a4728c64b0c8e0af416082e31c99393e1608e4d841e0a6a725c7470e2139262258059039a1c8604c86af0d0a1c54202468982fe026436486818e921ab2004c17f0d921b3434086890d5a1c8404c80090851387e70f8c1684fb035402a86470c8a38f404c827b04fa05f44ea86c70a1e19f4723c6d303f538f606a80551c79391670286d29c87191c32281989c3f38545f086471c3e016c05180a515820e841d88b8d1c862ff270fc6471c3e2ff471bc3b10739387e70a8be11c3e0a7c5d58e37171a09a45608e4380a6030470782c51c4a077c0ed81d718a22d245b38dfd028e390606a8e3f813238f63578e3b8d0a1b040984e3983ae37c271bce1f1c2a2f84323809f01520b9c16e8bcb17fa0a7c1508bab15ce011c043819f073a0e9c5c68e3704d22b0271bce37027e05340a38b1d1692036c09e4e378182383c02b81f90dae38d6342869700d138ce1248e318d861d0c3724e2f825e018c716c6bf0e8e1a4a36ac1f902061b54715c7490d7138a61d88c169c3f38641d38e1f1c26191c1d282c305ce0b745e58bfd00ae389e7018c489c4b191c1d24e238d8a081c1248e218d1a1b9a70fc60f0c0a38760ef81db0961386e37380990d1a1aca70cc6470739385e32386451c19385632382e3052d384e5c68e0f837e191c32281c10386383a708c2070491383e5a48b671c1b038c0ce4e0b85f2382604c8e078dea38163a386aa9c07031417c86f50cfa1aac04c844b187d38060cf81a103462c745738dff808a021a6fec457187d37ee3238df9813a027c1d24df78c4a199a6fac6290ccd37ce11d8dc69be3191c322819c873f189431b439d873e02a41ce4def8c3e0fcc28384929bdb0c541de4deb8bee13a26f4c1770351379e31286689bcb084c0134ddf8c3611bc2628dde9bc711b4274435982220d626f0c1f70759377e08e849486b3186c19483590691044e30f846f098e142408984949bbb07c41d64ddb80e2105a31ec61b0c790c6e323838107060cbc14a430b86360c2c0574dd98042008c2ab4dd784320b9414a4dd58c1a17fc6ce4dd385c60a4a6e8c2e10529373e1f080110e121d1c33d4dcd8c3a159432c84928423084410783849b970e041c2820f1b930b8c14a4dc78c420d441a34a3581b60482519ca33146a16342c98a3a946b28fc2c78a38946728dc51a859114650e1632383849b8b027405085269b8704c46e0c7171b7f1d0c3614dbd86520d1a6ddc0a7004d084e10882130c3136e6316863c9b6f178c2f682df1b6b117405746438ce2190a234c44908d136ce28785349b63036c0914daf8a0611126d6c4dd0c8536ae30d86429b531c446d3c7470e4912be16f85cc895312bc30484a89b4b192432685429b47139455d4da18c4208ec2b64231848a08c40134d9f897618e26cec50b0cb5366e10a82929b33140c32d4d9781d6065a6cac47308ea009a6c9c6390be60ce26c8c21505c2095a6c7c2f5054d) (ReplayFast.packedGroup 6 0x3ae677089c09d0328447408eb916a528460cc8a111d0206645088ee38c8e0e741d88b5494233b7c5088ee31dc30e344b94a119dc20bb461083ab0c1a17f4132864b0ace3b9412f8605118628341878a170b1a161c5084ee5861a0d7418b88f111d2164c4794ee19dc23b8e18688ae9dc325cc76f838d180106660cc8edf8c8e258276ecc0104b6097c5cd829f17cd3b3622a8c2484f7191c13d46b983ae0e9213dc299052e00840548df0833306641c4827b06ea0c841c686b91d9a25ca768c03100cd09ee1b38389071a09ec10e86b912e60ce476646b98c920ee44b9427b8c2209ec6e3897284f717f4306864b120e0ce41118567135906661b88373064e0c8413d86b903323a0454d8b5504d609a45a9829f1699385e061809903ce11920ccc29d16b22ac436f8b371c2e2b6c76c8b0516f2050436f8b3716f2070c76c8b0500aa04bc35f86c30e8e1d0c35b86e50332384401c8bb704ba2e6a70bc2a305422e6c1338be68d733b445ac8b790dbe2cdc05d81470d711b7e0ea8e168d733b6c029829d00c61a4c34a87470e921b7c35c8e11176e066456d82a305422e6c12c8be6833319143238ed9160a040c0cf81990336027400a80869db319143238ed89db71914323802b005a2b6c5828ed981ba06c40cd4ed180a6191c7678e811da20e840df81db03be2c7c5b18b4b0176051c09786c30e861ac476bc0991dab115c769c44d18653b465aa8ecd86a2241a740cecf0c8e075c7668e8107413b3e17582dd01213a060eb86471d020c1c1d24e8183ae3a041758e249d9b075c32382ed01223b2e17583a49d930c841b84ec78b362d426d1cda315353b16324864b08ba3ada761c60d0c0a3b062c385ce9d7f0b141638bac9d7b11742934ebb878a004275cc2ed0c92192c04882eb1c4a02ac75bc5ed0b953ad60638e609bff02746ff4eb39d663ad456281a115913ad60d381a315d93ace5788b4b034a2b2a758caf502822c92756c05d03b604f2753c1bf16de07040e18b511c2e2caa375c7470dd53a7e74f8ea715a13aae3a286e29d4b2cac57d8aa51d47050c0974e9f854a0a845c84e778dae394e3a286969c73015c7524bdf88b22eea544c05515111b3606780d50d992f1e062809897130c8419c46cd9c722d3a342c0ab074919f61d281df0961024674080091c1e2f1c366859b0122030434240919c1e1b342cd8091178e115474080090cfa070c3424a39942216d450946858c96192430686050bca160c7558b888cfb015c165864701321aac357867d0d0a1bd43718ea31d151b360488e77178e015c70784551d020b2c3668e1514722dbc0e180990d5e1a143718e53154a09a45ef8b910ae6080c1254e5380ae070c04c86af0d0a1b8c355867d0d26051c031800317be15cc1254a8981321abc34286c1026928e670a8e9e8d9b024473b8bc700ae383c22a8e810596192c14e86cd057609a45ef8aa50baa02f470481c316dd1b36728829d01222f1c70784551d02002432586490c8e1914306860505c60a6c0108e391d5a394c0608b4b0bca160c5c485d50ae629a43668a890842021451c4ead838607245a54091978e383c22a80911d0200243238ead16560b8c14b829b053a00845918e3901822c7c0e08e529d5b166c7564eaf8dee0bea756c64b0c92183430285e50b062d14755c5d50ae62a22753c29f15993a960168062978f00245b68e0f00123a040488b2900aa115416586470182070c04c86ab0cfa1bd45e385d51d4902460488ea71d551a863a486a09c13382417d4eab8012383c754cbbb0ae22f1a753c0911c1e30ee2bc857318753a9672e82fe9d470e741d385b505fd3a8602380869d3f03145ec4e9d80ae081c74582870dc23a6e3a486ec9cdf39bc3714e998d561d1c34f4e958092022a730c03f010d369632385b313b91b36323864514d2277c0bb8890812700ac346806704961a4c007867d0e22101a048c00903b6385c7408e0f0122369473280928d231c6c04c86910d691a3636f86e70cfa1a3434987190d9936960048e611d1a1814306858b03b6385c7078da51d0139ae35780989b4b192c32485e91b4939860ed8e609b4b399416586470c8a2d445ea8bd9154a11642eb8a6913be05e45e9c0990d561abc33e86850d261c54366ce6b00cd02460048e8d0c0a18342c581db1c2e383c74082cb0c96192432386450122024c2f486cd151229a44ef85bd1b4a103474a82e316a22f545e981790782026420386af1d2f1d1438a4e9583b638926d2c1db0c8e19143078605074a36940568527094d3a4e37387370e31024e74686050c1a162c32586490bd2024a746c05700b22eea049c2cb0c8e1914049844f0bae2a2453489df05020bec37a867d0d561b7c04c8e8b02f22d3a049cbbd18663a2c22c80928123002470780911d01024e373868d0e321022048c0c501220b2c3238e8d01262f645de82e31d23092c747c20105353a3606080910596024c5b68e8b840e092a049c0c101260244373868d0e3210245bf4e898af23a0a743c0bb16e53a067408b7301862fc2741c3c508153a067078e7500122ec416a80570c8e3a0405481bf01321abc34286e317f215cc1258201040e0a6c5e64e8180122ec47078e831d0139863238e609d0b008414d4e819cea0b5402b864701321abc34286e3074a0b8c5e682071d013a0e5b981c10386)) (q (ReplayFast.packedGroup 6 0x385418885ca9d1f02ac05480530c8e2ddc1d88b73017a3d1c5c685cf0b9615bc2e882ff0df21d14371824b1d163a3a7a4c29b16dd3d1e2d780909c7b018c79e8e3d169539ee0ef8b789c7b38f41d386cd1c323bac06a81bf00a63d1c73d82489e8f02ac0548647058e0b3416a8be717a2309414b830f0b9539ee37387370d8a04d271ec6cd00c61c0679e8b4b05a61c025b0c20706d62bb614e82848e0303540df8053026a1b0c3a186e51e511b360318b6c8d2f19144b5424d8cc62eda031c701049a018c3668f468b6f014c7a4806880c7051c05d80530b6e1b5c3a286970d82018c0a381bf00a639ea2dbce3d03be051c05d81bf00a607fc0fc819f15da1afc36187470e861a4c37a86b10dca018c0148003005616dc5fa852d17e116de0df80ab013a02a416382f905fe0264125829d0ba216dc04385cb15cd2bb60df80bb028e07e40cf81ff1eae1924323839d1c7a0ef40ef8f3d00a63d345a68b630a562d8409880cf01a22bb4025834502ca04827abc6471c7a051c05d8f3d0152014c78e86930d2e1d1c3a286bf0df23d345a982c705f20a7414f829716a13d360df8f009daf0a746ff4e3d83be051c05d8f3d037e014c71b8b551822035471e8b991e923c7271ecf3d16aa051c05d81bf00a63c245e78e3d059a3b5a78ec0531e391c06126814701763cf40df80530e023d447a68b5917ce03547808ef90d7e067c0d1874715b61a4c0328ea1005e2e6a7a6c1bf0e02051c05d8b8f85a63c9a380cf3d049a051c05d81bf0152014c5a78bb701aa3c047a68ef90d822b3c0cf81a10e8a2be43808dff171e2eb41678f5586d60e525c7c29d00a63c441598bb1171e0b2401782f900c63d4e72986f89e9b3cf45a7824d028e02ec0df80a900a6191c0d181f91c761b641b58743175a1a9414b829d005601e271dc0d51c753bde0cf8ef69c5f3cf45ac80d5028e02ec0df80531c5d3d2634987470d7e04c2775c0a90c8e08041038eea9e8f051c0df805302621afc3a38693028e3d0e05d8ebf80a601a271dc17d17bf38ec365424d828e02ec79e81bf00a63d0c1268b4f1e021afc36187470e861a4c3588bdf01323afc5c78f1d805e018a75fc0bb013a014c031802900562b3c750808717620acc75f4e7d80563d325efc0ab015218343028bdf1d822f2a126c14701763cf40df8f511e3a2d4c1268b4d1e123d1c5a8424d828e02ec79e81bf015602a402982031e4e39f416a873716ce1b9c1264f1d837e3d4478e81470176014c78086bf0e8e1a4c7a48ad50056018a7a8c14701760b1c7934f4980a6051c0df8f010d861d0c37286bf0e8e1a4c05d80ab01523d24793806305aa000c0178f4b049b09347a7c56f0b9d3d360d180789e972f847848baa9e93051c0df80bb1e8f0b347934f458b9e2ff27a1cf430c9a3cf40dc8f1d80a6051c0df8f451e021afc3a386930d861d0c3728147017606fc05580a900a63c9c03182c7059a0b54001802f1e3a0934788856f0b9e2f827a2c14701763cf40df80a91e4e0b1c1668b531e222d427a1cf3d033e051c05d81bf00a62d3c06a8f010d861b043a187450d621b2c0be817f037e13945e181df176e3b841c5842501313d060298ba89e7f0b3c1628be69e7b076479dc6df1e73181430784b09e6f2b2c76c8af09e6b02ec05f8b829e6700ac0168acf1db22be2798c05300620192797c2d717c13cb65d5825b182d3cae296846a9e5302a43238e1104923a3e7478b6e9e4f014c73e87370dce092400580031c5d39f6029869b0d8a39f2737ce6f049d3c963228647071a2562722c0991c8a07fa774c6df1646075c59b83a903b22d0479081bf0152026435587470dea0bfc2e88ee89e473c445634f2188ae2cf278fc45301311a0600880990d0219fa379c7370de53c763238b951c9a2f3278dc2df0b9d3c6678c8b669e13083c7844f1986d62f82385c7450e153c5e10782bc9e2b036c7564f138e0e1c6a788c64705620a5a74cce9901313c3e35680989b4f02642358da70d553c3616f85e29e172f341b58be684630fac1184f098c8e0abc14c4f078c1a18142c34f0586d605f257ac02b005a2bd45628ea115fd3c0e72986a29e0303540974eff86d60a1277ec38d07553bee3238ef09df3014c05d81c31def07e40978e730dad3bd63968ef38e0e1aa2353c6f30e6e1a9a750c0c9056e3a82778c21505c20a6a776c7370d153ba636f80ab03b2172c5a086631691066e00a803f037a066a772c46d0972121a74ec6b301313a065ac86df166d387e266853c94230c8419d4199833228447408ee50dbe3ba45f38b3700aa2de406081c31d3a02a405581d9183e3bb45e88e1f176e0b1c2298e090ba2172c7774eed81820b147768c250b961744704845718313bb622d8eec9d3b1b7c7748b3716f2070c02a8be70c8a191c0ce80211de62f4474e8ef51de13bb616280c11dd93bd6302860f1d5e11742584eaf8c92192c75b4e9d97ce2f4416280c1015a3bd41748bb71d3a081c2b782870b8a1bb42e88eae9deb2f9c5e88ef1858a03047784ef38dbe2cdc0e180c100aa191c14d82c305ca3bc661284551ddb3bb47044eef984a3bb62eb8c1a9dd70a6c5e84ee98c923b841dd8eb89dc30e9c3238ee112c10dd619083749d73191c75c4ee78bae278245cc64711720e344614ee59d02284432483bb0c8e25847408ee116b1) (ReplayFast.packedGroup 6 0x3cbc7918acb16de3cb45b54f2f96562b1c5928f2d9bfe2bb61028aec9e47014c0a38130962b068c5b78b6b15bb081415182848793082c2dc8e3b1e7a018c77d81bf00a63b8c04c8f2102ea067c35687490cfe0e24051864d0bfa183c0f083c90342068c58a80db15ba3cb47918f2f09260fb401382011d753cbe06d85fd0c22048c0948157068d2c5658e866316293cb610580630bfa184406d815915ba048412f83469e47027404484e515c52b760318efb0b723b8c71d81bf009a01147688adc8793018c77d85b907122e345b783c917093c8612c80629c83018c77d8e3b037e014c2dc8ee301321ab43a486c90d561d1c349820b013a09640338001005600bc0be8b6b1c822b32768c0531da13c060318efb1e7a3be60cc8ec716cd10ae2cd842a9cdb2dbc79e8b51037e014c3318e6c9dc70b3c7974ed181321aac3a3869300a63b4271dc5b908b2112c6244dc3828e38ea2dcc4510b7202ac05485cf0ade018c77d80531b8610240df87150e8a1abc04c8edd859e2dba6e1c053015606fc0318efb1e7a02a42e7856f0b72370c71787150e2e1d143a186af0d8602641678b511cdb2f6c0ee8b2b028e3c02717c0530811370e02980ab037e018c77d80a90b9e15bc2dc8edd0b9617447958bd9059e2f4a6d3c52d1b4d16e61058f3d0b723b8c5ac45b98b722de41058e3716ed16e605580a90b9e15bc0df80530b7214340ef8e7d028e03547178dc3080d38be0028e2e8b73082c2dc8c1f1c6e30422dcc0ab0152172c2e885cf0ade06fc0298ef903b639b406a85b89df3306c777c52d1dd711ac76ec7290e8a1c547414e6d84163cf40f08e3d9c6e2cca5fcce530e5116e6029814717f1082e0318f3d037e02ac05480530b722d4c1058be703b6077c0048b73165e2fd42e7814701aa15bc5f6845717f304c46e08408841716e405580a90c92192c1058e751d6e2ff2105c5b917f22fb2104c28b0cbe139c10582090bf1389e167836b001a003c0c1842705152fe60318efb0b722f3416781bf00a6026435787450e2a2fe474180ab015215bc2b88f448b7302ac05486490c963adc2dc4bd380a62f4a4e0c691081116e62dc806300122de471380631df600242dc8f3d0c92191c5c68b4b16de0eec1b5859b1381389e2dc8b8d00c616e40048efb16f23b842cd8b6e9407018c77d8bd1040a0a1e2cd82868b73018c05580a91c36172c0048a030b720ea477745b99c36018c05580a90b96002432483bb140638f477d8e07037e014c71381bf00a616e47054e3d815602a42e58eef05ea3ae405580a90b96018c77d85b317c20a7c7964a038c92018c05580a91c36172c00483bb1df63cf432286471c7a39b450189c3142e0a045f08b5117a2198c0bd817717b6077459581471df139b677d83a91dba2f4271ec0631df602ac0548e1b0b960024703864907763cf40df80531c7a191c73689c3142e16f478c8c249c7b0ea46128e3d037e014c7044e8f88aa39fe2288c3e9cfb307c0ee8b369cdf1aac04c4e4987520dac45a4e1b8c92385632585ec9c0f3cfc1648bd09bfb2d441038b1e975702a43238201040e3d22031c0ab01523b0c0314b459cde026251cc0990752116e70382fe849b0dac4e8406380c6076c126836d86da0b5416b8bb686db2f2c1698c24849b3cd403181db1c2a06fc05480530c8e09345e58b8d184a31446fe80990d561d1c349836d17c20a6c1078bab005e019a1b6cf3d16ce06fc0298dfd01321ab43a486ed0d9202741b58207050a0a74700817d001a30fc7248c48849b3cd403181db1c2a3cf41268bc3183e2d8c1b68bdb06d639fc1b68bdb040e06fc02980990d5a0f1e3a486ed0b360a2a1b6c1bf0152014c323829b041e2e9401784550e01093679a806303b60f1c1b6824d08b6076c3318eea88b7116c0df805301321aac3a386f503b62c7c33180a90c8e2f445f38297053a16d417d436d8c92018c0ed83c70776116c79e81bf06da2d3c5ac8b4b16a6081c1d48a38878f116c79a8f3d078e06647638f3d037e02a40298f11159200ac380c0990cbb1aac3a3869300cd0f1e03181db078e198c5bc43c788b63cd40df805301320db435587470d3e018c0ed86630152191c5e882971e220a7473e8ada86db3cd422d81bf00a6026435687490e3e116c322864709ca166c4ea842b06da19741e343c98c8a191c5bc836b0b3613944ea40639c2a018c0df80a900a62ca45a087011e420f245958e1b16920b545a28b1f017a02cc7918b2e9c37018c70a8b410156191c05483c916562ca414b8f210e0206fc02985cf0b9615bc7478b1f058e0c3c5974b1f9c36092a1e4c0631c2a2d047908b290e0206fc05580a900a60b341e48b490b9e15bc12586e70e6e1acc7a343c980c62ca41668e1516823c8479e8b1f037e014c322864709ca166c4ea865d06da2c8c05d80990d5a1d2438f842b078f0f1c1e485f89e8f0264747c0bb1645385603181dd1652077c59b8b230c0a02ac054860d1c2a3b045a44e158e020b4c05d81bf00a6385437387370d66026471ec44f1c3311646194e1585a6092c5a2c57316891c0605486470402081c14d8b2a8d9b11645bf406380c61b343808e1500c62de251cc2d500a602f404c86ab0d5e1d1c3a286f50dc60bfc12585d10b6215bc51c4e158152018c71e86cd0156386474782c7059a0b545b98b6f171a))) (q (q (ReplayFast.packedGroup 6 0x1abc3a287150dc63cbc5ea8e9105ca3d3a79cc6490c960b9475b4e9180a6191c5dd8bd505ca3a42797c0531e5b0f142024f2188ba3b06306860505be3b02788c0d515113c162bc8b1e9e03192432586470bae17a42dd89e082f713940bd80bf18813b465e18c510c1a18143238c371d0f162c616c57913b92c5616c8f1082f7139458a8c1f02f6139404880630c8e0b7461683a0962b05ec2728c5108aa014c0e582d701321ab43a486ed1d0e3bec58a8bda9d0f05ec2728c5108aa072c02982d701321ab43a486ed17863a1c5ed859b06d6081c1454e8789ca2f0c0bd8c5108aa072c02982d701323a1c5fa8c4f9da217546274ed38b3217e2768c2d701321abc3a286e30c8e382475dc29d053208041244e878d5a1d2433f86ab0e8e1a7c27280530c8e0b64788829705362b8c14e8201005610765848079083a05d60ba80109cfb176462a4e7b98320e841d88c069cdb15dc62a4e0f817a2f4a612ce0f1849392605e8e86961300ac03e4aed8af22f4a0bdc4e500a6310405f844902f60b0c17482eb05ca2f0c60f8bdb03962c220bdc4e51882018c323817b1c922f6c73681cb15d939b627280630c8e39a45764e2f889238ba734c5cf0ade112405f8053059e026435686af0e921d1436486ed0e2a389c61b840780a6101a724c5cb00c619243258647052e0a6c00e80af062617b20bdc4e5188205ec1448c1e985b0ec4608428980c638920bdc4e5186e0f140508449017e05ec02981cb1c922f6c16780990d561ab435787470e921d1439286ed0e2a101c2b785c70ba2119c2168421085e10c41448c2d15c60a7474a4e4980a6191c77d829b1786083c16981e1174938de05e84570aee2f4a702c0990d561d1c5efc72508cd2c2610380990d5e1d14371824895eb0a84724465d801a10120bdc17902f6139457a82eb0cba307a57ac0630c8e1974576c3a5183d1976323836b17b63bec172829b1786080410782d3174a00bc6208053017e112404c86ad0e9219fc75d8c36879315bc58f420b85ca0a6a0f0c099005e1972096cefb17b1018e79a8f3d025a2d74031812d03c2077c71e81dd1df62f545ef8c1906d638120f0c0631df60f240f0812d1c7a383c168820b140738dc5e743c983c2018c105812d15ea280c77d81bf00a6026458486ad0e921bb436481bf15da06041e4836b18312bb61e48c1906d62bb271dcb8d184a38041b5829d0306002c14243c997a22f6c3318be083c3018c0968af5037e014c1e481e10e5a076c3838e3d0d6b1ad404c4b1586d608262cd82089407280c58a8bdf83ba077c09680631df606fc0298b7f167a38ec06a814717bd38f671e82cf183138f677d8bd49c772cf45ea8c1901aa3c1258aca0303ba05dc58a80971c0938d63a286829c0b04b410580631df6014c5bf8b3d17aa051c5768e350ddd370e7718ed0962b280c0ef81dd16292bb60cf8b7f0342068c5868adf1d4237fc5768b9e962b067c096820b00c63bec0df8b7f167a2f5460c81a3059e2b7c7508e05173d280e50181e184163cf40f08b099c6e04b46034a03825a2bd4501470180a61c0257aced3186d280e0318efb025a2f540ed8c19059e06fc02980990d561d1c39283c9186e30642dcc663187d0f2609680ab0152172c2e88c3716fe3cac619412d95ea0f242dc80631df619143238b151406275409681df17a2166c612412d825a3ce2501cb15025a0f240df805314062c240ef8e7b1b862cda584c12d1c7616e40df8053161239f404c4b099cd2280e09685b902ea280c0ef8e7d16112c5658a812d079238ec2dc80631df606fc0298e6d1c7a02647808f389c7b04b41e4820b037e1ab43a486c902fe035471e8b369cdb2c5409683c91c7616e40318efb037e014c0bd8e6d013239f4780c1df1da32f441688c249cfb018c77d8f3d03c2383c16884e517b539b61e481bf0d5e1d143608e690a1a077c73d8f231cf939a635587470da604b41058f3d037e191c0f08e3716ee39a40a38e5d03f139a60968e4189ca2d02096c3c91c7616e40318efb037e014c09681db1cfa2f4461282d101321ab43a4871f1cd12c5650181df1406076c79c4b099406076c1058e371c7606fc02980990d5e1d143608b771e462cca501c19f079238ec2dc820b00c63bec0df805317a230945bc82d10342068c04c8b0515b61ab47508dff0e922e6c14e86ed14050f261e48af58b723c021e4c0631df638ec0df80530b723b8c04c86af0e8a1b041e48e6d17c10f261e480631df638ec0df80530b723b8c04c86ad0e921bb4364836b162a05f21e4cf3d00c63bec71d81bf00a616e477180990d5a1d2437686c9013a067c1e48af51d6639041b58ed10306002c069828516120a7476bc049010d39065b781a115f52bd61e480631df638ec0df80530b723b8c04c86ad0e921bb43648af506d6060c58ac00b050a0a747204af5833e018c77d8e3b037e014c2dc8ee301321aac3a387250d26082c04e8bd916de068c5688ea1008a02245c8842d005e11940f680648793067c0318efb1c7606fc02985b91dc6026435687490dda082c17681771e422c541e48003005e2bd45c88acd1dae0a12575c14300c90f260318efb0b723b8c71d81bf00a6026435687490dda05dc10586af0e8a3c8458a8175033e1b041e481dd1e5a2bac5918ea315e12bae0d08f2315d53cb60318efb037e) (ReplayFast.packedGroup 6 0x3b7460c8bd5186e0dac16780d793aa02642ce86610d5a1d2436480d703053cbe0e581cd183d3b7602989c701323b7479782cf18013cbe2dc8efb179e3b7612f85b8988b3b745bc47158d5e1d1438a8e2e8b73018c3238f010b712e7e03182dd0c8e0e841d88b768e370b3470845b98b721c6c60d47a9984a2edc322860d0c0a191c2bc858b0f52299c4e980af0b660b645348bd1060a0a0446f4adb9eba309238dc5b902ea191438d84471d8231242de899a81b3060c2ce866101af036406b85f88e37072c2dc8053177a30cc1e282d301321abc3a28715081619762bb8c448b731c6c32e8bb70b7205d4031864515b6149c7608529184a3064322860d0c0a3cbc2bc858b0e22299c3a385b30e4a11aa56dc17508ba30646128579078a38bc56d8b618e262bb63a4871e8cbb197438dc4470896113c7608c3e8cbb16e432e8ec106da19140318ec10396014c04c86af0e8a1c5479786ad0e921c7c35587470e4a1a4c2938529187e11940ba8f65086210ac56f8b1517a919760e585b900a611741b680990d5e1d1438a865d1e5e2eea32ec1cb00a6026435687490e3e1bb435587470d2611740ba865d16c23d94214465d8396014c04c86af0e8a1c5435687490d9205d438d836b0cba060a38dc1cb00a602645768f4c8b731c6c60c8b9f0e363b042dc4e278c8e0a5c189c313015d2e7e38d8b9f18312b6e215842917a210c458a8ada973f1c6c0298175173d30a602480888b7316e461b4b9f8396111c056864717760b4c04c86ab0d5a1d1c3a4869f0d921bb438f8b61085200147138bd5162a0a5c56f829d00f92d8616980a1085a10bc2188c2915be2c540248bd516c2022a38dc05308961c6c760836d173e307c779c1cd08392e7e38d8ec106da112c5cf4acf975a2c54567424d8c92193429f81750c8a191c6288b8d1e9a14b4126471b8e36307c5db81cd1de53d762bc89c09de7112c0ba8053078a3bcc7178f578aee3082779c7130e2a1d243a2871f0d5e10a404c8431059a2c2656d8b1517a11c6e0e580ad0896014c32389c701320b3c1698bad078a2c5414b8405159e0a7438d84311de62c220bacf3502e90a2617582889e030b741d24eeb85d63ada753c6490c963d72744c0990d561abc3a387450d261c547b1840493c30ba44f04e7b8896014c4f082c305d60b945e88bb7040e3cb46d2c7110e321d1c39b87250dce11ac12585d10ade17120bdc64703820e945bc417582ea05ec32280630a4e19343248a038992150a4f0c44b0b96173c2e884698ade3baa0bac46902f611740ba8c190122018c056864708d239ec0bac46902f611740ba8c1b0122018c056864708d205d460d83a10762302a4e3c6af0e8a1c547974175938e11a40bd845d184a05d4324864b0c8e166c50189dd0b6a178c4f04a038c1a18142c049c7888e11a40bd845d184a05d4168805302f210720bac17b08ba11a40ba89c71df600245e849c782f61174324864b02ea17a42348c25088e1834302858b138e05e44ef85791e022ec24efc6471b4a277a4e3c9c7159927262eb8e08938f0b2c16a8bb082eb11a40ba8efb14062f420bac46902f61174612844700a61834302858b1eae271c0ba8b15175a0b547448ea70d2105d60ba81c11595271e326864b00e610c42208647139216ec4e34f5788d2111c05680630c8e05e40bb8f5702ea2c545e883a107622f3a0bac46902f61174612844715a22b3c16a81749eaf00ac1e2843100f61a8c3a287151ead3dbe2cd896088d33cd42344f6d80be0b6c0574e879892166c7434f6b95c22c545ec4edf97c22c5457342098dda0822743c60d0c0a191c7438bbc9cff1924325844f1eba30fa234ce7f08d20dac2128ede80d301a47acce7703fd11a673f82cf0396014c04c86ad0e921bb41048f591cfe0b3c0e5805301321aac3a3872502f63d9c61f84691d8b191403185270a520ba47628f6985b630cc2e585d108d511a6322817b00c63d9c29385291cfe0b3c0e5805301321ab43a486ed0d561d1c392836b1776081c1458421187e0f242e285d108d230ca1e4c05307913c460e58f109ecf117461f4f6580a63d8e002806684130dac16782089ec3197c2fc4f5f808e023a7aec2e91d6d3d6e294846a9eb339fc16781cb00a6026435787450e2a1ab43a486ed0d92389c7ab4f3d88ba312275dcbd508962f6273fce7f08aa39fc16b81cb00a6026435787450e2a3aec77d8f2f17a93aee73f82d703963cf40ba8f5903962eec16b805301321abc3a286e30d561d1c37a82d700a6191c5f68ebb05ae0bec2eb8c329eb30b5c5cfc1cb159b014c20ec0990d5e1d1438a8f2c82eb014c04c864705b23c2458a829705360a7410081750d5a1d2433f86ab0e8e1a7c0298b9f15be00bc20e417580a6026435687490cfe1aac3a3869f159a00bc7ac8acf078a05d27acc0531e092b3635687490cfe1aac3a3869f00a62b341e2802b02eb05d403c4f3d85ae072c02980990d5e1d1438a8bad17aa3a260298e889cff05ec79e8e7f17c23bec1c4836d0396014c04c86af0e8a1c547978c3e9eaf014c2024f4d8d5e1d143718be11df62f2c1c4836d00a63d2c7a4c20304913cf6031864508ba149c2948f3d1df60ba42e58bd51e8e174479787110e8e1c942358bd89e7b3c847a28f3d1e8f11442248c329e8b0b241698bb09e7b11740e580530132)) (q (ReplayFast.packedGroup 6 0xb3c04c86ab0e8e1a4c5704b5b8dbe12c2144cb9f1df6002422e865d088e029c79a82df00c6014c322864705121b7c0ce8021019e037412b856f1c5e05d438b82cf0e862cac57d86c31d450a265cf8efb0012117432e844701423cd416f8b51059e0a240ba842d085e10c42b78b5b1592171c024830f01152e7e004845d0cba111c16f80630c8a191c5cf819d00420a6c5d182cf17770b4c5d64ba3878a3cd40298720973f002422e865d088e3cd45a782d302ea15dc5b24b419c86067400d80dd14db29b40574ae18012018c02986450c8e2d7436f819d167a03745868acd805a2baa536c0c903791c46388806494cf392c34946978012018c322864716b21a5c5e849c78012018c322864716ba2f5434bce85033919760e781d316821b7c5b1428980a605d404c856f0d56171c3a385d117bd05d60298f708013002405e80bf17e205d400480bb173d09365db8c250c8a1834302858b183215e4533417b9cda2f2a0bac009017e02cc05e817517e2306c7b5836b02f6097c605417b9866191430686050c8e2ef432e858713a500260bd800901220a2400440d7875226fa004c0d7001205d43228647049a306a234cf250d2d035e23480d68e3f0ea434b40d781ae002470c8c488e2b39d45fe446981ae05ec75d812d888e3ce206bc17b01ae024414480d78012306c09680d7001205ec0ba836b0c8e19144ea86490c9617a47128c48825b11a477d800917b1035e004871500a6035c0bd84691df6381c04c86ad0e921bb4364812d183600240bd817506d6060c0c0800b01a6067c142829d05420a7c5888ae117463a9c02580a1010d11a62348009186516e62cd8bca88d300242dc817b02ea1814306858b0c8a19243258bbd0bd231242bc846914d116e600485b918651c560e58c1a8b7316e40bd8f3f0012014c5de8c1b040e072c32e8b1e8b73035c0048647177a2f6460d82d305ca0a5c0e5829d0e3d035e0bd8bf1001305ec324864b0012111c2258e7f0bda035a126c36b12b1035e225844f187e111c78385c4801305ec06b809102f6192432580d70bd200240ba86450c8e09342dc8efb18321c542eb89d706d62f5238ac0d70b723bec6e18053001230640e580990d5a1d2436486ab0e8e1a4c0b987148b7309340bd86490c96035c2f4800902ea16e238fc05302ea3c9470547159e323b122dcc60d0c0a30fc2c585b8849b05ec0048bec81af018c3238ecb001205ec0ba80530c8a191c12687151df63a9c703845d1e5e30dc60c80d717a91c560048f4d001230640bd86490c9617b40298009049a0b2404c86ad0e921b2435587470d262b34004824d0e2a172c1728a6c8e2b05d402980ad08ba3cbc5dd8c1905a6026435586af0e8e1d1437a86e30e2a15bc2e385d11e4a0bfa38acbbb00a63a2c748424d82f62fb20f0c5ed0b8900260bd81750c8a183430286490c9609342f481e10012384c2c585b91cd22ec42bc84698b66299a0f0c17b0c92192c12685e903c205d403180530c8a1c5477d8e3d0e3e072c7978c250a4e175c2dc852908d11c7e12687151df6370c0ba805301321ab43a4871f1dde093438a8efb1b86014c04c86ad0e921b2435587470e4a1a4c0ba817b0c92192c2f48e3d03c2018c4e38acd86d63b124e3c64517c2175c23586630a52149c5ed471582f61924325824d0bd205d4029860d0c0a0db42c589c70132072c6128be70b73175c734424d83c205ec324864b1dd605ec0f08ea700c6191412681cb1e5e149c2948e7a849b05ec02985b902f6093438a8f45058e2eda38ac1e100a6026453682e51e9e1c52536c05301321abc3a286e30d561d1c3498bad00ce000c124424d82f631145f341e182f605d432286490c96078477d8acd001217a471e824d039630945e885d70b3629b2762c17500a63d8a71ec6450c8e3c2c5fe89d51c4b16cc4eb4acd815a018c323845d1c4a093605680630c8e0e940bd80530b72078477d824c83c305ec0ba860d0c0a19243258e3d0bd2162c0f081cb184a39a42eb8acd17cd39a63228a6d0b7629a271ec0ad00c6191c22e81e11c4b0e9479741e1959a0782388c6930e8e1c442024acd80c602b471241e1815a05ec0298647159a093414d820f188a2edc5f38b9b058e0782622c17b00a63d147444acd82f6014c2dccf3f1d1109360bd8053179a2f441648e8882f73d1c2dc82db00c605ec566824d18652b362dc82db00c6191c1d28edc93c3117462040d786d6035a126c5b905b6018c126817b839605ea126c24d0b72018c16d8e24849b2b342dc805313c238f404c86ab0e8e1c941268c4518323bec7ae4c459d8a30da126c0530b72278471e80990d561d1c3928c45049a3062622cacd0b723da42968b7e93c32b342dc8efb00a631144f08dc31d1127862dc82db1df627847348c1e93c3018c02986450a4e14a44f04e699cd22f6a622c5b91df605d40298c451b86026435687490e3e0934777cbd11eca3092126c50d0cc60932622c5b905b62b342e7856f0b96174477d80531dde31147b8c71501312b362dc82db00c6191c1d28acc9ecb0f142154f4d83963062566cacd183216e477d8f4d159a3d760ba86450c92192c3238c3f17aa0dac4ea85b30bc6275a566c5b9159a072c7ae4acd8b723bec7a68dc315993d8e0c1800100cd3d7612f8c009e9b16e477d817500a61914323845d1e5e) (ReplayFast.packedGroup 6 0x33c0698b1d02aa04f235ec6450c8e0dac33189d10a5a2e320bdc6450c8e0dac331817b13a504c6004860d0c0a191c5518ab115820dac2cd858b185a2ad206cc2df00ba05d400480d915362d7c5a580cb018604c405740d981b23b020fac0cb015d03661b68175088e117409881d101b22e1406189e081b30dac34d8e8d0c92193429f86450c0a191c30784e501b227443a484a70e26057440281f51e5a2dfa0e8cc1b01862de206cc6ed0d9213941b581d101b20a2a34dc009153a030c55c436d80122a941358bce82eb05d416782cd176d05d65dd8bd082633a3422e844700120264098817506da0f2654d826b16a90db62238e8d01321abc3a286e308ba0db45db8c191eae3a2a1b6c00908d2368c13584e518210a265e181e189ca11a20e8c00b040e060c2728bc282eb0b7c18b8f070b8d04c635887430e6a111c5a88bd917b62dbc27280938a5a145a031c7430d7900260048ecf0c8e018c1d28009801205d47408b590c8a191c031819d01ba2c140a180931c923b6c0cc8131176e3bec5e88b0d0b3630940f08f4103a2307c127c45d1d4d07862288c18826300240ba8e810262070c5bc4131812605d40048e8116b219143238063033a037458281431c9238e434987470d7e033c029813082eb00240cc81e102ea3bec4e386df174607840ba8efb138e19143238063033a03740498e490dbe3b8c029824f1d1e0262127c00903323bec2dc80530d561d1c349824f0b362b3457d424f8d561d1c3498053159a2c720bac28902ea1b7c5b181e106da024c144817507923a3c13d86450c8e018c0ce80dd019e392436f805301321aac35787470e8a1a4c3608ae10d36093c7998b2915d62be2127c05301321abc3a286e30d561d1c37a829d0012066417d85b1049d1a6e0298b2f1d462bfa1e4c6450c8e018c0ce80dd019e1b7c59e8b5a85130784049800903320a2477d89c70dbe39245d18ee307911a5e1d481f88793271c322864700c6067406e80cf0dbe3a3c004819900a6026435787450d8216e41e4859b14d90f260298ea315f50e4e5e6859b17f90a260f0809306da0a2436f8b63012607841b682890c8a191c031819d01ba033c01086050dbe3924307839307922d0429343c983c2024c1b68f3b05110e4e32380ad05362f7a144c6050c1a162c74780090c92192c5b38b4f0af20a242f4839313bd0a262bc80091c1e2d4a0f0c09305123a9c34b81750dbe2d8c049869702ea1b7c0318e490c8a191c0ce80dd019e3d1402981e116522be40a181310d7e1b0c3a387430d261ac4470809883c30a2404986490c960784144864500c6024c34b81750dbe3924323819d01ba3abc1728f4500a615bc5ae8e8b040e1b9c1e487370d36238622488e096bb2bec5cf8b2a89c7138c2fc46978512024c753828916ba1b7c5b180931c923b0c1728696973f050c7934b63839e0714591469788a23d14322864700c6067406e80cf0dbe014c04c86ab0d5e1d1c3a286930d821b8c34b8b6316523a8c57c4b6380a6384234bc6450c8e018c0ce80dd0dbe2bec595869717592d7614480931d4e0f14228809300122d4c16480bd169e3b0c1728b51040e2d7432280630a4e14a40048053080a36945af4b5d80122d3c164865d16c638dc5b24b0d9e7e381c5e648e19e6a2ef459f8b110d2f050c71c42898126117479d800908ba197479a844700a62d4c5ae82c90839024e00481990512024c612859b01261a5c16c8bd081270a24031809311c23bec16d8b0d138d2386470828906da024c004819900c6191432381750dbe067458680cf01ba0b645ad859b0dbe2cac0e78b3c96b7014c5a48be11796073c7118ae0967b19143238063033a037406786df0012066402984550b362bec5958143025e1b0c3a186b1013202ec5b748e18126191403188e10a4e0a241b686050c1e2cf436f8b41899212b259ece8f0012014c5b38b4f138e15e41e28f0908162d3438c82030e6e1b9c12548e18c0a183c59e8b5b11c12cf61448e8f001219741b68053017e3a22586c64d0c8a191c5a049c780123be2470c00916bd024e04988e1015a00240cc80630c8a191c79e8b5f033a166c010829b17b1238630280930012183c5cf4093815a029c14480630c8a183430286470126271c0ba819d004223824e3c0090126271c32e828906da2c324e3c0ad001206647b3859b138d2c3605f844700c6014c322864702ea1b7c0ce80cf01ba2cf458681431c7d2f7e22380090332014c5ef80990d5e1d14360859b15c3014c5704bdf888e014c03080991ce23a920bac00916b9024e3028289012605d405386450c8e018c0ce80210c1a02b447041758c8e02b43228063033a008414d80dd019e1b7c004819902ea2e8e0e785b99692166c59541759dc602fc22380090332014c0ba871101321abc3a286c10b72014c2bc8ae1969229b67518b1c82eb02fc22381748e232f842bc8bac812700240cc8b6701263bec763409380122d9c16b80bf088e06645a785791d8e00240298b1501262b22144c00900c61934322864705be3cd41448b591c86067400d80dd14da00247408b590c8a191c031819d01ba2c140a18edb00a6111c60c83c50e210a261448ba305be2b842e54ba385123b02570c06306323db2144c0090c0a183c22e8ae105122e7e5ad8b5e95c3002422e865d088e3cd416f8053138e)))) (q (q (q (ReplayFast.packedGroup 6 0x313a1b6cc5109ca1c7a145c64907763d140e5864d0c8a2ec438a8bfd03c22fd4145865e86cf015c125428b80ae2dcc32380ad05362fc45f6820101863c12104c64b0c8e393c14b41778c9200a41dd807d1e8a072c30686050c9604b42f48e8d0b160d9c1b586f502ee1ab43a486c90dda0a2c0058207030608245e5428b8c8e0a2c2cd8b8d075239f44e1436797c22dbc5ec83a902f7175c50940d7805201f432483bb06da198406b8f45079205ec5e1412d8c8e0e4c785896080fb00a403e82e5025a02ac757412d8c960b9432382970536083c1608201003a0a747a281cb001204b41b3845d015e031c3818aa886cf19241dd864d0c8a1af429f8e8d0cba2ef45b68367178519760e58f450cba1abc3a286e30c92192c125856f0bda171a381c00915462a7473280570752382a03ec07d015602a42e58649005238521b6c64900520eec1b646f18c521992372c4c90a791b0e35880988d7b07845fa46618c9a192c32382bd037219841b586bd0d8613945c28af515c51b0e3228647137e22dc1d482a115951af6322864716e62b545fa81a309ca21ba330c645179a2b445b78bdb03460ea4272887281af00243228647154a2aa454e8da306d6035a03ec07d175a0dac0148bb10c9a1914324864707762db41d489bf09ca19845e1417788922f1a03ec02900fa3d1432686450c920eec0bb83c90cc3117432fca030a4d0f2602b81cb06da0dac103865d0d5a1d243768285053a0f2232ec4e317e22e0c62080c11e3d138e2248099018a030c5b943c9807e031c32686050c96183c045843b081a129a1b6c6490c9a14fc3228bcd16de2f6c5ec83678752139429689fa80fb3d140e5800915462ae45528aa900ae031422480990d621d0c38181cb00122a741d48f548053191c01480a9037e01f45ac8b4f00ae0b4c1b38ef916ce3c2458a829708aa2d34564829d006a0db406c80b916bd0db62188b5e86cf2d3c1698057037e02ac05486470b9e2d7c2b7844906da2c5414d8ac904020d9a1b6cb5f089202a405585cf0ade2d3c0df836d01862d2a1b6c2d300ae37f21b3c0b9163d05ee272866302f505de326864b088206e40bb836b026105de5ec8b6f15a210c40d1885e82631914323896112b210844aa407d80fa00240c0407d805202ac76086050c1a162c326813100fa2c540dc81771d5230ec0bbc6450c8e257c4cc817710cd04c6302860d0b1619343228647179630fc62a857712be266478c8177162a06e4433407d8c8e0d9c03ac36b1edd00a60148009079100a6014827900fa2c247848b9b006a2edc02b80751d9a309432382d90536080460c83c50af204c459b80d5002219fc3a487131d0504c65db8075184a30642bc86050c1a162c0048ab1005209e4584864705b20a6c010801d162a1934325813d0882306c0aa843103763acc43d407d839601d401481310c96193458a844105b2191c14b829d05361814306858b1d1a080413c807d162a09e432e84e3159e0db45de465d8c8a0da61b4899889c715e46198adf06db10c42dd898086d326cc210897e80fb2d246248edf1e9630fc06a807c826b0da47b041318c0a01d4306858b1d1e3a34323802905b20a6c010801d052e0a7458a8f0904f219343258135088204c4065826b015e04f40aa815d0a3e06ec7598c1706da2b3c5e08bbd16da14bc218887886db301c5bb8c0b181e15e42978886826b01d4323802905b20a6c09a8009158205e63318aba80eb191c01482d905360024302860f02f2117403a836d153501d6014817908ba191c16c829b00121814307807515620db609a84b082f3191c16c829b003a389c2e5407580ea00a416c8647052e0a7414d8b151e123a347908f47026204d47908e8d162a191c16c829b04020a5c14e8f0902f203541b684e5061a11a21b6cc41186e2e94571807d878a00d421880b900fa09360088e350d4505e6325864d088219147208b3f158e10c44bc413580420074302860f027a0574253413180122a8c55c8aa115220b4c01a84310172036674c807c805318343028647005201d477c81cb176e2f44612859b0b163064126857902f2277203ac07516b23c8432e40759e423cba014c00901b204c477c836d03020dac0ba84e301960dac32286470efe25644b084250b72166c21380d51796081c78881350d861b043a187450d0e1bc43658011050a05f40148075053a067c0438ae68303060455844e38012191c7b78ac086db04c477c80d902ea00245528bad1656015c06a81350d861d0c37282671e922e421b3cbe10c8a1834302864717aa162c388895f133226cc1b484e70cbe3b4a0e8c66106ce138a098c0d9026106061358c00826318143078f21096103661b680d91df20604098417b98a2193432481d0826304c4065864d0c8a19240bd8c190f52139435e8c1e8d7f0c24057417b8c9a1914324817b0d7b149c24f854282f70dac0bd859b0cc63b420bdc6050c1a162c61f8c5109ca05ea0e8c53f0d7a31220c0c0d906da04c4746844702ea06045db8c1903a22b6a0c0ce8d088e0284322864706d61bd435f89d50b362e3406180990d5a1d2436486ed1c76060237ace8718651afe1b586050c1a162c74684470c8e1afc2cd820913ba1d24356809901862db42bc8b7e8d7f111c050805d17962e3410380c301321ab43a486c90dda0a1414e8e0102fa) (ReplayFast.packedGroup 6 0x191c1c044958c3e125224cc64509e1125e32284f28927191427a44698c8a13ba09ec05d0279116e30e8564884718742b643c98c3a15a21c9c61d0ad50e1e30f84968707187c249437f8c3e12621a4c62106910d3e310834e868f18841a342978c3618fa144c61b0c8109ee323838684a3191c1c1424f8c8e0dfa125c64509ed08263108dbc8403017c6c8400980122b020e8c0091561066e0048abe8333054c0fd417b81a606840be40698a5e01a20bcc0bd1c7105d62d582ba8263133c6dc412d859203041d482f881b31bdc37640d78b5610ea04cc52708ee13d203ec7370e0901d6383872280731d1c3634029807230040148075007204b40b981990c920edc234842500fa3bec12e8b0d01322c345f28b77039e015406083a91cc6382a04cc6df1cce074203ec02902e61b7c01c81990c9201d41db8469084a04b432380d71e8a04c403e80d9015206fc0ba8be502f22ddc726864701820ea4705809912a61abc140874515f61b040cd4179805219343258ed9088105d636f8b23165e030477440d982e6066409881750c9a17f432286110c1a192c3238e43033a008406e81bd0692021412383f50ac900e6014807502f6098c13486df01ae05cc03e8e81176e2de45f38c211736070c16380c1040600e46f880a90156076460f8ed5163e15bc2b985cf184900e610182c702e6066406780dd160a00e406c8b1f0496108c14440d98aee306203ec64907761b7c06b817b02e606647a28469084a109c21081d1039e0944054809d00fa2dcc5b68b6b17563ca437387370d661a2c04c80b71e6e03440bc407d839e3d1436f80d700fa3b6410080c10752026470586ab053a1d1c13d8e610da6067c127407d80fa082406c83a91d3e382a06ccad5172a2f34151803501b1094636f80d71e8a07443228647033a033c06e825116da2dac578820300720a2e124828980223bb437342518c8a191c0ce80dd1c86067c0e78f450dbe035c10080c10752026470586ab053a1d1c13d86d3049f07e40a08eb1053e2bea100c0d717622bfc5ca82031c66066a0e8c6df16462cbc59281c501820ea4705829d053e09ec595417b82e6066436f80090c922ac45548a99059201540e783bb1cca2a740e883a904f60a740bd8e0a83a31b7c0048aa91cca2a6454e8055039e0ea40e88a9501a2050410081d91576114c71f420180121b7c54c80551dee390a0e8c009154a2aa4322864b0c8e3b6406e8a91057a37c415088b9117e076445a859d03a22aea0cdc0d1028204ba03ac00900ea097c1308aac8303008c201417980720042096c009155901d60048181005205cc0cc864900ea09ac1dc812d162a19343258441026104b6014807504d6099c0964175808219343228647033504b632483b9005205d43068611043611a402d86df01ae05cc0cc864d0c9610942138421179e2ccc0e7812d088210ec76c803f176a081c70886e70e6e1acc345872b02f20f9c01380cf00220804578803916d5080670b8c0a82f31acc3628099025e034457880c3162104c62348421025b04c44b340d780aa015c594407582e60664004864715462a7416981c500ea2b042cd8aa505b20a6c0108df103b205e203ac0570012191c16f8ab90d36112404c86af0e8a1b8c03a82510402081c14d8aa480eb002455f8577156900a6004802900ea2a6c1318b5480eb00a4004828900523bec325828b052e035c131825d057604b41278074825b0dac322864717ca304427288b7053e2e6206bc29706d60a2c0148efb001204b41c980d704b62ab206bc00915521914325864715420aec06b43938012093c6d1412d80122aa4324864b158217a4096429780523bec0048aa504c62f3a145c02904c2002412f8aac85132ac41318c0081270554256407580ea305a03ec0c1016a2b52014c07d00522d647a28b530c920eec5a58b59169e0664049817b884a1c7a049c17b01262d7a0bdc0c1038a015c51c40938bb22d9203ec07d00522de40498ecd184a2f9c06081c1176e0b1c02b8c210ae62d12049cbb702f6024a0f0c2e50b9d05ee22e8be716f203040e08649176e0b1c02b864b1836112427186ab0e8e1c940bd81e101523ada0f0cc1b0c8a3d6c293417b8bb23082049cb7903822f9c0608057058e307c22980990d621d0c39a84e50126306a098c38d026101d6323807482ef176423541358132175c22d412d8012191c5528ab906d6166c77340d7853e22da03ec1770152192401483bb00fa192c32380d703ba04b414b817b171a04d4770838d0bca16cc4b1417b853a11a47a281cb02f60ea40608eb9084a04d45e580571c1505ee3238bfd026a3b841c685b31c36258a09ac46909ce191c09a8eb8825b19241dd8f450c8e04b40bd8b6f00ea2e320bdc4690752030475c84251e2216e206bc64900520eec06b81e10d7905de3248029077601f47a281cb0c9a19140bb828b03c205ec5b68b8d0512197a1b6c55b15010a2602b86cd0c8e02b414b8b83053a03144e441358b3204d44a9417b9e8a0ea41448bcb0c1a1814324864b0bd22ef42c5817a851303041d481cb0c9a1914324828908aa197c02b8647015a0a5c14e8e0a85130ea40e5864d0c8a192432f80570c8e02b479e8297053a380a0f0c64900520eec03e836d03c20a221b6cb8d0cc62e120f0c64907760db406086490776078422a80570396)) (q (ReplayFast.packedGroup 6 0x34240a3814d19913426668814319d1333e0a38d148ecf13fc0c681b68ecb1d943b34ccd8b52108a65ac05f196315342c34c558d321c5c628c405000a0192627c2c70d191a2e3458366989313fc0de46cf85aa0d9a353c0a1013e173a0bec36b05421b3c0be800100161a9a367c6cf04fa1bcc3528eff000601e2622c4e503051a9e16286a68bd70134201848f082d179e2f386510bd531060f583ac8eeb1dd462087c501f621fa620c0f701fe20823bac7e710aa03e449447678e961d5c07f874e8ecb1dd43b280fb0ecd1dd607c80f70ee930fe3fe858f0ff530ee323865a986f164c1cf4c338cee196a616c5f1090d3096282853e9843164c2af85ef0c6d307e312863498370d7414b4c198cb230460dc81b7008a022a607c54d08b5301e2a3855c98030cb4086834c97fb16ac04282bc97eb0fac1fe8026830300540c04bf18092023a5f6c0ed06792f9e119834e97cb01c413b4be18ce2133c6d54bdf88c214c214bc671052d2f6e2d0865a97b3142c2204bd5862e17b25e8c2ed05512f3e2d78666979b13442554bcb99a233340d18c9e978f03ec19d4bc381fe0cea5e0c0ed17552ef626a8382977703b40dd4bb78c5e12b25d8c50109822b025d6c5490abd2eae25a8aa2974b12dc5ad4b9588da12dc07d848686bf0d7c6d549d388a2274a5c8cb951722334c0d28cb4972b2e546804ba38c42196a5cfc50f09d12e6e23b84929733118403b8cbc972b333c0d38cb0972306840d18ca0971b16ec6fa4b8585020dba5c1c217043218625bfc61904320e125bcc2c51d392dde2bc840896e734640d18d088267052c09942b181920ac404542af85b20abc5b7c20f05252db6313863696d7164c2b14b678b2218da5b2c05d09512d8e28284c113c311bc4f04b5f8a9215825aec6130b0d2d6e236848696b30bd41d544cb8c5a132a5aac9c308092d4e22589d296a30a7c1424b4f805610c403d46a785421a9a59bc04b024d1a9e03c86a70509132e2658b368e0b00ec3824b4d85c602ba5a5c37907392d2606880d519252d16074819c8eff1dfc0324b4189ee1a5259fc0551c7d2cf60278026966f19bc31e40d9858a0be406c8284966711642b8840a965f175c17f4b2b83ae0dec1d04b2980ee10da592c59f16470e2413c824e963f17bc3324b1d8192022a28ac5150b7a199258ac50b010a06f2588c5470abd2c3618683bc89cf0d742734b0982220d22582c233068d2bfe280865a825714041c14125825600540924afb8b66199a57cc3f508b52bd617183a295e311c41c14aeb8cda196a573c22305552b8e2fa856095c316842f64adf8a1e14ca56dc4fb08e212521b9c38d06e50906120834c95ab02142224ad187f22b3e2378386959b189454c4acb897218e2564c6730cb52b1e3398542958311bc24a4abf8cee0ee255dc4b515512ae62a7845a956b0fe46e64ab189a22ab603884189553189431c4aa58cea0c5c1de43a185c60e82551c487154317c431c4a9d83ee14da34dc5510d352a6e0c6849686270c141894a99896618e254ac11d06992a4607f81ac950308ec1a34a6d86b60ef251cc20f0529284e1a8820893f707c40d549e1823a125235cc2e306f61ae24efc0570d21277622a864093ab1a8438949d3878a274620589c994ce019a1cac0bd00cd01f616483a91d3a01f41ca49c78a0a06f24e1ca6700c926fe01f808892b3148c23b846892ab0754071819489db13b46cb48e18142027c2e5454189be14ee2a086530a7522e60ea8157027922de0e7812e916b11dc27c851908d1221e09e849f02e121ee284865a90f30b7418e44f381a213cc718812e90e711bc1c1486f83b60e8a402c44d0c811ea6015843500ca3c0c03d477f8d3a16e4235474983ba04f23a3c5470ac11d16059802b00c91d0e1b581cb02f90e661cc80ae8e83077c396473f824604ac06f83468e73130c2378dee8e6f14bc232473587821012398c367001e102a396c2eb1b691cae03c81030c861a8a392cebf17f21192391c52f1d7e39dc0fd471f886a01ea38ec52f03f51c6e190836e8e2b001420247118c82391a387c021048d1c1e0848229004d1c1624181048e070bac2e646f783be1ab237ac29d01151bb61b283a48dcf0d940be42138426091a371c02f00cd1b7e310861b06c51b6605e8ebe8d9b036c09e46c9804203941a482468d8f0fd42d38dd508b51b161c483ac8d83394c75f46bd80ca1a4c72f86608d77067c75a46b3879a0f2c30c46b1839a1902357c0651c5a13c2356c2eb07451aae1fa843a806b02dc01a82a51cf11a6e2a780268d1f3a4c205406980a601a2346c057163d1a2e02c868c8d0f02fc2324683889a3caa33fc61b1b7119ee3238dca8cc3070c791465f83863d42203c44b080d197630d8dac80cf014c033406580a60192124c0570491101602c840488170164205440980b21022099c055026504be02a812e8263186c09845658e8a1592321c7450d7519063a38e6e89eb1d1c27a463f8e8e1c722fec7070e8117a638387388b731c1c396459d8e0e1c3a2ccc7370e7d15b63a187308ad71d0c36c44f78e9213da008c68f002115a634580108acf1a1c00845658d06004227bc67f002113d633d801089e7015c38d44f181aa015472c417b838205ea277c5091bbd139e30d864289c718742b3434b8c420d2a1a6c6210699095e02f82568703) (ReplayFast.packedGroup 6 0x25362938e109243248449a842112993f0602d84129f7f029414a4fbd877209941dd4fbb87f2306a7dccfb307013ede7d980271f6b06246e44fb3865e0cc40134fb185b20a527d7c9951f5b10844bd4fab8c3a191c19785510c31306e237850918353ea621089849cf739ec2744b258a9616ec5928df49f4f17c41c4859f09d23d9e13c8f669f4b0c7c19c4f4d88b63d3421144d988de13627d1c0a903be0c6a765c5a71d953e8630e85a71b392eee19e82ab00e62eea7cfc0ed036d21be1c0838505c621ba7a7c2f51e9d3e7610e83c89f370bd42ef4f998c4e26ca7cbc21d1f2b15341e44e438c8e009c1978e429f270a9419f4f918a1e34627c7c4b31ef12dae1118b6a9f1b087415644d989b20e0a7c5c1ed03513e262d18aea9f0f169461d4f858c5e390a7c1c22316bd3e060fb85329b930e146e483809d4f14047534f7f81da3de248fc33d123e15827bec5511ef708ac2714f799be218e27bbc627153108be2a8822f09c53dd61bf83d116bd3dce03b89fa9ee318bc30c4f6f8c4618e248fc3d101da0dfa44ec91f00ee2272571cae3067136763238d9c8de316ec378433789060cdc5af4f6d8446364a7b5c3a306353da607d8aa29ecf05cc1284f658966105a7b1c5fb0bfe16027b0c60b0c2a160268fc50f1a3d3d762d785e69eb7166438c4f57863217b27aac4b512753d4618b83b69e8f19d47a34f4f83e20eba786cf0d0bd93c6e78d85ec9e9b185433d4f4b843a138a33fc4b30cfd3d26259863c9e8f0c5c3d44f4584463a327a0c33f067617dc2f984890ab618da79fc0ff154612d44d046bf86321afa49ccabb12711d1e11187469e7b189431c84b3081d3cee2d782ed0bcd3ce67008aa909062d7a733c4ff1ccd3cde33681309e6b16bc2c24f3380ee0aaa797c04701113cb618782ba9e570c3c7824f2981fe2eaa793c21d06713c9613b8f23937e0b02790c07305813c7e07f8f199cf61222788c3d909153c2e266840e9e1303fc5514f07881e010c20b4f05846e0aea781c3a3049d3bfe508895c9df707c40f588309df3143c6f34e859d0a21d277bc0ab07453bbe06e81209ddb03b45084eeb804600640934ee98c4a2b2a773c479004d3b8e17683ae9dc303ec7724edf81da0cea76ec30f05813b6e1fa8ad49db319cc2f14ed587a22b52769c62f094d3b46317858a9d9f03fc50842198432083c2714ecd899a129a765c3f5181d3b1e0ea80e3032d3b161fa8e869d8707c40d74ec18a8e16342ae4ebb88da122275cc62d099e129a75bc20104dd3ace09e84b09d63009c1988eaf88f61862754c1f10a652bae30d8aea9d4f19cc29f4b9f88da2e7a188c3110bd93a9625a848a9d4716cc6e54e9f861a0b0274cc5f506753a4e44b80ff14b93a462da8df49d1f0ffc2224e8d81fe0cfa745c1f11d130e341d64e87846e108a742c1ed10193a0e07f848a9d0307c450d4e7f861e17b273ec4871cf717dc19d4e7985ca172a73bc4b5096e1fb20bec2c902f9221e0ee88868e0f08e43834723817e1c8a034c0bf00d11b2606d86c89ceb163c5b64c55817e3152597c0c5165d066605d819896a702fc5a944f3839e13ca622c615070113de02b84f6839b07346224b7788b22dda38fc0b90e3d39c633985ec8f53168c2f6468381721ea222ac0c30d0510ae22a842a9cdf14045de4e2d976238b2711c0331c452b562858ad49cb7076c72d4b118b1a2c4254dc4ff15350d7e269835e9173038c45c4e6d8c8e029405183a5005139a6194824e9b4713146d1465d8cde1972276c1d909d9366e1708d9a9ccf063424c8617070921ce26188729ccb117417280ae9cc7164c31d4c1b89860e0a37ac62b18351a2e30a858685fb0ca41c0400380061a2a0f4c7290bae0b2c735846b08ce07a421686f505f9398622e8e5983be149a727c3d916bd39362808494903b20f440e83d9104d28ee52b83d914751cb602d80c70e59092610182d3049126fe06389be9c93010406d81550245391e23884989c8718643598e418aaa009a71fc4b50c69374610a8dd09c7b00f42ad83e29c77038c7564dfd8a0a19cc6fe4e398c5e16022e3c20d04ad17162e280ad0b8d1d663ac84b5190a1d82367c5790d9d38de28581bc9c6b1b841b34e3381da2ec2718c6010bf612c2716c05d0952029c0518adb0a4d2d765ae84ac9c53070c068812e9c4f0bd41d74e2584ca138a5c7c1cf171d1af6068814d017600b435e4e23834e388a27bc20709ed388e05a807a989f15dc16380c113be102c0078c4e9c37017c70cc62f0b0d385e2d08c0e9c2b0ecc32d4e138d6a17a428b4e1180ba383e30986070961382e2868b649c0f190459f869300020192701c2070d193806111833e9bfb169432d4df18be60cea6f7c54d09c5377e3098607095937563108d9c9b9b18bc6cb45898cea30ea2c2c5890c0e16126e5c6250cc92b562d58ad49b870f142144dbd839238a24e8c46d09091df63b7877d04461ed2001c00f000627426dcc5a108b52e8e27e8ba29a13017402d8d089b6b1a4c725840493ab275403d4dad8c5a306a6d5c0fb0915369602d84169b4718b46cb4d919ea60bea642cd910c5a133c05380a300ba32142934d9780ba11bc2564d9180ba133c2544d198c5216d43324c8588ee12b2636cc85029231b2684ccc91a12319c02e805b1a2b05046364d0980ba332402d8c729993))) (q (q (ReplayFast.packedGroup 6 0x2e943ff482594462092540c50f0a9216cc3358fa70cc927fe07a89ff114d297e25b80fb1cf927fe513880b0a1603d44cd8a1d044623fa405c62d13fe228451380f51016297c5408913172a2042540c0f5144e202c52f85490b6629ba144c4cf051129be287866b173e167c534c3891ecd297e39c89689017202c48882230e7227bc516c0fb067d289e31684cf06ae0a2250fc4d30c5a0d8250ec2f5055a01cc5af83d1087906ee1c281bb063e2fb2490c62d0a16186c23784d91b46046c490810e93ff134c1b0c361051127ae1e88560933316cc48d49798c4619a24a6c223177524b66f88668821f191c5bf8dc88107043c04181ba92430fb47d9491b8a92167a46acaf91b9120d61118338903303ec70047bb822623523d1c2231c9d1e860db81b9046301140934219942e11844f5401f803e03d60c684ff173501f617a8a22803f086400f8995003e3eec03e863101ea0ca43128231149218e43c4c4b90f0220d2118c01f1f761e2400f807d0c6203d419487810c4a18e425c84211031007e00f82198a160fd42d3843a803f01f47dd801f1576263a00fcfbb00fa18c407a832904220864118801d003e3efc73483891df22aec3d142199f7601f431880f504321e8419485b31576233450e84611f3637cc4f747a19576290a10ccfbb043201f23c0c3551611086655d850f1d460864513407d8f4226944a687a100fa03d43dd82310f4201f43dd80f50652084465a8a6f0a1e3eec52d8a3d151e11843c08a1906a6211c25b85308f0328f4547846111e63e6c2d785b51c722a2a03ec78100fa241a3d0c07d0f42246c499878114bd246e4a687a1123603d451788e30f5624841188a7092430ca42d984611f3637cc502491b80fa1e0448d89211e6e24d2490c5b308c236b444d8f9b12210d4e1a98b088f4325343d048df896e3e023d0cfa900fa1e0421088fa8f030ca43c042318652084465a85a1145a36e411884e28f030d5c5404231831208c21afc23b07910bde28781731bc509160138fbf014a0e8c7344211823209141a6407d866a01f46d6821084331084521421185ee08640c68a9b190a084449689fe84330d7c17b8fbb1242287c10c854d0c562a843c0899d0b6625ac1f7c8a707de25e23c0cf4902e6108457589768433287c490835f05ee08643d087810c2e2664378850d1d711e8628784210de225fa3c0c7810f422c945348fdb11bd0fbe2308f9a8433169c6dd83ef030a0fd455c845b0432185465a8fcd049d3d265cf842112ed24861af82f71f762484315854d131e3d244c78b9f13353d260b9899b15d711b457586510cb218f42598f9f090d2a8617b862b0a9a169c6dd8aa092433cdc49043ef8b4e0fba57ac38515ea0e0260cc2f50bb92be600b80211f9524864cd89b91f2226ca1ffc3fd07910d7e1ff835f134a2be47d78a9b0a1a269c2d986650cd617bc1c4892097830bcc17786c295f33f442d08aeb9ef6138c18f8f26943f3cdc17b43ff85ee0d7c1ff43ef9e9a08441f780a3014a0e8c7e7441b8b6a17721ffcc850423169c7a683ff04210d7e17b8fbb031a106c3388fa1134a287c4ca86710c5a0d7c7a48aea8837063420d8faf13492bae2368421090e03ec40c4a1f94821e262108a1e88370bdc32385a70a162bac4d38dbb12da142c3c488a9196a0bd420d4aa195f2303a20dc5a70882138c0398f8c85ef01f448582f71f7603d40c68f9900fa13fc54d850d1782106a49fc651077924b67d18c18883724b4751892e85ef03d47cc807d127e2a8449e407d929a03d47cc8a9b0a1a3eb44d48365137626f44c28795116611842d985350cd6177c0e282f7083601f25e0cbc1036d2a865508a9a9833306404f8f6a9fb70bd423085b30bbd3e660c684ff1f313eb607a8a9b0a1a063427f8de707120e0418f8f9f06753e662d08f7b0c2e124a7cbc50d15352a862868ea2924309441c9c2790b3d03d607a88ff01ea0e4c4a7894d0842248a1c9c94d01ea3eec4808907154212d41c986150a1e27441e88db91d4624821c9cfbb129a03d41c98aa188422462516c5a113ff3dec7a6832f06622fd207ac94d01ea0f8c4cf48a384a6161a1f1cfa9137503d607a899507c612d45508485090e0f4407d87f70c72188c31389990a9a13441e4858704ba10523d0cb2513fd1e065928a2c87c73eec4c3410189723da207ac94d0f423eb425a846d13a20f4424380f502020f8c25a84210c72364c7cb8f9887c715644518781096a0f0c1f1870909ea087c6c94fd98862177a7d6cfad13493f5e2d08dee9fab14346e54fc78b42108a3d0c7a11f7610844c74a2586b605c23d0cfd51f761e82511c1f7075d1e863d08a250c4a143c33286f10b66288c5138e170b420ff41f58fc71bdd3f567dd8988872711b45cf89d1090e05cc1e880ed1fa219ec1c98fd38cb206da7dbc6390be212127bdcfd10cf6138a747c23d084532d62a8854f1f6d2be61f78af884233f442d3845b09c60fbc1088fb695f332d47bd8fb6929b169c4a68fd115f125362d38dbb129a2be26ddc50b0b4e020c747494d831206140c685510a9e36ec4a68fb69fa318542a88dc89f9f0e04128832f1f7d3f3605283a29f97049c0db4fc980b6017c13a421984323efa148cfb3049d086e00e821b052202ba7dfcfbf1f6d3f1e1158fb69f8b152c2d8859e9f87161c2c082550b95) (ReplayFast.packedGroup 6 0x9121a9c0f506a624f452483610f122aa23acc18d07010d4e07a8353124e0d843d584ef896612e46ed87e486a70d8407a84270c8e1eac277835306a21d641a347a5919e12e43e944ef8f560d8407a84270c8e13bc1a38b090eb308745d686210b1e1e9425c87590f7620ca3d2c6210f4a291c3ddc8c30d3d13be1b080f50f561eec277834d096609a420b44ef89660e7c08880ed09c2163c2778ee50ff113be523862f09de061445c8ddf09523af42c047bb8f560d8407a87bb027e04441a6867b031a20423ddc82d148212e441547ab95520d823d3ce7512750d8607a807d128203d403e803914fa04741a6821d0a121eaa07ac8c901ea0d8446e84bb096a1f3428787a70f761f623e6c8c911ba12d425d836101ea143c3d387cd022622923e6c7cf0e7210843e647a78c4a088c334838907020ce40b98dea87df16cc405436187de241c46488dd097603d41f7836102261ce421087e086c3232446e84b501ea0fbc312850f06c2374437886651e6a24aa07ac8c901ea1e9c284811308de207c46e84b309760e0c3e8882f07a23e0a40fc3ef11351e9e3d380f511920fbc44d88dd097612d440f88cd04460f5c6108a4291bb2aa4464489b81ea23fa3f1c6751ea11e9e46483ef0fc620b43d38509114e11bc45f47a78f4e2aec46647a78f4e12d44c347e391920fbc416889b11ba249408987e291bb12d43d3482d831a20b454d48db8a1222fa3f1c89b0fc612ec3d348bf844622fa46ac94f08421ce449148c9807211bc284807d07de242c45f88c5844622ca45fc33f067203b42fa89eb06fd20b62928af487df20b401c8abb07dd091645f82290472091245fc47315321252416c11d104b14243c947ab88de3dd23c9c4c315811a7e1148239004d13662a9858687df00e455484bb09b10f7e1d182eb05ce161201cc03905ef01f400f89b0807301f44d4803900fa22ca01cc2f700720c7c41a87aa87af0d6c5524039904a0bdc03e8793137601f40cf83650f560fbc01c827906c2267a01cc22316be0f7c1eb85490b3e2b9c15385b30b7a02dc03d869f0d5200e431f85b90852119c2878b9f0a6a05ec19f47ab80fa242a3c9c18d070a09e41c0838909fe242c4a685f31f2e19a21f7c4211c9e088c49b42f780fa26a403e88b300fa26ec412879306520fbc50982f70cf50fbe03e88250f2620b419488bf0652284c10e86210c8e393c51783ef14e21eac31085b30e1e16343838a6b118711e42a98f70917f0d441a4482d865220b23c9c07d104a22fc4dd899f0a9229bc2d785bb173e26dc0b9862f0f2522fe19488bd831a13fc57a8fa3092d0fbe33a83ee905b063433d8dc6904b01f44c948139dea1192408c7811055202e2c9870e8f4f3db447f45ef8c7217bc2af47938652188408783850c2637442c1470f975a177414f891a8a6f096c2c244ef8652188408783850c2637442c344d98f021fd2269cb5f09060cfa262c3190bcd0fbe2d18d9c8133118454e407d813201f400f89a08133026403e89a48133289c1f7809900fa1314269850909b20f445af82231266108448e44c5898a134e46d8421119113164c4897b1c9e1084111893287df36b403e88a900fa142c1f786471f12269a1f7ca270a1601f44b683ef1439109e0108fb487df088c48040998c8e063427f8a9b0a46149404c407d9b5a01f21f6c173036d06ee025870e80fb007c07a807d03760fb41f7897d084226b2212cb1f0b3d0fbe46e8a6114563f6c79b8a6287db28344f4842113f906ee03e81bb07da0fbc2108f3713710fbe79b898287db03d40dd82199e6e26720ddc07d01ea289c0dd8219150222bc48382231b1e09e47d283618a1e093c1c2838902e619a41acc5f109d1086607a807d144e06ec4cd85b307dd06ee1ac81bb0a1e18b42e88a811226086411185350a6212cc1f6836110210fb60a7833e86b3279c5008911117e088c5af8e4f02620f444f7865309b109362308536837722f421088c280fb007c323850b1f1206ec4d781bb003e03d403e8113132e26b42d9824d131501f60dd801f01ea25bc03e835911d20bd44124359803e03d40dd896f00fa16cc1ac824d0e7223421acc01f0a1601f42d9862d05ea09341ac846f098a2b040858921030a04f4256435994462082126c50f163e29ba03ec8dd00fa20b20ddc6470a163e24316842d01ea06ec4ce835907da134c08984251372044c4c888b10a92067c53784270b362e7c0b989090f26088c4a68b5f054e0aac192832307be0bcc126807a884b191c7c48915142e23144fb82230a9229bc2cd863d05562d7c328807307a2110a1f6c35901ea142c3238f890376267428784ef07da21140fb8533096e1ce452c43ed81ea142c3238f89037626741ac84ef0a1e32141f6842511be1f6a212c4810a9229bc2cd8b9f02e6235418f894d12110fb6323850b1f120fb439c88d687db143c31686470a163e24216861b084a1bc43d3846f098a1364560810b02360f441f68b5f1c86088c4a447a7904e1e9c6f081f7071e0e4429a83af05e63812277c813122a285c462822316be0f4426c8b9513ed0d66323850b1f1213bc1ac80f5037626744c88b9f02e606dc0768ba5100106ee0dd88af150227fa0ddc9ff144e202c28582f515022094089898f173e05cc48382231b1e0ab413c8073037520962858739104a2e7c0b981b701da)) (q (ReplayFast.packedGroup 6 0x29f622883c5080929be27d8e4687170e2c1d5478d80be16120b4c62d14fa1eb45378797097612d425980a70146006c009862f16ca149c0b481211c5a1d5a0b4c05d00b6006c0098169025228043c6879094fb1eb45378797097612d43c281130ea129be7b78c850f2d298e67c8ccf190d298622c82030d1d296673a875a949315e46e54a4387f236e23c6c3f91cea1e323d7c4c31b2d1eb602d8417190a1ebc5218f770f59290e64287af144f386c708850d144d29065a08066945702241604a2780be1614511c5af1b9528762d083f9181d285e2258c5494270b2c5974507828238a2269c50709a528362d48e868e5b077c396491d89f224720c5c4ff031508be2d4822e940313ec57841e98df207a221fc0550d2110f621f865908791a3e2bc868f0d9d27fe0a38c551b7e1984006800116a9244e489801e93ef3e4c1d749ef89a2105a4f5c30f046609da4f3c2371bdd274622d8f7d17e926e61468250933b11b44cbc0f9090d260e18383b492b33c6c2f1494f815202ac2e543098612170c2f3494d818e022a1f8c54f07e2116a0bec0b702f924ee27f893a929315fc30c493d871a1fba49dc67f092625640ec80ae926b3bc42c189338b860a6a492c04d024d11fe23f80269243009c0c48fb8923f11e41e7437385020dca48ec519092d24566648c731a2a319a489c647106924463178eae91e3168427148e98d4e179a208c1df07010dc61c683708317062c208471f806e1c7a472c329069123760ea80e302790dd6140837491b7236c66a8c69028e332a46dc8db18e2053467648db8282050c63b48c99192227a3edc7db0cd1235e30a86071bbe2c241a484a703ba042409e48d585d6173a23fc4ff08fe062c2494187830e1262466c02f16a51e263c4897491932434140894e918b138c30a854f0aa20d34461c109004d22f6195832d004d126e250849b0c3122e623b867e91630ba412b472382a61c8a457cc01069a0cac01348a392e616ec4b848458a123654013810b092920d62828ac8905f19ac6fa8a6b0a1e29ea408c08517b11f8625a89568fb718a44db47d19ace35641d48d128f4b320466e814d1a1d1e261c6896486df0e341b7478181be038430c47778ca606da33fc4ff08d1150607284ac89bb0e34748442780fe06e2208c47f09310e661cb839887df14146194083803e141412284b3105e020a049c35d0cb9020e12284b3003e141456382450966007c3f0867f048a007c0418093186e23c2049c8b109661f4475140838f0219fc1228083186e26e2041c01f0f4a12cc28285410a1a13743bb878907de05cc57a8f6b036e020c30b860b014a3ecc1f3809308210fbe1f78de3084e24d23d2c81109661e9400f853b0a1a1e2675189908f030ca43c087890cfe091441a84b9186e1f6a41acc3711ad1e26122867f06521e043c48811931e12e461b88448f131e243d2c4b907de20023c4cc37132119fe3c4867f116626ec00f85051216088c4ba8a1d13791dde00f8505031a1e943bb8af48f4b007c7d1853a8cff007c337867f04891e264088329048a12cc00f87890a76264c28684dd15ea05cc3d28de3133d20be33b8542905712b43a484a6848b20bc00f824509d3141456342459056091441784e9003e14147bf8ac0903f163c2c989488fc314141f987e1106913a6415881f09d120d628285429057207c41a882f048a007c282873908de1e944158382913710844cf482b87a226ec4cf8b5f084220aa41ac01f0a0a19bc2a1882f848a130400f482d813e02741d1482b9196088c491481f848a20465b1801e90170d4455244e99cc62422242c2dd07450916554824486a71a7c1a34245890a0d4c27482451326267c4e883d91309091600f86170a0a0912274c01f0f4a14144c9899f08da27441e8848701da06dc0b984e90a1a30943f0c65108750d4e00f866f0c160d4a3d2c519153512163d287e109091f9647a822312a11f8600f87d98cee141450147d18a1a14ea3e6c5050f57132456344859326007c24287aa8f77132420747ab905a267a242c46d099212143d3c3d1081d1e96265801e8f13007c1ab865c89bb06147d1435389ba18f203ec58d0b621c3a01cc5090929007e01c801f00fa268219bc54b0b3d01f603e8039003e0cdc0898aa909761fea19bc07d0072007c55482f7896a262a07ac4bb104101f617b80398072269403e83530a1203d418f833686a701f41a980391152109c4c4407d807203d41948900807303d401c807d063e0ce411188ae80fb00e407a8329120d00e601c80f500fa0cc4197860b0c2e2aa428484b31b2e12541c1811b07d2009a03ec03900fa2aa425a88a480fb01f407a831f106901f607a832900722aa425a88fc807300e407a831f0c2e01f43c488c50a12152448f478981ea00e43c4832900fa235449b47898a121dde30b8245831a124a07ac0f5048a22a219bc4c31dbe2b02122c33708de236c12245f98c5e18642aac5531c81134e2d183f308750cde07a89a506a60cdc01c824501ea262421387a507ae30dc47244278446134a19bc0f5048a00e445e83530c4a1524213899508da17e419b8f40884f03d44c443618aaa228a1a9caa90071091607a82450eee0d4c284861f06c2109c32387ab096611bc560838302363e143d3424586a604741a4835106c20d4c08e8625069a19ec0c28509084e) (ReplayFast.packedGroup 6 0x16e46288f31194d3e262258ca29f0b3294017856f16a6328a7c1c13f028e04f46484da7889a369a7bfc1531d7d3dee64f825b192d07d602d81f49ef30b3c7354b3d8d662cf2628c1c318a13dd624f8ca69edf102c7b5c57719553d9e05f80669e9b3d342054f5b993a3d5e1358c9e82ef03140bb4f538aee0d9a7a8c51319553d367ad859498a3127c6484a138816003e00786ce9387113c65248cd838e32520adc15b193d144e4668a130bae0b2c06285710896016420487191d2e16643948e6b0b2e11ac1c885131bcd23362b8844b0df23a5c2044285850a1a3e12d8c9e850b32ac2b888cd192d056e64a81bf0382071c0e28c931952328446e813f02b6315c65182851d2e394c62842858d72326c46e86ef0df21a3c64c82e704b6097c1ad8c97193a0e6c102829f06ca0a12347c6b91936328c46e815b18ae04fc02e868f195a1d0437b83a70762327417f85d111c11a3e3478b77000a270a7a4c6cf19451f0e3e087c3096a1f22642c04b0245291625c84bb14890c962d2830f06492f2e6428bca9bef1e244af8e7512bb25bc1c6895c92bf25c41c6895e9bc7171c13b4c739a2631cc0a58ce8998f1e243f0ccc7071a1f8477a4cc792d212d44b6482f9bee20ba0a8c14b02a2054c6634af19602378c60649f993f221dc07f89168f9f1f3c578418789fe061a7a0c50b08752cce1e08b329e6b28ec5414f31889614bc2354f1d98a630e42bc8bc49e3701140944b1f885e2c7a3bfc0bf0efd2ee65dc85730aee30f25dccbc90ae22ee221fcb3f087e00342024f0d870a075c12748578f8e220407d8856927b24f43f84ef9920222a411189a09deb0e344ad4ee581d2065276fc1f71d110d2e34f834a9d7311bc7b84eb7862e09da73bc5f501da15841e88ace9cc7142c0dc4e4d80ee03fc0d74e4784763f5a563c4d5158d303e1fc8c0f0cb221ca720c0f71ef137ce25d8aa898ff13547264c7b87f221ca63cc21d0571317e687814719e531660a18cdc85230a4463c8c59053e317a63cc2a1054631ea62ec2630b0d1a2e305868a898f068c0fd429198ba31e41528c7e82db11dc1254137820e04dc263816c8327064c14782908327009c0c98fb896db0afc0648088864b08cc15d40f3864a03cc19d49458fbe1fd407f87be9287193c32a85ec903f207c4a1859112892be630f86210f0a1d4407d8772817b02fc05e8bee928301cc23084368fcf2db44a08df309061f9c07d839f0c3612cc30e883f15f2301c4214e29818a0be23f3c4b30c3a186c31087e7128e2be4603894a8fcf1884259861d097238a43f34b6d9be62504259861b0c3e39045b688289c83053c4a08b8696db2be45b688229c53188430d87ed15f239d43f44de39282304a4eac0b914fa10c44ea4dbb817e3cc2526c88901fe29326d1c64f0caa38a42fd86011b752506259861d0c3618846f98af901ea25046f18e631b45378e30e861b0c3e3a8a4a0c9410c9e1954786494189662be407a8e41128212cc71a8de301562be4327865512b1378e7148de3015d39062598d9c9bd7147c37240f58966187407a84b91c8237ac723883b107b164441e4e41897212d4419858f106103d6259861d0c3e39046f58a470b1e03d45224a47948e12ec4114e639cc6251c2c68950906712d425c88329283187430d861f1d46186c3108e631cee2502757c88301f62162723ce410b26163c7234837896a12e441b4ea394a629742c68a569cc7187430d8da301f621242c6883e9c8f12e44204af99c5217fc2fd86010b02161c25684a705d2077422e8af89c8708745c44e418c3a187c7208a4f8b22164c5274e418c3a187c52aca510b1e295271ac64f0caa3d5a714c5fb0c0201742564df38966376a6f8c8930b1a225a6f5c657158d378e2fd864f0caa18040508dbb9b6e129a6d1c61b0c42210c07d894a9b3b195c3278542826b031409a487b8c3e21ea6c8c781004d363e1478384811f01140474d7b846e35662d484e29a8b09bc138807106c510460ec84109a5b0c8c19d41fd8a5a07f2692c053017a0b143614c5598aa3c72445c59311152bae2848aea929b00fc4a64d15976214042608cff809a0e0a667c5b30b3d279e2d489e6990f11746384c85999e32146434cf98b4e108a67bc0dd01c21262676c50906fd339e32b81b6999f069c6434ccb9ac615dc69a4cc9858e32d62bb89de996718bc1b084d9004d02ce0598066995f071406186b486b3143c1ac8664990f32cc0d08cae8d1f081c22c868e990b069467f4c77868a0ef2638c2eb0b951bee2b586fa98db31b40a9814719ed31a6010812098cf2e0c6e94c559ea60be261bc2c91c8930ce0e28ce698430f14228840a97b314042608542826b0b2c09a40d9840a0a7c06c4bbb804a008c19986b2974b050464f4ba38b3a1aa25cfcb9f0aee34b42ad8d7a973f34942ad8d448e3b030c38e4a35808228d25bfc041024d277e4ef868d8816003c34644f789ee38d25b1c5a505752d561ad87e2968302f46c88066965f0ba42e34b1f8892119a57cc0af00de105a027c04f048d0a263168288919f01c44f745ef8b2617ba3e9c6170c1612aa3e7c8cf0fa612d43e74af191b2239c25b87dc919f12ec25c88ce95d736541c14ac984f21c6a55cc47b09591bd637a835d1d6d2a8633a83ba953b19145d145898b4a162254dc3c3007a159a540c44b0e69))))) (q (q (q (q (ReplayFast.packedGroup 6 0x327406c8c9101ce315c64a814701620ec41618c97005e2cac3578c928587038c16382651939038e37f80e2842b0ca41a640e381b232440738c5701c603646488003192a070c05880e718ae014c70341f5841a2cf206cc09701b2328c0fa8e4b194a112c7b5840883eb025c06c86930006325465280b101ce315c7bf8ca7093e328c654844b038e3afc0fa813f05a61bb465041f5800602c40fa40978006039c06640038006328a007c0311ecd000e652800f012e326416380e718ae1b642258f6b000503ae2758196812f025c1748cad001e32947a88ca2812f329402f800f0d1e32ac05780eb1946144c04b825681d732ac651856f01ce315c00785d90a2632b422e8ca91c5e3a5c39484551929003e64e8cab01b2003c2bb8ca2801f039c62b8ca51382328c7178f130d3a039c62b800f0d1e3afc7c18c9481cf3d6c65280e71956085464880eb19460a16163844b0aee05dc3948e971d561cc210ac2c70db232ac64a81c31946112c65a415b8d720ed2075cc950a5a14bc7ba8ca8812f32b422e8ca9078a01644e08447042a326c16288cd0e41003e65182c306f603ac64c8ca3001e324404b8c95038607d2075c0eb012e0b6c64e86d9001e324402a82e71942073c7358e73019e325459f8661174a098c62b40eb82b6324c07580e900422b145618285129232b2142cca505b2315c1428ca285b33e1465141f59ed6277a0adc15b05b232720adc15b195a003c6488ca3012e1a3c16f837b05ba07d462b8c95194a051c2258dbc85bb003c64881c91946015404b844708390b6636c8ca305860b620adc37b194611640ad8c990af2003c64881c900aa025c74e86b51c423c4c509415b8042056c16e86d9193a0b8616d825685bb056c16e800f19220724651809705c232b464f82631956315c2b88bd285c3056c01088b085bb328c0108459116232b216cc00f1922072406780971511056e651815b0587112c652415b86f615bc0078c910392328c04b8c9f04c62f4c62b40e798a23262071c147192903667c88c98801f328c00780d9195a0ba464c82e51936081c04b80e31ed60d9a071c00f01b232b41748c9900ae0b7c64e86d901ce025c75584511cd5036607186e1001e036464e82db19320b6464d82071e91038e0718c93001e036464e82dd19420b6464d836b05b632641038097078d0366651815b1932036462b8053001e0b9c65086d901ce025c22c8e9d0dfa0b0c1d48c9485871b6417f8caa81b3038c649800f02b632641738ca105c2326c1b58ca1192a0ea436c80d904ba325a0adc9c30db2039c02b80970b91039e071815b1925003e651800f195a039c64c85790815003e00782c3194223542b78ca30817006c347800f015e02c40738c9901c6324c04b845113be056e0e08c94801f328c0738c9906f6003c64d844700ae038c649809702b632b422e8ef319510b5674b8a7c82b7081c36785790dd23c4c1e2840a801f111c04b815b088e039c64c805701c6324c04b86c31d3a39ac13e8e211d2e0b546568ca30af2003c205c44708150b56067802108ba0b5465442c381c6324c07280cf00420e243468b7704fa0b0c22e8c5519510b0e1bd80e319260e240738c9901ca00842e7856f19460b0c0e5809708a2380a2e7c5cf0d1931560e6836b05852dde1bd80e31926072c0738c9900ae025c36186ff9f123292346c37b0d190b0e1618c9a8d1b32b40718c930396039c64c8057012e270c2e4ce6b1d2e328c2bc868c85870e0414d40e79946039c072802104ae025c161837b9382329216ac1cd06ca0a6a161cc5118ae2b0c562837b195a11642b7815b17a5025e16a8097195a0b2c62a409785aa0b0c01082570b92328c1e2845d19520b5404b80cf0046005400d8ac5158615bc20587131caa1bfc1b28fb3039a0dec0758c928dff0b0c010868f0536326c16783a51941172616a82c30036008434780af16ee0a6c64d82c5193a172437f8f7a8b930c642e44b778586006c16a8023002a00845628ac31f6611ec4a4c25706f715f44a442d58586006c010868f19320b5416382cd195a327464d837b052a0c4c2e5437b99320b4c65082c30d1e0e9416a8cad19460f1422e8ca9059a326c1698ca1012e033c1b2837b192607343658e971edd1bb6161868f1c763ab464980cf194629f43898e550dda0732168c0bb02a60192143c2d1050d1c0638085428d1f1a3c65149c181863252347cca50896270464881bf0d1e326402b8c950186076c65082d31cd63a5c0ee8ca9015602a46d385d108122ddc2b785cd195927066528c950186112c3478c9900ae06fc7c989c10d1e32641638c9d194a325422580c313fe3d5a7c9c68f1ed632627abcf5718ad2d265c1829a8d1f32543478f928e0319642f6468f8d1e06fc0a380bb1922327c0ed81dd04b6097c6508ca9192e3274164802f1946115c38046d981823252347cc9f04c61a3c36c8e5f037e076c0eb8c91169204ba36cc6930db23e4a17fc2cb05fd1b6636c8c548d1f1a3c64a4f9398a2315a62acf9119391a3e7c880a9193a315c65083a9059202ec3478c9718aa0a7414f8c9b042a0a527c8c25f193d0bfe2ea82fe9f1b02fc3804f8584c23d4464e4c5184c6327a58fc0c50bb22c7a37fcca300b232ac05880a1013a027c7c28c5703ea329464a8c9d08961764162829f1c120bec0e386ff1952) (ReplayFast.packedGroup 6 0x32f40628cb8816f02dc05c8d56836b13fc0da801f033907a622781e88d6f169473846a39b2a0dfa2dbc3d9086d159e08a838688b3070c38e439b889e175c23541cf854233120e5c14b0b6d07260e581c90386073c68041cb873607040e58cea873730cc67242e598b23202157c1d706f23b92103c05500ae33c20fcc05b008236420c7c18f0a4a125a0d2c043080505f647a8e9111dd05e66a88cc305423572081cd8b0baa356a069c39d1f662bd2068c8ef11ea1634475407999c207e4472807912aa341c02e8335069e0d2419680d11aae3a841578259197a352c69d8033034a081c02b80d3077e1a7a069c0d30aca159c36580630e86040c6b2813f1d5903461a7823306920cb403c81791aca076c09e813f0c16185c1a78ce103f223944aa8d0701a60cd46048c0b01a2319c65e8d4b0066069405b82a10e5505e61a4832d069e33840fc88e500f2255468380d3066a0b240e58be701a232f401981a5016e05f46a58d9b16de34ec05482e500ae04f46ba813f02061adc32084591add03460fc804702f2021a03ccce119ea34440fc88e5066a0d3c1a486170c1601e465e804702f208cc0434079838605040688033034e02d408186d50736190c3518079053a328c1d546a5989206d21cdc0d102061adc72f88b682f307e46888ce1018e320c0a6802d0192355c05888e5066a1a9467a89551a0e034c0d081c102061b5403183a707521a646b28179073634ea352c0c71a22338435e8c8289e7370427841f991721b4c349834f04660d24196819f11ca33846888ca71906016c12e8267194a34ec6ab894d01821a7c28586a5036e352c6548cf50282070c27981f91cba3592654c42d03aa13844ce8d6e994f00b405d814d00c922e61a4832d033e239467083351a22329c641802d0176053403286951c56040c06880d319ea341c0ea88871171329e72b834f04660d2419688e500b609741338d3b1ae6355c163869f0d4a352c1038f531add32961a4834f11ca0cd40da8ca519c232f43058617033e34440a08ca304ce355a652ccf5189331240ea4ca381a202dc0198c091816040c35b86431cbe1a8c03c82a11a96319c45b8d6498f30b147354b618cb219442a1499d98be2d8453e44418ce6140c2f6844101922672121c5a9048608bc5fa499d88823b5c21d46dd896e267227ac07318f1089627a86dd044932861878ae098c70524631424388b61a6c1218422993b327436b48299052216a64fc4e508a6384a37dc227046a009a17cc0c105f21bec0ff4c9d9ce613c2414c38d10b904ae237812a8fdb1fb475780f901ee24c23f6c8290f9203fc3f648f7871a23da5e3c321178d258e5088962993729fc25b8a5c93eb27cc2dd89f499333374687814119e50b3e16982cf1a6105a60b48d96992f29fc7408896992b06847444c93846e3f1a648c38d1d912d2630586030c22185c5a44b838c2a182c308861717063bc41058582822b041c08a8026898f0704263457b8c5215ea639c0c31e6131b630f8eb882fb072c0be4c5f88a2370a5bbc4db16ed14f633b853c98af16ac7624a9d8b562a7220ec62f083928d60aa8a34816700ac05944d98c5e1362568c4c315a131562378d1483ab075470641e9818207a210dc32f043524ee23b893a8fb7379c3ed406982a601a2364c0150d91280e2818a0298a316a47954bdb9bc609d25eac04b1bc9131e05a84c683670484092804d140103ae0ec80dd036603aa43dc5a510f52f4e33a831715c12e9630e8bda974701b403f80cc96ef04541fd8386967f1534658858105d2252259ec3e907050fb607683ec966718bc23784a68a7b141429e491d82e62472346c22b0d1915e630f85789447288c2f34aff8b520c347824ac59426080412741a981fe06a22dac5b5151a16ec54745b58b6616d45454ac398be32022bdc54b0b7615ea0c3c525030d2a8603b82ac85ff16d417f4a89895a036c4154a479a1633bc0a38c7c94270b9c12b49ff83ae0e8a4efc1eb1bd127466f38aa90a560eb24e1c44b08cd270601b83e1174601ea347c0590d1d0c2e1858aa0929311742e5485790ae06e40ef82eb12923af40c683a49293215c175845d0f56172a466c44b13fd22c60e181fa90af13fc2828e60878f0f1c2ab8dd9002e0482419c3f519f1204600b80210245201608c81090aa91cc61a28b368e43215c39080f901fe1fa2390c82301ee24aa37fc67718750e6e0ed82e707351bb67b3844b1b691ba60dc8045036d1b864e48a7c8db30a047e246d181c23b9a1a5c3550a02045c24a861708e611d41a546cf81ba065a044c04501111b0e329865917a91abe31088bd00521862352c02505311a3e59984590d211a3634d83c88b9f11842ed45c98b4619cc6cc45798ce62bfa289c5a5046a3b72275c9d11efa1a6c5fa8e8e862319d42d28310888f0f2430a834c87ff15341ff441d8aa61602205c5ab0581102626484a8878f008c00c812086f723d4473846111950dae4198a4686cf19441db42ff8b1a176a0fac05f03e90b361668e0285bb31b46394241865a042412042d987f20e1c3098db88587181c3048ab482ff08fc08f834c81cf16ac40840e3889a074c32040d980b610344224075889a02e421884e502fe1b4413e80750d4a10a4002807a812f030c4024003800632647c880968007327c07182cd19360b4c6508003058e)) (q (ReplayFast.packedGroup 6 0x39bc1e4822b88e611d4115476f81f62eaa2a7c807139a3b844eb44e3906e292c25d8826845708f4115802688b7038449244479bde19643288b3f0a7d0f261e484230c261dba200c3c9088e153c2a8811e87e3132420b437f802a100427183f10c3a116c309860d0c0e0dfa402c10b19d91fa626184ac8acf0fe426d85668faf30a406488e88fab097465847c7810e3a8447447bd9e5e0af22b3c3f108b6184c2a8856689c7108c27184010d3511b66ec8780835b27c443a88c1101a27a425c80f900ee121c23681ad123a27f23dbc775024a000c3db87bd020221fc468807714411ef644e88548f6f1f1440d80770fa91c865f8894d083108fe2c787210f6e220449588d3047e208a3dbc58f154612e43e387e91e8a1f5a220c5a308811ed6076848a8f6720c425a882087670fa41d947b1875e0bb451141698b4a05a42f647af89b6376a0c3c477030d0d9e33a83670bc91e162e087848f5b375c2c2479d8c3e186432684948f2f02940b48ba28bd717ac209477b851e0aea08fc11f0ef51e3667f84948e0319cc1d582ed0e010dfe3a0837e8f0b170c052423f83d608fa35bc30f0d6d1df61f480268ef704340134779843a364a3b9c6d11ee11dbe32c83828edb11e42fc476b8652371c1a882390ed319ec472876581ba048a3b1c1df15e91306721840a8257130409547618ce6140c2a1475f8a1227820eac0851cc505ae28281b703aa05aa3aeccfd191a051c68e44d787a203b4567434b89ae0d2a11fc9f7035d06ce67b81b2845b0dfc3bd847508e608fc11680268eb7022415c47578bae35e23aac2c51a611d4604e8e948e9f23740db474d83ae06da351c8110699004e00986a28e97004c73245678026159a395c0130e551d060098bd48df7004c37d411580260452121c0130485034e00980d28d7f004c35f434b80260d2a368c0130da1155600985548bf3004c2fc470780262012357c0130d5d0c2e009830a8327004c0c9469b80261a6a34fc0131d611a360098aea8bdf004c65944eb802613aa23fc01308fd14f6009892088a3004c49d4439802623121ccc01307310ece00988448763004c45e435d802622ba1a9c0130d3d0c4e0098fb285a7004c7dc424780262fd20dac013169905a6009831282a3004c38340af80261d02053c0131b6d029600980ae804f004c01340a38026365204dc5ab010a0afa02fc3d91d81017619883290241016e009835280a3004c346401d8b4636ba00dc0130232230a009c0a700260d740098be1014d004e02d8f65014a1e3402e801302d223bc00d801d024e01443c2405d802605a405388ef0036007409383510f39007605381510f0a0c34051809b0036004c00e808b138e06d40de401d80ba00747e080a702a21e14736850b1c6e10e470a405d9a120eca028c7970f6e307a00ec0130c421e14053830d003a1874123805f00b601441d8827280a31e14053830d1f82187431083d1062e23bc02d805100ba29643b0875f0e9a1d6c5b5874e80bb2be4577405180be017402d805116422ba459d8a97166a114405d802d029a07145d482d3164d02963c280a7062e02920b4c1510a1221cc05385ef06a2130c0a881690a7a14343c2830d0026026c1f9808b0a1206f4246831707f237343bc874b0ea239d445f876c8ea31ecc3de87b08e971e14053830d062e1df43da45ef87e60fe43c280a7061a017c02d8013003a29243c280a7061a004c04d808b02a2142408e81bc876723bc3a8415191de05441d9876082a3029c0a88785062e23bc02d83b30ebe1d2c10e823b0eb63d942f7474b814e05441a888ef0036004c1a78dc70246182c3d743b3814e05441a888ef00b6006c0098d090246130c20b41518f2e054447783b30eba2a4a1d9c15111de1e14053830d0e9e1d2c3b180130036048404d80870eae1d947c78bab000623ac3d680770766280c3aa41518ee6004c00d88ef024205445d88a9282a3004c00d88ef0242017402d87651f1e054446d47638026006c47781210f0a029c186876f0ed21d343b180f7158e236c26484c30f5a2eac3b54ac7896612e4716876a95330f045304a93898605a246dc05d00b6236a524c24704e51ede11d80a7062e1edc5498a490f6f163c2c987b69527029c18b823b0f651e165498784952b10e471b47858ee61e5c053805b1f920d6c20b87510966130c7b487849527029c02f805b06a209d2513c67707791dee513834c8ef31dec68c877894b3051c0a08a9282a305446318a588f23112c20240a7952a029c3c84a95952a3ddc6d24a959b4a133c3cb4a278c2e0dfa3cdc2331529029e5138da5096623bc3cd84cf1c3613243b08e110f5a14347c040a5814e02942e54a5980ba016c0a88c6b028a31923dece0b1a311ee607d8f188f6b1ef43da8b110f7129262c887b08817021420548ef89a236923aec50109aa373463d8a590eb923ae5b2850d00ba377c19a848100b605bc02f801b0026049c66f8cdb1c3629243ae475986521d6245cc11d19da1e7e30b83488f3b017c02d82728bb716846d045b18b62176a3cdc79d0f3612cc2678aa90f3d1e6e02e8b651bbe143470d8d190f351e763ce8f370f3e189454c8da4916f1404563474386b637b2171c2e316911cae30e86471f563ac236acef105711b2e32a864f0bc51af62e985d91ac104d677882ba8173113c09a40b7816e) (ReplayFast.packedGroup 6 0x3a2c0f88f73072203cc22981cd075e09f45e040fd935624144b8897f136622b44d1878f10ce2744079807704462a840f88391071e0aac0d78b5f05e61ec413f80fd07aa14443404221803a2aa409b821f987e12ec4d1858f134107be35384c4809f18cc39e85a109d63df402783310d69013e00e8367155216fc39e86690c6616842758331019e0f740278b25131d013e25a804f134a2404431878711521bc47468b8d0442087c72681d308a6107c1c781ef0d011cf6554801d05ef19a42c782f7134116fe00e8aa90b7e12cc31986690b1e0ba455683e707ee0c4c395cb2513591ad611d8dc901ba0852351cf55125519a64d184b5131918ce554863106ce00743128cc70cce18cc2dd83dd10d237744d246338c62189466386670c66135c6ee89a28b7f20cc1fa85bf087918ce50484b513e916fe02387c686cf007433a8aa9062e04dc1b5858f15c20ba652287b2826f01c41ad831704ee09d42e382e905ce0d9a00ec137003a166628481130a55165608e88b9069215661fd83e9076114ae31784c308de1456544879287333a540de430b873208e4114830a89ef061c23b818b1d6504de00e813709d32aa425984e888bf008c23c882a874b1b4454441e38c2e0cb44154137803a007c0f1813687330d1c1a7811907610c2e00d83b10691078e00e801f03c62aa418b867509660c2c3c285e686170eec109c1df03b612a20f1c09f013a02841d2830a83570f9c209413787ba18c43128aa9198e0eac79d8666803b00747238399061206ac09b801d155212cc42e8701071220a4109832903c50e6622f81ab026e00743128aa909660e6426bc829075a19a4295886288bf06ac42e8137803a06ac09b845f155212cc38084d707330ca41cc81e386aa078a26bc38d09661894467893d1596255c317846f15122ec222fc1370356007422f8399116e135a22fc1370356117a26bc4c907e2103c783876104c606042f7445f92a625bc4b988a10a920a04220859f12ce16bc03b8bd10bcd04de0d5801d026e0ca41cc8355155212cc0f1c62f06c2372446e8bb709da12a209bc1e308be06ac00e8aa9026e118e23183ad1bba07ac3fc4463927a12ec77a41e388be06ac2318aa90c661f841d68ddd0182078c4ad89a511521e1c334866706e616fc64f446395521f841d5445f835600741ee8137085725b46f987f0826f0d5409b43dd92da2aec4b4439986120a4208bc071022e136c0b842918652082410989ff0cf5084e19482091472093a0d5c80b0039060e19586a281c718bc5ae404f957625ea00ec01d1d96385c1e88fd7043a15bc2e885590b2a1cec39e8aed009e241c47d884f0ee2226403b8625086e2a8479980c50842107c21582c51b96038c333404f803a16842758fd7043a385c1f583fd009e15345c4885b0c5e11ec395404f830615bc2e8801d0ab216542cc8fd71c2e0f447658a1d0b4208740278e7105da3a344528aa112ed013e74688a512ee1e0c4c4804f12d20e645508f3308be118c1c88b7883072f4c00e404f914a2ca44bb401d809e00740c1413780e218bc237813716ee2ac41b0877c830722dc31288551201007600e804f10ca21a442582231eda12cc5af84d7067d0076109804f003a15bc2e882910b2a25f445589ad0f1625bc39e85fd0c4a03cc03b8e5507ba0ebc74483ad03560bbc17983910306145435a43dd83e222dc4d042918426013c14888a107ba2aa425987b10a1a2cca1eec1f1116e22a2148c04f0446364c19f8339096639da109c04f116e0c5c30f801d052226844be88ab0c4a01dc31c8df309661fec390835b17ca18bc2378ad916ee084a148c3170522189431c83dd067e03dc3d38b550f950f7618b821d07ba217c3e543dd897622dc77c4291862e088c14889810c4a3ccc13c8b890672258418f87a7049d0a4611183170cea0cfc6c980ed01ee12cc3198adb0522108453687f685230c5c3f987a716a9013e02788fd009e0a44430439992d237744c44291809e262c027801d0ade0e6407988a512ee25a44c78783044601dc57382ad1b260bbc1798b5f067e09e413f82ed09660f741ea80f70e42290427b87f500e2316c630825b05210e66027801d0f4622944bb898f1e6609e41408957067e0ce407b831f0fea0e6412747a384462292027c04f0f46213a42fc35b17c91e8e0278907003a1e8a3d3c5e707122f3a3d1c8fb12060f6421088ff119e22d43ef890101f23a92027c04f003a217c43288690f46212a027c0ff1e1212cc3d38f18803b1ce400e88a51316263c47e82230a922aa431284b30ec226242b08d9f07a22ab43fa401d803a013c427886510d23ce4425404f803a21fc1e8804f120e2d7c481404f90fe00747a380ff0c6218bc467836106c604940278cd890ff10f475a8412803b007445588991096156c78f401d803a213c1118864803b21fc1e8801d1d6a189431c84b3083121fe78f862508823be442acd9f108b233c3ef401d87a2156c00e8f3f120520de3178cb09063213c7b487be8faf16941878e87046e1f5c16047bd8f7a0aea413c96f10ca37744d04823929e0e923a1cd93043a1d0a410c12500051d0e3a18f94903739a433d81d707bd1d0e1e88fb687330c5c33a8743073217042f3480d9e4609c2403c781024513561b5859109c50f261fc84d4870708ec200422b879208ac1c144d589aa))) (q (q (ReplayFast.packedGroup 6 0x14ac3d7801d803a05bc2c8898d0b2204043fe859102d23c2c43383d11e3d05be00a8991002a05bc3128acb100105be0b48f0b07a200544c88f1f10d5007600e8169002a2aa425983f10c5e1f546f786510cb22cfc29c4043847a0ffa00ec1a50b26233c3ba801d034a164c467877502d20054259840f07e218bc0b783e7008601bc1b0802708f63b4c256851f0a3214847638fc3014a09542c28c71188a3bfa00ecaa3002a00720d2c01510d605a400a81a5043e0f9c1fb88cf155212cc1f8862f00de0d84013847b1da612b428f85190a423b1c07280a504aa161473c8c7104f6153c1908bc31321087e3dd8168834b3cf40b488cf02df06041f884c90c5e0bcc0d2416982de08b42c8890502d2303c0b7822d0423164c481416f82d208b42c8821102de1ce443383f9046a0da450084b31c821ff2108c16f043e05a20b7c22d0b2626840b7822d0b2612ec46787fa82df05a4116859310ca39042c987af0ff505a61168591042205bc11682110b2605a476582d882d308b4108816905420bdc42742a1842208b415084ef124d0bde48088fb049a07b442242d9927224a2108c22d0b2208444c688670cd23da407f87fd02fe122a150c9e709661c8431884b5097620dc46784170f9e1f0c40b82631731084610888cf04ff09fc25a84bb0fe908461088861119e20c2108c21107a239044678e830fe908461088169845a164c0b4421f87f23e5410e821f1b2508b600a822d121108d626d8aac845b00544d38235097608b211ac01510d63904116c8cf1001089e448858f111908862c889aa843f12cc2a6846f156908463bc8f9483c30054484417f87a22ac2008c0110b3a0f920b8c9af0b1e26d20b7c6a3155105a64d0898b12063ca4432413582e2036c0b740d98c12184c7e1404f99e6052c640401d9322164c4c54015802a007406c804f0a12047411683fb07d208cc1ae404f802a007402780d909a6087a08ac3f91f8d0366027801d002a1694318830f062217b42f382a10ca608d411380a3022a0d8c09a81690046042c67680d9165e09d20b4c0150b4a0c3c318804f06220a8400e85ed0ca61bec09bc3e910e504d6353865300261ce43de81e1041602ac356802305a603743c9404f803a1ce400a830f003a187c2d285e7026e013c09a8233064a08445c1879b137d04d600a830f026e16942f68653062200743188169026904de00e8599002a0c3c00e85a5026e08cc192832902fe3004160828f004e26fc1f48412826f005418785a50bda194c188801d0c6204dc0b4c235044e028c08a852a8027028c08a8121004e0fa4009411589b6045424a41379e4a1ebc1b1411589b62cf408a401d802a0074073801505b205a400e85a50d6e06bc09b822085b3005416c8169003a06bc19283091de20a6c01085ee85b3005400e816904660c940d786210c8e0ca410a828f03eb1c1c3b940759aca35a46828075197505a600a801d0b4a18c418781af05ee0b6404f809d014201fc71a806f098a1e5c0b4831105820af41b186490ca60e8c113829b04ea1a9c29e857f0046104c0dc837d03e90bde18785a513ce08dc18882a085b3005435b8221002a0c3c2d28311003a06bc31882d9026a2aa4259841704ba1364201840e85b3005418785e70b820c242d285ed0ca619244a18311003a06bc16c42f3879620aa16cc0a5030a0b64113862f05e6076c0ef874d0da212c2179c251056606e216cc6311a8a15fc2be86311a8a094c467836304ee1a7c0118479079e103441542ab8c4e26aa150cd45047f080415d41af8102144a00ec01d00de2b3420b401d803a005418786b7035e179c2e0822185ee2aa200ec015035e007210fc30f0b4a087c19241af93ce315c3eb401d802a1adc467801d155212cc0d6840f061218bc1f383f7014a0d84013813b157104d609a8d44803b005435b801d035d087e10082331019007600a830f0b4a2aa4259862f003a1ef410f86010c1e184c23c89351e0e1a7a10fc62f1da612b40ee874b0bcd084609a8270809f0c3c2d282c1057a089c499401d802e089c5154015809e087c00a85a10a12290c1fc837f0c26201434d4015843e013c2d0801d002a19cc2828ed912b211743724015843e013c2d08015047e07be1088137847610e200ac1370442087c30e804f0b42244c00e86250c622aa43e7836b03de13ac7be80150532022c5e9839d06c61f843338cbb1a9215cc15082a31a6a355412c8d2684ff1fe425c8988847f1854195832d0457091c6dc4137843e187402785a112260074312813715521f8433386690b76228c4e889a4826f007409b4221843e013c2d0850b0d55087e11088b7009e088400e8aa90226087a110c04f09d21cf20d7caa9035b0dac2c782e881fb163c4af404f803a013c33980fd0b423b644ac845d022f132429d40fd809e22dc55484b3003a013c22080fd035e045c110858f035a1c044ae83290e5508864c684b9187d06be02788b701fa0074027844103de02340d787b70b1e2aa411f89f30972203a0d7c04f022f137c6ed40fd809e19cc55484b3062e39c42f386590b5e3f5429c404f809e189455484b301fa168452184eb1efa0fe411582d90ace185406e8dc90d8610ac23184d681fb2aa400e804f01fa087c1aa811681fb08840278739003a03f42c789ad10ca22ac4d0897d104e1e2c481896f0de2) (ReplayFast.packedGroup 6 0x39642544101817204740fc823b01c20404554418f83f208e411486d10172006c070800906a20ed45098f1508823964258860702a3247c206827481c307e405c8151021208a411c80438da217bc3178043083902e600481f9046602e4070876a82f3210c52b84b714f504de64d884882030ba473a836a81c307e411480e10ca631da05cc1f9047208a40048343047608cc1a88621077a192432980e1024610e4011813703c602e467b850d076a0e242ab89790f0102e626b83bd0ce2144c1d384db0172149c25440b99d6a02a40df8b6f0b9a0d4c10381010f9e15f40bc80b9039e354a080c10108c504de0048351077a07e4114865301c208e4091823304760d0c21c813701ba1b4424941378da2144c1de86510ca619c4091818f096603b429384b1076a18bc3818221026d063e0548dff031e06742e3862f0962077c1da419d896603b413a840d088a18242e681371466122c00a8590826f118c6b987570af103861a8810d026e0842004c1f90466038400f8008833706ac2d6400983f2038418a830704ce114420b81f9047208a4070810904b20544368835104ce0d0c310819b033a0a2426c84af002a16d40048383079a104a1c1c6190936127425a8a6b1086159c53d419b83f203840a8823906a204241338343033606760558441033a06ac11a83b90ca606e20cdc4b303f20d44144825909b2099c11d82330c4212bc0cd86270c7626f42da87dd107e1c3c423419b833612cc25086b3183e16d46908d85191e361c05d83828c4f322468b814719f50d4e00a83530c1f16fc4d84221891616fc11089b08b7f16342b1c593136d122e554835288c7307c1a940e183f2099c070841686a7225c52e8a7110921b7453f40e183f20c1c12c8351046608ec2df83530d92038430482290472118c26784b304ce03b410e848b07a2104a245c5631552122c7514563983e122c2b18a528c1318bc2c28949096116fe0fc82670472008c09183e9082a07e411c80230986048a2cec2550afd164602f842111c6299403e8a6a80bf296c545805f150907e61a883470b2218841a786110c16185419581f90c2e0f9420683ce8b230d4475b835104ee0d441838347065a1504183860b0c2e15fe00e8f608afb138c2ee839f0b69138e4d384e3132212dc4244579983e16d42ee899116b629c22b9c615123d159e2878a628a9f2e34541415982b212c22a0c34704e60cac12b453d86a209da0acc159094d144e22083b48a2300c437641cb81aa072a277c9110eda009a274c0291ca237ec79744db84ea135e50983b488c70ec423143878f3e0e1a269c609079d12d625a85730aee35c225acd390ae2350a05ac0b51c8912360118019024511d639f834e85d70bac41143b784ea284c1db4473817607fa238c6771bd904060808d8d1abe175c6c44463823e0d2222dc28111b11106056868488730d1c1a4804b1b61078e31781e3095a0d1c1a4847b19090fc62da83f086130c241a7442b985a18d220fcc91192a28421ffc025061e1bec2d2877a87ef11c424943f18b8a35da1f2c60b03c50f76310883484830904121436986d23bec7428a06873703141cd437f81860dfa0fec0c303f90f5605d88cc874b123422d42e386ee0b8a1c8c61311ad0e0e01886e0812f071c04b437f88961cda0fec1c703f90da643a87c503ee22121b3c85d03da25b21aec6731f0d0c26026873e85ef16942bc42f384aa0c0c13641938246008c06e8cf70ec6064a16ccf0d1e050afe16082bf06060a6a15bc04d080509fe317846f098620aa11ec0a31cdd089e4b48ef51dbe255a108c11f06a60d3a0b4c62f06c205a20d2cc5d082505c600a839e80b70d4430b847508e6016a051c3fb07d2047c0518c7e8207005431b41018d7a040a04cc50909861e4c439878d02160fa418986fb004e0a3c1c281b10571010e12a801d929e25247594015919e00542c88171003a0f240218099131a241408087fc8133007410881708087007400a81710b220f24021898d1dd21ff200ec0150b22069404c801d131a268c482876f0ff9007604c801d02e200540d28ecb044e09fc15b8bdf0a1a18bc27b823d13361ffc4c78b95120d0ade4bb88fb0ede1fca11ec1710c5e069400a8099044e007413f8bdf0a1a13dc21088ff0e86261a113c27f0ff224047b489888133069413f80150b2205c402189a30ffa08ec11e88331b8e25fc04c89708087010c0b841a582e206947dd801c834b089c0b8c8cf002a164c2c889ab15521fec25c84bb131608b44d0416983c60d446e3834904720e92021c23d047637bc1a6864b0086153430e883704a61dca00ac8cf002a06940b48171034a3eec0b441718b3205c2150c553123d09ee0ef8f00847b1854195832d048e0d7a11ac2b7163906960d2801d02d2089e1fc8382834b06940b48015044e14042958170845b1404295422782d200544d3880102e207b425d85330a1a07862618b32834b00544354169802a2aa44c884b91001007600e8169034a164448241a5803a07820b4c1690422069210fc3d11e1508462a6861d07e2132431788370f760d8412e82471bde11ec32585410c31069600e821102d2087c00e80150c4a24bc4678acb0fd505be1138591111500760b781a50b26164400e8169079226aa10fc501119e14aa0d2c16f02d2005400e83c902e105be0b4801d0a02)) (q (ReplayFast.packedGroup 6 0x151c4c283d91a9a158465f821d026d06066be8df5147503f652d85bb14ad01d6004801d00ea065c07e8171073a0a240c04197801205c41448788830316d46c0842d133a1384417417d94b6116c4e740fd803a107203ac0750512002407e407580ea0f3400e8e3880eb013c2b98347003a05f42ca823b051201d20bec55309a6160203ac00902e216d43c4839d1afa3cd474889bc8047360c6bf8d2f14c2351a00ec04f003a008c2d180751e81008e2e28023009e007403ac3e70615008e02782a106150076144801d1bb6134400ec009009e00743af85af00ea01ac0be80230476060420183cb02e21e240e4882a80470074011417d809e00741c8891f061501d600e84168047013c1a783470212185c305882a803b013c1858025004601d458282330c2e182c30a83cf081a02dc17989eb003901d625980090b5e013c2ca847902fa10341e78615069205c407687890cce17c42f9848700e905f6027847900120e740148197004600942d780b708260f340b887890336078c1a4831f158605f20f1c621068618640e4c6230ccd066e310849b0686066a0cbc019004612cc004839d0052013c310855302e21e242ca8479123e17e41e8840d063e05f403a819706860b94679819b827a1d4435241978f6a0d3a0bcc5b314b905a65b682ba826f05c43c4839d1a560a8c459412382e2276c5438a0f09ba2a0a07ec1710b6a1e246fa8078819f295452e40b784ee0b84139407982e226da027c8cf009d01d60fc88d8809f0844027832904122394582823900f1013e03a865d009e0384582404f831e084403a80b7061200241ce84c9070605c43d587890cb2013c1338e70816f084405b823b00120e7403a84c90706078c6fb81710b8a066a027c04f1acd02de00480b7127a08441a3847500d60d3c03a84c9032e078c3e9850d0fb502de108807508ea01ac1a784c9032e0b7203ac289063a08e4119821100ea0ca43b440798eca19ea03ac18f047a0c74004839d026e08ec10880fd0522099c6b58075044e06b40bc85e70b5e37d203ac009073a084418e8233047608f407e822904720a4413380791d6a10346b28419069203b4091848d0da2033c06e81c902e23764357849d02da10f40b4807480f30a4412e8eb51c921b243a48221015206fc1498079016e352469a8d6b1ad2332c22682cc85232b0c21c83430f4908f60c7831d00120844317823d04ba0daa11ec31d046600241ce821104720d4c1a48915076223740d581711ebe1e245c8886c826f0c7411c82330422002409b823d01520a4214bc1ed03d6282a103c58d109104de0c7831d046600241ce823b042208e4114820704ce0e1c14b80fd1ad6089c26a81791d2204da113c7d106ce347207ec789044e12e407e4297873a12cc1a880fd1ad6359420c83490da20a5c21587db0a1a12c431186670ba6279450d8c971d1110ae312858f0b26367c53c44198686326207ec8290f1203f411380f908550d4612e8eb5073a2374724849f04420d440df80791a6a358c6aa8d6b1a1e35a42268c4e870f0c7412e8009042218bc1b5c68b0b0a161c21c85af0c2612c40b8850d0f1219aa103c009073a0c7411d823306d6081c110862701fa2b0a1c1c3e508710dae18e8009042218bc1a9834906d3185c196859d0d150d4e1ce83430872073c5614351979620a218ec21106130c2418e8474852f0e7414b431d80d6104a14bc3691a1d03f64ae80fd0f11084614b84c3063a0d24086822904220fa4207431d868615641c342e9907207c440a4297868e130c1f2427b82e226ea11ec32911ca1d9457a42218d9204f2103c0a902a22f6a0fcca5b170a273a0e7c1710f1106763c4819b8b6a35b20cbc00908721b341a1815104ed063e0b8880282fb05c449e87dd10122e14423416982fa10bc0b4417d939628bc4ef89ec82d32dcc65f41518152027418e40a3832e2bd202dc8dd1e2a0e02004c8cf06a2002433b847100b60c5c3f18e710bce196405786e480b70d44004805b01c20d2202dc169047608cc11483510012188402d8a270a0a006c133815103361bfa02dc00902d20d4402d867704ce0ef202dc169001208a402d82330ed600241a88a2702d208e4004822900b6048c11d80a302fa19dc13d8fbc82fb008c33b84190a72140c20140a38992002202dc5010146016c5de416980120d443108dc70412185c308860b0c2a0cac11e8151100e01ac29e86211b8e1854004861706560d44104823d0c1618440a8880700d60c1c1a884c902d215020a8c677157e289c2828f0103be14fa070c4c907c900261a88aa5001102e630586171c3900261a881f9047608e4004834911ca0ec419683e50c160a5c30a8617017205441c480e10d1600542da8df5136d054614b8983003a005471c860f137902e630582970966185430b80b901c21a2c60f89bd0b6a177417681508203143433540e19cb60b9c33e40b9852e12cc4c1801d1c72307c4de85b50bba0bb41da400986a22a94004405f850216ec2cf400983f208cc05c801f03f208e411486d1017204240708009031e061c09e810100be139c41584a90c46143408ec5b50cc9017e27f8645047208cc11486d1023a006c1a1823b06a2188426789bd173619fc0d8849d076a0ef435983890ca205f4221805f0a9e01f44db405f80be28f20c7c00906a2063c1da8f150882) (ReplayFast.packedGroup 6 0x3b42070c0e1057d04662a382230abd04461ad830d17c9043e27d83f680a3005c028409988de0262086c46f0fd104260048d44820313ec0d98ada819b01b406640fd8cee387a070c04501c10246186809081d70b241d482f881c305a4044809f053502a64e5842113b1028e51b8a6508422a1203ec9ed143210845024047808e08d203ac69b045501be1768f2080bf15845af85471515009652984b714ed006e01386d101b612aa00cc3c10a21002603a800900320d5c012801b00de08ec0b8878911e218542a285a11c8e0d540f7807d100625940518c41112a017c44940a39882213203ec171118e285450c805f138901d600d86b700e901be0048019004a01bc1ab81ce80df01d400d86b700320d5c012817100fa01d4004839d003601bc051819f0152168c4c2879512ca26c445989bb075a07940f982810756246c5c282ef0b7a0c9c210868906e502a633983dd03a209ac2f640a380de01f400c835702e23104436407580320d5c0b889a900fa002400c8357004a05c43c48de100df00641ab8355031d01ae77a896c809f0a5c02781f711110096012832900320d5c0b889b7164a26ea027c815052e21da012c3290c8e006c3108025009e08cc0d7807503ea0852027c0250036002419486210146007c489867300d6170c2e085e105b2309451c8271052a375c208806f0435009600d800900320d540278233061e169419286b700ea085416080450bce0ca402186470c4218bc27786d10aa612c408f84110e9600940c98dc4809f006c194864700320d5400480a300d6170c2e082d91472375c636804e80d7002419480a30b09013e10a83290306372402787650d7e01aa027c0a9052a3c3200dc01906ae05c44de800900320d5c02780e10036002400c835702e2013c3c489e7015a2d6445940e182e21e24070404f82e200641ab801b0476013c41980eb0b6a05c44db8df5071226ec4c28759113503ae00d823b0482044202dc2791f89013e00d823b009e0fe4200404f80b6006c11d8215065200641aa8357030603ac56283fd009d01d6147807481d71d941c0838901c33a4403c404f80320d5400d823b0306085419480090c420d7c6d086130c0e16a4027810e80fb00240b8801906ae25d202dc0090032006c4f38329014608ec7ca821506aa0fe4070401b801200641ab801b02e216d402d878900fa37d4546407d803600240b8801906ae16d402d839d0f12171409180790b1a360a02dc00900320d5c00d805b00ea09e40b885b5136205c448d89ba80eb08cc10a832900120b641c2809f060605d415c81b10111016e0b889bd023a05c42da8171136e163402d8c191165016e50c807d118d010e46e886e804b10440758af48037010c119862f06c2016c1a6801b0049016e317801906aa0da2012c0430466009402d84c9098600641aa848d00ea097c1318ef10daa05d40228403082501d600c8357001219e4317836104660d542c385850c26253c470820b0d9a12c43048ebd06062a743ad405b8c5e0d8400c835500ea117c1f2834d026e047c72440258c5e0d840218233001205c400c835706aa1884194821501da016c00d80750966130c2648679023a0094707841115ea1b3c4c98a9d1e222612012c6470c5e38e448880250c3102b60b8897480870404004801906ae05c40568789008609a41ce81d104b608e41a2859909b217bc2c2847b0b5e03f426486790826100c54a8dd482030064056804304b608e4004817100320d5c3c483550bde161423d85af01fa12cc261818f1326199c2f8815081fb040476940ad8032010c1a0825b047208a400486470c4213bc3d6881a808702b407e825304aa00641aa862f00360d3430b832d0afd006e00c835502320424021801a81fb02b434580fd069902b6004801906ae02b41aa810d098612cc0b88789137a063c4c9814b02a3265c436414b8be22bec4dd410d80320d541f2810c80d701ac138410d80320d541a6810d04a6098c09bc62f1512105402686d0821b0d3400c8355026e052c086827e8297392403a4137869a002400c835504e205443668074815b0444056411d82e226c2088c0090652028c10a80fd821204642f740ad80120ca4051801906aa085407084c3015903864088dc9009f1d9403582711f62013c12740d981b2054c0a48c6e81b331d40a58cea815b00641aa8329042a016c03a40a384aa374416c4075976e12a46ef8e3908ba0362027c82d10f1009623b894f0145008e17487c88033006401187cd009d008e012804f00321974011832911ca2c2402d830b08f2132425684a90c4614340b8811c804b006432e80230b8a00240b8839d0339008e02786210046191c194820911ca0c2c11c81090ed9008e0278023068e2c241a4822904720424021830a804718bc00c804f0c2e009401180e10031009628c8ecd09ed008e08884cd02d5006600c8329009e2c1400f401d815a3bda00cc04f061601d400c8233061e0c94778826e803301d400e8289003100761f585da803300241ce801d00ea009414c8197083a05c426289b100320f441f38e95004626dc2a3855d0ac215c46a78cc10b360a8c4794023873a360c6c089b70aea199a00cc04f0012007403a81710b2a26c41ce8197004a0a6420e84c5077e006407e81ab0bce099c1308023173e26da07ec39d1362022c0c080fd136e)))) (q (q (q (ReplayFast.packedGroup 6 0x336c24f8d3f1a76350469c81c900b214b406181a103822a0438987171d2e39542b587291cd605ec0fe81770715017609f80db0e9204fc01b8c7d0002010400480db16fe04842848d3f00ba10341f983a51a7614ec29684a71e2a182c69a838100d60ed40d581b880bb036c09f803718fa0104004812118362dfa026c009024900de03081531a7a0a6c0e48d39029a336c52380db017604fc00482331a6e00c44e48734803300240934001813a0c0c65b80c705320c0c65b80c718fa014c0648d33000234fc68581c71a7614b400c844d00ca02c404e804d1a6200dc14e8f4301d61a4c34c869d1a6a15ac2dc81e303fe115468182f10d61013602981c7089a31e47298f42806f0c0c65b80c718fa014c0648d33000234fc68581c71a7614b422680650162027c10b829306ee34d41d48c368033138400c80371a06013465b81a31a15013600080650c2e138401b849909fa19645378d030032067c68581a119b6037c0478f1b06860ca419580e0806f00640cf8d3b000234fc2268065013a03a415781951a6a0df40e98d31006e32dc06380c918fa34cc6858d250a5a0ea42b5829908e500de0328019033e0abc69a80e9013a06541be8d31000234fc0e98d3b089a02c401b8d33019631f402982bf1ef100de0328019033e03a404e819506fa0abc69a82cf000234fc0e98d3b016200dc63e8d0b0a5a01341d481a703fe336c09f804100b900de69d80011a7e11340158f8c8033342c00c8cb71a76000469f844d00ca02c404e852d038e00dc677806d1a6e145c39985e91ce61b6c28381fb19b6291c0a480cd1a7901b621a88130e3d01360008d3f1a761b6c2dc84550cc617444708d42803334ec0008d3f089a0194058809d1a1614b400c803781ca071c09e8517027e17a436d81fa803334ec0008d3f1a1614b406380b119de291c45886d71ca60132000c0191a72000469b80c7196e00dc69d843515021c4c57686a105dd00660008d371a7631f400c8d38800334ec04a8000809b3d0c63e40019a7602d40008d3d093e33bc0268c7d0542342a026c04d1a72019405880a1013a027c0658d331a16070c21f82cb058a350c698821706ee0a4c1d083110b950136032829b02c6342a000c04d18fa00040a98d0a809b12cc032860b0c2e12b4032860b0c2e0394036882a800302d40328d3b18fa342c297800119de03944438d39009a285c2b5856d097e120409481c11a060de46fc41298e3a067c00481288003342c0008dbf0d323d0a000cd0b0386019469d80b10cc213c40008d0316960e9c10a40b59a1634d403280b1038a04cc63e80cb1a660ed416480b51a7a127c69c8cef087e058e0a08cdb019b002406f8162816b04cc63e80cb1a660ea416481c5054e32dc69d809d0a5e02d409f814f0292336c3668cee816b02d40668752826707141538cb700ca34ec058805300560a8469e852f02a60b4434986991cbe19042b582cf098e06640998d03033e33bc1be8954854f34ec06380c918fa34cc68583a9038a0a840348d3c85430b9469c42158a5e054c7ac82d080cb34ec0328095889634e2032c303196e0ba469e82f318fa342c0a98d3b0a5e0324699806505c21dfa032c0651a6e342c1798c7d054e34ec5d98bb5005a00bc66d8d231a720f5467784a509460852032c2e91a7a0bcc63e8303196e342c0a98d3b0a5e032469980650d321a742b585b90542025423983a7075220b469a43039a160bcc63e802b05d234f469d852f05a21a742dc84311a7602c417cc44908c90bce69c80c7196e34ec2188d3b0896342c1748d3d06fe1ca43938e9715da1a8438a82ef818e32dc6858e2319b602c404e807b18be067c0d184e10d9e340a174cd3b016234e41748cb705de032c69982f31a6e10d46a085d9138636a454042f3881a0bbe69c82a71a1631f41728d3a85d334ec1538d39018e31f468582e5893e0f5467742dd9c962a02153c2a71a7634fc2968d0a854f34fc69c82a705ba32da170c5d91a810b7669d844d05ba31f40658d3305420b5439442dd9a76113405882bf0e520b362188464857f018404e8e530e8a0a6609f8298854f03240638274854334ec0bb8d408537127c52342999a1631f4523814d0d9a336a14bcb19162e196a105c38d04150a56749895080df07c41d7806f1d850a465c4821d07561c6c176827916c509b67768b1484ab3bf417684c084a70a3415e4241871216d4333423d9d32167a11dc1710fd908e643680ff132508d63fc87f308c220020b1c1630467123c492419d833a251a115c01718d108a63968856844f089c1308267096a34a46a08a611af1089e6458571191106d60ef81b484432d6459182a6843702fc05d8d1a842b036c3598740842306f40dc80dd16fd082e2d9866b09ca32420fcc22303f108267a582a683f3002448541f58c5e2a220f9c449085e1a1a0f7c379066507960628e091c0a0a74216894c83c70de45a24065806201946dd80bb1a19036606c875c83a3194c1de41c99a72115c69f41b38df60ae20a8c15115a906be6f580a48327143c298411b8986064c08d83fb19d906ae186808a833b25442c6894a83370f4410e805e832f194c1dc419387661a320c1c2bb1de209b20a8c0850a162c540a881b8830306241c2416b91ba12aa0a8c0dd1249052e4928444826f036c3d0412394220fb4764411f84b2) (ReplayFast.packedGroup 6 0x43c0c6839d0f12343c6798d670292023c07c417b82e205ec0bb816f07a226dc76089bc82f705dc3d7816f07f226c40bd82ab14ea2d9c539417b855618e425d806d0c6d05de3d784c308de18b409886530a2905be261840e8227258c0634027804e0c4c6c7402989861ce43238029073a05bc08981110052191c27482131e0105be261864700520e74220860508de1844306879d03ea235404841638cea21ea0adc33b0065013e2068ab88047013c011415596022c0c32d41538c5e117a0a7c4ed0f1a3bbc24a4041928a010443080fb109d050630a8b2482670394488412f8012031a07bca1112b5033e0368009001a03ec06780f701da04bc412816e825f20946f8888e819f033c5278ea280db01b44208563107504b633685a51cfd04a60b888b282370b141028b50820b00241b140f9901200541cf880881d70eac5c482ed043a2b2415d40e98a1e19aa06ac0e903dd03362a68d58819700841ff405180420142063c17112a1030e0eb81e281773f5c2234025948a009205ac0f71f1502c610e806e815f3c641e88f9d067d02a61868aff046e1bd2050c46f0235027e1828252813b088c17a82ad067e069c71340958cda3282047ca110fbd022e3ee889f01f62362030c0611165022627a89fa810f045c3398ae10a3e148435f40658472242a031c0a913c500ce4918033126d01860fc89b080b318bc13f84c315710136004890880931fb44104045937a16344d8404181f203dc47e4037851a0e5c12840338842241a018c04501ba06c409040118a1602140dc835b061a056c5fe400d903e0672005c0810579001e3c48d0e8003342c69c8033196e001c69d852d0186071c0088001078a00c469b800d1a7a1e4438b8e970ad61ca4005871c80630f140038d3b0a5a030c229842f08ca1ca474b8790801b00cc65b80071a7614b406181c700220004206804d0dae1ca400581fa800f001c2248d3a800f001c6a180491a6a071404a8d3d1a7e00dc66d8001001a31f401680bb05a2010434c82cf0ad61d2c044852f1a75003601b8cdb1a7e001c6a18001009234d4018805900c20b3c3a581d91a0606840ee8cef012a34f40088d3b0a5e003469c405980b234e2030cd3f000e350c22e80491a6a071404a8d3d006e336c0008e9d0dfa00cc65b803f00c2067c0d080871a060a740ec80a505be04b46994061838a190436980110e3a34ea003c0070139010602988ed05a1001e0038d37009234d416b80951a7a34e402c8d3b038a004400080c30a5e32bc38885b90017067c0208c28800f025469e803719b6120c0058055000e33bc030842f1a7501861e1803719b600ec00883e10e121c3431f806308520414270819f03423b1c681400b812a34f40248d35001600c60618d3a8017071416b803118fa0f0c01b8cdb090600ec0088e6b1e1e2774321870b1d361b4c1f0842d086632dc01f89bf129a067c14e808f0e0a34cc00582b1050e34c2018c053017623b40184049812a34f469f803719b600440008d3b0066030c2978cb7015e350c0308c7d005a0194168877f1a6e1a4c34e85d700921bac2dc8d330082022c1588047053a34c46918205050d018669f8d3b012a34f469c83c500c200040578d43013e089c6a08c210ba63a5c3948c72813f00cc65b8d3f1a7634e402c803f000202bc6a18d3305aa07a204acd3f1a7200dc66d849f14fa0254677409d806632da04acdc10a0d00ce01b8cdb034e00dc66d80331a76275469c408f81821a5a044c03719b600440ee81d919de342c68181a1116101966dd8bf903e500c601882d0808310b417c400d838622c400686d2806f34ec01b8d3d011e0254685804100320194677400d9c96397c202800d025d010669d8d0b0186004463e8041011232dc3a2869d0b7211241664089818600440008089085a1124392404198fa34ec685819f013a010465b409d818600443a286950d422d3a020c19f18fa00dc69e8d3b0362340c0e087228033036c02081550031019603881c3006e34f469d8095002200240928b7f033e037438e8c9d1a0500de2688036809b31f400886c0806f34ec04a80111a16030c01b8d37009a31f40208d3900120f045bf806501b6340c67784f3150101360268011006e34dc6dd86990ad6342c061819f0d0632dc0d88d03038207ec29682a11a7d00de685809d19de002401b409d9a7210341ea8c7c809b013404ac4c31a7a34ec2408d39002229f438b856d097e023e2978d0a80db01b441e883e80db163c103406b802a26da008c0111a15017600a8596806f036c1194011827e00dc63e805d19de05240a08d3d19b610340208d391a6e34ec1e08009018635040328d03002232dc0d184350e3e023c3548d330b722c7a008c05d19de04fc0a08cdb006e31f402081491a7a103469b8d3b1a720f0400480c300ca340c06a844b03860154008808f00d601b435d408f80ba33bc01b8c7d029234f42068d371a7634e41e08d4104ce348c71e82dd0e1100466a08001085a022c14e806d04ce0ac40088d231a620f641ed8205044901b66a08d3304de17640f282b30ea9004613382b11a4634c401e855b040a0042035cd411a6609bc2ec81e508ce0b2416287271a6a34c472a820f05661b9c6e9406581ba0484093819f0362120465b84351381017609f88dd006e31f402e8cdb029e34f42068d371a06)) (q (ReplayFast.packedGroup 6 0x422007c01717de2a9c05e800f0d3215ac002802b005e01140cf8be300ba186c00b861d0bfe2fdc70c806c80bb005c0b2815717e62cb422c8b70808b00bc00b8bef154e00145d780bd0056187c3108125002e2fbc05e8be302ca055c5f98b2d16e22e3c0e183ab00d100be00b8afd17de2a9c05e802f002e2fbc55380bd001e1a4c72f87e7002e2f8c5f9815f008900be00b8afd0c36187c310823b002e2bf400786931cbe00bc022cb2d0a0e2dc2017c01717c62bf467380a30fce2fca015c00f0d2a1a8400b802b15fa05345b8402b827e005c30e861f0c423bac092819f005e2b4c015871f00f62fa421682b6805f04fc30f8621002e08c406d8b71028e2cb2007c0170c3a187c310800f17d21b8c05980671d7e2e4c569802d027e2bf45f180d71dd6049404282b6800b001400b802f17de04e4022829f04022f5a022c017000a00bc62180a704b6195411f80d2805f001404f802f0402186c02e8015008a26da02ec01717ee2e9c14f8bdc805f00141008017000a195404f82bb01a600bc02e40d38c3a186c05fc01501a100be00b8bf7174e00bc2e28c52814f027c00b8276813f096c1068005002e180c327861b165e284c56283b702e2029c04f405d80ba096c555405d800a2af400a861b0c3a005c5538ab70bb22a1c3108655153e08fc3f24005800a2af402e80050ade310c61c8c1304b602fa017c02f0c3618842eb80c70596187430f8b41072a088c34e8a8714a216e43128e3f073502fe5d3802f072a299c717405d800a005c5fb4005802e00145538bef017e15bc5f580d304b601745c940d3802e2f8c002c56f024200142ec8c31002e02f409c805d805e274a002c1210ade034c12d805d002e02f42b7873b0bfa392c34e80670dc6001409c84071739034e2b781211812034c39d85fd1c961a746028f67000a101a09ccba104b63022090c56f1eca2aa455b85d90b2e1cec7258c211565044e2ad8b68821f05e452d410b802e2fa45f58b9315322eba084c01704e104165dc8f1c808b187430d8044820715dc4db40ab961615dc57b40a78c3616d204fc7891845005e053825f002e027c5558259172e00bc2b78c0516a63022053c5ff1c32005a04fc0170bfe098470c4017802e187430d8621014e003446780cf067e187430d8171013e0c3403040a7813e05c430e861b061a0184084409f82e2005c04f861b0b8a16d4629409f82e2005c04f826b13de1b7a04fc61b136e180c053848517fe1e2404f810a814f186c05584af0b6a305200bc01704d6029c3128c1300e203d431c40a7802e09ac133830f0c3a186c0308b96802f005c30d80a7062e04144db810302121b7c085c0010aee3012082c105002a04265d382651825041618b80a7002e040e10e86df04e5029e18b831909a2368c09c81bf0d96195432785fb0c06186c30084d1179a1bdc0538411039e2d5c5578c1d166a086c0e5401784c2105c268825f062e098416d86570c06193c30d861f0caa18845558257002e008409381550476040c5988143013e0e7449e8bfe8207195c3a74101871a03aa058c0b1067d03e63148afa81ef0c8419d8375171203b40b9821d0db226dc7e98dee81cb279c57f805b136d03864ed82231219025618889e7012a3144187823704020422053c1d9014d03262658988808f011c0648e950845037e5c4895a81bb193c1dd86de81af1cc41a281ba81a715bc02e40a382be2372050c06d09c606b4012858d136d027e16d820105b1026644b85b31129023e1e880d680fb09543f740638be60c7c2fa805f999e2c8c57d40599fb20aa2021cf5d123500e6491885900ee227a019c0fb131100c65878afd0bae2c6a014c0f71201008e43e89ed03e228c2003c0070f5e14ac329813104fe0164072816f07f604ec46e822d0b320fa4014810502e2008c069402982de1ce4003859903c21ebc11684c308de07d456d8dc5185209fc02c813b1d7a14ac32986591d3e14dc586400780661e4c00487af02de0fec014812101ba05dc003803102e226dc31483e907f20f4439c861f0072162412082d2807308ac07689b700be087407085a5180e3b040068a1113c900ce0198659000e00a40b783fb0e7205a4100830d101900ce0b78177006205c40cd40298052001c0b1800702de00240bb803102e20c344db846f098600e407683d1180e163404c8112806305bc1fc817709861ce40188adb00c6028a018c007061a00cc0bb816f07f21ce4018807d014500c60858007001205bc1fd83e90f5e043c23f8031008619441dd86b9036501f60b783f900c70aac08140439e2e0b02019c16f02ee0fe439c800907f61ebc014861f02420f1c06e8781021e188c08180a2800f00a400382f702ee1ebc08284c3090214a40b883f10b6a171425e872f1c9629f46b8400782de00240bd85a502ee1ebc1fd83e909861ce42378171011e001c01c80a1021603b40198313051e009c16c8031013d00ce0ad80330642018a003c17702e2023c0b787af020a0fec1f484c30046344c03e849119a2001c0118313020a010c6748145100501f63d78105001205c40b783fb07d21ce43c9812101ba001c16986c500f9001e1ce8006811f05c40b780090f5e04141fd83e9098613ec56d808f02020484011814f0a4a037c069c0d315ea001a047c4c315b603b40b880090f5e04140858187027a) (ReplayFast.packedGroup 6 0x178a021c27904f60254021811c80ab07c402a415d93ce01e20adc1711499055e0b883e2821f05c408740e182e2038207bc17101ed03960b880e4807305c401c406582e2019204cc1710131008e0b8802280c305c4030404982e201220aac1710471053e0b88294829b05c4464414b82e21f920a4c1711d25051e0b8817c828b05c42da414382e20dea09ec17113f104ee0b889c4827305c4514413382e22612090c1711195047e0b88922822705c44f6410b82e228fa084c17110f904160b88888820705c448b40f582e22432078c171121503be0b8893081bb05c44c940d782e22362069c17111e903460b888e6819f05c446340c582e226a2060c171139502f60b888ba816f05c44f240b382e22592055c171139d029e0b88798814705c443b40a182e221c204fc171113d025e0b88858812305c4436408b82e2220a010c9b9014900660b88317021e002400c85b5004215340578171062e16d42d7854d00120064186831501da03fc04c811f1bde3e5432c85a7073100860b88009062e0064087802101da03ec03d8802804305c418680208033006406340898316001203dc07109a22892036c07109be2892035c16d000901a628581890295019e234800480af0c3432486470776024418882ea80ab27dc76140538ece0012000c00108d901460008132808b0004277403f80020d7201dc00107dd00c60008dfc805f00042e4402d80022eea015c001122500960008c3a8043018419f401789fa001600284cf09ce25ac004801711fd00662d98906802f005c3fb801903ee00840028e270431006600c8994804300644ca88a7000e261c52f87f680370e3414840198996001200bca1f000900561118ae2801f093c128831f02e6022419c400582e2267a001c0ff067a08740388f9500a202da000c00500023d8c00184b30cae17ec327861b0c3e19543008071095a1f9c00c8b1b16160a5c07a800e8007000400b864f0caa17940018001000a18742ff85fb0c36187c00a8c4b00e200646068b1304c6160c0674015800a006c1348014803700040028f6302ba195c30e864f0c36187c32a8c13019e00640aa4015800a1034000801b002a314a00dc001000a3d8c206815d002e187430d861f019e098c00c810500622bcc1b68b06802b001461c8c2f174e098c54c8bc48007000c6258001189a186c61a8f630ae201aa001c4c90005003e2b889b680070014007840d00023d8c00b86550c9e179400286570c3a186c30f86210006033c00d801518562c1c5f48b3916f6309c2eb844b024a0b2c02a81c303ca084200dc001000a005c5fd8c47168e30545c58c3d018a112c0e1826319922f2200ac005002e00545f1826304d2042a00ac61b0c3a01b406782cb0baa006c0608015167615c434781e714f1006e0028b8116fa2dd422583c10ae209a40898f4c802b01542ea82cb000a195c30f86210182070c3478c311616113c0f280208007000400b8c5316862fdc6218c39185e2e1c165844f00aa031454081c30d210006002800104d2001400a80170c9e19542f6840d0002059c00181710cae18742ff85fb0c36187c31081a5019e2fdc5d3801b01160a9421d894d15c9006e0028015002e193c32a85ed0006187430d800102ce17fc20685fb034a033c5fb8263178a0b1c61c8c2f078200ec0b88c43174e187c31087ed15aa10bc022401582e20004002801b04c6005200dc7e7000500565df8c4b0bfe17ec30d8c350b0e040a001c00100060054002801b0c42187c0928019005638c200dc0050002098c0b886570bfe17ec327861b0caa0a5c589840d034a02ac4db4015800a059c00a4003801e006c00180050cae188430f802184220492001c655002e006c160800f02e2000400286570c3a17fc327861b0c3e0a5c00187cf04c639c470c80d08037186c0b8800f1006000400280170c3a17fc30f865504c600b4017805300362bcc2ad80251ce238642e2401b800a00fc25985fb0c3e1884775812516fe0084015801a80a7001432b864f0c3e195414b8019170e05245a1402d800a195c2fd864f0c3e1954310802d052e2dfc00c804e805f001430f8b0700322dec0a48b38805b001400082630966005c32b861d0bfe17ec327861b0c3e19542f685870a860282001c01715e62bf415280028057000400280170452037200ac1611625000600280170c3a187c5f180011826005420689431812301460180c50bb2112c0388a810e323a5c37e8729138611ac2168435103a2b5c4a6829d05f60c041648de0802b00140388c0d1826001400b861d0c36187c310860115e22dfc06d8bb712860282007c07100090006609801717c630240078529000a187430d85d91b3a10346028c03050a000412e8b970ab600545434005800a003e00b8942800b27bc0348017005e02f40078005005600b4033869300a6186c02b85d90bae2e1c5e2814d058e200c04b8dca80af18742ff861b18863864067402b80ae01a4017800f000a187430f8621005601ec5878eeb024a035c0a885ea80f7195c327861f0caa18842ec8b87052e2f1459b80db0cbe2d0a034c61b00bb05c44de4057802e001413a402f805e104a022c20300ae187c310804512321f7c078828a808b186c022839f1005011607d80ef1b9d00be015821d07a22adc007861d0c362af42ec8015151e2d7c543402b800a))) (q (q (ReplayFast.packedGroup 6 0x12dc467818e805f039401f400b8012002c0b9827b0072008432380f1000e0194069802f018a143c73d400b800e00e4010800b05fa03c41c0831f00ca0cea047c6670be205fc244407581160f640844039801200e400380dc80730084078809101fe00e419d404b80b200ee025801f0076196405f8075004e00ec13d85a70842023a03ac00701ba012c01d801f00ea063c2668b60817f032c0b780b982da001203ac0fb04f6009c19d87b9067e0c7c1e8821d164a3e5403c404b80ee012c03a8087023a001c09480911e8a037203ac04b00ee001c03a809101ba031405c8f47026502e60948e4d03da00c203ac00700ee0cd40328091018a02b402a81288097012c02e405186b60032025c051009609ea028c077000e0552025c063067601da024c50d0319004e02480f0800f130c009800715a2290c08a82c30aa2012c08680db00e9001e00984c308de001c5db81e103ba01445d88ac10cb2194c0b1815f03210146004800708de130c5db8599146a105a003c17700f205dc003850d00a1001e0098177001203c475380c5000e058c28780518de209ea003c177000e047443983d10e8e04a2009c00702ee02fc09583c907a204740098079001202e2009c46f098601440fa81070b3202fc1a58c550c5e14041b08012817f0144261846f02f6233c0fa405182ee001c2618ad1159e04741e8800900a201e405cc5470ac23b040a540518986376c23784c3176e05dc00380091582058c568811d0c9a2b3c1e8873904fe01442a2827b0ac210840114095812a01e2052c0a101fe02aa04dc09b014a059204dc50b0012047c32c803b0182044c5c483210cb20dbc77e8101053e048201dc6470042007c01d80ad004e00ac13d803700ba16cc05c827902c213aa04ac27b028a0cda018c3d7031d009e01280270012047401b873901ba00c4078408385ea0882013c027014a023c01b8021023a09140528505044612cc19f8ae301da120c560813880ff00240814037804204a2018c0310042020a018c22302660f64571402b804200aa013c02502de02fa012c01f004309ec01080250fb2009c595816d030a12145fe80d2804f009c1278279012a04743238025006200840b6827b0842246c073810a804f0ca4078802106fa0c7c0b6827b0672108410e809b0265008601286470062025408e8021004e094413c827b0a92075401b40278c8e009401887d9004e077c643838915ea0e8c305861505ce162c03c81451be9009e0038026806f167c210810a804f009428281b70dd200dc01387d915ea182c194833102b2049a01bc02503b61022013c0250a0a185c1c2828f004e1d3437486d0804f185c01287d915e90086012850503720094282808100fe009c0c0803702fa008201bc0250a0a0204013807f006d009e044800502ce009a01bc025030206d408c4025818e05940b680250016045c1c04025818e05940b68037018e059433c8025018e05940b68119056a06e208cc16502da0e1408bc6170315034e2108132818f039c0ab40a5884209ea01bc037084e032c002817102f2029204ac15d141a02542b7814504f6152c11782470726058205fc16d02ca063205dc16d03a9024e0a6809f028e0a0407d895b011b12dc73e400d801a045a02cc009012603c4036831100930cec023803980ba17d418f85f300be09ea006c009012603c4006850d00da19dc49683890775003600480930cee0c3418a8059001a1f64046803917b20122057c21d00123c641e88f95023a0f64011400d801a18bc186809300da0cfc10e80bb00c1016633b8a02808f010c19d400d861a024c00680af00b202fc0238128817f024c03bc00901e1016633b883307ea36bc3638ea0808f024c099830d015e0034023809300120f2402c86470076012403b809080b30c34057800d008e024c18b800907920bb403685c5028a284405f80b70076016419f82a3009102be0498009031e00341e4831705da01b42d38145015e03c450880ab016e03043dc842f0bbd027e06b809f178e02f2057c09300f20c343148009001a0f242d38659060e0c5406380af023e09ec33b8afb07120c6c2108187035d02be03c827b00da03740a080ae818f024c18b805c817f18347128c16801b024c186831705da002408e807900da031c05f8e010019031e063811d0232106c06940c78836031a036c0090fb238cc076809300da08ea07ec16f01f906565c480aa821716cc08540678196019a0c8c4e10a4d001624c8004831b125c002418b892600120c4c24b0009061e0c880048303146c002417d8a3a00120bcc523000905c6292800482df1464002416d831a00120b3c47d0009059627f800482c713ec00240e589f20012065c477000902a605480e481873cdc06e402d805a1bea05cc2f50b3e1514104408f8012047a021c3210165008e08f82230241002e00380430b4a3cb41c4800b00f22e3413d400b86220e2435b808f043a09ec04a80230086002c73381df07bd002e021831107121adc047821d04f6025401181610b4a001405c80c30196002c17684210756044a05cc04301720e120b0c3310301008e08e80231c9e058205cc31101720f7a065c6470aaa032c022408f84f6025408e854902c6087418787a90ca6023c2b0416380860c3c0ba4043861e010a0b0c98912d23774045402380460eb4089415f8b82) (ReplayFast.packedGroup 6 0x5b40c540058196011c01586530009015e0b681650371001601e816b0009009e003802680ab3e94041402184c60082028c25f004101061d6803880530104014404b8ca604dc3bb404983ee12dc01c4017802e24f2001cf370005011e2678002808718f400140418cde000a01ec62d000500ee31580028073005c4b44037802e243a01ac01710a100ce00b839c8063005c3f8402f802e23e2016c01712d900ae098800280330064007c00f10c100666d980190a69009e00787c0803b005c00e4025802e23dc47c4023801e214a010c2890005003e007898b002e000c00489691e6e287c2658989008226447a788a5046e16a4037401b8996000a007c0030192002400d801712d207c44c888fd013a107c1d688a5075e255c1c482ed001e09e44cc898e8037002400d8017000625a447e88a5143e010402a401b825a000a00cc0cb0a1a143c0b280b8802f36b4001401380662402008c7cb04461fea006c16d0701002e00184cf01c5000e00380770016003400b8011017a000c00d80ab04f60c34054811d0046266410e8279057205d403980c1005e16da008c003018a004401d801b04f6018c79380128023143c13d801b0b6603a41ac8a690849003614e803b002e02ca001c00b00b204a400b805b066a0044005806d002e0144006803b0032010c75d833d07a2000c07040118022005c01d80a08033039407e401781ba004476780908023006c00580190fb20084012895b0156004476d8237005e005c0c985310a1a02241214017896e005a008c0190042009400587d912b60c3400d8057066a0474008802f05fe01e4013818f06b60744317802b096601c40888ab1026a00b2015c5310a1a143c0334027823a006401080250156004406083d900161f644ad84b71b55004600c8021004a02ac005830d081608740088a2d031d009600c826d1c86006400587d900420094186819f004e0d6c038893f0305009e13d811d0036174400583a7031e2f1c5c48989021e00d409c40258016006c054827a8033002c3ec8025066a006c2e8802700560874419827b0032063c04f809301ee025405580fb015d0066013802b043a09ec419801b0ba20094005835b00e209dc17683150032177c0a1802f06420dd45c281730712065c608402f92b61184060402b804a008e0058023005d009e0138061005600be0c78a2d032900ae013800b0047010c5f6807a8037002c02e83110046006c01280770056035c0558b8904462f4c08e402b80ee00bc02e800b01f600c200dc0090016006c015802f801203c402e800b062200ec023402b86b608ea011c01b00a2002a00dc05d154a002a00bc111031d002e0058017025e008c00d800b002e05245088039016d008e005801b002e04bc0a48a11007602da00bc0ad0016006c011802b006e01dc13d80170b6603fc19f802f071a0e3c0538bc31e3e03cc696823d007a0f0c54d856904fa1bcc56e85f315220734332402f8cce17cc5e1401784f6028404c8109071a3244105866b02e6005c024402b801600aa011c00b004600ae01580ab001225a400d808b083e03ba011c27b003616cc0118037014e028400480f5178602947468f1f01e617dc191802f047a00f41e985650bbe1bbc08d4037801600aa017c42f091100ae01c803a8047006c01180a31d9e01fa011c27b0b660e3457d84210cd617cc286837102e601aa00dc01b004200ea00dc1cf016601dc04d812280170024078801b1712006c1b281cf001602b438d83ab053e04a200dc01b013600ac059401b801600ec00d802f0155002e0058023016500be78f80a0804702b400585a5039e03aa00dc0090036040c01180cf001604ec017801b0046033c4b48ed50096044a011c01b0012040c1e88023013600ac09d80651711008e004801b02060a744b480a31d9e00ec09d401b818601dc00d809b0056008c2d28ed5006e012e1e883d91926047201bc1010181008e00d8023013600ac025803700ea021c06f4075823a037c10f8819031d00de01b8b890179012e00d802307a208747e3811d07b2088c090804b01a1008e0948529004a0f440118065843a088c7e3811c8047010c19c401b8036019401183d1001201d40788a5f1562063a011c065010e04741ec801b0012087c0c7823b011e021c08e8e7d067e12cc3b08022811f19cc08f80970f5207ac7714075801224040ad8a110076256a032c01b0012022c077841f00b700ec055401b8016002407885a500b6006c05280b10141006e004801b01e1016e005800901e2169408086b712b500ae323802b004e19445d2404b89921d8201fc1df032100d6230891b0b9e177c141855b006a10da017c13d1421004e005804b0012002c009830d00160cbc30b802f0ca219640c580d5077500be30b82bb05c60df41dd86530315004e004802f0042002c1888007029e004a017c00b01e209ec010802f019a047401f81050042001c186899904f205d415c810900ea250201fc5b30042246c13c824f070a0e240b980c5000e02d40aa80dd011e063a017c27b00160e9c010829d00f200bc08e85a9106633341fe805b02d100be03c85b30b7e03e42bd8bad0b6217741638e290df23aac124400b8012002c0658039001600bc00380c50042024401080f1007e02fc75481f100c902fe4b4813d1cf90196286818902e606a406e403f81ba)) (q (ReplayFast.packedGroup 4 0x6c00380fb0072003c00940058036001c480813f005e23f40fb84b70a662404286850f0009000600d8007003200244808001003a12dc014800d006a04fc092800a801b0024480801d096e00941c48907001a008a00ec00711f900360038901027e07dc00e805300ae00341988230803b10840738036800300640048901000207dc01740018042000400e8c71006600640048901120e00f4020803f0b66347a020c059006500f60038901125e12dc011cadf00b10086003813f003200244808125004612dc01a800b808e3352000c0470012010400c80430052001c004813f0056192400088dd00950006003803d001204fc06c802116fe002c000804f1419010600c8009120201040238ce28083001c25b80490081010e0038901027e0494669803583ee07b401a402d808e07d43a78bb68053002401480190036240401681f71c4e2262016c019005d00a602680198036001c00c8039011a00b400cc0190052001c0fb813f132212dc46f8adf0a1a0012014c0190036269a00cc01b007a006402d84b300860cd419d80290bea0c7c2f9805f1349016e003801b003239f44c4401983ee3a24007c00703ee0cd409f805b096e255c007801908c225dc71381511149016e00381f7049a389c52f8957114a003c4bb8adf0175016601586530196) (q (ReplayFast.packedGroup 3 0x400487ff0b521f7c08087ef13ce35ec0a087fc800f00040184005800200c4005800d000a000400487df00fa002c002800d0a16002404281b9000e16ac042850b00d206f2005c00b000200243ef800f0fde1f2c0088054801f1f7c0088b88801b006c003800900021f7c002800b0fea1fec3f9823507b2005417f87cb0ffa00ec1b0804702a600ac32986490ca200b4309861708f6386402286fb00a20204160400b80022002002c0010012001400387df024a1fec01380ff1e3e006c746855b00621fe40f88cd6800b1efc000c009000e002c002800101f600e400d8de10025002e0038005000203ec01c838d1322) (ReplayFast.packedGroup 1 0x3119e006c0008801000e000400287cb0ff22d647a78017003e1efa002c005000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29710 : (runProg 6 (evenMask 217) (s29710,get4 s29710 0) p29710).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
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
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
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
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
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
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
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
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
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
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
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
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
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
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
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
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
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
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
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
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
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
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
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
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4253 := (m.poolC true [25, 26] [2] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4325 := (m.poolC true [26, 37] [2] 0 0 (by decide))
  have Z4329 := (m.poolC true [26, 41] [2] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4341 := (m.poolC true [26, 47] [2] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4345 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4349 := (m.poolC true [26, 50] [2] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4357 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4361 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4577 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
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
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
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
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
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
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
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
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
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
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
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
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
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
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h27 h28 h30 h37 h46 h54 h58 h61 h63 h64 h69 h80 h84 h91 h94 h99 h100 h104 h107 h116 h117 h127
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u37 := posOk (f:=f) (i:=37) ((cell (p:=z) (x:=36) (s:=0) (by decide) (by decide)).mpr h37)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u36 := (R u100 Z1818 100)
  have u101 := (R u37 Z1871 37)
  have u43 := (R u107 Z2189 107)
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
  have u5 := (R u37 (R u7 (R u1 Z207 1) 7) 37)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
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
  have good : Claims4 f s29710 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4810 u27 27) u91 91),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z811,(R Z5628 u117 117),Z811,Z811⟩,⟨Z1758,(R Z6536 u28 28),Z1758,Z1758⟩,(R u121 Z2952 121)⟩,⟨⟨Z290,Z5016,Z290,Z290⟩,⟨Z1032,Z5854,Z1032,Z1032⟩,⟨Z2136,(R Z6839 u28 28),Z2136,Z2136⟩,Z3320⟩,⟨⟨Z460,(R (R Z5320 u27 27) u91 91),Z460,Z460⟩,⟨(R Z1208 u20 20),(R Z6130 u28 28),(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨(R u126 Z2386 126),(R Z7298 u80 80),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3609⟩,⟨⟨(R Z623 u5 5),(R (R (R Z5460 u27 27) u91 91) u117 117),(R Z623 u5 5),(R Z623 u5 5)⟩,⟨(R Z1496 u94 94),(R (R Z6330 u80 80) u104 104),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R (R Z2660 u99 99) u116 116),(R Z7781 u99 99),(R (R Z2660 u99 99) u116 116),(R (R Z2660 u99 99) u116 116)⟩,(R (R Z4325 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4862,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z881,Z5711,Z881,Z881⟩,⟨(R u37 Z1879 37),(R Z6596 u116 116),(R u37 Z1879 37),(R u37 Z1879 37)⟩,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨(R u71 Z322 71),(R (R Z5209 u27 27) u91 91),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1079,Z5976,Z1079,Z1079⟩,⟨(R u107 Z2225 107),Z6892,(R u107 Z2225 107),(R u107 Z2225 107)⟩,Z3373⟩,⟨⟨Z487,Z5370,Z487,Z487⟩,⟨(R u57 Z1242 57),(R Z6174 u80 80),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u107 Z2434 107),(R (R Z7488 u80 80) u116 116),(R u107 Z2434 107),(R u107 Z2434 107)⟩,Z3666⟩,⟨⟨Z653,(R (R Z5488 u27 27) u91 91),Z653,Z653⟩,⟨(R Z1603 u127 127),(R Z6382 u104 104),(R Z1603 u127 127),(R Z1603 u127 127)⟩,(R u126 Z2809 126),Z4514⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4895,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z908,Z5761,Z908,Z908⟩,⟨(R (R Z1974 u101 101) u104 104),(R Z6680 u104 104),(R (R Z1974 u101 101) u104 104),(R (R Z1974 u101 101) u104 104)⟩,(R Z3121 u116 116)⟩,⟨⟨(R u7 Z342 7),Z5241,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1128 u94 94),Z6028,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u107 Z2269 107),(R Z7002 u99 99),(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3425⟩,⟨⟨Z547,Z5401,Z547,Z547⟩,⟨Z1316,Z6224,Z1316,Z1316⟩,⟨(R (R Z2505 u80 80) u104 104),(R (R Z7595 u28 28) u116 116),(R (R Z2505 u80 80) u104 104),(R (R Z2505 u80 80) u104 104)⟩,Z3800⟩,⟨⟨(R u7 Z707 7),(R Z5517 u117 117),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u1 Z1663 1),Z6436,(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2857,Z4741⟩⟩,⟨⟨⟨Z141,(R (R Z4956 u27 27) u91 91),Z141,Z141⟩,⟨(R u84 Z1002 84),(R Z5824 u117 117),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z2044,(R Z6721 u28 28),Z2044,Z2044⟩,(R u63 Z3230 63)⟩,⟨⟨(R u65 Z422 65),(R Z5288 u117 117),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u71 Z1167 71),(R Z6084 u104 104),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2295,(R (R Z7132 u28 28) u104 104),Z2295,Z2295⟩,Z3500⟩,⟨⟨Z586,(R (R (R Z5427 u27 27) u91 91) u117 117),Z586,Z586⟩,⟨(R u84 Z1440 84),Z6280,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),Z7729,(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩,Z4042⟩,⟨⟨(R Z754 u80 80),(R Z5581 u117 117),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨(R Z1734 u36 36),Z6492,(R Z1734 u36 36),(R Z1734 u36 36)⟩,Z2908,Z4788⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4824,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u1 Z828 1),Z5633,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R (R Z1790 u36 36) u43 43),(R (R Z6550 u28 28) u104 104),(R (R Z1790 u36 36) u43 43),(R (R Z1790 u36 36) u43 43)⟩,(R u121 Z2956 121)⟩,⟨⟨(R Z295 u69 69),Z5040,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R Z1047 u5 5),(R Z5863 u117 117),(R Z1047 u5 5),(R Z1047 u5 5)⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R Z6846 u28 28) u116 116),(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,Z3324⟩,⟨⟨Z472,(R (R Z5324 u27 27) u91 91),Z472,Z472⟩,⟨(R u84 Z1215 84),Z6140,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u126 Z2393 126),Z7362,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3632⟩,⟨⟨Z631,(R (R Z5466 u27 27) u91 91),Z631,Z631⟩,⟨Z1553,(R (R Z6344 u80 80) u116 116),Z1553,Z1553⟩,⟨(R (R Z2664 u99 99) u116 116),(R (R Z7844 u104 104) u116 116),(R (R Z2664 u99 99) u116 116),(R (R Z2664 u99 99) u116 116)⟩,(R (R Z4342 u27 27) u91 91)⟩⟩,⟨⟨⟨Z35,Z4866,Z35,Z35⟩,⟨(R u84 Z892 84),Z5715,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u37 (R Z1893 u5 5) 37),(R Z6604 u99 99),(R u37 (R Z1893 u5 5) 37),(R u37 (R Z1893 u5 5) 37)⟩,(R u63 (R u57 Z3029 57) 63)⟩,⟨⟨(R u71 Z330 71),(R (R Z5215 u27 27) u91 91),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),Z5988,(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨(R u107 (R Z2237 u99 99) 107),Z6898,(R u107 (R Z2237 u99 99) 107),(R u107 (R Z2237 u99 99) 107)⟩,Z3380⟩,⟨⟨Z491,Z5376,Z491,Z491⟩,⟨(R u121 Z1268 121),Z6184,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2454,(R (R Z7529 u28 28) u116 116),Z2454,Z2454⟩,Z3691⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),(R (R Z5492 u27 27) u91 91),(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨Z1614,(R Z6396 u116 116),Z1614,Z1614⟩,(R u126 Z2816 126),Z4630⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4901,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z938 u20 20) u27 27),(R Z5770 u117 117),(R (R Z938 u20 20) u27 27),(R (R Z938 u20 20) u27 27)⟩,⟨(R u37 (R u7 Z1981 7) 37),(R Z6688 u104 104),(R u37 (R u7 Z1981 7) 37),(R u37 (R u7 Z1981 7) 37)⟩,(R u126 Z3195 126)⟩,⟨⟨(R u71 Z363 71),Z5261,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u7 Z1137 7),Z6040,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u107 (R u100 Z2273 100) 107),(R Z7043 u28 28),(R u107 (R u100 Z2273 100) 107),(R u107 (R u100 Z2273 100) 107)⟩,Z3443⟩,⟨⟨Z553,Z5409,Z553,Z553⟩,⟨(R Z1337 u94 94),Z6232,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R u57 Z2512 57),(R Z7643 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3868⟩,⟨⟨(R u7 Z716 7),(R Z5538 u117 117),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u37 (R u1 Z1678 1) 37),Z6446,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,(R Z2874 u117 117),Z4749⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),(R (R (R Z4962 u27 27) u91 91) u117 117),(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨(R u84 Z1010 84),Z5829,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z2054,Z6744,Z2054,Z2054⟩,(R (R (R u63 (R Z3234 u61 61) 63) u64 64) u191 191)⟩,⟨⟨(R u65 Z430 65),(R Z5299 u117 117),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u71 Z1174 71),Z6102,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R Z7192 u28 28) u80 80),(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,Z3506⟩,⟨⟨(R Z594 u80 80),(R (R Z5433 u27 27) u91 91),(R Z594 u80 80),(R Z594 u80 80)⟩,⟨Z1459,(R Z6294 u80 80),Z1459,Z1459⟩,⟨(R Z2610 u116 116),(R Z7738 u28 28),(R Z2610 u116 116),(R Z2610 u116 116)⟩,Z4190⟩,⟨⟨Z768,Z5602,Z768,Z768⟩,⟨(R u100 Z1740 100),Z6502,(R u100 Z1740 100),(R u100 Z1740 100)⟩,(R Z2928 u104 104),Z4794⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z4834 u117 117),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u65 Z845 65),(R Z5643 u117 117),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R u100 (R Z1866 u99 99) 100) u104 104),(R Z6560 u28 28),(R (R u100 (R Z1866 u99 99) 100) u104 104),(R (R u100 (R Z1866 u99 99) 100) u104 104)⟩,(R u121 Z2960 121)⟩,⟨⟨(R u7 Z303 7),Z5048,(R u7 Z303 7),(R u7 Z303 7)⟩,⟨Z1060,Z5956,Z1060,Z1060⟩,⟨Z2180,Z6884,Z2180,Z2180⟩,Z3328⟩,⟨⟨Z478,Z5344,Z478,Z478⟩,⟨Z1223,(R Z6152 u104 104),Z1223,Z1223⟩,⟨(R u63 Z2409 63),(R (R (R Z7448 u28 28) u80 80) u104 104),(R u63 Z2409 63),(R u63 Z2409 63)⟩,Z3642⟩,⟨⟨Z641,(R (R Z5470 u27 27) u91 91),Z641,Z641⟩,⟨(R u63 Z1563 63),Z6356,(R u63 Z1563 63),(R u63 Z1563 63)⟩,Z2671,(R (R Z4350 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4883,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z899,Z5736,Z899,Z899⟩,⟨(R u37 Z1928 37),(R (R Z6634 u99 99) u104 104),(R u37 Z1928 37),(R u37 Z1928 37)⟩,Z3071⟩,⟨⟨Z334,(R (R Z5219 u27 27) u91 91),Z334,Z334⟩,⟨Z1105,Z5996,Z1105,Z1105⟩,⟨(R u107 (R Z2241 u99 99) 107),Z6923,(R u107 (R Z2241 u99 99) 107),(R u107 (R Z2241 u99 99) 107)⟩,Z3386⟩,⟨⟨(R Z515 u43 43),Z5380,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R u121 Z1280 121),(R Z6194 u28 28),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R (R Z2475 u46 46) u64 64) u176 176),(R Z7568 u28 28),(R (R (R Z2475 u46 46) u64 64) u176 176),(R (R (R Z2475 u46 46) u64 64) u176 176)⟩,Z3729⟩,⟨⟨Z683,(R (R Z5497 u27 27) u91 91),Z683,Z683⟩,⟨Z1637,Z6408,Z1637,Z1637⟩,Z2826,Z4674⟩⟩,⟨⟨⟨Z88,Z4939,Z88,Z88⟩,⟨(R Z943 u27 27),Z5776,(R Z943 u27 27),(R Z943 u27 27)⟩,⟨(R u37 (R u7 Z1990 7) 37),Z6708,(R u37 (R u7 Z1990 7) 37),(R u37 (R u7 Z1990 7) 37)⟩,(R u126 Z3201 126)⟩,⟨⟨(R u1 Z389 1),Z5271,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u7 Z1145 7),Z6056,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u107 (R u100 Z2277 100) 107),(R (R Z7072 u28 28) u80 80),(R u107 (R u100 Z2277 100) 107),(R u107 (R u100 Z2277 100) 107)⟩,Z3449⟩,⟨⟨Z561,Z5415,Z561,Z561⟩,⟨(R u84 Z1431 84),Z6248,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u121 Z2542 121),(R (R Z7680 u104 104) u116 116),(R u121 Z2542 121),(R u121 Z2542 121)⟩,(R (R Z3990 u27 27) u91 91)⟩,⟨⟨(R u7 Z723 7),Z5559,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1712,Z6460,Z1712,Z1712⟩,Z2878,Z4776⟩⟩,⟨⟨⟨(R u100 (R u84 Z187 84) 100),Z4977,(R u100 (R u84 Z187 84) 100),(R u100 (R u84 Z187 84) 100)⟩,⟨(R (R u84 Z1019 84) u116 116),Z5835,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R u121 Z2115 121),Z6760,(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u126 Z3303 126)⟩,⟨⟨Z444,(R Z5307 u117 117),Z444,Z444⟩,⟨Z1191,(R Z6112 u80 80),Z1191,Z1191⟩,⟨Z2344,(R Z7225 u116 116),Z2344,Z2344⟩,Z3522⟩,⟨⟨(R Z598 u80 80),(R (R Z5438 u27 27) u91 91),(R Z598 u80 80),(R Z598 u80 80)⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),(R Z6306 u80 80),(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨Z2619,(R (R Z7753 u28 28) u99 99),Z2619,Z2619⟩,(R (R Z4253 u27 27) u91 91)⟩,⟨⟨Z774,Z5611,Z774,Z774⟩,⟨Z1746,(R Z6516 u104 104),Z1746,Z1746⟩,(R u57 Z2940 57),(R (R Z4800 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4852,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z856 65),(R Z5648 u117 117),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R (R u100 Z1870 100) u104 104) u116 116),(R Z6576 u99 99),(R (R (R u100 Z1870 100) u104 104) u116 116),(R (R (R u100 Z1870 100) u104 104) u116 116)⟩,(R u121 Z2964 121)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R (R Z5193 u27 27) u91 91),(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,⟨(R (R Z1074 u69 69) u117 117),Z5964,(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,⟨Z2187,Z6888,Z2187,Z2187⟩,Z3355⟩,⟨⟨Z483,Z5363,Z483,Z483⟩,⟨(R u84 Z1227 84),(R Z6164 u116 116),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u107 Z2428 107),(R Z7453 u80 80),(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z3649⟩,⟨⟨(R Z649 u69 69),(R (R Z5483 u27 27) u91 91),(R Z649 u69 69),(R Z649 u69 69)⟩,⟨Z1582,(R Z6364 u28 28),Z1582,Z1582⟩,(R u37 Z2731 37),Z4413⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4887,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z904 84),Z5744,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1969,(R (R Z6646 u99 99) u116 116),Z1969,Z1969⟩,(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩,⟨⟨(R u7 Z338 7),(R Z5231 u117 117),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1123 u94 94),(R Z6012 u104 104),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2258,(R Z6982 u28 28),Z2258,Z2258⟩,Z3413⟩,⟨⟨(R u107 Z526 107),Z5397,(R u107 Z526 107),(R u107 Z526 107)⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z6202,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R Z2501 u104 104),(R (R Z7590 u28 28) u99 99),(R Z2501 u104 104),(R Z2501 u104 104)⟩,Z3757⟩,⟨⟨(R (R Z702 u80 80) u94 94),(R (R (R Z5503 u27 27) u91 91) u117 117),(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨(R (R Z1655 u80 80) u94 94),(R Z6422 u99 99),(R (R Z1655 u80 80) u94 94),(R (R Z1655 u80 80) u94 94)⟩,(R u63 Z2833 63),Z4702⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4950,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z997 84),(R Z5783 u117 117),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u7 Z1996 7),Z6717,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u126 Z3207 126)⟩,⟨⟨(R u1 Z405 1),Z5275,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u71 Z1158 71),(R Z6064 u28 28),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u100 Z2282 100),(R Z7085 u28 28),(R u100 Z2282 100),(R u100 Z2282 100)⟩,Z3472⟩,⟨⟨Z576,(R (R Z5423 u27 27) u91 91),Z576,Z576⟩,⟨Z1436,Z6260,Z1436,Z1436⟩,⟨Z2560,(R Z7693 u28 28),Z2560,Z2560⟩,Z4022⟩,⟨⟨(R u71 Z746 71),Z5564,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1729,(R Z6476 u104 104),Z1729,Z1729⟩,Z2897,(R Z4780 u117 117)⟩⟩,⟨⟨⟨(R Z268 u5 5),Z5005,(R Z268 u5 5),(R Z268 u5 5)⟩,⟨Z1023,Z5844,Z1023,Z1023⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6794,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,(R Z3315 u127 127)⟩,⟨⟨Z453,(R (R Z5314 u27 27) u91 91),Z453,Z453⟩,⟨(R Z1203 u20 20),Z6120,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u126 Z2377 126),(R Z7254 u28 28),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3547⟩,⟨⟨Z615,(R (R Z5456 u27 27) u91 91),Z615,Z615⟩,⟨Z1485,(R Z6316 u80 80),Z1485,Z1485⟩,⟨Z2632,(R (R Z7768 u28 28) u116 116),Z2632,Z2632⟩,Z4294⟩,⟨⟨Z779,Z5615,Z779,Z779⟩,⟨(R u100 Z1752 100),(R Z6528 u116 116),(R u100 Z1752 100),(R u100 Z1752 100)⟩,(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R Z4806 u27 27) u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4811 u27 27) u91 91),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u1 Z814 1),Z5629,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1763,(R Z6538 u28 28),Z1763,Z1763⟩,(R u121 Z2953 121)⟩,⟨⟨Z291,Z5019,Z291,Z291⟩,⟨Z1038,Z5855,Z1038,Z1038⟩,⟨Z2151,(R (R Z6843 u28 28) u104 104),Z2151,Z2151⟩,Z3321⟩,⟨⟨Z461,(R (R Z5321 u27 27) u91 91),Z461,Z461⟩,⟨(R u84 Z1209 84),(R Z6132 u28 28),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u126 Z2388 126),(R Z7322 u28 28),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3610⟩,⟨⟨(R Z625 u5 5),(R (R Z5461 u27 27) u91 91),(R Z625 u5 5),(R Z625 u5 5)⟩,⟨(R Z1497 u94 94),(R (R Z6332 u80 80) u104 104),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R Z2661 u116 116),(R Z7796 u116 116),(R Z2661 u116 116),(R Z2661 u116 116)⟩,(R (R Z4329 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4863,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z882,Z5712,Z882,Z882⟩,⟨(R u37 Z1883 37),Z6598,(R u37 Z1883 37),(R u37 Z1883 37)⟩,Z3018⟩,⟨⟨(R u71 Z327 71),(R (R Z5211 u27 27) u91 91),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1082,Z5980,Z1082,Z1082⟩,⟨(R u107 Z2228 107),(R Z6894 u99 99),(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3375⟩,⟨⟨Z488,Z5371,Z488,Z488⟩,⟨(R u57 Z1244 57),(R Z6176 u80 80),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u107 Z2438 107),(R Z7491 u28 28),(R u107 Z2438 107),(R u107 Z2438 107)⟩,Z3670⟩,⟨⟨Z654,(R (R Z5489 u27 27) u91 91),Z654,Z654⟩,⟨(R (R Z1604 u91 91) u127 127),(R Z6384 u104 104),(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,(R u126 Z2812 126),Z4558⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4896,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z909,Z5765,Z909,Z909⟩,⟨(R Z1975 u101 101),(R (R Z6682 u104 104) u116 116),(R Z1975 u101 101),(R Z1975 u101 101)⟩,(R Z3123 u116 116)⟩,⟨⟨(R u7 Z343 7),(R Z5243 u117 117),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1129,Z6030,Z1129,Z1129⟩,⟨(R u107 (R u100 Z2270 100) 107),(R (R Z7029 u104 104) u116 116),(R u107 (R u100 Z2270 100) 107),(R u107 (R u100 Z2270 100) 107)⟩,Z3427⟩,⟨⟨Z548,Z5403,Z548,Z548⟩,⟨Z1322,(R Z6226 u116 116),Z1322,Z1322⟩,⟨(R (R Z2506 u80 80) u104 104),(R Z7596 u28 28),(R (R Z2506 u80 80) u104 104),(R (R Z2506 u80 80) u104 104)⟩,Z3823⟩,⟨⟨(R u7 Z710 7),Z5518,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z6440,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,Z2858,Z4744⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z4959 u27 27) u91 91),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u84 Z1004 84),Z5825,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z2045,Z6731,Z2045,Z2045⟩,(R u63 Z3231 63)⟩,⟨⟨(R u65 Z424 65),Z5290,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u71 Z1169 71),Z6092,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u37 Z2306 37),Z7141,(R u37 Z2306 37),(R u37 Z2306 37)⟩,Z3501⟩,⟨⟨Z587,(R (R Z5428 u27 27) u91 91),Z587,Z587⟩,⟨(R Z1443 u91 91),Z6284,(R Z1443 u91 91),(R Z1443 u91 91)⟩,⟨(R (R (R Z2586 u54 54) u58 58) u178 178),(R (R Z7734 u28 28) u99 99),(R (R (R Z2586 u54 54) u58 58) u178 178),(R (R (R Z2586 u54 54) u58 58) u178 178)⟩,Z4054⟩,⟨⟨Z761,(R Z5582 u117 117),Z761,Z761⟩,⟨(R Z1735 u36 36),(R Z6494 u28 28),(R Z1735 u36 36),(R Z1735 u36 36)⟩,(R (R Z2925 u104 104) u116 116),Z4791⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4830,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u1 Z830 1),Z5636,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R Z1791 u43 43),(R (R Z6552 u28 28) u104 104),(R Z1791 u43 43),(R Z1791 u43 43)⟩,(R u121 Z2957 121)⟩,⟨⟨(R Z296 u69 69),Z5042,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R Z1049 u5 5),(R Z5864 u117 117),(R Z1049 u5 5),(R Z1049 u5 5)⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),(R Z6847 u28 28),(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,Z3325⟩,⟨⟨Z473,(R (R Z5325 u27 27) u91 91),Z473,Z473⟩,⟨Z1217,(R Z6142 u99 99),Z1217,Z1217⟩,⟨(R u126 Z2394 126),(R (R Z7413 u28 28) u80 80),(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3635⟩,⟨⟨Z632,(R (R Z5467 u27 27) u91 91),Z632,Z632⟩,⟨Z1555,(R Z6346 u80 80),Z1555,Z1555⟩,⟨(R Z2665 u99 99),(R Z7845 u104 104),(R Z2665 u99 99),(R Z2665 u99 99)⟩,(R (R Z4345 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4876,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z894 84),Z5726,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u37 (R Z1897 u5 5) 37),(R Z6610 u104 104),(R u37 (R Z1897 u5 5) 37),(R u37 (R Z1897 u5 5) 37)⟩,(R u121 Z3046 121)⟩,⟨⟨(R u71 Z331 71),(R (R Z5216 u27 27) u91 91),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),(R Z5990 u28 28),(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨(R u107 Z2238 107),(R Z6899 u116 116),(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3382⟩,⟨⟨Z492,Z5377,Z492,Z492⟩,⟨(R u121 Z1270 121),Z6188,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2461,Z7531,Z2461,Z2461⟩,Z3694⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),(R (R Z5494 u27 27) u91 91),(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z6400,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,(R u126 Z2818 126),Z4642⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4922 u27 27) u91 91),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z940 u20 20),Z5771,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u7 Z1984 7),(R Z6694 u116 116),(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u126 Z3197 126)⟩,⟨⟨(R u71 Z366 71),Z5266,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u7 Z1139 7),(R Z6044 u80 80),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u107 Z2274 107),Z7049,(R u107 Z2274 107),(R u107 Z2274 107)⟩,Z3445⟩,⟨⟨Z555,Z5410,Z555,Z555⟩,⟨Z1338,(R Z6236 u80 80),Z1338,Z1338⟩,⟨(R u57 Z2518 57),(R (R Z7647 u28 28) u104 104),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3974⟩,⟨⟨(R u7 Z719 7),Z5540,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1694 65),Z6448,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R (R Z2875 u117 117) u127 127),(R (R Z4769 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u100 (R u84 Z183 84) 100),(R (R Z4963 u27 27) u91 91),(R u100 (R u84 Z183 84) 100),(R u100 (R u84 Z183 84) 100)⟩,⟨(R u84 Z1013 84),Z5830,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R Z2055 u36 36),(R Z6749 u80 80),(R Z2055 u36 36),(R Z2055 u36 36)⟩,(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191)⟩,⟨⟨(R u65 Z431 65),Z5301,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u71 Z1175 71),Z6104,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2325,(R Z7193 u80 80),Z2325,Z2325⟩,Z3517⟩,⟨⟨(R Z595 u80 80),(R (R Z5435 u27 27) u91 91),(R Z595 u80 80),(R Z595 u80 80)⟩,⟨Z1461,(R Z6296 u80 80),Z1461,Z1461⟩,⟨Z2611,(R (R Z7739 u28 28) u116 116),Z2611,Z2611⟩,Z4214⟩,⟨⟨Z770,(R Z5604 u117 117),Z770,Z770⟩,⟨(R u100 Z1741 100),(R Z6506 u99 99),(R u100 Z1741 100),(R u100 Z1741 100)⟩,(R (R Z2929 u104 104) u116 116),Z4796⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4835,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u65 Z847 65),Z5644,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R (R u100 (R Z1867 u99 99) 100) u104 104) u116 116),(R (R Z6562 u28 28) u116 116),(R (R (R u100 (R Z1867 u99 99) 100) u104 104) u116 116),(R (R (R u100 (R Z1867 u99 99) 100) u104 104) u116 116)⟩,(R u121 Z2961 121)⟩,⟨⟨(R u7 Z306 7),Z5049,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z1070 u69 69),Z5958,(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨Z2183,Z6885,Z2183,Z2183⟩,Z3351⟩,⟨⟨Z479,(R Z5348 u117 117),Z479,Z479⟩,⟨Z1224,Z6154,Z1224,Z1224⟩,⟨(R u63 Z2411 63),(R (R Z7449 u28 28) u80 80),(R u63 Z2411 63),(R u63 Z2411 63)⟩,Z3644⟩,⟨⟨Z644,(R (R Z5471 u27 27) u91 91),Z644,Z644⟩,⟨(R u63 Z1569 63),Z6358,(R u63 Z1569 63),(R u63 Z1569 63)⟩,Z2677,(R (R Z4357 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4884,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z901 84),Z5738,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u37 Z1931 37),(R (R Z6636 u99 99) u104 104),(R u37 Z1931 37),(R u37 Z1931 37)⟩,Z3079⟩,⟨⟨(R u7 Z335 7),(R (R Z5220 u27 27) u91 91),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1108,(R Z6002 u99 99),Z1108,Z1108⟩,⟨Z2242,(R (R Z6936 u28 28) u80 80),Z2242,Z2242⟩,Z3388⟩,⟨⟨(R (R Z518 u27 27) u43 43),Z5390,(R (R Z518 u27 27) u43 43),(R (R Z518 u27 27) u43 43)⟩,⟨(R Z1282 u91 91),(R Z6196 u28 28),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R (R (R Z2477 u46 46) u64 64) u176 176),(R Z7578 u28 28),(R (R (R Z2477 u46 46) u64 64) u176 176),(R (R (R Z2477 u46 46) u64 64) u176 176)⟩,Z3753⟩,⟨⟨Z685,(R (R (R Z5499 u27 27) u91 91) u117 117),Z685,Z685⟩,⟨Z1650,(R Z6410 u28 28),Z1650,Z1650⟩,(R u63 Z2827 63),Z4682⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4942,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z947 84),Z5777,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u37 (R u7 Z1992 7) 37),(R Z6710 u116 116),(R u37 (R u7 Z1992 7) 37),(R u37 (R u7 Z1992 7) 37)⟩,(R u126 Z3202 126)⟩,⟨⟨(R u1 Z392 1),Z5272,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u7 Z1146 7),Z6058,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u107 Z2278 107),(R Z7073 u80 80),(R u107 Z2278 107),(R u107 Z2278 107)⟩,Z3469⟩,⟨⟨Z564,(R (R Z5418 u27 27) u91 91),Z564,Z564⟩,⟨Z1432,Z6252,Z1432,Z1432⟩,⟨(R u121 Z2547 121),(R Z7687 u116 116),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3997⟩,⟨⟨(R u7 Z725 7),Z5561,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1717,Z6464,Z1717,Z1717⟩,Z2884,Z4777⟩⟩,⟨⟨⟨Z247,Z4983,Z247,Z247⟩,⟨(R (R u84 Z1020 84) u116 116),Z5838,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R u121 Z2117 121),(R (R Z6783 u28 28) u80 80),(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u126 Z3304 126)⟩,⟨⟨Z446,(R Z5308 u117 117),Z446,Z446⟩,⟨Z1196,Z6114,Z1196,Z1196⟩,⟨(R Z2345 u101 101),(R Z7248 u28 28),(R Z2345 u101 101),(R Z2345 u101 101)⟩,Z3524⟩,⟨⟨Z599,(R (R (R Z5439 u27 27) u91 91) u117 117),Z599,Z599⟩,⟨(R (R (R Z1471 u30 30) u61 61) u157 157),(R Z6308 u80 80),(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z1471 u30 30) u61 61) u157 157)⟩,⟨Z2620,(R (R (R Z7761 u28 28) u104 104) u116 116),Z2620,Z2620⟩,(R (R Z4254 u27 27) u91 91)⟩,⟨⟨Z775,Z5612,Z775,Z775⟩,⟨(R u100 Z1749 100),Z6518,(R u100 Z1749 100),(R u100 Z1749 100)⟩,(R u57 Z2941 57),(R (R Z4802 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4853,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z859,Z5650,Z859,Z859⟩,⟨(R u37 Z1874 37),(R Z6584 u104 104),(R u37 Z1874 37),(R u37 Z1874 37)⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨(R u71 Z319 71),Z5200,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R Z1075 u69 69) u117 117),Z5968,(R (R Z1075 u69 69) u117 117),(R (R Z1075 u69 69) u117 117)⟩,⟨(R u107 Z2219 107),Z6889,(R u107 Z2219 107),(R u107 Z2219 107)⟩,Z3357⟩,⟨⟨Z484,Z5365,Z484,Z484⟩,⟨Z1228,Z6166,Z1228,Z1228⟩,⟨Z2429,(R (R Z7456 u80 80) u104 104),Z2429,Z2429⟩,Z3651⟩,⟨⟨(R Z650 u69 69),(R (R (R Z5484 u27 27) u91 91) u117 117),(R Z650 u69 69),(R Z650 u69 69)⟩,⟨(R Z1600 u91 91),Z6368,(R Z1600 u91 91),(R Z1600 u91 91)⟩,(R u37 Z2735 37),Z4450⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4889,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z905 84),Z5745,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R (R Z1971 u101 101) u104 104),(R (R Z6648 u99 99) u116 116),(R (R Z1971 u101 101) u104 104),(R (R Z1971 u101 101) u104 104)⟩,(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188)⟩,⟨⟨(R u7 Z339 7),Z5233,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1124 u94 94),Z6020,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2261,(R Z6992 u28 28),Z2261,Z2261⟩,Z3415⟩,⟨⟨(R u107 Z532 107),Z5398,(R u107 Z532 107),(R u107 Z532 107)⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R Z6206 u99 99),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R (R Z2502 u80 80) u104 104),(R (R Z7592 u28 28) u104 104),(R (R Z2502 u80 80) u104 104),(R (R Z2502 u80 80) u104 104)⟩,Z3793⟩,⟨⟨(R Z703 u94 94),(R (R (R Z5504 u27 27) u91 91) u117 117),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R (R Z1656 u80 80) u94 94),(R Z6424 u99 99),(R (R Z1656 u80 80) u94 94),(R (R Z1656 u80 80) u94 94)⟩,(R u63 Z2836 63),(R Z4714 u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4952 u27 27) u91 91),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z998 84),(R Z5784 u117 117),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u7 Z1997 7),Z6718,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u126 (R Z3210 u94 94) 126)⟩,⟨⟨(R u65 Z415 65),Z5285,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u71 Z1161 71),Z6068,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u100 Z2283 100),(R Z7097 u28 28),(R u100 Z2283 100),(R u100 Z2283 100)⟩,Z3475⟩,⟨⟨Z580,(R (R Z5424 u27 27) u91 91),Z580,Z580⟩,⟨(R u84 Z1437 84),Z6264,(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨Z2576,(R Z7723 u104 104),Z2576,Z2576⟩,Z4026⟩,⟨⟨(R u71 Z748 71),Z5575,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1730,Z6484,Z1730,Z1730⟩,(R (R (R Z2899 u54 54) u64 64) u184 184),Z4781⟩⟩,⟨⟨⟨(R Z269 u5 5),Z5007,(R Z269 u5 5),(R Z269 u5 5)⟩,⟨Z1025,Z5845,Z1025,Z1025⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6795,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,Z3317⟩,⟨⟨Z456,(R (R Z5316 u27 27) u91 91),Z456,Z456⟩,⟨(R Z1205 u20 20),Z6124,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u126 Z2380 126),(R (R Z7255 u28 28) u116 116),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3548⟩,⟨⟨Z618,(R (R Z5457 u27 27) u91 91),Z618,Z618⟩,⟨Z1487,(R Z6318 u80 80),Z1487,Z1487⟩,⟨(R Z2635 u179 179),(R Z7769 u99 99),(R Z2635 u179 179),(R Z2635 u179 179)⟩,Z4302⟩,⟨⟨Z780,Z5625,Z780,Z780⟩,⟨(R u100 Z1753 100),Z6530,(R u100 Z1753 100),(R u100 Z1753 100)⟩,(R u121 Z2949 121),(R (R Z4807 u27 27) u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4818,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u1 Z817 1),Z5630,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R Z1787 u36 36) u43 43),(R (R Z6542 u28 28) u99 99),(R (R Z1787 u36 36) u43 43),(R (R Z1787 u36 36) u43 43)⟩,(R u121 Z2954 121)⟩,⟨⟨Z293,Z5036,Z293,Z293⟩,⟨(R Z1044 u5 5),(R Z5858 u117 117),(R Z1044 u5 5),(R Z1044 u5 5)⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),(R Z6844 u28 28),(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,Z3322⟩,⟨⟨Z462,(R (R Z5322 u27 27) u91 91),Z462,Z462⟩,⟨Z1212,Z6136,Z1212,Z1212⟩,⟨(R u126 Z2390 126),(R Z7353 u28 28),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3611⟩,⟨⟨Z628,(R (R Z5462 u27 27) u91 91),Z628,Z628⟩,⟨(R Z1498 u94 94),(R Z6340 u80 80),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R (R Z2662 u99 99) u116 116),(R Z7817 u116 116),(R (R Z2662 u99 99) u116 116),(R (R Z2662 u99 99) u116 116)⟩,(R (R Z4330 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4864 u117 117),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z887 u20 20),(R Z5713 u117 117),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u37 Z1885 37),Z6600,(R u37 Z1885 37),(R u37 Z1885 37)⟩,(R u63 (R u57 Z3019 57) 63)⟩,⟨⟨(R u71 Z328 71),(R (R Z5212 u27 27) u91 91),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1088,Z5984,Z1088,Z1088⟩,⟨(R u107 Z2234 107),(R Z6896 u104 104),(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3376⟩,⟨⟨Z489,Z5374,Z489,Z489⟩,⟨(R u57 Z1245 57),Z6180,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u107 Z2440 107),Z7492,(R u107 Z2440 107),(R u107 Z2440 107)⟩,Z3689⟩,⟨⟨Z657,(R (R (R Z5490 u27 27) u91 91) u117 117),Z657,Z657⟩,⟨(R (R Z1605 u91 91) u127 127),Z6392,(R (R Z1605 u91 91) u127 127),(R (R Z1605 u91 91) u127 127)⟩,(R u126 Z2813 126),Z4562⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4898 u117 117),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z910,Z5768,Z910,Z910⟩,⟨(R Z1976 u104 104),(R (R Z6684 u104 104) u116 116),(R Z1976 u104 104),(R Z1976 u104 104)⟩,(R u126 (R u121 Z3156 121) 126)⟩,⟨⟨(R u7 Z344 7),Z5244,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u7 Z1132 7),Z6032,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u107 Z2271 107),(R Z7036 u116 116),(R u107 Z2271 107),(R u107 Z2271 107)⟩,Z3428⟩,⟨⟨Z550,Z5405,Z550,Z550⟩,⟨Z1328,(R Z6228 u116 116),Z1328,Z1328⟩,⟨Z2507,Z7597,Z2507,Z2507⟩,Z3854⟩,⟨⟨(R u7 Z713 7),Z5519,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z6442 u116 116),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,(R (R Z2872 u117 117) u127 127),Z4745⟩⟩,⟨⟨⟨(R Z163 u36 36),(R (R Z4960 u27 27) u91 91),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R u84 Z1007 84),Z5826,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R Z2052 u36 36),(R Z6733 u80 80),(R Z2052 u36 36),(R Z2052 u36 36)⟩,(R (R (R u63 (R Z3232 u61 61) 63) u64 64) u191 191)⟩,⟨⟨(R u65 Z427 65),Z5295,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u71 Z1171 71),(R Z6094 u116 116),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u37 Z2310 37),(R Z7173 u80 80),(R u37 Z2310 37),(R u37 Z2310 37)⟩,Z3503⟩,⟨⟨Z588,(R (R Z5429 u27 27) u91 91),Z588,Z588⟩,⟨Z1447,(R Z6288 u116 116),Z1447,Z1447⟩,⟨(R Z2607 u116 116),(R (R Z7736 u28 28) u104 104),(R Z2607 u116 116),(R Z2607 u116 116)⟩,Z4058⟩,⟨⟨Z764,Z5584,Z764,Z764⟩,⟨(R Z1736 u36 36),(R Z6496 u28 28),(R Z1736 u36 36),(R Z1736 u36 36)⟩,(R Z2926 u116 116),Z4792⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4832,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z840 65),(R Z5639 u117 117),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u100 Z1859 100),(R Z6554 u28 28),(R u100 Z1859 100),(R u100 Z1859 100)⟩,(R u121 Z2958 121)⟩,⟨⟨(R Z297 u69 69),Z5044,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1051,Z5866,Z1051,Z1051⟩,⟨Z2171,Z6852,Z2171,Z2171⟩,Z3326⟩,⟨⟨Z476,Z5338,Z476,Z476⟩,⟨(R u84 Z1219 84),(R Z6144 u99 99),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2401,(R (R Z7418 u80 80) u104 104),Z2401,Z2401⟩,Z3637⟩,⟨⟨Z635,(R (R Z5468 u27 27) u91 91),Z635,Z635⟩,⟨(R u63 Z1557 63),(R Z6348 u80 80),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨Z2667,(R Z7851 u116 116),Z2667,Z2667⟩,(R (R Z4346 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4877,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z895,Z5727,Z895,Z895⟩,⟨Z1924,Z6620,Z1924,Z1924⟩,(R u121 (R u107 Z3047 107) 121)⟩,⟨⟨(R u71 Z332 71),(R (R Z5217 u27 27) u91 91),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),(R Z5992 u28 28),(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨(R u107 (R Z2239 u99 99) 107),Z6900,(R u107 (R Z2239 u99 99) 107),(R u107 (R Z2239 u99 99) 107)⟩,Z3384⟩,⟨⟨Z493,(R Z5378 u117 117),Z493,Z493⟩,⟨(R u121 Z1271 121),Z6190,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2463,(R Z7532 u99 99),Z2463,Z2463⟩,Z3696⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z5495 u27 27) u91 91) u117 117),(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z6404,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,(R Z2821 u117 117),Z4654⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4935,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z941 u20 20) u27 27),Z5772,(R (R Z941 u20 20) u27 27),(R (R Z941 u20 20) u27 27)⟩,⟨(R u7 Z1986 7),Z6698,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u126 Z3198 126)⟩,⟨⟨(R (R Z386 u80 80) u104 104),Z5269,(R (R Z386 u80 80) u104 104),(R (R Z386 u80 80) u104 104)⟩,⟨(R u7 Z1141 7),Z6048,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u107 Z2275 107),(R Z7058 u28 28),(R u107 Z2275 107),(R u107 Z2275 107)⟩,Z3446⟩,⟨⟨Z557,(R Z5412 u117 117),Z557,Z557⟩,⟨(R Z1339 u94 94),Z6240,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u121 Z2535 121),Z7652,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3982⟩,⟨⟨(R u7 Z720 7),Z5548,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1695 65),Z6452,(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R Z2876 u127 127),Z4773⟩⟩,⟨⟨⟨(R u100 Z185 100),(R (R Z4964 u27 27) u91 91),(R u100 Z185 100),(R u100 Z185 100)⟩,⟨(R u84 Z1017 84),(R Z5832 u117 117),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u57 Z2089 57),(R Z6754 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u126 Z3301 126)⟩,⟨⟨Z440,(R Z5303 u117 117),Z440,Z440⟩,⟨Z1182,Z6108,Z1182,Z1182⟩,⟨Z2334,(R Z7198 u80 80),Z2334,Z2334⟩,Z3519⟩,⟨⟨Z596,(R (R Z5436 u27 27) u91 91),Z596,Z596⟩,⟨Z1464,(R Z6300 u80 80),Z1464,Z1464⟩,⟨(R Z2612 u116 116),(R Z7740 u28 28),(R Z2612 u116 116),(R Z2612 u116 116)⟩,Z4234⟩,⟨⟨Z771,Z5606,Z771,Z771⟩,⟨Z1743,(R Z6508 u99 99),Z1743,Z1743⟩,(R (R Z2930 u104 104) u116 116),Z4797⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4836,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z849 65),Z5645,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R u100 (R Z1868 u99 99) 100) u116 116),(R Z6566 u28 28),(R (R u100 (R Z1868 u99 99) 100) u116 116),(R (R u100 (R Z1868 u99 99) 100) u116 116)⟩,(R u121 Z2962 121)⟩,⟨⟨(R u7 Z315 7),(R Z5052 u117 117),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R Z1072 u69 69) u117 117),Z5960,(R (R Z1072 u69 69) u117 117),(R (R Z1072 u69 69) u117 117)⟩,⟨Z2185,(R Z6886 u80 80),Z2185,Z2185⟩,Z3352⟩,⟨⟨Z481,Z5349,Z481,Z481⟩,⟨(R u84 Z1225 84),Z6160,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u63 Z2415 63),(R (R Z7450 u28 28) u80 80),(R u63 Z2415 63),(R u63 Z2415 63)⟩,Z3645⟩,⟨⟨(R Z646 u69 69),(R (R Z5481 u27 27) u91 91),(R Z646 u69 69),(R Z646 u69 69)⟩,⟨(R Z1574 u27 27),Z6360,(R Z1574 u27 27),(R Z1574 u27 27)⟩,(R (R Z2689 u20 20) u36 36),(R (R Z4361 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4885 u117 117),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z902 84),Z5740,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1937,(R Z6638 u99 99),Z1937,Z1937⟩,(R (R (R Z3092 u58 58) u64 64) u188 188)⟩,⟨⟨(R u7 Z336 7),Z5222,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1112,(R Z6004 u99 99),Z1112,Z1112⟩,⟨Z2254,(R Z6937 u80 80),Z2254,Z2254⟩,Z3390⟩,⟨⟨(R (R Z519 u27 27) u43 43),Z5394,(R (R Z519 u27 27) u43 43),(R (R Z519 u27 27) u43 43)⟩,⟨Z1288,Z6198,Z1288,Z1288⟩,⟨(R (R (R Z2478 u46 46) u64 64) u176 176),(R Z7588 u28 28),(R (R (R Z2478 u46 46) u64 64) u176 176),(R (R (R Z2478 u46 46) u64 64) u176 176)⟩,Z3754⟩,⟨⟨(R (R Z699 u80 80) u94 94),(R (R Z5500 u27 27) u91 91),(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨(R (R Z1653 u80 80) u94 94),(R Z6412 u28 28),(R (R Z1653 u80 80) u94 94),(R (R Z1653 u80 80) u94 94)⟩,(R u63 Z2830 63),Z4686⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4946,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z950 84),Z5780,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u37 (R u7 Z1993 7) 37),(R Z6712 u116 116),(R u37 (R u7 Z1993 7) 37),(R u37 (R u7 Z1993 7) 37)⟩,(R u126 Z3204 126)⟩,⟨⟨(R u1 Z398 1),(R Z5273 u117 117),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u7 Z1148 7),Z6060,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u100 Z2279 100),(R Z7078 u80 80),(R u100 Z2279 100),(R u100 Z2279 100)⟩,Z3470⟩,⟨⟨Z574,(R (R Z5420 u27 27) u91 91),Z574,Z574⟩,⟨(R u84 Z1434 84),(R Z6256 u28 28),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R u121 Z2548 121),(R Z7688 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z4006⟩,⟨⟨(R u71 Z742 71),(R Z5562 u117 117),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1718,(R Z6468 u99 99),Z1718,Z1718⟩,Z2885,Z4778⟩⟩,⟨⟨⟨Z259,Z4985,Z259,Z259⟩,⟨(R (R u84 Z1021 84) u116 116),Z5840,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R u121 Z2119 121),(R Z6784 u80 80),(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u126 Z3305 126)⟩,⟨⟨Z450,Z5310,Z450,Z450⟩,⟨Z1197,Z6116,Z1197,Z1197⟩,⟨(R Z2346 u101 101),(R (R Z7252 u28 28) u104 104),(R Z2346 u101 101),(R Z2346 u101 101)⟩,Z3545⟩,⟨⟨Z606,(R (R Z5441 u27 27) u91 91),Z606,Z606⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R Z6310 u28 28) u80 80),(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨Z2621,(R (R Z7762 u28 28) u104 104),Z2621,Z2621⟩,Z4274⟩,⟨⟨Z776,(R Z5613 u117 117),Z776,Z776⟩,⟨(R u100 Z1750 100),Z6524,(R u100 Z1750 100),(R u100 Z1750 100)⟩,(R u57 Z2946 57),(R (R Z4803 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4856,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z864,Z5709,Z864,Z864⟩,⟨(R u37 Z1876 37),Z6586,(R u37 Z1876 37),(R u37 Z1876 37)⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨(R u71 Z320 71),Z5202,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1076,(R Z5972 u80 80),Z1076,Z1076⟩,⟨(R u107 Z2221 107),Z6890,(R u107 Z2221 107),(R u107 Z2221 107)⟩,Z3359⟩,⟨⟨Z485,Z5366,Z485,Z485⟩,⟨Z1232,Z6168,Z1232,Z1232⟩,⟨Z2431,(R Z7457 u80 80),Z2431,Z2431⟩,Z3661⟩,⟨⟨(R Z651 u69 69),(R (R Z5485 u27 27) u91 91),(R Z651 u69 69),(R Z651 u69 69)⟩,⟨(R (R Z1601 u91 91) u127 127),(R Z6374 u99 99),(R (R Z1601 u91 91) u127 127),(R (R Z1601 u91 91) u127 127)⟩,(R u37 Z2738 37),Z4458⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4891,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z906 84),(R Z5748 u117 117),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R (R Z1972 u101 101) u104 104),(R Z6650 u99 99),(R (R Z1972 u101 101) u104 104),(R (R Z1972 u101 101) u104 104)⟩,(R Z3118 u116 116)⟩,⟨⟨(R u7 Z340 7),Z5236,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1126 u94 94),(R Z6022 u116 116),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R (R Z2263 u36 36) u43 43),(R (R Z6996 u28 28) u104 104),(R (R Z2263 u36 36) u43 43),(R (R Z2263 u36 36) u43 43)⟩,Z3417⟩,⟨⟨(R Z540 u91 91),(R Z5399 u117 117),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),(R Z6208 u99 99),(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨(R Z2503 u80 80),(R Z7593 u28 28),(R Z2503 u80 80),(R Z2503 u80 80)⟩,Z3794⟩,⟨⟨(R (R Z704 u80 80) u94 94),(R (R Z5506 u27 27) u91 91),(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,⟨(R (R Z1658 u80 80) u94 94),(R Z6432 u104 104),(R (R Z1658 u80 80) u94 94),(R (R Z1658 u80 80) u94 94)⟩,(R u63 Z2839 63),Z4722⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4953 u27 27) u91 91),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z999 84),Z5786,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u71 Z2023 71),Z6719,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u63 Z3228 63)⟩,⟨⟨(R u65 Z418 65),Z5286,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u71 Z1163 71),Z6072,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u100 Z2285 100),(R Z7128 u28 28),(R u100 Z2285 100),(R u100 Z2285 100)⟩,Z3488⟩,⟨⟨Z581,(R (R Z5425 u27 27) u91 91),Z581,Z581⟩,⟨(R u84 Z1438 84),(R Z6268 u99 99),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R Z7725 u104 104) u116 116),(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R (R Z2581 u54 54) u58 58) u178 178)⟩,Z4030⟩,⟨⟨(R u71 Z749 71),(R Z5577 u117 117),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1731,(R Z6486 u116 116),Z1731,Z1731⟩,(R (R (R Z2900 u54 54) u64 64) u184 184),Z4782⟩⟩,⟨⟨⟨(R Z270 u5 5),Z5010,(R Z270 u5 5),(R Z270 u5 5)⟩,⟨Z1027,(R Z5848 u117 117),Z1027,Z1027⟩,⟨(R u121 Z2126 121),(R Z6808 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3318⟩,⟨⟨Z457,(R (R Z5317 u27 27) u91 91),Z457,Z457⟩,⟨Z1206,Z6126,Z1206,Z1206⟩,⟨(R u126 Z2382 126),Z7261,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3550⟩,⟨⟨(R Z620 u5 5),(R (R Z5458 u27 27) u91 91),(R Z620 u5 5),(R Z620 u5 5)⟩,⟨Z1490,(R (R Z6322 u80 80) u99 99),Z1490,Z1490⟩,⟨Z2652,Z7775,Z2652,Z2652⟩,Z4306⟩,⟨⟨Z782,Z5626,Z782,Z782⟩,⟨(R u100 Z1754 100),Z6532,(R u100 Z1754 100),(R u100 Z1754 100)⟩,(R u121 Z2950 121),(R (R Z4808 u27 27) u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4823,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u1 Z823 1),Z5632,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1788 u36 36),(R (R Z6544 u28 28) u99 99),(R Z1788 u36 36),(R Z1788 u36 36)⟩,(R u121 Z2955 121)⟩,⟨⟨(R Z294 u69 69),Z5037,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R Z1046 u5 5),Z5860,(R Z1046 u5 5),(R Z1046 u5 5)⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),(R Z6845 u28 28),(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,Z3323⟩,⟨⟨Z470,(R (R (R Z5323 u27 27) u91 91) u117 117),Z470,Z470⟩,⟨(R u84 Z1213 84),Z6138,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u126 Z2391 126),(R (R Z7357 u28 28) u104 104),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3613⟩,⟨⟨Z629,(R (R Z5465 u27 27) u91 91),Z629,Z629⟩,⟨Z1499,(R (R Z6342 u80 80) u116 116),Z1499,Z1499⟩,⟨(R (R Z2663 u99 99) u116 116),(R (R Z7832 u99 99) u116 116),(R (R Z2663 u99 99) u116 116),(R (R Z2663 u99 99) u116 116)⟩,(R (R Z4341 u27 27) u91 91)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4865,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u84 Z891 84),Z5714,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u37 Z1888 37),(R Z6602 u99 99),(R u37 Z1888 37),(R u37 Z1888 37)⟩,(R u57 Z3020 57)⟩,⟨⟨(R u71 Z329 71),(R (R Z5214 u27 27) u91 91),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),Z5986,(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨(R u107 (R Z2236 u99 99) 107),Z6897,(R u107 (R Z2236 u99 99) 107),(R u107 (R Z2236 u99 99) 107)⟩,Z3378⟩,⟨⟨Z490,Z5375,Z490,Z490⟩,⟨(R u57 Z1254 57),Z6182,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R Z2451 u127 127),(R Z7522 u28 28),(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3690⟩,⟨⟨Z663,(R (R Z5491 u27 27) u91 91),Z663,Z663⟩,⟨Z1606,(R Z6394 u116 116),Z1606,Z1606⟩,(R u126 Z2815 126),Z4577⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4899 u117 117),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z915,Z5769,Z915,Z915⟩,⟨Z1977,(R Z6686 u104 104),Z1977,Z1977⟩,(R u126 (R u121 Z3157 121) 126)⟩,⟨⟨(R u71 Z361 71),Z5245,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u7 Z1135 7),Z6036,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u107 Z2272 107),(R Z7038 u80 80),(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3441⟩,⟨⟨Z551,Z5406,Z551,Z551⟩,⟨(R Z1336 u94 94),Z6230,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R u57 Z2509 57),(R Z7603 u116 116),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3866⟩,⟨⟨(R u7 Z714 7),Z5537,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u37 (R u1 Z1677 1) 37),(R Z6444 u116 116),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,(R (R Z2873 u117 117) u127 127),Z4746⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R (R Z4961 u27 27) u91 91),(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R u84 Z1008 84),(R Z5828 u117 117),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R Z2053 u36 36),(R Z6738 u28 28),(R Z2053 u36 36),(R Z2053 u36 36)⟩,(R (R (R u63 (R Z3233 u61 61) 63) u64 64) u191 191)⟩,⟨⟨(R u65 Z428 65),Z5296,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u71 Z1172 71),Z6100,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u37 Z2313 37),Z7179,(R u37 Z2313 37),(R u37 Z2313 37)⟩,Z3505⟩,⟨⟨Z592,(R (R Z5432 u27 27) u91 91),Z592,Z592⟩,⟨Z1458,Z6292,Z1458,Z1458⟩,⟨(R Z2608 u116 116),(R Z7737 u28 28),(R Z2608 u116 116),(R Z2608 u116 116)⟩,Z4082⟩,⟨⟨Z765,Z5600,Z765,Z765⟩,⟨(R u100 Z1739 100),Z6500,(R u100 Z1739 100),(R u100 Z1739 100)⟩,(R (R Z2927 u104 104) u116 116),Z4793⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4833,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z843 65),Z5641,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R (R u100 (R Z1865 u99 99) 100) u104 104) u116 116),(R Z6556 u28 28),(R (R (R u100 (R Z1865 u99 99) 100) u104 104) u116 116),(R (R (R u100 (R Z1865 u99 99) 100) u104 104) u116 116)⟩,(R u121 Z2959 121)⟩,⟨⟨(R Z298 u69 69),Z5045,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1054,(R Z5869 u117 117),Z1054,Z1054⟩,⟨Z2177,(R Z6883 u116 116),Z2177,Z2177⟩,Z3327⟩,⟨⟨Z477,Z5341,Z477,Z477⟩,⟨(R u84 Z1221 84),(R Z6150 u104 104),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u63 Z2404 63),(R (R Z7444 u28 28) u80 80),(R u63 Z2404 63),(R u63 Z2404 63)⟩,Z3641⟩,⟨⟨Z638,(R (R (R Z5469 u27 27) u91 91) u117 117),Z638,Z638⟩,⟨(R u63 Z1562 63),Z6352,(R u63 Z1562 63),(R u63 Z1562 63)⟩,Z2668,(R (R Z4349 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4879 u117 117),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z897,Z5730,Z897,Z897⟩,⟨(R u37 Z1925 37),(R Z6622 u116 116),(R u37 Z1925 37),(R u37 Z1925 37)⟩,(R u121 (R u107 Z3058 107) 121)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R (R (R Z5218 u27 27) u91 91) u117 117),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨Z1103,Z5994,Z1103,Z1103⟩,⟨(R u107 (R Z2240 u99 99) 107),(R Z6922 u28 28),(R u107 (R Z2240 u99 99) 107),(R u107 (R Z2240 u99 99) 107)⟩,Z3385⟩,⟨⟨(R Z514 u27 27),Z5379,(R Z514 u27 27),(R Z514 u27 27)⟩,⟨(R u121 Z1279 121),Z6192,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2472,(R Z7537 u116 116),Z2472,Z2472⟩,Z3725⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),(R (R Z5496 u27 27) u91 91),(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z6406,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,Z2825,Z4666⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4937 u27 27) u91 91),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z942 u20 20) u27 27),Z5774,(R (R Z942 u20 20) u27 27),(R (R Z942 u20 20) u27 27)⟩,⟨(R u7 Z1987 7),(R Z6704 u116 116),(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u126 Z3200 126)⟩,⟨⟨Z387,Z5270,Z387,Z387⟩,⟨(R u7 Z1143 7),Z6052,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u107 (R u100 Z2276 100) 107),Z7059,(R u107 (R u100 Z2276 100) 107),(R u107 (R u100 Z2276 100) 107)⟩,Z3447⟩,⟨⟨Z559,(R Z5413 u117 117),Z559,Z559⟩,⟨(R Z1340 u94 94),Z6244,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R u121 Z2541 121),(R Z7653 u99 99),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3986⟩,⟨⟨(R u7 Z722 7),Z5549,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R Z1706 u99 99) u101 101),(R Z6456 u28 28),(R (R Z1706 u99 99) u101 101),(R (R Z1706 u99 99) u101 101)⟩,(R (R Z2877 u117 117) u127 127),Z4774⟩⟩,⟨⟨⟨(R u100 (R u84 Z186 84) 100),Z4971,(R u100 (R u84 Z186 84) 100),(R u100 (R u84 Z186 84) 100)⟩,⟨(R (R u84 Z1018 84) u116 116),(R Z5833 u117 117),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z6755,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,(R u126 Z3302 126)⟩,⟨⟨Z443,Z5305,Z443,Z443⟩,⟨Z1184,(R Z6110 u80 80),Z1184,Z1184⟩,⟨(R Z2342 u101 101),(R Z7217 u28 28),(R Z2342 u101 101),(R Z2342 u101 101)⟩,Z3521⟩,⟨⟨(R Z597 u80 80),(R (R Z5437 u27 27) u91 91),(R Z597 u80 80),(R Z597 u80 80)⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),(R Z6304 u80 80),(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨Z2613,(R (R (R Z7749 u28 28) u99 99) u104 104),Z2613,Z2613⟩,Z4246⟩,⟨⟨Z772,Z5609,Z772,Z772⟩,⟨Z1744,(R Z6514 u104 104),Z1744,Z1744⟩,(R u57 Z2939 57),(R (R Z4799 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4849,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z854 65),(R Z5647 u117 117),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R (R u100 (R Z1869 u99 99) 100) u104 104) u116 116),(R Z6568 u28 28),(R (R (R u100 (R Z1869 u99 99) 100) u104 104) u116 116),(R (R (R u100 (R Z1869 u99 99) 100) u104 104) u116 116)⟩,(R u121 Z2963 121)⟩,⟨⟨(R u7 Z316 7),Z5054,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R Z1073 u69 69) u117 117),Z5962,(R (R Z1073 u69 69) u117 117),(R (R Z1073 u69 69) u117 117)⟩,⟨Z2186,Z6887,Z2186,Z2186⟩,Z3353⟩,⟨⟨Z482,Z5350,Z482,Z482⟩,⟨(R u84 Z1226 84),(R Z6162 u116 116),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R Z2423 u43 43),(R (R (R Z7451 u28 28) u80 80) u116 116),(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z3647⟩,⟨⟨(R Z647 u69 69),(R (R Z5482 u27 27) u91 91),(R Z647 u69 69),(R Z647 u69 69)⟩,⟨Z1581,(R Z6362 u28 28),Z1581,Z1581⟩,(R (R Z2691 u20 20) u36 36),(R (R Z4362 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4886,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z903 84),Z5741,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R (R (R Z1950 u46 46) u54 54) u166 166),(R Z6644 u99 99),(R (R (R Z1950 u46 46) u54 54) u166 166),(R (R (R Z1950 u46 46) u54 54) u166 166)⟩,(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188)⟩,⟨⟨(R u7 Z337 7),Z5227,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1114,(R Z6010 u104 104),Z1114,Z1114⟩,⟨Z2255,(R Z6961 u28 28),Z2255,Z2255⟩,Z3412⟩,⟨⟨(R u107 Z523 107),Z5395,(R u107 Z523 107),(R u107 Z523 107)⟩,⟨Z1296,Z6200,Z1296,Z1296⟩,⟨(R (R (R Z2480 u46 46) u64 64) u176 176),(R Z7589 u28 28),(R (R (R Z2480 u46 46) u64 64) u176 176),(R (R (R Z2480 u46 46) u64 64) u176 176)⟩,Z3756⟩,⟨⟨(R (R Z701 u80 80) u94 94),(R (R Z5501 u27 27) u91 91),(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,⟨(R Z1654 u94 94),Z6416,(R Z1654 u94 94),(R Z1654 u94 94)⟩,Z2831,Z4698⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4947,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z969 u91 91),Z5781,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u7 Z1995 7),Z6713,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u126 Z3205 126)⟩,⟨⟨(R u1 Z404 1),Z5274,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u7 Z1149 7),(R Z6062 u28 28),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2281,(R (R Z7080 u80 80) u116 116),Z2281,Z2281⟩,Z3471⟩,⟨⟨Z575,(R (R Z5421 u27 27) u91 91),Z575,Z575⟩,⟨(R u84 Z1435 84),Z6258,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R Z2556 u117 117),(R (R Z7692 u28 28) u104 104),(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z4010⟩,⟨⟨(R u71 Z745 71),Z5563,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1720,(R Z6474 u104 104),Z1720,Z1720⟩,Z2888,Z4779⟩⟩,⟨⟨⟨Z267,Z4989,Z267,Z267⟩,⟨(R (R u84 Z1022 84) u116 116),Z5841,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z6789 u80 80),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,(R u126 Z3306 126)⟩,⟨⟨Z452,(R (R Z5313 u27 27) u91 91),Z452,Z452⟩,⟨Z1198,Z6118,Z1198,Z1198⟩,⟨(R Z2347 u101 101),(R Z7253 u28 28),(R Z2347 u101 101),(R Z2347 u101 101)⟩,Z3546⟩,⟨⟨Z609,(R (R Z5454 u27 27) u91 91),Z609,Z609⟩,⟨Z1484,(R (R Z6312 u28 28) u80 80),Z1484,Z1484⟩,⟨Z2623,(R Z7765 u28 28),Z2623,Z2623⟩,Z4286⟩,⟨⟨Z777,Z5614,Z777,Z777⟩,⟨(R u100 Z1751 100),(R Z6526 u116 116),(R u100 Z1751 100),(R u100 Z1751 100)⟩,(R u57 Z2947 57),(R (R Z4805 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4860,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z869,Z5710,Z869,Z869⟩,⟨(R u37 Z1877 37),Z6592,(R u37 Z1877 37),(R u37 Z1877 37)⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨(R u71 Z321 71),Z5206,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1077,Z5974,Z1077,Z1077⟩,⟨(R u107 Z2222 107),(R Z6891 u28 28),(R u107 Z2222 107),(R u107 Z2222 107)⟩,Z3372⟩,⟨⟨Z486,Z5367,Z486,Z486⟩,⟨Z1235,Z6172,Z1235,Z1235⟩,⟨(R u107 Z2432 107),(R Z7487 u80 80),(R u107 Z2432 107),(R u107 Z2432 107)⟩,Z3663⟩,⟨⟨Z652,(R (R Z5486 u27 27) u91 91),Z652,Z652⟩,⟨(R (R Z1602 u91 91) u127 127),(R Z6376 u99 99),(R (R Z1602 u91 91) u127 127),(R (R Z1602 u91 91) u127 127)⟩,(R (R (R Z2741 u54 54) u61 61) u181 181),Z4462⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4892,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z907,Z5750,Z907,Z907⟩,⟨(R (R Z1973 u101 101) u104 104),(R Z6652 u99 99),(R (R Z1973 u101 101) u104 104),(R (R Z1973 u101 101) u104 104)⟩,(R Z3119 u116 116)⟩,⟨⟨(R u7 Z341 7),Z5239,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1127 u94 94),(R Z6024 u116 116),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R (R Z2264 u36 36) u43 43),Z7001,(R (R Z2264 u36 36) u43 43),(R (R Z2264 u36 36) u43 43)⟩,Z3422⟩,⟨⟨Z546,Z5400,Z546,Z546⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R Z6216 u104 104),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R (R Z2504 u80 80) u104 104),(R Z7594 u28 28),(R (R Z2504 u80 80) u104 104),(R (R Z2504 u80 80) u104 104)⟩,Z3799⟩,⟨⟨Z705,Z5513,Z705,Z705⟩,⟨Z1659,Z6434,Z1659,Z1659⟩,(R u63 Z2840 63),(R (R Z4736 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4955 u27 27) u91 91),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z1001 84),Z5821,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z2032,Z6720,Z2032,Z2032⟩,(R u63 Z3229 63)⟩,⟨⟨(R u65 Z421 65),Z5287,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u71 Z1165 71),(R Z6076 u99 99),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u100 Z2286 100),(R (R Z7130 u28 28) u99 99),(R u100 Z2286 100),(R u100 Z2286 100)⟩,Z3498⟩,⟨⟨Z582,(R (R Z5426 u27 27) u91 91),Z582,Z582⟩,⟨Z1439,(R Z6276 u104 104),Z1439,Z1439⟩,⟨(R (R (R Z2582 u54 54) u58 58) u178 178),(R Z7728 u116 116),(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R (R Z2582 u54 54) u58 58) u178 178)⟩,Z4038⟩,⟨⟨(R u71 Z751 71),Z5578,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1732,(R Z6488 u116 116),Z1732,Z1732⟩,(R (R (R Z2902 u54 54) u64 64) u184 184),(R (R Z4784 u27 27) u91 91)⟩⟩,⟨⟨⟨Z287,Z5015,Z287,Z287⟩,⟨Z1030,Z5850,Z1030,Z1030⟩,⟨(R u121 Z2128 121),Z6818,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3319⟩,⟨⟨Z459,(R (R Z5319 u27 27) u91 91),Z459,Z459⟩,⟨(R Z1207 u20 20),Z6128,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u126 Z2384 126),(R (R Z7297 u28 28) u80 80),(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3551⟩,⟨⟨(R Z621 u5 5),(R (R Z5459 u27 27) u91 91),(R Z621 u5 5),(R Z621 u5 5)⟩,⟨(R Z1495 u94 94),(R (R Z6324 u80 80) u99 99),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2657,(R (R Z7780 u99 99) u116 116),Z2657,Z2657⟩,(R (R Z4313 u27 27) u91 91)⟩,⟨⟨Z783,Z5627,Z783,Z783⟩,⟨Z1757,(R Z6534 u28 28),Z1757,Z1757⟩,(R u121 Z2951 121),(R (R (R Z4809 u27 27) u91 91) u117 117)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29710 ok29710)
