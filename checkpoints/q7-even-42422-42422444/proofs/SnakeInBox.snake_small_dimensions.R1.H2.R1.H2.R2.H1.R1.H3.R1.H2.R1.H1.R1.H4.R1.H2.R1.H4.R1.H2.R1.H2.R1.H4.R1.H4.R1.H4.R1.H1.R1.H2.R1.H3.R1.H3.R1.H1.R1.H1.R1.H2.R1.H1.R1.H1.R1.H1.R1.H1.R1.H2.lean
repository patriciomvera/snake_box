import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s34056 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 819749693805658136) (lf 90117) (lf 90117)) (node (lf 15235113123) (lf 8412679166894570913844) (lf 15235113123) (lf 15235113123)) (node (lf 1605768) (lf 1130493676758532122) (lf 1605768) (lf 1605768)) (node (lf 2056437) (lf 8781505950983259668512) (lf 2056437) (lf 2056437))) (node (node (lf 80999653353768227677749252) (lf 136347495645208) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 97318121824421) (lf 1116992771199942710) (lf 97318121824421) (lf 97318121824421)) (node (lf 48384216547348) (lf 1130534361507938372) (lf 48384216547348) (lf 48384216547348)) (node (lf 3178761) (lf 104460584615998) (lf 3178761) (lf 3178761))) (node (node (lf 29139004497941) (lf 810740297943646248) (lf 29139004497941) (lf 29139004497941)) (node (lf 97318323159184) (lf 1008922871206723668) (lf 97318323159184) (lf 97318323159184)) (node (lf 794711) (lf 7231817308207136849932) (lf 794711) (lf 794711)) (lf 3277145)) (node (node (lf 102265185861787) (lf 819749696221659180) (lf 102265185861787) (lf 102265185861787)) (node (lf 4228341815) (lf 9150621013826612281444) (lf 4228341815) (lf 4228341815)) (node (lf 62129454243881) (lf 7010483406417541988374) (lf 62129454243881) (lf 62129454243881)) (lf 1080976068271767563))) (node (node (node (lf 1597575) (lf 1008905279020367896) (lf 1597575) (lf 1597575)) (node (lf 125905692598437) (lf 1026919678201331764) (lf 125905692598437) (lf 125905692598437)) (node (lf 13826089154) (lf 1130511269347491872) (lf 13826089154) (lf 13826089154)) (node (lf 8121147495) (lf 7010510435711887654948) (lf 8121147495) (lf 8121147495))) (node (node (lf 139275) (lf 9150341751067296202780) (lf 139275) (lf 139275)) (node (lf 90068884532267570048622602) (lf 1026922976333479994) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 5973401623) (lf 630578719991365640) (lf 5973401623) (lf 5973401623)) (node (lf 3293455) (lf 972888576092667978) (lf 3293455) (lf 3293455))) (node (node (lf 7822230220957683957892) (lf 837761895707918376) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 16376045732) (lf 1117009263874359380) (lf 16376045732) (lf 16376045732)) (node (lf 140752589619360) (lf 7969732107153134878732) (lf 140752589619360) (lf 140752589619360)) (lf 100064618266648)) (node (node (lf 88521223348365) (lf 954857686116761644) (lf 88521223348365) (lf 88521223348365)) (node (lf 4228259873) (lf 137997836664840) (lf 4228259873) (lf 4228259873)) (node (lf 58830449360938) (lf 7969849206241004863510) (lf 58830449360938) (lf 58830449360938)) (lf 9060565082))) (node (node (node (lf 10000343173) (lf 1116992771199516696) (lf 10000343173) (lf 10000343173)) (node (lf 88858040197222780681601030) (lf 837769593363054646) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 8707854107422429315212) (lf 1130534359360454692) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 8121032793) (lf 855775195645329446) (lf 8121032793) (lf 8121032793))) (node (node (lf 1140957193) (lf 918820093004709916) (lf 1140957193) (lf 1140957193)) (node (lf 97318390292645) (lf 9150666026733141884986) (lf 97318390292645) (lf 97318390292645)) (node (lf 48934106603545) (lf 7453250292487068925960) (lf 48934106603545) (lf 48934106603545)) (lf 3244321)) (node (node (lf 7896026205551422750854) (lf 8486466136592473571368) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1107989974220062870) (lf 1035945569153761366) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 57181383442500) (lf 909804095509413900) (lf 57181383442500) (lf 57181383442500)) (lf 92368037298216)) (node (node (lf 516127) (lf 9150611975841031946284) (lf 516127) (lf 516127)) (node (lf 46734412128323) (lf 1130511268005314572) (lf 46734412128323) (lf 46734412128323)) (node (lf 7449960495) (lf 6493974574551758274586) (lf 7449960495) (lf 7449960495)) (lf 1117019160485757030))) (node (node (node (lf 1122313) (lf 1035944469373550616) (lf 1122313) (lf 1122313)) (node (lf 3288670247) (lf 9150548930943806783542) (lf 3288670247) (lf 3288670247)) (node (lf 12396644407632502292496) (lf 138000118644778) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 1153058959936815324) (lf 8781560002974881234992) (lf 1153058959936815324) (lf 1153058959936815324))) (node (node (lf 792721505079361672) (lf 9150611967044938924060) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 7449468971) (lf 9150593979034708475980) (lf 7449468971) (lf 7449468971)) (node (lf 136904298930389) (lf 7010429357724455305228) (lf 136904298930389) (lf 136904298930389)) (lf 3350935)) (node (node (lf 48930482233353) (lf 8855473075661373751336) (lf 48930482233353) (lf 48930482233353)) (node (lf 8120508441) (lf 1080990361923141722) (lf 8120508441) (lf 8120508441)) (node (lf 56631493189671) (lf 720657309608706068) (lf 56631493189671) (lf 56631493189671)) (lf 1008905279020367883)) (node (node (lf 123705863938193) (lf 9150422829054728552500) (lf 123705863938193) (lf 123705863938193)) (node (lf 14295801989) (lf 137998642053140) (lf 14295801989) (lf 14295801989)) (node (lf 132507192107185) (lf 84669375315994) (lf 132507192107185) (lf 132507192107185)) (lf 1116978477548142616)))) (node (node (node (node (lf 155659) (lf 1008900880973791256) (lf 155659) (lf 155659)) (node (lf 55528357437477) (lf 1008905279020679220) (lf 55528357437477) (lf 55528357437477)) (node (lf 1663051) (lf 1130507970409906202) (lf 1663051) (lf 1663051)) (node (lf 2023651) (lf 87966299504672) (lf 2023651) (lf 2023651))) (node (node (lf 86321394720901) (lf 1080987063388209176) (lf 86321394720901) (lf 86321394720901)) (node (lf 96768366002340) (lf 9150503897146556252218) (lf 96768366002340) (lf 96768366002340)) (node (lf 119311307530437) (lf 138004682096710) (lf 119311307530437) (lf 119311307530437)) (node (lf 3293449) (lf 1071961172301643838) (lf 3293449) (lf 3293449))) (node (node (lf 83417800140907063963435012) (lf 810740299017388072) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 131953274978448) (lf 8412724220483030745172) (lf 131953274978448) (lf 131953274978448)) (node (lf 745559) (lf 7969687071156861091852) (lf 745559) (lf 745559)) (lf 3342687)) (node (node (lf 18143888236565) (lf 9150404810258172526636) (lf 18143888236565) (lf 18143888236565)) (node (lf 4228341815) (lf 1117019159479009382) (lf 4228341815) (lf 4228341815)) (node (lf 66527500738601) (lf 720658410730946582) (lf 66527500738601) (lf 66527500738601)) (lf 1035944469373550603))) (node (node (node (lf 873787397950718084) (lf 1080962874132037656) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 99517413499013) (lf 8855473082258443518004) (lf 99517413499013) (lf 99517413499013)) (node (lf 42336231399437) (lf 137999447556128) (lf 42336231399437) (lf 42336231399437)) (node (lf 974935) (lf 7969786163542802956324) (lf 974935) (lf 974935))) (node (node (lf 647179) (lf 8412526031313100505116) (lf 647179) (lf 647179)) (node (lf 11544125602) (lf 1116994970223067194) (lf 11544125602) (lf 11544125602)) (node (lf 5839052823) (lf 5682272789415183171592) (lf 5839052823) (lf 5839052823)) (node (lf 3162391) (lf 1071975465952804952) (lf 3162391) (lf 3162391))) (node (node (lf 84022336846697872777953286) (lf 918826689000734760) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 4228309031) (lf 1035945568885227606) (lf 4228309031) (lf 4228309031)) (node (lf 7181475939) (lf 765688907835981836) (lf 7181475939) (lf 7181475939)) (lf 125353386082328)) (node (node (lf 990878240020267148) (lf 8265105209906579554348) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 4765294659) (lf 137997836943368) (lf 4765294659) (lf 4765294659)) (node (lf 15906676941) (lf 882787995705966614) (lf 15906676941) (lf 15906676941)) (lf 136348502523994))) (node (node (node (lf 11074117765) (lf 1116994970222805016) (lf 11074117765) (lf 11074117765)) (node (lf 88859811120685952352403462) (lf 8265060179407863906358) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 5436465223) (lf 1130511269750145062) (lf 5436465223) (lf 5436465223)) (node (lf 136905708437720) (lf 8781505956480817807402) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 2214731785) (lf 8486457122796149047324) (lf 2214731785) (lf 2214731785)) (node (lf 97318390243469) (lf 9150539935839179931724) (lf 97318390243469) (lf 97318390243469)) (node (lf 66526963769429) (lf 7969849198544423469064) (lf 66526963769429) (lf 66526963769429)) (lf 3227943)) (node (node (lf 48929945346069) (lf 1008898681950912552) (lf 48929945346069) (lf 48929945346069)) (node (lf 450601) (lf 1117010363385987158) (lf 450601) (lf 450601)) (node (lf 130307497435301) (lf 8781559983183671934988) (lf 130307497435301) (lf 130307497435301)) (lf 94567060422700)) (node (node (lf 10671579287) (lf 9150666019036560490540) (lf 10671579287) (lf 10671579287)) (node (lf 11953868503918561476612) (lf 1130534357749841932) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 131957436235982) (lf 720660608143589402) (lf 131957436235982) (lf 131957436235982)) (lf 136347495776267))) (node (node (node (lf 9740061023700435124228) (lf 117653784674328) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 7046766631) (lf 1080963973643976758) (lf 7046766631) (lf 7046766631)) (node (lf 1728595) (lf 1130514568956166192) (lf 1728595) (lf 1728595)) (node (lf 7919747134) (lf 1071953475720249392) (lf 7919747134) (lf 7919747134))) (node (node (lf 1812127763) (lf 1080949679992946716) (lf 1812127763) (lf 1812127763)) (node (lf 1450033) (lf 1035940071595622476) (lf 1450033) (lf 1450033)) (node (lf 6107586635) (lf 666609716033650700) (lf 6107586635) (lf 6107586635)) (lf 3211591)) (node (node (lf 32437539397651) (lf 6715425585324827770924) (lf 32437539397651) (lf 32437539397651)) (node (lf 34638576050203) (lf 1117024657037197402) (lf 34638576050203) (lf 34638576050203)) (node (lf 131407143526567) (lf 738671707447132180) (lf 131407143526567) (lf 131407143526567)) (lf 1080962874132037643)) (node (node (lf 1008894837821505680) (lf 918833287144243252) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 125907840311429) (lf 1130493676490096662) (lf 125907840311429) (lf 125907840311429)) (node (lf 132507124990128) (lf 7010555469509138186272) (lf 132507124990128) (lf 132507124990128)) (lf 837761893560287256)))) (node (node (node (node (lf 548883) (lf 1080958476085461016) (lf 548883) (lf 548883)) (node (lf 88255274414891845003001860) (lf 1080962874132348980) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 58829979607107) (lf 137999044706330) (lf 58829979607107) (lf 58829979607107)) (node (lf 1859795) (lf 909815091028377632) (lf 1859795) (lf 1859795))) (node (node (lf 112710479093893) (lf 1117018059967332376) (lf 112710479093893) (lf 112710479093893)) (node (lf 96768365985928) (lf 954865382698156090) (lf 96768365985928) (lf 96768365985928)) (node (lf 119311307415701) (lf 16845176912) (lf 119311307415701) (lf 119311307415701)) (node (lf 3244301) (lf 111056043720774) (lf 3244301) (lf 3244301))) (node (node (lf 99516339626117) (lf 7527091329569755938856) (lf 99516339626117) (lf 99516339626117)) (node (lf 3557187603) (lf 9150593983432754987092) (lf 3557187603) (lf 3557187603)) (node (lf 6510223393) (lf 7010483400919983849484) (lf 6510223393) (lf 6510223393)) (lf 3285391)) (node (node (lf 17594132414484) (lf 918828888023990316) (lf 17594132414484) (lf 17594132414484)) (node (lf 105015911309471) (lf 1130485978969063432) (lf 105015911309471) (lf 105015911309471)) (node (lf 13282196226605860044840) (lf 765694407004733462) (lf 13282196226605860044840) (lf 13282196226605860044840)) (lf 117656804606038))) (node (node (node (lf 2483101701) (lf 954863182198259736) (lf 2483101701) (lf 2483101701)) (node (lf 6641602578041397330052) (lf 9150666023434607001652) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 42336164282380) (lf 1130500274499485732) (lf 42336164282380) (lf 42336164282380)) (node (lf 16712130775) (lf 8781505953182282924068) (lf 16712130775) (lf 16712130775))) (node (node (lf 1187975) (lf 6863008536317934354460) (lf 1187975) (lf 1187975)) (node (lf 1417261) (lf 1026922976736215098) (lf 1417261) (lf 1417261)) (node (lf 118761685926038) (lf 7969669054559328321544) (lf 118761685926038) (lf 118761685926038)) (lf 3293463)) (node (node (lf 84023517546408279781031942) (lf 7896161319033439420456) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 105015642742935) (lf 8412724221582542372950) (lf 105015642742935) (lf 105015642742935)) (node (lf 15369789635) (lf 7453277316283856453644) (lf 15369789635) (lf 15369789635)) (lf 7113736203)) (node (node (lf 2214846487) (lf 1035922479141044268) (lf 2214846487) (lf 2214846487)) (node (lf 6644392003) (lf 1130485979237498892) (lf 6644392003) (lf 6644392003)) (node (lf 1957999) (lf 82470351978518) (lf 1957999) (lf 1957999)) (lf 1035951066443415563))) (node (node (node (lf 13221798021) (lf 1026932871938015256) (lf 13221798021) (lf 13221798021)) (node (lf 127005875298467) (lf 8265096208204882935862) (lf 127005875298467) (lf 127005875298467)) (node (lf 647243) (lf 1130534359494672422) (lf 647243) (lf 647243)) (node (lf 2056429) (lf 8781505959779352690736) (lf 2056429) (lf 2056429))) (node (node (lf 5436088337) (lf 1035913683048022044) (lf 5436088337) (lf 5436088337)) (node (lf 1062944631225090188) (lf 9150548943038434689100) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 12691900407449987498008) (lf 972852293282758664) (lf 12691900407449987498008) (lf 12691900407449987498008)) (lf 3195179)) (node (node (lf 1677910025) (lf 1116985074618417192) (lf 1677910025) (lf 1677910025)) (node (lf 434217) (lf 123152416637018) (lf 434217) (lf 434217)) (node (lf 9003074083391570215076) (lf 5903633724897170210836) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 94565113888779)) (node (node (lf 1318945) (lf 8264961099116549947444) (lf 1318945) (lf 1318945)) (node (lf 15369543875) (lf 1130493676355878932) (lf 15369543875) (lf 15369543875)) (node (lf 1974385) (lf 7453223280784909303834) (lf 1974385) (lf 1974385)) (lf 819740897712504856))) (node (node (node (lf 11342520453) (lf 117654858416152) (lf 11342520453) (lf 11342520453)) (node (lf 57727649128485) (lf 8855446061760190873654) (lf 57727649128485) (lf 57727649128485)) (node (lf 14430150867) (lf 1130511271360757822) (lf 14430150867) (lf 14430150867)) (node (lf 141303889133792) (lf 8781532989073698357310) (lf 141303889133792) (lf 141303889133792))) (node (node (lf 10403094675) (lf 7527046293573482151976) (lf 10403094675) (lf 10403094675)) (node (lf 62125695672361) (lf 9150666036628746534988) (lf 62125695672361) (lf 62125695672361)) (node (lf 15101305037) (lf 6493929530858903093260) (lf 15101305037) (lf 15101305037)) (lf 3342663)) (node (node (lf 50031738707987) (lf 810742496966901804) (lf 50031738707987) (lf 50031738707987)) (node (lf 34088820228122) (lf 9150612004428334268512) (lf 34088820228122) (lf 34088820228122)) (node (lf 130857387704486) (lf 81370840432660) (lf 130857387704486) (lf 130857387704486)) (lf 1116992772206690358)) (node (node (lf 2617548835) (lf 8265096207105371308084) (lf 2617548835) (lf 2617548835)) (node (lf 12027664488512300269574) (lf 1130507970141470742) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 974947) (lf 792721500716531744) (lf 974947) (lf 974947)) (lf 92365016858648)))) (node (node (node (node (lf 1335429) (lf 918833285130780696) (lf 1335429) (lf 1335429)) (node (lf 125905692565667) (lf 1008905279691817012) (lf 125905692565667) (lf 125905692565667)) (node (lf 113263389532354) (lf 1130494776672829472) (lf 113263389532354) (lf 113263389532354)) (node (lf 2007253) (lf 1071944679627030560) (lf 2007253) (lf 2007253))) (node (node (lf 918820095555379332) (lf 131948912394264) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 58827831877675) (lf 963872581952913466) (lf 58827831877675) (lf 58827831877675)) (node (lf 9003002017000365523092) (lf 5460866824533992112136) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3162383) (lf 6979977286) (lf 3162383) (lf 3162383))) (node (node (lf 810733704834072708) (lf 8412535045109425029160) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 3557187621) (lf 1035944469642133588) (lf 3557187621) (lf 3557187621)) (node (lf 141302345441441) (lf 7969714092754625363980) (lf 141302345441441) (lf 141302345441441)) (lf 3219847)) (node (node (lf 88521223397525) (lf 8855355984270085161004) (lf 88521223397525) (lf 88521223397525)) (node (lf 12819284126) (lf 1130494775062216712) (lf 12819284126) (lf 12819284126)) (node (lf 58830516477995) (lf 7969786155846221561878) (lf 58830516477995) (lf 58830516477995)) (lf 117656804737110))) (node (node (node (lf 4630618117) (lf 1026920777309929496) (lf 4630618117) (lf 4630618117)) (node (lf 8412526040113556504708) (lf 837769592289312822) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1062970472097464516) (lf 1130514568150859812) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 16577650871) (lf 8781442903887011250214) (lf 16577650871) (lf 16577650871))) (node (node (lf 1695879) (lf 837755299711893532) (lf 1695879) (lf 1695879)) (node (lf 26391299309604) (lf 8855473085556978401338) (lf 26391299309604) (lf 26391299309604)) (node (lf 135254360342678) (lf 7010483398720960593928) (lf 135254360342678) (lf 135254360342678)) (lf 3244315)) (node (node (lf 819742003734659206) (lf 8855392010868080934952) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 104465886920854) (lf 9150593984532266614870) (lf 104465886920854) (lf 104465886920854)) (node (lf 1035953273856082082) (lf 855760899712466956) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 1035913683047514123)) (node (node (lf 4228112411) (lf 1008900881645305900) (lf 4228112411) (lf 4228112411)) (node (lf 14161633475) (lf 1130494775330652172) (lf 14161633475) (lf 14161633475)) (node (lf 62129856897071) (lf 1071939182068891670) (lf 62129856897071) (lf 62129856897071)) (lf 1117015861950873696))) (node (node (node (lf 581639) (lf 963886874261880856) (lf 581639) (lf 581639)) (node (lf 1035927981061849222) (lf 9150539923744552026166) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 909391) (lf 138000118366250) (lf 909391) (lf 909391)) (node (lf 2105565) (lf 96764003139632) (lf 2105565) (lf 2105565))) (node (node (lf 11879456909) (lf 9150593952646429409308) (lf 11879456909) (lf 11879456909)) (node (lf 4228259887) (lf 1117004865827717196) (lf 4228259887) (lf 4228259887)) (node (lf 15101272279) (lf 6051198665889813790732) (lf 15101272279) (lf 15101272279)) (lf 3178801)) (node (node (lf 48930482233365) (lf 9150593959243499175976) (lf 48930482233365) (lf 48930482233365)) (node (lf 8120606745) (lf 125351439925338) (lf 8120606745) (lf 8120606745)) (node (lf 61029942616135) (lf 6125039689778361270292) (lf 61029942616135) (lf 61029942616135)) (lf 954862082686615563)) (node (node (lf 53328528744465) (lf 9150404814656219037748) (lf 53328528744465) (lf 53328528744465)) (node (lf 14295867589) (lf 1130507970007253012) (lf 14295867589) (lf 14295867589)) (node (lf 62129454063665) (lf 792718202181648410) (lf 62129454063665) (lf 62129454063665)) (lf 1026906483658555416))) (node (node (node (lf 352267) (lf 125351037190168) (lf 352267) (lf 352267)) (node (lf 3288670217) (lf 9150611981338590085174) (lf 3288670217) (lf 3288670217)) (node (lf 14430134419) (lf 138001460822078) (lf 14430134419) (lf 14430134419)) (node (lf 3252619) (lf 1071961172301365310) (lf 3252619) (lf 3252619))) (node (node (lf 14161240211) (lf 9150359772062875484200) (lf 14161240211) (lf 14161240211)) (node (lf 97318390276241) (lf 8486466160781729382484) (lf 97318390276241) (lf 97318390276241)) (node (lf 14832738461) (lf 675616916899020812) (lf 14832738461) (lf 14832738461)) (lf 3211601)) (node (node (lf 85232590957989897410068490) (lf 9150395803058917769260) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 137451705688218) (lf 1080987063388291168) (lf 137451705688218) (lf 137451705688218)) (node (lf 62129454243941) (lf 7969687076654419230742) (lf 62129454243941) (lf 62129454243941)) (lf 1008918475777507404)) (node (node (lf 11476967587) (lf 8855392017465150701620) (lf 11476967587) (lf 11476967587)) (node (lf 98531217821735768159698950) (lf 137998776270870) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 811059) (lf 7231979448788838760480) (lf 811059) (lf 811059)) (lf 92366090600472))))) (node (node (node (node (node (lf 155653) (lf 918828887084204056) (lf 155653) (lf 155653)) (node (lf 1017906985415508131) (lf 963869283418030132) (lf 1017906985415508131) (lf 1017906985415508131)) (node (lf 14497120392) (lf 1130494776270176282) (lf 14497120392) (lf 14497120392)) (node (lf 2007267) (lf 882793492593016864) (lf 2007267) (lf 2007267))) (node (node (lf 81000833945388945089052676) (lf 1026943867054456856) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 92919941079177) (lf 9150666024534118629430) (lf 92919941079177) (lf 92919941079177)) (node (lf 396363501956268052) (lf 138002265882694) (lf 396363501956268052) (lf 396363501956268052)) (node (lf 3211529) (lf 1071961172301447230) (lf 3211529) (lf 3211529))) (node (node (lf 46731190542357) (lf 8264952085320225423400) (lf 46731190542357) (lf 46731190542357)) (node (lf 131953275011240) (lf 1035944469373599828) (lf 131953275011240) (lf 131953275011240)) (node (lf 6510272543) (lf 693631313126834188) (lf 6510272543) (lf 6510272543)) (lf 3342681)) (node (node (lf 102265051635858) (lf 8264961094718503436332) (lf 102265051635858) (lf 102265051635858)) (node (lf 516155) (lf 1080989262411546724) (lf 516155) (lf 516155)) (node (lf 66527500754985) (lf 720658408449245206) (lf 66527500754985) (lf 66527500754985)) (lf 116554273030155))) (node (node (node (lf 1335443) (lf 1026919677798285336) (lf 1335443) (lf 1335443)) (node (lf 99517145063557) (lf 8855464075059188760628) (lf 99517145063557) (lf 99517145063557)) (node (lf 1679437) (lf 137999447277600) (lf 1679437) (lf 1679437)) (node (lf 8121147479) (lf 7969741127546529169444) (lf 8121147479) (lf 8121147479))) (node (node (lf 385041) (lf 6641602571436743295004) (lf 385041) (lf 385041)) (node (lf 90068884532267569981440010) (lf 1035930175722438714) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 48934106488855) (lf 5534689829625983565832) (lf 48934106488855) (lf 48934106488855)) (node (lf 3326223) (lf 111057654382666) (lf 3326223) (lf 3326223))) (node (node (lf 954862087519248516) (lf 8264979106917989695528) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 16376045716) (lf 9150666041026793046100) (lf 16376045716) (lf 16376045716)) (node (lf 1153045214430691488) (lf 7453232280287582666764) (lf 1153045214430691488) (lf 1153045214430691488)) (lf 117656804573208)) (node (node (lf 720662262378037388) (lf 8855392013067104190508) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 401441) (lf 1130514566271811592) (lf 401441) (lf 401441)) (node (lf 16175177957) (lf 855766399552307222) (lf 16175177957) (lf 16175177957)) (lf 7114276875))) (node (node (node (lf 11074084997) (lf 954865381221548056) (lf 11074084997) (lf 11074084997)) (node (lf 88859811084653856798556166) (lf 9150422830154240180278) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1062970472097415308) (lf 1130496976098770982) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 66528373178456) (lf 855777392386883626) (lf 66528373178456) (lf 66528373178456))) (node (node (lf 2214731789) (lf 8855355975473992138780) (lf 2214731789) (lf 2214731789)) (node (lf 97318390292621) (lf 7896161338824648720460) (lf 97318390292621) (lf 97318390292621)) (node (lf 66526963769431) (lf 792708305905909768) (lf 66526963769431) (lf 66526963769431)) (lf 3277089)) (node (node (lf 18143619768341) (lf 963862686348263464) (lf 18143619768341) (lf 18143619768341)) (node (lf 450613) (lf 8855473100950141190230) (lf 450613) (lf 450613)) (node (lf 57181383442468) (lf 76971183226892) (lf 57181383442468) (lf 57181383442468)) (lf 1116985075625295912)) (node (node (lf 10805829787) (lf 8855473077860397006892) (lf 10805829787) (lf 10805829787)) (node (lf 55531042086981) (lf 137998105100300) (lf 55531042086981) (lf 55531042086981)) (node (lf 110620845065368920025317422) (lf 7010483408616565243930) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 1117019159478976523))) (node (node (node (lf 22541666230281) (lf 116555346771992) (lf 22541666230281) (lf 22541666230281)) (node (lf 26940786663433) (lf 1008906378532306998) (lf 26940786663433) (lf 26940786663433)) (node (lf 12396716465226540220432) (lf 1130534359763107882) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 974959) (lf 96764003221552) (lf 974959) (lf 974959))) (node (node (lf 1204243) (lf 1035913683316555804) (lf 1204243) (lf 1204243)) (node (lf 4228243495) (lf 8486529206778466173004) (lf 4228243495) (lf 4228243495)) (node (lf 16711885013) (lf 7231790286609372577804) (lf 16711885013) (lf 16711885013)) (lf 3195205)) (node (node (lf 5972959257) (lf 9150620980841263448104) (lf 5972959257) (lf 5972959257)) (node (lf 1531963) (lf 1117019159478976602) (lf 1531963) (lf 1531963)) (node (lf 61029808136231) (lf 7969714097152671875092) (lf 61029808136231) (lf 61029808136231)) (lf 1026919677798285323)) (node (node (lf 88521290514576) (lf 7896125296833490157620) (lf 88521290514576) (lf 88521290514576)) (node (lf 15369543813) (lf 1130534358286712852) (lf 15369543813) (lf 15369543813)) (node (lf 141303419363505) (lf 972862188887408666) (lf 141303419363505) (lf 141303419363505)) (lf 774711497837576216)))) (node (node (node (node (lf 286731) (lf 1026915279751708696) (lf 286731) (lf 286731)) (node (lf 55528894308389) (lf 1026919677798596660) (lf 55528894308389) (lf 55528894308389)) (node (lf 58829040083011) (lf 1130511268944838682) (lf 58829040083011) (lf 58829040083011)) (node (lf 2023635) (lf 972865486348402720) (lf 2023635) (lf 2023635))) (node (node (lf 112710479126669) (lf 1117015860944044056) (lf 112710479126669) (lf 112710479126669)) (node (lf 792726454291169416) (lf 7896161328929044070458) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 119311307530389) (lf 138002265931850) (lf 119311307530389) (lf 119311307530389)) (node (lf 3326217) (lf 107759119417412) (lf 3326217) (lf 3326217))) (node (node (lf 99516339626131) (lf 8855247895680004816936) (lf 99516339626131) (lf 99516339626131)) (node (lf 3691421747) (lf 8486511196778003169364) (lf 3691421747) (lf 3691421747)) (node (lf 12913153246644708950046) (lf 8781343810401557757964) (lf 12913153246644708950046) (lf 12913153246644708950046)) (lf 3211625)) (node (node (lf 18143888236557) (lf 8412553061706957799468) (lf 18143888236557) (lf 18143888236557)) (node (lf 4228341807) (lf 9150666050922397696102) (lf 4228341807) (lf 4228341807)) (node (lf 66528037642281) (lf 8781370837496880168982) (lf 66528037642281) (lf 66528037642281)) (lf 116557293109332))) (node (node (node (lf 1089541) (lf 1116991671687872536) (lf 1089541) (lf 1089541)) (node (lf 125906229502117) (lf 9150620987438333214772) (lf 125906229502117) (lf 125906229502117)) (node (lf 44535388872717) (lf 1130534359092019232) (lf 44535388872717) (lf 44535388872717)) (node (lf 974903) (lf 792723701350400036) (lf 974903) (lf 974903))) (node (node (lf 385055) (lf 8486313007608072929308) (lf 385055) (lf 385055)) (node (lf 12483657899) (lf 8412724206189379584058) (lf 12483657899) (lf 12483657899)) (node (lf 119311441748119) (lf 5903633718300100444168) (lf 119311441748119) (lf 119311441748119)) (lf 3211543)) (node (node (lf 84023517438318590189256710) (lf 8265060171711282511912) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 4228309015) (lf 117654858448982) (lf 4228309015) (lf 4228309015)) (node (lf 7181492323) (lf 765688909446594572) (lf 7181492323) (lf 7181492323)) (lf 126452897726488)) (node (node (lf 990879889489035404) (lf 963864885371519020) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 5033746499) (lf 1130534357481406472) (lf 5033746499) (lf 5033746499)) (node (lf 15906676909) (lf 882787997316579350) (lf 15906676909) (lf 15906676909)) (lf 136347495645195))) (node (node (node (lf 13221601413) (lf 954875276826345496) (lf 13221601413) (lf 13221601413)) (node (lf 100616656707747) (lf 8486421108292781178934) (lf 100616656707747) (lf 100616656707747)) (node (lf 663631) (lf 137999849930790) (lf 663631) (lf 663631)) (node (lf 140754200461528) (lf 909820588586516522) (lf 140754200461528) (lf 140754200461528))) (node (node (lf 3288473609) (lf 954848890023739420) (lf 3288473609) (lf 3288473609)) (node (lf 792728653582860428) (lf 963882476483821644) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 53332287332377) (lf 7453367386077380771848) (lf 53332287332377) (lf 53332287332377)) (lf 3260711)) (node (node (lf 18143619768329) (lf 1026913080728829992) (lf 18143619768329) (lf 18143619768329)) (node (lf 450585) (lf 9150666042126304673878) (lf 450585) (lf 450585)) (node (lf 1099008066820260036) (lf 972854491232206860) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 1008900883591462956)) (node (node (lf 12819095707) (lf 7822239241346715402292) (lf 12819095707) (lf 12819095707)) (node (lf 11953940561512599404548) (lf 1130485979774369812) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 16108085454) (lf 7969714100451206758426) (lf 16108085454) (lf 16108085454)) (lf 756690501989793816))) (node (node (node (lf 9740061028098481635332) (lf 1008923970718318616) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 57727112241161) (lf 1116992771199811638) (lf 57727112241161) (lf 57727112241161)) (node (lf 5839167571) (lf 138000521101360) (lf 5839167571) (lf 5839167571)) (node (lf 17249018097) (lf 882809985267433534) (lf 17249018097) (lf 17249018097))) (node (node (lf 3422773267) (lf 1116978477548781596) (lf 3422773267) (lf 3422773267)) (node (lf 62125695688749) (lf 8855473095452583051340) (lf 62125695688749) (lf 62125695688749)) (node (lf 6107521051) (lf 7969660049559096819724) (lf 6107521051) (lf 6107521051)) (lf 3227975)) (node (node (lf 50029725442067) (lf 7527082324569524437036) (lf 50029725442067) (lf 50029725442067)) (node (lf 32439015923739) (lf 8486529217773582450784) (lf 32439015923739) (lf 32439015923739)) (node (lf 135805726941351) (lf 738671708118220820) (lf 135805726941351) (lf 135805726941351)) (lf 1116991672695062580)) (node (node (lf 123156108132496) (lf 9150503893848021368884) (lf 123156108132496) (lf 123156108132496)) (node (lf 125908377182341) (lf 1130494776001740822) (lf 125908377182341) (lf 125908377182341)) (node (lf 1153054011731837104) (lf 7231916398394055458848) (lf 1153054011731837104) (lf 1153054011731837104)) (lf 918826688060915736)))) (node (node (node (node (lf 548899) (lf 1116987273641295896) (lf 548899) (lf 548899)) (node (lf 99517145063587) (lf 1116991671688183860) (lf 99517145063587) (lf 99517145063587)) (node (lf 99739700883462732043010058) (lf 137999044902938) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1126035163149254866) (lf 8781559994178788212768) (lf 1126035163149254866) (lf 1126035163149254866))) (node (node (lf 112711552835717) (lf 126450951569432) (lf 112711552835717) (lf 112711552835717)) (node (lf 1400875) (lf 9150539925943575281722) (lf 1400875) (lf 1400875)) (node (lf 9003002018649834406084) (lf 138004682096720) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3260685) (lf 111057654333510) (lf 3260685) (lf 3260685))) (node (node (lf 117108525670533) (lf 7822239234749645635624) (lf 117108525670533) (lf 117108525670533)) (node (lf 3959873587) (lf 1026937270387376212) (lf 3959873587) (lf 3959873587)) (node (lf 53332287299617) (lf 720652910891106316) (lf 53332287299617) (lf 53332287299617)) (lf 3309935)) (node (node (lf 17594132414476) (lf 8265060173910305767468) (lf 17594132414476) (lf 17594132414476)) (node (lf 105015844192414) (lf 1130488177992351752) (lf 105015844192414) (lf 105015844192414)) (node (lf 61030076801099) (lf 7231916392896497319958) (lf 61030076801099) (lf 61030076801099)) (lf 1008923973335646294))) (node (node (node (lf 4630585349) (lf 963870381587218456) (lf 4630585349) (lf 4630585349)) (node (lf 8412526040113757855906) (lf 7527109351664846848054) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 121509793849541) (lf 1130507971080994852) (lf 121509793849541) (lf 121509793849541)) (node (lf 16712130743) (lf 7969903257133114802212) (lf 16712130743) (lf 16712130743))) (node (node (lf 1302673) (lf 819740901202378780) (lf 1302673) (lf 1302673)) (node (lf 26941055131685) (lf 8855464078357723643962) (lf 26941055131685) (lf 26941055131685)) (node (lf 1108004270019068054) (lf 675614717875765256) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 3326231)) (node (node (lf 100615985488019) (lf 8265096200508301541416) (lf 100615985488019) (lf 100615985488019)) (node (lf 135802505322663) (lf 8486511197877514797142) (lf 135802505322663) (lf 135802505322663)) (node (lf 15369789603) (lf 792710505600253964) (lf 15369789603) (lf 15369789603)) (lf 131950455947288)) (node (node (lf 4228128799) (lf 94565114265644) (lf 4228128799) (lf 4228128799)) (node (lf 13624713411) (lf 1130488178260787212) (lf 13624713411) (lf 13624713411)) (node (lf 62129856929895) (lf 909809593470238742) (lf 62129856929895) (lf 62129856929895)) (lf 123154362876000))) (node (node (node (lf 73735) (lf 1035940071326973976) (lf 73735) (lf 73735)) (node (lf 819747502366670982) (lf 8412670160794827784246) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 7449731147) (lf 1130500274902138922) (lf 7449731147) (lf 7449731147)) (node (lf 2056413) (lf 882802288686039088) (lf 2056413) (lf 2056413))) (node (node (lf 5436219409) (lf 85769021243420) (lf 5436219409) (lf 5436219409)) (node (lf 1062946280693858444) (lf 1008918473160212556) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 123709622509781) (lf 5534689831825006821388) (lf 123709622509781) (lf 123709622509781)) (lf 3244331)) (node (node (lf 5972893719) (lf 8412724196293774934056) (lf 5972893719) (lf 5972893719)) (node (lf 434201) (lf 1080987063388209242) (lf 434201) (lf 434201)) (node (lf 1099008066820014244) (lf 675621314945531924) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 1080958476085461003)) (node (node (lf 2214830105) (lf 8412535051706494795828) (lf 2214830105) (lf 2214830105)) (node (lf 117111747289283) (lf 1130494775867523092) (lf 117111747289283) (lf 117111747289283)) (node (lf 62129856913489) (lf 7969732114849716273178) (lf 62129856913489) (lf 62129856913489)) (lf 918820090991050776))) (node (node (node (lf 756683911430455428) (lf 1080981565829988376) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 2751766537) (lf 9150593966940080570422) (lf 2751766537) (lf 2751766537)) (node (lf 14295916739) (lf 138001460543550) (lf 14295916739) (lf 14295916739)) (node (lf 3187075) (lf 909831583300108350) (lf 3187075) (lf 3187075))) (node (node (lf 14161191059) (lf 7895981175048344272936) (lf 14161191059) (lf 14161191059)) (node (lf 7583703085) (lf 963886874530332756) (lf 7583703085) (lf 7583703085)) (node (lf 15101304989) (lf 7231799293808627335180) (lf 15101304989) (lf 15101304989)) (lf 3162443)) (node (node (lf 85231410240267290920763402) (lf 8264952087519248678956) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 32438948806682) (lf 1035951066711900256) (lf 32438948806682) (lf 32438948806682)) (node (lf 135255434215590) (lf 972858890352525332) (lf 135255434215590) (lf 135255434215590)) (lf 1008908577555300359)) (node (node (lf 2885984291) (lf 8412670159695316156468) (lf 2885984291) (lf 2885984291)) (node (lf 12027736546106338197510) (lf 1130511268676403222) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 974931) (lf 7969786161343779700768) (lf 974931) (lf 974931)) (lf 1008898681950502936)))) (node (node (node (node (lf 1597573) (lf 954862082686615576) (lf 1597573) (lf 1597573)) (node (lf 125906229436579) (lf 8855446060660679245876) (lf 125906229436579) (lf 125906229436579)) (node (lf 113263389532354) (lf 1130496975696117792) (lf 113263389532354) (lf 113263389532354)) (node (lf 2007221) (lf 972865487422292000) (lf 2007221) (lf 2007221))) (node (node (lf 918828891648401540) (lf 136347495776280) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 58827831894059) (lf 8855401027962940342330) (lf 58827831894059) (lf 58827831894059)) (node (lf 9003002018649834291348) (lf 6272523563778688778248) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3211535) (lf 130849266335814) (lf 3211535) (lf 3211535))) (node (node (lf 954848892909928580) (lf 8486322021404397453352) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 3557187605) (lf 8855473099850629562452) (lf 3557187605) (lf 3557187605)) (node (lf 140752589652184) (lf 720652913172807692) (lf 140752589652184) (lf 140752589652184)) (lf 92368036757528)) (node (node (lf 88521223397517) (lf 9150503889449974857772) (lf 88521223397517) (lf 88521223397517)) (node (lf 105015844192414) (lf 1130496974085505032) (lf 105015844192414) (lf 105015844192414)) (node (lf 60480320979018) (lf 792716004769005590) (lf 60480320979018) (lf 60480320979018)) (lf 123154362794074))) (node (node (node (lf 2483200005) (lf 1035927976698888216) (lf 2483200005) (lf 2483200005)) (node (lf 8412526040113757855876) (lf 8264979114614571089974) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 990904631520952460) (lf 137999715794980) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1117028512710705334) (lf 7231979452087373643814) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 1695903) (lf 7896125283639350624284) (lf 1695903) (lf 1695903)) (node (lf 26391299309580) (lf 9150620990736868098106) (lf 26391299309580) (lf 26391299309580)) (node (lf 1777753) (lf 7969714090555602108424) (lf 1777753) (lf 1777753)) (lf 3277083)) (node (node (lf 963857191810515078) (lf 9150539916047970631720) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 135252682399910) (lf 8486529212276024311894) (lf 135252682399910) (lf 135252682399910)) (node (lf 1876069) (lf 7453340366678639755276) (lf 1876069) (lf 1876069)) (lf 85769020735499)) (node (node (lf 253979) (lf 8855446056262632734764) (lf 253979) (lf 253979)) (node (lf 15235375299) (lf 1130496974353940492) (lf 15235375299) (lf 15235375299)) (node (lf 7449960551) (lf 972859989864153110) (lf 7449960551) (lf 7449960551)) (lf 125351439925259))) (node (node (node (lf 1122439) (lf 116554273030168) (lf 1122439) (lf 1122439)) (node (lf 1384489) (lf 963870381855916086) (lf 1384489) (lf 1384489)) (node (lf 16040714443) (lf 1130514568553513002) (lf 16040714443) (lf 16040714443)) (node (lf 2007277) (lf 1071953475719970864) (lf 2007277) (lf 2007277))) (node (node (lf 10805715081) (lf 8486529180390187106332) (lf 10805715081) (lf 10805715081)) (node (lf 7449485359) (lf 8486511192379956658252) (lf 7449485359) (lf 7449485359)) (node (lf 136904298930391) (lf 6124985642184786214924) (lf 136904298930391) (lf 136904298930391)) (lf 3244337)) (node (node (lf 1677893641) (lf 8486529186987256873000) (lf 1677893641) (lf 1677893641)) (node (lf 335897) (lf 1080989262411497562) (lf 335897) (lf 335897)) (node (lf 61029942616103) (lf 6493974571253223391252) (lf 61029942616103) (lf 61029942616103)) (lf 98965106933812)) (node (node (lf 6509830169) (lf 837768492777685044) (lf 6509830169) (lf 6509830169)) (node (lf 15369609413) (lf 1130511268542185492) (lf 15369609413) (lf 15369609413)) (node (lf 62129789796432) (lf 7231979445490303877146) (lf 62129789796432) (lf 62129789796432)) (lf 1035913683047514136))) (node (node (node (lf 614411) (lf 126450683035672) (lf 614411) (lf 614411)) (node (lf 7046832169) (lf 1035927976967716918) (lf 7046832169) (lf 7046832169)) (node (lf 963886882651390098) (lf 1130534361105285182) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 3293443) (lf 7969903271426765963326) (lf 3293443) (lf 3293443))) (node (node (lf 945840594210685075) (lf 6715425583125804515368) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 132503030833321) (lf 963886875604074580) (lf 132503030833321) (lf 132503030833321)) (node (lf 1008927826794610844) (lf 5903651734897633214476) (lf 1008927826794610844) (lf 1008927826794610844)) (lf 3244369)) (node (node (lf 102815008792731) (lf 6863008545114027376684) (lf 102815008792731) (lf 102815008792731)) (node (lf 1126004372998013082) (lf 1117015860944126048) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 66527500755045) (lf 693636812966674454) (lf 66527500755045) (lf 66527500755045)) (lf 1026932871938015243)) (node (node (lf 15235063971) (lf 9150539922645040398388) (lf 15235063971) (lf 15235063971)) (node (lf 14564237449) (lf 137998776467478) (lf 14564237449) (lf 14564237449)) (node (lf 679987) (lf 855771895499833376) (lf 679987) (lf 679987)) (lf 1080956277062172696))))) (node (node (node (node (node (lf 286725) (lf 954857684640038936) (lf 286725) (lf 286725)) (node (lf 1351717) (lf 8855401024664405458996) (lf 1351717) (lf 1351717)) (node (lf 1769608) (lf 1130496975293464602) (lf 1769608) (lf 1769608)) (node (lf 2007251) (lf 882793493264105504) (lf 2007251) (lf 2007251))) (node (node (lf 81000834017446539126980612) (lf 1035951066443415576) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 97318121824393) (lf 918836584605384762) (lf 97318121824393) (lf 97318121824393)) (node (lf 46734747664404) (lf 16844980294) (lf 46734747664404) (lf 46734747664404)) (node (lf 3227913) (lf 972881980096708670) (lf 3227913) (lf 3227913))) (node (node (lf 46732801155093) (lf 8412526037910170271784) (lf 46732801155093) (lf 46732801155093)) (node (lf 1080961228892078224) (lf 116555346821204) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 794703) (lf 7453178237092054122508) (lf 794703) (lf 794703)) (lf 3277151)) (node (node (lf 102265185853586) (lf 8412535047308448284716) (lf 102265185853586) (lf 102265185853586)) (node (lf 4228309039) (lf 1117018059967381604) (lf 4228309039) (lf 4228309039)) (node (lf 66528037642341) (lf 720658409120333846) (lf 66528037642341) (lf 66528037642341)) (lf 1008922873824018516))) (node (node (node (lf 1597587) (lf 1035926877187244056) (lf 1597587) (lf 1597587)) (node (lf 125906229469349) (lf 9150611980239078457396) (lf 125906229469349) (lf 125906229469349)) (node (lf 44535388921925) (lf 1130514567882424352) (lf 44535388921925) (lf 44535388921925)) (node (lf 8121147447) (lf 7453250307880231714852) (lf 8121147447) (lf 8121147447))) (node (node (lf 253963) (lf 7822194192156302082076) (lf 253963) (lf 253963)) (node (lf 102815948431523) (lf 102261695660090) (lf 102815948431523) (lf 102815948431523)) (node (lf 5839151175) (lf 5903624711100845686792) (lf 5839151175) (lf 5839151175)) (node (lf 3178773) (lf 972888577166475338) (lf 3178773) (lf 3178773))) (node (node (lf 1237015) (lf 837761896781660200) (lf 1237015) (lf 1237015)) (node (lf 134152566636692) (lf 1008923970718351446) (lf 134152566636692) (lf 134152566636692)) (node (lf 1859683) (lf 765688907164893196) (lf 1859683) (lf 1859683)) (lf 9060433944)) (node (node (lf 990879889489084564) (lf 9150539918246993887276) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 4161142816) (lf 137997836746760) (lf 4161142816) (lf 4161142816)) (node (lf 16175177933) (lf 8781505945485701529622) (lf 16175177933) (lf 16175177933)) (lf 131950455947354))) (node (node (node (lf 13221568645) (lf 963872580610506776) (lf 13221568645) (lf 13221568645)) (node (lf 88859811120682653817520134) (lf 7896125297933001785398) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1695823) (lf 1130500274633703462) (lf 1695823) (lf 1695823)) (node (lf 1153058410315284696) (lf 7969849217236121141290) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 3288473613) (lf 954848888949997596) (lf 3288473613) (lf 3288473613)) (node (lf 95119232770189) (lf 954875277229064268) (lf 95119232770189) (lf 95119232770189)) (node (lf 53332287348761) (lf 7453277314084833198088) (lf 53332287348761) (lf 53332287348761)) (lf 3195173)) (node (node (lf 13745439023113) (lf 8855401018067335692328) (lf 13745439023113) (lf 13745439023113)) (node (lf 3691421721) (lf 9150621006130030886998) (lf 3691421721) (lf 3691421721)) (node (lf 55531914428452) (lf 76972793839628) (lf 55531914428452) (lf 55531914428452)) (lf 918828891043889196)) (node (node (lf 10805829783) (lf 9150620983040286703660) (lf 10805829783) (lf 10805829783)) (node (lf 46734412128261) (lf 1130514566540247052) (lf 46734412128261) (lf 46734412128261)) (node (lf 132507192058063) (lf 7231844337501482516506) (lf 132507192058063) (lf 132507192058063)) (lf 131948912394251))) (node (node (node (lf 79790579942186610048679940) (lf 1080980466318344216) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 57727649128487) (lf 1035927976699183158) (lf 57727649128487) (lf 57727649128487)) (node (lf 101553901350691461298487312) (lf 1130507971886301232) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 974911) (lf 1071953475720052784) (lf 974911) (lf 974911))) (node (node (lf 1543675923) (lf 8855473069064303984668) (lf 1543675923) (lf 1543675923)) (node (lf 7449468967) (lf 8855464088253328293964) (lf 7449468967) (lf 7449468967)) (node (lf 16711950553) (lf 666609715362562060) (lf 16711950553) (lf 16711950553)) (lf 3227973)) (node (node (lf 5972893705) (lf 1116985074618548264) (lf 5972893705) (lf 5972893705)) (node (lf 34638576115755) (lf 131948912394330) (lf 34638576115755) (lf 34638576115755)) (node (lf 65427854647335) (lf 720657311219318804) (lf 65427854647335) (lf 65427854647335)) (lf 98963160465419)) (node (node (lf 1008894837821505680) (lf 918833286070501428) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 125908377247941) (lf 1130488178931875862) (lf 125908377247941) (lf 125908377247941)) (node (lf 140753663541484) (lf 7453232291282698944544) (lf 140753663541484) (lf 140753663541484)) (lf 810740295393411096)))) (node (node (node (node (lf 548875) (lf 1035922479140667416) (lf 548875) (lf 548875)) (node (lf 55528894341157) (lf 1035926877187555380) (lf 55528894341157) (lf 55528894341157)) (node (lf 58829979623499) (lf 137999044624410) (lf 58829979623499) (lf 58829979623499)) (node (lf 2056419) (lf 87967910117408) (lf 2056419) (lf 2056419))) (node (node (lf 112711552868493) (lf 1035953265466703896) (lf 112711552868493) (lf 112711552868493)) (node (lf 92919873962120) (lf 954865381624414266) (lf 92919873962120) (lf 92919873962120)) (node (lf 117112149942421) (lf 138002266128458) (lf 117112149942421) (lf 117112149942421)) (node (lf 3178765) (lf 8781560013969997512772) (lf 3178765) (lf 3178765))) (node (node (lf 117108525670547) (lf 9150395800859894513704) (lf 117108525670547) (lf 117108525670547)) (node (lf 3959857203) (lf 1008922871877861460) (lf 3959857203) (lf 3959857203)) (node (lf 1843297) (lf 6272613637970259607564) (lf 1843297) (lf 1843297)) (lf 3228009)) (node (node (lf 15944730714125) (lf 837764095804915756) (lf 15944730714125) (lf 15944730714125)) (node (lf 4228341791) (lf 1117024657037197418) (lf 4228341791) (lf 4228341791)) (node (lf 13282160193960349040680) (lf 7969732112650693017622) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 116555346771979))) (node (node (node (lf 872488965) (lf 837769590141796376) (lf 872488965) (lf 872488965)) (node (lf 125905692565637) (lf 1080962874132480052) (lf 125905692565637) (lf 125905692565637)) (node (lf 43985633099844) (lf 1130494776941264932) (lf 43985633099844) (lf 43985633099844)) (node (lf 7986798647) (lf 855774093852000292) (lf 7986798647) (lf 7986798647))) (node (node (lf 647215) (lf 810733701947621404) (lf 647215) (lf 647215)) (node (lf 102266125508770) (lf 1008908578226700346) (lf 102266125508770) (lf 102266125508770)) (node (lf 135804250415255) (lf 6493929528659879837704) (lf 135804250415255) (lf 135804250415255)) (lf 3227927)) (node (node (lf 84023517546404981246148614) (lf 8855355982071061905448) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 3691307031) (lf 1080981565830021206) (lf 3691307031) (lf 3691307031)) (node (lf 7181459491) (lf 8781415867995595816972) (lf 7181459491) (lf 7181459491)) (lf 126450682494987)) (node (node (lf 1302559) (lf 9150548925446248644652) (lf 1302559) (lf 1302559)) (node (lf 5570617411) (lf 1103463281961631756) (lf 5570617411) (lf 5570617411)) (node (lf 15906480301) (lf 82468741365782) (lf 15906480301) (lf 15906480301)) (lf 1026943867054456843))) (node (node (node (lf 11074183301) (lf 112156226453528) (lf 11074183301) (lf 11074183301)) (node (lf 127004935774371) (lf 9150503894947532996662) (lf 127004935774371) (lf 127004935774371)) (node (lf 7449747535) (lf 1130514568285077542) (lf 7449747535) (lf 7449747535)) (node (lf 2056379) (lf 93465468338218) (lf 2056379) (lf 2056379))) (node (node (lf 5435957257) (lf 963856089278496796) (lf 5435957257) (lf 5435957257)) (node (lf 1062946280693907620) (lf 8265105227498765598796) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 66526426865689) (lf 882780299124572168) (lf 66526426865689) (lf 66526426865689)) (lf 3309863)) (node (node (lf 2214797335) (lf 92366091010088) (lf 2214797335) (lf 2214797335)) (node (lf 991287) (lf 1026943867054456922) (lf 991287) (lf 991287)) (node (lf 1099008066820260004) (lf 76972793921548) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 1008900880973791243)) (node (node (lf 12819095703) (lf 7896026217641687826484) (lf 12819095703) (lf 12819095703)) (node (lf 13758931139) (lf 1130488178797658132) (lf 13758931139) (lf 13758931139)) (node (lf 131957436235982) (lf 720660609754202138) (lf 131957436235982) (lf 131957436235982)) (lf 774704900767711256))) (node (node (node (lf 9740061028098951421958) (lf 1026938369496236056) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 3288670245) (lf 8412724203990356328502) (lf 3288670245) (lf 3288670245)) (node (lf 6107603027) (lf 138000521297968) (lf 6107603027) (lf 6107603027)) (node (lf 17249018081) (lf 7969876249829001691198) (lf 17249018081) (lf 17249018081))) (node (node (lf 5570256915) (lf 9150666010240467468316) (lf 5570256915) (lf 5570256915)) (node (lf 3288719401) (lf 9150621000632472748108) (lf 3288719401) (lf 3288719401)) (node (lf 50033282596890) (lf 666609717644263436) (lf 50033282596890) (lf 50033282596890)) (lf 3260743)) (node (node (lf 50031738724379) (lf 7822230229749414133804) (lf 50031738724379) (lf 50031738724379)) (node (lf 34088820293674) (lf 1026943867457142880) (lf 34088820293674) (lf 34088820293674)) (node (lf 135255904018658) (lf 7453250299084138692628) (lf 135255904018658) (lf 135255904018658)) (lf 963870384875814966)) (node (node (lf 123156108116112) (lf 7896161325630509187124) (lf 123156108116112) (lf 123156108116112)) (node (lf 8412670172895966150788) (lf 1130496975025029142) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 140753663541424) (lf 792721500045443104) (lf 140753663541424) (lf 140753663541424)) (lf 954855485616750616)))) (node (node (node (node (lf 77978150488493595035746308) (lf 819754091852234776) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 125905424130211) (lf 8412724202890844700724) (lf 125905424130211) (lf 125905424130211)) (node (lf 99740291233317385788735498) (lf 1130534358689366042) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2040053) (lf 972865486348484640) (lf 2040053) (lf 2040053))) (node (node (lf 112711552966797) (lf 1080990361923141656) (lf 112711552966797) (lf 112711552966797)) (node (lf 32438747504683) (lf 963872580879171642) (lf 32438747504683) (lf 32438747504683)) (node (lf 9003002018649834406036) (lf 138003205652568) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3293453) (lf 1071967769371164742) (lf 3293453) (lf 3293453))) (node (node (lf 117110136348821) (lf 7896026211044618059816) (lf 117110136348821) (lf 117110136348821)) (node (lf 3959840787) (lf 8855464092651374805076) (lf 3959840787) (lf 3959840787)) (node (lf 53332220182560) (lf 7453205258689818394636) (lf 53332220182560) (lf 53332220182560)) (lf 3252619)) (node (node (lf 15944663597068) (lf 8412634126500250615852) (lf 15944663597068) (lf 15944663597068)) (node (lf 12819316918) (lf 1130491476527284232) (lf 12819316918) (lf 12819316918)) (node (lf 61030076801067) (lf 792716002487304214) (lf 61030076801067) (lf 61030076801067)) (lf 1008923970718318603))) (node (node (node (lf 1409392645) (lf 100061598367768) (lf 1409392645) (lf 1409392645)) (node (lf 8412490009117514285188) (lf 7822257256844736544822) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 112713566560397) (lf 1130511269615927332) (lf 112713566560397) (lf 112713566560397)) (node (lf 16577781975) (lf 972867685371740196) (lf 16577781975) (lf 16577781975))) (node (node (lf 1695889) (lf 9150404801462079504412) (lf 1695889) (lf 1695889)) (node (lf 26941055131661) (lf 9150611983537613340730) (lf 26941055131661) (lf 26941055131661)) (node (lf 1108004270019068054) (lf 5903651732698609958920) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 3162395)) (node (node (lf 118209782145171) (lf 8412670153098246389800) (lf 118209782145171) (lf 118209782145171)) (node (lf 135802505322647) (lf 1008923971389489238) (lf 135802505322647) (lf 135802505322647)) (node (lf 15504007363) (lf 7969786150348663422988) (lf 15504007363) (lf 15504007363)) (lf 136348502523928)) (node (node (lf 270367) (lf 1116987273641672748) (lf 270367) (lf 270367)) (node (lf 14161584323) (lf 1130491476795719692) (lf 14161584323) (lf 14161584323)) (node (lf 7584211051) (lf 909809595080851478) (lf 7584211051) (lf 7584211051)) (lf 123152416636939))) (node (node (node (lf 188423) (lf 1080976068271767576) (lf 188423) (lf 188423)) (node (lf 1035920284480454790) (lf 954863183674900534) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 647239) (lf 1130507971483648042) (lf 647239) (lf 647239)) (node (lf 2105589) (lf 882802289357127728) (lf 2105589) (lf 2105589))) (node (node (lf 9731940489) (lf 8412724189696705167388) (lf 9731940489) (lf 9731940489)) (node (lf 3288719403) (lf 1035940071327088716) (lf 3288719403) (lf 3288719403)) (node (lf 14564384981) (lf 5682263784414951669772) (lf 14564384981) (lf 14564384981)) (lf 3260715)) (node (node (lf 18143619751945) (lf 1008898682622050344) (lf 18143619751945) (lf 18143619751945)) (node (lf 991285) (lf 1117015860944044122) (lf 991285) (lf 991285)) (node (lf 1892455) (lf 7010456383720266088468) (lf 1892455) (lf 1892455)) (lf 1116987274648551468)) (node (node (lf 53328528777241) (lf 819754095341912116) (lf 53328528777241) (lf 53328528777241)) (node (lf 125907840311491) (lf 1130496974890811412) (lf 125907840311491) (lf 125907840311491)) (node (lf 62129856913457) (lf 7453232287984164061210) (lf 62129856913457) (lf 62129856913457)) (lf 963856087935844376))) (node (node (node (lf 106507) (lf 1117010363385823256) (lf 106507) (lf 106507)) (node (lf 7046766629) (lf 1026920777712959542) (lf 7046766629) (lf 7046766629)) (node (lf 14295916691) (lf 1130514569895690302) (lf 14295916691) (lf 14295916691)) (node (lf 3195139) (lf 972881979022819390) (lf 3195139) (lf 3195139))) (node (node (lf 10403111059) (lf 774711500924616744) (lf 10403111059) (lf 10403111059)) (node (lf 7583703081) (lf 8265105231896812109908) (lf 7583703081) (lf 7583703081)) (node (lf 14832804045) (lf 7453160222693544607756) (lf 14832804045) (lf 14832804045)) (lf 3195211)) (node (node (lf 85232590831888008332066826) (lf 810742498040643628) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 105015911211163) (lf 8855473106447699329120) (lf 105015911211163) (lf 105015911211163)) (node (lf 135255904018598) (lf 6493947550754970746902) (lf 135255904018598) (lf 135255904018598)) (lf 102261695397895)) (node (node (lf 2886000675) (lf 8486457135990288580660) (lf 2886000675) (lf 2886000675)) (node (lf 12027736550504384708614) (lf 137998776188950) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 974899) (lf 792721502327144480) (lf 974899) (lf 974899)) (lf 1026913080728420376)))) (node (node (node (node (lf 1204359) (lf 963869282075574296) (lf 1204359) (lf 1204359)) (node (lf 99517413531813) (lf 9150593965840568942644) (lf 99517413531813) (lf 99517413531813)) (node (lf 13826097355) (lf 1130500274231050272) (lf 13826097355) (lf 13826097355)) (node (lf 2023543) (lf 8781623044573571514400) (lf 2023543) (lf 2023543))) (node (node (lf 918828892453732493) (lf 1117024657037197336) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 90067113590792198824411146) (lf 9150548933142830039098) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1761367) (lf 7231754255613330292744) (lf 1761367) (lf 1761367)) (node (lf 3244303) (lf 118754235842630) (lf 3244303) (lf 3244303))) (node (node (lf 954862087519248530) (lf 819747498272145448) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 3557072917) (lf 9150621005030519259220) (lf 3557072917) (lf 3557072917)) (node (lf 123709823844512) (lf 6272631652368769122316) (lf 123709823844512) (lf 123709823844512)) (lf 92361661284363)) (node (node (lf 86322065875085) (lf 7896161321232462676012) (lf 86322065875085) (lf 86322065875085)) (node (lf 516145) (lf 1130500272620437512) (lf 516145) (lf 516145)) (node (lf 60480320978986) (lf 8781442895090918227990) (lf 60480320978986) (lf 60480320978986)) (lf 126452897726554))) (node (node (node (lf 4630814725) (lf 100062672109592) (lf 4630814725) (lf 4630814725)) (node (lf 1368103) (lf 8412553067204515938358) (lf 1368103) (lf 1368103)) (node (lf 1062962225558880396) (lf 1103500666968145956) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 2039929) (lf 7453340380972290916390) (lf 2039929) (lf 2039929))) (node (node (lf 113260302041222) (lf 8265060165114212745244) (lf 113260302041222) (lf 113260302041222)) (node (lf 24741830492172) (lf 1080966172667363386) (lf 24741830492172) (lf 24741830492172)) (node (lf 53332287348821) (lf 720650714149552136) (lf 53332287348821) (lf 53332287348821)) (lf 3326235)) (node (node (lf 963870385950048390) (lf 8265105207707556298792) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 135252682399894) (lf 1026938369899003990) (lf 135252682399894) (lf 135252682399894)) (node (lf 57731139264581) (lf 7969849200743446724620) (lf 57731139264581) (lf 57731139264581)) (lf 774711497837576203)) (node (node (lf 4228112407) (lf 9150593961442522431532) (lf 4228112407) (lf 4228112407)) (node (lf 1017928978064244931) (lf 1130500272888872972) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 61030076833871) (lf 8781623039076013375510) (lf 61030076833871) (lf 61030076833871)) (lf 1080989262411497483))) (node (node (node (lf 1237127) (lf 1008922871206674456) (lf 1237127) (lf 1237127)) (node (lf 26940786663461) (lf 8265105215404137693238) (lf 26940786663461) (lf 26940786663461)) (node (lf 15973605578) (lf 138000118448170) (lf 15973605578) (lf 15973605578)) (node (lf 2007261) (lf 909823887121399856) (lf 2007261) (lf 2007261))) (node (node (lf 11879456905) (lf 1026906484061798428) (lf 11879456905) (lf 11879456905)) (node (lf 3154468903) (lf 1008918473831350348) (lf 3154468903) (lf 3154468903)) (node (lf 16711885015) (lf 6272559594774731063308) (lf 16711885015) (lf 16711885015)) (lf 3309873)) (node (node (lf 5972893717) (lf 8855464068462118993960) (lf 5972893717) (lf 5972893717)) (node (lf 991273) (lf 1117018059967332442) (lf 991273) (lf 991273)) (node (lf 65427989127239) (lf 7010483405318030360596) (lf 65427989127239) (lf 65427989127239)) (lf 98962086723595)) (node (node (lf 87046200935750735069642768) (lf 8412553066105004310580) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 13758931077) (lf 137998641971220) (lf 13758931077) (lf 13758931077)) (node (lf 62129789796400) (lf 84669375234074) (lf 62129789796400) (lf 62129789796400)) (lf 85769020735512))) (node (node (node (lf 1155085) (lf 7114276888) (lf 1155085) (lf 1155085)) (node (lf 57727649128457) (lf 9150620988537844842550) (lf 57727649128457) (lf 57727649128457)) (node (lf 46734814781461) (lf 138001863196740) (lf 46734814781461) (lf 46734814781461)) (node (lf 3318163) (lf 909831585313407038) (lf 3318163) (lf 3318163))) (node (node (lf 1220629) (lf 7822230227550390878248) (lf 1220629) (lf 1220629)) (node (lf 132503030833297) (lf 8855401042256591503444) (lf 132503030833297) (lf 132503030833297)) (node (lf 6510305367) (lf 6272586616372495335436) (lf 6510305367) (lf 6510305367)) (lf 3293521)) (node (node (lf 102814874558611) (lf 7527091331768779194412) (lf 102814874558611) (lf 102814874558611)) (node (lf 137451504222362) (lf 9150666047623862812768) (lf 137451504222362) (lf 137451504222362)) (node (lf 57731273498665) (lf 8781343815899115896854) (lf 57731273498665) (lf 57731273498665)) (lf 1035940071326973963)) (node (node (lf 11476983971) (lf 963869282344288308) (lf 11476983971) (lf 11476983971)) (node (lf 1769668) (lf 1130534358420930582) (lf 1769668) (lf 1769668)) (node (lf 64877763379250) (lf 7969849211738563002400) (lf 64877763379250) (lf 64877763379250)) (lf 1116985074618007576))))) (node (node (node (node (node (lf 548869) (lf 963864884028997656) (lf 548869) (lf 548869)) (node (lf 29140078370853) (lf 9150548929844295155764) (lf 29140078370853) (lf 29140078370853)) (node (lf 14497120392) (lf 1130500273828397082) (lf 14497120392) (lf 14497120392)) (node (lf 2056439) (lf 909815090625691680) (lf 2056439) (lf 2056439))) (node (node (lf 81000834017453136398098442) (lf 123152416636952) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 97318121808009) (lf 8486421110491804434490) (lf 97318121808009) (lf 97318121808009)) (node (lf 48384216432660) (lf 16845176902) (lf 48384216432660) (lf 48384216432660)) (node (lf 3260681) (lf 8781623061066245931070) (lf 3260681) (lf 3260681))) (node (node (lf 46732801187861) (lf 8486313014205142695976) (lf 46732801187861) (lf 46732801187861)) (node (lf 131953275011216) (lf 1117009263874228308) (lf 131953275011216) (lf 131953275011216)) (node (lf 794655) (lf 693631313797922828) (lf 794655) (lf 794655)) (lf 3318163)) (node (node (lf 1286173) (lf 819749697295401004) (lf 1286173) (lf 1286173)) (node (lf 516151) (lf 9150666049822886068324) (lf 516151) (lf 516151)) (node (lf 62129454227497) (lf 7969714098252183502870) (lf 62129454227497) (lf 62129454227497)) (lf 1026937269984591883))) (node (node (node (lf 1597603) (lf 98963160465432) (lf 1597603) (lf 1597603)) (node (lf 125905424130181) (lf 1035926877456089140) (lf 125905424130181) (lf 125905424130181)) (node (lf 44535388921869) (lf 137999447359520) (lf 44535388921869) (lf 44535388921869)) (node (lf 974951) (lf 7453277329477995986980) (lf 974951) (lf 974951))) (node (node (lf 385035) (lf 810733700873879580) (lf 385035) (lf 385035)) (node (lf 102266125508770) (lf 1080966172667232314) (lf 102266125508770) (lf 102266125508770)) (node (lf 7986667591) (lf 7969660047360073564168) (lf 7986667591) (lf 7986667591)) (node (lf 3195157) (lf 118754235842640) (lf 3195157) (lf 3195157))) (node (node (lf 47832447000599) (lf 9150422822457658785832) (lf 47832447000599) (lf 47832447000599)) (node (lf 1499191) (lf 1026938369496268886) (lf 1499191) (lf 1499191)) (node (lf 6913040483) (lf 7453250294686092181516) (lf 6913040483) (lf 6913040483)) (lf 123154362794008)) (node (node (lf 990879889489084556) (lf 963864884297777196) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 1597507) (lf 1130522262853320712) (lf 1597507) (lf 1597507)) (node (lf 16175177901) (lf 7453367393773962166294) (lf 16175177901) (lf 16175177901)) (lf 136347495645191))) (node (node (node (lf 10000375941) (lf 102260621656088) (lf 10000375941) (lf 10000375941)) (node (lf 88859811120685952419553286) (lf 918834385582129206) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 5436465227) (lf 1130507971215212582) (lf 5436465227) (lf 5436465227)) (node (lf 140754200477940) (lf 855777394668585002) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 5435957261) (lf 8412670146501176623132) (lf 5435957261) (lf 5435957261)) (node (lf 130303739125925) (lf 8265096220299510841420) (lf 130303739125925) (lf 130303739125925)) (node (lf 66526426882073) (lf 8781442887394336833544) (lf 66526426882073) (lf 66526426882073)) (lf 3162407)) (node (node (lf 1677910037) (lf 9150548923247225389096) (lf 1677910037) (lf 1677910037)) (node (lf 8120623157) (lf 1080981565830152278) (lf 8120623157) (lf 8120623157)) (node (lf 57181383196708) (lf 909804097522712588) (lf 57181383196708) (lf 57181383196708)) (lf 918828887084204043)) (node (node (lf 12819112095) (lf 1116987273641803820) (lf 12819112095) (lf 12819112095)) (node (lf 55531042021381) (lf 137998105182220) (lf 55531042021381) (lf 55531042021381)) (node (lf 16108085478) (lf 7453205266386399789082) (lf 16108085478) (lf 16108085478)) (lf 136348502524010))) (node (node (node (lf 9739988966106397196292) (lf 1117009263874179096) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 2751782921) (lf 100062672404534) (lf 2751782921) (lf 2751782921)) (node (lf 12396716473473078771728) (lf 138000521019440) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 909375) (lf 972874283515314224) (lf 909375) (lf 909375))) (node (node (lf 1812111379) (lf 9150620974244193681436) (lf 1812111379) (lf 1812111379)) (node (lf 7449600047) (lf 9150611993433217990732) (lf 7449600047) (lf 7449600047)) (node (lf 1117015867454570708) (lf 7453151215494289850380) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 3162439)) (node (node (lf 1269787) (lf 9150666016837537234984) (lf 1269787) (lf 1269787)) (node (lf 34638576115739) (lf 136347495776346) (lf 34638576115739) (lf 34638576115739)) (node (lf 4353927054535982596134) (lf 7231862348601457147924) (lf 4353927054535982596134) (lf 4353927054535982596134)) (lf 1080962875676033076)) (node (node (lf 123156108132508) (lf 8265060178308352278580) (lf 123156108132508) (lf 123156108132508)) (node (lf 117111747289221) (lf 1130491477466808342) (lf 117111747289221) (lf 117111747289221)) (node (lf 1153054011731837104) (lf 7453250305681208459296) (lf 1153054011731837104) (lf 1153054011731837104)) (lf 819747494782369816)))) (node (node (node (node (lf 286739) (lf 94565113888792) (lf 286739) (lf 286739)) (node (lf 55528894275589) (lf 98963160776756) (lf 55528894275589) (lf 55528894275589)) (node (lf 58829979639883) (lf 1130514567479771162) (lf 58829979639883) (lf 58829979639883)) (node (lf 2056403) (lf 1071944679626948640) (lf 2056403) (lf 2056403))) (node (node (lf 95118293049477) (lf 1080989262411497496) (lf 95118293049477) (lf 95118293049477)) (node (lf 96768366002312) (lf 8412670162993851039802) (lf 96768366002312) (lf 96768366002312)) (node (lf 121510599237781) (lf 1130534361910591562) (lf 121510599237781) (lf 121510599237781)) (node (lf 3195149) (lf 1071964470836527172) (lf 3195149) (lf 3195149))) (node (node (lf 117110136283283) (lf 6863008542915004121128) (lf 117110136283283) (lf 117110136283283)) (node (lf 3557187619) (lf 8855446078252865290324) (lf 3557187619) (lf 3557187619)) (node (lf 6510288977) (lf 6493974566855176880140) (lf 6510288977) (lf 6510288977)) (lf 3309929)) (node (node (lf 18143888187405) (lf 7896125292435443646508) (lf 18143888187405) (lf 18143888187405)) (node (lf 4228309039) (lf 1130480481410842632) (lf 4228309039) (lf 4228309039)) (node (lf 13282196222757368004648) (lf 7969741119849947774998) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 1117009264881107028))) (node (node (node (lf 1409359877) (lf 918834384642424856) (lf 1409359877) (lf 1409359877)) (node (lf 125906229436549) (lf 1116991671688314932) (lf 125906229436549) (lf 125906229436549)) (node (lf 43985633099788) (lf 1130496975964553252) (lf 43985633099788) (lf 43985633099788)) (node (lf 16712130791) (lf 855774096133701668) (lf 16712130791) (lf 16712130791))) (node (node (lf 81605370723245044590002182) (lf 9150395794262824747036) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12483649698) (lf 9150593969139103825978) (lf 12483649698) (lf 12483649698)) (node (lf 135254427492562) (lf 7010438362724686807048) (lf 135254427492562) (lf 135254427492562)) (lf 3277079)) (node (node (lf 84023517546408279848181766) (lf 9150503887250951602216) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 34638307581975) (lf 1117010363385856086) (lf 34638307581975) (lf 34638307581975)) (node (lf 15504023779) (lf 792710504929165324) (lf 15504023779) (lf 15504023779)) (lf 9060565016)) (node (node (lf 2214846491) (lf 1008900880974168108) (lf 2214846491) (lf 2214846491)) (node (lf 5570650179) (lf 1130484879725854732) (lf 5570650179) (lf 5570650179)) (node (lf 1080994217999302828) (lf 972859988790263830) (lf 1080994217999302828) (lf 1080994217999302828)) (lf 1035951068658057312))) (node (node (node (lf 13221666949) (lf 1008918473160097816) (lf 13221666949) (lf 13221666949)) (node (lf 127005875314855) (lf 7896161326730020814902) (lf 127005875314855) (lf 127005875314855)) (node (lf 5302214727) (lf 137999850012710) (lf 5302214727) (lf 5302214727)) (node (lf 2105595) (lf 7969849220534656024624) (lf 2105595) (lf 2105595))) (node (node (lf 3288604689) (lf 1026906483659063324) (lf 3288604689) (lf 3288604689)) (node (lf 1062946280693907596) (lf 963882477557563468) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 66526963769369) (lf 909801896888844296) (lf 66526963769369) (lf 66526963769369)) (lf 3326247)) (node (node (lf 48930482233367) (lf 1080956277062582312) (lf 48930482233367) (lf 48930482233367)) (node (lf 8120623145) (lf 1035951066443415642) (lf 8120623145) (lf 8120623145)) (node (lf 1099004218327990436) (lf 8781623033578455236620) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 1026915279751708683)) (node (node (lf 855771900802187414) (lf 819754094268170292) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 14295802051) (lf 1130491477332590612) (lf 14295802051) (lf 14295802051)) (node (lf 16040902862) (lf 8781370839695903424538) (lf 16040902862) (lf 16040902862)) (lf 810733698323546136))) (node (node (node (lf 9731907717) (lf 1035945568885194776) (lf 9731907717) (lf 9731907717)) (node (lf 26940786647049) (lf 1008906379203444790) (lf 26940786647049) (lf 26940786647049)) (node (lf 6107619411) (lf 1130534360165761072) (lf 6107619411) (lf 6107619411)) (node (lf 17248952545) (lf 882809987549134910) (lf 17248952545) (lf 17248952545))) (node (node (lf 10134659219) (lf 6715389554328785485864) (lf 10134659219) (lf 10134659219)) (node (lf 3288703017) (lf 1117004865827848268) (lf 3288703017) (lf 3288703017)) (node (lf 15101305045) (lf 8781316788803793485836) (lf 15101305045) (lf 15101305045)) (lf 3293511)) (node (node (lf 50031738740763) (lf 7896017206044386557996) (lf 50031738740763) (lf 50031738740763)) (node (lf 34088820293658) (lf 8855464099248444571744) (lf 34088820293658) (lf 34088820293658)) (node (lf 1108016365720846502) (lf 81370840350740) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 1008906381149601846)) (node (node (lf 1335331) (lf 954862083089530932) (lf 1335331) (lf 1335331)) (node (lf 56630687883331) (lf 1130500273559961622) (lf 56630687883331) (lf 56630687883331)) (node (lf 140753663525040) (lf 7453277327278972731424) (lf 140753663525040) (lf 140753663525040)) (lf 963862685005709336)))) (node (node (node (node (lf 1204357) (lf 837768490630152216) (lf 1204357) (lf 1204357)) (node (lf 99517413499043) (lf 8486511179185817124916) (lf 99517413499043) (lf 99517413499043)) (node (lf 113813212455107) (lf 1130493677161185312) (lf 113813212455107) (lf 113813212455107)) (node (lf 2007269) (lf 87967910199328) (lf 2007269) (lf 2007269))) (node (node (lf 774704907479523460) (lf 1117019159478976536) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 58827026571307) (lf 8265105217603160948794) (lf 58827026571307) (lf 58827026571307)) (node (lf 9002984002601856041108) (lf 138004682096744) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3326221) (lf 118753162035270) (lf 3326221) (lf 3326221))) (node (node (lf 117110136283269) (lf 8264961092519480180776) (lf 117110136283269) (lf 117110136283269)) (node (lf 1482805) (lf 9150611997831264501844) (lf 1482805) (lf 1482805)) (node (lf 123709890961569) (lf 720652911562194956) (lf 123709890961569) (lf 123709890961569)) (lf 3187075)) (node (node (lf 17594132365324) (lf 8486421102795223040044) (lf 17594132365324) (lf 17594132365324)) (node (lf 12819316894) (lf 1130493675550572552) (lf 12819316894) (lf 12819316894)) (node (lf 61030076604459) (lf 792716003158392854) (lf 61030076604459) (lf 61030076604459)) (lf 1035945568885194763))) (node (node (node (lf 2483134469) (lf 1008906378532012056) (lf 2483134469) (lf 2483134469)) (node (lf 8412526037914533249156) (lf 7896044233139708969014) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 121509793849485) (lf 137999715713060) (lf 121509793849485) (lf 121509793849485)) (node (lf 16577781943) (lf 7453277330577507614758) (lf 16577781943) (lf 16577781943))) (node (node (lf 1302663) (lf 7527109337371195686940) (lf 1302663) (lf 1302663)) (node (lf 24741897609229) (lf 1035930175990972474) (lf 24741897609229) (lf 24741897609229)) (node (lf 135254427492502) (lf 6493974564656153624584) (lf 135254427492502) (lf 135254427492502)) (lf 3195163)) (node (node (lf 118209782210711) (lf 8486457129393218813992) (lf 118209782210711) (lf 118209782210711)) (node (lf 135801968320663) (lf 8855446079352376918102) (lf 135801968320663) (lf 135801968320663)) (node (lf 15504007331) (lf 7231979437793722482700) (lf 15504007331) (lf 15504007331)) (lf 1026906483658555403)) (node (node (lf 2080595991) (lf 8412724198492798189612) (lf 2080595991) (lf 2080595991)) (node (lf 15235326147) (lf 1130493675819008012) (lf 15235326147) (lf 15235326147)) (node (lf 7584211047) (lf 82470352060438) (lf 7584211047) (lf 7584211047)) (lf 1080987064931844192))) (node (node (node (lf 319495) (lf 1117004865827602456) (lf 319495) (lf 319495)) (node (lf 1035927981128999046) (lf 8855392018564662329398) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 7449731143) (lf 1130511270018580522) (lf 7449731143) (lf 7449731143)) (node (lf 2105581) (lf 96762392526896) (lf 2105581) (lf 2105581))) (node (node (lf 10805715085) (lf 1008892085552283676) (lf 10805715085) (lf 10805715085)) (node (lf 3288719399) (lf 112157300310092) (lf 3288719399) (lf 3288719399)) (node (lf 136903762043093) (lf 5903624713299868942348) (lf 136903762043093) (lf 136903762043093)) (lf 3309867)) (node (node (lf 2214797333) (lf 8855446054063609479208) (lf 2214797333) (lf 2214797333)) (node (lf 8120606761) (lf 1035953265466703962) (lf 8120606761) (lf 8120606761)) (node (lf 57731273482311) (lf 7969687075554907602964) (lf 57731273482311) (lf 57731273482311)) (lf 918833285130780683)) (node (node (lf 6509830173) (lf 8855256909476329340980) (lf 6509830173) (lf 6509830173)) (node (lf 125908377182403) (lf 1130500273425743892) (lf 125908377182403) (lf 125908377182403)) (node (lf 62129856716849) (lf 7453250302382673575962) (lf 62129856716849) (lf 62129856716849)) (lf 1008892084880637976))) (node (node (node (lf 221195) (lf 123151745499160) (lf 221195) (lf 221195)) (node (lf 57727112224777) (lf 8855464076158700388406) (lf 57727112224777) (lf 57727112224777)) (node (lf 14430134467) (lf 138001460625470) (lf 14430134467) (lf 14430134467)) (node (lf 3219847) (lf 104460584534078) (lf 3219847) (lf 3219847))) (node (node (lf 14161207443) (lf 8264916056523206393896) (lf 14161207443) (lf 14161207443)) (node (lf 91882494582086001678942224) (lf 8412679184486756958292) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 14832803997) (lf 675616915288408076) (lf 14832803997) (lf 14832803997)) (lf 3178833)) (node (node (lf 85232590957989897477251082) (lf 8855247897879028072492) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 137451705688234) (lf 9150621011627589025888) (lf 137451705688234) (lf 137451705688234)) (node (lf 1108016365720846502) (lf 693636811356061718) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 102261695397899)) (node (node (lf 11208532131) (lf 954862084163272756) (lf 11208532131) (lf 11208532131)) (node (lf 12027736550504854511622) (lf 1130514567211335702) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 811091) (lf 8781442900588476366880) (lf 811091) (lf 811091)) (lf 1035920280117379096)))) (node (node (node (node (lf 1335431) (lf 98962086723608) (lf 1335431) (lf 1335431)) (node (lf 95119098552453) (lf 8486529193584326639668) (lf 95119098552453) (lf 95119098552453)) (node (lf 13691871426) (lf 1130507970812559392) (lf 13691871426) (lf 13691871426)) (node (lf 991351) (lf 1071944679627227168) (lf 991351) (lf 991351))) (node (node (lf 918828892453707908) (lf 8264898035527627112476) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 90068884478223274941366282) (lf 1008908577555562554) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5973401671) (lf 7453115184498247565320) (lf 5973401671) (lf 5973401671)) (node (lf 3260687) (lf 130849266532422) (lf 3260687) (lf 3260687))) (node (node (lf 954862087049461892) (lf 9150404808059149271080) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 29140413874196) (lf 1080980466318524500) (lf 29140413874196) (lf 29140413874196)) (node (lf 140752589652128) (lf 7453223273088327909388) (lf 140752589652128) (lf 140752589652128)) (lf 98965106622488)) (node (node (lf 121506572230805) (lf 8265096202707324796972) (lf 121506572230805) (lf 121506572230805)) (node (lf 516129) (lf 1130507969201946632) (lf 516129) (lf 516129)) (node (lf 60480320782378) (lf 855766397941694486) (lf 60480320782378) (lf 60480320782378)) (lf 126450683035659))) (node (node (node (lf 9463472261) (lf 1080963973643681816) (lf 9463472261) (lf 9463472261)) (node (lf 30239321546787) (lf 8486340043499488362550) (lf 30239321546787) (lf 30239321546787)) (node (lf 1062970472097464460) (lf 137999715991588) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 8121147497) (lf 7969849215037097885734) (lf 8121147497) (lf 8121147497))) (node (node (lf 1187857) (lf 8412634117704157593628) (lf 1187857) (lf 1187857)) (node (lf 26391299260428) (lf 1116994970223198266) (lf 26391299260428) (lf 26391299260428)) (node (lf 66526426882133) (lf 7453223270889304653832) (lf 66526426882133) (lf 66526426882133)) (lf 3178785)) (node (node (lf 963870386419851398) (lf 8412679160297501147176) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 135252212498582) (lf 9150611998930776129622) (lf 135252212498582) (lf 135252212498582)) (node (lf 57731139018789) (lf 855760901994168332) (lf 57731139018789) (lf 57731139018789)) (lf 1026913080728420363)) (node (node (lf 253975) (lf 8855464070661142249516) (lf 253975) (lf 253975)) (node (lf 1613893) (lf 1130507969470382092) (lf 1613893) (lf 1613893)) (node (lf 61030076833839) (lf 1071939182069088278) (lf 61030076833839) (lf 61030076833839)) (lf 1117018060974129252))) (node (node (node (lf 1368199) (lf 1026937269984591896) (lf 1368199) (lf 1368199)) (node (lf 22542605918217) (lf 963870382929657910) (lf 22542605918217) (lf 22542605918217)) (node (lf 62128917192781) (lf 1130522265135022122) (lf 62128917192781) (lf 62128917192781)) (node (lf 1941725) (lf 909823888732012592) (lf 1941725) (lf 1941725))) (node (node (lf 11879587985) (lf 8855464061865049227292) (lf 11879587985) (lf 11879587985)) (node (lf 4228243499) (lf 8855446073854818779212) (lf 4228243499) (lf 4228243499)) (node (lf 15101272277) (lf 6493920523659648335884) (lf 15101272277) (lf 15101272277)) (lf 3326257)) (node (node (lf 2214797321) (lf 9150611973642008690728) (lf 2214797321) (lf 2214797321)) (node (lf 991257) (lf 126450951569498) (lf 991257) (lf 991257)) (node (lf 57731273252903) (lf 720657308937617428) (lf 57731273252903) (lf 57731273252903)) (lf 1008905281637974068)) (node (node (lf 123705863954589) (lf 837768493851426868) (lf 123705863954589) (lf 123705863954589)) (node (lf 15369674949) (lf 1130514567077117972) (lf 15369674949) (lf 15369674949)) (node (lf 62129789599792) (lf 972862187813601306) (lf 62129789599792) (lf 62129789599792)) (lf 1080949679992307736))) (node (node (node (lf 42334217805837) (lf 131948912263192) (lf 42334217805837) (lf 42334217805837)) (node (lf 7046766601) (lf 1080963973644107830) (lf 7046766601) (lf 7046766601)) (node (lf 48384216547396) (lf 138001863278660) (lf 48384216547396) (lf 48384216547396)) (node (lf 3350935) (lf 972881979022901310) (lf 3350935) (lf 3350935))) (node (node (lf 46732801122323) (lf 7896017203845363302440) (lf 46732801122323) (lf 46732801122323)) (node (lf 132503030800529) (lf 9150548947436481200212) (lf 132503030800529) (lf 132503030800529)) (node (lf 794715) (lf 7010456379322219577356) (lf 794715) (lf 794715)) (lf 3342673)) (node (node (lf 86871888846994) (lf 7822239236948668891180) (lf 86871888846994) (lf 86871888846994)) (node (lf 1564735) (lf 8855473108646722584676) (lf 1564735) (lf 1564735)) (node (lf 66528037642343) (lf 6493974572352735019030) (lf 66528037642343) (lf 66528037642343)) (lf 112157300195339)) (node (node (lf 15235080355) (lf 8265105214304626065460) (lf 15235080355) (lf 15235080355)) (node (lf 14497120392) (lf 1130491477735243802) (lf 14497120392) (lf 14497120392)) (node (lf 2023669) (lf 855771897110446112) (lf 2023669) (lf 2023669)) (lf 810742494416699416))))))
set_option maxRecDepth 524288 in
private def p34056 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1a6434e86730cf21a043568fa780ca000c0944fa58cee09b43268bbd1f3a3e8e0e383969f4301040394f9d85c201e43268c1d072a0e5c0618331035a072c5f78c071f2f053422c818b1e9509b61368f210cee193479c81ad039a072c0e38395064e3e5c1418f9d17ce0e8c5f74f9d88b23e1402a8f9d183a301c6298b9d029a03a417080c91f153e7e7c880ae9f3b3e1416d83a31f3701545ff8b9501d2032c0a88f8b9f1602ba7ccc7150d593e5e0fb805f04aa1834303856c9f2b2fec0a68c289f27194432785e69f231ab47c7c7150d393e361d18be69f171a7c76d81288dbb19f436e4f8984f22e4a7c3c00707e53e1603b807918093e0606980cb174909b6326826d072d3cb60d08f1c9e531c5c354426d8ca23c84166805f0cee02cc0d681cd0396071c794807905c23e04796825b04da3e0e01f80729f0330c45f48c01182e033c22c8f7f029a3d2a7bfc1870312025c0238bd09e5b19dc7908f2905c201e40e381cb039a06b40598651059a3cb460e8c0717de11647bb8b9d007e025c0c3814d1e9603446354f4b80aa3d2a7bbc055006203240a58f7580ca3db60578f239e461a02796c6771e423ca40e381cb039a06b47b6864d072a0c9c7964f6d819e034c6134f2d85c201e41d18bff17ce03a402a8459015e1a7433c8c230d5a12a40984f29838e072c0e681ad0c9a314c6028bed18360b6c03b80e900aa116406780af0d3a19e43568f6d07291aee38886ba84db09b41398b9c9e43193449146778ca219347908f2d1ee219dc166892383fa0aba33bc64d072a3dd47b88f3118563ca47968c41064e0cc45fe8055029a3ddc09486a90ce61a0433b8285175600c406480648cef324c1938f7106622ff402a8f3118563ca40a68f7702521ab433c869d1eea3c8433b82c318c601e4329864f0c9a034428f8f1b0a2202bc4aa829b12453df62aa83f89ef719347bcc1cb072d3dde07180e91e8e30527bacf2d188209d464b4f73835a0e5a7b8c64d1e7207347834f6f864e0e527b6c327029a04a2796cf39038e3cb46154f6b836e04a27b4c19b1e993d962b682549e5b19dc79082c91e593d3e38b86c69e93016c039467797923c847b08f311856030c03a86511eca318c1688f4f1e7202dc0e681cb17fa30540c586770296050c7b4467781d2015478d8f291e9202bc16e8c510502094c19381290d521aac33986770d7e1adc0ee84ff02e93da65f18bab009a2b927a7cf3917923c847988c2b00463d1c60a818b1eca318c32882d103ee314416e8057004e030c7948075017607342108bfd191e3c6c07484eb1e9d3d9e38c86b69ecb2f247908f611e6230ac0618f2900ea0ac432682c1055e31040118027006e3d1c60a818b01021a3433986b5072e02ec0e6842117fa323c0748f6389d605d27b0c6510c9a0b3c7ad82d29ebf19347aec0b3072d3d6e0fc82ae9eb3323c7abc44719253d5621184351912320464983a91ea13d4e38b86e69ea3112402c81bb015e1a6434e86730cf21bdc375846109fa0fc27a7c175015e1adc38c869a9e433c84798c1c71e713c86798823b18c630ac7948f39016607340e58bfd182a3c6c0a68f1f1e4203a402a80790c9a3d240578295052e05cc55286b509fe19cc35f81dc9e9303a402a8f489e6f3cdc3504f4d8c9a06027a5c0e9015e3d2634c869b0d3a19cc33b86790d7e1adc35681dd02ea13f40954f4783963c227a2c0ef02713d0e33c868500d93d063578f3f8e221b2a79ec12900ca3cee35487170d013cc67988f398c9a0e5a798cf310c1e181c0e68bfd191212e425489a69e0f3c1c1ca4f3784823cd633e86cc9e6714a42cd4f318ca6193c3078607039a071c28484ff0972147c4d44f2f8d9a02bc33e86a09e5b0e8c6374f278c9a3c9a11dc64d055508ce119801904753ca60d6864d035e06c47944f2b83ea0902794cbfd182a3c9e07a81849e4b02bc36c8f238e2e1a62790c0d119253c7e0c3818903162f8c5e48f1d808e025a78dc45519113c6602f8f1783ee094a78ac05f03ee0952789c6510c1a180402180450aa13c4630f86689e17194c30786011e153c3e06d80729e1b0f6c21c4f0b87be124a784c64d03093c1e303833e9e0b19342e780bb072d3c0e30c83d909ea124a0ffc1ff0c253c0630a84e30c89022e04584429dff05b40c84efd8c360c8a324c61509ba192277dc6331dd93be630a866b0c893bde30a86489deb3b5c0144ef38c2a11c426b811509293bc630a862f0c8d3bbe06f83009ddb18543224eeb89e6069a1bcc64d06f13ba601180250a713b9e30b854b0cbe124a772c1f906f93b8e1be8ee183f20aa2572c05b01ba0a1c0394ae395c62b942bc858515d92b96578857b15d52b8e5738ae50afe2b8a1bec64d06f93b7e05a80bb03c93b763768edb8e221aba76cc0b900513b5e0fd86129dab036c0e281e29da703cc23d4ed189e210fa767c6090c2212ca766c62f0c913b2e22384649d930ed41db86129d8f03bc08d41ed89e2110a0f3c1ed0166079a325c4e50c953b1630a864a9d871b9c25bc7170ded12c625b860b09613b062758ba29d7f186c11285528c0b11dc23c860506423af6117821b00513aee27c86609d7313c43304eb7881a13b275ac60502220c8a759ceb3161e12fc59b4eb38986132457e4eb188e611d40144eaf844208ac4854ead83fa0962755c2f30571) (ReplayFast.packedGroup 6 0x42432987750eee2ffc7938ffb03963d1c0c08be7179e005c0d587410ff23fcc0a28b948eef04243fc87770eea04243a0815702be26347938bcd172601047af8072931b2f947fd8bca8eef04240a687f88eeb3024793864d021224943039017067a2472084c10906321dd43bb898d15622af655e8c1e9ef7108463a4abd87463192558cf270c9a070c0c28f69004603c415786010c0e1944167833d0646261c1a1897494ff0abc62a498d9e4e181c19e864d070640c23bbc319180e1dd41ce8c088eeb0c647bd9007180d0c66084864d06323de408483190c9a0e5408483190c0e19341cb81cd067e19341cb81cd17ca06b47988bff05020a148028f2118022e4c33b8c051f0a11641708f7686330c6460483830ee90c667938607067a1dd418c82fb130e0e0c3bb8bf086331dd41c18607067a1dd4300864f17e21ddc4c383190442191c63c8a751502161453f43198c020c8461989d506320dba3bbc6010c0e193c1968343069a311c1408321201d1dd630086070c9a263417d8775205e3c9c19e8a41070e2fc41968343188e277c14083208eeb193455e8395072e02ec0e581cd0b9619dc81985b7049e2ada084c64d20523de481482b10476409c32681090eee1dd46028ab1180640cc16e81f5039a0a8c1cd86d3064e1c543648f2a9563180430686510c9a0a0460083210a9a2ac44ef503397ca181c3268c03067e0cb45205029a04e0424814902ea0630e1c520502f98121804303864f0c9a0e1c520833b05020c8432389df205b0d5455f50298c02181c327864d1e4e0cf4520834d0c8e2afa813c1092052409c8164ab1841a2ac2813c2b104763c9c303864d067a29041c38c65204e3152816d02920571a9460450299e0e181c3268395072e40140e6833ea04f0ad45df83a3052a307a812cc7508a631ea807c647145d3f2e0e5839a82130e0c08446a7806601a2352c39d180d0c561948c02852b070c7b4410986de0dc418a8313061a0a5415886a702123dec5c98fcb0d4a2ecc15b82b518020a1c6034fcb9e622ffc79c81ad039a2f9402a81290d5e1c443658f2b0746300c1428c068d4b1934352900f17c91a960a38bcd202a05345ff4109856230245cf8f2717e2407c5df80d51f9640840cd8bd9183e050c7938bf101aa3f2c0cd8c1f036240845ec805502521aa435787170e221a9436581091e5600ec62382831865407e15b82b518660a1c63246a78c9a407c6048f2717e2409460f81c3030a3da40788bbf17b203040a286a6a04b3c9c5f880c902961a9a793c1c91e4d1a9e81180530562019434086830e2e1c6436386a71e56311c0848bbf056e0ad4619828118c90426326902117b204240c38181030602cc00b8096a043193481050238c9a00b40178bbf17b24086078819d0305407e02980790c9a3dec1cb81ad039a071c5f28bff0192052c09486af0e221a7c80ec0af2037115480cc44b1909405e189838906dd405606b8f2ca02730142cb8c0e91e7193447983969d833b045c948f3a00e181c30781cd038e12e480988f50a1223ca809c27b074630a2803c64d072a401c808c6070c9a0cfc807c1cd072d40363068607201715cc2e7500985aa0b5c621500785d23c1c802c64d072a093c782500380823fda800c45518953ffe1378c2c9ffb03547e54ffb81e23d1a78ec0b31e393fe67fc8ffb175e06245d94ffb831e062c5e64ff9979e2ffc0c68bb49fef016c327865100e602d47fac5ef0b953ef67de8be5035e2f9a7f9c0d500e53f5e02b8f2b1fae091a7f8c7150d913fbe5f68bd517363fb60a281289fd71c543424fe180ae098c7f04fe988ae312a7f3c055015e3e440984fe5865a29ea7f1c0cf01962e527dec1b1036e2ffa783cfbd1e0d3f8601780649fbf193430381c7067e0e6a7eecc4d0ac6320a7edc7190d1d3c9679282f69fb3300c2ad8c129faf158c62c4fd58092025a7e9cb6706aa283a7c7cf8f0d913f4605780831f9f1a6438b868c9f9b012c04d4fcb807e025a7e4c64d0b6a2ada7e3c64d16c22ae40b688e49f0f194c01f8041035119fe2298457190519f637880af0cfe1a8a339c6c70d9a19cc33e86810dde3e1a33cc6791f8b1a740574f819f020b6c3268f85180a316462e8b9b08ae175c5b08ab902de3f0e05786990d3a19cc33c86810dd63e1e7c380689f8302bc1f9869d1f7f1c543754fbd839a3ce27ddc2c505553ee636687070ddd3ede02b805918953ed60f782ae9f6707d41214faf87560fca783c26d0c9a3c1a7d5c3ab09520fe27cec56307e53e6e01182ae9f2f3da460e4f8d88ae319a7b9c597075613ac20a426d8c9a3dcc33b8f971f3609b43268fa31f193e560a88f749f1b19341ca8397064e0cc40e58f8d1f3a2ef27c6c2e100f2096c7d582b5018a3e3422c8055015e1a6434e86730cf21b6435682f71f5e17547ca4f9784da3d8411d867717763cc47cb4f9b84da3d8411d86770c9a3e6c5dd8fa31f2d3ec635681289f4b038c0748f4718093e5e62980c500ea0b6c3268c1b072a0e5c19881ad03962fb47cb8c049f3719dc136805f0c9a01e41708fa51e620e541cb8327066202cc0d681cb1f5611640628f8d00aa0b8403c80af0d3a19e43568faf028e05345e78fa11f353ebe02a8fad825204bc07484a918193eae5da8bb11766033c02a814d08b203a47c54fa980aa032c13c8151015e)) (q (ReplayFast.packedGroup 6 0x41ec83e8c4304760abc1588023004e060c2108187189a01ec1c287190d1e02045dc905520ff0e8462243858d360e14057507d847e41ec8008fe3038630640a581cb188e0a540d6805300f20b7c7d0507b805a00bc5dc902117a541de02990758066019a832d01b1fc6070c0e5805320ca1b9c38b868120ea00c483b8c1f0192052c032827718f141e61738c62a0ef0cac7f150759fc6072c83a832b186541d619380b703ee094c12c828101761834303856d20e7172c32786510bdd41961938fe30396014c832832b1ef941c605d80531872108461b83a709520fc27bec0bb016e31d42108c73004e0e9c2548f7d04b141967908fe302ce22640e590650b2e0cac62a5065864e3f8c0e5805320ca41c483985551f560cac6395073817602dc12c85cf03ee3102838c07b1e423f8c0e181cb035a02ec83985cf00f63c8402985551f5631cc611907118b141ce63d8c2b18c641c616f8f76a0cb02dc029825b04a6095c0fb85551f56407661b8277190d3f8e79381cb17e2070c7dac39f17cd23a62aa825488171444233423f8386072c79381ad0176014c11f840b17ce2fc406482e320c223a483280af0d3a1c543648fb504be2fa48278bed03ea09242aa85cf1ff53ed63268f2b04823ed45f648e99e4e072c2058bf103862f9c1d08bee8817070c030840b11d22f360648fe3183923a6205823f1e4e072c303823d0682059c44c81c3035a02ec02988e904c6097c6328c1d186216f4388906920d523a611f81c31e4e06b4029901d05c63cf4474814b179e40845da807520da1b343838bcca0db193479582411f6a306a79ec0531f4e1c1c3668241001e001479e440b881641b27d3c0530d121ac47d3440b88164074171823f038606b402980c901822ed48109055179e306c0a280e51e563d04094506d88164074171823f035a02ec029906d0e221a7c3658241048e002c2aa80af0b9e41be22c8f1aa0db102c80e823f20da41a48374f8f9f1e091a837c607047a070c05d860d0cce402c615506d8816407411f8f270396181c11e834120d5407611f81cb038606b4029864d2046307c064814b00ca1a0434287170e2a1aa43608129025e038c280901c8817072c1358c790386097c135840b047e3c9c0e58607047a0d040b38899035a02ec02987770b7a1c4483581c320d230a2835c64d070628e2834c6c30d5e06b4029864d029604a409780e309fa40760c1818703b91dde61f904f18c1102e0648c28847f072c11f832f203a09ac63c423f8386072c7938be717e208fc1d08f5a847f3c9c83081cb17e20b8c0e18be7019206b405d80530c9a419405786990e2e1a343bb8bb1005a08fc4748bcb01e2060c0c38083084610745fb842717f108fe7938777176200b483081cb17e20b8c0e18be7019206b40299065015e1a6c38c86750d321c5c340868d02ce2264059864d00ca096c11f840b0306061c040906785620c02205cf2703862f9c05d802501c603c4210801517962fdc205818f01051dde793906103962fc417181c317ce03240d6805320ca02bc34c87170d0240845e5802f02aa019412d825f17d21ddc7ea506580f201d45f69063a0aa2ec2830c45517e940760e181cb00a619341979023183e03240a580650d021a0c38b87190d321aa4347901d014e0b5c16e8c6518aa08ec82a82af05622efc0118081030e060a80ec1cb0386307c0a581ad00a640745ec80e50256417e2548c72a0bb1144057501d8396070c60f80c9035a014c8108bbf00ea40727adcc65065e2fba3bbcf270eee2fa22dec2dd03ea01e434f86cb015e09242aa85bd0b9e3c6a36bc7070dad30c63268c311eb6314a82dd05b1829413e0fc904ea0b70da46315059884231a2372c7150dc9415e37086f0a0ab193416182aa9f9f3f3c05744b7815e119c25b8698852b03240608c19052a2ee2829cc5306d23192828c3d11d79413e32682c1055923a60a288e8a09b0134825c1f70461412630686070ae5411602980c12089411e0598300a08b02040338feb0d21410e0748128a0830da414e503f80f20a7281dc5c5201f193c32885e4a00f194c3268301016603640c08f0901e206aa801c6510c9a3e2615782d0979b1a8480e48e982aa2f9a44cc1091e4e1d04303864d1ef20cf2084c1092076301c7c4900f17fe40ec6039007179a042412d86530c9e194402d80411fe6069c8018c11182a17ac2eb889903a623a2807d007179a042412d900f172640f602d80411e1d40ee8038bcd0212096c81d805b00820374039503ba01e2e4a81cc6af0e221bb41fb50378e2a1bac1f950358dfe40ce3708696a01f403c60950318dae1a563838694a05f00b40188bb320533004813c0d905920c02807c27f02113f5606c82c91fa9401e07e8601201e0c8c803500f86a204223eec7dd104e27dc08188ac8fbb1f74080810511951f7643181070fb9401e08486010c0e193c4138361201d3fee3338bfc9f4302bc791cf2300cd3d1e00b803f0356060a558c0b3016e3e82492c3ab07e11dde32980b303860c0416481aa8e8304241a4835b10790426300864d02121d0449281c3030a03c43bb891d06860c8c48447778eee0494303833d0c9a1d0449281c3072d2496084864d124a0e0c3a08fa31811263635080ae8eef04243a0864d124a0e0c7d1877598123c9c5f847418c9a042449283830c9a) (ReplayFast.packedGroup 6 0x8fc0d680530c9a2f945f58077176a41847b18bed055e07e45f4825f1f622ff41728fdf1e5e032c060906317dd3f7e2ad8bfa9f630a5411f8be5017619347b18bed055e009c2108bf709d62fac0fc8be904be0aac8308bb500ee06b402986530c9e173c2e585551fc63cbc17182d717e22fbc7ef82fb17ce2fe428f851112913cbe79782429ec70a548308beb176a08fc5f28077035a02ec02982dd1ec62ff42e785551f62090c36687070d4202bc7f1c0cd17f13ec61358bfa9ec70a545f582dd20c208fc5f28077035a014c3268f6317ee13ac2cb8aa50cc6199c1b58bf11fbe2f9c06480af0d361c6437a84151f5b0ebc1d885fc9ec72ed405d805308422fd41d3856307e61bbc38386cd04ce090a79fc3a7206d31fe22380ae976b19340f781f5055e2fb214ac295024a08fc7b18bb518123f7c5ff4bb598fe099c0928f6318fe181c5da8341065a16f407481ad00a63cfc12086cd0e0e1ac482f81309e7f02ec32986510c9a0b5c16e82e518ca315463d82af055641542e58027177e0bec2108c77087e31d42138910976b03a463f8295024a02ec02986530ca219347ef8395064e3cfc61284eb1f5a0b5c16e82e5183a306c615823b20aa172c5da82fb184e10fc21389289f5b014c0748f3f184a114403b81ad20da1b3438386a1200202ba79fc1ad017619342108c23004e12a4157813118361abc16e8f3f1e553d8e63f81250c0e0dfc1a08f628d2b020434a86cc9f4f0e0c4874f9f83ea0da47b6c2b105393d8e197906b07060494303864d0c1e13fc2848a3b146e13642594c7f852a049411f80bb0c0e19343078c0318323f7c1a08c47187e13ac6268421189612e401384a9055e310c1b48c49870e28da61fc38720d50bb6029825f0062019214ac2ed05291dde7b6806c8b7b19340f781f514fd0bb60e8823f0c9a0c9c1ca8125039d0a560a580c9047e06b402982950b7a300c03b90430d521abc38b87110d1a1a0434f8777015e0bb46168bcd806209cc03242ed819202cc02982ed00ca00ac0168bb91faa025c62282c520110bb611f8c0300ee0324059825b05da31147ea830117720ac43cac02d17991dde05d860d0c0e3fa48058c508b7b052c064823f035a1ddc2de8c070f2a30048278c0505ba3cf41358c128f2b052c064823f035a02ec029825f03e23cf47d382e50e0e30543668c3e8b7b06b43bb879502960324029807720861aa435787170e221a0434f86cb0b7a2ef4624802d04be01923bbc14b0192098c16b8f3c8b7b014c0a581ad20861abc38886cb0d521c5c34080c9017616f43bb8f3d00ca0b9400280310daa30fe12285550b9d1dde12f826b0eed2f360c580808dab318c8278c408b7b014c0a581ad20861abc38886d500ee032405d80b303ea0b7479e825b06020ac42de829e8f2b052c06481ad00a61e5403b90430d521abc38b87110d021a7c3658bcd04b6098c12f826b1892409c61f4c49835a02ec61881f505ba02bc1248f8d0aaa0a5e2e78c6e852b074411f8653034e0a543ca80770ca6074411f81a700a6052c0d6879520861ab438a86b901d2061c7b18296979b052c06481ad0176014c79e806505ae0b741728005006230c412290550aaa173c63147958296032411f81ad0f2a3cf416b82dd180e41546024795847e096c131825f0d250a5e0a5823f035a014c14b87110d5e3eb214bc14b01921a1c14b83848d2740a460342978d3e194c0e8823f034e03240d680bb00a619340198297083a10d404a8c7d18fe0aac2248c5705ba02ba14bc03118721a4c12d8263052d1a4e0a580c9035a3cf41718f7118e90e160298066852f409c63442958ca6074411f81a7030e052c06481ad0176014c601807701d2410c35486ad0e2e1c5434086b902ea13ac626841d086a41d4624423f8176181c3268f270396070c11f8fe3070a0a5c1a08295188e306483d907d188608ec15782b10046009c0c18421030e313403d83a120d6311483490550e222ee43498080852f3f8c0e18f271e421afc80d82968d7f194c303864f0c1e01e460d8c59095212e428f8c5d0a221e5214bcf21070a3f8c0e181cb1e4e06b4029829718aa306c064814b179a02bc34e86bf0e2a000c7d84bcd9e42306c32986070c9e1934307851f18ba12e462c851109520e2c54b46bf9fc6070c7908c1b029603240e58c55070a06b405980530c9a1a6434e87170e2a1a3434086ad00ca04a412d80e30742060c62981870602420c1588080852f3f8c0a89081070a3f8c0e581ad00a60a5c001902302520b7c7cf4297a1020e147f181cb035a02ec05b80530c9a0a5c0c18023004a038c21081290d521abc38b87110d021a7c3768065015e096c16f825518ea15547d58c72852f070c0308297179a072c14b9087030e0e147f181c3035a014c05786990d3a420c38b8715208a1afc35682b5025e421460e508785be0b546324297830e3f8c0b388990386072c79381ad00a6194c303864f0c9a183c14b9081210602bc16f829b183e147c63b84b918e614442548a96a1070e147f181c3035a014c34c869d0e2e1c5435f86ad025204bc0729083210b14040ee5083976a40845e75081838641960649001819a309a14bc18702ce22640e181ad00a6030482282b1052e02bc34c87170d02019412d9006870b08fc0e181cb035a02ec029864d20ca0a546238c192002))) (q (q (ReplayFast.packedGroup 6 0xe3c82f80af0d361c6436886b706d23dfc0b94bdb884610725dac23f052a3c847c29045035a014c1c7905f015e1a6c38c86d10d6e0a5c05980b7030e2ed48418ff9210a0da48338179001e039c14e8bdb056242260258096a10b306c0c48bd4a1072ed411f82951e423e1482281ad00a60e3c82f80af0d361c6436886b721060da40bc8f7f801e0a741588f7ea107061c11f82951e423e1482281ad00a60e3c82f80af0d321c5c37b8681052e02cc62e8c1b03162eec7ea8047013230bc211803108c207540335081828a019a83fc42308c141f60a2812aa0eb2fb45d88be91e3a3db60f98f6c9ecb014c0a5812a976b0a5c1c7823f02da3d940c3837f039e2ed40c4818b20ea41e63338be2a0eb18040778c2106420462836c0bb0166107404c84eb1789308614a8f21071e417c8228297047e3e140d680b3016e013c0238bbb20ce2f025dac2951e420e3c82f837f208a0a5c11f8f85035a02ec05980b71856306c8338bb5184241ae1d984209ecb0a5405b860d0c0e07dc1408f649eff08fc14a8f211f0a41140d68053071e417c057869b0e321adc34c87170d020a5c059830104b60a040348003005a00c40b98c171efe2eda833c053015e1a7438a86eb0d361c6436886990e2e1a0401983a907e601a42aa825b04aa07bc833829ca0d30a54790823f202722648098c14a0c7165c20a50618cce323a82fc2df20f1416634e87150dd61a6438b8681074e009c029803300d20fcc474c25b11d141161c784570892324a1c7c0bb00c20e3c22784491916323621083af876610021c7c0bb0b9617442e78555052a08fc7908f85035a014c1d7838f18c2324416f80af20721a74231871508461bac20e83f3075632321c7c3af0176173c2aa823f052a3c840299045071e0fdc1f984a9074e0eac2108bf7038a30921c7cf85035a1bac37687150e221a7435780af05be306c60281c517da03a4254838f0261411602980bb035a0a54790823f1f0a173c2aa83af2072172c2e8840b18ba0b7c13f83b0a0731bec37f87150dc21bac35183f3015e0e9c1d582df206f108462d4f8d9f0a301460882df1ef7144425b43af8176173c2aa8295047e3c847c281ad0ca6181c327864d0c1e0ebc44c8c09180a304c60881c7039a2ffc28f84b917ca09fc28884a907620a6c54b43af8176173c2aa81ad1ef631e40e381cd18520ebc5fd4f7b8176173c2aa81ad00a63dec7c68c1f038a2fc407484a907ee1bb438886af205305440954f8d835a014c0e381cd17ce054413f80e9095201b479d812a9ef702ec2e585d10b9e15540d680531ef607347c683af81d20eba7bdc0bb18ee144423386fb0e2a1bac1f983a707563dea7c6c0bb0b9617440298bf90a22057c13f846700da3fac37d43af80a6052c7c64297852a08fc0d680bb00a60ebc603829718ca071c0e6826d183a2fbc2e7814b01d2155463384551f1b12a481c812a852f0ebc05d864f0ca20a5c7c68ff518dd0a5e1d7829718cd400616f83690022004c0bc841105450a5e11f82951e423e141d78c5305be06b402980af0d3a1c5437580bb18da0a5c1f983a70756416214bc0bb0aaa156414b4fc3873e30721d7c0bb0c9e19447fa83ae9f5b09f41d8c0531f850ebe029823f052a0e8c1368f211e360e747908f85035a307c6048c7b18aa071480d8bf1015e03a434d87190d6e1bd47be859709d610541d781790762198c1b585fc9efb06b480d80af0d3a1c543758f7d064e31cc7cec4a91fcd3d8e14a8f2118aa08fc7c280bb00a600c40f98015053e0e9c2cb8f7a9eb3052c821467f8cfe3d6279fc699015d3c7e029806c9e37421c16c8c54852b0a543cac0bb20190bb61b48a9e852b0a540e682ed08b3116417282e7188d116662882e318f50bb67b18295038a073411f81ad00a6193422c8c51182a30ac63d8f1b00ee02bc34c87170d021e5463182af03f231040af82ec8f2b08fc60a8077035a014c78d80af0d361c6436886b7017602cc1b481f5053a0ac478f817302ee00442758c8f083a32242118f51192511667b18295038a07340d6805308b21e547d68f3f00ee02bc34e87150dd63e748008c1920fe311a800d0292002098c12f8c30a05307340e2864d03de07c42de82af186240261d08c1aa00311640d6805300ee02bc34e87150d921a6438b86d9039a07147978241064e40248008c25201713ac61f50098c9a315463282ab056216dc17b5001874230fc2758c689e7f0a540e681c5047e3cfa7d6c295039a07143ca823f1f5a3cfe6048bff0742301a3cac4591ec608fc0d680bb00a61e5444c8c0320023e1480980af08421a747ec8f3f1819400611f81ad00a641548278bb3180201d4016825f1fd302bc7efc6990e2e1a040344795852a07140e687950cce307a3cac4591ec606b40298077015e3eb434c87170d1a0a540e6866700ee193462a82ab20aa0ac43ca8bbe9f6312942fe4f9d8176014c3268421004e0e9c1578c431f3a31627d6cf6301760a540e681c508b206b40298077015e1a6c38c86f51f5a10841d3869d0e2a1bac7d88c191f3a308a7d8c2950176073422c81ad00a601dc057869b0e321bd47d6841d08461a6438b86f70cce31dc28884609f5b01dc22c864d0cce31d42758597154a10541b586631f592ed63268bb5183d3d8e14a81c520c92ed661283690b2e13ac5524295852a) (ReplayFast.packedGroup 6 0x19341cb8c7482df13ac326836902de007c01080b9055e40da79bcc8b08963cda7a5c0b70c9e172c05e8f4381b217ba79bc0b700a6193463a8c8b019a0e6c1938331189a0b740fa82671e6e02ba0b7c4eb06d205bc62c8c8317e71934354c2af004e0a5e22d842082df0da40b7823f847e11542758077016e194c32881cf08b6107421083b308860a5606b80bc839f014c3268c5b19163c8406681ce847f11542758077016e194c328864d047e116c20e84210846009c1d383b308860a5414b82af18b90a5e03b80cd1ea10a5632682d9017a0abc06c8c52847f014c3268c2518b6032479081cf855e31340fc82e302d330e4057825f00623f7a05bc23f016e03346088169016e0334642417189522ff20b5c667192505a630781690c0e071425c81c7016e033414a8f211fc631740b5864d18ee0da42548a9482d702dc05d80cd018201845e384eb1916107421a840082d3419405bc23f016e303405b823f052a3c847c281ad00a605ac0b481c5038e2f0480c80af0d361c6435b8bf518b231cc074836902f105a60b580b7047e0a547908f85035a014c326816902e22f040e6867705c2306c5f68fa50296073c0ba86b90e2a1ab45f941cf852a3c840b88169016e2f0433b82e1183607345f6814b052e06b4029864d030e062c5dd8fd5185e00c413980650d021c5c3548bf282e305a414a8297016e40640b5823f1e423e140d68053015e1a6c38c86b7039e07340b8817501d22fd25e6c053000e019a0b8c187016e0a5c11f82951e423e140d68c2317ea062c0b841cf8d361c6436886b71f0a06b40e7817705420da463941cf854231cc1b481ce85433dfc62a4169852a02dc80c823f1e423e140d6805302d20a8437f81cd0dc22f04351c6a3015d05ae05b816b038e31cc5e68be6986f13ac5fb4be78cce32225e6c23f052a3c847c280bb016e05ac0e38bc1035a014c80c80af0d321c5c37b85cb0ba23214275846317b6320a5e0cbc105be31ca5e0cf2118b10e3e82f8f7c839f061c611818903162f745e18fd51e3a3db461b417197863f5480e8f77186d05ae0b582951e4202dc62c823f02e2073c150867705c2406405b823f052a3c847c281ad18462fd40a58f4a82d708fc14a8f211f0a02dc80c81ad00a631640b881cf054219dc17080af0d3a1c54356816b035a308c5fa85091ec90a8605b901900a605a46118bf5190e1bec0a5827f1e8505c605b81cd18e60e7c6114169816e02ec2e585d11846102c64240b7847e0a547908f85035a014c1c79045016e30546028ff905c202ba05bc17102d2193405b8aa51ee60e3c11f860d0c0e073c33b85bb0ada2a8a05bc1711ee641141c7823f052a3c847c281ad00a6073c33b80b7015e0b847b780e917d902de0b88bc101d202da0b8cf7305420e3c14a8f210c0e183c0e38c5518f62f345f884b9095231d42cb84eb165505a60b48f73208a0e3c11f82951e423e140d6805302e22f9c05786070c1e12e40e78f630ced2f9e7b9823f052a3c847c281ad00a61a6434d87170e321a0435b8175000603a45f3815f00cd05c67b99045071e08fc14a8f211f0a06b4029817117823dbc0574f7d98aa0b8463d4f6f852a3c8411f81ad0176014c0e7867705c2306c5f684a909d63d9462d86af08421c441d386ed07e12f0634e87150d5a3dcc11f81ad00a619340e78bc1016e052c5f9cf6f208502de7b99045052a02ec05b84eb17ee108482c83b317e53dce1509045071e08fc14a8f211f0a06b402981cd18aa31ec17080af0d361c6437a8bcd1ee631d25e6c23f052a3c847c29045035a014c150838f18f6315417080af017602dc5dac42120b20ecc638416985420e3c11f82951e423e1402986070c1e05b40b48bb5038a071c5f884b918aa31ec25482e11656165c7be4bb5871e2ed433b81cd052a3c84303860f09722f347b1c2e117da12a42e08b2a979b2ed40e68297052a061c822823f1e423e140d68053015e1a6434e87170e2a1a043568bc103162f342548f64979b014c5d8815f1faa2f345f44bc1835a014c5f384a920512ed60c382a1208a0e3c14b823f052a3c847c281ad00a6315463d8c1f05c206240c580af17b22efc34d8fd51e3a1c6461982b10cea1b447b142a1a08a0e3c14b823f052a3c847c281ad016e014c1bf905f015e1a6c38c86b70da23fe45da81c518420a845e081731efe003c07380e9053a2f2c1589069202a2fa415b8bb097830a54790823f178130867c28bc102f203a47fd4bc18cce416a150c187047e0a547908f85208a06b4029838f20be02bc7fc8bb5038a1a7438a86eb0d361c64368829702da3dfc5e08c2120da41ac83882b1053a0a840f98be8a0e302ec05986530ca2025c04e801b0096108421c506d9faa41ae3338bc89843063483c4bc1816e02cc0d68295047e3c847c28297208a0e3c82f8053015e3fe45da81c51efe419c34e87150dd61a6c38c86d106fe02ec329865120d2420c610907520da0a841588f1d178241ac21f42a1847e0a547908f85053a0a840f98c410b2e41c2841c0b7052a0a5c1c7837f047e3c847c29045035a014c82f80af1ff22ed40e290690166193c328807d05a2179418350698c0e0a0419e8f169ff341141c78295047e02ec05b9069084241641d98c0a976b0a54790838f176a3dfe3338c62976b2ed411f82951e423e1482281ad00a6)) (q (ReplayFast.packedGroup 6 0x1c5437a869d082602bc21382dd03cb2efc82a8c54839f112403b80b700a606e40e7845908ba02bc0f2849d1f5a01dc0dc8053015e1a6c38c86b702d2059c3268c2102e2413c15784a917d207bc7dd8bea83cb1a7438a86eb0d361c6435b86990e2e1bdc34081b9016a11240b48077016e014c1f883f7074e001c008841f00ce05e40ba842306d2061c23086d50a1a07542b181e51831073e0dc80b9089201dc05b80530c9a073c24e9033015e0b7c1718c4309520abc5f58023027540ce0e7849d08b6112405b869b0d3a1c6438a86b70dd641b47a890751f5b02e4378c607067604fa0e7c45b0372112403b80530c9a41e405782df05c6073c62183ab20aa0aac1f88bb905621bc421390331f5941e6029869b0d3a1c6438a86b70dd641b41f85075a0ea157c2548beaa0eb12a45fd50718172181c838833b028141c60dc80770c9a008c07180ef055e05e40ba8369210941b60dc816900ee00441d5817906d2073a835c0af1f2204aa834c3a7075610846454fbd82ce19340d78fbd183e4196198839aa0b33c8462e504589b2148a821cf3118ed2ae63268fc9157130b6821807700a630b46348c4d04c6175c792504385b60b946224f8180a601846298c4304c6158c7c0503780be02f2814cbc720aa31727fac64f0ca211347fa8c88a03b32147fdc5cb0ba2119a55bc1b900ee2ada616c07700a602bc7fd8c450d321c5c34080530c9a0abc0fc8c2d006209bc0344ffb80a602bc34e87150dd619342b18f63055e31ac0f7823e9f77014c2b1825f1e5d310613180530c9a01a4016803117923eec62046d58d3a1c543648c631e4231441bf8459016e014c32686d504be07c41578241003e008c193832f02722ff27fcc32f1e793f8e7f18c83088e32127f1c44f0892322a7ebc2d905c631127a1c0530c9a312c62c8c67055e098c0f7824298f7037c05e4ab781d219e61978fe688cb158c55b416f816e3ce20b4c16f02d2119463d8fd702de41bc03b81bb08ca05a47a18c7b0cee0b8402980af0d3a1c5435686eb0d321c5c37b80b70c9a19e463b839b1efa0c9c198815f20862fe27efc0531eaa16cc7ef4f5580a63d527efc46708c613f421183f1074e107a7aacf5107ee0e9c27e907f083d3d0e7a18f551faf03240668c771efb3cc46134f5582de41bc03b81bb08ca3d0c33b82e100a602bc34e87150d921bac34c87170dee05a47be8679816e193433c8f549efb3df46424fc7864e0e6a7bec2e1016e014c3268c4f18ee07d42b1839b064e09227aac39718e53d0e0b7816908ca31ee0dd80770cce31ec0668c9298f70b7c8378053015e1a6434e87170e2a1bdc3758c8920de324c33cc0530a1213fc1f88461074e108c20f4465816e19347aa84651e423d0a232c67902de3d5433b8169016e19347ef8465072e1162232c64d055e009c20f842303f20aac15886070c1a15dc83781bb00ee014c3278651015e1a6438b868d0dee3eb47be9055012a17ac27f8c7b1f8e11946278563190931ee2da85b71f9205b447146778cee31ea33ccf5502de41bc0dd807700a6318c6218c5505ca3f7c33c86c905ca02dc326839b064e099c7eb46a780a631446378c8104c61a9a7aac16f1fbe3d547908f7e9fbf032c06080cd18ba31ac82a8bc69eab05bc1bf845902d241bc0dd807700a602bc34c87170d1a199c7aa4fad805a02127becbb917862edc7acc56304be0ec27aac0770c9a318c15582af0562009c0fc841f1882108c7aa8031010a2f220b4c16f09d6323c0b48c5b05c241bc0dd807700a63d6405780c9184a3cc47d64f5982de13ac647816918b60b840dd80b700a6193434e87150d5a1b248308c7507360c9c7be8f5918993ebe1ce8c6882d305bc2758c8f20de06ec03b816901960304634905517893eb63338c749eb30cc47988c371eb230920b4c0530c9a3c841578c4d03f20b940b44f7d80a6099c7954f6f865231327b6c0cb089e3eb27b1c44700a63eba7a8c05307e53cde1588fcc977b032c0608bbc952f02bc34c871711d31bdc231423f84c63cba0b7c0b70ca6193c328816f0b9608fc20e88e9084108fe11f8f6282df05bc11f8f5109d606ec03b86530c0e193c326860f08b6320c63a8f37097230dc25484ff152e3cc428f4f5189d602dc3268f5117e63d0e1cb8c54847f02dc329864f0ca208fc22d841d0842172c474c02107663d0c05e423f847e0b7c7b784eb037605bc03b8053186e322c07480cd089602bc34c869b0d3a1c5c38c87150d021bdc35b86d10dd605cc7be8c8b0896033405c80b5190623a47b6829c847f13ac0dd80771e9608fc22d802108413e961d08c249edf01740b780b70ca6193c328823f05be3dbc22d841d084202f42e583b31e873d0c2214f6f89d606ec03b80531916033422580af0d321a7438b87150dee1bac7b78f7d8b96173c2e8855519063dce22580cd00a6119c27e83f69edf01dc2758c8b019a06ec029844b015e1a7438a86eb0d361c6436886b70d321c5c37b868100ba02dc05a8c8311d20a747b6817301c600441f8849d027523a602981ef002600140fa83f300d223a46264f6d830e194c32882b11eda025c04e804b08713db6645844b178a01fc27f8460847f13ac0dd80771e962fcc11f8c589e97322c22581ce82df19440b7845b083a194c21083b3088600847a5416f82de3d8e2758f51816e) (q (ReplayFast.packedGroup 6 0xb60dd802c82eb2d942dd8b60805b3dc401686a702ea0a4c03686a7176a2f041768c46978301dc02980af0d361c6435b86990e2e1a040b4816704c631f40348563000619dc82d8178976b319436ac66718dd1a9e7b8845882eb1944036864d02ce00b436a82ab055e07e416982b1004e01dc02980af0d321c5c34086f702ea1a9c6168c4118a11a9e20f8423086a118c2eb86a68dab181c30685770c9e19442f58f8118c505d66228c311eb231ba016c1bb0c9a02dc1cb845b00da01dc029864d02ea00b415781f90daa311c6328c3305ae098c0188fe88dab01b403b80530c9e19447eb829b815e41b42aa81d58bde171a0bac45b016a01b403b8053210e02bc34c906d0e2e155437b85c70ba2119c23190850846311c63a8c65084e10941318f25177e3cdc638402d88b602d4036816900ee02dc0298c5318aa310c16c8263015e31f434c869b20f2155438b8719093a12a42e386810db21adc5f685d100d20bdc838802d005e0ac45dd8f2d17a901b680d8175016e01b40ea81b920863ef20eac1d500da32120eac16f00da31dc03b81751e4201b40ea816b00a6173c62e855518ee41a416f8fc083ab01b40ba8f2102d2014c0ea8c7700da05aa0eac0770c9a116c6458c7705363172036c17500be02dc03681d5037231ec7de41d582de01dc02981750daa2f0405786990e2e1bdc5da81d518e52ed6036817500be02dc80e851118f6308a36ac06d02ea3c8402f816900ee014c36a838f015e1a6c38c86f503aa315433b8685176a31d20eac06d02ea017c05b8c7b0cce075236ac06d02ea3c8402f816900ee02dc02985cb0ba21b543798c7b183d1bce83f8f7a8dab05d403685cf0aaa172c2e88f2100be02dc63d807700a6018436a9083015e323483646e7879a100236ad039081501b605b864d072e01b2342c3ab20c510563268a9f0a022a52036c41518e605d4790806d082a05a432786510c9a322462c8369154a16d42f28aa6882b06ec0ba8f2100da0e3c036817502d201dc02980af0d3a1c5437584150cee1a1436a855918f11b5602980af0d3a1c5437586990e2e1a0402f83b11ea209cc1d38007075230cc0338c7103ee01440ad802901de2f62342c6070c1e12e45f884a9165616ec1fb441580ee014c057869b0e321adc22e80b502ea017c0b4841506d2419c0bb81790cce32040c380e301ce0ecc5f1841f009e0f6408d44158cce1b52036c1751e4205a403b80530c9a116c0dd806d18e63164641829b86d20b7c55280af0b32199434d871901d71adc075817880db01dc029908b015e116c0ba8f2100be05a405b907f21061a1416f8c750756317c2e385d118f209fc03687170dce1ad437983f1082a1274254829b17e205e4071813a80db014c34086f700da01a4233815b005a14345ec8bbf03423b7a62fc3ab05be05a403b80530aaa3d8c63c86e70dd209fc38b87190d021adc37a8069082a000c14d81788d0b05d4790807700a6422c057816920fe420c22d80b5016e31547a58c5f0b8e1744630827f0d0a14340f5468580ee014c23386fb0dfe1c5437086850d7a01a4001838b02f141fe329864f03a2144428f907e98bf3c8402985551ec63184373827f0e2e1a04036806902be05440b2815b005600b4019908317da317c5ea8bbb18ae06842488ec6a117116c34c906d0e2e155437b85c70ba2119c22d869d0e2a1bac029908518ea0eac28083f0a10b140483c5083983e0b7c60d507f8c9a2a7c5a8829b07163152836c69d0e2a1bac34d87190d6e3d8c7a8906d18e905d605b8f3902e93e3e7c780ae9f3f0b74795417582ea3e7c63b479d8cee311c30686070ac615dc3ce80bc9f3f05d47cf8445201a40ce642845719253e7e0ba8f9f201a05aa7cfc1751f3e05aa076c1790b321994075c0ed01d617f27cfc1b902ea01dc029845b1916313c64283ab05c602bc34e87150dd60fcc610c55f1921073e0298c2082eb05d463981cf02ea40345f34c7d80a602bc34c87170d0201a40028f2e97870bf405e41cf82ea31cc0ba816900a6073c5f342ed8cce314204cc04b0131073e0dc844500ee193422d8c8318960b8c05786990d361c5c38c868d0d6e1b4437a81cf0826001c8008c5920aa0aac5e182b10109073e17180b500ee108c212842718fa2f0c82a804b18b23e7c04d417582d201dc029860d0c0e11240e7900d08b215dc0ba8c470cee06ec2b180af16be1a6434e85b50e2e1c5437b86eb08ce14046104175839e403422c844900ee02dc02981b9015e05d406f82ed0842008405e42ed8d3a1c54375869b0e321bd4224816900ee0bb47a890331fba158c2099063084e310c82a8bb8a0671a7438a86eb08920bb47a88fbb98a2157c64b42ed875641820bac0530892403434e87150dd6308434d87190dea1adc34c87170dee1a040dc86070c1a15dc0ea8175083a108421183a708c616dc7a841758c9e194c28f844902d201dc0ba8f511fba158c20a8c190b66102a0eac64f0ca6147c0b4864d18561b5428882ec82eb05a403b8053000e00441d583ef00ce05d461281d5169d30861f883f7074e0eac2108fdd191d073e224816900ee014c3068607039e311c0dd8c210cee11642bb8563015e2d7c34c869d0b6a1c5c38a86f70dd6119c28083f6984311240b4807700a6116c63a83ab18423d8c7d6c55f18f1308637486eb0e32) (ReplayFast.packedGroup 6 0xbf4803416f8b961124806802d03823c842e88595016e014c81b80df05fe0bf48038f8d17fd03ae0758595005a02dc303864d0c1e111422d81c1075a05bc6088c8b1e4e061403d8bf90972038c2548a9507160a6a1d6c02d0382111405c8595016e014c32683ad181a01e416f8f27030a02bc5fa80e301e21a6434e8bdd0e2e1c540a286810d5a04a45e0832f189505be01681c108b611140758595016e181c326860f02de09b4607807905be3c9c0c28bf70972038c2548a9505370e247f3416f85363c840e084450172165405b80530c9a05bc79381850046038c07886930aaa3d8c03186ed05be1c445f68bd50d5e1a9e254907c8d27181c19e825882df01ec14d8f21005a070422280b50b2a0ba40298c0505be05bc03180af0846109421385550d32302c5d985c70e2e012c04d868105f6304c817869304ee01a214dc02d0382116c2228595016e19343538c4d04da303c171807905351a9e0e08445016e19343538f27030a008c1578c3105be30ee1718c4298630eac03d859500a6018c057869d0e2a1bac83a83f08d4f00b40e084450b2a300c171806302ef157c60940eb8b2a00b405b86530c9a03ac6048f4d030a007407889db005a1dd4604864d016e06140788bd9028a408c44c8053088a116c63a86a718e503ae2ca802d016e194c326817701d630b66088bc79e9a061400e80f113b7276c05e40eb8b2a05dc01680b70ca619340758bc7181a3d340c2903701e2276a5e3c59502ee4032075c59502ee172c2e885cf0aaa03ac16f807900a611240e080af0d321a7438b87150dee1bac7b94595805a02dc06480c1019a309c5e38f69182105de01681c108b6111405c80eb05be01e405b80530c9a02bc34c869d0e2e1c5434086ad0b2a2f040bb8c111e4e06145fc80e301e23086254907d17c12f0601680b700a619346068f27030a2fd401180e301e22f740178145176b01940948aa784b60c9c1294177805a02dc029864d02ee303c793818517ee038c07884a920fa2f7a2cac0eb00f20b7c0e0844500a602bc34d87190cea116c55388e9189e16546454aa780f200b444c80b700a619346068c4b190606140fa841101c603c400a802f17b923a601681c108b6111405b864d02ee303c626829b9e4e06145fb80e3065e3e72075c02d016e194c32680eb05363c8462e8c0508963d340c280f111d240dc4edc0d901be06aa474c02d180a3c9c5f6864d016e06140788bd5028a00bc44c805308b609b41d686a78822019e254806707e21a167a98680839f00b405b864d1812073c62a429ba01a03ac22d829b075a09b40e082e30b2b01ec222802d00a602bc34e87150dd605dc6088c211e4e3eac5fc43ad805a02dc3268c0d039e316214dc02d016e193460181cf188509b601680b70c9a303c62d81cf9f3606120bbc02d113210340b7c07b00a6018c05785550d32171c38b85d111d1018e029807b0cfa3d8a016c063005a03340648f7c82d3311c33b860d0c0e15dc639856316bd03ae06080cd205101b67b386e880c700b406680c1019605a430086070c9e19346358c7720520da4036806312420a04190864701cf276c5548359108d018e01681690c9a018c423406d98ee181c3268c4f06760ca451c402d805a01b4073844520e500b6073802d2065039e0b7802d18ee03ac073802d00da05a41b4864d154a193c32885eb0d4e324a075c0eb039e3c841ce8c5481cf00b4136807700a603ac03681cf1e423c6c057869b0e321b4435b905918ee00b4036816900ee0da40bc8177001e039c0c3829d05620ad41598be1178e30ec839804d016a025a136c1b918ed073e01681690c0e31dc0bac33b187d03ae016806d18d500b6036802d088a11247fa402d80da03ac78381cf005a05d46398f2100da193c32880eb0bd600b40b4864d191231642eb8369154d05d60e7806d0c9e194407585eb005a05a43068607191215dc0ba41cf80da00b463340eb82de00b4036816900ee014c32681cf04da3c848398f1b08b606ec6418c7318b202bc1b4869b154a1c642cc866501d509b601681cf00da05a403b80530c9a06ec6258c7305c6098c057869d0e2a1b2413685550b8e174479282b1187e0aac1938f2b18b109b662580531f663d0a0e7c06d18cd00b6036826d1e0e06ec13681cf1e420e3c0b4806d0c9e19442f58bc1005a01dc02980af0d321a6c38b87190dee1bd414d867718aa175c342846317b631d214dc26d039e3c841c7807700a602bc34d87190da21adc34c87170d0205a4036864f0ca217ac5e08f7f06d230b20e7c06d0c9e194413685eb005a05a403b80530c1a181c22c8577039e02bc0dc867702ea31920e7c6070c1a15dc22c864f0ca217ac34c869d0e2e1c5434086eb0d92073c5da817502e2017414d41758bae05d214dc49d016e014c628817104c601a40028241064e04fa136c06d20e600b60dd816900da00b4790829b04da193c32885eb17820e3c03b8053015e1a6434d869d0e2e1c6438a86810d6e1b4437582a1185a0da41b586770bae2d942ca85bb1ea20fdc31483ad0bf930b60b4807700a619340bc8aa70006003c03482f105392f06326905318de2a94353c5b5154d0a6e0dd80b70c9a0e5c14d42ed89522fba14dc45b00da01dc029864f0ca20bb4843829a85db116c0168f2100da01dc029864f0ca2315462982d90535))))) (q (q (q (ReplayFast.packedGroup 6 0x3040b580af00f201d45f68bbb1ed21afa0b5c0530d321a7438b87150dee1ab40758c2117f103ae2eb84628183014c6318bfd152a2f8a043cf270535018e22d907280c307040338fd7005a02dc326806118ce303462580cb1e4e061413180f10d950186033802f1fae018405b864d00c606140128421010e05aa031cfd700c200b40298c15180e300c7ec84570196098c63e86730016090a030c02d016e014c22d8bf3084200941d98f091816301c6068c03180a00cc065826300d21a0438b86c702ee3eca017c02d113201840608f2113b63c9c1d6806101823c844ed864d016e061407880670b2a3c9c82f806300a603ac5fb8bdf18b600bc0a2807902e202bc2228ff5191505c60298f2281d701840608f2113b6193405b818501e2019c2ca8f2720be014c03d80eb02e202ba075c02d11323c8415080530d321c5c34080eb0b2e1a945ea40eb8d321c5c34080530d4a2f8a060c06317823c9c06081bd17e90306033806100c611645e0864d016e061407885951e4e03045538c668183018422c806700c62f04793860706820304075817188a63d5a075c23b056201ec32680b7030a03c40718f4d030e16547938053015e1a6434e87170e2a1a3434086ad04da03ac0b8907b17d62f4c0408145177201941628ffe82e301ec02980af0d3a1c5436486990e2e1b6434682b1005a226413182f70b6630fc7978247081a00140f8832f010a2fa41628bb081d7014c5f78bd701d63112060c64d016e061407880e31e4e0304357406380c2019c016889900c63c844ed8f270b2a0eb482f89db0c9a02dc0c280f101c63c9c33f802d1132014c11f807b015e1a7438a86ad05420bb42cb817120fa2f8a176c0530d4e2f52150c2a117f908fe0298c5b17ee2f7c03c8145095241aa031c1c100c21164033838d1e4e165432680b7030a038c078867f00a60e04057869d0e2a1ab433c806100ce11641c68f270702193405b818501c6165433f8063047e08ec15882ec8703183c30384b90c1a15dc03d8c8f17ee3f74254879685db098c303860d0aee014c5e48f250ac63f241c08f8e847f31a47ad8bef05da01ec7f34063871a165433f805300c63dfc1c58c6900f207d47ee823e871b181c30685770cfe00b43278651182a303c6018563177a17ac1c68ab8977b158c03d802d180e098c065805306523e3a365cbf50d962f72274c4e90bf92a9e6268bf717be098c365c32f028a3cf22cac0b70192032c7cb8bbc80c70eac227807b1fae193405b818501e2038c7938053015e1a6434d869d0e2e1c6438a86810cea1ab436480630b2a19e65f586a717a5165632680b7030a03c40718f2700a607d400a802f17ae2f2c131832f1e55018e32680b7030a03c47938c5317aa2fb43658c4280c30184033907280c3019c05b80530c9a02e42228595038219e479381850046038c07882af11d201846338c8317ea2f7403d802f028a02bc34c869d0e2e1c5434086ad1fc201940948aa718950186033864d016e19e40c28023055e23a40788f27038202e403086930aaa018a474d0871e36314a031c063192231746458c6b00f23db2352c02f2101018632680b700ce19e40c28023055e03c40718f270382165422280531fae018403c80af0d321c5c34086a50b2a313c5fc8be118d61b2e0a28fe08d4b019c7eb81c10b2a193405b8679030a008c1578f2701c603c403080790c0e0d044748c3e8cf300b43524067805a226405b80530c9a019c33c8c090eea19dc0c29023004a03c45ec81450d9601e4170859718ea10842228595037e3e82365c679039d1abe0298bfd18c631440de832f04da1abc38886cb1e5609ac64b40c18c9a02dc0c280f101c63c9c016889900a601ec229859718862f545f68145065e04a435787110d3e02bc06480c118363da45dd438b8382193405b818501e2038c793805318c609b403c906f0d5e1c4434f838b015d19e60338679016e2f1c14d4bc98c9a02dc0c280e31e4e07045fe817118a20cbc7f3838b819203041c54bc78ca619345e349db805a404a33cc06702d602e403380b70c1a181c32689db17922f047938185004619e25e4c9db0382019c22c80cd088a02dc029864d17823c9c0c2802301c603c41578c5918962fd45ee8079065e05147c5426d80a62ff45f180eb18a10186222805300c209b46218bed00f60cbc0578f911fdd2f060168c0c80c70334222805300c609b45fb8bdf152b01e401781451f41276e303806705363c9c04380b90c9a02dc0c280230c1a19e62b68692882b0cf412943ad837a2ff45fb82a18b2e2fb2075c32f1fd9021e79386070c1a15dc32680b7030a008c157905f01c600947a68187019a1114016889900a6183c0e0845d0972107c21180eb054201e405786990e2e1a3437b846308c2143428884150532021c17e85b3071730ac7b48bc885fb140459440eba0be0334016889900a603ac17e8079015e1a6434e87170e2a1bdc37584611fbe13f45fe867918a10bf66318563188503ae82f80cd00a63dfc03c80ea853700b40b7c667182903ae05786990d3a1c5c38a86f70dd63d52033c02d016e194c326859501d630247a68185003a03c44ed802d0eea302432680b7030a03c45ec81452046014c222845b18ea31cc1d5806681d700b405b86530c9a03ac61680eb02de40342e5802d016e40dc60680df05fe) (ReplayFast.packedGroup 6 0xfcc76089210afa2a820bac02d174a194c328864d171e10fc2138ec1150905be00f80371e4200b43298651173631740b78041008600fc7c38f13008a2f54617843f1776315c213818d18c214fc45f416f805a3c845cd80c1850a037c02f8072806f00dc0608abc806f030401b829a82d307dc11a403782d2007c0608f2102ea00da0b4c01f0182193c0dc8f2111d23e14328803702d20a740b7869b0d3a1c6438a86b70da21bac80081d51e4205a40dc855502e20fcc6428c23190e13ac06985d90de50bb60168b9b02d62e945d082df088e01641d58fc08183007c7908f850376030463a84eb08a200b45cf80dd050a307c790805f18ee03b4639907f00b20eac057869b0e321bd4209842518e2011403940c181820a8e1cf8c2484db0e7c60d40c18376007c7908f850c02181c327864d018203740b4817104da0a1418083090562174432382ed0546034460d836909d62aa41ae892085db0e7c61342a3815e1a6c38c86d10d6e1a6438b86f709d60a8c2058c1a85470da4820800f02f109b616f908318ba13ac83f4171889e40620b4c64f0ca6147c326805918b2321461183690a221dca060c02d17360da40b4401f8182007c81540c1803e03041518c65188e181c19d8261037600b45cf82d700ae01dc63b826d0d3a1c54364817117e20cb42de824082e3036c02d86530c9e071409f81eb02e2146a151c0c1003e2af2150c62b0bf905161c18144853b194c327864d183a13ac28f8c6b0a220e0c54f429b9f4a31a2060c01f01823eba136c0d3089602ba11fc69f015d05be0b78c6b184e033c82e416f888e02bc06980d1183900de8048c52803f007c01b8c090f2a05ba0e7c42715c505d6275866702e905a632786530a3e00b43268ec1174a2e542888a9e828b19345208a39081a28ca01bc077003e02ec7db900d0cfe051463a8c470cee31cc2de83ab0ac605a45f880e9039e165c62a81e5209e30cc01b80150cea1c643748faa839f05a45f886070682311c05d900d0cee31cc2b1860d0aee3f920b4cc470176403433b8c730ac6181c30685770ca6071460f84eb02d2165c62a81e520aa062c0d388d0828b007c06080bb201a4182017c383147d007e326802f055e415432986070ca2183c21f8145181a30246078c0318222ecc00f842706822f9425c832f095229120a2c02f0ca2194c82a843f0c9a0abc14986070c1e051463a8c7703ca31cc00f842709d62fc425c84a91595051603b8145005e193415790551fc6007c0e78c4d17ee320c6458bc505c60cbc07481d98952031c7f341cf8c0e0d04805401f8046007c30381ce82ef3f3c042402f805e05160dd81c1181102de19480b682130e1c45840b786562faa017c607005e0d0405b8c09181e30146018be5065e04242cc86070c9a183c60684b9095228dc52d866506ca13a205bc02f016e181c1a0860f0972051463a8c4718e62fc425484eb065a296a0a2c60f0c0e12e43268369187e30dc2758c4d19060cbc2548a36816f181c1a08c5518b6310c5f6832f17da181c3078c59097212a42758a5a805f0514017901303b202da0bac6530c9e05da05bc0b701ba05d463a8c7309d61e720bad0610cce181c3068577191213ac0ba41778a3e05dc64941d9805e11720e7c33b027105de32683690cce2a7c2888c2a82eb19341b486671f762a8a05bc02d0c1a181c3268b99173e2e8c5d583690b2e15dc2328ba0805f00bc06f86070c1e02dc257817189b207aa05bc05d0de100be02e8067005a00bc5c98c1117fe037405b402f805e4032031c0dd017900be0a280671f0a111401780ed00c6322c0688c2480c70da47db864f0ca6147c32684eb00c62a7c38c85010dd2211c0ec8925184503b663b80d1183d018e36886b709d60da403180ed054505ae0168b9501a22e920a2cc5b180a3154060c60709d605d205bc0d1005e02f2033c06705be0b74623406798763152017cfb7088a3e14057802f016e019c18a8c0880cf11147db80af0d3a1c54364806704b603046238c731f5a3eca060c327187e13ac7b74067888a3edc057869b0e321b4435b86990e2e1bdc05a830906021744158806706d231dc2058c1e816f11147db80af0d3a1c5436480b7180630340fa8177049102de2228fb7015e1a7438a86c90d361c6436886b70c0e0cec05b825b1e56311c8058c4c816f3edc05a83010562019c1b48c4718e631e40fa855f0491019e14e8063801e07d40bc84eb1899018682485c6805f1a7c38887050d361c6435b844518aa316c6028c5d183613ac288850b093a41c2016c64d016e0e5c01680b700a61934033802f181231943ba8f27030a1654011802501c603c40308c750842107c639844508b6108c0e782af071e19dc03c81bf02d602ba030c02d005e1dd4604864d016e06140788bd9028a038c00e802300ce1654811807b00c2311c79088e9010e06fc0298063015d021e2278c7280c7014c34c869d0e2e1c5434086ad1769018603d802d005e1dd4604864d016e06140788bd9028a3d340c380670b2a408c6328fe10d061c6434780610362307c63b8f69177e109c041406180ce00bc632802d0eea302432680b7030a03c45ec81450b2a3f8434087170d320b5c03d805320b900be033802f00c23c84474806303822f9c05b80530c9a021c14d81850b2a009407180f10842107c22284230daa)) (q (ReplayFast.packedGroup 6 0x102a33cc2e3156d11462288faa807706c401d467583623d92325c4491ea1191e30a864a80d3014c034406580a60192035c05300d505ce03b81728483015c120408580ea021214fc079053d05e603b817887eb01641fa43f380b20fca040c07501010fc602c83f087f301641fc43f780b20fda122c0570489092602b82488487015c121424780ae091a098c055026104ae02a812a825b0154096412f80aa04ba094c0550251020e03a80828183185406046458e2a1c32300c7171e7d16f637087088b2b1b84381455b8dc21bfa2a9c7070e251546383870e8a9f1c44382454d8e221c022a5c7110d85005638c801489d31c64371449b8e321b1200ac6750029126602b8f9e892f03a402a8f6a892b035401f8f488927016c78744658c5e3c0222cc4f71de5105630a8ecc8827185c2a6425380be094a12cc05f04b1095602f825484af017c12b44118c32125209cc05d027104fe02e813e828301740a0413d80ba04f209dc05d0275103e30b854a875b185c2a9438f8c2e153a1c6c6170aa10e2e30c849a8703186424b437b8c32124a1bbc61909310c9630d832486cb185432343238c9a0dea190c64d06ed01ce2048072863318bc77c43158c360c82176c05f1d5900b60168ba6854700b45d1429d805a2e7214dc02d173509b60168b9483df00b45c841e5805a2e3a0ecc02d173d05be0168ba882d707140a2c05d1e89050e338866081db01740e28138818313743188644816f0e846f240af865a3cf2039c01f0c9a01cc1ca40878a02269a039d011003d00de38b86b4803f00dc00f8faf18e9007e00f81670c0e3c9c19e80370c9a01ec05781c31ed23d340c281870332008c00e80730eea31945df8bd900aa031401a80b71e42315415a8081010e1a4412c8c730e2a15543758faa816f007c05781c31ed201cc5df8f4d03322f6401a81670eea015401b8c650c9a0614011818700f6311c196826114fe0b5c0628f2b056a1a52039c01f1e4e00dc05781c31ed2181c19e80b700e605aa05bc39d17dd02be01b8abd006e0e747e140738ca6194421f403b81ca050c0944037803e3c9c0b3802d0c0e00dc790807304b60c64142833d173e2e445cd803b05be0cac0e18f6901be0302039c03700be007c79386070c9a01cc0e1818500461052039c03700be007c01680b7173e03740578072816f00dc790805f003e3c9c0b386070ca20cf480387411e2e094c168803b00323fca01dc0371e42007c0168ba3173600ec2cb8baa80cf00941f6403b805a2e540d9807b1e42017c793864d05da15542e786930176008c0c24037803e3c9c0b3802d0c02181c3268341006e070c7b48f4d030a066401180ed00ce00ec05b8775173e311c5df8bd918aa0a1c80f83231866400c1968144816f19340e18185004603b406f8f691e4e02dc0604145863a25a2076c64d055d00ee00f803703863da40b38f270c0e0d04329865100761dd463a8c47177e0cb463b843f084e31e41348910807719340e18185002e007406f8f691e4e01cc01d40c18c9a0614071801d1e4e194c32880bd087e11140e0814518b62fdc6458bc5190601e40ec403b805a194c3288b9917462e44197843f028900de00f8f270182059c01680370eea2e7c63a8c47183e06c403d803b04b60a1c6198c79065a07c407682930476079417d80c300c2116433b90250ab63cba076c07b188e019c62a8f2b0d9a1c1c3508c7701da31fa01dc02d03de2e7a01bc01f1e4e181c1a0803720aa194c328843f02de0a8a01bc01f006e09b4143825b007509b600f803703df02bc0b8c0dd1e9102be02086530c9a3d1a01dc01f1e4e181c1a08067054618341018c3f00b63c9c06081670e82194c328807b081e10441368fb5037a0cac0a2843f0872408401f817103ea3cac36687070cf602bc1e6802901c600540a68bcf0076305a0b8c39f183102be35086b1015e04a40728bcf01a22f820b7cfb502d70cac0a240e780862b92060c05500ae2faa01bcf27005a2e645d18b9517220b8c0d9832f00f6015c016864d174a05ac22380af0d3a1c543648037049207bc0fa82af173500de0168ba90abe2e8200fc037205600dc607801f1e42404c60683ab089e302460282df005a2e4c7c2805f050a037460880e701822ffa073c0590366034405786990d3a1c5c38a86f70dd60fcc2aa85c70ba2102a01bc01f1e4200b430086070c9e194401b80e7173e31d462a816f18ca05c4141864718660b3419082b309d605d64b88355136905c6073801f006e00b45cf805f0c0e0c5419e802d173e036c02f8253003201ca0b7c02d173e036c790805f0ca205c2073c01f0c02181c327816f02ea0a7414d82830c8e3ebc300832106d213ac073429d82de00dc00f805f05360a7418aced51f0e3c3a14ec607067a30fc2758fae853705bc016839d173905d600f8f2102de0e746294171850a05d40b88f8305a105c61428eee82df00dc06f801f00be00b40b7829b174505be00f803701be017c0b7817105370a14060cf83050a037c790805f0c0e19440ba82d1060a030400c825304aa0cf481d81d5838a02f20bac28500be010c787417186d205c401686010c0e193c5d0817507560754140864706423b04073c64d01cd07560168ba1175201641b482df01be3c847c286010c1a19443268301204e0ac45cb854d03e6410436987150dd6) (ReplayFast.packedGroup 6 0x144c2334ca383e20b8c1204ca180823b1a649c1f90469323e3098ec9191b14dc0144c8b8992190a644c1fd05510f2e01e853f0795321618085a70611320e06f81e303d60c0418482a389e619bc1514c8180ba0cdc0ff8613077600a263fc1cd073112de16c80d30bb212da262c4c1098a131c5884c7d861617f263dc72700ba12f42588722987f158c61f4c7788da11fa63ac3270e2d31ce03a807b1a4506260c781891a1131c6254812a98df0b5c11f4c6b881e18441bb45bd8a1616f43594c6980ba319e3088609097131962db83871781318e0fa86828547169c330407380e60a8a630cccf0852328262fc6ed1f7e3b6c7e2800902553176297841298b7186c75d457585c63fe22b8c5750c1215c262ccf2902512ade2d68ab6979706dc5e5448388d6120a387c013000a1c3a62bc5a3081d31563188c5380ba11c425a4c5182a632aa627c14d1945313665581471949056e0af815b02a23542625c2491e8204c2623c05f00ba18cc19f4c4580be017419f4c4380be126e2978572842307c437486ef09363cd42a88211048a0d1c2c74bcd8d0e1bb45e683f0815f054405746738ce6090a620c379055d30fe17282428d1f1a3c37d47cf8fc20d543e74c3b816a173a61bc3b3083105e62758178986706dc0748130986311dc616c3bb0c2517a62f486570bd924361ad8353121930ae1af883e852b0a543894c2783c2305a612cc25184e1f6408288c6984f0404083885e984b208c454810313e5308e41d857b107130863108642983f11c460ec6390c25306e2718f02983314a42a04c1789e6147a60ac61f0c8511f62fb847d0a89304e32f81a7034a011c04d4c118a5e103a607c639095d30362d9852b0b35302e2d68095059d30261e883e30051019e00b80668097012c04f4c0782062faa316c62d0a5617f2602c31307120db2601cc0319ee10946794c03884e10a46d44bff89ca3bb226dc4db15c52ff61c4889897f303f42424bf789f210fa5fac5b10cd12fce31a84b497e313bc2698a8497df14a42a14bed8b0e150a5f5c46b098212025f4c529053210342d04711889e1c425f2c2990b392f8e5f28be31aba06346884be597ca370a5f3c46d09012f966aa818f19fd2f8e0c4818b19c12f860c68d1897bf07f412a4bdd9e7604a25ecc1f7050209525ebc5bb17810db614c836c97ab08043094bd38c2608041be4bcf8ac60fda5e5c0e9174d2f266fc818b1bb52f1e17181c11f892f16212842b1a752f063138668977f037c5dec1c701792eee16082a783f20a9a5dcc02517463ac408d4bb581b6010c7a4474189e6134c2388740976714a42a247038e060fc25d8c0d719d11c36224870d07ed2eae213808282e706dc0748172975303940748cd4974f01548354ba580a200a20f9c1f3056e40fa5d1c535174318dc3094b9f816a172a5cec08d059d2e6e1c685a90b56027a14fc2d503e60acc14f4b9988ae15641f94b97839203d40a04ab98b3a24861bf82930641226614c85b51c911f0e1958d8e8f63149c2a1479f88d612f4240477d8b12190a39cc4ef06f51cb631981238cd60d9208ec123002e0472270c5b50cd1064e39687c3032619b45cb87b083271df439c807700ea064c0e884e1172e1ec444c85228f130f641c5477d972e1ec427984e10f3e01dc03d80750e321e244908f0306f62ae43be4b9789fe1e7a5cac37b108f184420744e18f3e1cb43e1807700f613fc3d884e1108d2e4e1bd8b918c163bb25c7c66b0cc12b962d185ee95c718c47764abd8cda3bb2396c35f0e592ae61df8430956f02542214aa984560c92553c63909712a8e31c833c87030f7c238838095430f7c1c54a9f8cde198254ac66f0a452a16238841094ff137c1bd4a4587ca0e32520c22b062928fe25d851a8b3f16d42cf437187060dc251bc3df1dcd248603b807b08d22482519c07700f61c624edc3db08851be627486f892d3044c1bb49258a6614c4014492189da1e7a0f0c1e103be02f2488c2f305750656083819491d3089418a48d18b0a190a458c4df0a35226603b807b09de1e7c423c7190f111e7618683728f2b01ec03a87948f2f01ec03c87728f2b117c217477583ae064a3b9c5290b411d0608a84108e3311b4276471786ea3f2a38ac0570dde3efc79a8fc50016090a389c41d08420ecc0f6471187561c3e1f9870d8d0a01a2384c0550952114476e8130810300d402a80c3010200ec794868c8103063c04047078066032c13e80688e0b0314214803902ed1c0e34283848e0335242b18d4081db03d407645c38ba615642e14521865604a228ec5210cb2147237fc6131dae00a429882388def031c01c842b01091bd632085908de7136428d46f1a0ae0fc2375c03100d51b2636482448dc701740e680bc83ab01740ea46e186fa0e5a36ccefd046d1b5618a81228da713542388f028da30ea41f846cd84861b2e00983f2866b0cd430946c99f720fda363c32d092d1b16186836c8d8710ac04146bf8abe351a35bc51303b91ad676b82348d6312a409846af8216084c01446ada0620202353ced704711a962af86a187520fca0a2c1cd02891a7e1ed840e8d3b008c77e82388d373ca424b469980ca3cec24b46958cd63b12349c13b0c720cea348cfb907e51a3e7f5806882ef01d40bb468380ae3cba33fc07b1ed919ce02c86728cf706c47bb440b8896))) (q (q (ReplayFast.packedGroup 6 0x389e309862f1c4b173c2f24b9b9736379a6fcc66b0bdd379e21083b31bcd2e3e30a8b8e9bcf110c32c85ee9a0b27c427e89ec97371084012817f0386059c00d83b307760ee43268293081201f41628437173637446ea8d050c8e19ac3bdc7731bce1dec5844de7832a1d426edc7191baf0d545ae4dd58cde147a682c6470caa19ac3098d0511961dd45864d058bd2173c31a81951a0a235a6e8c2930c8e19bc6b6cd491abb1dcc6aaca0b09fe28526a4ca0f09fe28626a3c77314291d363a68a2e95370e0c54d4d3b83f20e32698c35515691b161c186c489cb139428d4d2d8d8a22e2695c1f9082534a651688d11441349e1aa8d258ee6167c5c34d1f8b0a305268ec34314dd1e06049878095030d0c5404d15979a34361aa8501167d34161aa8cc499fb0d344594cc58a022d224e9c34d13a533061ed8400997f0d545914a5f8686297a64dc5b7178131ce1aa87b898ab0fa42214c1f8ee6167c5b74bdb86aa2dea5e7c773179b0d545b84bc78ee62dba55bc3dd00511f5e08281070fad29fe25d8ef694670d5458b4a2386aa2c82488c7730b3e288a486c773126a0d5c58b48e18ee6167c58a4815820e121a3e4cd5b073a35723e2ca2f0f7b0d344ea47bb898621623d6c1d703211e061ee84428eff28543b98a188ef71dd4463475793e61dcc4fb475390560d3440a475186aa23823a7c35511d50dce2d085f90a520dcc4ee474d86ba24223a3ca310b3e28ba357c2230d5d1a76077869c8e7f03345e640af84ce02ba39ec057178d1c36066870c8e1306fc38445c388ae170a0bcc1bb02f11c061af890c8d87186460f46bf88ae2f3a347c0c70d8514860de85208d0f19bc2f746478b4a17ba205c0d10815114602c84508bdb13bc53f454b8506355226dc4f9156d0ebe0e2813a84bf0734832425d8af21ec201dc0550075060e3368646830319340c18025030202ec21081cb003d02de26b8c54814f19b426d409d8b4e169404e80b50f7502762d2841c81131dec3ab87470846097404487530b561dfa044c08900ee01d403d80b71a0a01e469385a7191231cc04e82ab06ea34ec05386671a91029e03d80750b8a351c0c9855f1a81027604480b7014e01d4044807900f602dc69385a71912168c03b8d050eae0aa415581f906ea347c04e82ff04be1ef2053c07500f6350403a807900f6349c2d38c890eae029c7708d1e814f31cc2d185a700f601d40538c9f00b60ebc380857103250ebe2d3807700ea01ec68280791a4e17841558375017a070c3de40a78e9e028405480a700f601d435f8672816f1d5c3bd825d0e8e108c3a880b70ea505561d98376816f168c3ab877b0ea202243a384230cbe195c050800d000201d403c80b702aa0ebc2f6845b1a5a34943438d1d0a96326c03486811ea62e64695468780ea01e4694807719fa0c7466e81991a1a147c288874d041a1eb22f6c75717b61d1a0aac2a9004e107a05bc0b70eae02243bd87510b460ebc03a80790e8e108c69485ed0036106c0aa8c9b0086010468e831d19b917b6044807500f234a43ab877b0ea2168c1d7807719fa1d1c2118657083a116c0aa8c9b0a96347418e8cdd01e204622a5c233050e17b20aac0a10002055403443af80ea01e412d874f046634720aac0a1015201d403c868b0ab6119c205850d1dbe343205bc7570ef61d4412e8c890e8e108c15480270836116c03d80790ae21e540c9409d8e9e1cfa044c7570ef609743a38423075e1e043a9809d0cbe195c06b851f01aa036412e87810e8e108c03d80790b46055404480b71c96379c28887970f5902de64482a9055607e405b442f8bee13b20aac0a1000201ec03c809f003201241548e251982392c6f3874f0d1e102a04ec25d0f021d1c21187530e8e168c211809b008e012401f809d030e028400080a500ee01ec03a80790e7a375c7128cc11ada066c3a78de702aa0194343854b03ba144421743af8eae1dec3a384230f8a02d406a83af08351f163a384230ea21eee7e6809b007e10023a7c20b040e1d3a3a8c78104bb01d403c87c50ea2168c5f687ba816f168c03b807b00ea02dc6398d051a3e34c41ba825d0f7a1cfc12fc0db051502de2d18747084601dc03d80d5013e097c1ba80b68f7b01ec03a8d3b1a620e8468a473d8846026c00c82a884bf37546e8825f05161cfa05bc07b00ea01e40cd80b704be0a2c39e82bd0e7f1cfc106873c84bf097c65f82631c4d097e12e825f198902de71e80b71c6d1e5629585a08ea71d4c2d7807b00ea01e415e84310b4208141df8525071d1e062d585a70eff1e5c3de47518f8a169c3a8477b8eae1dec3a3865f0cae1e543da851b0ef61394398c7c906b21cc23bdc07b00f2167a3a3c07500f21dec2d585a30b521e0448887468ef71dfc03a80790ef616b42d2874f12221ef23bfcddb146616b43cb877e9bb701d403c8bed841a0af2519c7970ea11d760828bea8eb3082c5f647578eba1d5c3b08a330eb2370e26f865f0cae146a3abcddb0ed21e543ab85a91b85379626a837a9bb7168c6e1c7650f2e1d8a5c9c4e31725363e0118017046d1c3e38782449aab010c8254d5185023c62653c3a907e919ce3878672902f0d7c1aa881697c30f0c5d9418983122f846e5414782b632c40a38ca69a4713bc2084d118c6e3426297856c99e70df41608ee2999f2c741e18aec994b) (ReplayFast.packedGroup 6 0xdcc1ed84da916713e432686170cc2025433784db07aa1d1c05cc0b908411d5e207874f877610823a3c4f907aa0fa42108029016a02ec0be81eb034d0dce14984090eae1024149837308da025427c86c58e32059c0d480fd090a0efc26d466586be209a1b9ca0f0ee6282a186c747052610241b9874f061a199465f87730b3e2c5446f8a5f156519961498409197e0ffe3b9859f16b50e261aa8b06861b1d1c1b986a912460a4c36283ff119611b465f88b9061a237469683891166142433288cd0bfa18e429285270aee238a1ffc29307fd1e7631884ae87ff1e74548846d020e120424284ff09760efc556850915320ffc2588ed50a391b163a3837305261b14552474f8526102465f874f0ee6253446d8a8f0f3a231a46dccbf0e9e10241498773129a1aa44918d250f2a15c446d4d2588120a4c3b98a5f1a4a34c24a6cd251bad1d3e65f8293129a1d3c54888cb0f3b05b43ce474f997e2534692874f0812297c8164d258cd61aa42f2494d92462a944698b0516b2041c186831f040a082c4a682fb051110be21785a086e71d1c1b98cbf915a0aba4efc42113bb0eec1d9840e915b08046954373852610241b98756915318dc19d4373915a1dcc1b989dd141605b445448ad93be283c4568a5f82da1c62511c45b0bc91d36157802708411d1e3a68a5f052610243a38a23197e0d542cf8b2094471d1c3a68a5f144624261aa8908984315fc610490991a20a9414984091212167c6928b669a4f18d42b64d259a4a289c5c44d258c4e16dc38c8167188234261bf866893ab184430484ae921310245c6879517160d0c6888a828e8f1024149874d14be288c3a389090b3e2752513c3db182127561ae8eaf07b60eb2484c40905261d1c4688a2d13aa18241ae89090442104a4eac2a513aa0dfc6928d09144d34962db8f1093ab0d344ea8c41067a072407a817e983f0d344eb4a2394be1d3414984091446244669389109447233c60f8a2306aa13c45b388eb08da041c240848509760efc2848b490962110c28e81c5011a078a60fc757145e187c69484cd104d238626c84ae91a3116c2e548cf9ac223444708c1f1a4a13fc3b988ce9a4b041c69285a1099217dc24048d19c9223445bd8b6d16f2161460a8ead899a221a468ced71d5a23ac46888dc9d5b041c71e84c917ce347c5ac4e3d89fe2d9a6b0cd611c79343668689ee9ac335842cf8a1a9c9713fc5094e3d945e28845168a1913ee234630f84c911a1297e3a68e3d017202d405d841708b6392c52f81969adb0efc2424a5f87b63ab23bfc16706f107a62978e26832f19b40f48659054a0a4c2048a5f088601f404980291ada1dfc724819711ae2d440ca816706f214241cc890d1669065e27f88d3020e075c0cb4a5f8cda102421a8d6d0efe297c724cb0d1ab313fc5824a5f877e3b7c52f88d71d822d4252fc4ff11a6041c1ee8d590ae2389c12786110f3e392452f4edf877e3b7c5b98b6d16f23b9e29385790a813b7e76b84ff11a62d645af81d70b6e15e470f4d598612356276bc4ff16c9392e71e80b50c2a1d3432684090cc213c42198e4b1d5b3ab4766c22107593b06083846d0909392e1498df88eff392c3bf4ead88020eb40218cfc9c9713fc5074d0d89fe27c20bbc05902ed2c7e6868b1e9c7b1d346408e3c9c9318c426e84ae9903196421083b3088602342e5842107760ee41d9802500360b141618e27004202f430a864d19fa0a241768c810c660e4419e4e3d88420ecc1dd874d0c2a193414984090cc213c42078df89c4f18bc2b64df9818237e46b6cd6d183d37e66fc83650c660d4c1a1883c9bf31dfc2808a029adb1dcc2cf8d5f89fe2d6a6acc23705a5345630a864d0c260de431983989a1b16dc58c4b1b8b6a16ec58d4af389fe1404579474d8e9a116c40a86590bc92f367698612977b11e4309481588b6105c05d80b9102a2ade33785e4902b17a416184430c9a2e3c1498409156e2ef468a83db077e1dcc5198bcd102a0de41cc890d1a1920560b380f5102a12ec25e84c909622cfa40ac8150e32233a68ac2fb0c9a2e3c6ae4bbd8586110c14983db1ad92ade1618443054a2ada599c50916652466077833e921b11e409a8aa68ea30d545b3474d85261024210802107760ecc486875105820bec5e1838d177a196432e8d150e9a357c1c889191ab91d3614984090e99351e1a18a5292331dcc1a183511231345621083b9077619347134cfd9e9210025dec42107660b0c221475188420ecc1dd840f0ea20b146f34b9b868629523a8c421121a0084169808d177a1024210802107720eec012801b024224343268df905a610dc04680bd1ab606b414984231abe0e443718d4717361dcc5e68a330ba234543a882ed0ad617a25cdcbdb144617442118b9b1ab233f44754d599ab2140417684ff0c6a2caa6a3c2931a92351c1498d618ee613fc5054d5f854a31026adcdd5177b2ef41bc47518ea2356608381d71abe356c6ac8d610896016416b8a9781a62a5a68ac4b91a2935761a8835512c92e6e30986550c8d1d363a68773144a0d74482490d88420ecc1dd864d052610240b38b9b05860b0417d8713071a38dc3d6cd5d071a0a4c71e890d1c7a0a4c3b987ad12a60d5c5b847ad8f5a1d4271eca230e9e2f6c3d6c1070f5935762048d5d13ee1c645074e3788420eec1dc86150cd6)) (q (ReplayFast.packedGroup 6 0xdfc38c87751411287e4b884ff12e528060c38409083a107c05d80250ee60a4c20b48e18812238450089dd0842116c51188df0cde285e40a8a0d09fe285a500c187141611b427f8a1509e219bc28d84bb184a1202470c409083e0ee44ee8a0b09fe20542848a15143e280431a88e08d5b16c42f4420f8aa21bba0f9c3c31e661dcc2e08be1086210b410781f3018e1ab26adc65f0cae1392685c6370b4a169c2b685710776093c20d80b5060217a2683cef10b9d34163228fc49a03076c28a4cff8c6e0cfa67dc73b14b932fe1ed84431ffa3302024c61707b6110c20783ad0c22182402486fe99030bfc2f44c2d81b217a25cec2930ee52d5e3968b8495db0bfc05e4aa599120cea3bac1d70eea0ad41d24a91868629d24efc4bb07f90a8618582a093b716c446649cb87861dcc21882b717c125d61dc8c2c922320544e24909902a2bb246fcc5d0ae217a46888d5091b318dc2b648cf8c660d92459c6410901205629585bb0b351f5e33585e48f7b2fd42f247b58cd6288a3d1c07f05791e564ba8a2113d21e361e1807f08611b1636289fa8f0f0d0c5394783849e15ca3bdc39906411da679985b10bc91d962dd8f328ec70d543de47619812103c1d683bb045a00a22f5c45b0bd51d365b584bd16751cee23584808e6f11ac398c3c308fd1b962648c14886f19345d1443387fa0114202419388b6173a050c193086e10cc05080bb0ead028604684370cb2008405085e4886f064c21b80bb13bd028622d80a08d8b0d0c52c46a9868629aa21bc08d06fa064c0bf80250842116c4ed84350bd23f541d64193811a064c21b82cf05a20bec6c78321082e02ec0e584211dca1b1220bc17f06f9064e04681931baa105c1be8bc703c510be1aa8b54882f070c0e3832287ff16c479943c987220c820c9c193011a0a5619081cb06f9064e046819306f9065630f86271701064e3268b8f011a059c5ab817f06420e644868193032a0a541b9cb010587142457a429586aa13fc58341959a0a27ba0c9c0250842116c011808d03260a542f482fb046e0b4403e8355032a236214ac08d004a108422d8193004617a417d823705a201f43ba835506a222820c9c193032f282428489fe8327008c2f482fb046e0b4403e877509fe229a05cc1cb02fd02865e18b9d017902360468aa5011a02841ff8cbf054a22ca050c08d154a02841ff808c8143023404a80b900ee01d405086a90e9a3e6c1cb818519fe199c68540a1811a02e414983731396237c3d1408d811a32fc05c819300ee01d4149840901421dcc3c381950e6d064e03b80750eca1cec0ca878c81431dcc3b1408d811a02e403b8293081202a4050842f0f05028605084f10c9a185c330866f08120a4c05c8a91015224242cf8768815301dc3d187190f19023605084f10c9a2a4405c8293081202a40c980a1004213c440a8d5b011a1c4a054c0a109e2193454880b905261024054819392221cc43b240a9814200842788dd5102a070c14a40a1814202e420487b505261e5451381928143028446780a9016a320420b40a9832e02863bd80b90ba20b0c050800d000202a403b8075084610dc2198d071a02118c37d86e5079204740f38cd519f614443eb87608ef72f1c3bd8197919e065c20bc293081237e20cbc8d10042320405d8417032d233e1498409119d1dee16186590ef600943d6ca2308411dee161843716ae0084152864d017201dc0bf802901761dec16082fb1c6e0eec219829308121eb23bdc0bb1bcd0b0e32680b900ee01d41498409102a2e3c21083b308860b0c6e8877b0f6b1ed427f87a2978f02cc5e34ec18c9a1982757c1d703a6220a724c6350aed34ae69584f50042024c15280951bae34c426d4dd79d620dec20883b31ac304340144d3187661244014817d035134ae1528d2b09be00840498eb109ea0dec28e83b3084202d405d81e29a5734ac27a86190c9a198433882a50042024c7588c1a9a570a9401080931d6234aa0aac029023205521f3c3531121024e27a83e70126110a696c0bb0731237646e8b669a5713d41ec84430586024c47e8025084234a622d85e89a4b0d7c43e4bc782fe02d45adc02508412c9e2808b2696af005c00d8b1582fe02ec210496989ea0f9c4b44aad87b2136a47ec4f507b223f23ccc5010f3123f608c8376861b0f9c22140b9861a13e404a80b911f92a9604a84f911fb1d347cd81850352047c00c82ae8e9b02ec3a6475186ba23f23a3c5bb16ad1b1600d823681730c341b9875106aa02e21ffc74701731b141b9829308120ffc05c859f06a622721ffc6c50c9a13e4149840907fe167c5528a9109fe2f1a552c773170d297e2fd84ec8d8b1b143a3c35506e502e627c864d054a02540108a910e8d008601080b88d8b0dcc32684f914be1b145908a9109fe2c3254cc35311352a4630a866d0cc11b16236809509f210243624a8f88ee00a252fc35310f90c76243847f063a11f23a8c30d06e60a9414988b30ea2272e4e5835511721934204877309f22e3c27f8ab716e1272e15288b305260d5427c864d171e10244a6c77316b91d4618683730ea2237e45c8ab711bd238e0b3871891bf0d5427c864d171e237627f8b7a8ea313e43268b8f0ea20dca46dce4b14391d1e3a384da919b18ac1c38668919727ec1a689ca918f093c2b848b988b610841d984da86e7) (q (ReplayFast.packedGroup 6 0xddc1e489d28eaf169427a802101263ac41f28377079210c43ab43c9879203c41be4a0d8112282c470430d89ea0c32505c4f50b4a0084471817d12023ac4186c0910619240627a896900520ecc221819d06ed238e154837c91c302241aa89cf0812232c6aa8f330ee616c4149890111c611cc4708d2d0841238e04488e313ef0ecc2188420920310240448355139e232c6aa877305263ccc4808475079124062d8890093e70ddc0cc86610b4e0aa418849dd8a6e3b6205cc47511c202e41be49cf89ea169430c866f1d8126ae1288576930f34c46eb490187b2238e27a85a508860ddc0238c2d012d23862398475162a0c8a46bc5a70ec1234e2848b30886b16941d9843508420b3c16880bb05f6363c20b48cb89ea16941f289dd0886108405a80bb0142025c00b8416811b0c7c0468544917314cc10a84128faf168c60842198a660864209478d868626221ffc3bf1765027631a8612811b0efc07e837681130ffc2d28089011a27dc3c687b508420ee41dd809c8f1b0224046878d16411eb62d189dc8f1b0234044835513ed0ffe044808d083e0eec1dc89f706aa2c8404ec31b17350236046809d0b4a23841ff809d011a02242d287b508420ee41dd831b08121d942d88f331a8d1d962d287d687ff022404e85a5011a27cc20487b508420eec3b283ff1c4d1d9604489f313ea10243b2409d883a023405d841f07720eec18d8399004e02743a8c2a90641027622d866b01390c6e30a864d0c66184a050c31b05510236044808d01421d44204877506aa205458e47758b4614bc46f840f08b60f5421047518b46277420f40a181421d4433780890f1a1dd4204841d0176116c3b98f33052616ec58e85e51a161dea3c6c35501191dd62d2876988121da23a8c089011a0d54372cb0709fe2c42218c0bb0ef50c6617d82d281430224519808d886219bc044808d014227ca046c08913f610c433783190b4a13c46ea86e5011a22e2372c5a514450c660448409083a107c22d83bb0eca0c644fa443181123432046c0890b4e023417d875086332364465430f998a2dea11cc46d03e711ac597411f83a20e92050c5a30f59022e27c808a813b169c2f2408981420c646ad80a10b4a107432f85a7083e009c154801b004a02ec04e84090112105c3728fd2811310c4050865f0b4e02742d185a5083a107c01382a9003608e41d983a7004a02ec04484090eea0d8c20b8187023e06a40b381f313960c3c0828719109907ce38c81f313211dd621880a10cbe169c04e85a30b4a107420f80270552006c01280bb0812105c08f81a902ce376a218c4090142169c2d2841d083e009c154865f013a168c05d801b004a105c21886e5823e238c0d443198142169420f841d0b4e009c154801b004a02ec05a809d0cbe0c620f9c9cb03e50c6620b81eb023e06aa054c4370ef5028605086e50c9a0c62050c0a10dca19ac30a80a90eea235c27f88d28eeb06443ba46e581420c7429eca99145d0c761aa8664863714cc69d41219366283c5ac8b6716a2083430f84c902421b9418d831d08fa14f42fe46e596ce1b945a840a18f1a0282470c9dd0f6a10823c6c66b0bca116c68341918c9a3aea050c0a1032219bc3c684f11baa22e422d8ab69173008421087130036035c61380968f1b1e340c840a1832219bc3c680a1117217923c6c66f0eeb288c20e419183222774210845b11be10243c68774916720545bb4795902a2d8a3c6c40906aa285a368c16705260df227dc24f1151064620484fb03220d543688de6832310241aa8de71e6606442d885bb16c60d0c2b8824f14d513ee27d84ff142a1b4629485a10526238227dca0b1412284c2648c151e6615ec2c4834d0b62283448088c7139d10c650589e5139625c2188c6e106f10236050808d181506461a88950815310c405489dd083e10840c38a230cb232fa090c5eb041a0c7c2fc85fb1166150a054c1870322102405484310c9a13ec3c687b50842009c012801b047204843da842107660ee41d3863d020e0c643ca8987061f08346b58d691ace112c02c83c7063e17ec188830f0902005424f86e90da1261e4d989b909fa0d0c4d5898709ba303a18cc7b5063210723cacb5715211e36083840906aa271c5c28b670f1a11b471e8aef16f6120433784f1147d17ae4d984ff137113ee2048a0f0f2a13fc50c85090cde13c43798a028863061c01080a1083e009c0128761030e028420f8025083a02ec0c8817f07760ee432684090862287c27d866f0bd60bec68a8d5c89f713ec5c788dc943f10240c8818701420d54218ca0f13d2288423683c3090a1c640c684308f5b27743d6419188122f3c0c889dd0842116c3da8a2311be19bc3bac8150e9b2ddc27f8b6283232f3c50f8775020e193420481910cde13c428d84bb06321da45f38b5c863313c45c74191820e10240c887690812379c40a85e50b62166c2fb848109762b8c18c874c8323041c3358de70ee60a4c1be81670e3206440eb8b549bcf2dc46e8c4ff16b930961068bee979f0d543ba43c986fa0f240bf4a1f883a107c0138025143e0aa405d8187082d287e20f8025004e107422d80bb0eea061c010841705260d542f284090cde19ac3b0877316ba13fc5e74a0189e2146a470c8e306f91dd60c3840911c2280405087731e6616c42f2866f143e0a4c1be832102ce) (ReplayFast.packedGroup 6 0xbf62db857f0bb50a9627b864d0b462e3c21781e9054a13dc17e864d0b462e3c1c6840d06aa2b821c6c64d0b462e3c1aa88b3068f0f7c3eb42a58c9a13dc2d18b8f062e31cc15242fd8c9a13dc2d18b8f17b50a962d184f70c2e19341f284410122103c1d686110c123b8c0be86fe83d30c5c0f4408d811a07a405082a5068e13fc050898705fa2c0a1a3c0a1011a07a415284ff068d0e262d48a26868f07a41c4431f8c2e16a40c842a5961e0a940a182fd130e2c2a17ec40910290a962da8b0108122b1c2cd838d0bee0dfc3bf8eb68287185c32685a909f2050a0f4c901011a102418f8761054a107422d81e905f90c7e050808d1202242427b840909fe0d1c2da82a50b36107c29285f907720ecc1bb80fd063e08141c7434794d20d1c5b44909881224243b088f706fe23440f488150a020e345a142a58b520f94152490989ee185c32684090ce219842d4841f07720eec21b830d05fb205427f82fc920302340508409120213dc4848761129a17aa4c3c8d103d117ae2f5838c929b102447b891186fe0e32484c3430c2e193420486710cc216a420f83b906aa22cc21b8a7292032d4c40a8b750a5e24041a18a7092030c3447ec509166d23de31983c891af16d431486688f8b0d0c1a988368bd70e1c531850914b90e362da859b0be219a2090c37f023d0236050808d071a235c6ac8ed70bd613fc09084ff05e61f140ed887c91af02841c68b6d06aa2dec4dc820d16f22d442848b3509ba097420a8b72871b0e341d983db083d1f161d2837f070e13fc1908a67191218cc19d47b588863ff420047ad8b6e1e5617985de871b02341c683551c7a13fc2808b2b09ba0ff21c6c409161a2d442368509166a1c640b3838d06aa2dec31884af097612040828886871b18441dc8ee3083e16a41c646d18c9a323a046c3550f2a107c1dc808d16a21b445bd479586aa1e543d684ff18362d9a3d6c4710f3b13fc3ba479586aa2d445bd86d116a211c427e47878766107a046c4ff16ce02343bac50116551d86238808c8da3023427ec50916690a9642382a5081d0c4610a8eb0854b13d41f283770b52008429983bb11c6108407880bb120205fa0aacc8906710286044861900420284277866f139e10d46ea841d083e02ec013802500360ee41d9815505520ddc0cc83108143012415280a1083e0ecc04484fd145e138c1fe44fd854a0124050841f14320eec044863d141e13f4501830d0f8915de09c84b8854b0284024808906aa107420f83b9077615dc1d98e3d0f6a197c152457796f60c6c68e40a1809202240508a0f143213f43698a028143012404480a106aa237221ac5a71d81105e2d183ac861b193436142a589c60dea054c4ff164d0286010866b0c32169427a81910f6a1084013802500360ee40aa40498112012433584e31d89024e106820b11ed023626b879c8093022430c864d00420124277866f1baa273c20e841f0176009c012801b07720ecc4f981548093012420f83bb083a116c1528409011a284c50e8815145615b431a84fd140d02361528049083e0ecc1dc801b004a009c20e845b016a00840448409011a024c27b837711ae02a414980a10ee616842958b808153169c05d80a905f608dc168819d062102e61a98880815302ec16780a9033a1b82054c2cf033a0c8a049c049083a107c01280bb054a102420b829301261dcc4c3894c81270124046841f004a169c01380210ec1023602482a50112024c20f83b9004e1eb420e82a9017602d4204808d1bcd028620085e90ae20a147a4408d89ee006c04d861903d6069c0b380a90a522424488820d011a17ec1a98eb71101024e024841f004e107415480250aed012615288db0112024c556809301121694152802108120284239842101760c34758804901720e645ce832088630e1c53540b988e6108422d8469081223f405c86d10ee50f2655283208093022423a82a500921dd46f3404981120a9427a85a5004219342048049079102e6276879481431e1c27a86190c9a102450580a101720f242948773052624441be820d02ce023452f8794879320545c040b98c6e14dc30940a189ea16941f280a106ee110c0ce837c8127022427a85a5054a024c2188d2b017210d41bb83c90f0f1aa427f8786886310243b98293017210243b98293086227dc27a85a506ee110c0238f1d012e2f1c465c39906f110c6204877305263ccc2d88431077e2ecc106820b1222231c47c443189ea0f241bb4093811216944658d2b017213d421a83770792169404984310842009408c49ab8a1213fc59c443587ca10d2465c089054a232c6f3498789fe2dc2470c35f10990a961aa82a5083e0ee4013841d08b6022430c840911c220543ab84370bd215c417d825291c30d54152841f0772009c20e80bb0112186420482a9102a02a43abc35f104915de05d8416854b02243ab8023004e108405d8577054a2ab420b45778eae02241aa89cf0b4a23844c383d90812009c210845b017613d422189ab0c1618442bb8a16935710241bb819d173a0df24c3cd55004613d42d280210c9a01222bbc57711fa32243bd48fd8c22182c4d54757811213d42d28021141a024c3ab8095130e110a3abc0890042169450680931d6213d41aa8d2b0eae14ec21a8377079210c4210802511f91d5e2d284f50042024c7588757086a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3af23afc46d09921a7a316c1670c591a7e18b84808c5b3b8c18a459f8b6a1e5228ac5a9115a0c841be81cb02fa0c541a7c21b1d7a311c1a7438d822208bc192431781fa3bf2046c317011a167c3168515071a0e2427f869f0b6a1d7a2c7c5510b1d1d7e4668981130e291a34fc34314d11456316859f011a145434f474b8b6a233234fc4ff154a24445b082eb136114562d4869f0a2a05ec456877a8d3f02442d4801507b6103c6238a228c5b00543358ef1002a167c046872d09fe0d0c4888a648b3f023400a862d071a14bc3ce84ff14ce276c693438d802a18bc62180b7071a05f42cf462d8c5a1a7c27f8ad716ca2d7c4d9845f0f591a7e2d4809107b6103c5058799144518b633580c10f3917e61bc88cb0166071c60945938a021e42296c2f30bb90236296808d002a164c05b874b0b6a0e342fc842f0c590e3631988e3147e009c34f838c8e97033c5a98509166e28fc34fc6570181198e5a98adf16ea192620688148b27023406789b916f20bcc05b8b0d13ee2d44236837d05260ae415d820500fa104c1c7865f077e2fe40d4452d811a14562d483db0b3502360be8167002a02dc04685150a5a164c31986490f3624442cf8b4e8c9318cc2368eb70ef2244456d859f8efe14bc6088413181207dc2b945938b3e11b438c8eb70ec217e433185928a5b2c045638eb7085e11bc587831b15e914565a88509166a0f163188648863719ac060408d802a19342d484f901222e3c046852d063616d428a83c50c5b233453143c58b6a02440b38719081213e4466876f1306288c17983c48a2b16a4048864d09f22e3c296831b02ce145438c84090c5a18cc3a58a23081e0efc53f8c768c5b13e448882f3078a14bc3d78a228637059c5a9846d0e32142459b831b14e218ac46685938b2631f218dc7b714460c6c488847716ea274c1288a168a5b193427c85a9171e02440b38b5113721ecc5bc846d14460bcc2768409078b16a421f841300fa081415f408d811a0f1228ac0910f36288c2d4869e878b13e41e0c5a91e190bae179845f0b6a177a00ac01505d6284c185c35f103d0bae3af801509fe02dc07fc9f108da28644f38a1f085e059c50d80cf8b4628fa00ac75f06aa237456c8b55016e2c1c00a84cb110100564da8b670c2e19340678a6b002a11a42358b2f01fe14bc04e40ff96ce26d4067843114190056315830b0f561e9c29d847f090218b42fe83bf078a0f0407f8b630a5a1f5c00a8b690e16117c2da85df0bb60bc42c740cf8f561e9c29d864d12222d8c519846908fe0efc3eb8b6908be16d428a85df0bb606d428280cf05e20bac682858e91bb2ab446e8ab909fe22ce05b8ae113ae10340b388b3152226aa55ccb7b0996226a46ecaad18ee0efc46e84ff15c2103421788b30fae2df2556c0b70dc92a964888ad4953314bc1c74a9193ee18d42b98c8906f9297e31b857294bb168c62e49d795c2275c5aa8eb716f5035e0d281a901ae026a524c46d1d6d28fe4fb8ee3082528ce30b852f1741289e11383ac944714cc29889d291f70d341ae88fa942f18d42b9409189f216a40488c54941b2d9c5eb8b62941714cc2988c6913a527de29988e293af2d542368b1091b70d443fe4753929a1d4a3afc3db0ebd22b645682a8871b008c23d838c8ebf0c7c27c85a9016e19c4044c089087102de1ef80b68eb71d7c4e947518a5616cc2ce43b990560d2c4ec431186be20720a1c1151df902de05b84f709c62e4c1bd8657108d043628084ff13f902de27b82a5016e283408a875b11b60c44089810d02861d4450b83b88ea3185c326838f0c263b8c0bd89f31842162c3ab89f70c6e08541a7c3990ea1050e50680b7028604543ad834e821b1844086838f02ce3b8a3b3c35f10410c461888821098e27fa1a7c8db069e0c443b3434f832e3054725410d941a11a405b81150286287c725810d0623133c261881c821b02dc0a18a0d022a1d6c2348a1f1c961844305810d182a0e3c1888ee3188605ec505813b209a27dc67f858b069e275a50fca0913ce3adc50c4a0d89ee0e2c1bb847508e618443ad80b7071e283475e8a1780b61002506c8db0c1612ec60a8311188627cc2c589f7141708541138eb093ef0d7c3f249f386be20a2188c9f3062230843ab47679412279c50c842f14350c46485822712161d9c18849f38b16160c514414382861d6e05b84f70b46103c30885330a620ddc0868113022a00a43ad84ff0ebd274e01489cf82fa238a4a6c35506860d4c4204909971a0bcc4e347758b52103a3b0ca631d6e29221c6c6170c9a14cc30942a588e2379205bc3df12120d541528761016e253428084f70eea16d44e7838d1596261c4d349cf936a2b644c3c45f0f291dd65b3838d0ee9253627b8b69071a07a62808b2c816f07a42d484f708820244280840f07721ea405b87908ec313dc32687d70ec22d8c5b389118a5616ec55c8bd6921313fc15249018c6e093c297856e8eff195c1b247618b462e3a152c2a506aa2d5426b859f8686298a26bc63309c63bda1dcc4f70c2214cc2988d6106ed0a961ef83b906aa0a940f484d709ee167c2178ae1071a1bfe2848acc8bf32334524459f96fa0e3447e44d78b5213dc220859b033a135a2cdcee30759135e2d48c6a885f10342cf829312220c821dccb5106aa2dec1ef84f709fa0e3623884d706f5) (ReplayFast.packedGroup 6 0x1904612419183220d541e34191878e064418543b9929a0ee21e3c4ff004202e40c8c143010606441e346e58426088c01441918992187c32181910af616243af86e5062a3bf439286af0eb60d7c43d475b8c6e093c385c5350ae51b961af87f083231d7c1a681908cc73b8c0cc8efc878f0f1c041459186be216a27ec35f10090f1e1af84ff10b50ae61df80898b4a02220bdc37f0791020e00a80211bce008415c89bd02f628741068b7b0dca061c5aa84fd17de2f8427c891117660efc1e3808305260df40b38662863716942f242b9804205ec062c4ff017302e45094083841a0c6c5f68eab0572164406280831fb61c2a0bdc02102f62dec4de86e516aa13f427c8315040a3b8c5d98167077e198e38c84090eb62df42d28438813b11dc29a809c8b83161c37f417b82f6008471e80210c9a244427f861b0f5222045b1835b12a2140459783151dfa1abc282c477174505ee010817b09fe26d20bdc0210dca05ec27f8a6a82f7198c0c3817b06420a4c3b9831509fe01ec2838505040a1e9c46682bd05722ecc5f085c1018a00e47e8417b862a3b8c0bd83988dcb008437247ab86aa28523d2c0150f430d7c441479d8b0a1e6e1a78bee8f33161437f478d8f1a25e23caca81145d1e4e236869e8ef30f0c5f08779090d1e461be87698526164a3b0c19d08751bfe5f785dd0566164a331c34b113518b606985d705b63c92043c34d010d17e63b484388b3f0d544b644fd96f62d544de877f15c1116626684bf10d506461af883482bb16940c840b7860e036406f81a6810f0d7c4184021810e00540108b4d02ba29b405b8b090042021c00a814308b102de0438015004211b405b8459942a0d4c44140b78c6602da0aec021010e00541a588828043021c010815d14320d4c443415d8042021c443859f15ba2d440ae8b0d08b213f20aec46d078631dc0ae84848b3f050c01080870c9a13e42cf8b5116f226e44438b0d08da198c77e80fd02c612022f5c75b1e6500861e28020816f3bf405b8ef68587161c5f740cf8046273a010c021010e033c28489ff06a621aa067ca0906a621da010c0870bd6008427b87910c5a0b0a010c1430bd6021c30a80150bf2008431988f70722033c18a8efd02fa0814026813b17660cfc1df8169050610022fcc9af13261d844cf4021810e17ac3268021171e1e4416181670bf10b0e1618a490dfd1e465928b0110ee2b4c23584c10e6100863c5866300420d2c0b1815719f62942010c87710ba008442745eb8286193427c859f010e1e442f589830e9626ea3c8c4f90c2a193431988f7188e0e4406783151dfa05f4026819d02760cfc0fb80291d920d9432b84428bd7021c27c864d0b3e13e43c58315040a1d6c2f5478b91fa2d4a3b0c9a910121304060451589f2167a043c4ff010d0c6e10682ef0571021e0438761063614523bfc40d13951de607e820506491d8604385010c0a07a433588cf0696296a3a4c04d02d1021e1e28749010d14565b2851514220d4c43f45158f4a18c430a864d0a2a0c5477e89110d5e2d8461884771d9214d41de475b88120bcc15f807d17660efc21d41e989fe07a23a4c60503b6198c1a9810c8cc70bcc1d28921069e3aaa043c4ff010d181627f850110d1167e2d28b8e8b3b19345e988e28b3708243f245938a521672216c45b12ea10821c6c40d08590d3e1028314863f24d41ad885e85d7030451040cf8c9a238c1be8023019d03fe2f780e70801033e013847b17a903061e18c76816f03f425d8480811b11dc75e40218c5a292200ac08d0c7a005405b84f907b616a401080ff016f0304046863d002a02dc17585a3019e28fc3c287790f361ecc0b38a4885d7030404682eb16a226bc5a985b50c3e0bcc2ee88cd0cd224442c58a6306fe2d3c27d894885d7030405b808d0c7a00541758b0d08da3ab434f42eb818202dc1758ac7085e2c3a175c0c1016e023431e801505d611b434f84cd085e213a175c46d15be1a7c52486631d66059c54840c1811a18f400a80c109f20f6c2d48021018203fe18f808d0c7a19c2060c08d0c7a005405b80c101fe033c3c5875f0f4103fe27f8b0515ae2d94264845f1a0221f2060c08d0c7a005406080cf09fe1c92060c08d0c7a005427f80910b6a0e3430b864d018226443a4845f14460bf428089b10c0a269a060c98711c102461af887e811b02340608091143223a4443835b12a90246060808d01fe0f6c04885a9069e00543e3876081ff030405b808d09fe283c58287a115ae033c43e859f16c9030604680ff01822824474887706b62522060c0ff011a03041ed80910b520d3c00a87a90ec1030607f80c1002a2b644da87a905d6033c5b440c1811a164c4f2859b142219ac060850113f9166e2da845f0f2a25c22c9c59b0cd6033c06085928b3f117c2658d008b3723a428a859b08be24a41ad884c8b3716d4474859f11ea0bd42ef4515929e0d6c43f40ff811a13fc07f80910a2a00543dc87608a2b16a41ed840f0a6614c428a875a81ff13fc45980b7011a03fc2cd866b019e030428487928b3723a42cd842f12560d6c427459b92ae0d6c444402188720084067434f8b36103c1d6817d02f614c4505834f0219033e1c68a230b46033c62b841302fa41423bdc4770c25181631a86050c251c961af87248ec316a451f817d071a288c207841307aa)) (q (ReplayFast.packedGroup 6 0xdec62983bf191e15042bd85851451066668f817b94221424502416789e60f641c581670cae110c0d0851c82e702dc0488d1f183d059e279851a81af18f41af8752816f012430c8015016e1d8c27980d717e211c442c863902f6167206bc0490c32005405b866f02ba033c3b1809105d6077c09d83ff0f4a10340b98d2301ae059c3de4173802a1744286818706c606840cc8ee311c6374c6908d8d004e05cc20f86bd1c6a38cc2ad80c7084e3b2a1ffc0150ec602dc024866f106a005433782eb1df621a2175c0150cde13cc29140b78ec6012430c801510b202dc5f884710c7216740cec1990a3902de17585f90092067417580910ec60054279842f081a02dc1ff838a816f0244175819d085e10343b180150a3a005427980cf030e0d8c0d08199075e3b8c1be8dd31b1a38d46908c8900ee06dc0b980550896031c05b8e230d7631bc714419d80921d8c00a84f30f1222b400a84f3009221643b1887f033a22cc4658f0290ff033c1bc837d0722322409d887e9197123422148b389e6195c29148ad802a13cc0248859019e1d8c0ef813b0f1206641be8c8910ff0cfc3058f02885f28c4509842f13d521a60ef81991195216604883b905d7005433687631df60baa425c0150cda3bea175c015009219b4279876305d6148c0cc88359722348a3dec5f908d20d4c4408eb710ad05560aa83208f53189c5a247a5940e142450947938e0220aa3b1c04909be00522c8c0b30731103610689ad0a1226d2185c5c70b9610dc4ee42eb802a232c0ef8c1682f7066454a40d7802a13cc471801901ad02460a18048811311b42358b2c809301240448719061602441aa8a0f05d627a2048c0910092022438c830b002a19bc0ae85a50bfe0054337817b0ec50c2e3c98d2481830d544b54089809202442068591002a0c2c0608c77077e0d5404485090eaa278a044c01509e60222185c049012210342c88355061505ee0bd87798c3e1ef22c8c591002916861af88028b2319bc30d815d0ef21e4c470440d81220124206804909db0d54237c35f1035103600a85910cde186c0ae852909e61e9420685a105260df40b384ed08de0d7c77e8859033217023d2c35f10951d861a6897c8123012400a80910f4a17ac1aa8a110a121d8450247a59a3e01223c8c35512ed17ae1aa89f88123012404885ea8e971b9418a40919a3e1e4c04845eb8bd61c661af88628bd70ae468f89a285731dcc1af8864834b195c21c412194621d2c4ec4049834a012415e812105722d9c23687a48b83136454a42b9834a012415e8121057200522d7c5af0cc10ae626c82b90dfe31da15cc9b515b22f841068779142504860d28049057a00545648b21160e13cc26c842f10d101260d282bd002a13cc2f5804916ce11b463b83bf090203f426c819b1dc6048419280891211066e27981670e32102428e819b087501262f585c1002a1694337815d0c9a316c024879109e60ae463b4791936a284c106801509e6136454a8c3d03363b8a2e0c5eb0b82005405c876188da11fc1df875589b20ff237fc3bf07f91706067801509e6193430d85c10eaa26d44e485b50f22059c38c84090dfe18e43b088f91dfa0c540ce887f0dc91d862c382c3183208141df876106491bfe46689888b831bfc3c986390c36033c00a84f30c9a1ea45b485b50b8220d44a8487f9d9210ea37fc01509e61bfc236847f077e120407e83251dc6059c38c8409087210ec32b819b20891bfe2188a6b16d218ac27045eb802a13cc37f85eb10d32c8c3c7c66f0a3517ae4d28b21002a13cc2da878f13f608342f5484d8efa274a3c7c9a5164216d42e0893b0f1e033c00a84f30c9a186c3a58a590c7220d677e83151dc61b940ce8c31079a10ea37fc4d900290af60538014834b0af4272884d034a03042848ad0857b139415e85f9969214245b342bd802a193437f866f0b4a316c024866f0c9a169462d82bd010613cc41a85f915fd20d628482bd80fa13cc4da8a13106a08341be8293057917e62d2847f077e17e237fc01509e621343b480830dfe14245a546ff8b6a142437f89ac8ed32cbc5b486290b6a19a41bf876906411bfe2f5847f0a7e1bfa427c6290c562982426caff0a122c1a41ac19b1ba901262d280491da1205631787c689cb005433684f309c9202631987c78cda2ffa3d6c5b50bd51e96590873115dd0696597873715b104861bc81210349020e236846f15fd00862bc85b30dfd005604180150f5a00843d28b708f6f220c2638b308f5f130c3d747ad8f5a020c00a87b386be13fc43c47af899e21b23d6c083004200546e8409d8bb23c92041c09d01051e1631a8613032314d4646408380420644041877f86a6222a3bec537049a15ca04ec355010702740c88767010502760a18191013a020c1af8886813b064404e897313e2020c3be8a090efe1dcc4f38a1b09f202241df864118311df604e819112e627c40418a090efe31dc3b989e7077e286c27c8088813b1df40418191019e193418a820506ba1eb45f787af0976186c2bd8785099a31ec04e88848f0b186c3c28b0b013b027437247af88b22bd4263885c8f5b24cc3d3c4cd0fe51df6041861f03220c5477e86430efa15ec1af834d0e4e22143f988370eb61aba041c191004228740a180828f330d3440047738b6a1e62392c35f0ffd064627f8190878f) (ReplayFast.packedGroup 6 0x162c5bf458192422e1c2c08b80924315f42c38b8a91fb00c447e491f84fa3c7a484c14d02be058c65848fd84de0192478c3ab089e0fca1b7c4df1a450746189836e82af055c0e8815b189d08c60218237046216ac20748039006157c716853f1cd5200e710853f1c751e3e41087618a02207235bc0d10d6d1d160fe82528cdb03d43c742118abe08441f9466b8e2a0fcc2d0c00d00261a0a1a2c0ef027903061a2899b0b420302231c44708c50d162d0896b0cd60d94319897d068a200a335c66d13260f1447845a18e8a16844cd88e9132a1d84335866d1332264c2bc8997082a1374478c501131d1d862d0899b06ca18c44c781830a02264a2d0c5a10ec11d1647885a1069225f22d0c5a1133618cc0918999062a1d1447888fd0b02265a3a2c5a1133618cc18a8efd009a048c4cc874511d226542bc89970eb6093c372869d067d23f631b88f111fa266409185a1133523f631b87450b16161c4cd899504360d9432b864f182228cc77e80f318110a862c286430be2150a048c2a10121176e21285da91f713d422142938a520a4c2a148f780a21da2075c0d301d523d60298fe891e7034c17b84630ab61b7a470cefd046123761418f18879710941e548db889e0eac1f846b1837e1ac2465c0cb00d11a4622b81f10d211c8e28087228f730f7c62b476d8a021db23b7c5270af6150a393c76f0f720d7c393476f8e4e311c1a5876e8527164c1028293059922ce31b8c44915b0efc2004713883a1694389487f97aa310243ec5ab1d9921de2d48a44843316ac10c4871804e2ee2108c27504211cfe02a8f8a887b015462f443b887a197c21d47038652328a348c5630d2230fa33ac14b0e7e3b6c33a801100061c0a435c077179521a60218ef490c7103c45c8c0890b30d7c41e484f843a0c52426c1030901212e05d85ca906b04d476748278c6e093c407c135067d201e141833e8fcf171469343e98b460fa451347e581aa026a1ebc53107ae103a217c42f1c9e0e8c6fe43b981ae0ee23decf31003d1eb61cb833a8c53187c31447a98ad6184a3d2c38310591e760e181848d7b26ac35e8b548f33107400f477b88ee0ef21e3c6390ef50c861e3835506410dc61b68b4884770a641b841e5853a08ec0f247958c6a2ef23c9cc3b0bd11e461c3838312f51e3e0e4813a8f1b3d74180429b816a0c0211dc23b11e60ad414d468f80721a3a3c4c1c901ea04e23b9c1cb03091da61d980288ec7039409547598842007a349c33f0676073409d408d8c2e307430b8663011918a631487a883e71a4c19c4083810607cc58347198e323af2371c6e3067d1d4e1c38fa68e9b0e0c5494733867e1cbe07b86128e33042c77e4701821600a2256c4ad0956184a362cf05003d1af62808b2e86e72bcc1b946a9957e16ec55d46638c722ef22fcc5f90cd118162798a9e8bf323341c18a3b09fe28e22cfcbc10e99147604a8bf689fb0e0c62444e5899228d20ccc383033110be1ce839f1be50ffe30288770a1221aa1e3c7930e02236a190c70106ba1f92185c30b06920d2c3fe430b90820d6c48f42eb86be0d341ae87e685730e1c1c18a42833704dc553419995161424546417b81e6184a0b9c61f109d059e1c18c9a82ab0d5447d40cf8cc60c52043c04909760054279878f009212ec00a81670092021c0aa863902f6033c4d08173099a203a0b9c4bb002a2af44e340cf809205ec0b98719019e13341aa8826819f005425d8719099a033c397887d06ba0c543fc8ee30dca0f340cd4173809212ec043817b02aa18e400a8173157a2e320b9c015009212ec04381550c7205ec17582f3033228bc1068eab052605cc1904199833201220bdc08702aa01240bd82b909fa133418587910c72187c1e4837f09c10c2e3ce881085730ae4266830b0ee60d54414430b899a12ec31c879d122222543cd87330b120ff421987fb079a21320bdc529010e055431c80490976033c00a82eb078e05ec4e489790eb2244447c89c5049e15cc21985710c22180c185417b8c7205ea1e3c049010e0bac29481550c7212ec00a817b078e28c410686ff0a890f1e31c801505e60f240b9c37f074a074428e415580920bac0aa83ff0bf20d540b9415580920bac0aa83c70b3e12fc206c35512dd0f1e20684bf078e1dcc502440d8ee617aa0aac049010e055420687690a1226b2206c4bb10950556043804907fe0552090c121097e133443841df898e21920aac4bb002a044c179851d019e00540e881df074a04ec1bf815487ff012425d884b010d0bae25d8015062a3bf40ce8ee282272c8c44e84c11695021e02484bb002a13cc3c78113010e050c06b4087810e044c02482eb099a1e62175c97f06962012043c0490226021c17584cd069a20f2175ca550696218a043c087099a0d343b9883e85430a8425f84cd100d0a864ce84c71009048657d84c710c5044e024811309ca1e3425d801502ce1e54294801509e61b14090820d0d5211b415087ad1505066600a817b89762af20b9ca030a12283a089c0490976005428e801503be21a41928399016f3b841904091934a26b42608812809301240488619002a19bc32684f31b861982048c09106aa02da048c763016e024402481730226347c5164113802a13cc2948113150a0e2c0bd83bf0b0a1502089c529019e186400a84f30c9a044c0cc84710c72))) (q (q (ReplayFast.packedGroup 6 0x34c2ec8462801f336c4ff825b19da157c1f78ceb07f6338c1d4845507e61bbc79a86ed1db60cb4122800f0d610fbe1f78cec841f33b4674820f19c927fe66d89ff19be33b4132803d99da2ed46748cd9007a33924ffcced19d2084467243ef99ca0fbc67449d999d200f601e83ef13b127f62af8ce493f7034c67443a18742335a4fcc1bd00aa0cbc0058fc51fce3fc40078248801700240058c4a93ef175c54b49f1836206cc344ccd3066233820a0c07919ca016467680bf016a02cc0a08c9901b6018c6748cd719be11242ec82d5056609c40da8f24828333b405f803104ee01a4340868902821b7466f82d505660bdc25bc5d919d1050667489e701be335c67480bf016600c42aa8079175e2eb4672870d093a27c416f82e119c233bc2b4856b096e0cc4397814093e3014c33d860119a606bc0d98cd519c20cc45cb467599d2279c67280df19ae037464c8ce9017e12a433a49e999c20c9c2c849e7889233924f2c14b0272334a4ebc45b19de24162ac8cec85a3127425482d081db06fc0dd81b519a633540768cd685db3d4c79482ed064e0cc46698151025d0bb61768ce50aaa0fda225c44b1ef51c1e2c7870e80c7016c0314703873e3382342c27f07e61a1478f46f980f20b7c7e246f5873e335a364cec9174916561f9858f8abe33b2168c14119a50b2e0fe81f70596037464282d08b1b036c06e855199ae15361d18cde89d307dc141825487970e74670403d87521124107821119be034c2ec803d07e213a422d8ce708c61be41e544e981b6075425bc4a919a500f629f803d07521ba427483cb19ce415c34586ef0aa2134464c820f0422116c66f85d9096e1632268c0cd00d112de2af8cdb00be415c3458fbf08920164069870713ae326406d80bd035a071c7e282d919c108461f78ceb07f6338c1d480db0892039c66c8451007a09d41088cdb050a3d24192801904aa155454c83f3120a1fd437783590b1d083e1f78ceb07f6338c1d48cef0a06174c66f80e7041e33621f7c3ef13bd083e13a820e87df036c02d844900b20114381800d0756339c37a854d08b627941f781d5017a334c0d681c719c2143c25b8cdf0d921acc32081530b2a13424f2c0db08920fdc25181d519a51bd6022844919de156437a89e3893e0fda37ac5d30ab2036c37785510dea096c7a449dd83ee1b62381c4490a9a127c1f846c981b6016c5df80bd03aa33840e18cd317520cac358454d9f7e1bec3778f350dda153406d8449093e143c4ed8cdf0c8213440a980e71e92334c66c825b050a336c2af870303e21b24670832718fd276e06985d908cd276667583fb19c5275e2aa807b19ce140c0c98cee841f15642288b99041e16323cbc07918c51b7e38b8cd48c8b0994676426184c2175c06982e50ac6115c33586df0df6191236fc56308ae3efc7f883f3002630fa36dc44919d1170e19383988aa733b4281c27b0a05141e1d08ce08a07156416d85d701a6112402c850307e61bbc7df85510aa61bec2c685c308ce1e5c2838fc48a07175c16d80d30ab2112402c800d0a060fdc7df86fb1f8a191628384668a0700342eb82db01a6112402c86450df63f1428184668c8b0ea46718013000e175c16d80d30db60bdc15885591fd63fc432280690486163464c8cdb0a76011436f8cd90566322466e46df850605a236dc5590bae034c22486db0dbe3efc2ad83f70a02119a4e9c3a319ad273e1348cec93970c5477e89bd809a046a4ddc35f1119206640c835306be27aa2cfc6690c3e167a452c4cd099e2c22166c5a705f60b32451c387070628f2017c387005d20164028cbb02a2361a402c16518a1139615c838312ba0e1c27244b38c7212ca3e6c7cd100a229408288a2900b0404081896c8f9b20143e681070ffd26e627c84389033215c1aa8818936b0ea45cc49b38c2e186c0fb82369363333c5c049af8362128c09749ab889232924d4c46b097e11fa4d3c375072d118e212846291932d142c4894091572e9c21e801107e1227e3ed88c9020a22aa0adc89f02b525761c183871475227e0ed81d3113d056e3f981d70f95055e0ad8157189924861ed895c8313062449049a389be2a52423c3df108e17b2152c3df0549268627784df1541267e31e8320933b16b475d4999870619a24b9cd0f031a3702228ccd90a7e338a0eec18b03b901b6228806d02f1106622d8418859b087416647838afe177232dc65f0bc9180e1af8355104517fe30185ff0f05195632a865b0bdd0826072812c840f240c50a820912e5024e04989b7040e254a035c68500d5265658584cf10c1264e26484cd1109264626484cd1111197609c802304b1146e32e86550a35263e266886c8bb716cc2ed8c0c85270ba4149498985323aaa4c3c17b00511b0e30c833b067e073439986c302752606023809e92ff16ac1158c5c92fb08842d5841292f713d41f2837a92ef198c01449718b4617924b7c4df07d925ae0db81af19552586224844d1cb51f9601f87e48eb31d641d9801e92bb16a41d644f789ee0dda3e8c7e1069a1f424adcb45112e130458e424785c6091a4aac39f1ced253631a877d0e1600a24a4c28303ee0cc41294935849e0a22495c4f5071524a62c28c18924333ac6ab818b1ac51606490858112be259c2bc896292432484494895d0afe256a494c57b0b0a2582490c5830b12) (ReplayFast.packedGroup 6 0x3ec66d8057047e1aec0a08cef1f8a3efc6738ce50ac607520a0c0e30046116c673814102f10b9e2108ce685c3003c132826b19be018c64c4297852e339a124c9e719d106e6365824881f7003c5d78bad01f60cc467081b9049e0e741cf8cdf1906335a0dcc1c30046095412d8ce501ea335407d833119c206e403b80a319d211241ce8cdf17b20a1466c8c99006223d216fc45704b6154c64c8905076103ee67280f70046096412980f519aa028c0e181bb01f5070e05d8ce882830d8c15740fb975a2ebc2ca80fb193233bc22b825b0aaa01dc1d840fb807a070c2a840a386460074011800f014633bc17082db19ba337c64482c119b203ec129825b05f20a1467680bd1932153467440fb99ca009419180a319de0b8466e892305ce33841ba833101f611e466982db19be322416083250282339c21080a1016a0c24674824f0cce275c2548b4282830c8c0518cef05c2337449182e719c20dd419880fb08f2334c1938cd501c6050212fc2df0261050627584a90e1216fc59540a38646038c01180a308b63394673814104b20c9c12f8cd309521ac416fcedd11b5097e0118323028209645d78bad01ea03dc19b833119c221fc32541418146339422d8ce707560c8c05680e3175e2eb42aa83f30dd23d9c0a0836302f2165407c8cd48283028c2aa845b19ce339419180e30046003c1578cdd05be33841cd825f064e1c2466940a3864602b4051801d0046003c5d78bad017a16441578cdd05aa0b7c66f8ce100c6037c64c8cd70b9215542b4814119da339466c8d51064e2e8419885fd02be09fc07c8cd3000e1a6466a45c98b920bfc12a459186462ebc5d685910b9e16562b487a88b2300941b180e301ee03e4669842119aa339c2e7855500da3392191c01d0046003c66d82e505ae0b746778cdf19ba0c8c1548bc30b950c8e66d82e319c2003c1cb82e519de116c6738ce507560b7466e82e319c202b4071836306ea33540bc86b91f7e1652008c03104b602ec0078ced0a9a01a481b868101be0bfc7a98f2919ae057c2c88cd30aae004419185cc8b23335c2c887028c970b7c66e4591866216422abccd7036214844f4812884eb06f47f5805501761be466e86811ea6049400780090022180417182d919b6337c13a8c9906462f7c5ec825b19b233b42a69037073e037c66b454d806e339213ac1fd04e9127e0de80550176052c1b4843d0d023fac7a98f290252004467284490c961be42aa8bdf19b910f605d838486d306f40038003006204a466c86b317b2415c191c5550c963392108c44d05ce3f120e4c2631195071e672890519ca0ea422483f31f7e1bec333840a819303240b0838483870a142b841ad80f20acc79240cd887a0fc2007c00f19c9032e78f86811e521b1a05dc0cd01a20c8a007cce90196336c224800f19a607340e28ce119ae0b8c06880bb1932163c339812b84d633b205dcce90892003c66981c919aa01dc0d680cb19b6015c0e28cd701a2073467082e31f8a3efc05d844b0ba204ac675849f07ee1afc2aa85cd19dd003e254800e82570fec67686a519c5003e674800f19ae0344224812b19c2072c66a81c3029a21aa0e1c1c319d2003c66b8511089203440658cdb01760b9467783f71f7e1bec7fd41c38196163c66d412b99d2003c66b844901a2032c66d82e30b1e27e2007cce90892032c66d800f0386071c64c8cd519c2033425486788197032c0958cd7007a07145028c98825704ac4ff815f0197032c794821119c21bd40e2820f06d10c8e66b803d193108460658f2919ca06b40e681cb19a62ea463840cb82561a0406583231931032e676812b0422032c66f82810dd63362065c0cb123d0da60e281c319a6125c66a4323807a153466b412b941a334c0958a0b0646054464c432399a600f40a68cd6825702cc00c8f4919a63264191812b19a50c8e0a88a0b19ae071c67081c319aa08440fe8cdd06460da43f4412b99320844064814b141607dc66c803100ca1a047948703035a072c3428ba902550846507855711ba08422abca0f1422155c6694a11942628445074a158d66415c1fb4a1384b6094c0fb821094232844128812519da09d413d8cde942313a4108c21119b1283e5078cec860b0c1466f4a0f84fe3262505c25519ca094c1938555035a11545068cd30952282a506c1cd038a1c0c66b4a0b825e1acc504d057140528160a88cd2940712a41fb49ff8a9a3262387c6811e5214822a6c2850a991c361958ce080d7156403583f68d0b12a4672465d85aa19d466f45fd8662334c0a8868488a309ac2af870e84eb037414282551e9233b4021804515320114021845119b2334c01e8cd7050a053413a87f48aaf00f4252ccd706cf0cc43814037889200c4268868b0ab6033401b8cef0ba6156423385010e1900de05d803109a21a0401b8f5308b6339c7b188db095212942aa855d0aae1274669813b0cba19b4071833119aa05e467083670bf9276666983cb86620f2a4e9c05f0c263b2407b8eb108f5199e2e98cec8aa70a142a98cde87df00f44e9421184ea33b20eac3ab07e500f6676800f19ca075401e828313b23362107c32b19a500f601e81d584b633b45da827519b1036e3338cee801f33941f78ceb07f6338c1078cdb19da036c2af83a908aa0fcc7df86fb001e334c0ea845b19d2339c1088cdf08c7)) (q (ReplayFast.packedGroup 6 0x33bc076845b04b2339c193814113b212a412f88db000605e202ecced19ca15542228005193200dc2ec800f0a0633bc22d8ce71ec63efc37d89db081614340f58cd6806f337c01b8cec807b279466b4037800a326401b855501b603d44fe8037806e001464c803d00ba334c0a8872a807b00dc02f805d19fe00dc02f80051932336c02e8cd302a20cb43904037800a326413f803d014615c4051800f206e339467480051932002c5d78bad006e33646a881f70c6e1b2467180af006605e682b868b09a1028e0028c99014603d666d80f517b2336401b8ce4817707fc12a4037800a326401b8ce8814700f4677800519320b940e18ce508ae19ca01ec0051932003c67480bd0176111422d8ce519ce3d8c03d86ef1f7e3cd405180db0e2200c466c8bd9007a336a06dc005193209ac13b8cdb17b23362051cce9000a326422d8ce719ca3d8c82b868b0dde3cd47df807b088a02ec01e8cdb0ad6036c051806881b7001464c800b175e2eb40198031013b338c66c806383ee1b2201ec0051932003c39e84510b863382002c00f00b6071c67780050b1a0fbc66f80630b8a02f2002cce519da027466d8005016a03741708cdf19d2036c0be400599ca33b404e8cdb0abe071c677803d19ae003c0e4800519be05e46748ce708920eac1f98ec30815001666d8ced00b6003c13280bd000a33a20e4cced0ba2018c25b8cde80c7018c184409d80c633b401e8cd700b6003c12b8bdf04aa13a44f88cdd19b2027405e8ce9059607242e885d90609072601e8cd719d202ec03c8ce500b2018c22582d50536337a04ec07919ca016467680bf01ba337c67482d5056609c4224809c838f33b40e3855919c9071e6748ce519da174c05d8457007a335c0e38ce307f633ac4d586fb1f7e278a0e3c03d038e335a0e0c66f0cb5018e0e183ef19be0a1c66c828519b607c412d8ced007a335c005800f00c611140e080ab05ca0b8c16e8ce919de338466e817913fa339467383ab0a220fcc37686ef0a9e3cd4122832705a2142c27586de838333b400783ef19be018c222828519b6096c01e8cd719ca157c0da866a835b415c653417d85ae11242af89db0df63efc7f886cc819b11240d8814f0946033400688aa819b053c066417988b6018a06dc03d0a22335a066c1b109460332057c4490d4100166728cdb05ae02ec222826119de116c67380050b1e19aa002c00b001e06d40df8cd719a600f40578c9911b61bbc82b8f350d16036c00240ed99de116c67383ab00f6016405d8445047a07dc0fe8cd919ba0b5407681ad131a3f142ec86d71f7e0a7c1f883f30b32129c2b340ed81da05060df81c10d1103d600790370023037c66b815f17b2336401880df19ae33a405f80f504ae096c008806519de1a2c333855b081503d606f8cd70cea0d9c66940c9806202fc064806919ae09bc06f8cde81b70c9c09c40af8016003c24e813a80d7094c6728255075201aa051c27f19d901ae2aa8ced19d202ec22485fc8017339436d800a80af054478f400b82f2335407c8ce500ae334c0118baf175a12a40058cdb01b60c9c12c82530b2a096c67780a313f6337c6a8828519b233b464c803102a201aa051c17919aa02bc06d83270046002c66d8259175a2ebc07c85950e2e337403c8cef04a6015c66981bf19ca028c0fa40db8016336c057805719a606fc67284a902f2335405180e303863f9c03c8cdd06ea248a057c1c319c23394071805719a603d40df84a901463f9c10780da8017050467280af19de158c02b8cd3037e12a405180e30386002c7f340af815e337c02b8cd3037e3394254817919aa028c071800f0386083c7f381c9064e0cbc66b8ce101be0e4c0be81e2841f009403d82968393070c02b8cd3037e339425480a301c6083a057c05719a606fc67284a90146038c4fd80af193200f466b81c9041f05345d341c9804601e466e82af02f233541ba8506815f27ec02b8cd3014606fc05741b98e2a16841fc417982f2072466d805719a606dc051800f038606e403180af193106e60dc8cef00ae334c0db807719ca0154051844508b61a8c6739057075612a41f8417980ae334c0e48cdb065a339436d8cdf13f605e20dcc1c300ae334c0e48cdb065a339422b805719a606dc051807700aa1a8c82b898d1e6a072466d8563037107260e181c883eb0b7c67441c980ee015c66981b7014601540fa8249047e3b6c67280e30046072412c41f599d2070c2aa805719a606dc03b8ce500aa028c2248a090d45072619386b082f3339402b8cd300ee06dc07180a31f39050602b832d19a50016002806881f7098c0e48005800a090207ac20f00af015c07a8b5b19cd03d6672814119de03ec66d856301e9050602b80250b9e155467282e701eb050400e800f00ae02f405f80fb19b603d466a80a3089e19ac0d78cd7007a19cc64c414180ae03ec66d82e119d9015e07d8cdb139e339407d8cdb0386050466e81f5088a015c07a8cd500ee028c07182f919de116c67381bb047e3f1434186bb1f7e15842b2817911b60dac7d842f9888a03d466a80a30ac606ec3cb414181ea33540dd8445016a03ec66d805701ea335403b80a3047e26347e286bb1e6a3efc0a08cef05f233942b18323002630fc12d864519be008c15782a905820c940508308864711141f942f981ea335403b80a3088a) (q (ReplayFast.packedGroup 6 0xc62051c863117224946048a26813b0c545518229026a00a203cc5f3090101ae29a856c80d301a4462810113dd01a60818105114d0176262805d099a133c57a40659326265202fc283176901762628b39098a132c57f4057965214045a7405380a6222c43384bd10e9014e029845910b9014e26487ba807b0d5c414403780be018a019c909100900c60858aa88057186c330401387b224aa008c6090c1628da007c6590349002e2d6851c8013182419d40058b56088462e4003870e1e92000c01319a600ac386802b064e004466d80090026334c0028c990006335c0a58001006e02fc005800f007a354466c80310cba019466e86811e5200cc5d48556807b001400180e1006d00ae0098cd3000a32640018cd70296000401b80bf0016003c0158cdf05aa0b6466e8ce119da247c01986810d363352015c0010026334c01b802b0cba3372015c03d19c2004466d80090026334c0028c990006335c0a58037017e002c00781fd0066335434c802b0062336414082c111c100f601b8ce90022336c004801319a6001464c800319ae052c00080ad015602fc1b480650d0209d462c403386ea0612008c001001e0b8c16e8ce119ba00444d38cd48023004c66980370012001464c800319ae052c05f80ca801300145074003800200dc0028c9901be337c16b82d919b633840048a1304de000c66c4009800200dc06f8cdf05b2338416a8cdd05ae336c05680ab0026334c0028c9919ca002434084a905d9002601b80051932004c66980bf00ad00061248000800700dc0fb825b04aa18dc05880051932002c5d78bad0005000601b80b1000a32640058baf175a004401e8cdb0002096c509833304e633640fb800380c601ac67140018026334c0028c9902a2000400981bf19a50006008803d19b6000402e8cdf0026334c01b80bf000a32640298f750056000c01980310e7e338c66c8327014500060098cd3006e02fc0028c99001e01e403b80a50002002466e8cd500ca0dd43408f291f8e04a201ec0051932004c6698151139e00440098cd300d206fc4e7803d006d01a60098cd3006e02fc0028c9900f201dc0528cdd19aa31d479e405d8026334c01b80df19ae06c401ec0bf000a326402987768023004c6698037017e001464c8ce1037a00f466f80df19ae052c0088cdb025615d2008c01319a6001464c8037007a337c06f8cd70296004467080bf1aa23364018805d0cf60194004870e80bb001464c8d5119b200c401b801319a6037c66b814b19d206f405f805304b61d1466e86f91fd610f201ec011000a326401e826f04c601a466c81f719b500f601b80bf000a3264029801319a633840de805d1f8a3fc43008681007a336c19780fa807b00440098cd319c206f40028c9900a600dc05f805d0c021a0401e8ce3013a00ac0188cd9014707dc01b80b1000a326400582590aaa1da46738ce50cfe33b204ec01319a633840de80051932014c01b80bf00ba3e5201ec005193200cc01e405d802233840098cd3006e02c40028c99001601e403d800100123374673805d19b207e447b8ce300d200f43408f2902a21482034c0051932096c131825319b500f601b80bf000a3264005800f014601945d8803c80bb33840028c990026334c0a88005193200240098cd3037a00dc05f832b01910046670805d19b602740578ce3001601e466e81fd00f6339c01b80b111ee33640048001064e004c669801119be01a43408f290d623392034c005193209bc01b80bf00d103260948f3b11f900460098cd3006e001464c80df0022335c127814b04e61c72057c09d00120004193801319a606f401b80bf000a32640578cdf01be335c0a58bdd070902be04e80090026334c0de8037015e2ec41d040af864e004c6698005193202bc7948151025102be0028c990d0209e4051409d99d2004c66981bd000a3264193809d1f52337a04ec037000a32640098cd3064e037c0088cd7049e127a02ec013047a0ce2009c037000a326400980df19ae057c124809d1e9e00dc05f80051932032419380db19b6017412d870719c9017606d8cdb000a326413380db19b60324193809d1e9e00dc00980df19ae33a405f80051932014c02e871d09323fac66e80ed015e33840d982470422155461d8cee815f02bc01b801301be335c1ba8efd03460c84053815a81db036c66d809d1e9e0324193849919ba00dc0098bbb19b2328c7ae8ce081b7032401b801301be1292064c00f001604e204ec0370026037c66b80af017e001464c800b001e2ebc5d6868101da336c0088635013a33ac25581ff0192094c4f280da819300dc00980df19ae03b41b38cda813b02bc01b80051932004c0768cdb002218d434080df19ae02fc058800b175e2eb40b080c920ee0272076c681000a3264133805d806e004c06f8cd7017e001464c815f1e3d004e6728cdf01da336c16b80051932098c057849d00ba1a047a98f4f0b1e090c00983f480bb002c007813919be03b466d80af093a0c9c16b80051932098c01b845500ba06d466b8bb109a203ec00386f10d9d017601b80bf00b903b666f800f00160f2c09c40db84b63c7a01bc03719c902be005800f0275028e01984d080bb163c0dc403799d200dc02e8cdb05ae001464c826313f611242c7867280bb33a402f8037000a32640078ced04fa02f402e8ce50a06) (ReplayFast.packedGroup 6 0x1e09288dd00860a0c7a484e90c6e1554193849501ce017c4d981f700b6018c76480e302f603c429785691d9e05a411b85e90562042c087841500ce16b416781b906c6001c06180e5089a2584069c3a31c1d030e22484571cca0e8c70c40078846034c00384a307ee1bb476d81530259001e02a80071a32372c70e8df31c2a01d40db827b0485001e0d8814d02521aac3598fdb20ae156c1f980070186352c6a780eb1a69034e05a842101a5039670483a31cad034e76880e501a603a417340e581ca056c35e85110b12162c5b740e99cae175474d40e59bda382c2ec82e681a73a8474b806d1bbd034645d850111790336224844d088e3a5203dc35d0f9500ee6cb83a31b0900d64b382f311f1003601d800d1b6e0a0c02184931c2e25241cf8e80801b003418580cd11ba07dc14182550ad215542b580e701d2003401d80e50892010c4d9805b07b601ec7908c090cc603444e98d531b6a366c6bd81d501a61ba47ed803519f20b143f24035806a06345d5407b819a23740fb828304aa15a407380e90076039402189b300b6302403d894901ee007c5d0407b84aa15a42aa844900b22fec6da8d9b1b22034403d81d501a60b546bd8fbf03763f12066c28303ee0332074c00d050607dc07480cd84a60a0c0fb80cd04a903a614b83db0615039614180431b62124c4a489551c19035622685d708cd00ee01d88dc8103115c50a403b801a0fec141804303ee0c9c01d8d711d4e3a640a484a304121b6435983db20ae236c75182971a22095201dc28303ee09542aa808100761acc82b826680770c9c01d800d07f6017c6b28e1b01ca0524251812c810303342b4800d07f60a0c02189b303ee016c74e8d6f01021b62068cc0901f22e82040c3db07a20524643841918122e8474980f9088e37740dd84a109d6143c108403b801a0fec14181b101023c6419380d117be155406a803b0d663e6482b86c101d23a740ac8187031e35141628ffc81d3155413340d59ae635bc224826309462852068c0e7001a034477e854a81a30a0c0068043061615247a480d5059d0336006831881030a0c0fb8253050600346b8832701ce12546a6808105623224159400d87f60c8c46e8333024a03a40a6800d1d4e3a6425180f11bc23244079828303ee010c24a8d4d09d2062c5f98a330faa042c11b400d81d203c40718323066606c446e832707f60a0c0948f990d82003474e8ddd0a26077424a8d44801b038c0d8832702521acc82b80d101e603c41418043136607dc22482550aaa0fdc1f984a3001a325406685951d52039c16d8e6681d30ccc46e832706460fec14181f700b623dc197864d192a3244643801f0ee6053c22482550aaa03a2197c32f11b903a607486ed1db6098c24b8de281d30fdc0ea84a31d4903360d88449019a1cfc0748de2865f0a0c02189b303ee016c19786c8866723741918337073e0ccc0738d9a866f0e8c19143338506010c4d9805b066203bc19b8c7900c50cbe31b84e8865703bc558813a86470a0c81e8e0d1c2e11241fd8e1b1852010c4d981f700b6039c46e8f49092a37d419380bf1a3613a403a86370d92038c07780f101e636246e68595094606dc70f82db1fcd0c66688830b850607dc02186d886130e8c7344305891a3b4a17cc35513e50bb644e835314610b9e7598b7d169612f459142e583623722171c96b196a06c465442e185be362c0d78d7c85bf06dc0d88dce85bb0e7c1bf839d12e61f220efc4bf03bd0b6602d8041130d0b5e02283ec85a3272464d89c485970b2c1688841097e20ca168c4c1099a2982165c831149e131c52c42c1889a27da159ce4d1a9a0ad4731429f8c263bf407986c8843319bc27885ef087e036414f41d18b56074410c8c08853f10fc8448438852f116c61b428592f6184443b427d82da405a0e8c1d1081d08b640b827c83a3249411683ac821305b40e8410787060422034c06910b6041c40f427d93c20d4c42442798efe2872061c0c3010909de13b8df10baa386213bc5d90ba637da13acb7d09962c8a139c7cf04e60d7c457427386a61f3a138c2710ff60d4c485427186a20d6c414426f96fa075c476426b8c0609964488353144907760d781dc8387189c0e1417d84ca05f2133c4551405033606880cc84c7053c4d740eb889a03aa043c53b010d012629d804884c318d403541e59ec2079212cc6350e15095e26a8380849315cc2e3424780b621a2122c5a71f11090e226862c8483005c34e423f8c36307210fc2eb061508462de876283bb030c0ee420f8b46171446f41ff89e20f020fec66f140107d60fa8d4883f316a41f283d718ae184429984f712d235820fac665030628ba0f8c2211241078e31a81cb88e212ba0e4c4ef1161071e0e38b8b0b762e320e3c5b50b6e2e220e1c52b0b76159a0dec07f057d06e629b82ae836b0f6c62b41b389ea0dea05dc0bb067d06960e58398830b074c77f417984a20cfa0b0c5e30bc219820acc1590d6d052e6668427199505066018da680470064011811a825710ac2148e5c820b044408581908203227c0808103020e2092080c861020227d207dc421087503d6142825481db0a643a840e18786121206fc0f3151d036e078817e819738442148d16819326d422b867c8163008c00b8234815f0eec20f40ad8b4a19bc75c40ab8e8e2d62052c5a7043e))))) (q (q (q (ReplayFast.packedGroup 6 0x3a607481a883ab33440a88dba824b16b4092417f82fe036c0e9c0b10649017603f8d1880b7016c02e41d180b60a7a0ddc05b03a106e602d81f8836f016c576409d80b6027206fc05b01bd06ce02d8c268323016c0c841b180b61e12082c05b020906be02d86c8835b016c49241ab80b62532051c05b0145068e02d8768832f016c38c408d80b602320c7c05b0dc905de02d86d082b3016c647414f80b630220a5c05b10e1052602d8bc28283016c0f0413180b63af205ec05b017900a602d8028825f016c758412d85460122095c52917c904a603e84090875049614985dc821b03c477e40eb80b61d2a074c79d035503961e981b281c7016c088870081ab1cbc09d40d382963272068ccb302be3622066c151029a32f2065c09b0345030e1a787b080b7030c02d80cb019a0d7c1ad83530e861dac18a88b3040a08943e087bf0a4e22b42a240cd8186032c39a835d06aa1c6c38f831511660814112872b0ede1ca2065c0cb069a0d7c39040cb8ee20d2c39a40c3988e060c1e287270eda0d2c39140bf89de268a049c5a907ca13d4635408187be138c77686570cb22e52036c6090c16138c51b406b9d1239f42cb8e4680bf14cc0fb8412803b009400e8efd0d5e0c5202ac093040d00ee08681968073020409740078072001c1fe40398506017c0038043136607dc02d80e711ba3d242748637018603a40b480390bd21cb42d386870ad2165402e848b09cd00e6021828303ee001c02f903d11ba3d2427480e501ce18dc01d812501d205a41588555017e02d4193849500b6015428687c7001a01ac03685b10ada14d40c881050836038c06580cd007206c406886b3029a04a2068c44d20ae156c23385d31cb223c472f40399bde343c01c8dea819b0b6c2eb80d50df61bf47cc86dd05ee0e8c13d835b092e3732065c0cd0746381406880cb1c2e09ec49640cd9be2376472a8d33029a04ac0c587d280db00ec092805f0506001c0218f4909d2237431b80550f8e01ac81e80e701d205a424a800d0a1a02d4193805b0b961554092856d05c214d40c8841b01c601b406680d31cb5033622788f10dda3efc76d86fb0252053470c8df713b6387a036ce610746384a02ac043050607dc003805f207a23747a484e901ca039c31b803b024a0cf407481690aaa02d4193849500b605041678055124603341b183750b9615b429a819101c601b407d841a80db0b7c036849d0262097c35981ad1d1901b60968dcf00da384a066c6370b9615b472d8e0f1d3e04140a4405580be039c021828303ee001c81e88dd1e9213a40728637007603a40b484950562155405a832700aa016c2d8856d0a6a0644066810501f6106c07180eb037e12a40a78177089a05646f68e071a260b6c3824159893a04b60a683fe81d7056409686ed1f7e3b6c37d8c33026203ac0d88dcd1b8237142318dc682b3053c0bb81590d2e1acc37b8c331a0505de02a8e571a863a4470482db08a606c438241598ab606fc09886ab1fb61bdc6a28d2f08c635020a7ce531c063a2c0a4c27b02b505060218283000e23747a484e90c6e00ec092833d01d205a432b82c706ca01ac1be8f5c825b115c1fb40eb98660b9409840e99a221f5c5cf40d18baa175c70b405f83ee0a0c02f8254810b0bbc17a89c8807300e4223842708c240d404240778b4e1a1a031c4df09de0e2a02ec3c712ed014e02e805280bf001c14181f71dfa039201dc03b11ba010c14184e90c6e039c00389b303ee016c0728efd01de0cac01480c30a0900ee46e804305063d242748637017e02d424a80e700be001c03188150e5a0cf41e283651eba195c32c8c11088605a415882cf173e0dd42b681a70a6a1d3c03b80c9007603ac0ad827b01a233c40c58d7481cb010c11b852f046103266018141019233d2031c06300d72374021828309d218dc02d833d00d60336297819101e22772035c04305063d247af88dd09d218dc05a805f000e26cc0fb805b0462184c77e80f91d62037c08d819f07fa15b42738dd50b95018e46e8043050613a431b849501ce017c00389b303ee016c0318ff70ad20ff411885951d623bf40bd80df02363bac273406380c62374021828309d218dc0038d1102d20ac40358076819310ac6d9407780860a0c7a480bf016a1254073805f1b5636dc6cd8cf91b1235ec6df8db100ee00e40d7844d05b605da031c8dd00860a0c7a484e90c6e02fc05a849501ce017c00381f700b634442b6803b02d208dc4ee853503220ac403b810b00c501de2118c030836369c2158cf480c7237402182831e9213a431b80bf016a1254073805f000e34442b68535007603ec07585e90836018c286815b00ee21440e988be80ef161c2c4826e807733dc03a803a80c717a407580cd08c21bec7df80630bb221540e988c280c736746ca89b51b2500ee6c28db91b2e36b46bb8da905b601640d780c8801b16b40f640078506010c4d981f700b60fec006805f01ce237424a84e90c6e030c031800701ca03bc0bd80f10a5e15a40b482370bd20ac4085810f082a019c211803b01d603a46bc8dbd1b5e366403b81af05b6016416040eb84ee35fc6c18d8b08920b6c13d88f281d30e8c6ce8cf11aea174c0c5864111d9039614180e509d1001e021828309d20fec00688dd01ce18dc061800701cb0fec20a8efd0641030e3068ff70ad9) (ReplayFast.packedGroup 6 0x131c430401d8486004c039805d04be0b14279866f0c8e086430d801d062a057414082de858b13cc131c66f0de5097e2bd824300ba01cc03b801304be05c42bd819304c60a4e26684bf10dd098e1af88530e6e21ba12fc57b002605c402e84d9002615ec121805d03fa19041af8853078631dc43d42198af605e20c9c25f0b4a064c10c4245800e100a11fc4cf098621ba0d5cee90cc5017602e81ab0f4107e644184c910bd06ae02e87b282ef04d44e5405d8af6004c0bf857b00e6004c0d5864106be05dc26a86d310a60d544128315109e050c111880d03ce1f6c04f81d700b906ae1af886106aa20943af887a82ff0d7c442417986aa1d5a0bbc50110dd05c61af886081ab1ab43344073802601cc009857b0b120d7c3fb407386be01ca045c027003608d2039c7f50b062232037c90706b21fda02dc8d31699011e1ff83590075004e0d5805b0526004c0fc8047022e33f431b805b052607e408b810f0322004c30c80b31eba1934186817101aa05e2023c637022e043c0c88619079e0f6424682970f0e184c0bb82511eba3d24039401380b618640d586370486004c023806f0916124424786130ca240ec00f817f083901be02d81ab048601bc2d284f507b205fa037c63700b60a4c023801304861864045841d003e184c2448325013a22a2023c29300b614dc29a81d28027016c0f18047052606ac31b82430026045c037848d025e101c128832b068101be30c8f030c26022c3cc40138c6e016c14981e3008e090c30c80130116107400f861300de08fc097406f87c2101c0218324808f0a4c02d81ab0c6e090c29b806f058e098c17383410cbe196402385ee847f094436141f99dfa0a4a0e9c2971df905fe2008495088505c630c812f174102be1bf8bf4813b001c200408b8b8a022c057856c8117171422e405b85aa06ac31b82430c7a016c273808b0b8a098c037856c81170b5431e805b09ce090c0d586370526186c045806f013a236420283fd0866001c7a48f5d01ba1d6416d81499d923b4c19240a182f63bf204ec06f04a2186c31b864d080a0ff40038ec905b20c92045c6371152022c7ae86e28117090c16a863d00b60a4c04581ab09ce186c04e86370c9a082204ec6370c1a14d420283fd0866125416b8f490b4a03742f78659085a10fa045c2430c6e0a4c0d5805b05aa15bc2f4808b067e011e29b809d208e04cc0238190813b04ec0a480ef03a5022e31b856f0c2217a430d82e707220b140a4817f0b3901be2b48405086605c42f4404784520c94023824480b7090c0d5890d00b602d43f385c508ba17a429a8191053632142f286590f02107a02dc0a104860a4c037856904a2186c0d5809d0116183c02d890d05ed022e486819b047e0e5c05e86510eb2007c4e5808b083901be30d863704a2243480782611a4e00a4308819b017a01bc0fc42dba0e619542ca40a1848606ac04e863714be18440cd87ac813b18dc16d87e70b8a098c22e85e90a6e14d414580a105360cc404e42db8c9a24344cf861b0a0a0b84128802905b6165417bceb513950b864868a5f0c2206440cd80bd00de1004028c051009e0c9216dc6371a4e1844145819b066217a40a483c885ab0a4c30d824305b61714337863703660bdc2b482d51baa194c18542d5848606ac16a82db05260bdc18885690b8a186c31b8fa306321654170833c86331d6400f8401092a1c4a188c5690cde17140d9861b0c6e1934185cefd02f6272a0a5c01b02950bde12182db052619bc2e281b30c6e0bd677e891913950b9e1a0866d06f10b9620284331e910b8606a80f7016611ec00d83b519f90b7e28f8fa3075e0ce216dc24303562adc2d3829305b63bf43a4831485b7090c55b863703560b542f485a7208e0a4c137833e85ab136420283fd0a3610cc0fe82d700ce3d2423b826101ba3fdc0d842c78c2214d42088297822e0a5a162c39102920052149c1ab133d0a2e30884b884bf19bc18d423781c63bf20dbc61114bd06ae1218237040e18441278263121a066c0d581b700e20a2c0288400846f090c12f823706aa0a4c0e482c18582206c26389ec858312fc266881c85270d54121825f046e093c0e4846f0c6e0d7c121863d10462074235873110320cec1bf80d280ef0bec03b41c98cde0722131c5c50ae1097e1aa825f046e1d9a12fc3550a0208dc18842538b4a0f6447d424384a6090c2c2857b04bd094e12185890b0a094c13182430af6161412f8293048616142c4825285270d7c1aa824f0c6e090c2c282931051097e1af889484a70d7c3fd4243842215fc4dd82530486162c26c825f0577275410342438486084214bc10f0051090e14b8242856711ac42642b188d61a7a14fc4c7097e217a14bc29706be21b214bc2970b1614244a542978506180a0c5c18b05750a4e19d8277067d0a0e1278637067e13ec13bc1cd04df04ec133c0ef1df9098e12782590c6e17fc10388c70c1a14dc2e5890d1db201c414681af0801094e1298b6f0b16254c2bf8b6b046e1eaa129cd5f04a6162c12fc35f0fe9094e3018237048715fc4dd4237862a088c4278637049e0cfc120819114bd08c6077818884230d7c44742098e661a4a103c24f14bd07e618a8037080107b632f837a83c311dc0d841dd9dc63bf40d4c0f10235034e33785a50ef10326064815101a63184212842b193d)) (q (ReplayFast.packedGroup 6 0x5403780bd0fae29741e88196817b043405e40f98bd235442b840bd869a02f407d810301f20db42fd86410d3d034e31e80d300020d7c3e840d382020284000834d016e0d7c3d28801107a20b40698299105e0d3c3d141018142000405b8133000204c41ce81008267000405080b705d204c61af834d00060e940eb8a3b14de260c11d8299031502de18a80b7034a3b8a05bc0b706290436000810d0ea5047600082ea82330c5477e80b1137904362c488a28207000448785891479040630f80d481f700044c2858911dd03e60008a530b12244a05ec00114ea162448e40bb869a246a04cc5a7013102d61a68c2a8143000406b409b869a01da03fc66f0c8d01de1af883880df00040aa406987aa1dd2023c17b023500f6032857f0079004e1ef84df0bda027c239801188ea00b2000c35f00d2004c0088355000215fc023400180260004008835511d220a2034c0110096004a023c8e9104900f64c88b0f099e2192016c227042a00a2008c013007a00b402389a107be137c04f8011080e001c195833e808f13bc1528012805b0004016806f0002026c016c99f002618dc03486511466011c03f80770a9214bc01640778c2e052454c40698002004c4cf8c5d045e086c07c80470142162c03b852f081e0f4431b80fb071201a420f87bd043614bc31b861703a102860098001133e3174023852f081e0f441c483bf12fe0284102827b06c2065c4088855037a1f7a050c94f127201dc63b409387b60ff203fc637093501de03b8931098e1fb203bc4bf099a01fa034c3bf007a01a432786530a3d01a6009852f0c6e185c5d0817b01ee055c3f68c770fe100f6000801300d201dc1ef8093007901de034800100ee01be2c5858306c2225201ec00100d200f4037409f871e0eb430881ec8127027c11580a10126050c10280b50b16160c13d88e5138606f457540b5800201a404dc35f0135028626a82571e16043c121409f871e0c942988533052d024e3ba80930013182430686110c2e02ec077813b039a002204dc7f70afe1fea03bc00100d201dc009899f0136028418b809f0afe1fdc49b8beb12810286117821b0c720cfc09a82430ca203e204fc9570a022512037c09f0afe01ba04fc90b06b21fea04dc0691e2a01de18a899e807b162c1b0803c80d3000400986370a5e01dc1ef838f00d2004c03b83df080101fe439858b0fdd01de000801300ee0f8c03f8f49016a172c688407f8026011c31e84e7080901de0098001008e14bc31b863d071e139c203806980863d240038b9f0add011e2978637093609440168031921a053a016c09d071d000600985a3005a211c00081bb002e011c018822b0daa2aa2023c02d000201dc4cf40018026027c4748013005a168c04f80a30d0e011c2d188470142005c34382ff156e19bc30b8e2508b607fc362809b0c0a18f440c811d04e601a4000807f02ea142420640a189b211e409a84b2808f0bfc2d180a30c6e083c12780470179027e00985a3013e00b455b868718760c0204fc0130b4600b4343866f1dde267c30b8c110c6e297429783d10262147c32980a080bf1364202404782660cfa016c013008e1ee430485a3005a0f7c7668417014622e402f81350cda04cc471809d0f59017e00980470f7218241ef8417013a0cfa023c0130b4600b405180251172017c11b890d008d025e09a8aa308f2066c1cb405f80be00b431e8013012e168c04f80999d9a0bec110809905a5027e3208013005a23a431e81010026168c01680a3012e18f42738017013e079c08181b504e5040e31e84e704e604341df835508de121c4d48103103904362d1840f082e101c30488068203004c2d1802d121a028a034c1010fba1924034405f802600b4025c52f040d00b6009802d00961ee41ef899f082e08bc02f404b8026267c2d18119045e086c07c8025032e004c4cf85a3023208bc10d80f90456012c0868ee28097267c0098119045608bc31e8097013e00b40f3814709ce168c10d80f9009606240da825f1eba0b920dac66d046106261af87cb0b061f6a0a3c0130b46267c08c822f043603e4016863904310466009802d133e168c1d683e30826017e2d1826700bd03e60a781ad081d036609a80ba809701942c180d90096133c3f640d989921e9a004c53304aa002204cc09901b21e4a025cb0b0b0624ca016c0130b46304452e83d1133e065c31b863d0026025c2d18c1114ba267c1e8813112fe03ec1a3804b121a139c02981e70a5e18dc30b802d146605ec07b80f9028e062403d40fb800e126a04bc3db07fa0f6c2d18389124204641f48ecd036a14c407d80970372028c48684e681f7168c21d80fb0886116c32c8970823306d429883db124204641158247092a3302123c43b01f60a6c6944097812e3f543c94119836a1824306861107b624841c48617017604641fe824709cd04662d1809303720462123c1b50a62182430686110c2e04d41238cc0823303bc08c804d075a104c1f581ac84cf099c0d6425f862a079c19c8bd9085d017e304805e848704c4298808c843304d402fc33f00be095202ecee902f5004e009805d0392090a0b8c73b10d9057614f898f15ed004e1af80130c06217c320831717ce21e200ec7d910a201fc4054013802615ec00e815d062a08140b8835f10a62f84449415d80260862039c29315f2) (ReplayFast.packedGroup 6 0x13f2078c225078a08141a281e700b60a0a032c033078a0c54111821d031218bc20a8ef102463bf40d48ee3043a0e54112864f0976088c10281e70c3603f40e68345008e149414d815f1ffa0a1c00382070486097c2b8841f0b6215145e2866900f205ea019c315044608740c481dd006500f630e866880670c5410e826700660c541ca803d044a06240f3828902ca0a1c0dd823b01e210bc03282150bd216c45e040f1872a00f40f38189062a0874144822302ca0a1c0dd8ffd07f617a412f8efd01fa046c0e680f100de091c2108184848f116c0c2c43b030a091a0b2c1bb02bd00ce18a821d04ce0c541ca81e7031205940dd81b90066014c143842e82cb0c540c484e70c6a0594003828a807b00f414fc315043a02da01ec315043a099c18a821d072a0624111821303ce059414382ab053e06ec144823b085e00f410a8c9b041d0a7e1ca81e709ce0a7c144823b04be3bf406f835f0972187433485d306962a0a14fcffd072a079c3c48ca1053d0aae18a8287072a079c0c482ab037606e4029842e85570c54003818909ce18d4145c57303760a2a0b2c1e703120e540dd816502bd0a7e14f8be3048d0a7e0f382dd020d0a6e1c3810709fa0acc2808a5085272a6c159834b14ad0a261af82b883130c541098223031201de09780768177228c05d82b885070e5411d88a30f6200ba0c4c31505063bf4087821303120f3c1fe428389aa138c03786bc84ef20fc64d883a84eb39ec72285971d0d09be590836d1525059603782b882a305946d08151199105960a98165195d090e1ca81e7033607b445182431bfd099e037884910820c4c0378003102621241b6889a830b06145e28266830b2a240c28ad884cf2f2469b425f9b3e05346fd415f84be057c0a68cae84bf36040a88cb8849b22441a68838828b1e240a28378848f0d7c1a588b4848737a42ec8dfa8477368c0a68dfe8473226c44088491122215c5f48812846308e4240422b89c20c3a02dc05b0395089e113801e82131f84440884102122122113c5c71e0e0a1c0b7421994d613fc539409b81be18d404d8260842b225c58e84cb16ed083e13a889c840f196432b8ffd07f6110a054cc6703c1016e02d80570af202a202dc0570af2016a101c3b307f907fe4e48b8d1582301454141ed83da26fa0fcca6d15562db45fe89b683db29dc5c18c05156507463298651003e1d640e8416b82d63bf20f0c79503c200a2004c52f001107a659f850916b907560ea816502a632ca0f1c3b303a5077e43a85091101076e30583bc83af14043f940d181a20cb41948da081a31f0c71f40cd819a03420e8c44308390736012801b0235072e0f4878a83770c5477e804d1d8d06e631a84b5062a3bf423c89bc824f224c53d8127168106d658984bd167906ce0d984bd19362d020d9cc9b1631068e5bc8501168d05ee5618509158905b60b6823a81af0df414a80da80c7018c0bd8217064901be0d9806f0c7a035c474821e80df0d341af883901ae01bc3cd400b89b6068c005405d80ba046a0d9c34d10b104fe11289208197168c75f40b3827e2e5c1a280b3038a032a0d2c61b0c0906061da830480d314c403440e99f0e00fe00b81810ca6193401f804101d101ce039895a83373abc3ec81db11a9062e337843482eb05d425f84cd108905d642184c71515040e1de860b0ae5013e764804f07d9017e42788e90142017a03bc17b0bd9017e0c580770206017c03781750c7a055a02fc4d907fa07f402f418b8206072403b41038206062c037818f0976051c1a68859032f1bfc60c418b8316063e0378c14831712ec0f1407780ee028631b824f06760cfc0e680a104dd01de03b80b483130a5c0c78324814318dc127833f0eb604d4075407781420a0c03b41778976148c02940a180ee1d6c05082070a6e08dc127863702ee0cfa0a4c3b5080101de0a480a100de18f41a6885900ee187c165864280ef01bc3aa83bf183201da0abc34d05950526050810380de0d340818c148143052405b80a1031217b4031861108ea11cc08b8029031e055a0c4c17b0a6e084c0ab417b87c20f3c14b812f06dd028605081498c6e093c0a4833b067e135413b40a180de028408081758c86188c312835f1065028625d81490141055e12682ab0405052631b824f06760cfc0e681e304dd028625d86ff014204040a340a1869a24a453784cf1079026e425857680df028400082eb11d2000403785850135051e3d787b682830f3405e406f80de000405a413b876a0fb204cc1df15fa1334439405f80be136431a809905ad040e08184c9099e20c2099c2f30379047618a8217046d029617d821d059a248c1444099876a12ba047c08f0149001600281f1013101be037811d109e0282098c2170629040e41b84cd14a1015e02b84ff1665034e0a78c5680cb01942bd80d2817715ec017406f80de028447480ba80df01bc09840bb80de00041a68103017504c6000834d06be308a086c5a509ea0f643da4103800202dc0aa40bb86ba02ec3a98bd71239034e45281f880df034c03781430141040631a84d5039503ee2e28140817b0c54109823680df0004069806f014219bc0d985c501f20c52037c06f01a6005431f80a100020c5407c85b10cd213f4280895c80df034c050806f0c6a1df405e85b1002a18fc00085f8817b098411b406f81a6))) (q (q (ReplayFast.packedGroup 6 0x15c4032800702a100ce01e85b10066001c202403385720e54028817d0a1a041a012c84f005e0c5401e801f00062054474816500de0ae415383950c3600cc00380250ae1014644d8849112204ac409403389e60764147803300ca057c28c86e70b5d00f61408571173e0c1a019c1490b29009615c8188803f00bc18a8efd0426088c085809b0179000e0178003109e0052001c02f017a000c0528003006600bc00f8143016a00943b2869502460f1425d861d0c5e0c5477e80fd048208141b9803d00ae0f0c02840578e762cec5eb8b3c807b00f42dd873b159d00f65748997150e3014525403387a2032a012c02f072a007c0018027055a02d4012806f190203c401983bf07660f347e6803d0d52015c29385410a8a15647398e431a72165c15b89c6807b0e547448e7900d615743344033805e007c001806f028603c41ca80b5004e0ab401283a704b600cc37385e9050e03d403380751006015c3544033872a03c401e86a90066015c293806907860d3c2a24069949a266c6028aee807b39c45e08cce804b01bc0a1802504c200f42b88315000e014c09e84e700d102d6017800300de050c15c81730d2a0f1425d82b109f901ae02b8aba80d3054413a889a80af27145c48c0514f900ce59085bb1639000e00f8033000601ac034806f038e0f140e58c9b00ad01a603483951d12016c03783c50169000e017814300de0ae40b983c5000502d60e3859e81672c6c58f406b8066007c0178535079a0304713803c800713f40018143062e08ea001c4c10005016610285428067213c017801f006602cc0ab83c5004a009c0a783bf028601641ca82ad01760c5477e8205027a03f405a80c7080a0a1c06881ed03f206d403585b51d06176472840d18a8a2ecc29381a303662dca063ce851d0e368413a8e750ab2049a05ac17309fa000c26080b4817700cc01780b302ae0f141df814309763bf407e8198816700cc1db806f003e389c693856d0572213c30e822b03fd00ce017814300b2007c18a8225018202cc01980bb1ded00ce0178059062a213c00f80c1080200940a1822501660f1409e8032818314d40ed856c8177182c30483bc816701bc0e382b9072a39c442789b1193607fa02cc203109e016203ace710a7e38c2033ce891cee38bc3488e4080b30ecc00f83bb00b2389c20088e9004a0f1409e802f028600ce25d803280b300bc00f8157007b0ecc0a183bb0ae2349c18a84e7048900ce1ca81870fca3bf407e823b00b63a2473b8e811cde34fc6d1805908ae01d4063868f00ae072c0df868d0b72180200fc02f003e00cc01e85a5028226e2028c48708fa11fa01ec02f017a00bc00f8033007a171c7788657079a26e201ec395006601bc2e38b9f10960ae401e802f0282007a01ec02f028607ac05e80250a6a1dec09c84e700a636841ff814d1bf900ce00f802f11a200cc28a8607024500ce03785b10382086200fc5b1005e081c019801f0d2a048c25d860b0c1218c477e80fd022a02f41de83bf016a00f200fc03311d20e54103801f005e050c059805107da019c1da85c70c3618bc0ac40b582e6120c27e40b3862a3bf4111810b01660344305809d049102ce0c885c68067213c01780330286081c2d880bb00e21f9405983150426089414383ed076a01bc15682b9018202d402940c1872a03047278d3d056a3912059c0bb005e00cc059820702860c54003810300a627543bd80bc8207032c0a180bd072a040c03782b91cea39b47428e3f0abe26c2081c535020503461de80bc817700cc20240b3805e00cc0a182070b62101403887e507fa0efc18a8205044a001c1f683b50166014c27280b5807a12ba059c395016602d473d8e7f1d0a073c69e40b58176091a059c02f02860e5412c80b31dfa034407e824306be02d2060c3950f2239ec73f8e851a7a109c06042478a8e228a019c84f0065090e2438a58806712ec2d8802f02863bf403780fd057219a42f985f5090200ca120c669047705cc39d84fc840f116c20e41c18c5607020eec3cd07f90706334843109fe233453941b98612387a0ccc48706e506262d88152830b01bc078c2b901e105ee55a8b8702ce2e020abc06f038e0ae45e0815682e70e0c1c38a3482af01bc0e388cd14f903c655a8a79170a0c4c078411f84ba333a084ca9d06e226b2078cab506da2702019c26f134900be0c4802f109e0c5411181dc805f00cc0c1802e8057146428b802a805f00bc037884910821f8413e8880805f00cc01780f100de0ae40a985b1038217a46ea82e9023d03c60c48033005e0c541ca84d9037601bc13182b90cbe05441438686805f00cc0c48315040a089401780f1000604240ab80b5816a0a8412640f1800613640dd81b901e2227464d889681e30d3413b402f83120c541028225005e03c4037817d02f605cc2708b4911d60acc590417d86960b2a0bdcb4b16460acc4764165848204f20a9c1730cd1041e7428e4f1c7e39fc0be8e7481e3041c45182b901e20e1c16540f185420a4a017c189062a08941028395006613640dd81b9005e035603785c7038e3a1c0a98da4805f228c01780bb0f61019644d8849113a2264409403380ca00cc1e283fe80cb0c54111821d031207740328033062a062477e8395078a079c1a280f1024618740b2815f050e03520b2c69509760f1408381990566) (ReplayFast.packedGroup 6 0x1374007c01d11d2005c30d800f09f2000c0a1872d0c663bf418a80fd021608144048693050202f44678ef70b8e195c32784bb006e25d422081a1003e02cc39d848108da0224055825d1651007e02d81b8801f000c77e800f003a18cc474861b119e193c063400f803a18cc00b861b021e045c349824b119e3bdc3278491001d007600b801d003e000c42788e9009e18e401e8033010e0f240e381951a11013e00f8efd01fa23a44278017003a00f40a1808700e100f6033801f802e186c00f804f00060c5431c8213007a02dc11b403d862a0814474801d007a071c04c8074807b007c18a8213009e005c01e8236809f013c00b801f003a000c4278efd11d20c5407e820500a20174029809e80bb169477e810b062a069403f86070d2501460e38051158227245c3812b171901460e3805100ba09742c98b8880bb01d41c182d119360a645c44051956a27044c48b84809f050c00fc065015e007c027831500063bf41118639002e169430d805d037602943278aa3200a030200fc0af00ca213c00e80171dfa03f40c98053003e01441c184810e7617ec08440af909e02bc032407f850201fa032c003003a186c2e381c7019218e40328efd062a0814112822300ea0e0c33b805c80cb0194064c01d062a081411281c700ea18a44cc40c7839a008c06840af821a005a03acabb156a0974560401f95262a743cf8aae801f007c00740658da6005a027c13f002f186c00b80650c9a0c5477e8143109e08940858075000618cc02782bd0c6602743494075802e019477e8315044a213c0a1864d0c36000c03a8639009e1d5400a4075803a01944278315044a005c77e80fd040a050c326861b019e3b8c00a819f00e201d4096866f02ed01d603a811300e609740f4407584622c7458b825d1645019600180650c663bdc30d8017000623a477e8143062a042c03284dd0c661a4c00388cf0c9e013c200406b9ef23e8c0d34065802e0c541028efd01fa23a40a1801d00d61bfc032406b897601440358074813f08c4028c74d00a1005e00b8067909e0c5477e821300cd005e0018efd013e005c18a8223023603cc06340a585ea000a04fc01709aa0ff477e810f01e100961ef809e802f000c30d8efd004a23a431980a5119e193c02e80171395029600184d7004b000c42780cb062a089400e8efd040a03f406a80a51302073411c81bb083e18a40128007050e0ce405785e8804b101c06484bb004903561df80648197007477e8117062a084c061c0770d7901960328074814b05ec05285450bee149c2428b1c814b26c412e8b8d15e22f845914071962e2cfc5f5889080cb15145d985271711017e26f8404803b213c474805f003a3bf418a821300ca019c019c0cf0066005200ec065003a032c00180a50c72019400e861b00e23bf4085831501d602de2d283cd137203fc3278c3080e3029400e8003016e0f740388400816f18e477e802301be046c07784b8814b019400e80cb01b6029200ec00301aa050c05b80650186025477e89810002035c00e40f1879e03aa00ec1e70336346c1af801c81af000418a820517de1ec444984cf16e5030e2778262816f019406a81c90006035c0008147018602da06bc003016b000405a40d580060c5410282130446035c77e80d50976037c60740d58002035206dc63d012201cc0ba812102ba16ec09540d78006000418a82050c3e190c0908bef02b9035632185f10c42150c4dd40d18a722f32065c1430219031e31c81bb0971030614085e681330e0c2cf406580be000c04c8065014a0c5477e8213021e18e4000861b13be078c11381ae80cb0c541118213040a02940018099000204bc77e806509761ce40a385430a4e02de11f817e8133017c05284bb0006186c04c8639016e19340d580eb1d920ff205bc00300020c5410280b717de150c293835f112502661a7863d02ba026412e8072817703cc60740b7937602dc10840b5816a190a05bc1670b6e14b44c540b58c42188c1af886e814b0254001409b8b6e14b204ac001182901d65c28ae7170219245ae406b97ce121c1e18ad880d3035c100806791c6036c1548294801b02541e6800c80cb0f3c14b40578132044a024c4d917e500be08b8076803f25d401440038c3600bc00184f3003e01240c580b68093000c30d801f00de19bc1ca8315009202b4303812305720764143864680933bf400f83150446015c0248003030618ec112802f0286186c03782b9072a03f403282870d0e194405e8ec907fa12ec15c823100a101960ec84011d9225bc2024057805e186c001801f072a0c5401984f300de060c15c8057050e07640b080f880af03ec2f440498006007c26c81fd0006007c01784f309b217040b58315044a1d04053806f0572088c10e82051dfa061407e804900a2015c2368d6d07f9015e5b38be115b101465908bd71639012626c875502762fca019c4f31ba9007e0178033109e0c5400f82250006060c03780510286012403982cb18ca044a024c04903d1014601980031dfa051426c84b0807b13640ee4033805e02f4001801f006601bc0c182b9038e054a019c06f0006060c15c8395003e171c0e3802709b2213c74382ad00ca03540b1816b1c010096568873b1591007e14f802f017a000c40a802f00de0ae418a884f054e3bf408a801f11d205941ca80250066)) (q (ReplayFast.packedGroup 6 0x16c3268f050f1a3e4a02dc53b00b602b4234806b81c20162034c96317ae259201cc02100f200dc01c808880bf16040194039801600dc2698084806f002c02380790c360084036853b0072050c18a8055040a181c01780ad006e031402c8be100a30d6c433403792ca00dc49d40398016011c010806d0a76033c0638581016e01f43fe8947180e24ec028805e805f036c01782c3018900ce01a8303013100ae0ea802b019900be12e8962802b251c603893a801f003c7d18dd4801f07cc19c81c51ba9002e03c8015062a085c1148efd01aa037c01980470c360084036800b01a2003c08580e3020a06c421b82590fce194c00380d704f60a74164806b03a1003e068806900f2035400a83150452186c10b800b0aaa3bf406f849d00420c9c0f3811b037606a467f8007001e09fc13d82e3012e1934679802f196e32b46618cc7029a00e2007c1e702b609b4054400b80f2005418a821704523bf406a8205008e0084036853b00d2022406080b7001e24ec5f0800b125d01a604380d480b30d6c42b401581a201e4010853b014a022c058863900b23bf407181f706760cfc09b8015072d016601980d1014a008403c853b0232011c03680b1040a0084022807900b23bf4034830c80b3034c13d835b00b1034e450892712ca05b44a840b78afa02da058c0210a7602c4036804700f2034c2be80dd0c6e1a4c0b4804d1df90376464850116ed011602288f8818b0d6c44d404586b6204a019c079008e186c010806d0ce203540628143062a3bf402680db008a00cc2c380d792b213fc4a840338c360c5431c811d08ee085c102814301ae141421b86510065035e2e381c7192e2674764811f1d1d0116102853b02d208d40fd804514be1602022c639067e0c0c01a80d7008a392206dc96706b6227206bcc6d095a399c107825d0429031606a804700f2008429d80c50b023bf418a804d0202243408d40c581aa18e40238079004201b418a8205010e03143fe889d0586226a06ac04700da1af2069c9590a02251a04cc5c7013103460108079062a01b4023820517de226c1ad8964819f3bf403c40c780420294102806d008e03062a1852712c602de1ad8896814b0c5403c409f8c6e027a04cc1c71cd101f6450857d11cd01e60238021064101663f081bd10ae0afc03e8252808f18cc3e3804680ab033c77e8131016d011e31980a5062a08140918079008e0d6c44482c3110d011e052863300aa135c0108efd062a085c1e280b7024601e4023858706b60262023c63306ca193c18a82291dfa185404e80470a4a016203cc6330246008405280551dfa0c5410b80fd09ae3bdc1e284bb016e027403c89330e7624f204ec63306ca193c1e283151dfa185404e4079804203040dd833d06fe14044a289430b6a01e4334409d820a04743098209076a0272062c31503ce06ec19f8007019903062808930814b135c01080a5018203141e2850101a1031626b80c10042031405240c186a2008405280d3078a03043ae80c681a70d4c3f640d186b62072060c3530fdd015631980210a76015426b812301820f140648118819f032401183250162032e78a869281930c5477e8111021605a434940c18042029429d8233060609c41e280c9018e0d4c06040c98192161c1788e2a81930d6c1a887fe818f14043f740a5814a0d6c1a88820814b1fcc1a9890280ab0814010853b062a029402a835306b6081418a8021018b0f14060c50111fd008e01180b784aa246434940a5814a1f8c10587fe804300841e280210306000c01dc3ff06a600ea04cc50110e5008605b806d00060304010853d013202cc05c84d90c9207f440c40998182026405b4021800601b429e8099004102de0368003015702dc28480b8804302cc17680ab1dce00842d985db015e049440c40c180da000c0628278817f140405b40bd8c9202e205bca0706a621d2059c89706a628aa055c2ed015615e41a98896815f204c1a98978815728c42bc8a2a814b08342cd40a1849e33fa036c06d00060c54102800106be0d745f787f8813f33fc077869280bb0d5402e896d013617aa019c16f055e00ca04cc4d90575022631c831503763c5419f408789aa02162388c0e8017042c005401f86ba007a040c5b70f060e74788407f85d206f2021c3150085014e1af805280870094021860280f70d7c1ae87ea80eb0d7c03d4043862a010c036c001182a12ec0cb831c8087010c18a8154808b16c42ee40438c7a000c1dc40418a1e0bf201fc47301c9006e036808080333d240748495008600648018041064a194c307804506ee2f443e6864d055a30bc61a801b0ca2110c20f8c39176e10a401f8c01031a230414c88b680b7013c3534025804a016c038c02500de0c5431e832100cf297449a824f051a0374183406586aa1d9a02ec35513e9009602e8025031d018e1aa82c080bb0c54276863d1032063c266835503ea2094324881e80b716ac62e402589760092029c35d0fe900d6042803480a340f405f404f8006186c35a403d8b461a1a01bcbe1125d00ce24a80e7059d00be001861b0b2a0952007c00f1709009e031802f004e00ca00ec01d0fdd00ce18a821703a5005e10d8016803f007c26784c30fdd007e49e84c70fe5007625f87ec802f06b4069400f971215f44b24003801e0284001400f803a003c3188ef7003a) (q (ReplayFast.packedGroup 6 0x60c00781d70fdd001e00381830015001e003882a8017001c41588210ec2207c05384ff104100261a5800180120004005800d0f8a27441ad8003122d003e1e28004801b001400580010a020d4c1ad83c5139a000c48a400b800a00040048837078a140441940098306001600280030002087a003c00100dd00161dc8001800a0004003800b062a002410d865100623042005c00700020014005852f011a0c52005c001000a186c00385050006002c009802b0042013400682170052078426e8834801b0014001800700020084015804d0c72013c0b481b6800f001400080091dfa290431c8003001a183418a804d0436001c008800f18ad00461818010800f3d240038f5f0675004614e839d07460764136901503c90036002800900020c5477e8003009a086c008808c80130004002800300160f140094001800a000c0048001001a29043eb80150c9a193c81d87590f1a2b9200ac009001a001400087d71466060477e400180420014001800d14820c0c0048637013e0c5400380150c9e05bc14e8365000100565198181080100060008034801b001400680090c6e000c064800b013a004a006c00b000a000c00980090c6e008407e8015063e20240128ef70976003200ac009000a027c128800b0006004c30d82970296193c232400d86b605c2004c00d000a000c0048143002a0d741af801c802b0c540018efd0216032c000861d0c8500360028009062a3bf4085804d001a005c002800300120c5477e810b019618cc0068a41043600d418180330b8e071c00183151dfa042c065863304aa009c1348e388013001400180191482006c010802b040a08bc00480150002008c00b810f00f601d460a801f012201fc01e4023803600540118005002a187c0008019005608bc10d800300ee007c3214015800a0064520801b001200ac10d822f0186000c1028045002a01641ad802c80130064010800507b616a40018009081d00b63f082ef0379008e05a8057010201ca00dc019000a008400186330036008a015c3150009009649f850112a5008677e800480330014006c00300160034009c05312be0d6c448400d800618cc02a8efd021e032c18a4005801a0014017400f801e053a006c0050019004630b86110c1a14c431c80d90051003e12a8020800b003c00882fb002600140478025044225f443e81ad05220fec41a4005801e004400280248023003c0098011003216ac26c80a3106a25f2008c0130032029c0084019801e00b400c802b005b003c0098025005a0f1443e82ed04f2206429e83bf08be0e3405c402d801e07c4012c00b04d60f1400940218c72203a00cc22112420092009c00f0076060c009822103e2009405540138076060c008c00b04d5003e00c800f09e6004c13180210c7a0c840058603002600440bc80370002026c17c40138042187c0058603000200640098642801f008401b863d0016180c00c8273001e20640218205037a0ba4016803d05f100b601080370c7a003c40c82730086081409940138c7a0c840098062801f003c04a8020801f008400586030c7a0c8400c84bb001e00b4031403786aa1c92010c021003200be4048320804f251c284895080430084013802f00230044033402f804e006401088090a7a02cc01680bd103100b626c8092804f006440480aa8043002c00c818304c9006600c800d801a0c8200cc02100ca0084000802d004e168c01786390032028c09a833f047a05e40e1831c805f008401b835f0f1d009e010861f005e00b400080270c86322c25d805d054a095c32f80bb014500be010802d004e000401782f8806f0d5401040278c2e18dc3ad8389049e14bc480802700e100be60a8041047d00b6010802b8016180a010c00d04f200ac010800d005a168c00c80a3026a2a8c1bf80b317ae14f2016c00d00160992015c00d017d0086015800d001628940258a2b146225e40058a2505e60082015c00d0056012c00682ed015e02cc29e80ed122208b2015c00b07cd009e050833b005a018407b8334804316dc2ef845f13d60f6c490820503ea0afc0948c0c80332974008c24f04b2209c016400f807e0a14008897a801b0f1401d400b801601e430d80210a76003c0068019004e0474282864f09e61bca013cefd020a044418a86370c36324c0b48cff067604dc79c8137095a06743704019801a003c005807900323bf418a8229042e037c01381bb00910066006800f001601e4010853b023218dc23884d3095d00360078637001601e4023802100da14ec00c8143062a3bf408581110192081410b80fd0052020c015800d00d60142015c96512762f84006892e8033003c31b800b00f2011c010806d00323bf404f8315000e00bc0dd833d002a0314015864d03de3e8c136814d03bd00ae036804700a201e431b81bb067a0dfc77e8315040a027c003802100562f8402c402b8c3602b42d680db0b0e00ac46b8874805f01e400c83150452003c77e809f04a201dc005401980f2008429d8019023100563fe8015114100660078079004214ec77e8315013e045c0b4400f801601e4023861b004201b401b86390072050c18a8efd09e6042c088820501fa016c10b800f016e00bc151825502de0cec7af8018801f258c12e896703160954007405b8c7201e4023861b004201b429d805f02d20cec1bf806900a2) (ReplayFast.packedGroup 1 0x10012002c003400180060034000834b000900361a4800080170d0c0004005800a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34056 : (runProg 6 (evenMask 217) (s34056,get4 s34056 0) p34056).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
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
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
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
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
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
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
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
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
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
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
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
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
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
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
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
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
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
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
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
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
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
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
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
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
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
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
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
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h32 h46 h47 h54 h58 h63 h64 h69 h76 h87 h89 h94 h96 h99 h100 h104 h109 h116 h117 h127
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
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
  have u92 := (R u28 Z1394 28)
  have u36 := (R u100 Z1818 100)
  have u111 := (R u47 Z2401 47)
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
  have good : Claims4 f s34056 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4769 u76 76),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u65 Z856 65),Z5384,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R (R u100 (R Z1867 u99 99) 100) u104 104) u116 116),Z6240,(R (R (R u100 (R Z1867 u99 99) 100) u104 104) u116 116),(R (R (R u100 (R Z1867 u99 99) 100) u104 104) u116 116)⟩,⟨(R u121 Z2950 121),Z7460,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z268,(R (R Z4881 u76 76) u109 109),Z268,Z268⟩,⟨Z997,(R Z5504 u117 117),Z997,Z997⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),Z6628,(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,⟨Z3351,(R (R Z7789 u104 104) u116 116),Z3351,Z3351⟩⟩,⟨⟨Z452,(R Z5080 u109 109),Z452,Z452⟩,⟨(R (R Z1229 u87 87) u96 96),(R Z5761 u109 109),(R (R Z1229 u87 87) u96 96),(R (R Z1229 u87 87) u96 96)⟩,⟨(R u63 (R u47 Z2407 47) 63),Z6924,(R u63 (R u47 Z2407 47) 63),(R u63 (R u47 Z2407 47) 63)⟩,Z3729⟩,⟨⟨(R (R Z649 u69 69) u109 109),(R Z5214 u109 109),(R (R Z649 u69 69) u109 109),(R (R Z649 u69 69) u109 109)⟩,⟨(R u32 Z1554 32),Z5855,(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨Z2673,Z7193,Z2673,Z2673⟩,Z4543⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4792 u76 76),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z903,(R Z5404 u117 117),Z903,Z903⟩,⟨(R (R (R Z1923 u69 69) u109 109) u117 117),Z6320,(R (R (R Z1923 u69 69) u109 109) u117 117),(R (R (R Z1923 u69 69) u109 109) u117 117)⟩,⟨(R u57 Z3020 57),Z7492,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z302 7),Z4919,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1047,(R Z5560 u109 109),Z1047,Z1047⟩,⟨(R u47 Z2196 47),(R Z6726 u104 104),(R u47 Z2196 47),(R u47 Z2196 47)⟩,⟨Z3388,(R Z7833 u104 104),Z3388,Z3388⟩⟩,⟨⟨Z491,(R Z5107 u109 109),Z491,Z491⟩,⟨(R (R (R Z1336 u89 89) u92 92) u94 94),(R Z5784 u117 117),(R (R (R Z1336 u89 89) u92 92) u94 94),(R (R (R Z1336 u89 89) u92 92) u94 94)⟩,⟨(R (R Z2505 u104 104) u111 111),Z6955,(R (R Z2505 u104 104) u111 111),(R (R Z2505 u104 104) u111 111)⟩,(R Z3990 u76 76)⟩,⟨⟨Z689,(R Z5273 u117 117),Z689,Z689⟩,⟨(R u32 Z1614 32),(R Z6004 u99 99),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R (R (R Z2744 u54 54) u61 61) u181 181),Z7261,(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z2744 u54 54) u61 61) u181 181)⟩,(R (R Z4634 u109 109) u117 117)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4811 u76 76),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z938,(R Z5427 u117 117),Z938,Z938⟩,⟨Z1975,Z6400,Z1975,Z1975⟩,⟨(R u28 Z3091 28),(R Z7603 u116 116),(R u28 Z3091 28),(R u28 Z3091 28)⟩⟩,⟨⟨(R u7 Z335 7),(R Z5008 u117 117),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1103,Z5584,Z1103,Z1103⟩,⟨Z2246,Z6823,Z2246,Z2246⟩,Z3471⟩,⟨⟨Z545,Z5160,Z545,Z545⟩,⟨(R Z1393 u89 89),(R Z5807 u117 117),(R Z1393 u89 89),(R Z1393 u89 89)⟩,⟨(R (R (R Z2581 u54 54) u58 58) u178 178),(R Z7016 u99 99),(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R (R Z2581 u54 54) u58 58) u178 178)⟩,(R Z4174 u117 117)⟩,⟨⟨(R u47 (R u7 Z725 7) 47),Z5301,(R u47 (R u7 Z725 7) 47),(R u47 (R u7 Z725 7) 47)⟩,⟨Z1717,Z6072,Z1717,Z1717⟩,⟨(R u63 Z2840 63),Z7296,(R u63 Z2840 63),(R u63 Z2840 63)⟩,Z4702⟩⟩,⟨⟨⟨Z141,(R Z4863 u76 76),Z141,Z141⟩,⟨(R u28 Z975 28),Z5479,(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R Z2052 u36 36),(R Z6488 u116 116),(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R u126 (R Z3210 u94 94) 126),Z7722,(R u126 (R Z3210 u94 94) 126),(R u126 (R Z3210 u94 94) 126)⟩⟩,⟨⟨(R Z386 u104 104),Z5045,(R Z386 u104 104),(R Z386 u104 104)⟩,⟨(R u7 Z1145 7),Z5736,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2280,Z6892,Z2280,Z2280⟩,Z3613⟩,⟨⟨Z564,Z5184,Z564,Z564⟩,⟨(R u28 Z1414 28),(R Z5829 u109 109),(R u28 Z1414 28),(R u28 Z1414 28)⟩,⟨Z2629,(R Z7077 u104 104),Z2629,Z2629⟩,Z4287⟩,⟨⟨Z799,Z5338,Z799,Z799⟩,⟨(R u100 Z1753 100),(R Z6152 u104 104),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨Z2908,(R (R Z7390 u104 104) u116 116),Z2908,Z2908⟩,(R Z4749 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4777 u76 76),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z877,(R Z5390 u109 109),Z877,Z877⟩,⟨Z1871,Z6260,Z1871,Z1871⟩,⟨(R u121 Z2955 121),(R (R Z7469 u99 99) u104 104),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z284,(R Z4886 u76 76),Z284,Z284⟩,⟨(R (R Z1018 u92 92) u116 116),Z5540,(R (R Z1018 u92 92) u116 116),(R (R Z1018 u92 92) u116 116)⟩,⟨Z2164,(R Z6652 u99 99),Z2164,Z2164⟩,⟨Z3357,(R Z7796 u116 116),Z3357,Z3357⟩⟩,⟨⟨Z461,(R Z5084 u117 117),Z461,Z461⟩,⟨(R (R Z1233 u87 87) u96 96),Z5768,(R (R Z1233 u87 87) u96 96),(R (R Z1233 u87 87) u96 96)⟩,⟨(R u63 (R u47 Z2413 47) 63),Z6928,(R u63 (R u47 Z2413 47) 63),(R u63 (R u47 Z2413 47) 63)⟩,Z3757⟩,⟨⟨Z653,Z5220,Z653,Z653⟩,⟨(R u63 Z1566 63),(R Z5864 u117 117),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨Z2681,(R Z7200 u116 116),Z2681,Z2681⟩,Z4571⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4796 u76 76),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z907,Z5409,Z907,Z907⟩,⟨Z1931,(R Z6344 u116 116),Z1931,Z1931⟩,⟨(R u63 (R u57 Z3030 57) 63),Z7518,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R u7 Z310 7),Z4946,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R (R (R Z1072 u69 69) u87 87) u117 117),(R Z5564 u109 109),(R (R (R Z1072 u69 69) u87 87) u117 117),(R (R (R Z1072 u69 69) u87 87) u117 117)⟩,⟨(R u47 Z2207 47),Z6748,(R u47 Z2207 47),(R u47 Z2207 47)⟩,⟨Z3422,(R Z7851 u116 116),Z3422,Z3422⟩⟩,⟨⟨Z514,(R Z5140 u109 109),Z514,Z514⟩,⟨(R u28 Z1346 28),(R Z5791 u109 109),(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨(R u57 Z2512 57),(R Z6977 u104 104),(R u57 Z2512 57),(R u57 Z2512 57)⟩,(R Z4026 u76 76)⟩,⟨⟨(R Z703 u94 94),Z5278,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u1 Z1663 1),(R Z6024 u116 116),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u126 Z2815 126),(R Z7267 u104 104),(R u126 Z2815 126),(R u126 Z2815 126)⟩,(R Z4642 u109 109)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4824 u76 76),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z943,Z5457,Z943,Z943⟩,⟨(R u7 Z1984 7),Z6420,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R Z3121 u92 92) u116 116),Z7659,(R (R Z3121 u92 92) u116 116),(R (R Z3121 u92 92) u116 116)⟩⟩,⟨⟨(R u7 Z339 7),Z5016,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1114,Z5715,Z1114,Z1114⟩,⟨Z2254,Z6852,Z2254,Z2254⟩,Z3501⟩,⟨⟨Z550,(R Z5165 u109 109),Z550,Z550⟩,⟨(R u32 (R u28 Z1399 28) 32),(R Z5812 u117 117),(R u32 (R u28 Z1399 28) 32),(R u32 (R u28 Z1399 28) 32)⟩,⟨Z2605,Z7026,Z2605,Z2605⟩,(R Z4222 u109 109)⟩,⟨⟨(R u71 Z742 71),Z5310,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1734 u36 36),Z6100,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R (R Z2874 u87 87) u117 117),(R Z7302 u104 104),(R (R Z2874 u87 87) u117 117),(R (R Z2874 u87 87) u117 117)⟩,(R Z4715 u117 117)⟩⟩,⟨⟨⟨(R Z164 u36 36),(R (R Z4868 u76 76) u109 109),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R u28 Z979 28),(R Z5485 u109 109),(R u28 Z979 28),(R u28 Z979 28)⟩,⟨Z2083,Z6512,Z2083,Z2083⟩,⟨(R (R (R u63 (R Z3233 u61 61) 63) u64 64) u191 191),(R Z7732 u116 116),(R (R (R u63 (R Z3233 u61 61) 63) u64 64) u191 191),(R (R (R u63 (R Z3233 u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨(R u1 Z398 1),(R Z5051 u117 117),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1182,(R Z5743 u117 117),Z1182,Z1182⟩,⟨(R u47 Z2306 47),(R Z6896 u104 104),(R u47 Z2306 47),(R u47 Z2306 47)⟩,Z3644⟩,⟨⟨Z605,Z5193,Z605,Z605⟩,⟨Z1461,(R Z5835 u109 109),Z1461,Z1461⟩,⟨Z2652,(R Z7088 u99 99),Z2652,Z2652⟩,Z4303⟩,⟨⟨(R Z808 u96 96),(R Z5369 u117 117),(R Z808 u96 96),(R Z808 u96 96)⟩,⟨Z1757,Z6180,Z1757,Z1757⟩,⟨(R (R Z2927 u104 104) u116 116),Z7435,(R (R Z2927 u104 104) u116 116),(R (R Z2927 u104 104) u116 116)⟩,(R Z4754 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4781 u76 76),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z888,(R Z5394 u109 109),Z888,Z888⟩,⟨Z1888,(R Z6276 u104 104),Z1888,Z1888⟩,⟨(R u121 Z2961 121),(R Z7474 u104 104),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z291,(R Z4892 u76 76),Z291,Z291⟩,⟨(R (R Z1022 u92 92) u116 116),(R Z5547 u117 117),(R (R Z1022 u92 92) u116 116),(R (R Z1022 u92 92) u116 116)⟩,⟨Z2177,(R (R Z6684 u104 104) u116 116),Z2177,Z2177⟩,⟨Z3375,(R (R Z7818 u99 99) u104 104),Z3375,Z3375⟩⟩,⟨⟨Z483,Z5091,Z483,Z483⟩,⟨(R u57 Z1245 57),Z5772,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u47 Z2463 47),Z6937,(R u47 Z2463 47),(R u47 Z2463 47)⟩,Z3823⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),(R Z5260 u109 109),(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨Z1591,Z5964,Z1591,Z1591⟩,⟨(R Z2691 u36 36),(R Z7236 u116 116),(R Z2691 u36 36),(R Z2691 u36 36)⟩,(R Z4590 u109 109)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4803 u76 76),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z911,Z5415,Z911,Z911⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),Z6360,(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,⟨(R u121 Z3047 121),Z7538,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u71 Z319 71),Z4952,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1076,(R Z5573 u117 117),Z1076,Z1076⟩,⟨(R (R Z2237 u99 99) u111 111),Z6760,(R (R Z2237 u99 99) u111 111),(R (R Z2237 u99 99) u111 111)⟩,Z3428⟩,⟨⟨Z519,Z5148,Z519,Z519⟩,⟨Z1384,Z5796,Z1384,Z1384⟩,⟨(R u121 Z2541 121),Z6986,(R u121 Z2541 121),(R u121 Z2541 121)⟩,(R (R Z4035 u76 76) u117 117)⟩,⟨⟨(R u7 Z710 7),(R Z5287 u109 109),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u1 Z1678 1),Z6036,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2825,(R (R Z7276 u99 99) u116 116),Z2825,Z2825⟩,Z4655⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4853 u76 76),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z958,Z5466,Z958,Z958⟩,⟨(R u47 (R u7 Z1992 7) 47),Z6448,(R u47 (R u7 Z1992 7) 47),(R u47 (R u7 Z1992 7) 47)⟩,⟨(R u126 Z3197 126),Z7704,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u7 Z343 7),(R Z5031 u109 109),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1127 u94 94),Z5723,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R Z2267 u36 36),(R Z6879 u116 116),(R Z2267 u36 36),(R Z2267 u36 36)⟩,Z3519⟩,⟨⟨(R u28 Z554 28),(R Z5170 u109 109),(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R u32 (R u28 Z1405 28) 32),(R (R Z5819 u109 109) u117 117),(R u32 (R u28 Z1405 28) 32),(R u32 (R u28 Z1405 28) 32)⟩,⟨Z2611,Z7038,Z2611,Z2611⟩,(R Z4239 u117 117)⟩,⟨⟨Z758,Z5320,Z758,Z758⟩,⟨(R u100 Z1741 100),Z6116,(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨Z2878,Z7314,Z2878,Z2878⟩,(R Z4736 u76 76)⟩⟩,⟨⟨⟨(R u100 Z183 100),(R (R Z4872 u76 76) u117 117),(R u100 Z183 100),(R u100 Z183 100)⟩,⟨Z983,Z5491,Z983,Z983⟩,⟨(R u121 Z2112 121),Z6572,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R (R Z3315 u96 96) u127 127),Z7775,(R (R Z3315 u96 96) u127 127),(R (R Z3315 u96 96) u127 127)⟩⟩,⟨⟨(R u65 Z418 65),Z5062,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1195,Z5750,Z1195,Z1195⟩,⟨(R u126 Z2388 126),Z6906,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3651⟩,⟨⟨Z618,(R Z5200 u109 109),Z618,Z618⟩,⟨(R (R (R Z1471 u30 30) u61 61) u157 157),Z5841,(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z1471 u30 30) u61 61) u157 157)⟩,⟨(R (R Z2662 u99 99) u116 116),(R (R Z7165 u104 104) u116 116),(R (R Z2662 u99 99) u116 116),(R (R Z2662 u99 99) u116 116)⟩,Z4362⟩,⟨⟨(R u1 Z814 1),Z5375,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1787 u36 36),Z6200,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u57 Z2939 57),(R Z7439 u104 104),(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R (R Z4760 u76 76) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4788 u76 76),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z897,(R Z5399 u117 117),Z897,Z897⟩,⟨(R (R Z1919 u69 69) u109 109),Z6300,(R (R Z1919 u69 69) u109 109),(R (R Z1919 u69 69) u109 109)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7482 u104 104),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R Z295 u69 69),(R (R Z4898 u76 76) u117 117),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1032,(R Z5555 u117 117),Z1032,Z1032⟩,⟨Z2187,Z6713,Z2187,Z2187⟩,⟨Z3382,(R (R (R Z7825 u99 99) u104 104) u116 116),Z3382,Z3382⟩⟩,⟨⟨(R Z487 u76 76),Z5096,(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R u28 Z1290 28),(R Z5779 u117 117),(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨Z2499,Z6942,Z2499,Z2499⟩,Z3868⟩,⟨⟨Z679,Z5265,Z679,Z679⟩,⟨(R (R (R Z1604 u87 87) u96 96) u127 127),Z5980,(R (R (R Z1604 u87 87) u96 96) u127 127),(R (R (R Z1604 u87 87) u96 96) u127 127)⟩,⟨Z2738,Z7244,Z2738,Z2738⟩,(R Z4606 u117 117)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4807 u76 76),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z915,(R Z5423 u109 109),Z915,Z915⟩,⟨(R Z1971 u104 104),Z6380,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u121 Z3060 121),Z7587,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4975 u117 117),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),Z5578,(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨(R (R Z2241 u99 99) u111 111),Z6784,(R (R Z2241 u99 99) u111 111),(R (R Z2241 u99 99) u111 111)⟩,Z3445⟩,⟨⟨(R Z540 u76 76),Z5154,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R (R Z1388 u89 89) u92 92),Z5800,(R (R Z1388 u89 89) u92 92),(R (R Z1388 u89 89) u92 92)⟩,⟨(R Z2556 u117 117),(R Z7002 u99 99),(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z4103⟩,⟨⟨(R u7 Z719 7),(R Z5294 u117 117),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1703 65),Z6052,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2832,(R Z7286 u104 104),Z2832,Z2832⟩,Z4666⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4859 u76 76),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z969 u87 87),Z5471,(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R u47 (R u7 Z1997 7) 47),(R Z6468 u99 99),(R u47 (R u7 Z1997 7) 47),(R u47 (R u7 Z1997 7) 47)⟩,⟨(R u126 Z3202 126),(R (R Z7716 u99 99) u116 116),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u71 Z363 71),Z5040,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u7 Z1137 7),(R Z5730 u109 109),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u100 Z2273 100),Z6887,(R u100 Z2273 100),(R u100 Z2273 100)⟩,Z3545⟩,⟨⟨Z559,Z5176,Z559,Z559⟩,⟨(R u28 Z1410 28),(R (R Z5824 u109 109) u117 117),(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨Z2619,Z7069,Z2619,Z2619⟩,Z4275⟩,⟨⟨Z776,Z5325,Z776,Z776⟩,⟨(R u100 Z1749 100),Z6136,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨Z2897,(R Z7348 u104 104),Z2897,Z2897⟩,(R Z4745 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4877 u76 76) u109 109),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u28 Z987 28),Z5497,(R u28 Z987 28),(R u28 Z987 28)⟩,⟨(R u121 Z2125 121),(R Z6596 u116 116),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3322,(R Z7781 u99 99),Z3322,Z3322⟩⟩,⟨⟨(R u65 Z431 65),Z5071,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1220,Z5756,Z1220,Z1220⟩,⟨(R u126 Z2394 126),(R Z6915 u116 116),(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3690⟩,⟨⟨Z625,Z5206,Z625,Z625⟩,⟨(R (R Z1496 u89 89) u94 94),(R Z5847 u117 117),(R (R Z1496 u89 89) u94 94),(R (R Z1496 u89 89) u94 94)⟩,⟨Z2667,Z7184,Z2667,Z2667⟩,Z4526⟩,⟨⟨(R u65 Z843 65),Z5379,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1791,(R Z6216 u104 104),Z1791,Z1791⟩,⟨(R u57 Z2946 57),Z7453,(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R (R Z4764 u76 76) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4773 u76 76),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z859 u89 89),(R Z5386 u117 117),(R Z859 u89 89),(R Z859 u89 89)⟩,⟨(R (R u100 (R Z1868 u99 99) 100) u116 116),Z6244,(R (R u100 (R Z1868 u99 99) 100) u116 116),(R (R u100 (R Z1868 u99 99) 100) u116 116)⟩,⟨(R u121 Z2951 121),(R Z7461 u99 99),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z269,(R Z4883 u76 76),Z269,Z269⟩,⟨Z999,Z5506,Z999,Z999⟩,⟨(R (R Z2160 u58 58) u170 170),(R Z6632 u99 99),(R (R Z2160 u58 58) u170 170),(R (R Z2160 u58 58) u170 170)⟩,⟨Z3352,(R Z7790 u104 104),Z3352,Z3352⟩⟩,⟨⟨Z453,Z5081,Z453,Z453⟩,⟨(R (R Z1230 u87 87) u96 96),(R Z5763 u109 109),(R (R Z1230 u87 87) u96 96),(R (R Z1230 u87 87) u96 96)⟩,⟨(R u47 Z2408 47),(R Z6925 u99 99),(R u47 Z2408 47),(R u47 Z2408 47)⟩,Z3732⟩,⟨⟨(R (R Z650 u69 69) u109 109),Z5215,(R (R Z650 u69 69) u109 109),(R (R Z650 u69 69) u109 109)⟩,⟨(R u63 (R u32 Z1557 32) 63),(R Z5857 u117 117),(R u63 (R u32 Z1557 32) 63),(R u63 (R u32 Z1557 32) 63)⟩,⟨Z2675,(R Z7195 u99 99),Z2675,Z2675⟩,(R Z4559 u109 109)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4793 u76 76),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z904,Z5405,Z904,Z904⟩,⟨Z1924,(R Z6324 u99 99),Z1924,Z1924⟩,⟨(R u57 Z3021 57),Z7497,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u7 Z305 7),Z4921,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1049,(R Z5561 u109 109),Z1049,Z1049⟩,⟨Z2198,Z6731,Z2198,Z2198⟩,⟨Z3390,(R (R Z7835 u104 104) u116 116),Z3390,Z3390⟩⟩,⟨⟨(R Z492 u76 76),Z5108,(R Z492 u76 76),(R Z492 u76 76)⟩,⟨(R (R (R Z1337 u89 89) u92 92) u94 94),Z5786,(R (R (R Z1337 u89 89) u92 92) u94 94),(R (R (R Z1337 u89 89) u92 92) u94 94)⟩,⟨(R Z2506 u104 104),Z6965,(R Z2506 u104 104),(R Z2506 u104 104)⟩,(R Z4014 u76 76)⟩,⟨⟨(R Z699 u94 94),Z5274,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u32 (R u28 Z1623 28) 32),Z6008,(R u32 (R u28 Z1623 28) 32),(R u32 (R u28 Z1623 28) 32)⟩,⟨(R u126 Z2809 126),(R Z7263 u116 116),(R u126 Z2809 126),(R u126 Z2809 126)⟩,(R (R Z4635 u109 109) u117 117)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4816 u76 76),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z940,Z5429,Z940,Z940⟩,⟨(R Z1976 u104 104),Z6404,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R (R (R Z3092 u58 58) u64 64) u188 188),(R Z7653 u99 99),(R (R (R Z3092 u58 58) u64 64) u188 188),(R (R (R Z3092 u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u7 Z336 7),Z5009,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1105,Z5708,Z1105,Z1105⟩,⟨Z2248,(R Z6832 u99 99),Z2248,Z2248⟩,Z3472⟩,⟨⟨Z547,(R Z5161 u117 117),Z547,Z547⟩,⟨(R u32 (R u28 Z1395 28) 32),Z5808,(R u32 (R u28 Z1395 28) 32),(R u32 (R u28 Z1395 28) 32)⟩,⟨(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R Z7017 u99 99) u104 104),(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R (R Z2582 u54 54) u58 58) u178 178)⟩,Z4182⟩,⟨⟨(R u71 Z733 71),Z5304,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1729,(R Z6076 u99 99),Z1729,Z1729⟩,⟨Z2848,Z7298,Z2848,Z2848⟩,Z4703⟩⟩,⟨⟨⟨Z158,(R (R Z4864 u76 76) u117 117),Z158,Z158⟩,⟨Z976,(R Z5481 u109 109),Z976,Z976⟩,⟨(R Z2053 u36 36),Z6492,(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R u63 (R u47 Z3228 47) 63),(R (R Z7725 u104 104) u116 116),(R u63 (R u47 Z3228 47) 63),(R u63 (R u47 Z3228 47) 63)⟩⟩,⟨⟨Z387,(R Z5047 u117 117),Z387,Z387⟩,⟨(R u7 Z1146 7),Z5738,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u100 Z2282 100),Z6893,(R u100 Z2282 100),(R u100 Z2282 100)⟩,Z3633⟩,⟨⟨(R u28 Z565 28),Z5185,(R u28 Z565 28),(R u28 Z565 28)⟩,⟨Z1447,(R Z5830 u109 109),Z1447,Z1447⟩,⟨Z2632,Z7078,Z2632,Z2632⟩,Z4291⟩,⟨⟨(R (R Z805 u76 76) u96 96),Z5364,(R (R Z805 u76 76) u96 96),(R (R Z805 u76 76) u96 96)⟩,⟨(R u100 Z1754 100),Z6168,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨Z2913,(R Z7393 u116 116),Z2913,Z2913⟩,(R Z4751 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4778 u76 76),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z879,(R Z5391 u109 109),Z879,Z879⟩,⟨Z1877,Z6264,Z1877,Z1877⟩,⟨(R u121 Z2956 121),(R Z7470 u99 99),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z288,(R Z4887 u76 76),Z288,Z288⟩,⟨(R Z1019 u116 116),Z5542,(R Z1019 u116 116),(R Z1019 u116 116)⟩,⟨Z2166,(R Z6656 u104 104),Z2166,Z2166⟩,⟨Z3359,(R (R Z7801 u99 99) u116 116),Z3359,Z3359⟩⟩,⟨⟨Z472,Z5085,Z472,Z472⟩,⟨(R u57 Z1239 57),Z5769,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u47 Z2423 47),Z6931,(R u47 Z2423 47),(R u47 Z2423 47)⟩,Z3794⟩,⟨⟨Z654,Z5229,Z654,Z654⟩,⟨(R u63 Z1568 63),Z5866,(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨Z2684,Z7201,Z2684,Z2684⟩,(R Z4574 u117 117)⟩⟩,⟨⟨⟨Z35,(R Z4797 u76 76),Z35,Z35⟩,⟨Z908,Z5410,Z908,Z908⟩,⟨Z1937,Z6348,Z1937,Z1937⟩,⟨(R u63 (R u57 Z3031 57) 63),(R Z7520 u116 116),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u7 Z314 7),Z4947,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R (R (R Z1073 u69 69) u87 87) u117 117),Z5566,(R (R (R Z1073 u69 69) u87 87) u117 117),(R (R (R Z1073 u69 69) u87 87) u117 117)⟩,⟨Z2219,Z6749,Z2219,Z2219⟩,Z3424⟩,⟨⟨Z515,Z5141,Z515,Z515⟩,⟨(R u28 Z1347 28),(R (R Z5792 u109 109) u117 117),(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨(R u57 Z2518 57),(R Z6980 u116 116),(R u57 Z2518 57),(R u57 Z2518 57)⟩,(R Z4030 u76 76)⟩,⟨⟨(R Z704 u94 94),(R Z5281 u117 117),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R u1 Z1672 1),Z6028,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u126 Z2816 126),(R Z7270 u116 116),(R u126 Z2816 126),(R u126 Z2816 126)⟩,(R Z4643 u109 109)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4849 u76 76),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z945,Z5459,Z945,Z945⟩,⟨(R u47 (R u7 Z1986 7) 47),(R Z6424 u99 99),(R u47 (R u7 Z1986 7) 47),(R u47 (R u7 Z1986 7) 47)⟩,⟨(R (R Z3123 u92 92) u116 116),(R Z7673 u104 104),(R (R Z3123 u92 92) u116 116),(R (R Z3123 u92 92) u116 116)⟩⟩,⟨⟨(R u7 Z340 7),(R Z5017 u117 117),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1123 u94 94),(R Z5717 u109 109),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2255,Z6857,Z2255,Z2255⟩,Z3503⟩,⟨⟨Z551,(R Z5166 u109 109),Z551,Z551⟩,⟨(R u32 (R u28 Z1400 28) 32),Z5814,(R u32 (R u28 Z1400 28) 32),(R u32 (R u28 Z1400 28) 32)⟩,⟨(R Z2607 u116 116),(R Z7027 u104 104),(R Z2607 u116 116),(R Z2607 u116 116)⟩,Z4226⟩,⟨⟨(R u71 Z745 71),Z5317,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1735 u36 36),Z6104,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R (R (R Z2875 u87 87) u117 117) u127 127),Z7303,(R (R (R Z2875 u87 87) u117 117) u127 127),(R (R (R Z2875 u87 87) u117 117) u127 127)⟩,(R Z4733 u76 76)⟩⟩,⟨⟨⟨(R Z165 u36 36),(R Z4869 u76 76),(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z980,(R Z5486 u109 109),Z980,Z980⟩,⟨(R u57 Z2086 57),(R Z6516 u104 104),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 Z3301 126),(R Z7769 u99 99),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨(R u1 Z404 1),(R Z5052 u117 117),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1186,Z5744,Z1186,Z1186⟩,⟨(R u47 Z2310 47),Z6897,(R u47 Z2310 47),(R u47 Z2310 47)⟩,Z3645⟩,⟨⟨Z606,Z5197,Z606,Z606⟩,⟨Z1464,Z5838,Z1464,Z1464⟩,⟨Z2657,(R Z7090 u104 104),Z2657,Z2657⟩,Z4306⟩,⟨⟨(R (R Z809 u76 76) u96 96),Z5371,(R (R Z809 u76 76) u96 96),(R (R Z809 u76 76) u96 96)⟩,⟨Z1758,Z6184,Z1758,Z1758⟩,⟨(R Z2928 u104 104),Z7436,(R Z2928 u104 104),(R Z2928 u104 104)⟩,(R Z4757 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4782 u76 76),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z892,(R Z5395 u109 109),Z892,Z892⟩,⟨Z1893,(R Z6288 u116 116),Z1893,Z1893⟩,⟨(R u121 (R Z2964 u89 89) 121),Z7478,(R u121 (R Z2964 u89 89) 121),(R u121 (R Z2964 u89 89) 121)⟩⟩,⟨⟨Z292,(R (R Z4894 u76 76) u117 117),Z292,Z292⟩,⟨Z1023,Z5549,Z1023,Z1023⟩,⟨Z2183,(R Z6688 u104 104),Z2183,Z2183⟩,⟨Z3376,(R (R Z7821 u99 99) u116 116),Z3376,Z3376⟩⟩,⟨⟨Z484,Z5092,Z484,Z484⟩,⟨(R u57 Z1248 57),(R Z5775 u117 117),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2472,(R Z6939 u99 99),Z2472,Z2472⟩,Z3824⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),Z5261,(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨(R (R Z1600 u87 87) u96 96),Z5968,(R (R Z1600 u87 87) u96 96),(R (R Z1600 u87 87) u96 96)⟩,⟨Z2731,Z7240,Z2731,Z2731⟩,Z4594⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4804 u76 76),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z912,Z5420,Z912,Z912⟩,⟨Z1955,Z6368,Z1955,Z1955⟩,⟨(R u121 Z3048 121),Z7553,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4962 u117 117),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1077,Z5574,Z1077,Z1077⟩,⟨(R Z2238 u111 111),(R Z6762 u116 116),(R Z2238 u111 111),(R Z2238 u111 111)⟩,Z3430⟩,⟨⟨Z531,Z5150,Z531,Z531⟩,⟨Z1385,Z5797,Z1385,Z1385⟩,⟨(R u121 Z2542 121),(R Z6987 u104 104),(R u121 Z2542 121),(R u121 Z2542 121)⟩,(R Z4038 u76 76)⟩,⟨⟨(R u7 Z713 7),(R (R Z5288 u109 109) u117 117),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1692 65),Z6040,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2826,(R Z7278 u104 104),Z2826,Z2826⟩,(R Z4658 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4854 u76 76),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z964 u87 87),Z5467,(R Z964 u87 87),(R Z964 u87 87)⟩,⟨(R u7 Z1993 7),Z6452,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 Z3198 126),(R Z7705 u99 99),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z5032 u109 109) u117 117),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1128 u94 94),(R Z5725 u109 109),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2269,Z6884,Z2269,Z2269⟩,Z3521⟩,⟨⟨(R u28 Z556 28),Z5172,(R u28 Z556 28),(R u28 Z556 28)⟩,⟨(R u32 (R u28 Z1406 28) 32),(R Z5820 u109 109),(R u32 (R u28 Z1406 28) 32),(R u32 (R u28 Z1406 28) 32)⟩,⟨(R Z2612 u116 116),(R Z7051 u116 116),(R Z2612 u116 116),(R Z2612 u116 116)⟩,Z4243⟩,⟨⟨(R u32 Z770 32),Z5321,(R u32 Z770 32),(R u32 Z770 32)⟩,⟨Z1743,Z6120,Z1743,Z1743⟩,⟨Z2884,Z7316,Z2884,Z2884⟩,(R Z4740 u76 76)⟩⟩,⟨⟨⟨(R Z188 u76 76),(R Z4873 u76 76),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R u28 Z984 28),Z5492,(R u28 Z984 28),(R u28 Z984 28)⟩,⟨(R u121 Z2117 121),(R Z6576 u99 99),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3318,(R Z7776 u99 99),Z3318,Z3318⟩⟩,⟨⟨(R u65 Z422 65),Z5064,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u32 Z1197 32),(R Z5753 u109 109),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨(R u126 Z2390 126),Z6909,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3661⟩,⟨⟨Z620,Z5201,Z620,Z620⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),(R Z5843 u117 117),(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨(R (R Z2663 u99 99) u116 116),(R Z7168 u116 116),(R (R Z2663 u99 99) u116 116),(R (R Z2663 u99 99) u116 116)⟩,Z4393⟩,⟨⟨(R u1 Z817 1),Z5376,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1788 u36 36),Z6204,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u57 Z2940 57),Z7440,(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R Z4761 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4789 u76 76),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z899,Z5400,Z899,Z899⟩,⟨(R (R Z1920 u69 69) u117 117),Z6304,(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z7484 u116 116),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R Z296 u69 69),(R (R Z4899 u76 76) u117 117),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1038,Z5556,Z1038,Z1038⟩,⟨Z2188,Z6719,Z2188,Z2188⟩,⟨Z3384,(R (R Z7826 u99 99) u104 104),Z3384,Z3384⟩⟩,⟨⟨(R Z488 u76 76),Z5097,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u28 Z1291 28),Z5780,(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨(R (R Z2501 u104 104) u111 111),(R Z6944 u116 116),(R (R Z2501 u104 104) u111 111),(R (R Z2501 u104 104) u111 111)⟩,(R Z3978 u76 76)⟩,⟨⟨Z680,Z5266,Z680,Z680⟩,⟨(R (R Z1605 u87 87) u127 127),Z5984,(R (R Z1605 u87 87) u127 127),(R (R Z1605 u87 87) u127 127)⟩,⟨(R (R (R Z2740 u54 54) u61 61) u181 181),(R Z7246 u116 116),(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z2740 u54 54) u61 61) u181 181)⟩,(R Z4622 u109 109)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4808 u76 76),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z916,Z5424,Z916,Z916⟩,⟨(R Z1972 u104 104),(R Z6384 u104 104),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R Z3069 u127 127),Z7597,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R u71 Z331 71),Z5003,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),Z5579,(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨Z2242,Z6789,Z2242,Z2242⟩,Z3446⟩,⟨⟨(R Z541 u76 76),Z5155,(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R (R Z1389 u89 89) u92 92),Z5802,(R (R Z1389 u89 89) u92 92),(R (R Z1389 u89 89) u92 92)⟩,⟨Z2560,Z7003,Z2560,Z2560⟩,(R Z4107 u117 117)⟩,⟨⟨(R u47 (R u7 Z720 7) 47),Z5295,(R u47 (R u7 Z720 7) 47),(R u47 (R u7 Z720 7) 47)⟩,⟨(R u65 Z1704 65),Z6056,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u63 Z2836 63),(R Z7288 u116 116),(R u63 Z2836 63),(R u63 Z2836 63)⟩,(R Z4679 u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4860 u76 76) u109 109),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z970,(R Z5473 u109 109),Z970,Z970⟩,⟨(R u71 Z2019 71),Z6472,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 Z3204 126),(R Z7717 u99 99),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u71 Z365 71),Z5042,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u7 Z1139 7),Z5733,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2274,Z6888,Z2274,Z2274⟩,Z3547⟩,⟨⟨(R u28 Z560 28),Z5178,(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R u32 (R u28 Z1411 28) 32),(R Z5825 u109 109),(R u32 (R u28 Z1411 28) 32),(R u32 (R u28 Z1411 28) 32)⟩,⟨Z2620,Z7071,Z2620,Z2620⟩,(R Z4282 u109 109)⟩,⟨⟨(R u32 Z777 32),(R Z5332 u109 109),(R u32 Z777 32),(R u32 Z777 32)⟩,⟨(R u100 Z1750 100),Z6140,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R (R (R Z2899 u54 54) u64 64) u184 184),Z7362,(R (R (R Z2899 u54 54) u64 64) u184 184),(R (R (R Z2899 u54 54) u64 64) u184 184)⟩,(R Z4746 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4878 u76 76) u109 109),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u28 Z988 28),(R Z5499 u117 117),(R u28 Z988 28),(R u28 Z988 28)⟩,⟨(R Z2131 u109 109),Z6600,(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨Z3325,Z7783,Z3325,Z3325⟩⟩,⟨⟨(R Z436 u89 89),Z5073,(R Z436 u89 89),(R Z436 u89 89)⟩,⟨Z1221,(R Z5757 u117 117),Z1221,Z1221⟩,⟨(R Z2396 u109 109),Z6917,(R Z2396 u109 109),(R Z2396 u109 109)⟩,Z3691⟩,⟨⟨Z628,Z5208,Z628,Z628⟩,⟨(R Z1497 u94 94),(R Z5848 u117 117),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2668,(R Z7186 u116 116),Z2668,Z2668⟩,Z4531⟩,⟨⟨(R u65 Z847 65),Z5380,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u100 Z1859 100),(R Z6228 u116 116),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u57 Z2947 57),(R Z7456 u104 104),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4765 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4774 u76 76),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z864,Z5387,Z864,Z864⟩,⟨(R (R (R u100 (R Z1869 u99 99) 100) u104 104) u116 116),Z6248,(R (R (R u100 (R Z1869 u99 99) 100) u104 104) u116 116),(R (R (R u100 (R Z1869 u99 99) 100) u104 104) u116 116)⟩,⟨(R u121 Z2952 121),(R Z7463 u104 104),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z270,(R Z4884 u76 76),Z270,Z270⟩,⟨Z1002,(R Z5534 u109 109),Z1002,Z1002⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R Z6636 u99 99) u104 104),(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,⟨Z3353,(R Z7792 u116 116),Z3353,Z3353⟩⟩,⟨⟨Z456,Z5082,Z456,Z456⟩,⟨(R Z1231 u87 87),(R (R Z5764 u109 109) u117 117),(R Z1231 u87 87),(R Z1231 u87 87)⟩,⟨(R u63 (R u47 Z2409 47) 63),Z6926,(R u63 (R u47 Z2409 47) 63),(R u63 (R u47 Z2409 47) 63)⟩,Z3754⟩,⟨⟨(R (R Z651 u69 69) u109 109),Z5216,(R (R Z651 u69 69) u109 109),(R (R Z651 u69 69) u109 109)⟩,⟨(R u32 Z1558 32),(R Z5858 u117 117),(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨Z2677,(R Z7197 u104 104),Z2677,Z2677⟩,Z4562⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4794 u76 76),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z905,Z5406,Z905,Z905⟩,⟨Z1925,Z6328,Z1925,Z1925⟩,⟨(R u57 Z3022 57),Z7506,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z308 7),Z4927,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1054,(R (R Z5562 u109 109) u117 117),Z1054,Z1054⟩,⟨(R u47 Z2200 47),Z6733,(R u47 Z2200 47),(R u47 Z2200 47)⟩,⟨Z3412,(R Z7838 u116 116),Z3412,Z3412⟩⟩,⟨⟨Z493,(R Z5111 u117 117),Z493,Z493⟩,⟨(R (R Z1340 u92 92) u94 94),(R Z5789 u109 109),(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨Z2507,(R Z6975 u99 99),Z2507,Z2507⟩,(R (R Z4018 u76 76) u109 109)⟩,⟨⟨(R Z701 u94 94),Z5275,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R (R (R u32 (R Z1630 u30 30) 32) u64 64) u160 160),(R Z6012 u104 104),(R (R (R u32 (R Z1630 u30 30) 32) u64 64) u160 160),(R (R (R u32 (R Z1630 u30 30) 32) u64 64) u160 160)⟩,⟨(R u126 Z2812 126),Z7264,(R u126 Z2812 126),(R u126 Z2812 126)⟩,(R Z4638 u109 109)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4817 u76 76),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z941,Z5455,Z941,Z941⟩,⟨Z1977,Z6408,Z1977,Z1977⟩,⟨(R Z3118 u116 116),Z7656,(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨(R u7 Z337 7),(R Z5013 u109 109),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1108,(R Z5709 u109 109),Z1108,Z1108⟩,⟨Z2249,Z6833,Z2249,Z2249⟩,Z3489⟩,⟨⟨Z548,Z5162,Z548,Z548⟩,⟨(R u28 Z1397 28),Z5809,(R u28 Z1397 28),(R u28 Z1397 28)⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R Z7020 u99 99) u116 116),(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩,Z4210⟩,⟨⟨(R u71 Z736 71),Z5305,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1730,Z6080,Z1730,Z1730⟩,⟨Z2857,Z7299,Z2857,Z2857⟩,(R Z4711 u117 117)⟩⟩,⟨⟨⟨Z162,(R Z4865 u76 76),Z162,Z162⟩,⟨Z977,(R Z5483 u109 109),Z977,Z977⟩,⟨Z2054,Z6500,Z2054,Z2054⟩,⟨(R u63 (R u47 Z3230 47) 63),(R Z7726 u104 104),(R u63 (R u47 Z3230 47) 63),(R u63 (R u47 Z3230 47) 63)⟩⟩,⟨⟨(R u1 Z389 1),Z5048,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u7 Z1148 7),Z5740,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u100 Z2285 100),(R Z6894 u99 99),(R u100 Z2285 100),(R u100 Z2285 100)⟩,Z3635⟩,⟨⟨(R u28 Z566 28),(R Z5188 u117 117),(R u28 Z566 28),(R u28 Z566 28)⟩,⟨Z1458,(R (R Z5832 u109 109) u117 117),Z1458,Z1458⟩,⟨Z2633,(R Z7080 u116 116),Z2633,Z2633⟩,(R Z4299 u117 117)⟩,⟨⟨(R Z806 u76 76),(R Z5365 u109 109),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1755,Z6172,Z1755,Z1755⟩,⟨(R (R Z2925 u104 104) u116 116),Z7417,(R (R Z2925 u104 104) u116 116),(R (R Z2925 u104 104) u116 116)⟩,(R Z4752 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4779 u76 76),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z882,(R Z5392 u109 109),Z882,Z882⟩,⟨Z1879,(R Z6268 u99 99),Z1879,Z1879⟩,⟨(R u121 Z2958 121),(R (R Z7472 u99 99) u116 116),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z289,(R Z4889 u76 76),Z289,Z289⟩,⟨(R (R Z1020 u92 92) u116 116),(R Z5543 u109 109),(R (R Z1020 u92 92) u116 116),(R (R Z1020 u92 92) u116 116)⟩,⟨Z2171,(R Z6668 u116 116),Z2171,Z2171⟩,⟨Z3372,Z7807,Z3372,Z3372⟩⟩,⟨⟨Z473,Z5086,Z473,Z473⟩,⟨(R u57 Z1242 57),(R Z5770 u117 117),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2454,Z6934,Z2454,Z2454⟩,Z3795⟩,⟨⟨Z657,(R Z5231 u117 117),Z657,Z657⟩,⟨(R u63 Z1569 63),(R Z5869 u117 117),(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨(R Z2689 u36 36),Z7211,(R Z2689 u36 36),(R Z2689 u36 36)⟩,(R Z4575 u117 117)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4799 u76 76),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z909,(R Z5412 u117 117),Z909,Z909⟩,⟨(R (R (R Z1945 u46 46) u54 54) u166 166),Z6352,(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R (R Z1945 u46 46) u54 54) u166 166)⟩,⟨(R u57 Z3033 57),(R Z7532 u99 99),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4948 u117 117),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R Z1074 u69 69) u117 117),(R Z5568 u117 117),(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,⟨Z2225,Z6753,Z2225,Z2225⟩,Z3425⟩,⟨⟨Z517,Z5145,Z517,Z517⟩,⟨(R u28 Z1349 28),(R Z5793 u109 109),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨(R u57 Z2525 57),Z6981,(R u57 Z2525 57),(R u57 Z2525 57)⟩,(R Z4031 u76 76)⟩,⟨⟨Z705,Z5283,Z705,Z705⟩,⟨(R u1 Z1674 1),Z6030,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u126 Z2818 126),(R (R Z7273 u99 99) u104 104),(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z4651⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4851 u76 76) u109 109),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z947,Z5462,Z947,Z947⟩,⟨(R u7 Z1987 7),Z6428,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u126 (R u121 Z3157 121) 126),(R (R Z7680 u104 104) u116 116),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u7 Z341 7),(R Z5025 u117 117),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1124 u94 94),Z5718,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2258,(R Z6858 u104 104),Z2258,Z2258⟩,Z3505⟩,⟨⟨(R u28 Z552 28),(R (R Z5168 u109 109) u117 117),(R u28 Z552 28),(R u28 Z552 28)⟩,⟨(R u32 (R u28 Z1401 28) 32),(R Z5817 u109 109),(R u32 (R u28 Z1401 28) 32),(R u32 (R u28 Z1401 28) 32)⟩,⟨(R Z2608 u116 116),(R (R Z7029 u104 104) u116 116),(R Z2608 u116 116),(R Z2608 u116 116)⟩,Z4227⟩,⟨⟨(R u71 Z748 71),Z5318,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u100 Z1739 100),Z6108,(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨(R (R Z2876 u87 87) u127 127),(R Z7305 u116 116),(R (R Z2876 u87 87) u127 127),(R (R Z2876 u87 87) u127 127)⟩,(R Z4734 u76 76)⟩⟩,⟨⟨⟨(R Z166 u36 36),(R Z4870 u76 76),(R Z166 u36 36),(R Z166 u36 36)⟩,⟨(R u28 Z981 28),Z5488,(R u28 Z981 28),(R u28 Z981 28)⟩,⟨(R u57 Z2089 57),(R Z6528 u116 116),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 Z3302 126),Z7772,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u1 Z405 1),Z5054,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u32 Z1187 32),Z5745,(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),(R Z6899 u116 116),(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,Z3647⟩,⟨⟨Z609,Z5198,Z609,Z609⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),(R Z5839 u117 117),(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨(R (R Z2660 u99 99) u116 116),Z7112,(R (R Z2660 u99 99) u116 116),(R (R Z2660 u99 99) u116 116)⟩,Z4334⟩,⟨⟨(R (R Z810 u76 76) u96 96),Z5373,(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨Z1763,Z6188,Z1763,Z1763⟩,⟨(R (R Z2929 u104 104) u116 116),(R Z7437 u99 99),(R (R Z2929 u104 104) u116 116),(R (R Z2929 u104 104) u116 116)⟩,(R Z4758 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4784 u76 76),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z894,Z5397,Z894,Z894⟩,⟨Z1897,Z6292,Z1897,Z1897⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7479 u104 104),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z293,(R Z4895 u76 76),Z293,Z293⟩,⟨Z1025,(R Z5551 u109 109),Z1025,Z1025⟩,⟨Z2185,(R Z6696 u116 116),Z2185,Z2185⟩,⟨Z3378,(R Z7822 u99 99),Z3378,Z3378⟩⟩,⟨⟨Z485,Z5093,Z485,Z485⟩,⟨(R u57 Z1254 57),Z5776,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R (R (R Z2480 u46 46) u64 64) u176 176),Z6940,(R (R (R Z2480 u46 46) u64 64) u176 176),(R (R (R Z2480 u46 46) u64 64) u176 176)⟩,Z3854⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),Z5262,(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨(R (R (R Z1601 u87 87) u96 96) u127 127),Z5972,(R (R (R Z1601 u87 87) u96 96) u127 127),(R (R (R Z1601 u87 87) u96 96) u127 127)⟩,⟨Z2732,(R Z7241 u99 99),Z2732,Z2732⟩,Z4595⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4805 u76 76) u109 109),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z913,Z5421,Z913,Z913⟩,⟨Z1957,Z6372,Z1957,Z1957⟩,⟨(R u121 Z3058 121),(R Z7557 u104 104),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u71 Z322 71),Z4964,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1079,Z5575,Z1079,Z1079⟩,⟨(R Z2239 u99 99),Z6764,(R Z2239 u99 99),(R Z2239 u99 99)⟩,Z3441⟩,⟨⟨Z535,Z5151,Z535,Z535⟩,⟨Z1386,(R Z5798 u117 117),Z1386,Z1386⟩,⟨(R u121 Z2547 121),Z6988,(R u121 Z2547 121),(R u121 Z2547 121)⟩,(R Z4042 u76 76)⟩,⟨⟨(R u47 (R u7 Z714 7) 47),(R Z5290 u109 109),(R u47 (R u7 Z714 7) 47),(R u47 (R u7 Z714 7) 47)⟩,⟨(R u65 Z1694 65),Z6044,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u63 Z2827 63),(R Z7281 u116 116),(R u63 Z2827 63),(R u63 Z2827 63)⟩,(R Z4659 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4856 u76 76),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z966 u87 87),(R Z5469 u117 117),(R Z966 u87 87),(R Z966 u87 87)⟩,⟨(R u47 (R u7 Z1995 7) 47),Z6460,(R u47 (R u7 Z1995 7) 47),(R u47 (R u7 Z1995 7) 47)⟩,⟨(R u126 Z3200 126),(R Z7707 u104 104),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u71 Z361 71),Z5036,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u7 Z1132 7),(R Z5727 u109 109),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u100 Z2270 100),Z6885,(R u100 Z2270 100),(R u100 Z2270 100)⟩,Z3522⟩,⟨⟨Z557,(R Z5174 u117 117),Z557,Z557⟩,⟨(R u32 (R u28 Z1407 28) 32),(R Z5821 u109 109),(R u32 (R u28 Z1407 28) 32),(R u32 (R u28 Z1407 28) 32)⟩,⟨Z2613,Z7059,Z2613,Z2613⟩,Z4246⟩,⟨⟨Z771,(R Z5323 u117 117),Z771,Z771⟩,⟨Z1744,Z6124,Z1744,Z1744⟩,⟨Z2885,Z7326,Z2885,Z2885⟩,(R Z4742 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4874 u76 76),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u28 Z985 28),(R Z5495 u117 117),(R u28 Z985 28),(R u28 Z985 28)⟩,⟨(R u121 Z2119 121),Z6580,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3319,(R Z7778 u99 99),Z3319,Z3319⟩⟩,⟨⟨(R u65 Z424 65),(R Z5065 u109 109),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u32 Z1200 32),Z5754,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R u126 Z2391 126),Z6911,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3663⟩,⟨⟨Z621,(R Z5204 u117 117),Z621,Z621⟩,⟨Z1487,Z5844,Z1487,Z1487⟩,⟨(R (R Z2664 u99 99) u116 116),Z7177,(R (R Z2664 u99 99) u116 116),(R (R Z2664 u99 99) u116 116)⟩,(R Z4405 u117 117)⟩,⟨⟨(R u1 Z823 1),Z5377,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1789 u36 36),(R Z6208 u99 99),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u57 Z2941 57),(R Z7442 u116 116),(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R Z4762 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4790 u76 76),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z901,Z5401,Z901,Z901⟩,⟨(R (R (R Z1921 u69 69) u109 109) u117 117),Z6308,(R (R (R Z1921 u69 69) u109 109) u117 117),(R (R (R Z1921 u69 69) u109 109) u117 117)⟩,⟨Z3018,Z7485,Z3018,Z3018⟩⟩,⟨⟨(R Z297 u69 69),(R Z4901 u76 76),(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1044,Z5557,Z1044,Z1044⟩,⟨Z2189,Z6723,Z2189,Z2189⟩,⟨Z3385,(R (R Z7828 u99 99) u116 116),Z3385,Z3385⟩⟩,⟨⟨(R Z489 u76 76),(R Z5098 u117 117),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨(R u28 Z1302 28),Z5781,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨(R (R Z2502 u104 104) u111 111),Z6947,(R (R Z2502 u104 104) u111 111),(R (R Z2502 u104 104) u111 111)⟩,(R Z3979 u76 76)⟩,⟨⟨Z683,Z5268,Z683,Z683⟩,⟨(R u32 (R u28 Z1611 28) 32),Z5988,(R u32 (R u28 Z1611 28) 32),(R u32 (R u28 Z1611 28) 32)⟩,⟨(R (R (R Z2741 u54 54) u61 61) u181 181),Z7247,(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R (R Z2741 u54 54) u61 61) u181 181)⟩,(R Z4630 u109 109)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4809 u76 76) u117 117),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z917,Z5425,Z917,Z917⟩,⟨(R Z1973 u104 104),Z6386,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z3071,Z7599,Z3071,Z3071⟩⟩,⟨⟨(R (R u71 (R Z333 u69 69) 71) u87 87),Z5005,(R (R u71 (R Z333 u69 69) 71) u87 87),(R (R u71 (R Z333 u69 69) 71) u87 87)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),(R Z5581 u117 117),(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨Z2243,(R Z6791 u116 116),Z2243,Z2243⟩,Z3449⟩,⟨⟨(R Z543 u76 76),Z5158,(R Z543 u76 76),(R Z543 u76 76)⟩,⟨(R (R Z1390 u89 89) u92 92),(R Z5803 u117 117),(R (R Z1390 u89 89) u92 92),(R (R Z1390 u89 89) u92 92)⟩,⟨Z2563,Z7005,Z2563,Z2563⟩,Z4123⟩,⟨⟨(R u7 Z722 7),Z5296,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1706 u99 99),Z6060,(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨Z2837,Z7289,Z2837,Z2837⟩,Z4683⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4861 u76 76),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z971,Z5474,Z971,Z971⟩,⟨(R (R (R Z2024 u99 99) u104 104) u111 111),(R Z6476 u104 104),(R (R (R Z2024 u99 99) u104 104) u111 111),(R (R (R Z2024 u99 99) u104 104) u111 111)⟩,⟨(R u126 Z3205 126),(R Z7718 u104 104),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u71 Z366 71),(R Z5043 u117 117),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u7 Z1141 7),(R Z5734 u117 117),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u100 Z2276 100),Z6889,(R u100 Z2276 100),(R u100 Z2276 100)⟩,Z3550⟩,⟨⟨(R u28 Z562 28),Z5180,(R u28 Z562 28),(R u28 Z562 28)⟩,⟨(R u32 (R u28 Z1412 28) 32),(R Z5826 u109 109),(R u32 (R u28 Z1412 28) 32),(R u32 (R u28 Z1412 28) 32)⟩,⟨Z2621,Z7073,Z2621,Z2621⟩,(R Z4283 u109 109)⟩,⟨⟨Z780,Z5334,Z780,Z780⟩,⟨(R u100 Z1751 100),(R Z6144 u99 99),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R (R (R Z2900 u54 54) u64 64) u184 184),(R (R Z7381 u99 99) u116 116),(R (R (R Z2900 u54 54) u64 64) u184 184),(R (R (R Z2900 u54 54) u64 64) u184 184)⟩,(R (R Z4747 u76 76) u117 117)⟩⟩,⟨⟨⟨Z247,(R (R (R Z4879 u76 76) u109 109) u117 117),Z247,Z247⟩,⟨Z989,Z5501,Z989,Z989⟩,⟨Z2145,(R Z6604 u99 99),Z2145,Z2145⟩,⟨Z3326,(R Z7785 u116 116),Z3326,Z3326⟩⟩,⟨⟨Z440,Z5078,Z440,Z440⟩,⟨Z1224,Z5758,Z1224,Z1224⟩,⟨(R u47 Z2402 47),Z6920,(R u47 Z2402 47),(R u47 Z2402 47)⟩,Z3694⟩,⟨⟨Z631,Z5211,Z631,Z631⟩,⟨(R (R Z1498 u89 89) u94 94),Z5850,(R (R Z1498 u89 89) u94 94),(R (R Z1498 u89 89) u94 94)⟩,⟨Z2670,Z7187,Z2670,Z2670⟩,Z4535⟩,⟨⟨(R u65 Z849 65),(R Z5382 u109 109),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R (R u100 (R Z1865 u99 99) 100) u104 104) u116 116),Z6232,(R (R (R u100 (R Z1865 u99 99) 100) u104 104) u116 116),(R (R (R u100 (R Z1865 u99 99) 100) u104 104) u116 116)⟩,⟨(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),Z7457,(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩,(R Z4766 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4775 u76 76),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z875,Z5388,Z875,Z875⟩,⟨(R (R (R u100 Z1870 100) u104 104) u116 116),Z6252,(R (R (R u100 Z1870 100) u104 104) u116 116),(R (R (R u100 Z1870 100) u104 104) u116 116)⟩,⟨(R u121 Z2954 121),(R Z7468 u99 99),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z271,(R (R Z4885 u76 76) u117 117),Z271,Z271⟩,⟨Z1008,Z5537,Z1008,Z1008⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R Z6648 u99 99) u116 116),(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,⟨Z3355,Z7793,Z3355,Z3355⟩⟩,⟨⟨Z459,Z5083,Z459,Z459⟩,⟨(R (R Z1232 u87 87) u96 96),(R Z5766 u109 109),(R (R Z1232 u87 87) u96 96),(R (R Z1232 u87 87) u96 96)⟩,⟨(R u63 (R u47 Z2411 47) 63),(R Z6927 u104 104),(R u63 (R u47 Z2411 47) 63),(R u63 (R u47 Z2411 47) 63)⟩,Z3756⟩,⟨⟨Z652,(R Z5218 u117 117),Z652,Z652⟩,⟨(R u63 (R u32 Z1560 32) 63),Z5860,(R u63 (R u32 Z1560 32) 63),(R u63 (R u32 Z1560 32) 63)⟩,⟨Z2679,Z7198,Z2679,Z2679⟩,Z4567⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4795 u76 76) u117 117),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z906,(R Z5408 u117 117),Z906,Z906⟩,⟨Z1928,(R Z6332 u104 104),Z1928,Z1928⟩,⟨(R u63 (R u57 Z3029 57) 63),Z7516,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4944 u109 109),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R (R Z1070 u69 69) u87 87),(R Z5563 u109 109),(R (R Z1070 u69 69) u87 87),(R (R Z1070 u69 69) u87 87)⟩,⟨(R u47 Z2206 47),Z6744,(R u47 Z2206 47),(R u47 Z2206 47)⟩,⟨Z3413,(R (R Z7844 u104 104) u116 116),Z3413,Z3413⟩⟩,⟨⟨Z503,Z5113,Z503,Z503⟩,⟨Z1341,(R Z5790 u109 109),Z1341,Z1341⟩,⟨(R u57 Z2509 57),Z6976,(R u57 Z2509 57),(R u57 Z2509 57)⟩,(R Z4022 u76 76)⟩,⟨⟨(R Z702 u94 94),(R Z5277 u109 109),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1659,Z6016,Z1659,Z1659⟩,⟨(R u126 Z2813 126),Z7266,(R u126 Z2813 126),(R u126 Z2813 126)⟩,(R Z4641 u109 109)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4818 u76 76) u109 109),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z942,(R Z5456 u109 109),Z942,Z942⟩,⟨(R u7 Z1981 7),Z6416,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R Z3119 u92 92) u116 116),(R Z7658 u116 116),(R (R Z3119 u92 92) u116 116),(R (R Z3119 u92 92) u116 116)⟩⟩,⟨⟨(R u7 Z338 7),Z5015,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1109,Z5710,Z1109,Z1109⟩,⟨Z2252,Z6838,Z2252,Z2252⟩,Z3498⟩,⟨⟨(R u28 Z549 28),Z5163,(R u28 Z549 28),(R u28 Z549 28)⟩,⟨(R u28 Z1398 28),(R Z5811 u117 117),(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨(R (R (R Z2586 u54 54) u58 58) u178 178),(R Z7025 u116 116),(R (R (R Z2586 u54 54) u58 58) u178 178),(R (R (R Z2586 u54 54) u58 58) u178 178)⟩,Z4211⟩,⟨⟨(R u71 Z739 71),(R Z5308 u117 117),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1732,(R Z6084 u104 104),Z1732,Z1732⟩,⟨(R (R (R Z2873 u87 87) u117 117) u127 127),Z7301,(R (R (R Z2873 u87 87) u117 117) u127 127),(R (R (R Z2873 u87 87) u117 117) u127 127)⟩,(R Z4714 u117 117)⟩⟩,⟨⟨⟨(R Z163 u36 36),(R Z4866 u76 76),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R u28 Z978 28),(R (R Z5484 u109 109) u117 117),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R Z2055 u36 36),(R Z6508 u99 99),(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R u63 (R u47 Z3231 47) 63),(R Z7728 u116 116),(R u63 (R u47 Z3231 47) 63),(R u63 (R u47 Z3231 47) 63)⟩⟩,⟨⟨(R u1 Z392 1),Z5049,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u7 Z1149 7),Z5741,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2291 u76 76),Z6895,(R Z2291 u76 76),(R Z2291 u76 76)⟩,Z3642⟩,⟨⟨Z599,Z5190,Z599,Z599⟩,⟨Z1459,(R (R Z5833 u109 109) u117 117),Z1459,Z1459⟩,⟨(R Z2635 u179 179),Z7087,(R Z2635 u179 179),(R Z2635 u179 179)⟩,Z4302⟩,⟨⟨(R (R Z807 u76 76) u96 96),Z5366,(R (R Z807 u76 76) u96 96),(R (R Z807 u76 76) u96 96)⟩,⟨Z1756,Z6176,Z1756,Z1756⟩,⟨(R Z2926 u116 116),Z7428,(R Z2926 u116 116),(R Z2926 u116 116)⟩,(R Z4753 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4780 u76 76) u117 117),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z884,(R (R Z5393 u109 109) u117 117),Z884,Z884⟩,⟨Z1885,Z6272,Z1885,Z1885⟩,⟨(R u121 Z2959 121),(R Z7473 u99 99),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z290,(R Z4891 u76 76),Z290,Z290⟩,⟨(R (R Z1021 u92 92) u116 116),Z5545,(R (R Z1021 u92 92) u116 116),(R (R Z1021 u92 92) u116 116)⟩,⟨Z2175,Z6672,Z2175,Z2175⟩,⟨Z3373,(R Z7817 u116 116),Z3373,Z3373⟩⟩,⟨⟨Z476,Z5088,Z476,Z476⟩,⟨(R u57 Z1244 57),Z5771,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u47 Z2459 47),Z6935,(R u47 Z2459 47),(R u47 Z2459 47)⟩,Z3799⟩,⟨⟨Z663,Z5259,Z663,Z663⟩,⟨(R u63 Z1571 63),Z5956,(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨(R Z2690 u36 36),Z7223,(R Z2690 u36 36),(R Z2690 u36 36)⟩,Z4582⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4802 u76 76),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z910,(R Z5413 u117 117),Z910,Z910⟩,⟨(R (R (R Z1948 u46 46) u54 54) u166 166),Z6356,(R (R (R Z1948 u46 46) u54 54) u166 166),(R (R (R Z1948 u46 46) u54 54) u166 166)⟩,⟨(R u121 Z3046 121),(R Z7537 u116 116),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 Z317 7),Z4950,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R (R Z1075 u69 69) u87 87) u117 117),Z5570,(R (R (R Z1075 u69 69) u87 87) u117 117),(R (R (R Z1075 u69 69) u87 87) u117 117)⟩,⟨(R (R Z2236 u99 99) u111 111),Z6755,(R (R Z2236 u99 99) u111 111),(R (R Z2236 u99 99) u111 111)⟩,Z3427⟩,⟨⟨Z518,Z5146,Z518,Z518⟩,⟨Z1358,(R Z5794 u109 109),Z1358,Z1358⟩,⟨(R u121 Z2535 121),(R Z6985 u99 99),(R u121 Z2535 121),(R u121 Z2535 121)⟩,(R (R Z4034 u76 76) u117 117)⟩,⟨⟨(R u7 Z707 7),(R Z5285 u109 109),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u1 Z1677 1),Z6032,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R Z2821 u117 117),(R Z7274 u99 99),(R Z2821 u117 117),(R Z2821 u117 117)⟩,Z4654⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4852 u76 76),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z952,Z5464,Z952,Z952⟩,⟨(R u7 Z1990 7),(R Z6432 u104 104),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 Z3195 126),Z7701,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u7 Z342 7),(R Z5030 u109 109),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1126 u94 94),(R Z5721 u117 117),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2261,(R Z6869 u104 104),Z2261,Z2261⟩,Z3506⟩,⟨⟨Z553,(R Z5169 u109 109),Z553,Z553⟩,⟨(R u28 Z1403 28),(R Z5818 u109 109),(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨(R Z2610 u116 116),Z7033,(R Z2610 u116 116),(R Z2610 u116 116)⟩,Z4231⟩,⟨⟨(R Z754 u111 111),(R Z5319 u109 109),(R Z754 u111 111),(R Z754 u111 111)⟩,⟨(R u100 Z1740 100),Z6112,(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨(R (R (R Z2877 u87 87) u117 117) u127 127),Z7306,(R (R (R Z2877 u87 87) u117 117) u127 127),(R (R (R Z2877 u87 87) u117 117) u127 127)⟩,(R Z4735 u76 76)⟩⟩,⟨⟨⟨(R u100 Z180 100),(R Z4871 u76 76),(R u100 Z180 100),(R u100 Z180 100)⟩,⟨Z982,(R Z5490 u117 117),Z982,Z982⟩,⟨(R u57 Z2095 57),Z6532,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 Z3304 126),(R Z7774 u116 116),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨(R u65 Z415 65),Z5058,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u32 Z1193 32),(R Z5748 u117 117),(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨(R u126 Z2386 126),Z6900,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3649⟩,⟨⟨Z615,Z5199,Z615,Z615⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),Z5840,(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨(R Z2661 u116 116),(R (R Z7156 u99 99) u116 116),(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z4342⟩,⟨⟨Z811,(R Z5374 u109 109),Z811,Z811⟩,⟨Z1779,Z6192,Z1779,Z1779⟩,⟨(R (R Z2930 u104 104) u116 116),Z7438,(R (R Z2930 u104 104) u116 116),(R (R Z2930 u104 104) u116 116)⟩,(R Z4759 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4785 u76 76),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z895,Z5398,Z895,Z895⟩,⟨Z1898,Z6296,Z1898,Z1898⟩,⟨(R u126 (R u121 Z2996 121) 126),(R (R Z7481 u104 104) u116 116),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R Z294 u69 69),(R Z4896 u76 76),(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1027,Z5552,Z1027,Z1027⟩,⟨Z2186,(R Z6712 u116 116),Z2186,Z2186⟩,⟨Z3380,(R (R Z7823 u99 99) u104 104),Z3380,Z3380⟩⟩,⟨⟨Z486,Z5095,Z486,Z486⟩,⟨Z1288,Z5777,Z1288,Z1288⟩,⟨Z2493,(R Z6941 u104 104),Z2493,Z2493⟩,Z3866⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),Z5263,(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨(R (R (R Z1603 u87 87) u96 96) u127 127),Z5976,(R (R (R Z1603 u87 87) u96 96) u127 127),(R (R (R Z1603 u87 87) u96 96) u127 127)⟩,⟨Z2735,(R Z7243 u104 104),Z2735,Z2735⟩,Z4603⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4806 u76 76),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z914,Z5422,Z914,Z914⟩,⟨Z1959,(R Z6376 u99 99),Z1959,Z1959⟩,⟨(R u121 Z3059 121),Z7582,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u71 Z327 71),Z4968,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1082,(R Z5577 u117 117),Z1082,Z1082⟩,⟨(R (R Z2240 u99 99) u111 111),Z6782,(R (R Z2240 u99 99) u111 111),(R (R Z2240 u99 99) u111 111)⟩,Z3443⟩,⟨⟨Z538,Z5152,Z538,Z538⟩,⟨Z1387,Z5799,Z1387,Z1387⟩,⟨(R u121 Z2548 121),Z7001,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z4099⟩,⟨⟨(R u7 Z716 7),Z5292,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1695 65),Z6048,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u63 Z2830 63),(R (R Z7285 u104 104) u116 116),(R u63 Z2830 63),(R u63 Z2830 63)⟩,Z4662⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4857 u76 76),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z968 u87 87),Z5470,(R Z968 u87 87),(R Z968 u87 87)⟩,⟨(R u7 Z1996 7),Z6464,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 Z3201 126),(R (R Z7713 u99 99) u104 104),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u71 Z362 71),(R Z5038 u117 117),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u7 Z1135 7),(R (R Z5728 u109 109) u117 117),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2271,Z6886,Z2271,Z2271⟩,Z3524⟩,⟨⟨(R u28 Z558 28),Z5175,(R u28 Z558 28),(R u28 Z558 28)⟩,⟨(R u28 Z1409 28),(R Z5823 u109 109),(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨Z2616,Z7064,Z2616,Z2616⟩,Z4271⟩,⟨⟨(R u32 Z774 32),Z5324,(R u32 Z774 32),(R u32 Z774 32)⟩,⟨Z1746,Z6128,Z1746,Z1746⟩,⟨Z2888,Z7337,Z2888,Z2888⟩,(R Z4744 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4876 u76 76) u109 109),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z986,Z5496,Z986,Z986⟩,⟨(R u121 Z2123 121),(R Z6584 u104 104),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3320,(R (R Z7780 u99 99) u116 116),Z3320,Z3320⟩⟩,⟨⟨(R u65 Z428 65),Z5066,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1205,Z5755,Z1205,Z1205⟩,⟨(R u126 Z2393 126),(R Z6912 u104 104),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3689⟩,⟨⟨Z623,Z5205,Z623,Z623⟩,⟨(R (R Z1495 u89 89) u94 94),Z5845,(R (R Z1495 u89 89) u94 94),(R (R Z1495 u89 89) u94 94)⟩,⟨(R Z2665 u99 99),(R Z7183 u104 104),(R Z2665 u99 99),(R Z2665 u99 99)⟩,(R Z4407 u117 117)⟩,⟨⟨(R u65 Z840 65),(R Z5378 u117 117),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1790 u36 36),Z6212,(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨(R u57 Z2945 57),Z7443,(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z4763 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4791 u76 76) u109 109),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z902,Z5403,Z902,Z902⟩,⟨(R (R (R Z1922 u69 69) u109 109) u117 117),Z6316,(R (R (R Z1922 u69 69) u109 109) u117 117),(R (R (R Z1922 u69 69) u109 109) u117 117)⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z7488 u116 116),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R Z298 u69 69),Z4914,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1046,(R Z5559 u109 109),Z1046,Z1046⟩,⟨(R u47 Z2194 47),Z6725,(R u47 Z2194 47),(R u47 Z2194 47)⟩,⟨Z3386,(R (R Z7832 u99 99) u116 116),Z3386,Z3386⟩⟩,⟨⟨(R Z490 u76 76),Z5100,(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R (R (R Z1313 u30 30) u58 58) u154 154),(R Z5783 u117 117),(R (R (R Z1313 u30 30) u58 58) u154 154),(R (R (R Z1313 u30 30) u58 58) u154 154)⟩,⟨(R (R Z2504 u104 104) u111 111),Z6953,(R (R Z2504 u104 104) u111 111),(R (R Z2504 u104 104) u111 111)⟩,(R Z3986 u76 76)⟩,⟨⟨Z685,Z5270,Z685,Z685⟩,⟨(R u32 (R u28 Z1612 28) 32),Z5996,(R u32 (R u28 Z1612 28) 32),(R u32 (R u28 Z1612 28) 32)⟩,⟨(R (R (R Z2743 u54 54) u61 61) u181 181),(R Z7260 u104 104),(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R (R Z2743 u54 54) u61 61) u181 181)⟩,(R Z4631 u109 109)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4810 u76 76),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z919,Z5426,Z919,Z919⟩,⟨(R Z1974 u104 104),(R Z6396 u116 116),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u28 Z3080 28),Z7601,(R u28 Z3080 28),(R u28 Z3080 28)⟩⟩,⟨⟨Z334,Z5006,Z334,Z334⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),(R Z5582 u117 117),(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨Z2245,Z6800,Z2245,Z2245⟩,Z3469⟩,⟨⟨(R Z544 u76 76),Z5159,(R Z544 u76 76),(R Z544 u76 76)⟩,⟨(R (R Z1391 u89 89) u92 92),Z5805,(R (R Z1391 u89 89) u92 92),(R (R Z1391 u89 89) u92 92)⟩,⟨Z2576,(R Z7007 u116 116),Z2576,Z2576⟩,Z4167⟩,⟨⟨(R u47 (R u7 Z723 7) 47),Z5300,(R u47 (R u7 Z723 7) 47),(R u47 (R u7 Z723 7) 47)⟩,⟨Z1712,Z6068,Z1712,Z1712⟩,⟨Z2838,(R Z7292 u116 116),Z2838,Z2838⟩,Z4686⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4862 u76 76),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z973,(R Z5477 u117 117),Z973,Z973⟩,⟨Z2044,Z6480,Z2044,Z2044⟩,⟨(R u126 Z3207 126),(R Z7721 u116 116),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u71 Z368 71),Z5044,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u7 Z1143 7),Z5735,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u100 Z2279 100),Z6890,(R u100 Z2279 100),(R u100 Z2279 100)⟩,Z3551⟩,⟨⟨(R u28 Z563 28),Z5181,(R u28 Z563 28),(R u28 Z563 28)⟩,⟨(R u32 (R u28 Z1413 28) 32),(R (R Z5828 u109 109) u117 117),(R u32 (R u28 Z1413 28) 32),(R u32 (R u28 Z1413 28) 32)⟩,⟨Z2623,(R Z7075 u99 99),Z2623,Z2623⟩,Z4286⟩,⟨⟨Z788,(R Z5336 u117 117),Z788,Z788⟩,⟨(R u100 Z1752 100),Z6148,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R (R (R Z2902 u54 54) u64 64) u184 184),(R Z7388 u104 104),(R (R (R Z2902 u54 54) u64 64) u184 184),(R (R (R Z2902 u54 54) u64 64) u184 184)⟩,(R Z4748 u76 76)⟩⟩,⟨⟨⟨Z267,(R (R Z4880 u76 76) u109 109),Z267,Z267⟩,⟨(R u28 Z990 28),(R Z5503 u117 117),(R u28 Z990 28),(R u28 Z990 28)⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),(R Z6612 u104 104),(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,⟨Z3328,(R Z7787 u104 104),Z3328,Z3328⟩⟩,⟨⟨Z450,Z5079,Z450,Z450⟩,⟨Z1227,Z5759,Z1227,Z1227⟩,⟨(R u63 (R u47 Z2404 47) 63),Z6923,(R u63 (R u47 Z2404 47) 63),(R u63 (R u47 Z2404 47) 63)⟩,Z3696⟩,⟨⟨(R (R Z647 u69 69) u109 109),Z5212,(R (R Z647 u69 69) u109 109),(R (R Z647 u69 69) u109 109)⟩,⟨Z1553,Z5854,Z1553,Z1553⟩,⟨Z2671,Z7191,Z2671,Z2671⟩,(R Z4539 u117 117)⟩,⟨⟨(R u65 Z853 65),Z5383,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R u100 (R Z1866 u99 99) 100) u104 104),Z6236,(R (R u100 (R Z1866 u99 99) 100) u104 104),(R (R u100 (R Z1866 u99 99) 100) u104 104)⟩,⟨(R u121 Z2949 121),(R Z7459 u116 116),(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R Z4768 u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34056 ok34056)
