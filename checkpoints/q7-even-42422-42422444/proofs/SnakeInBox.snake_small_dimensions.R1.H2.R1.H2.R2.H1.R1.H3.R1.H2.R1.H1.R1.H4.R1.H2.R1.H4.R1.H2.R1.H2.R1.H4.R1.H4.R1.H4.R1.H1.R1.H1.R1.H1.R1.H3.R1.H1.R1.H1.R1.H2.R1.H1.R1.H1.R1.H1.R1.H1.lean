import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s43201 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 94567328858156) (lf 90117) (lf 90117)) (node (lf 125905692565637) (lf 94566456131628) (lf 125905692565637) (lf 125905692565637)) (node (lf 1495237412451287052) (lf 8855473099850629562452) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 131957436235982) (lf 101166881308680) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 42334217805837) (lf 131948911951896) (lf 42334217805837) (lf 42334217805837)) (node (lf 3288719399) (lf 15435874356) (lf 3288719399) (lf 3288719399)) (node (lf 121510330671253) (lf 1130496974353940492) (lf 121510330671253) (lf 121510330671253)) (node (lf 69826438225983) (lf 101165002129428) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 12013756563) (lf 819740897712701468) (lf 12013756563) (lf 12013756563)) (node (lf 7010591510958326464662) (lf 1035927976967716918) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14832803997) (lf 138003608223776) (lf 14832803997) (lf 14832803997)) (node (lf 3162411) (lf 882795691481792544) (lf 3162411) (lf 3162411))) (node (node (lf 15944730714125) (lf 94561892663336) (lf 15944730714125) (lf 15944730714125)) (node (lf 13624713411) (lf 1035933474525855808) (lf 13624713411) (lf 13624713411)) (node (lf 16040911075) (lf 1130534361642156102) (lf 16040911075) (lf 16040911075)) (node (lf 3162463) (lf 909828291610361904) (lf 3162463) (lf 3162463)))) (node (node (node (lf 1138823) (lf 136348502523962) (lf 1138823) (lf 1138823)) (node (lf 10847144912192706764834) (lf 7896071249239915102252) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 5436465223) (lf 1080981566769725526) (lf 5436465223) (lf 5436465223)) (node (lf 1666396739890462770) (lf 122052099571720) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 7527046286980775231620) (lf 1116998268757737496) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 62125695672337) (lf 123151745499188) (lf 62125695672337) (lf 62125695672337)) (node (lf 119311441748119) (lf 1130500273425743892) (lf 119311441748119) (lf 119311441748119)) (node (lf 3547567) (lf 7231871355800711905300) (lf 3547567) (lf 3547567))) (node (node (lf 116558702747780) (lf 819740900128636956) (lf 116558702747780) (lf 116558702747780)) (node (lf 34638576050203) (lf 15033172026) (lf 34638576050203) (lf 34638576050203)) (node (lf 105785658228184424395685918) (lf 1130507971215212582) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3408183) (lf 972888576092618784) (lf 3408183) (lf 3408183))) (node (node (lf 2214846487) (lf 918834384642424872) (lf 2214846487) (lf 2214846487)) (node (lf 125907840311491) (lf 131955623329876) (lf 125907840311491) (lf 125907840311491)) (node (lf 16175128805) (lf 76971182751752) (lf 16175128805) (lf 16175128805)) (node (lf 3424615) (lf 1071975470918910040) (lf 3424615) (lf 3424615)))) (node (node (node (lf 1409392645) (lf 9329164394) (lf 1409392645) (lf 1409392645)) (node (lf 58827831877675) (lf 1035922480751755308) (lf 58827831877675) (lf 58827831877675)) (node (lf 62128917192783) (lf 9150621011627589025888) (lf 62128917192783) (lf 62128917192783)) (node (lf 9224480056518695862450) (lf 7969660049559096819724) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1302663) (lf 1117009263874179096) (lf 1302663) (lf 1302663)) (node (lf 131954281685136) (lf 12214288438) (lf 131954281685136) (lf 131954281685136)) (node (lf 9076798002144061472918) (lf 1130507970141470742) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3244303) (lf 8781623037976501747732) (lf 3244303) (lf 3244303))) (node (node (lf 18143619768341) (lf 123155772080156) (lf 18143619768341) (lf 18143619768341)) (node (lf 35738356211759) (lf 1008923970718318650) (lf 35738356211759) (lf 35738356211759)) (node (lf 15101313244) (lf 1130525563669954602) (lf 15101313244) (lf 15101313244)) (node (lf 3227975) (lf 999900283352629284) (lf 3227975) (lf 3227975))) (node (node (lf 35736342732825) (lf 105559156588584) (lf 35736342732825) (lf 35736342732825)) (node (lf 1468229559387742274) (lf 131956428636256) (lf 1468229559387742274) (lf 1468229559387742274)) (node (lf 16175177933) (lf 693636807732150280) (lf 16175177933) (lf 16175177933)) (lf 3482023))) (node (node (node (lf 22541666164741) (lf 7113867288) (lf 22541666164741) (lf 22541666164741)) (node (lf 3020201997) (lf 117653516009524) (lf 3020201997) (lf 3020201997)) (node (lf 14430134467) (lf 16845832200) (lf 14430134467) (lf 14430134467)) (node (lf 16712130743) (lf 8191147079233580695564) (lf 16712130743) (lf 16712130743))) (node (node (lf 11812348044) (lf 126452293746712) (lf 11812348044) (lf 11812348044)) (node (lf 11437512784544503578646) (lf 123157516910646) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 136904298930391) (lf 1130514567479771162) (lf 136904298930391) (lf 136904298930391)) (node (lf 3326235) (lf 972859988790345750) (lf 3326235) (lf 3326235))) (node (node (lf 50031738740763) (lf 963856088204754972) (lf 50031738740763) (lf 50031738740763)) (node (lf 1581121) (lf 131948912394298) (lf 1581121) (lf 1581121)) (node (lf 195719848542244) (lf 138003608961118) (lf 195719848542244) (lf 195719848542244)) (node (lf 3342673) (lf 101166210482214) (lf 3342673) (lf 3342673))) (node (node (lf 12013838499) (lf 1026943867054456872) (lf 12013838499) (lf 12013838499)) (node (lf 99739700883462732043010058) (lf 1080976068271882316) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 69826438324327) (lf 5368971272) (lf 69826438324327) (lf 69826438324327)) (lf 3359103)))) (node (node (node (node (lf 155659) (lf 136348502523956) (lf 155659) (lf 155659)) (node (lf 125355399856260) (lf 819749698637578284) (lf 125355399856260) (lf 125355399856260)) (node (lf 121509793849485) (lf 1035945568885227606) (lf 121509793849485) (lf 121509793849485)) (node (lf 202317723713616) (lf 12348686344) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 81000834017453136398098442) (lf 954863182198259736) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 4228243499) (lf 1032244) (lf 4228243499) (lf 4228243499)) (node (lf 9003002017000365523092) (lf 1130511268005314572) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3162371) (lf 6125057704176870785044) (lf 3162371) (lf 3162371))) (node (node (lf 29139004497941) (lf 963856087936040988) (lf 29139004497941) (lf 29139004497941)) (node (lf 9076653869361651826838) (lf 100064014712886) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 53332690034775) (lf 1130500274499485732) (lf 53332690034775) (lf 53332690034775)) (node (lf 3309867) (lf 792724797103849504) (lf 3309867) (lf 3309867))) (node (node (lf 2214830093) (lf 1008900880973791272) (lf 2214830093) (lf 2214830093)) (node (lf 14161600707) (lf 1080969472141819968) (lf 14161600707) (lf 14161600707)) (node (lf 16040911047) (lf 1130534361910591562) (lf 16040911047) (lf 16040911047)) (node (lf 3408225) (lf 999895880608383024) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1204363) (lf 15033524320) (lf 1204363) (lf 1204363)) (node (lf 100066766635142) (lf 126455380754476) (lf 100066766635142) (lf 100066766635142)) (node (lf 6375989323) (lf 1080987063388209242) (lf 6375989323) (lf 6375989323)) (node (lf 2007251) (lf 5682263784414951669772) (lf 2007251) (lf 2007251))) (node (node (lf 253963) (lf 15033171992) (lf 253963) (lf 253963)) (node (lf 91880723694654925561987088) (lf 8456454196) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 119311441649815) (lf 1130512368053829652) (lf 119311441649815) (lf 119311441649815)) (node (lf 3227913) (lf 8191102047635353419796) (lf 3227913) (lf 3227913))) (node (node (lf 10256777031044749778962) (lf 963856087936090140) (lf 10256777031044749778962) (lf 10256777031044749778962)) (node (lf 483373) (lf 16107044922) (lf 483373) (lf 483373)) (node (lf 123160269340830) (lf 137999850012710) (lf 123160269340830) (lf 123160269340830)) (node (lf 3211583) (lf 828753601907441700) (lf 3211583) (lf 3211583))) (node (node (lf 4228112411) (lf 475176) (lf 4228112411) (lf 4228112411)) (node (lf 125907840311429) (lf 123159664394326) (lf 125907840311429) (lf 125907840311429)) (node (lf 136355549855972) (lf 693635708220506120) (lf 136355549855972) (lf 136355549855972)) (node (lf 3391851) (lf 8191327254005001420868) (lf 3391851) (lf 3391851)))) (node (node (node (lf 4630683653) (lf 85765799510040) (lf 4630683653) (lf 4630683653)) (node (lf 90068884532267570048622602) (lf 100059450884148) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 101553901350691461298487312) (lf 1035953267077333092) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 2023543) (lf 7453160222693544607756) (lf 2023543) (lf 2023543))) (node (node (lf 1187857) (lf 1035945568885194776) (lf 1187857) (lf 1187857)) (node (lf 3959873587) (lf 1008906378532044854) (lf 3959873587) (lf 3959873587)) (node (lf 66526426882133) (lf 1130522263792844822) (lf 66526426882133) (lf 66526426882133)) (node (lf 3195157) (lf 6125057705276382412822) (lf 3195157) (lf 3195157))) (node (node (lf 48930482233367) (lf 136349911810076) (lf 48930482233367) (lf 48930482233367)) (node (lf 69823216705583) (lf 126450683035706) (lf 69823216705583) (lf 69823216705583)) (node (lf 6913040483) (lf 1130511270421233712) (lf 6913040483) (lf 6913040483)) (node (lf 3162443) (lf 8191327236412815376420) (lf 3162443) (lf 3162443))) (node (node (lf 53328528744465) (lf 737320) (lf 53328528744465) (lf 53328528744465)) (node (lf 127008023109831) (lf 15435907174) (lf 127008023109831) (lf 127008023109831)) (node (lf 15906480301) (lf 792716001010696200) (lf 15906480301) (lf 15906480301)) (lf 3506547))) (node (node (node (lf 1188972292932182020) (lf 11543085080) (lf 1188972292932182020) (lf 1188972292932182020)) (node (lf 95119232770189) (lf 7114014772) (lf 95119232770189) (lf 95119232770189)) (node (lf 46734814781461) (lf 138002265882632) (lf 46734814781461) (lf 46734814781461)) (node (lf 2039929) (lf 972878683977744396) (lf 2039929) (lf 2039929))) (node (node (lf 3422724115) (lf 85765799608348) (lf 3422724115) (lf 3422724115)) (node (lf 101717107957927) (lf 136351656640566) (lf 101717107957927) (lf 101717107957927)) (node (lf 136354006221012) (lf 1130534358689366042) (lf 136354006221012) (lf 136354006221012)) (node (lf 3277089) (lf 747682203089240090) (lf 3277089) (lf 3277089))) (node (node (lf 85232590957989897477251082) (lf 85770363420700) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 106115691389105) (lf 131949851967546) (lf 106115691389105) (lf 106115691389105)) (node (lf 15369789605) (lf 1130514569895690302) (lf 15369789605) (lf 15369789605)) (node (lf 3490133) (lf 7969849215037097885734) (lf 3490133) (lf 3490133))) (node (node (lf 15235080355) (lf 126452293746728) (lf 15235080355) (lf 15235080355)) (node (lf 113263389532354) (lf 1117004865827848268) (lf 113263389532354) (lf 113263389532354)) (node (lf 69826438324271) (lf 891802890870751240) (lf 69826438324271) (lf 69826438324271)) (lf 3473791)))) (node (node (node (node (lf 548883) (lf 1105978) (lf 548883) (lf 548883)) (node (lf 30239321546787) (lf 954857684640153644) (lf 30239321546787) (lf 30239321546787)) (node (lf 1062970472097464516) (lf 8486511197877514797142) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 16175177905) (lf 972881979022753800) (lf 16175177905) (lf 16175177905))) (node (node (lf 95118293049477) (lf 123151745237016) (lf 95118293049477) (lf 95118293049477)) (node (lf 7449600047) (lf 1035944469373550644) (lf 7449600047) (lf 7449600047)) (node (lf 52232775720983) (lf 1130525561656688652) (lf 52232775720983) (lf 52232775720983)) (node (lf 3227907) (lf 7305649324896429572116) (lf 3227907) (lf 3227907))) (node (node (lf 83417800140907063963435012) (lf 85769020932124) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 136352328261814) (lf 1035933474257109050) (lf 136352328261814) (lf 136352328261814)) (node (lf 53332690001951) (lf 1130514568150859812) (lf 53332690001951) (lf 53332690001951)) (node (lf 3244337) (lf 1071947978161569824) (lf 3244337) (lf 3244337))) (node (node (lf 121506572181645) (lf 3892740136) (lf 121506572181645) (lf 121506572181645)) (node (lf 8338874188302428700867) (lf 126457528238156) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15503777959) (lf 1130525566756962392) (lf 15503777959) (lf 15503777959)) (node (lf 3375461) (lf 107764488208452) (lf 3375461) (lf 3375461)))) (node (node (node (lf 1597587) (lf 123154631229530) (lf 1597587) (lf 1597587)) (node (lf 1035927981061849222) (lf 1035922479141044268) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 7449862223) (lf 126450951569498) (lf 7449862223) (lf 7449862223)) (node (lf 2023635) (lf 6272559594774731063308) (lf 2023635) (lf 2023635))) (node (node (lf 647215) (lf 16107044888) (lf 647215) (lf 647215)) (node (lf 91882494649641645356941328) (lf 125352782102580) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 118211661586583) (lf 1130534358286712852) (lf 118211661586583) (lf 118211661586583)) (node (lf 3178765) (lf 972878684514615316) (lf 3178765) (lf 3178765))) (node (node (lf 100615985488019) (lf 85769020981276) (lf 100615985488019) (lf 100615985488019)) (node (lf 532509) (lf 112157300195386) (lf 532509) (lf 532509)) (node (lf 1843297) (lf 1130500274902138922) (lf 1843297) (lf 1843297)) (node (lf 3350935) (lf 8781415881189735350308) (lf 3350935) (lf 3350935))) (node (node (lf 6375858207) (lf 123151745237032) (lf 6375858207) (lf 6375858207)) (node (lf 1026932878448541828) (lf 15033172058) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16644964580) (lf 792714901499052040) (lf 16644964580) (lf 16644964580)) (node (lf 3244399) (lf 999907975236288582) (lf 3244399) (lf 3244399)))) (node (node (node (lf 13221601413) (lf 85769020735512) (lf 13221601413) (lf 13221601413)) (node (lf 11476942986) (lf 100061598367796) (lf 11476942986) (lf 11476942986)) (node (lf 6107603027) (lf 137998641561608) (lf 6107603027) (lf 6107603027)) (node (lf 8523800679) (lf 693631313797922828) (lf 8523800679) (lf 8523800679))) (node (node (lf 5435957261) (lf 8456454168) (lf 5435957261) (lf 5435957261)) (node (lf 3557072917) (lf 100064014319670) (lf 3557072917) (lf 3557072917)) (node (lf 66526426882073) (lf 1130493676758532122) (lf 66526426882073) (lf 66526426882073)) (node (lf 3277079) (lf 828753600967917590) (lf 3277079) (lf 3277079))) (node (node (lf 48929945329673) (lf 918820094346887196) (lf 48929945329673) (lf 48929945329673)) (node (lf 96114251527134608588390430) (lf 1035951066443415610) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 15369789635) (lf 1130522265537675312) (lf 15369789635) (lf 15369789635)) (node (lf 3342667) (lf 8781415882289246978086) (lf 3342667) (lf 3342667))) (node (node (lf 87046201075363972919820304) (lf 1032232) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 1035945575865442438) (lf 1032298) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 69826572574827) (lf 84664543035400) (lf 69826572574827) (lf 69826572574827)) (lf 3424633))) (node (node (node (lf 221195) (lf 1116987273641295896) (lf 221195) (lf 221195)) (node (lf 130304007577741) (lf 1026926274868150324) (lf 130304007577741) (lf 130304007577741)) (node (lf 1531272257522401300) (lf 138004682096648) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 25233924184) (lf 6124994653782087483412) (lf 25233924184) (lf 25233924184))) (node (node (lf 5570256915) (lf 774704901304713244) (lf 5570256915) (lf 5570256915)) (node (lf 135802505339063) (lf 918834387998048310) (lf 135802505339063) (lf 135802505339063)) (node (lf 50033349713947) (lf 138000520839200) (lf 50033349713947) (lf 50033349713947)) (node (lf 3162407) (lf 7969759136447480545306) (lf 3162407) (lf 3162407))) (node (node (lf 711654513434574986) (lf 1035913683316555804) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 12953567408) (lf 123158187999296) (lf 12953567408) (lf 12953567408)) (node (lf 15369543845) (lf 1130534361105285182) (lf 15369543845) (lf 15369543845)) (node (lf 3490135) (lf 8191327237512327004198) (lf 3490135) (lf 3490135))) (node (node (lf 1351717) (lf 131949851967528) (lf 1351717) (lf 1351717)) (node (lf 112163810721930) (lf 963886876946251860) (lf 112163810721930) (lf 112163810721930)) (node (lf 110621361578709332567638062) (lf 101166210138120) (lf 110621361578709332567638062) (lf 110621361578709332567638062)) (lf 85771235524636)))) (node (node (node (node (lf 1138821) (lf 126450682773515) (lf 1138821) (lf 1138821)) (node (lf 56628540153895) (lf 1035922479140782124) (lf 56628540153895) (lf 56628540153895)) (node (lf 8707854107422429315212) (lf 8486529212276024311894) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 974899) (lf 999906875724562440) (lf 974899) (lf 974899))) (node (node (lf 6346382602072256233604) (lf 136347495383064) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 35737416605737) (lf 117653784674356) (lf 35737416605737) (lf 35737416605737)) (node (lf 65427317907527) (lf 137998641659924) (lf 65427317907527) (lf 65427317907527)) (node (lf 3350935) (lf 8781388850795878055956) (lf 3350935) (lf 3350935))) (node (node (lf 954848892909928580) (lf 819740897981153308) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 4228341803) (lf 13690830906) (lf 4228341803) (lf 4228341803)) (node (lf 69825364451359) (lf 1130496976098770982) (lf 69825364451359) (lf 69825364451359)) (node (lf 3391797) (lf 118759604551712) (lf 3391797) (lf 3391797))) (node (node (lf 990878240020267148) (lf 131948911951912) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 11953868503918561476612) (lf 117661971955796) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 135805726941351) (lf 693631310173929480) (lf 135805726941351) (lf 135805726941351)) (node (lf 3506533) (lf 972888582535184458) (lf 3506533) (lf 3506533)))) (node (node (node (lf 872488965) (lf 9060728922) (lf 872488965) (lf 872488965)) (node (lf 26940786647049) (lf 9150593961442522431532) (lf 26940786647049) (lf 26940786647049)) (node (lf 14966972615) (lf 8456585306) (lf 14966972615) (lf 14966972615)) (node (lf 2056371) (lf 7231790286609372577804) (lf 2056371) (lf 2056371))) (node (node (lf 1302673) (lf 1026937269984591896) (lf 1302673) (lf 1302673)) (node (lf 132504104607889) (lf 8456585268) (lf 132504104607889) (lf 132504104607889)) (node (lf 9076798002144061571270) (lf 1130494776001740822) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3293453) (lf 882786896194338836) (lf 3293453) (lf 3293453))) (node (node (lf 963857191810515078) (lf 9150449837458353291292) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1564735) (lf 116555346772026) (lf 1564735) (lf 1564735)) (node (lf 53332287299617) (lf 1130512369530224682) (lf 53332287299617) (lf 53332287299617)) (node (lf 3227973) (lf 855785095276511268) (lf 3227973) (lf 3227973))) (node (node (lf 12819095703) (lf 131948912001064) (lf 12819095703) (lf 12819095703)) (node (lf 1630279) (lf 16643981402) (lf 1630279) (lf 1630279)) (node (lf 1630363545429098538) (lf 81369229328392) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3375473) (lf 1071975465952673872) (lf 3375473) (lf 3375473)))) (node (node (node (lf 1237127) (lf 94560953106456) (lf 1237127) (lf 1237127)) (node (lf 26941055131661) (lf 1080963973643681844) (lf 26941055131661) (lf 26941055131661)) (node (lf 5839151123) (lf 137999715434504) (lf 5839151123) (lf 5839151123)) (node (lf 7986798647) (lf 76971182915596) (lf 7986798647) (lf 7986798647))) (node (node (lf 3288604689) (lf 1117015860944044056) (lf 3288604689) (lf 3288604689)) (node (lf 34638307581975) (lf 864791192469504054) (lf 34638307581975) (lf 34638307581975)) (node (lf 66526963769369) (lf 138001058578458) (lf 66526963769369) (lf 66526963769369)) (node (lf 3195163) (lf 7969849206241004863510) (lf 3195163) (lf 3195163))) (node (node (lf 32437539397651) (lf 8486457122796149047324) (lf 32437539397651) (lf 32437539397651)) (node (lf 12886466742) (lf 125352782102586) (lf 12886466742) (lf 12886466742)) (node (lf 1035953273856082082) (lf 138001998348358) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3211601) (lf 855785095410728998) (lf 3211601) (lf 3211601))) (node (node (lf 2885984291) (lf 126450683035688) (lf 2885984291) (lf 2885984291)) (node (lf 58829040083011) (lf 8486457149184428113996) (lf 58829040083011) (lf 58829040083011)) (node (lf 62129856897103) (lf 12348293128) (lf 62129856897103) (lf 62129856897103)) (lf 3539321))) (node (node (node (lf 1269899) (lf 426008) (lf 1269899) (lf 1269899)) (node (lf 1062946280693907596) (lf 14362001460) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 117112149942421) (lf 1130488178260787212) (lf 117112149942421) (lf 117112149942421)) (node (lf 2056429) (lf 6125012668180596998164) (lf 2056429) (lf 2056429))) (node (node (lf 14161191059) (lf 7895981168451274506268) (lf 14161191059) (lf 14161191059)) (node (lf 105015642841239) (lf 100062672404534) (lf 105015642841239) (lf 105015642841239)) (node (lf 15101305045) (lf 138001997414432) (lf 15101305045) (lf 15101305045)) (node (lf 3309863) (lf 747687700647411744) (lf 3309863) (lf 3309863))) (node (node (lf 1286173) (lf 85770363551772) (lf 1286173) (lf 1286173)) (node (lf 5033730115) (lf 105560230543424) (lf 5033730115) (lf 5033730115)) (node (lf 61029808136231) (lf 1130534361507938372) (lf 61029808136231) (lf 61029808136231)) (node (lf 3391835) (lf 7969903260431649685546) (lf 3391835) (lf 3391835))) (node (node (lf 55528894308389) (lf 954857684640104492) (lf 55528894308389) (lf 55528894308389)) (node (lf 44535388921869) (lf 8855446078252865290324) (lf 44535388921869) (lf 44535388921869)) (node (lf 131957436235982) (lf 792726996127137800) (lf 131957436235982) (lf 131957436235982)) (lf 126450682626059))))) (node (node (node (node (node (lf 155653) (lf 9328607284) (lf 155653) (lf 155653)) (node (lf 94569074278532) (lf 819749694074175532) (lf 94569074278532) (lf 94569074278532)) (node (lf 1495239061920055308) (lf 1080980467258097748) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 16040902862) (lf 891809487940616200) (lf 16040902862) (lf 16040902862))) (node (node (lf 80999653353768227677749252) (lf 136347495333912) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 4228259887) (lf 868404) (lf 4228259887) (lf 4228259887)) (node (lf 9003002018649834406084) (lf 1130500272888872972) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1720444884563640414) (lf 81369229426708) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 14161240211) (lf 85765799706652) (lf 14161240211) (lf 14161240211)) (node (lf 9076653869361651925158) (lf 8855473083357955145782) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14832738461) (lf 138004682096672) (lf 14832738461) (lf 14832738461)) (node (lf 3195179) (lf 972867685371379744) (lf 3195179) (lf 3195179))) (node (node (lf 1946378261) (lf 11543085096) (lf 1946378261) (lf 1946378261)) (node (lf 14161584323) (lf 8855473088855513284672) (lf 14161584323) (lf 14161584323)) (node (lf 15504007367) (lf 138002265931850) (lf 15504007367) (lf 15504007367)) (node (lf 3277151) (lf 101166881570864) (lf 3277151) (lf 3277151)))) (node (node (node (lf 1204359) (lf 105561572507659) (lf 1204359) (lf 1204359)) (node (lf 10847144912193109426215) (lf 864785692495446060) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 6376005711) (lf 1026943867054456922) (lf 6376005711) (lf 6376005711)) (node (lf 2023669) (lf 999917870841004040) (lf 2023669) (lf 2023669))) (node (node (lf 253969) (lf 13690830872) (lf 253969) (lf 253969)) (node (lf 35737416572945) (lf 126450683035700) (lf 35737416572945) (lf 35737416572945)) (node (lf 122610110881991) (lf 138001058529300) (lf 122610110881991) (lf 122610110881991)) (node (lf 3383707) (lf 7453232284685629177876) (lf 3383707) (lf 3383707))) (node (node (lf 1237015) (lf 819740901202378780) (lf 1237015) (lf 1237015)) (node (lf 32439015923739) (lf 15301640250) (lf 32439015923739) (lf 32439015923739)) (node (lf 105785658223678075989245982) (lf 1130511269750145062) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3424567) (lf 999910174259494944) (lf 3424567) (lf 3424567))) (node (node (lf 4228128799) (lf 100061598367784) (lf 4228128799) (lf 4228128799)) (node (lf 125908377182403) (lf 136353669906516) (lf 125908377182403) (lf 125908377182403)) (node (lf 16711999717) (lf 972854491231649800) (lf 16711999717) (lf 16711999717)) (node (lf 3457383) (lf 972881979022901310) (lf 3457383) (lf 3457383)))) (node (node (node (lf 2483134469) (lf 774704900767711256) (lf 2483134469) (lf 2483134469)) (node (lf 58827831894059) (lf 1080958476085968940) (lf 58827831894059) (lf 58827831894059)) (node (lf 62128917192781) (lf 1035951068054077536) (lf 62128917192781) (lf 62128917192781)) (node (lf 2040053) (lf 8191020978444014092300) (lf 2040053) (lf 2040053))) (node (node (lf 1695879) (lf 116556688949272) (lf 1695879) (lf 1695879)) (node (lf 1466419) (lf 918834384642457654) (lf 1466419) (lf 1466419)) (node (lf 9076798001593970114710) (lf 1130512368188047382) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3260687) (lf 738672804677025814) (lf 3260687) (lf 3260687))) (node (node (lf 13745439023113) (lf 126454307012636) (lf 13745439023113) (lf 13745439023113)) (node (lf 69823350956087) (lf 117654858416186) (lf 69823350956087) (lf 69823350956087)) (node (lf 15101313240) (lf 1130534359763107882) (lf 15101313240) (lf 15101313240)) (node (lf 3260743) (lf 7969849213937586257956) (lf 3260743) (lf 3260743))) (node (node (lf 53328528777241) (lf 105560230330408) (lf 53328528777241) (lf 53328528777241)) (node (lf 1468229559387799623) (lf 136354475212896) (lf 1468229559387799623) (lf 1468229559387799623)) (node (lf 16175177901) (lf 82465519747080) (lf 16175177901) (lf 16175177901)) (lf 3359091))) (node (node (node (lf 22541666230281) (lf 8456044568) (lf 22541666230281) (lf 22541666230281)) (node (lf 97318390292645) (lf 123151745237044) (lf 97318390292645) (lf 97318390292645)) (node (lf 14430134419) (lf 138001460477960) (lf 14430134419) (lf 14430134419)) (node (lf 16577781975) (lf 882806691430170636) (lf 16577781975) (lf 16577781975))) (node (node (lf 1204243) (lf 8456585240) (lf 1204243) (lf 1204243)) (node (lf 11437512780695877238806) (lf 125356540198966) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 136904298930389) (lf 137999044706330) (lf 136904298930389) (lf 136904298930389)) (node (lf 3178785) (lf 8191327228716233981974) (lf 3178785) (lf 3178785))) (node (node (lf 50031738707987) (lf 8486466129995403804700) (lf 50031738707987) (lf 50031738707987)) (node (lf 4362592305) (lf 136347495776314) (lf 4362592305) (lf 4362592305)) (node (lf 1603336999258325028) (lf 138004682702958) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3375445) (lf 972878685722574886) (lf 3375445) (lf 3375445))) (node (node (lf 15235063971) (lf 125352782102568) (lf 15235063971) (lf 15235063971)) (node (lf 99740291179273090748661770) (lf 112158642487372) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 61030076833871) (lf 118753161641992) (lf 61030076833871) (lf 61030076833871)) (lf 3383707)))) (node (node (node (node (lf 286731) (lf 100059450884107) (lf 286731) (lf 286731)) (node (lf 1026915284114751620) (lf 864785690750566444) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 130305886871693) (lf 117654858448982) (lf 130305886871693) (lf 130305886871693)) (node (lf 202317723713584) (lf 118759604551688) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 95118293082253) (lf 475160) (lf 95118293082253) (lf 95118293082253)) (node (lf 7449468971) (lf 1080976068271767604) (lf 7449468971) (lf 7449468971)) (node (lf 9003002018649834291348) (lf 1130512367516958732) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3187075) (lf 6493992585651732906004) (lf 3187075) (lf 3187075))) (node (node (lf 46731190542357) (lf 1008892084880834588) (lf 46731190542357) (lf 46731190542357)) (node (lf 9076653868811560468630) (lf 12885426234) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332690034767) (lf 138001058660388) (lf 53332690034767) (lf 53332690034767)) (node (lf 3326251) (lf 101166210138144) (lf 3326251) (lf 3326251))) (node (node (lf 1946329101) (lf 1035922479140667432) (lf 1946329101) (lf 1946329101)) (node (lf 15235342531) (lf 116561923440716) (lf 15235342531) (lf 15235342531)) (node (lf 16040911015) (lf 138003205521488) (lf 16040911015) (lf 16040911015)) (node (lf 3440993) (lf 8191327243009885143088) (lf 3440993) (lf 3440993)))) (node (node (node (lf 1335435) (lf 1138794) (lf 1335435) (lf 1335435)) (node (lf 126455045701766) (lf 136350985551916) (lf 126455045701766) (lf 126455045701766)) (node (lf 7449731147) (lf 1117015860944044122) (lf 7449731147) (lf 7449731147)) (node (lf 2007219) (lf 666609712812425228) (lf 2007219) (lf 2007219))) (node (node (lf 385035) (lf 15301640216) (lf 385035) (lf 385035)) (node (lf 91882494582086001678942224) (lf 1026943867054456884) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 135804250415255) (lf 1130514567077117972) (lf 135804250415255) (lf 135804250415255)) (node (lf 3260681) (lf 7969759133148945661972) (lf 3260681) (lf 3260681))) (node (node (lf 10256777044238889312274) (lf 85767947239452) (lf 10256777044238889312274) (lf 10256777044238889312274)) (node (lf 483357) (lf 16643981370) (lf 483357) (lf 483357)) (node (lf 123160269275294) (lf 1130522264866586662) (lf 123160269275294) (lf 123160269275294)) (node (lf 3244351) (lf 7305658340891777351716) (lf 3244351) (lf 3244351))) (node (node (lf 6375596059) (lf 112155286781992) (lf 6375596059) (lf 6375596059)) (node (lf 125908377182341) (lf 125358687682646) (lf 125908377182341) (lf 125908377182341)) (node (lf 16108011748) (lf 81366008102920) (lf 16108011748) (lf 16108011748)) (node (lf 3441003) (lf 909835981749305414) (lf 3441003) (lf 3441003)))) (node (node (node (lf 4630814725) (lf 10469212184) (lf 4630814725) (lf 4630814725)) (node (lf 90068884532267569981440010) (lf 12214255668) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 12396716473473078771728) (lf 1080990361923174502) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 8523817079) (lf 675616915288408076) (lf 8523817079) (lf 8523817079))) (node (node (lf 1140957193) (lf 117654858416152) (lf 1140957193) (lf 1140957193)) (node (lf 12282388643) (lf 1035927976698921014) (lf 12282388643) (lf 12282388643)) (node (lf 48934106603545) (lf 1130525562327777302) (lf 48934106603545) (lf 48934106603545)) (node (lf 3162391) (lf 6493992586751244533782) (lf 3162391) (lf 3162391))) (node (node (lf 48929945346057) (lf 10470015004) (lf 48929945346057) (lf 48929945346057)) (node (lf 69823216705567) (lf 7114276922) (lf 69823216705567) (lf 69823216705567)) (node (lf 7181475939) (lf 1130512369932877872) (lf 7181475939) (lf 7181475939)) (node (lf 3195211) (lf 8781623046772594769956) (lf 3195211) (lf 3195211))) (node (node (lf 53330676293657) (lf 15033172008) (lf 53330676293657) (lf 53330676293657)) (node (lf 963883583311200390) (lf 131956831289446) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1080994217999302828) (lf 101165136265224) (lf 1080994217999302828) (lf 1080994217999302828)) (lf 3252619))) (node (node (node (lf 1188972293469110281) (lf 954857684640038936) (lf 1188972293469110281) (lf 1188972293469110281)) (node (lf 130303739125901) (lf 131948912001076) (lf 130303739125901) (lf 130303739125901)) (node (lf 1531272257522516036) (lf 16844980232) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 206716307161176) (lf 8191327223218675843084) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 5570207763) (lf 10469310492) (lf 5570207763) (lf 5570207763)) (node (lf 101717107957911) (lf 12214845494) (lf 101717107957911) (lf 101717107957911)) (node (lf 136354476007638) (lf 137999715434528) (lf 136354476007638) (lf 136354476007638)) (node (lf 3293473) (lf 84667764310042) (lf 3293473) (lf 3293473))) (node (node (lf 85232590957989897410068490) (lf 8412724189696705167388) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 106115624272048) (lf 112163071557696) (lf 106115624272048) (lf 106115624272048)) (node (lf 125909316706469) (lf 138001460625470) (lf 125909316706469) (lf 125909316706469)) (node (lf 3359063) (lf 8191237165519779430438) (lf 3359063) (lf 3359063))) (node (node (lf 12013887651) (lf 131948912394280) (lf 12013887651) (lf 12013887651)) (node (lf 927853687049044106) (lf 1117004866230616140) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 69826438291535) (lf 90165322481672) (lf 69826438291535) (lf 69826438291535)) (lf 3506559)))) (node (node (node (node (lf 548899) (lf 9060433978) (lf 548899) (lf 548899)) (node (lf 56627600613411) (lf 94564040261676) (lf 56627600613411) (lf 56627600613411)) (node (lf 990904631520952460) (lf 1008923971389489238) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 132507124990128) (lf 909834881834975240) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 112710479093893) (lf 126450682773528) (lf 112710479093893) (lf 112710479093893)) (node (lf 1450033) (lf 116555346772020) (lf 1450033) (lf 1450033)) (node (lf 48934106488855) (lf 1130534357749841932) (lf 48934106488855) (lf 48934106488855)) (node (lf 3252619) (lf 738671708118220820) (lf 3252619) (lf 3252619))) (node (node (lf 117108525670547) (lf 1080949679992504348) (lf 117108525670547) (lf 117108525670547)) (node (lf 136352328261814) (lf 105560230330426) (lf 136352328261814) (lf 136352328261814)) (node (lf 69825498701855) (lf 137999715794980) (lf 69825498701855) (lf 69825498701855)) (node (lf 3260721) (lf 972870983906312224) (lf 3260721) (lf 3260721))) (node (node (lf 86321998758028) (lf 426024) (lf 86321998758028) (lf 86321998758028)) (node (lf 1613893) (lf 13691076684) (lf 1613893) (lf 1613893)) (node (lf 131407143526599) (lf 1130534362850115672) (lf 131407143526599) (lf 131407143526599)) (node (lf 3391845) (lf 972885284000301124) (lf 3391845) (lf 3391845)))) (node (node (node (lf 1597603) (lf 126452897726554) (lf 1597603) (lf 1597603)) (node (lf 26940786663461) (lf 94565114265644) (lf 26940786663461) (lf 26940786663461)) (node (lf 13893198023) (lf 1080990361923141722) (lf 13893198023) (lf 13893198023)) (node (lf 2023603) (lf 6493920523659648335884) (lf 2023603) (lf 2023603))) (node (node (lf 9961593105864873607178) (lf 16643981336) (lf 9961593105864873607178) (lf 9961593105864873607178)) (node (lf 106114751766673) (lf 1080990361923141684) (lf 106114751766673) (lf 106114751766673)) (node (lf 135804653068487) (lf 1130488178931875862) (lf 135804653068487) (lf 135804653068487)) (node (lf 3195149) (lf 999900282278887444) (lf 3195149) (lf 3195149))) (node (node (lf 118209782145171) (lf 1080949679992553500) (lf 118209782145171) (lf 118209782145171)) (node (lf 434221) (lf 112158642372666) (lf 434221) (lf 434221)) (node (lf 53332690018385) (lf 138001058709546) (lf 53332690018385) (lf 53332690018385)) (node (lf 3547567) (lf 828759099465662500) (lf 3547567) (lf 3547567))) (node (node (lf 10671579287) (lf 125351036928040) (lf 10671579287) (lf 10671579287)) (node (lf 1026937276495052932) (lf 15435874394) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 61030076604459) (lf 101165002031112) (lf 61030076604459) (lf 61030076604459)) (node (lf 3285391) (lf 999910174259544138) (lf 3285391) (lf 3285391)))) (node (node (node (lf 11074183301) (lf 1080949679992307736) (lf 11074183301) (lf 11074183301)) (node (lf 1417261) (lf 1008906378532012084) (lf 1417261) (lf 1417261)) (node (lf 5704933443) (lf 137998775795720) (lf 5704933443) (lf 5704933443)) (node (lf 8523800663) (lf 738667307118886924) (lf 8523800663) (lf 8523800663))) (node (node (lf 2214731785) (lf 1026943867054456856) (lf 2214731785) (lf 2214731785)) (node (lf 1387137825643986964) (lf 864791190053584950) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 66526963769429) (lf 1130494776270176282) (lf 66526963769429) (lf 66526963769429)) (node (lf 3293463) (lf 7969741119849947774998) (lf 3293463) (lf 3293463))) (node (node (lf 48930482233353) (lf 7896161312436369653788) (lf 48930482233353) (lf 48930482233353)) (node (lf 96114251522628260181950494) (lf 123152416636986) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 15369789603) (lf 1130525564072607792) (lf 15369789603) (lf 15369789603)) (node (lf 3375437) (lf 828759099599880230) (lf 3375437) (lf 3375437))) (node (node (lf 87046201075363972919787536) (lf 112156226453544) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 8486466157489704943750) (lf 136355548954736) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 62129856929871) (lf 90162369658888) (lf 62129856929871) (lf 62129856929871)) (lf 3449251))) (node (node (node (lf 352267) (lf 94566456066072) (lf 352267) (lf 352267)) (node (lf 130303739076749) (lf 1116998268757737524) (lf 130303739076749) (lf 130303739076749)) (node (lf 119311307530437) (lf 1103463281961631756) (lf 119311307530437) (lf 119311307530437)) (node (lf 16712130745) (lf 828744804740546580) (lf 16712130745) (lf 16712130745))) (node (node (lf 10134659219) (lf 6715389547731715719196) (lf 10134659219) (lf 10134659219)) (node (lf 101717107859607) (lf 963870384271835190) (lf 101717107859607) (lf 101717107859607)) (node (lf 1558297154224275530) (lf 16845832224) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3211559) (lf 972878684917268506) (lf 3211559) (lf 3211559))) (node (node (lf 86871888846986) (lf 8855473069064303984668) (lf 86871888846986) (lf 86871888846986)) (node (lf 12953518256) (lf 12885770304) (lf 12953518256) (lf 12953518256)) (node (lf 9003074083391570215076) (lf 1130512371275055172) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3178841) (lf 8781623047872106397734) (lf 3178841) (lf 3178841))) (node (node (lf 29139809902627) (lf 819749693805723692) (lf 29139809902627) (lf 29139809902627)) (node (lf 113263322349706) (lf 1080980466318393428) (lf 113263322349706) (lf 113263322349706)) (node (lf 110621361578709332299202606) (lf 891803990382395400) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (lf 85771235573788)))) (node (node (node (node (lf 1204357) (lf 126453166161978) (lf 1204357) (lf 1204357)) (node (lf 56628540203047) (lf 94565114003500) (lf 56628540203047) (lf 56628540203047)) (node (lf 1062970472097415308) (lf 1026938371241181270) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 811091) (lf 111056043720712) (lf 811091) (lf 811091))) (node (node (lf 7526974222789667537028) (lf 8456192024) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 26941055115281) (lf 1008923970718318644) (lf 26941055115281) (lf 26941055115281)) (node (lf 52232641372183) (lf 1130493676355878932) (lf 52232641372183) (lf 52232641372183)) (node (lf 3449251) (lf 6494001592850987663380) (lf 3449251) (lf 3449251))) (node (node (lf 116558702747794) (lf 100066027552796) (lf 116558702747794) (lf 116558702747794)) (node (lf 4228341787) (lf 14227767354) (lf 4228341787) (lf 4228341787)) (node (lf 69825364418639) (lf 1130500274633703462) (lf 69825364418639) (lf 69825364418639)) (node (lf 3473717) (lf 972881979022753824) (lf 3473717) (lf 3473717))) (node (node (lf 120956816359564) (lf 8456142888) (lf 120956816359564) (lf 120956816359564)) (node (lf 11953940561512599404548) (lf 123159530176596) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 131407143297191) (lf 76967961526280) (lf 131407143297191) (lf 131407143297191)) (node (lf 3539301) (lf 118759604551760) (lf 3539301) (lf 3539301)))) (node (node (node (lf 1409359877) (lf 9329164378) (lf 1409359877) (lf 1409359877)) (node (lf 1333091880732491784) (lf 1026915281496997932) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 16040714439) (lf 131949851967578) (lf 16040714439) (lf 16040714439)) (node (lf 1859795) (lf 7305577262904345001996) (lf 1859795) (lf 1859795))) (node (node (lf 1695889) (lf 1035944469373550616) (lf 1695889) (lf 1695889)) (node (lf 105564995944592) (lf 1117024657037197364) (lf 105564995944592) (lf 105564995944592)) (node (lf 8191327264458147414166) (lf 1130496975025029142) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3326221) (lf 909808493958610964) (lf 3326221) (lf 3326221))) (node (node (lf 963870385950048390) (lf 112160655638556) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 35738356244535) (lf 1080980466318344250) (lf 35738356244535) (lf 35738356244535)) (node (lf 1585320401457315920) (lf 1130514568553513002) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3342661) (lf 882806693040783396) (lf 3342661) (lf 3342661))) (node (node (lf 14966579351) (lf 136347495383080) (lf 14966579351) (lf 14966579351)) (node (lf 56630687883331) (lf 1032282) (lf 56630687883331) (lf 56630687883331)) (node (lf 1630361895557480490) (lf 972858889278226440) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 3408241))) (node (node (node (lf 1368199) (lf 3489988632) (lf 1368199) (lf 1368199)) (node (lf 24741897609229) (lf 100064014286900) (lf 24741897609229) (lf 24741897609229)) (node (lf 14430150867) (lf 137999849668616) (lf 14430150867) (lf 14430150867)) (node (lf 7986667575) (lf 828753600296828940) (lf 7986667575) (lf 7986667575))) (node (node (lf 5436088337) (lf 123153758814232) (lf 5436088337) (lf 5436088337)) (node (lf 65425170161703) (lf 112162400469046) (lf 65425170161703) (lf 65425170161703)) (node (lf 12691792317210438565912) (lf 1130507970409906202) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 3244315) (lf 7453367393773962166294) (lf 3244315) (lf 3244315))) (node (node (lf 50029725442067) (lf 954848890023739420) (lf 50029725442067) (lf 50029725442067)) (node (lf 12886466718) (lf 126450951569466) (lf 12886466718) (lf 12886466718)) (node (lf 1876069) (lf 138002266783818) (lf 1876069) (lf 1876069)) (node (lf 3244369) (lf 882806693175001126) (lf 3244369) (lf 3244369))) (node (node (lf 2886000675) (lf 7114276904) (lf 2886000675) (lf 2886000675)) (node (lf 58829979623499) (lf 8855392030659290234956) (lf 58829979623499) (lf 58829979623499)) (node (lf 62129856897071) (lf 104457765650440) (lf 62129856897071) (lf 62129856897071)) (lf 3187075))) (node (node (node (lf 1400971) (lf 125351036878872) (lf 1400971) (lf 1400971)) (node (lf 1062944631225090188) (lf 737332) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 121510599237829) (lf 137998104789004) (lf 121510599237829) (lf 121510599237829)) (node (lf 2056413) (lf 693635711844433940) (lf 2056413) (lf 2056413))) (node (node (lf 10403111059) (lf 774704903854850076) (lf 10403111059) (lf 10403111059)) (node (lf 100617327796375) (lf 1080963973643976758) (lf 100617327796375) (lf 100617327796375)) (node (lf 15101305037) (lf 138002265882656) (lf 15101305037) (lf 15101305037)) (node (lf 3326247) (lf 792723697592205344) (lf 3326247) (lf 3326247))) (node (node (lf 18143888236565) (lf 9150666010240467468316) (lf 18143888236565) (lf 18143888236565)) (node (lf 5033746499) (lf 1080969471202115648) (lf 5033746499) (lf 5033746499)) (node (lf 65427854647335) (lf 1130514570432561222) (lf 65427854647335) (lf 65427854647335)) (node (lf 3440987) (lf 972870983906623530) (lf 3440987) (lf 3440987))) (node (node (lf 55528894341157) (lf 1008900880973856812) (lf 55528894341157) (lf 55528894341157)) (node (lf 42336231399437) (lf 9150593983432754987092) (lf 42336231399437) (lf 42336231399437)) (node (lf 16108085478) (lf 101166478606344) (lf 16108085478) (lf 16108085478)) (lf 126453166161960))))) (node (node (node (node (node (lf 286725) (lf 1105972) (lf 286725) (lf 286725)) (node (lf 125355869642914) (lf 100067101294636) (lf 125355869642914) (lf 125355869642914)) (node (lf 121509793849541) (lf 1008923970718351446) (lf 121509793849541) (lf 121509793849541)) (node (lf 1974385) (lf 972874282441244680) (lf 1974385) (lf 1974385))) (node (node (lf 81000833945388945089052676) (lf 8456142872) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 7449485359) (lf 16107044916) (lf 7449485359) (lf 7449485359)) (node (lf 9003002018649834406036) (lf 138001058463756) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1720444884563640382) (lf 972858889278324756) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 7748434236364146507923) (lf 864776894657495068) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9076653869361651925142) (lf 1035927978309894198) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1008927826794610844) (lf 1130494776941264932) (lf 1008927826794610844) (lf 1008927826794610844)) (node (lf 3244331) (lf 999889283538255904) (lf 3244331) (lf 3244331))) (node (node (lf 18143888187405) (lf 963864884028997672) (lf 18143888187405) (lf 18143888187405)) (node (lf 15235326147) (lf 1080969471202246720) (lf 15235326147) (lf 15235326147)) (node (lf 15504007335) (lf 1130522267282505802) (lf 15504007335) (lf 15504007335)) (node (lf 3318163) (lf 1071957878195994672) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1335431) (lf 13691347020) (lf 1335431) (lf 1335431)) (node (lf 10847144912193109418018) (lf 864785694911365164) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 7449747535) (lf 1035951066443415642) (lf 7449747535) (lf 7449747535)) (node (lf 2056437) (lf 1071975465952673800) (lf 2056437) (lf 2056437))) (node (node (lf 385041) (lf 14227767320) (lf 385041) (lf 385041)) (node (lf 62126769446953) (lf 7114276916) (lf 62126769446953) (lf 62126769446953)) (node (lf 122610110881943) (lf 1130507970007253012) (lf 122610110881943) (lf 122610110881943)) (node (lf 3178761) (lf 747678907372978196) (lf 3178761) (lf 3178761))) (node (node (lf 47832447000599) (lf 864776894657544220) (lf 47832447000599) (lf 47832447000599)) (node (lf 532539) (lf 15435874362) (lf 532539) (lf 532539)) (node (lf 123160269340878) (lf 1130512369261789222) (lf 123160269340878) (lf 123160269340878)) (node (lf 3473719) (lf 118753162035232) (lf 3473719) (lf 3473719))) (node (node (lf 6375612447) (lf 100064014286888) (lf 6375612447) (lf 6375612447)) (node (lf 125908377247941) (lf 14228111444) (lf 125908377247941) (lf 125908377247941)) (node (lf 16712081639) (lf 999876089398525960) (lf 16712081639) (lf 16712081639)) (node (lf 3539303) (lf 8191327250706466537534) (lf 3539303) (lf 3539303)))) (node (node (node (lf 4630618117) (lf 85765396856856) (lf 4630618117) (lf 4630618117)) (node (lf 90067113590792198824411146) (lf 94566456573996) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 12396644407632502292496) (lf 1080987063388291168) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 2007269) (lf 8781316788803793485836) (lf 2007269) (lf 2007269))) (node (node (lf 1695903) (lf 117653784674328) (lf 1695903) (lf 1695903)) (node (lf 3691421747) (lf 954863182198292534) (lf 3691421747) (lf 3691421747)) (node (lf 1777753) (lf 1130514567211335702) (lf 1777753) (lf 1777753)) (node (lf 3293455) (lf 855766396733489174) (lf 3293455) (lf 3293455))) (node (node (lf 48929945346069) (lf 10469851164) (lf 48929945346069) (lf 48929945346069)) (node (lf 34638576148527) (lf 117656200593466) (lf 34638576148527) (lf 34638576148527)) (node (lf 15101296856) (lf 138001058758704) (lf 15101296856) (lf 15101296856)) (node (lf 3293511) (lf 7969876235535350530084) (lf 3293511) (lf 3293511))) (node (node (lf 53330676293661) (lf 1080969471201902632) (lf 53330676293661) (lf 53330676293661)) (node (lf 12027736550504854511682) (lf 15033417824) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 15906676941) (lf 738672804676943880) (lf 15906676941) (lf 15906676941)) (lf 3391859))) (node (node (node (lf 9740061028098951421956) (lf 94561490010136) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 97318390292621) (lf 125351036928052) (lf 97318390292621) (lf 97318390292621)) (node (lf 963886882651390098) (lf 138001863180296) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 16577781943) (lf 909828289194442764) (lf 16577781943) (lf 16577781943))) (node (node (lf 1543675923) (lf 774704900767809564) (lf 1543675923) (lf 1543675923)) (node (lf 11437512784544503480342) (lf 126456051843126) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1117015867454570708) (lf 1130522264061280282) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3211553) (lf 8781650060673777647638) (lf 3211553) (lf 3211553))) (node (node (lf 85231410240267290920763402) (lf 1035913683048022044) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 4362592289) (lf 8456585274) (lf 4362592289) (lf 4362592289)) (node (lf 195719848296484) (lf 1130511271360757822) (lf 195719848296484) (lf 195719848296484)) (node (lf 3391829) (lf 999900283486847014) (lf 3391829) (lf 3391829))) (node (node (lf 11476983971) (lf 126450951569448) (lf 11476983971) (lf 11476983971)) (node (lf 99740291233317385855918090) (lf 9150593979034708475980) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 61030076833839) (lf 792723697592205320) (lf 61030076833839) (lf 61030076833839)) (lf 3408255)))) (node (node (node (node (lf 548875) (lf 864791188308672523) (lf 548875) (lf 548875)) (node (lf 125355869642884) (lf 11543199788) (lf 125355869642884) (lf 125355869642884)) (node (lf 121509793800333) (lf 117656200626262) (lf 121509793800333) (lf 121509793800333)) (node (lf 202317723467824) (lf 122058139484168) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 112710479126669) (lf 112155286781976) (lf 112710479126669) (lf 112710479126669)) (node (lf 4228243495) (lf 1008922871206674484) (lf 4228243495) (lf 4228243495)) (node (lf 1761367) (lf 1130514566540247052) (lf 1761367) (lf 1761367)) (node (lf 3195139) (lf 7010501419716539875348) (lf 3195139) (lf 3195139))) (node (node (lf 46732801155093) (lf 1026906483658752028) (lf 46732801155093) (lf 46732801155093)) (node (lf 136902151184567) (lf 105559156588602) (lf 136902151184567) (lf 136902151184567)) (node (lf 69825498701915) (lf 1130507971080994852) (lf 69825498701915) (lf 69825498701915)) (node (lf 3178801) (lf 91264834125856) (lf 3178801) (lf 3178801))) (node (node (lf 86322065875085) (lf 94565113888808) (lf 86322065875085) (lf 86322065875085)) (node (lf 14161633475) (lf 13690945612) (lf 14161633475) (lf 14161633475)) (node (lf 16577781959) (lf 138003608223824) (lf 16577781959) (lf 16577781959)) (node (lf 3490145) (lf 8781623053369664536624) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1597579) (lf 117656804606038) (lf 1597579) (lf 1597579)) (node (lf 1035927981061849222) (lf 11543756844) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 6375989319) (lf 123153758814298) (lf 6375989319) (lf 6375989319)) (node (lf 2056439) (lf 6051198665889813790732) (lf 2056439) (lf 2056439))) (node (node (lf 385055) (lf 15435874328) (lf 385055) (lf 385055)) (node (lf 91882494649641645491191824) (lf 1117015860944044084) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 122609976631495) (lf 137998642053140) (lf 122609976631495) (lf 122609976631495)) (node (lf 3293449) (lf 7969786154746709934100) (lf 3293449) (lf 3293449))) (node (node (lf 10256777044239291973655) (lf 1008892084880883740) (lf 10256777044239291973655) (lf 10256777044239291973655)) (node (lf 532533) (lf 1032250) (lf 532533) (lf 532533)) (node (lf 1008928926440472734) (lf 1130525563401519142) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3277119) (lf 7969741127546529169444) (lf 3277119) (lf 3277119))) (node (node (lf 4228112407) (lf 116553870164008) (lf 4228112407) (lf 4228112407)) (node (lf 1026937276964839618) (lf 136353804124246) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 16644882660) (lf 738671705165299720) (lf 16644882660) (lf 16644882660)) (node (lf 3457387) (lf 8191264204709729747014) (lf 3457387) (lf 3457387)))) (node (node (node (lf 10000375941) (lf 1026906483658555416) (lf 10000375941) (lf 10000375941)) (node (lf 11544125578) (lf 918834384642424884) (lf 11544125578) (lf 11544125578)) (node (lf 12396716473473078755344) (lf 1080990362862747750) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 8121147495) (lf 6051225687487578062860) (lf 8121147495) (lf 8121147495))) (node (node (lf 2214731789) (lf 117656200593432) (lf 2214731789) (lf 2214731789)) (node (lf 12282388627) (lf 100062672142390) (lf 12282388627) (lf 12282388627)) (node (lf 66526963769431) (lf 1130534358420930582) (lf 66526963769431) (lf 66526963769431)) (node (lf 3211543) (lf 7969732112650693017622) (lf 3211543) (lf 3211543))) (node (node (lf 18143619751945) (lf 8486421093999130017820) (lf 18143619751945) (lf 18143619751945)) (node (lf 96111964126363120197550110) (lf 131948912263226) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 7181492323) (lf 1130514568956166192) (lf 7181492323) (lf 7181492323)) (node (lf 3244363) (lf 828755801064947750) (lf 3244363) (lf 3244363))) (node (node (lf 87045020344130017658339344) (lf 15435874344) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 1035941177349128326) (lf 15436071014) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1957999) (lf 855766396733407240) (lf 1957999) (lf 1957999)) (lf 3375481))) (node (node (node (lf 1138699) (lf 94564040146968) (lf 1138699) (lf 1138699)) (node (lf 97318390243469) (lf 136347495383092) (lf 97318390243469) (lf 97318390243469)) (node (lf 1531272257522515988) (lf 138003205521416) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 25233924214) (lf 8781623033578455236620) (lf 25233924214) (lf 25233924214))) (node (node (lf 1812127763) (lf 918820090991149084) (lf 1812127763) (lf 1812127763)) (node (lf 105015777091751) (lf 8486421108292781178934) (lf 105015777091751) (lf 105015777091751)) (node (lf 136354476007636) (lf 137999849668640) (lf 136354476007636) (lf 136354476007636)) (node (lf 3326241) (lf 7969732114849716273178) (lf 3326241) (lf 3326241))) (node (node (lf 87421711769747) (lf 8486511165991677591580) (lf 87421711769747) (lf 87421711769747)) (node (lf 106115624272048) (lf 116561118134336) (lf 106115624272048) (lf 106115624272048)) (node (lf 15906676933) (lf 1130522266477199422) (lf 15906676933) (lf 15906676933)) (node (lf 3408215) (lf 972868784883367974) (lf 3408215) (lf 3408215))) (node (node (lf 15235113123) (lf 136347495776296) (lf 15235113123) (lf 15235113123)) (node (lf 927853687049044106) (lf 8486466160781729382484) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 69826438291503) (lf 972867685371379720) (lf 69826438291503) (lf 69826438291503)) (lf 2684551179)))) (node (node (node (node (lf 9518817198302440800260) (lf 9328869434) (lf 9518817198302440800260) (lf 9518817198302440800260)) (node (lf 30239724216359) (lf 1008900880973905964) (lf 30239724216359) (lf 30239724216359)) (node (lf 1062962225558880396) (lf 9150593984532266614870) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 974947) (lf 107757508788232) (lf 974947) (lf 974947))) (node (node (lf 112711552835717) (lf 7114014744) (lf 112711552835717) (lf 112711552835717)) (node (lf 35737416622121) (lf 1080980466318344244) (lf 35737416622121) (lf 35737416622121)) (node (lf 52232641470535) (lf 1130485979774369812) (lf 52232641470535) (lf 52232641470535)) (node (lf 3293443) (lf 7969732111551181389844) (lf 3293443) (lf 3293443))) (node (node (lf 117108525670533) (lf 1116978477548339228) (lf 117108525670533) (lf 117108525670533)) (node (lf 16644513974) (lf 1080969471201902650) (lf 16644513974) (lf 16644513974)) (node (lf 52232909938767) (lf 1130525563267301412) (lf 52232909938767) (lf 52232909938767)) (node (lf 3309873) (lf 107764488110112) (lf 3309873) (lf 3309873))) (node (node (lf 120956816408724) (lf 123151745187880) (lf 120956816408724) (lf 120956816408724)) (node (lf 55531042086981) (lf 136353133035596) (lf 55531042086981) (lf 55531042086981)) (node (lf 127008828350631) (lf 1130534363252768862) (lf 127008828350631) (lf 127008828350631)) (node (lf 3424613) (lf 1071964475802632260) (lf 3424613) (lf 3424613)))) (node (node (node (lf 7158066364012550996100) (lf 9329000538) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 22542605918217) (lf 94566456442924) (lf 22542605918217) (lf 22542605918217)) (node (lf 14966972619) (lf 126452293746778) (lf 14966972619) (lf 14966972619)) (node (lf 2056419) (lf 828743704692031500) (lf 2056419) (lf 2056419))) (node (node (lf 1187979) (lf 1032216) (lf 1187979) (lf 1187979)) (node (lf 132504104607917) (lf 126452293746740) (lf 132504104607917) (lf 132504104607917)) (node (lf 122609976533143) (lf 137998775877654) (lf 122609976533143) (lf 122609976533143)) (node (lf 3244301) (lf 7969849205141493235732) (lf 3244301) (lf 3244301))) (node (node (lf 118209782210711) (lf 864776896402423836) (lf 118209782210711) (lf 118209782210711)) (node (lf 434205) (lf 1008922871206674490) (lf 434205) (lf 434205)) (node (lf 53332690018337) (lf 1130507971483648042) (lf 53332690018337) (lf 53332690018337)) (node (lf 3178821) (lf 7305703376888051138596) (lf 3178821) (lf 3178821))) (node (node (lf 12819095707) (lf 126450682773544) (lf 12819095707) (lf 12819095707)) (node (lf 8412670172895966150788) (lf 868442) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 58830516477995) (lf 855765297221763080) (lf 58830516477995) (lf 58830516477995)) (node (lf 3309935) (lf 8191327257303536304202) (lf 3309935) (lf 3309935)))) (node (node (node (lf 13221666949) (lf 1116978477548142616) (lf 13221666949) (lf 13221666949)) (node (lf 26941055131685) (lf 1026920777309929524) (lf 26941055131685) (lf 26941055131685)) (node (lf 5704933395) (lf 137999044263944) (lf 5704933395) (lf 5704933395)) (node (lf 8523800631) (lf 747674506507845644) (lf 8523800631) (lf 8523800631))) (node (node (lf 3288473609) (lf 1035951066443415576) (lf 3288473609) (lf 3288473609)) (node (lf 1499191) (lf 8486367065097252634678) (lf 1499191) (lf 1499191)) (node (lf 53332287332377) (lf 1130496975293464602) (lf 53332287332377) (lf 53332287332377)) (node (lf 3326231) (lf 7969786155846221561878) (lf 3326231) (lf 3326231))) (node (node (lf 1269787) (lf 954848888949997596) (lf 1269787) (lf 1269787)) (node (lf 106115691372703) (lf 1117015860944044090) (lf 106115691372703) (lf 106115691372703)) (node (lf 15504007363) (lf 1130534360165761072) (lf 15504007363) (lf 15504007363)) (node (lf 3391821) (lf 7305703377987562766374) (lf 3391821) (lf 3391821))) (node (node (lf 1335331) (lf 1117004865827602472) (lf 1335331) (lf 1335331)) (node (lf 1663051) (lf 16107159664) (lf 1663051) (lf 1663051)) (node (lf 62129856929839) (lf 91262015504392) (lf 62129856929839) (lf 62129856929839)) (lf 3473785))) (node (node (node (lf 614411) (lf 100059182432280) (lf 614411) (lf 614411)) (node (lf 792728653582860428) (lf 13690830900) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 119311307530389) (lf 1130484879725854732) (lf 119311307530389) (lf 119311307530389)) (node (lf 16711884985) (lf 7969669061156398088212) (lf 16711884985) (lf 16711884985))) (node (node (lf 10403094675) (lf 774704901707366428) (lf 10403094675) (lf 10403094675)) (node (lf 135802102669479) (lf 1008906378532306998) (lf 135802102669479) (lf 135802102669479)) (node (lf 1558297154224275482) (lf 138001460477984) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3227943) (lf 7969849208440028119066) (lf 3227943) (lf 3227943))) (node (node (lf 85772310036618) (lf 1035913684658733084) (lf 85772310036618) (lf 85772310036618)) (node (lf 1597507) (lf 136352327729216) (lf 1597507) (lf 1597507)) (node (lf 1892455) (lf 138001863278660) (lf 1892455) (lf 1892455)) (node (lf 3227993) (lf 828759099868315690) (lf 3227993) (lf 3227993))) (node (node (lf 29140078370853) (lf 94561892728876) (lf 29140078370853) (lf 29140078370853)) (node (lf 1679437) (lf 116556688998484) (lf 1679437) (lf 1679437)) (node (lf 110621361574202983892762670) (lf 972868784883023880) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (lf 94560953106443)))) (node (node (node (node (lf 1335429) (lf 9060565050) (lf 1335429) (lf 1335429)) (node (lf 10846928735012546469922) (lf 1080958476085575724) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 1695823) (lf 1035945569153761366) (lf 1695823) (lf 1695823)) (node (lf 811059) (lf 972888576092618760) (lf 811059) (lf 811059))) (node (node (lf 7527046280383705464964) (lf 12885426200) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 62125695672361) (lf 1035945568885194804) (lf 62125695672361) (lf 62125695672361)) (node (lf 103367511432038939215151126) (lf 1130494775867523092) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3482023) (lf 828753600833699860) (lf 3482023) (lf 3482023))) (node (node (lf 116558232961156) (lf 7527091322972686172188) (lf 116558232961156) (lf 116558232961156)) (node (lf 3959775259) (lf 14362001466) (lf 3959775259) (lf 3959775259)) (node (lf 105784551419033653416149022) (lf 134702523793446) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3506485) (lf 972885277557686304) (lf 3506485) (lf 3506485))) (node (node (lf 1302559) (lf 100059450884136) (lf 1302559) (lf 1302559)) (node (lf 11953940565910645915652) (lf 126458065109076) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 135805189808295) (lf 882782497342062600) (lf 135805189808295) (lf 135805189808295)) (node (lf 3359079) (lf 130854232637520) (lf 3359079) (lf 3359079)))) (node (node (node (lf 2483101701) (lf 126452293746699) (lf 2483101701) (lf 2483101701)) (node (lf 1400875) (lf 1035922479409578028) (lf 1400875) (lf 1400875)) (node (lf 16040845519) (lf 8486529217773582450784) (lf 16040845519) (lf 16040845519)) (node (lf 1859763) (lf 7453151215494289850380) (lf 1859763) (lf 1859763))) (node (node (lf 1302667) (lf 116555346771992) (lf 1302667) (lf 1302667)) (node (lf 131954281685164) (lf 131949851967540) (lf 131954281685164) (lf 131954281685164)) (node (lf 9076798002144061571222) (lf 1130500273559961622) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3162383) (lf 972858889278717972) (lf 3162383) (lf 3162383))) (node (node (lf 963870386419851398) (lf 116558702215196) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 35738356244527) (lf 116556688949306) (lf 35738356244527) (lf 35738356244527)) (node (lf 1585320401054597152) (lf 138000118448170) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3162439) (lf 101166076264484) (lf 3162439) (lf 3162439))) (node (node (lf 14966841503) (lf 8456192040) (lf 14966841503) (lf 14966841503)) (node (lf 1468220762757849154) (lf 126458870415456) (lf 1468220762757849154) (lf 1468220762757849154)) (node (lf 13355938164155175485482) (lf 999880487445102600) (lf 13355938164155175485482) (lf 13355938164155175485482)) (lf 3441009))) (node (node (node (lf 1630343) (lf 105557411561496) (lf 1630343) (lf 1630343)) (node (lf 3288703013) (lf 105557411708980) (lf 3288703013) (lf 3288703013)) (node (lf 14295916739) (lf 138000118136840) (lf 14295916739) (lf 14295916739)) (node (lf 16712130791) (lf 8191102043237306908684) (lf 16712130791) (lf 16712130791))) (node (node (lf 5436219409) (lf 1035953265466703896) (lf 5436219409) (lf 5436219409)) (node (lf 11437260579116744491030) (lf 116560447045686) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 123709622509781) (lf 1130511268944838682) (lf 123709622509781) (lf 123709622509781)) (node (lf 3277083) (lf 882787995705966614) (lf 3277083) (lf 3277083))) (node (node (lf 50031738724379) (lf 8855392004271011168284) (lf 50031738724379) (lf 50031738724379)) (node (lf 105565935550622) (lf 1080990361923141690) (lf 105565935550622) (lf 105565935550622)) (node (lf 55531981545509) (lf 16845832272) (lf 55531981545509) (lf 55531981545509)) (node (lf 3260753) (lf 891813892429758502) (lf 3260753) (lf 3260753))) (node (node (lf 11208532131) (lf 131948912263208) (lf 11208532131) (lf 11208532131)) (node (lf 58829979639883) (lf 1035940071327088716) (lf 58829979639883) (lf 58829979639883)) (node (lf 69826572574799) (lf 107756703186952) (lf 69826572574799) (lf 69826572574799)) (lf 3219847))) (node (node (node (lf 1663115) (lf 126450682724376) (lf 1663115) (lf 1663115)) (node (lf 1062946280693858444) (lf 15033172020) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 121510599237781) (lf 1130493675819008012) (lf 121510599237781) (lf 121510599237781)) (node (lf 1941725) (lf 738671705165398036) (lf 1941725) (lf 1941725))) (node (node (lf 12013723795) (lf 8412490002516081475612) (lf 12013723795) (lf 12013723795)) (node (lf 105015642742935) (lf 100064014581814) (lf 105015642742935) (lf 105015642742935)) (node (lf 15101304989) (lf 16844980256) (lf 15101304989) (lf 15101304989)) (node (lf 3408169) (lf 101166075904032) (lf 3408169) (lf 3408169))) (node (node (lf 18143888236557) (lf 1080949680932519964) (lf 18143888236557) (lf 18143888236557)) (node (lf 6644359235) (lf 105561572720704) (lf 6644359235) (lf 6644359235)) (node (lf 13208400242012121219142) (lf 138001997496390) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3473755) (lf 8191327239711350259754) (lf 3473755) (lf 3473755))) (node (node (lf 88253503491431971867082756) (lf 1026915279751774252) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 44535388872717) (lf 1008922873220038740) (lf 44535388872717) (lf 44535388872717)) (node (lf 131957436235982) (lf 972870983906312200) (lf 131957436235982) (lf 131957436235982)) (lf 9329000488))))) (node (node (node (node (node (lf 548869) (lf 126450682724363) (lf 548869) (lf 548869)) (node (lf 1026915284114751620) (lf 8412535047308448284716) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 112713566560397) (lf 1026938369496268886) (lf 112713566560397) (lf 112713566560397)) (node (lf 62129856716849) (lf 111063023042568) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 81000834017446539126980612) (lf 12214255640) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3154468903) (lf 16643981364) (lf 3154468903) (lf 3154468903)) (node (lf 9002984002601856041108) (lf 1130507969470382092) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1720444884563509310) (lf 1071938082556870676) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 1220629) (lf 10469408796) (lf 1220629) (lf 1220629)) (node (lf 9076626847213796245654) (lf 1080963973644107830) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1826911) (lf 1130496975964553252) (lf 1826911) (lf 1826911)) (node (lf 3260715) (lf 1071946878649925664) (lf 3260715) (lf 3260715))) (node (node (lf 2214830101) (lf 94564040146984) (lf 2214830101) (lf 2214830101)) (node (lf 13624729795) (lf 105561572851776) (lf 13624729795) (lf 13624729795)) (node (lf 16577847527) (lf 1130525565817438282) (lf 16577847527) (lf 16577847527)) (node (lf 3375457) (lf 8191237171017337569328) (lf 3375457) (lf 3375457)))) (node (node (node (lf 1597575) (lf 15033171979) (lf 1597575) (lf 1597575)) (node (lf 127005875298467) (lf 116559775957036) (lf 127005875298467) (lf 127005875298467)) (node (lf 5302214727) (lf 123152416637018) (lf 5302214727) (lf 5302214727)) (node (lf 2007267) (lf 5534689831825006821388) (lf 2007267) (lf 2007267))) (node (node (lf 647185) (lf 14362001432) (lf 647185) (lf 647185)) (node (lf 62125695639569) (lf 131948912263220) (lf 62125695639569) (lf 62125695639569)) (node (lf 135804250415303) (lf 1130511268542185492) (lf 135804250415303) (lf 135804250415303)) (node (lf 3211529) (lf 7969741118750436147220) (lf 3211529) (lf 3211529))) (node (node (lf 10256632915856673923090) (lf 10469457948) (lf 10256632915856673923090) (lf 10256632915856673923090)) (node (lf 483381) (lf 868410) (lf 483381) (lf 483381)) (node (lf 1008928926440472734) (lf 1130514568285077542) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3522871) (lf 999917870841004064) (lf 3522871) (lf 3522871))) (node (node (lf 2080595991) (lf 105557411708968) (lf 2080595991) (lf 2080595991)) (node (lf 117111747289221) (lf 14362034262) (lf 117111747289221) (lf 117111747289221)) (node (lf 16712081637) (lf 675621309442588680) (lf 16712081637) (lf 16712081637)) (node (lf 3359083) (lf 972885277557784644) (lf 3359083) (lf 3359083)))) (node (node (node (lf 2483200005) (lf 819740897712504856) (lf 2483200005) (lf 2483200005)) (node (lf 90068884478223274941366282) (lf 1080958477025542188) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 12396716465226540220432) (lf 1117015860944126048) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 2007253) (lf 7231799293808627335180) (lf 2007253) (lf 2007253))) (node (node (lf 927828394321723526) (lf 1008923970718318616) (lf 927828394321723526) (lf 927828394321723526)) (node (lf 3959857203) (lf 100061598400566) (lf 3959857203) (lf 3959857203)) (node (lf 53332287348821) (lf 137998776270870) (lf 53332287348821) (lf 53332287348821)) (node (lf 3326223) (lf 972859988789952534) (lf 3326223) (lf 3326223))) (node (node (lf 18143619768329) (lf 131951865233436) (lf 18143619768329) (lf 18143619768329)) (node (lf 69823216705591) (lf 123151745499194) (lf 69823216705591) (lf 69823216705591)) (node (lf 1859683) (lf 1130507971886301232) (lf 1859683) (lf 1859683)) (node (lf 3342663) (lf 7969903257133114802212) (lf 3342663) (lf 3342663))) (node (node (lf 35736342700049) (lf 105561572507688) (lf 35736342700049) (lf 35736342700049)) (node (lf 127008023044291) (lf 15301853284) (lf 127008023044291) (lf 127008023044291)) (node (lf 15906676909) (lf 747680004065902600) (lf 15906676909) (lf 15906676909)) (lf 3424627))) (node (node (node (lf 1188963496839159812) (lf 94561892663320) (lf 1188963496839159812) (lf 1188963496839159812)) (node (lf 130304007577771) (lf 126450682773556) (lf 130304007577771) (lf 130304007577771)) (node (lf 1744981) (lf 138001997414408) (lf 1744981) (lf 1744981)) (node (lf 16577650871) (lf 101164465651724) (lf 16577650871) (lf 16577650871))) (node (node (lf 1812111379) (lf 85765396955164) (lf 1812111379) (lf 1812111379)) (node (lf 105015777091763) (lf 12214681654) (lf 105015777091763) (lf 105015777091763)) (node (lf 123159866687700) (lf 1130525562596212762) (lf 123159866687700) (lf 123159866687700)) (node (lf 3244321) (lf 738675003700281370) (lf 3244321) (lf 3244321))) (node (node (lf 85232590831888008332066826) (lf 1116978477548650524) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 35738356162593) (lf 1117024657037197370) (lf 35738356162593) (lf 35738356162593)) (node (lf 15369789637) (lf 1130512370872401982) (lf 15369789637) (lf 15369789637)) (node (lf 3424597) (lf 1071957877524906022) (lf 3424597) (lf 3424597))) (node (node (lf 12013854883) (lf 1080990361923141672) (lf 12013854883) (lf 12013854883)) (node (lf 99740291233317385788735498) (lf 1035940072937799756) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 69826438324303) (lf 101166075904008) (lf 69826438324303) (lf 69826438324303)) (lf 3441023)))) (node (node (node (node (lf 286739) (lf 105557411708939) (lf 286739) (lf 286739)) (node (lf 1368103) (lf 918828887084318764) (lf 1368103) (lf 1368103)) (node (lf 130305886822541) (lf 8412724221582542372950) (lf 130305886822541) (lf 130305886822541)) (node (lf 16175194289) (lf 130854232637448) (lf 16175194289) (lf 16175194289))) (node (node (lf 112711552868493) (lf 6040272920) (lf 112711552868493) (lf 112711552868493)) (node (lf 7449468967) (lf 1026937269984591924) (lf 7449468967) (lf 7449468967)) (node (lf 52232775721031) (lf 137998105182220) (lf 52232775721031) (lf 52232775721031)) (node (lf 3219847) (lf 7231862348601457147924) (lf 3219847) (lf 3219847))) (node (node (lf 46732801187861) (lf 1035913683047710748) (lf 46732801187861) (lf 46732801187861)) (node (lf 12886417590) (lf 1008911876090232890) (lf 12886417590) (lf 12886417590)) (node (lf 69825498701911) (lf 1130512369127571492) (lf 69825498701911) (lf 69825498701911)) (node (lf 3211569) (lf 972868784883023904) (lf 3211569) (lf 3211569))) (node (node (lf 121506572230797) (lf 94566456066088) (lf 121506572230797) (lf 121506572230797)) (node (lf 15235375299) (lf 123158993305676) (lf 15235375299) (lf 15235375299)) (node (lf 16577781927) (lf 138004682096720) (lf 16577781927) (lf 16577781927)) (node (lf 3514795) (lf 909834889216999492) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1335443) (lf 1008923970718318603) (lf 1335443) (lf 1335443)) (node (lf 126456052375686) (lf 963864886713696300) (lf 126456052375686) (lf 126456052375686)) (node (lf 7449731143) (lf 125352782102618) (lf 7449731143) (lf 7449731143)) (node (lf 2023651) (lf 6124985642184786214924) (lf 2023651) (lf 2023651))) (node (node (lf 647199) (lf 868376) (lf 647199) (lf 647199)) (node (lf 91882494649641645491159056) (lf 123153758814260) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 122609976631447) (lf 1130525562193559572) (lf 122609976631447) (lf 122609976631447)) (node (lf 3326217) (lf 101165002522644) (lf 3326217) (lf 3326217))) (node (node (lf 10256777044239291965458) (lf 1026906483658801180) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 532525) (lf 1035940071326974010) (lf 532525) (lf 532525)) (node (lf 122609909481630) (lf 1130534359494672422) (lf 122609909481630) (lf 122609909481630)) (node (lf 3309887) (lf 7969759141945038684196) (lf 3309887) (lf 3309887))) (node (node (lf 6375596055) (lf 6040272936) (lf 6375596055) (lf 6375596055)) (node (lf 954875284410613892) (lf 14362329174) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 16644964582) (lf 747678904554258440) (lf 16644964582) (lf 16644964582)) (node (lf 3162479) (lf 972886377069412422) (lf 3162479) (lf 3162479)))) (node (node (node (lf 11074117765) (lf 1035913683047514136) (lf 11074117765) (lf 11074117765)) (node (lf 94569476931722) (lf 954863182198259764) (lf 94569476931722) (lf 94569476931722)) (node (lf 5839167571) (lf 137998104625160) (lf 5839167571) (lf 5839167571)) (node (lf 8121147447) (lf 6125012663782550487052) (lf 8121147447) (lf 8121147447))) (node (node (lf 3288473613) (lf 123151745499160) (lf 3288473613) (lf 3288473613)) (node (lf 100067571941522) (lf 1080963973643714614) (lf 100067571941522) (lf 100067571941522)) (node (lf 53332287348761) (lf 137999044313114) (lf 53332287348761) (lf 53332287348761)) (node (lf 3227927) (lf 6494001593950499291158) (lf 3227927) (lf 3227927))) (node (node (lf 48930482233365) (lf 9150503880653881835548) (lf 48930482233365) (lf 48930482233365)) (node (lf 96114251527134608856825886) (lf 8456454202) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 15504023779) (lf 138000521101360) (lf 15504023779) (lf 15504023779)) (node (lf 3260747) (lf 7969759143044550311974) (lf 3260747) (lf 3260747))) (node (node (lf 87046200935750735069642768) (lf 868392) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 1035945575395639430) (lf 16107044970) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 62129856929895) (lf 972859988789870600) (lf 62129856929895) (lf 62129856929895)) (lf 3408249))) (node (node (node (lf 106507) (lf 1026915279751708696) (lf 106507) (lf 106507)) (node (lf 130304007577765) (lf 12885426228) (lf 130304007577765) (lf 130304007577765)) (node (lf 1531270608053633044) (lf 138003608223752) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 206716307161176) (lf 675621310113693716) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 3422773267) (lf 1026906483658653724) (lf 3422773267) (lf 3422773267)) (node (lf 105015777091735) (lf 918834386655871030) (lf 105015777091735) (lf 105015777091735)) (node (lf 52232909840411) (lf 138000118136864) (lf 52232909840411) (lf 52232909840411)) (node (lf 3178789) (lf 828753601236353050) (lf 3178789) (lf 3178789))) (node (node (lf 711654513434574986) (lf 9150593952646429409308) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 12953567416) (lf 12885639232) (lf 12953567416) (lf 12953567416)) (node (lf 15906676901) (lf 1130525565012131902) (lf 15906676901) (lf 15906676901)) (node (lf 3424599) (lf 999890383050244134) (lf 3424599) (lf 3424599))) (node (node (lf 8338730055520019054755) (lf 8456585256) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 113263389532298) (lf 9150548947436481200212) (lf 113263389532298) (lf 113263389532298)) (node (lf 110620845065368920025317422) (lf 1071946878649925640) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 1138712)))) (node (node (node (node (lf 1106053) (lf 126452897726522) (lf 1106053) (lf 1106053)) (node (lf 56628003282983) (lf 1026915279751823404) (lf 56628003282983) (lf 56628003282983)) (node (lf 1062970472097464460) (lf 1008923972731666518) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 974931) (lf 972885277557686280) (lf 974931) (lf 974931))) (node (node (lf 112711552966797) (lf 131948912001048) (lf 112711552966797) (lf 112711552966797)) (node (lf 62126769446959) (lf 116556688949300) (lf 62126769446959) (lf 62126769446959)) (node (lf 52232641470487) (lf 1130488178797658132) (lf 52232641470487) (lf 52232641470487)) (node (lf 3318163) (lf 8191093040436098662420) (lf 3318163) (lf 3318163))) (node (node (lf 85771907383428) (lf 85770363109404) (lf 85771907383428) (lf 85771907383428)) (node (lf 16644571321) (lf 105561572507706) (lf 16644571321) (lf 16644571321)) (node (lf 69825364451415) (lf 1130534359360454692) (lf 69825364451415) (lf 69825364451415)) (node (lf 3326257) (lf 111063023042592) (lf 3326257) (lf 3326257))) (node (node (lf 120956816408716) (lf 7113965608) (lf 120956816408716) (lf 120956816408716)) (node (lf 46734412128261) (lf 13691240524) (lf 46734412128261) (lf 46734412128261)) (node (lf 135805726941383) (lf 666609712007053320) (lf 135805726941383) (lf 135805726941383)) (node (lf 3457381) (lf 111063023091786) (lf 3457381) (lf 3457381)))) (node (node (node (lf 1089541) (lf 131950724382810) (lf 1089541) (lf 1089541)) (node (lf 26940786663433) (lf 8412724198492798189612) (lf 26940786663433) (lf 26940786663433)) (node (lf 16040714443) (lf 131948912394330) (lf 16040714443) (lf 16040714443)) (node (lf 2056403) (lf 7010429357724455305228) (lf 2056403) (lf 2056403))) (node (node (lf 1187975) (lf 1035940071326973976) (lf 1187975) (lf 1187975)) (node (lf 132503030833297) (lf 136347495776308) (lf 132503030833297) (lf 132503030833297)) (node (lf 135804653068439) (lf 1130493676490096662) (lf 135804653068439) (lf 135804653068439)) (node (lf 3260685) (lf 7453367392674450538516) (lf 3260685) (lf 3260685))) (node (node (lf 819742003734659206) (lf 8412580074508629049372) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 368669) (lf 1035944469373550650) (lf 368669) (lf 368669)) (node (lf 53332689952801) (lf 1130511270018580522) (lf 53332689952801) (lf 53332689952801)) (node (lf 3195205) (lf 7969786163542802956324) (lf 3195205) (lf 3195205))) (node (node (lf 14966579355) (lf 7114014760) (lf 14966579355) (lf 14966579355)) (node (lf 1026937276964839556) (lf 16107044954) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 1630363545429098570) (lf 909808493555515400) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3342703) (lf 999917870841004112) (lf 3342703) (lf 3342703)))) (node (node (node (lf 13221798021) (lf 85770362912792) (lf 13221798021) (lf 13221798021)) (node (lf 3288703019) (lf 100062672109620) (lf 3288703019) (lf 3288703019)) (node (lf 6107619411) (lf 16844587016) (lf 6107619411) (lf 6107619411)) (node (lf 7986798679) (lf 101164465258508) (lf 7986798679) (lf 7986798679))) (node (node (lf 5435957257) (lf 123152416636952) (lf 5435957257) (lf 5435957257)) (node (lf 34638307680295) (lf 864791191127326774) (lf 34638307680295) (lf 34638307680295)) (node (lf 66526426865689) (lf 1130500273828397082) (lf 66526426865689) (lf 66526426865689)) (node (lf 3162395) (lf 972878684648833046) (lf 3162395) (lf 3162395))) (node (node (lf 50029859676187) (lf 8412670146501176623132) (lf 50029859676187) (lf 50029859676187)) (node (lf 105565935550622) (lf 123153758814266) (lf 105565935550622) (lf 105565935550622)) (node (lf 15504007331) (lf 138001461477438) (lf 15504007331) (lf 15504007331)) (node (lf 3178833) (lf 7969786164642314584102) (lf 3178833) (lf 3178833))) (node (node (lf 2617548835) (lf 123151745499176) (lf 2617548835) (lf 2617548835)) (node (lf 50032947060803) (lf 16644030584) (lf 50032947060803) (lf 50032947060803)) (node (lf 69826572574823) (lf 96760244731912) (lf 69826572574823) (lf 69826572574823)) (lf 3506553))) (node (node (node (lf 1155211) (lf 3892740120) (lf 1155211) (lf 1155211)) (node (lf 1062946280693907620) (lf 14227767348) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 121510330785989) (lf 1130485979237498892) (lf 121510330785989) (lf 121510330785989)) (node (lf 1121531563521802424) (lf 6051225691885624573972) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 12013707411) (lf 7822194192156302082076) (lf 12013707411) (lf 12013707411)) (node (lf 105015642841255) (lf 1035927976699183158) (lf 105015642841255) (lf 105015642841255)) (node (lf 1558295504352788506) (lf 138001863180320) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3260711) (lf 8191327230915257237530) (lf 3260711) (lf 3260711))) (node (node (lf 86871821664394) (lf 1116978477548781596) (lf 86871821664394) (lf 86871821664394)) (node (lf 4765294659) (lf 1035933474257322048) (lf 4765294659) (lf 4765294659)) (node (lf 61029808365639) (lf 1130525565414785092) (lf 61029808365639) (lf 61029808365639)) (node (lf 3277145) (lf 972878685991010346) (lf 3277145) (lf 3277145))) (node (node (lf 55528357437477) (lf 11543150636) (lf 55528357437477) (lf 55528357437477)) (node (lf 44535388921925) (lf 8412724220483030745172) (lf 44535388921925) (lf 44535388921925)) (node (lf 132507192058063) (lf 1071947978161569800) (lf 132507192058063) (lf 132507192058063)) (lf 100059182333963)))) (node (node (node (node (lf 1597573) (lf 9329000506) (lf 1597573) (lf 1597573)) (node (lf 10847144907794660253730) (lf 105564659515436) (lf 10847144907794660253730) (lf 10847144907794660253730)) (node (lf 5436465227) (lf 1035945570495938646) (lf 5436465227) (lf 5436465227)) (node (lf 679987) (lf 118753162035208) (lf 679987) (lf 679987))) (node (node (lf 7527046286980976582794) (lf 105560230330392) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 62126769446957) (lf 117656200593460) (lf 62126769446957) (lf 62126769446957)) (node (lf 119311441748167) (lf 1130496974890811412) (lf 119311441748167) (lf 119311441748167)) (node (lf 3514795) (lf 7010510426915794632724) (lf 3514795) (lf 3514795))) (node (node (lf 954848892909928580) (lf 7822239228152575868956) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 34638576115755) (lf 737338) (lf 34638576115755) (lf 34638576115755)) (node (lf 105785658228184424664121374) (lf 138001058676774) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3359031) (lf 999906875724562464) (lf 3359031) (lf 3359031))) (node (node (lf 2214846491) (lf 12214255656) (lf 2214846491) (lf 2214846491)) (node (lf 117111747289283) (lf 14227947604) (lf 117111747289283) (lf 117111747289283)) (node (lf 9076870067985174806694) (lf 909804095508938760) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3408231) (lf 999917876880851032) (lf 3408231) (lf 3408231)))) (node (node (node (lf 4630585349) (lf 8456585227) (lf 4630585349) (lf 4630585349)) (node (lf 58827026571307) (lf 8855473077860397006892) (lf 58827026571307) (lf 58827026571307)) (node (lf 1071978770998051014) (lf 1026943868799320160) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 1728691) (lf 666609716033650700) (lf 1728691) (lf 1728691))) (node (node (lf 1695883) (lf 1080980466318344216) (lf 1695883) (lf 1695883)) (node (lf 131953275011216) (lf 864791188308705334) (lf 131953275011216) (lf 131953275011216)) (node (lf 9076770979996205891734) (lf 138001058545686) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3211535) (lf 8191327227616722354196) (lf 3211535) (lf 3211535))) (node (node (lf 7896026205551422750854) (lf 10469720092) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 69823350956091) (lf 117653784674362) (lf 69823350956091) (lf 69823350956091)) (node (lf 123709958095064) (lf 1130522265135022122) (lf 123709958095064) (lf 123709958095064)) (node (lf 3211591) (lf 972878685588357156) (lf 3211591) (lf 3211591))) (node (node (lf 999903581552459926) (lf 963875879145439272) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1468229558850871362) (lf 15033253984) (lf 1468229558850871362) (lf 1468229558850871362)) (node (lf 16175177957) (lf 1071938082556772360) (lf 16175177957) (lf 16175177957)) (lf 3457393))) (node (node (node (lf 13745036271621) (lf 125351036780568) (lf 13745036271621) (lf 13745036271621)) (node (lf 26941055082509) (lf 475188) (lf 26941055082509) (lf 26941055082509)) (node (lf 14295916691) (lf 138000520839176) (lf 14295916691) (lf 14295916691)) (node (lf 16712130775) (lf 7969759128750899150860) (lf 16712130775) (lf 16712130775))) (node (node (lf 11879456909) (lf 1080990361923141656) (lf 11879456909) (lf 11879456909)) (node (lf 11437512784544503578662) (lf 12214550582) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 136903762043093) (lf 1130512368456482842) (lf 136903762043093) (lf 136903762043093)) (node (lf 3293467) (lf 909809593470238742) (lf 3293467) (lf 3293467))) (node (node (lf 50029859659795) (lf 954848891365916700) (lf 50029859659795) (lf 50029859659795)) (node (lf 12819284126) (lf 126452293746746) (lf 12819284126) (lf 12819284126)) (node (lf 195719848542276) (lf 138003206307928) (lf 195719848542276) (lf 195719848542276)) (node (lf 3293521) (lf 909828290939273254) (lf 3293521) (lf 3293521))) (node (node (lf 11476967587) (lf 8456454184) (lf 11476967587) (lf 11476967587)) (node (lf 58829979607107) (lf 112157300310092) (lf 58829979607107) (lf 58829979607107)) (node (lf 69826572574767) (lf 111055640723464) (lf 69826572574767) (lf 69826572574767)) (lf 3416479))) (node (node (node (lf 1155085) (lf 7113965592) (lf 1155085) (lf 1155085)) (node (lf 3288719403) (lf 15301640244) (lf 3288719403) (lf 3288719403)) (node (lf 119311307415701) (lf 1130494775330652172) (lf 119311307415701) (lf 119311307415701)) (node (lf 137455329968348) (lf 747678904554356756) (lf 137455329968348) (lf 137455329968348))) (node (node (lf 14161207443) (lf 774704906270769180) (lf 14161207443) (lf 14161207443)) (node (lf 135802505322647) (lf 1008906380545622070) (lf 135802505322647) (lf 135802505322647)) (node (lf 14832804045) (lf 138003205521440) (lf 14832804045) (lf 14832804045)) (node (lf 3522857) (lf 855774093314916384) (lf 3522857) (lf 3522857))) (node (node (lf 2214830107) (lf 94561490010152) (lf 2214830107) (lf 2214830107)) (node (lf 13356277955) (lf 9150593972437638709312) (lf 13356277955) (lf 13356277955)) (node (lf 13208400242012121219110) (lf 1130525565549002822) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3490139) (lf 8781623050071129653290) (lf 3490139) (lf 3490139))) (node (node (lf 125905692565667) (lf 1080958476085526572) (lf 125905692565667) (lf 125905692565667)) (node (lf 1495239061920104460) (lf 8486529211176512684116) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 16108085454) (lf 1071950177184858120) (lf 16108085454) (lf 16108085454)) (lf 94567328596012))))))
set_option maxRecDepth 524288 in
private def p43201 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x42d403b902f04a619e4149827704a200bc8458ce900e240e481580d91a0540e685a807704a20094828841d2092031c0de8d94a0570a0405990590d820d8434983590dea0b5410e4727a16a40bc129826904da350c6aa807304fe1c9c0ce81bd1b2a340c82480d901661b0434986f5205634bc81c9059208640ee1b082d506b11c9e85a902f04da35541348d4304fe01cc129908302f2425c674903b0e4e0d7c1ad82fd06c233340d390688e4f340c85a902f04da355463882691a8634bc81d827f00e6094c830872706b20d848345077a0ee1bc281dd0b5205e09b46aa903b2057016c0ee902b045142360d38126a10742346814727a16a40bc1368d55046e09a46a181db04fe0b548418726a1770aa47fa821ca1731f6c378508da16a40bc1368d5504d2350c1ad8373211a31c285ad0b5017a42ea85acc931a060334037867b216a350c85c90bb018206f40dc81b51b2a3334674819702fa42f40a38c70a17b03b48249061211e02cc1438d2f04520b5409386cb0d9a1a2c34786e30db2073c0b381650a1a090c4bc50bba05e42ec85950b9a05e42cc85c90bba0e60d6a85ccc93205e340c017908b19d205f485a8d430cf209ec0ee8d2f050e00cc066906100de03140de81b907e636546668d89209203b4852c4ef214942de3ee86d8a16b324c81790b31a060334830806f04a6098c1288d17005e00cc021908b19d205f404186b10d161b5c85a835b018a06f40dc83f31b2a33346c480ed09de059a85ad02f20e642ce33c827904fa42be03d90aea0a340bc33c80b501720d6c159905104f242c613e90af83be0942828d02f01720d6c1598d5506c2410405d80b504a6023c1f78d8f1a060dcc6388d8920c20bb403a8d2f050208dc8284fd587ea3ff42038d811af2363c21083772156365421a852b0a5e14c42468fd4a15b1f6c39e50ab884206ac05986bd0d821a2c34987570e82111428483bca1531b64853c7dd0d7d42960b386d921471a3c850c6bf016540be8178d628e9f1b743d9874ea13f1b8c0e7508f81da423a84dc0d9213542761ad80c706c2107484dc1cd0166426682986e2a12f01e40b9504da09a05f403b8c92a08b18e4316805900b60c1c822502fa05e35541b4835b212b02e415d502fa0e2350c81782551a2e0964649804f00ee09fc681906118e242340bc8099017241040b982d505de0bb46748ccd1a5e03b40ed9080a11b0364830827f00e642340de81b9036a36546668ce92092424e0a3909181da02cc847c6bd0d7e1b04345868f0d261b8c36c86cf039e059c2848128a11b0d7c1ad82ef05da0d846668d2f028e421a845c1b5206542260798136a10f08dc06c9061039a1b9c842c6930d5201aa841c21d0de21a2c35280d520c242040a3800300c942060a38237024e087483fc6d120fb1ecc37b507b824e019483cc6cb20ef1f6c35250758fc61f0a839c3691ac541c603d824c9fc701f47f1506f8d2e1be2836c7e520d71f7c3d45069a0a2363a833c2ef026d419637c80b30d2e1b12831d0611a050816102801d041941860ce819f034233a4666905f80f2416a82ec0ad2087076c10e47278e4e3332817d02f208a410a82dc0fb02ed416615490578166415638690538fb61af2828c0dd05521c3434586bd0166107c2109046a09f036c6c7504d82f205ec0be8cb11926412e0268098a09310b421490479b023ff46c4504581820d7a821d02f06b20d7c0dc8ccd1a0631c40a388591ac60da46aa8237047234bc81e8d16a08302e41af503f80b640f60ee8228a07734bc81cc23718e140be81c902f0cea358a3dfc7e90c161a7634e87bea07328ac81784c506721a8c516503786e60d6a351c64b0d461a12817d02f1b2618b4312867705de333443481491a0540d602e837f205940be8178a2aa06701e40bb502f867240ba818c4bd097e10e4294502f945a3efe3258fbea05b18dc31683cd079e10e425e502b85da358a393c2ef1ac51a863508726a053191c26f8676a04f079c0f48640a04b11b43b4866f0d3f1a7c3eb5023a02e1a8e35187e0a043192c343501f8f9e1c663ef87188d471a8c3e6866ea03b1984321830d0ced406e325866ea0333fa401a50178caa1a1a38fc7e30e3d1e2629d87650fbe1e2280ac45108d9404e09282e08f8f1f1c31047678fa61d9a34dc69b0e460b823b5c7e30ed5404615c80c6a01f00bc0188558a01b196c267900b824a1272804c6350c4e3f22803c4ff0b8a0e94208478b8cd614ec3e887d30f154016227846aa007006c01883aea00312d425681049fff03dc08b43eb870e0faa7fec07d08660e1c1f94ffb8b0619027fcc117005e08227fbc2ab1feb1bc43ed870c9fe71d0c7f8c7b30da13fbe1e68fed8b0616343204feb817e030c01a4fe983c2078c3204fe780ba10cc1e54fe580fa31bc7f1c43507e53f8632f85249fbf10f40634fdd8c5e18ec25e4fdb883e11223c0c7db0f013f6627d841a9faf16c42d5865d0ced3f561de8fd3888a3f4639e8fcf8fb61d5a1f5c07d08660faa260c62d097a2d0a25dc4c10c6212ea7e6cc6909de31ba294c05d06fe0f32292c529018a14927e5c5c90c5318dc3148fc98a0619fa7e3c66d0ac23f163e787938fbe1e4a7e1c4fb0cfd3f061ed84f69f7f19b434287cd1f7b1f8c3f04171820605c222fc45d08be00d22eac5d30baa02ca7ddc1e50461) (ReplayFast.packedGroup 6 0x8e462d40cf8e9e32e43939155050a033c68c807b04a200bc0ef8ced211634140d08cd300e2435462d40cf8e9e32e48a6872722aa0a140398ced01b2068405986bd0d161b8c8ad82d506b241041b080cf21ae31fc129825500ee3414027809918b605e48aec1470399456e03981a122aa02cc36086930d9e049c8acc14718b5455e6938ffd1a4945562128d28a2a702cc875812ea2a3035462d514d81c603b48a6514f8702106a8a6d08b19a5452e062835ea2933ff46be4b8197022e0c2eb8b86a28f06840d38cce960f2c2458385d71601451601d8064a287349c2bc8d7aa2831f74359513fa0ae0aaa89ec2d5208544ee6698ce10af23ff466f51399f7a1e4289bcd7d220a363289ac56120eb188483a8790a267175c2e78c38a263013c04c512f80e6076c88382470de644b63ee8702a1d343a437a5105887243da625d105189529062e88c34947f349c634910701aa3fda51eca3d1482174451f512b833e05f4059808522531af43ed86b0a24f014404e512596be17445ad512398662d740ae8972a24300e48898069043e1a94009868b0e7a0efa88fc42b085e35ea88ec7470d3302cc34c86c6a2271bc437c868b0d2e1a943a29112a2371a4c88cc6c10165445e8678285217e335469c8d3d18ba10bc3038c3316ba058488ac0b30d7a1b0434586930d4a1d04889d0d900d1444605983bf0d82443e3e58740a21b09a4126510b80e60a1488584250c0e312c6198b5d04820aac386868b0d7a1bc4059910702c2334a885cd291afa441c21786f90d2e1d141df83c306f612346c184350a5d44260ea8250a20f076c10f510584822d72881c6390c5a0c1c1b98358a2030dec87fc49b078943f62bc83bea1f740cc0178250a1f3087482181d504a234c282dc07719e2067c0d08cd720b632f287bc4b50a5d42f6215842f148f35347fe8d4a948716cc1bd84ef07cd28fe51f8a430bc2291a067c07304b2033c86b50699ffa35fa3a7c74f216641c43939069217a34ca87ac6cf024d431607180ed2116335285ec7270e9e41a403990bd06e60d641ad82d505fa06740de81b5218943ce66f8ffd19c143c607690e4a1cf27ac12089b8a1c301940018126a1bf437c05950c9a1c2431e2128c6aa17b1c9c3a78d4520d342cc838805b0cf60bb41ac835f04520d8405e80c5033a06f40da803303aa07740cb83f320d233c466b8c831a1234c46a98d4d02fa13bc12d88faa0d3097c83490c704aa096463e50699a22432485e425f8cf6065c6408d0719aa33bc69d8d4104be05f427788fa8e9f016c3a781dd20d21c9c81b819d037a06e40da837306b20b5487350efa1d602ca872d0e5016543b63e586ce97072e245c285e11705439e03b907321ce35124e3c49b197d27164e189c70ba22712875c6cf21d31f2c36050e7a17e431665f8c61050a03546798cd9218a051c07690e58d86438e7f88126a1c30a148678c6b0166181c86fc6c5055a1c5634b8714a1bb436c67381af1965436e0d381ab1995436600383bea1af0a1482c50c38b66331285fc07100e633523a7c74f06b60d7c1768372a123335c0d38cbca05f1f6c365474f8e9e19e403b907304ee016c39380b9033a06f40dc81b5205e01cc1459091217e08a417690c2a123342465b8cd119d6345406c843121ae42440a38c58a1af01dc0bc817b0132013464d50bf8e4e01dc839874f205e0a2c03981b9037a067485f8cf1197a354c2188c5f21ab00f4069814721a70194868c0b320a7414c35250bf8e4e01dc839874f205e06f40ce805b04aa41a485f90cf81b2037467e50cd893604ba85fc28b00e642fc386868b0d7a43166b08431016542fe14582ab0c0e3572852c05b20d30bb4114502f80b608a41768d328e9f19e403b907304ee1c9c00e802f0066422c85290c5017203140ce81bd013a02641f983f502f21d3c0dc90688e9f00bc84581d50cf241cc13b8073051642fc81790c919ae354c6a680ed086213bc2d983e50e9e059a865c7b30db9432611c825518d2431e1458073085616cc51982470e061a3c35f80b301b2333c2778d00a05f34246688ceb1a2a344407680d9205d43161af82ed1a16430e6a2823918c142fe33c907304ee42fc1af82ed05fa32fa85fc02f211600cc06281bd03720fcc65e8cb71966331466582550b6613bc5195069a0d232ea852c67900ee41cc13b8727214a0bb4113898b217e42d469950c1817240da85fc67913ca27bc2eb861313d542d612089bd0bc226d24c5c98d131e17844c550a5805e422c019801d0cf201dc839827706b241041af8361013203140ce81bd037205e41f990a5197a32ec65a8ccb196e0a1403990b4a14b19e413b9069214a42f614580731a9a344467d8d87216b095406c843120b142962d9898d065226da834ccef1a6233546a08d3b01b20a1403880ed205f10c485247278cf240bc85a80770e4e40e4834908384ee41ce0f28250a0d340e48308d62a0c70d840e6506186d20bb41ac50398e4e345c6979039046a31c281cd0632071414616a83612175413e7fa82a8a0731c9c68b8d2f03ae42d403b9051205e40e46aa82651a8601cc143904f20c20d7c1ad82d506d2087437a87cb208a1b04063841d0165418681790b504ca350c1438073037a365482480b30d821a4c37a904305aa4182827d04f1a0541868398358a0731c9c68b8d2f03ae)) (q (ReplayFast.packedGroup 6 0x420c6695183947a461c66b903d2306334a8bfc67b017245fc15d518786d20d6252bc32714ad4616325866ca30708dc62a518180f205dc0b9867b005e006c07a820322ff09b40cd517d80da346a8bdc591045d1de63ef8778a2ef0c9c5415173864e2ae23e8c7d30fa1455e36280b2a2a3336c6258cc0a28f32fc871cc4b19b11d963ef8764932f26dc1938996a19b0fcc6b450a784a234d2584c3611612429c5b250c796122c4a862c36919b12c26584833b068e2e1a584cb09067e2b5a853c3431599419e30285fa8d0f194c2878686a0bf45246b450379ad210ac6b8502b80f209327fbc1b506bd3f360ea824e989706cc82f4b0780f22c1a5c1c079007200ec6438ca5160f03d40c6817491eb051c0a18c988fc31f8c3f090208d931b243ee86a685470a8c47a4a2599aa16cc67042a385260a8c3a7816d1a3e08dc6304a219f9a31524c3c44307b6360a151c2a302da0a4c81b498582c2146467342a382da41c4149862d0c6e03140ce81b5037206f430190bf06e6440c2cd835909860b545108d591ac20a8c4c789870a2e2612151c42d052a0a8c65f8cd90936288e0769152944328945118a210a2e358247fc27f0502346247dcd411a724314479c1af219918961bd801482db0a4c0b6806d21ae173419c88f5160e23cc47d82ed197233b46698c5b0472051c6828053040600bc31248fb82da0a4c03688f5160e435c4c59071217e0d641af8361018a06f430185ff0c0a162c68c91511a5a09fc86f88f9885a10a48ab48f3a1ae19ec3168637032a2e0c02d82ed20820d7c1178229017a06f42cd801d098602643f6884311fe23ec47988f9024a145c6654b838cf6065465c8ced19a632740a0817b10852c1e0da908b06be00bc00d82ed18b6080c522c2391a0928f607a908a91eb2604193897e90e30c9c47a47f5817202f482547ed8fda1fd463a817b18f11fd60c2817d192d1fb664c8ccf030231ea0b6ca3d0fda41c433d90cf02da006c84590bf146a1fd412f823722c2315c629804f00a6065c6278c51030a0504421416d82da21c451ac0590372419a438d07102da422c85f87ed219e28f42e6828106721fd412f823722c2315c6298c550c4a05246368675041a0c5c1b0886d0b4228ac2ff8fbf086e10f47e68a3490db17ec3018605083a437a312c67b0c4a18dc439886d10ce3efc0ae8871108619d40ca811d041a15c424147f598ba33bc65d8237028e216212fc28103b640ac20e86030bfe15d43028ff7220d05b63f690cf147a0a041079071005e00a401887f5017203140de86030bfe0fcc2ba860502da06d404c90bf0406458412f8987131a44fc1ee8a3e82db00a401880c507e600bc140820f02da42fc1019161130e263489f83dd14891fd60188029005e1fb48678a3d0502083c838835b06c2080c8b08987131a1fd482c841d07ba180c2ff83f30aea1814522ca3f1a7528f61409071033a028c430835f06b60b541778361131640cc017801b04064584827905c90c733ec0d08cc48fdb1a2c054819d050241c43f68a33131a286c522823722c2058428c8c5d18aa076c8198247005e006c01880e301ea1c141038fe518a21f2c2b88c690d2231941bc804900291fb6345819d0e4e0a0410790710c6a18b443085b310c6262c819802f0036080c8b087ec9317451c659819f1969218e345819d019d21860ce8cef033e068466a905f19751fb64c5898f0aea167c2e88ffd147d1a2e149868a8d2f438c2f5c6c30dee02cc2f582248d27091c05990a70e051a3e3ed87008d1745cc393806d21ae1a2c863872700da435c8b9868b01b20a143a787ed18ba01cc05990b50d7e1b04362868f0d261a5c38186f50f6a2184142867910c60a6414e8a3d18d216cc2f785750432184c5c18b07061a16ba51ec6790c6a18b41ea8ffd229a167c30985791895218e0ed80730cf218d431682470b6631a48a68ffd0af2167c3098a3c90c3076c039828504a6091c2d9914d0af2432481d82248fdb01ec126825104a642cc134802f03aa4584845902b00e23152345c0d9046e1a2c03d8251005e00cc845886122ea01c43f681471965218620e842508560fcc6c1468b846e45dc3458425085610bc8a48cc5028e218c2f38860a2f334ec7fe8d38a2ef01cc3f6814719751a2e11b80d9050a02cc35e86c10d161a4c35286f5216a32ec0a3806510c6218400285e1043d42d614280b30d821a4c37a86bd0d161c340ed9107208640ac2ba82d5216a0d644f783610bae0aba8b9c06d0e4e0a143a786350c5a433c62b823722e633ec7fe859f19f210bc2bc87f913ca27a48ba85d119de42d489f5173850a01d421580b30d7a1b0434586930e1a1bd48b98cef22eb01ec126825104a607548155173850a16cc821910713de0b542eb835906c20aba8b8c42b085e45be8a48d82a2db076c2bc8224a2d702cc8b4d0e92085459e3e586f4a2cb32ec64f8c5d22c7050c0935161846608dc62c515f8dce45663e586a8a29b31a47fe8c66a28b08dc8a2406d80da435e0dc80cf85de0d7a036c74f00da454465c80cf034233b2036c06d00e201cc6698d19036a43ea067c0cf0e9e32e43939155050a02cc35e86c10d161a4c37186cf21ae34646769159229a049c09482d5091a0d641b081d30a621494696849b0a12143c6928c391ffa456e2d98d26a1af01ec12881df1a0a) (q (ReplayFast.packedGroup 6 0x4714681480f833a02f40a3880ea13302ac0aa850b036e06d40ce80c5017a33d468680d3028e46cc69a91db0f661b44374880f824e073407191ec8157055428581b7036a067406280bd101e0b640558cf51ade08dc11a82150432034c0a38d471a1a46cc69a807323ee0d8484c85ff1ae210c42d980b31ad21b047fe83f30f96359c1ba874121fd42663078d711ad610c429b80b32132074a8fbd1b31a6a031405c80bd0cf619e41608a930c1e35c42d98d69229f0fbc8a783f2901f055428581b5189632d466080d3051a47dc1b8917f046e0d9c8c1880f068e208a8c1cc4b196a06d46608367036e332c8f7819d0166416435e82530fb640ac3868cbb055e09043029183162d47de62581b7199647bc0da8cc1051a32d4069819d018a02f48f880b30d7a1f6c358906318ee00e48fb9193192a03d40ba8179010a0fd41f78cc507f2331a8fbcc4b20c631dc01c81b7199647bc0da8cc1051a32d4069819d23e202cc35f87dd0d1a1af43ed86e30d4a1ac40aa850b017202f4032821107b205d40bc81cd010647d61b091f384a60aea1eccc4b196a031405e803101c603d41f98015192a33141ec81850109418e62581b7199647bc0da8cc1051a32d4069819d23e202cc35e87db0dc61a945838c95007605340328235196e418c4ad51f180e601bc65d91c918ed47be214842d198a3ff466140ab836a02f416c8b8319ea034c0a380650d4a1a9c3ed87dd0d7a1b2c35991eb01560a041438d471a6a40ac8e4825104a6321c017808323db05e40ba51eb836a33d40a380d3036e35bc0ce91eb194a0394094849b1ace3ff46b48075085202ca8f5c1b519ea034c0db8d6f033a2c1c643806f016647a62148423085a417a8bfcd4705b232f2831c1791896067465b8cb520c645fa8f3c19d017219e413d8ceb20c60aea8edc28703b601cc36186f7016608942ba85e30c0641246ca514781da069c039832105b205948d390ed0db5357e5848b128e131e143844ca38c7218b40a6814702a6328c65f91471abe03cc02c819f23b635848f38139027606e418151e7891a12a46ac842d01661b043e58741078615d42bc8d63215f183c2fd4d099a1242bc69851e585de461a8f1ccf506d20c5a8f0c72b0e5e1f2c3c286f50d8a08948efc0b30aea10c43019048a3b3476467451b383be46ca8eec3f31a21476e02c81bb094a04e28ecc3211a85475e1f98d4c8e731f2c39c51d583be09e28e9c0f3146947461b88316a39f1cc43a351cd81be472468c82890516348469783692397183c16051c980ee099412651c7883a455469791c58c1e17fa8e1c327124d470689480b2a37f013c13481df040542a619080b321520592364c0b308963f3c35e41118076034c0bd80670d9204428dec0d319d946ee07380e519a6312c65c51b99a620c846a351b780f641ca8dac17902fa256c64251b380f6098c12751938286464a852d15f0399420e0ee90a49993420c66451b181e601640dc8136a35f0c840b251ab819646aa8d6c0d3019633c4675895b18f5326e01c803b193631d44ad8ca0a357020c03391a9a2b21ad28d3c0ed024d46961908244a33f2a241938b2ca32f142461f499788a211aa44fc073048905ce03c867b057602e406f8173206603d40cd487f80f219ec00d8053009e066c0ba483f864e2d9240ec3271435142e1068c4b00f205b416a89970c7218b444f8361232e0c348cf819d036a06dc185907310fe018c40e8c39107e46940a68147192a45446658cbb01ea0a240ba835102f21cbc3c286c50dd602cc28581d0a34b33d46808cef05120d4439791a38f0a1b1405991a1884610a4216914919f520766259083199206d40db80c50c5a18dc8d08cf51a021a0440e8d02a343312c8418cc9036a06dc062862d0c6e051c8a88ccb0d02333440ec81d0c06166c26184eaa33f08348ca887ea33b034c0d081cd024e466e87686e6a3331ecc3835195a06603d46259194a32f0834625816d0c7218b41828a3d10fe465647a8c952327053465a489f841a312c0b686390c5a227c1829191836a0d6a44fc20d23222254192889ea323312c672518f8b420822672d08323223322106c16d132e083466b8ccf18aa08dc66c8cd305da0bcc66d83711966051c471420d841a315245ec741077d08361068cb3199e051c43f420d90fe22f464b80f3132e19ec33c918f19a608d46678cd102a6014c6728117023a065c23f807701be09b415f820d013a183c2d0841119d22f241ea913aa32319d418b518f82da0bcc66c518d8ec2462e39886baa3131c243c286b8a2633344549c0df04da0aea498c3271261256e03b80df04da44c234cc6990ec1238e4718895067e227a45ecc55117a21fe44a832710fd22f60a68cce90a3214443f8a9302162442428c851021204344ad4851917a043c4285183989603140db85ff22ef332c3408ccca0a702cc8298066a2e71ecc3615083a10632d40a98c52a107052c0a48c569993332467f814718d905b65938a57164e05b41a39172a04b19d418a481d8cf6150234fc45109ae4092260c69f0ed105b68bb816d22a2336c6ab81230982329444a814119e913065a58b650c6e03d481981b71ade145c2868b4309822d4c270831482db45dc534881d103e265c0b68ff70cf6325c0ca8931021222520b6c679147a33648c38cd7230633440fa823302da) (ReplayFast.packedGroup 6 0x21fc101521d8196486c4d18231036a067406280c101061ad435987cb0fba1b3c35f812d0166123424d82890516359c6b8859b07a1486e8db89a3046206dc0da819d017202f46b78d011a82034c0a380730512486c05986bd0d821f6c3e586b10dc61b3c407812706c20d9c071800301ca354c0ba8caf057605e458382530106324290dc1b72432361c7fe8d7f0842363290cc0c5084e10ac6bf8d95242f166c30149a3934606dc16a80ab1a5a46dc6a081550a16031406080bd045200cc40683f31b2a48562d98d86934708c405581b5033a031405e89a3237a3484676814711f248449028d1920560944129802f0066077c0ba83f31a0a05e46938075242a1f74359808318fe472468d8367050608e482c52158d7e1b9405983410399481605588f9046206d469091bd02aa142c0ce80c500e60a2405986c10f961d049028d270b6634bc3018575220216246925211807200ec63f8b071939481605588f90462031405e8ffd07e6481469249a3818a268c8f6c431084610b482491eb8c06166c6be49a3a36e08c40da89a30e821d0c3e587b30d821b448f68d3523d60a2c4068d70a3db268c3a087cb0d8246dc0ce921119de034c8f68075101a02cc909c2911a8548464d187410f961b040ce80730512483e8fe80b2a41b0d9c1575207818a02f46888ffd07e6343c902c37509360ef28f8d1b72212341a4d1c9a323db46dc16a8231036e06d4625819d018a030405e862d0c6e08a4117802f006605d41f9817919f635a469d80d3028e01cc14480b30d7a1f6c3718591039a35ec26183430676126c5a249a3a36e0b5411881550a1603044d185b3045e15d42c891011a714426060903c93470b5411880c1045e15d4880880d0b223602118c0ab02aa142c0db81b51896067465c8cb51982332c8db80d323de32ec039828901661b043e5874113460b541188cc50b664422118c0c5018202f47fe83f3198600cc1ba82310aea0efa8f0c5750455268e62581b7199647bc0da8cc1015632e48db8cbb051232d4069819d00e602cc36187b30e5a268c65e836706a21a04884c80d1999268e62581b7199647bc0da8cc1015632e48db8cbb051232d4069819d00e602cc36287850f6a1b0c3d9872d0182268c65b81dd045615d4884858b1999460e29b844aa213067405c86810be60d44302906386c20b024d1cc4b036e332c8f781b5198202ac65c91b719760a2465a80d3033a01cc05986c30f661cb40aa850b018a02e405e867903e2203466686810b660d44662836107de0fcc15d803104f6025c0ba480d818a0f662c586028157055428581b7036a312c0ce80c5017a18e4316820f061602ac4d18cb51982332c069828d23de20348f89063016631dc35e86bf0d8200e43ed87dd0f961ac434686f515fe08d465b91b31976076c1ec822502ea15d40bc860301063334120868115a12bfe05e9043043a442465d480d989606d44d18cc1051a32d406980ab0c7218b4107830b02aa142c1b88cbd046e0d9c40691829347268c57f91a381a6433c6784aff934602ac62581b50c7218b4107830b02aa142c0db819d018a2bfc11b82351a8e354c6788d0923b61ecc36886e923f248244074aff815606dc625819d15fe0a3456c9193028e32646808b0718f601bc8ef91a30df1477e05e9043043a41ee8848cee95b343843c286f9043a003c002907a934702ac0db819d017a2b6457f828d23be268c680814721c21e1437c9043043a44246a050e18d5a1b4c87051df95b22bfc14680ab033a034c0658c7b160e472464c8cef02860394821907f024d268e56c8aff051a02ac0ce80c513461ecc36186f7043a088c00591dea13310c482449a395b22bfc0558c4b036a18e4316820f0616268c8fc9099134943a68748222a13303148f649a395b202ac62581b50c7218b4107830b13452bfe0558c4b036a18e4316820f061606dc0ce80bd170633d46b780d3028e019435286a90d561f6c3e587b30d961b9c8fc8127025a2bf4071850f21312b660aa850b036a08d48f08ad923ee343256ccad901724784160823523fa02ac62581b50c7218b4107830b02aa142c0db819d018a2bfc03981db23b61ecc904920d0b66481c9028a931a2948360db920b23f2183c6ca520b8c1e340a904cafd067e2b1a903c23523fa055428580c5033a06dc0558c4b036a18e4316820f061602e48f082c115fe476c3d981db00e602f433d86790b6648148a78d86a40b0a340558c4b036a18e4316820f06160674218868101662bf436087cb0dea08942bc91f9240733ec7fe8cf8a3f31ba4368819d017a051c093812d01c6142484cc17502f2073a57fc67b23fe2bfc8d992051a812bfe33d8d150c1e345c57f8d1295b302e48f082c1046a47f40558c4b036a18e4316820f061606dc55f8ad921320d248fc91ff24063454340860f1a2d478611a91fd0156312c0da86390c5a083c18581b7033a031405e836121320a348fc91ff2406341c68a902b2392094415a8c7d03aa17fc03791e11a2e1a041a85203836e19ec8d98d41240648163078d431a7a2bfe2a086810a6e2bfa901d1b3033a031405c82bf0bfe09b46a18c8108621a0403780b306a2480636187b30e5947fe67791b319d547f606991fb81ae33f28fcc28d0156055428581b7033a03148ed87b30da21ba43968351101e34048f6c68121ff)))) (q (q (ReplayFast.packedGroup 6 0x1341b886e70dd21f2c3d986a90d9e1d74094848d0a4a14c403380b9017a00f401f8d0d1aca09b404e82bf07ea101c3028d6b1fb635a214ac0ab05b2336c03890a701a6048c0ce80b9017a35ac8a78037007200f401f8c871a1a359404c809b12b6094c203917f1ad208dc140841f20b108c60a380d3024602ac0ce80b9017a0d8411882d506b20a5416c8cdb00e22d048538d6b229e00dc01c803d007e321c6868d650136256c203917f1ad208dc140841f23274344035514f8156336c0768071028e034c0ce80c5018202f403386a50fb61a24365801502520dd424683f31ad20dec1e58d66a14f02f40ea81db214d2d060a380d3033a05e48a781cf0dce1f2c3548b40a29f02ac16a835905b2336c0768123037e051c0ce85310a4a123409486cb0fb61a945a0c67b0156065c0bc82d506b20b6466d8123037e141c0a380d300ce01ac01e8237168245fa36dc6db0db21f2c3ee86cf0dca04a4898c1cf134712342988524852b0d8411882d506b2051c690833b0686226a118c361028e034c055819d017208c443f8cd300e2469c36586d10fb61ecc35886a50d86268c05982951a0a00f403282391a36347c15d91cd04a644c463f429581a602e405e829500ca00dc01c8c7f12b6026468d826911fd0a560558cd300e20d8406980b9052a346c4ad82bb18fe094c870c0392261268e47c8d2d037a34841b391c71a3521fe055819d018a02e405e867b0cf221fc69b89a319ae142c1108cd123660b043078ce9229e2892110c14701a602ac0ce80c5046a075c56c90e1051e1e1467486f90441268e0ce8d3710fe051c0698071234e1b2c36887db0f661a9436186f71346320c4078039046a019269bc14701a608dc1408ad89347051c0ce91a70da21ecc37b86cb0fb61a94358887f01a603144d18d3715b201941478005007a348c110c221228f15d43014d3781a602e411a82bb0582094c8a38d37051e183c691514780e202f40ea800504a23204898c17d010534de3618071033a02cc37b80c5044a15d43018d230bc617ac61c8b6502ba25e2691cd432366345a4d1c147033a469c36887b30e0e1bdc361807101a6031405c81db050e02cc11285750576180c1298247048a476c2f18321037a35c243fc14701a6067405c887f00e2469c36586d10fb61ecc35286c30dee1c1c4d18237046a203c8e482bb05822a4c1298d0703b60a1c3078247016608942f18d16901f06740628d0903b60a1c0598225217a15d43018d5484630d84055867b032e08c443f80710cf602ac0cb8147033a21fc8d386cb0fb61a9436887b30dee268c11a82370d9e1f2c36d80ed02f2203c0b3816509de2d046848d53047a06f48dc4b41a3922a4c68a8d07037a451c68649a3828e034c0ce80c515b201941408287051e001401e8d09044247242ba86031a8521fe0a380d30156067443f8ad905020a1c66b91c919a921fe0558237046a21fa407c179028e034c055819d101e1ecc36886e9234e04b40e78ce1091a14c47fe852519be126c673480f828e034c355880f00cd21fe8988cd6901f1bdc361867b0156065c069819d018a02f401f880f1ffa0fbc20380971ae635d412684211a6e0a1c059480f807a0014688887f046e203a43fc14701a606740628ad904420a3414785751ad2180c81c480f95263532118c67b0156065c0bc814701a6048c0ce80c5017a334c03880ed234e1b2c36886cf0fb61ecc3e586a50d861b6c0b281670462349c1f784071a460cf601f8066846301c40ce86390c5a13bc69681bd06163484584833d07ba02ca055c19d018a02f431c862d189606d40db80ab0462268c407830b237a34846968ced2422481468c902b04a2094c017803302ea0fcc0bc8d2700ea21fc1b392091a3647e48e487b318fe1adc041487f828e48448de81cd233a1ba48dd87b3193a1adc583808318fd203e11881b7189603148db921b105e47b4407482f8cf618b431b807300ea33bc69d91791ffa126c26185411a7a14dc417480fa43646dc4d18231036e06d4625819d10fe34d467780d3028e2d0405986c1101e1f2c00190f4968346dc67780c50cf618b431b82911a86180c2cd85411a7a130c69c85370936305c1a48b40901f08c48db8cef028e034c0da8d352436268c0ce80b9017a1af436087db0f961ac437186cf024e203c071836106ce05d4698817905764884129808290ff08c40da8c4b033a02f48fe91e72326051c67a921f19320a2401c80f5016605d435e81790fb61ac4041825304b621fc67551e7a3fa268c11881b5033a479c0018b83024e0a2487751e7a3fa486c4d18231036a067406280c1017a479c0ba802f0062038c1f981270da21ecc361874301660a24145822b1ad235c42ba859b2202359a8f3d1e7234606d48f3922502f2486c4d1823102aa142c0ce80b30d7a1b0436192210fb61f2c3d9921d0dc61b3c3968259048204b46788d47039e143c1a95225851209fc6a351e782f2486c11881550a1606dc0da8c4b033a031433d862d0c6e479c8fe922101660a24145824319ea35c4301859b0a8235ac2618d67244714dc24d8b40a443268c118819d0d7a1b0436187db0f961ecc37186cf024e04b4072921f23f2203c0e7850f064a2d3a90fcc7b160e32628f3c179236e0554285819d00fe032c90e8253047e096c05986bd0fb61b8c8f3887f83ba) (q (ReplayFast.packedGroup 6 0x1b7e678843122ea42d467745d98156333c0768071033a02e411b823519e633c48ff918706d21b7a189c06d0156176434a8313199d1a560de8cf4862703b403885d906c20a54036819d017234041898237046a1a541ac8cf319e247fc36fc2d5058247f4143920b0862454c2488cff0cea478a34ac19d0172429c6a38d0d05760b048d98a930c1e47dc1298d35190e35c414380cb08621a4a189c12300da17646808361052a031405e867b0c7218b433c805f06161a541898281050e45fc69a8251239200cc64383f31ad6105c6b483f909de274a189cd57214e03b41b081230626087c37c87850e8a26846b484ef0dbd268606280bd1ffa0fcc6b38375093610b41e24313818a030431686370aea180c6b885791ace0f4425e867506251b7e038819d0dbe0cc40b347c58fbe1f143104695a14e03b4038819d0d2a087437c87850d8a1b4c097849b1ace3ff46b484290166035c6b54695818a02f433d867905020a1c6a38d3504a247240198c8707e635ac20b8d6907f2268202fc0ed052a01b433d867906b20b544d28cfb09de017c140828719e233bc8e48c7b19fa105c1fc89d280bf03b44d28cfb09de10a4038819d018a03048ef86f90f0a1b1434a86d30dbe02cc8d3812f02ce433c02f848d093605e467c91ad03ae0f2c1ba8014934b067406280bd1ffa0fcc67c8033093609440978cef0da20a1c83e90428bb30a5409186390c5a0ce418585d8933b269419f899c901f01c416c828d0246067405c880f1992469c36887b30dee1c1c8ef8237046a33c48ff82bb192f076c1908ad384a60912407c0ed00e2203c67c8cfd033a02e406b84210166454c35e86c1091a1f6c3e585250eae1bd429891df089608dc30282c119e1203e038819d1ffa128c67d852507ba0f6c2988cfd01ae02cc35e87db0d6f1d5c22245d985b22b0419f8aea852b01b46764231a412088619d8343169d08465698b7d068e2c32036c231052a0844036822105aa461c68f422184620a5410881bd1a5a02ac669814701a606748d386cb0fb61b8c0e985371a5101b614a81bd0462084409180c51a36440c03686031a5a048c33d862d0c6e162469485411a4a130c29b849b175108460de814701a602ac0ce80c5017a088435b908f101e1b9c37487cb0f661a4435486cf0dea1b0c38985d900ca08dc10a821119ae354c03880ed01660054214837523ad17660a380d3033a000400181290bb208dc10a8d530166126c2118429229235322ecc48d028e031406085d91a12354c1439107093615d41e88d4a8bb300e40028001006e034c0ce80c50502421415780b3043e05e430285d90bfe421a407c6b7037a051c069819d03a607340bc880f0d961b443ed87b30d4a1c3436186f71a6e019401b8001000a00e464b9085833a031405c80bd05020aa415780b3043e094c30285d9013217fc6494d37837a08dc64bcd530a6e353a407c19d01a6051c0e986b7037a02ac407823719ae354c07681290a12143c468480f833a034c0a381cd02f2074c84786b7037a02ac4078d37210a1c42407ccd119ce203c09480e301ca325c8ddc053022d423e35b814701a602ac0ce80bd046a2bec35286a90fb61f2c36586e70e22074c0e68d3719ae0a04154825304aa093466a4d3782f206f40ce80ed02f605f4094880f1aa632446578281055221fe12987f4901f142428789de8d6f088416a81bd028e034c055819d018a03048c38cd91ac201c407686b71a1600f40eb8afb0d4a1f6c34486cb002a04a41ba848d09360f2c6ac46b781563364038814701a606748d991b51a66423c14380b3084610a421691491ab508860de814701a602ac0ce80c51a6e1adc285822119ae33448d98cd523b61ecc3748cd9039a0da40bc887e8d6f067469b814701a601c407691a7233a1b2c368817902fa1f6c3d9887f0d4a1b0c37b8afb101e0da435b4afb846a00f403246b7990a256c68542958462051c06980ab033a0a5435b8d3715f6336c6a380ed234e4674365817902fa1f6c64386a500ce256c01e8d0c95f7067414a86b71a6e08c40a380d3017a0a3456c823515f609348dd80ed234e4674367817902fa1f2c43f872b06e20d341908c8112b6341a8ddc0ab017a093485f819d0172142c66b8cd5057e076c3078ce319d210942d980b322761b048b3822495f71adc0ce8147052a034c1468ad9046a34dc09186390c5a0c2c11880ab018a19ec31a8afb0a16335c66891b304da33540cb887f056a17fc6748a250b663ff489d859f160a17445814afb833a051c069828d15b208d4062807101da469c8ce86d10d9e05e43d987cb10fe1b0c3958371056a02cc1a685ff064205746918af90ba62bea35bc295024602ac0df8231028e034c0ce8cd31a4203b48d386b7233a1b3c63f817902f61f2c64e872b0fea46ec68c8289229f0c841a64295824602ac0df8231052a334c690817f229d46f606286030b4a17fa8ddc253239209a468d8d05050608e401e82a900ca4564388514f8d6e31fc0558cd30462051c069819d017a07345a086e9068a0c843d98d190e26094412691c903be094c68d8d0504720aa235bc0ab19a601c4118814701a6067405e817d039a2d0437483210f66346435b824d04a600e40414b4181da01c436d8164852b048c05581bf028e034c0ce867b05b2336c076829502f206540cb8b41039a) (ReplayFast.packedGroup 6 0x1c0c3a0824b0b66361c7fe83f31afe0dd487e480f8156339c038819d018a030405e8251006607540ef83f31a2a361c11a842b0bd615d42bc83cd1afd0c4e8fe829503720674218831306e2203c411807101661b043e58741170226946768d211a4e346c83ec68120f9269684289a5046e08d4684508583720dc405e81d503ae429c1288d090d0233bc69d907d86ce13bc5be49a58862067403880b30d861ecc3c186c10f961bd435e87db0e1a06e41b885eb043a15e416a90850d0241f44d28cfb09de08c2842c5750862067406280c1017a35a46b38d351a8e13bc128824d0066094c1e982ab091a175c291507d8d0226941b3907d04612696038843116fa269483ec4ef1a99208e14a81b906e210c4055819d017a334c66d8ccf19ae3354340823706ce094441181d51349203e14a81b906260dc421880ab033a01cc4078cd319b6333c66b81db046e0d9c4d24313886247f4055819d018a02f483e850b19a6421485f8cd5144a02cc2d98ffd07e61b0489d831319bd4216055819d018a030405e8251239246cc01981d518f2334403782350bd615d42bc83cd19bd41f621891fd052a06e40ce80c1017a01c405986c10d861f2c3d987410dea1e0c4078b8120fa33b467a8cfb19de47fc34084ef04a208d4291802f23be123416a813aa0fb10c48fe819d00e202cc36087cb0e82203c5c086c30f661e0c35e87db0d4a1ac414a81b9015602f483e90870d0242142778d3b049a472412990e11919421e03880bd1a6a09348e4825321c2321a842d1fd033a147c29b8d3d015619ec8e491b3032e25a40e1817d15f631f283ec67b1a42349c68c868109de47240cb8c7f02fa25a283dc31b169d2e0606280bd07aa0fcc019837504a2346487e9178901f10c48fe819d00e202cc36187b30e5a0a540dc86350c5a203c7fe859f017a031414a81b90862067403880b30d861ecc396880f07e60dd47fe86c10f961d045c08ced21fa33e25c0c06d052a19ec2a080bd018a06e4218819d00e202cc36187b30e5a203c1f783f50d7a1f6c3ab8b810d020c845af8b570a6e452469bc5791a512e066b585370889203e0ce88bd15fe203c6b44aff8d020c841b2834e917b22f467a49d78b662d2a45eccfb064216cc2778b4a852b017c0558cb300da332c05e80c5052a32ec128803307e633142778cb903be32dc11a867b196a331c2a0853713ad17ae832821e852b017c0368ccb23de32e42ea80ab196601c40ce80c5050e17ac66686030aea22f410f86f90f0a1b1414a48bd846e274c65e45eb80be32e4143806d199647bc0558cb30bd63314407c4ef0d7316cc18e8b4a8bd702ac6598071033a031405e8ffd07e6330c1ba8579077e1d043e586c1052b02cc0698cb480db017c05586390c5a06f40dd830b198232cc65c806d046e08d465e8cb7236632ec19089d3199a0a5410c8ad10bc22b3214ac05f037632e40368237197a274c0558cb3037a330411a8cb7236632ec19085d500e20a3465a80d3033a1ae414a85eb16bd1ae666686350c5a092c5ad87030b3e1f747fe86bf198a10ac05945eb8376017c65c806d046e32f44e98ccd015632cc0de8cc1046a32dc8d98cbb00e20a3465a80d3033a031405e85b30bce33140598ffd07e61b04661831386ea1f2c45e42958c6a18b4666859f0b663ff4662406d80be06ec65c81bd198232d431c862d061603140368367161208c465e83130baa02ac6598071051a034c0ce82950df21e1436280b307ba1094217914919890a56146821d06760d0c4de406d80be06ec65c85d5015632cc03881bd19820a3465a80d30c7218b4185819d018a01b410f85750bd6180c65e8ccd0af2330c7fe8cc5085602cc35e86bf0fb61f743588703052a32ec19085b3049517ae2ea80ab196601c465a80d3198206741498371218e1b7c66685e31349175605e81d503b6094465d406d80be06ec0de8cc1015632cc65c8cb501a601b4038828d0c7218b4185819d018a1be437887850fb61b1438685eb22fe0dc415790c70c0a17542ff8ccc8bd706ec02f8cb501a602ac6598071197206f4660828d033a1be43c286c501661bd43e5872b0e0a1ae406282951976076c190834f0496179c189d1c519990a5605581bb196601c465a80d3017a09348e4825321c231da036c071051a067406280bd15fe1be437a87850f961b1439580b3069a0c8465d825100660fcc662841f198d017e0ce86390c5a048c03682950626017c19c828d05b20c2c2f58b811a6e032c83d880f23be31ec37a91c90f9633bc395914ea0f70ce409180ab037d34de19c8123015606fc0ce82d9051a17ac5c08071018a203c8ef86f90f0a1b1405990ff15af10ac2179202901f0b645c0833906e208444078ad699ff480405945d98bb2088a5c0c0ab199d17ae0558ccf046a08dc16c828d033a03140388cf123fa47fc0ed832115a20d34395872d0f961ecc37a85eb044a451c681405f80da017c67a49d3818a47124d2c28f01aa02cc35e86c10fb61f2c38686f5055e087c30285cf0aea2e0236fc281018a180c2ff85750c0a087c2eccff5055d017e03686951a020c4c14a80ab018a333c2ec805f0dbe0a04143828f19e233bc6819071056a17fa36fc0ab199e01c40ce80c5017a33cc1b48cf101aa1b7c68186030bfe15d430282af0e221f2c37a821f220e41ea4d0c25119dd))) (q (ReplayFast.packedGroup 6 0x33ac0ec825b048933de47c80ab02ba05e419c81bf19ee05ec0be918f195a32c465785370d022d5a8c7c0f3022e322602f91b711f2423c6b18295015642fc0ce80b9018201540268c8121fa322267bc05f236e23e484783391ac60a5405590bf033a031405c80c1017a340c6778d0121fa22f467b838107e5447e0bc805f236e423c055819d017203040ee895b045608a43f682d500a60d341b0918f05814426055805f236e42fc6b1819d11f2423c05986c30f661cb436087cb0e820a5405c80c122070efc2ba90ff845e0aec16a8361069943f605986c30f661cb436087cb0e821afc3ee870306ee0efc2ba822b045e075416a824523ea0d3287ac361057543ce00e822aa1e3126c66250e780be46dc05590e18a1643365128ce8a14f16cc1f34b418156017c8db8cd5033a06ec65d8147234e2d0419d81cc92d31a042778968a11f0a24909505f8d821f2c3a08375006647841df504985aa08a26b1c8f919cb10bc2108d8e9713051c5a04b878eb61d843e587310e821b1c1df80b306ea0dec1448b8587e634ea364c5370d912dee8308d60962b418465f480da2b21d6a395c14716290a5602f82950e56351c406874e962b126c0948ff307851cae02f82950e5642f44068d54938b16cc1258249001e0cdc0b2498d85120c84008801302d60f7c125472b8156017c8db90bf052a34c4144819d01661b0c3d9872d0d821f2c36780ab052a335c02f91b71a620c840ce80c5018202f433c880d1aaa33c43958d53037632f40a380ed024e2d0416a817902f605f46508c83221209dc3fa472ba36e34c414483210d022d3c1a984ef05aa35341f9803304511b7e24d868116890a5602f880d052a017c3a78cf50e56017c8db874f00da0a5405590bf033a340c56b80b30d82333c67783710f960c8458b8b130e8216cc36f472b80be0a543a7836319e91b7e56b80c5017a178467d8ffd07e633e41ba83be8bbb3ff46c3429f8936454a14cc05f236e34d405590bf018a02f401e81d9002a091c1ba85b321990a5602f91b7018a02f433c90490bfe1d3c1b8806d05320a7c14a8367054a35c469a8d570bba00cc0ee83f304ee35a42d9898c8bbb017c0558cdb236e42fc0ce80c1045608a42c882d505e6359c660842f028e43c214ad04900be03142ff874f06e20a6414f91b700da02ac33c82950bba33a46a186df04ee077402f91b701564764674819d018208a46b182d505e60d34666872b028e03b44d3c7cb21e91776055805f236e42fc0ce80c5018202f42ee90590472269c11491f1218e00cc0ee85b323b9269e055805f236e42fc0ce85dd01661b0c3d9872d0d7a1f6c37182d506a20d342e8820d16f20c840ae8d33039a0bcc67242958156017c8db90bf033a336c6b885dd01660a5482c45dd8ba617745c3429f818a17fc14f829d134e27146b849a7853a0a7c4d3829d053e03142ff80ab00be46dc4e291d88533017c06290490bfe1d3c1b891b70156417c14c8b8916f62c545c282411a86335469a868102c605741a38d41037632ec843c14723390a668db83670532439c69a505f80be46dc06290490bfe1d3c03683710156067482f90bf21be2e2458a8b850bce47646b8505f86ce35c48438425085610bc82f508786ce02ac66d805f236e42fc0ce913f01660a5611c86c11a1a0a543e5910919821b3c16a9024a09319e447c8612a04b051c8d34b0fa23e36042138d88934335bc0dd8cc091f3203402f48238d7a02ca36fc3670642282a189c5a104090a566868d5705e64422036d225050634d202fc0ab033a031405e867b00da0a540dc83130bfe1814411805f19a633b46908d2d11f201c406986df06e2346c1b390df04a6093468c85411a520c8429b8b0e8dbf274c189405f862601b405e805f13423404069904913a6354c1b386df03aa076c812504993420c4c036823713a6354a812c2511a81268641180c50626180c2ba80ab033a02f482489a1199e034c812908504a200cc0ea83f30bd601d46705085a17e335482ac1db0bd54096214842d21e526868248823018a0c4c3018575033a01c481289a123f646842f549a1817a07540ed89a0a04b034c038904900be208c06283130bfe18140ce89d3210a4094059836720aa0aba842c0c50c0602f4214842d20d20d9c36f81d503b609448bc50698b12352a824c0c5062617fc2e682372092274c06990250846353a812c0ab062641a403885cd018a17fc8248823033a1a64812506993a6335a824d20b19e1409606283130bfe18144e991831a9d2e061908b4680bf208c06283130c0615d414a81b900da017c0ce915119ea429c6b7807101a647a42f582371701208e18982950372208c14682811703274c6a3482386260a540dc8d210506274c68d4313852a06e4189880f901e0a3c1488d20901f34bc1468d70862747f414a81b900da02ac0ce80bd062634bc6748d031ae23654824807101661af436087db0f961a9437a880f1a8609440ea81df1a2e08d457d821d02a60b546b190251b25203e0558ce900e2067482480b30d7e1f7438186d9018a02e405e832103b60914129904d02ca05a400884ef1b123ff41f78d8107ea42ac6c74313a3fa0a540dc806d01560c4c6968d6f19ce203c6a08321104610ac21789a5a0d2361a411c80f1a82076c0558ce700e2067406280bd01661afc36087dd0f96) (q (ReplayFast.packedGroup 6 0x107c6c74695a2f210ac6a14081837e06f402f91b711f202040bfd08f223d02060df81bb11f205740bc8123052a02ac02f91b7217e067405c80bd01661afc3ee86d90e061d2c3f688bd1ffa05fc681869519f626342d983e304920fd40408253013e31ea45ec17919f205ec0be8ca91916256c3fa8ad31a1d1fb6055805f236e42fc0ce80b30d821f2c3678123018234e46778cbb028e469c16a917a837f048c055805f236e42fc0ce815914861fb40df8b150e4e0a2c05986bd0d821f6c3e586e30d9e22f464a8ccb2076340264ac8bd00be46dc091815901561fb40df8b150e4e0a2c52190bf033a13bc64a8ffd19f6424c6624c95824602ac02f91b7217e067467c9093198522f6055805f236e42fc0918a43033a05643f681bf162a1c9c14580b30d7e1f74381817902ba325445e8d7e992b05740bc80ab00be46dc85f82950246290c0ce81590fda06fc58a8727051602cc36087cb0d9e1d0435f87dd0e0613bc64a8ffd19f633140bd817d195632344ad87f504a6329a64ac15b02ba067433d8cf91986467428485170a822d5a58ac29500be02ac0df90610246031490b8d588fdb017c0918a43236e056405590bf033a06e414c8321051202cc3f686bf0fba1b6438188f902ca003c122824b04a62c546bf8d951ffa485258ac0ab00be46dc85f819d01661b0c3d9872d02460a5405c84ef208e1a0487a834e9487031452190991afe48642ee4a43a42e35fc2118d7c8fdb05e402f91b7024605640dc829905120c8405590bf033a02cc35f86c30fba1ecc381872d11f21fb46bf8d95117b34047fe817b02fa361c6578c910b661fd412982488fdb0a64144832109de411c340834f0fda33e47fe88bc8fdb070444d42999ace35bc7fe84ef1ad105668bc84ef1a81048e055805f236e42fc0ce88f91ac6048c6748cd5192a0a2c059412382b22c7c0ac81230fda067414c8a43037a1a545c48cc09487048c6b188f90156017c8db90bf033a06fc3938a4301660a2c88480ed1975290e52182998246358c47c815b053206f48848d0682b3056409187ed1ac623e4055805f236e42fc0ce90fd162a02cc89883b90c5a18dc26181bf20be1c9a58ac1230fda0a54055805f236e42fc0ce86bf0fba1b640b380ed162a330287ec15902461fb46b188f90156017c8db90bf033a058c87e80b3221244c60de911f9a6a0a2c6b8510980be46dc055819d018a02f40df8727051633bc65d8d41093613bc8ce8d3b0da20fcc3d983750e860ef287ec7ed033a1af436087db0f961b8c3678a430a0e06f44d0c6951342051c898919c94871b043e586cf0d7a1f6c3718123052a017c055819d037e41846798a432077051c0e6903b234d290e0918d6300be031406080bd199613bc6448cc482471fb46b188f90156017c8db90bf033a048c0dc89a11a6a35c414580b30d7e1f743a590fd148635a287ec0ab00be46dc85f8d63033a1fb447c8d711a6a0a2c05980c5018202f4644415982ba056414c81bd11f20a6439381b90772017c8db862d0c6e130c683905f851632ec6a0849b181617a46064d07853206e414a805f20c2358c05591b7217e067405986c10f961b3c6798cbf233a126c6b0429982f21fb46b188f9052a02ac02f91b7217e067469a8d7119ea0a2c0bd817d0166329464386bf12b61fd43ee8d0d04a61a3438182988fdb358c47c80ab00be46dc85f819d211e02cc3f68c948a4742fc2918b4f02d603b48bb4523a3b20c8465d8d410d02126c2914ca78156017c8db90bf048a09240ec8d171a2a16cc9034c959ac623e402f80c5018202f48738c89a0be0fca3f6c0ab00be46dc85f8d63033a23e484780b30d861ecc3c186c10f961b3c35e87db0dc61fb464a8d431a7a33bc6448b411a821a0429b851e992b1fb4055805f236e42fc6b1819d11f2423c05986bf0fba1c0c36c8321192a059264dc47f09d932263f680ab00be46dc85f8d63033a23e484780b30d821f2c36786bd0fb61d5c37180c5017a34f46778b411a8213bc29b8d3b088a21fe1fa83ee8fdb02ac02f91b7217e358c0ce88f9211e02cc35f87dd0e061b6414a80b9018202f40bc887f19121fb464c832121fa05ac00780e7048a329c129805101313266677817b193d322643f80ab00be46dc85f8d63033a23e484780b30d7e1f7438186d919120c840b58c958022003c1228253221132260bc80ab00be46dc85f8d63033a23e484780b30d7a1f6c3ab86a5052a02e405e8d3d19de05f4640895b009a026c68383f5007a11140e1806690ff05e4055805f236e42fc6b1819d11f2423c05986c30f661cb435f87dd0e060a54149815d223e463c6448005007a326c6838c7d10fe0912644c0ab00be46dc85f8d63033a23e484780b30d7a1f6c352867b192a15040dd8c8902fe32d464c91a18286019a644cc950a62017c8db80ab217e23e48478d63033a02cc35f87dd0e06057414a86c30f661cb488f918f02f21af43ed8757017202f4644817f19fa31ec04d8cf787ea111264ac05f236e02ac85f88f9211e358c0ce80b30d7e1f74381815d052a1b043e586c30f661cb488f918f02b605e43678cf70376149424691a1192a32d464c91ad828604a264ac17b233a32528d0c0ab00be46dc85f819d235a467463d8cef234233aa8d6ccbb18ee32dc8d0c7f515a70764569519d828e04a28c7c17d19de) (ReplayFast.packedGroup 6 0x35de02f835b06be412c6c3837b083e035c010807111da0efc2ba85fb0c0a35dc13f8d5321870da46b04d77883e02cc35e86bf0fb61f743ab87031aed23b616a8d87083e035c03887410e861f2c3d986c10da202cc1438d2d05fa340481281be82bf017c1af82d51b1a035c038907304a234b40ea81df1a2a08d401e80690d4a1f6c344801502be056c47650c1a09610ec6bf837b017602fc20f80d7004201c40d486db1a820a2405986bd0d7e1b043ed87dd0f961d5c3818741077e15d42fd86051aef111c1fa83db07ee0fe41248d77192242ae12991268db741cc1288d2d03be0a3436d8d148e0301a435287db0e02424e12b82448d2b1a54059508181661af43ed905f8eae111a826c2370bd5412e010867b0a822cb42868b20a08b017c1af82d51a9a162c13f8d2703b6420467d5037a0220da48224c8d8846035c22585090785290e1de8945891a04e2312c1d50026076c1df91e11a4d058e0bc80bb017e05ec0be8cab20963232010c16102ba058c52180211996017c3128d6f06be0d6c16a8361210e340247cc605055d023601380c6804319e447c807d086e0fbc33d83f30702106c1ba801f004e00cc1fa8b891ffa00842778a4302c6058402f85ff0c06031c2ba808f01be02342d082070e5640dc4a28d131ad62e146a750378532343c6a58b8584aa0a8a395ccef22f232ec216872a91f300842778a4302c6057402f81bf1ad20d7c1ad82d506c2421c67d402189de0c8447c80250042009c06182511709290e0b18161148618946b78b15a1ae3582476cd8d00e2107c4768d41050e45aa476cd8d083e0f5403881550cf619e48ba8d532392324420b819707f223b2312c0710642350403d9073171209446968d8703aa077c1468d15046a00f46c680d7083e17ac05985750d7e180c3ee843b0d1a18946bf4a4380b223e4521829900be0d6c86b84ef162a01f421b80c70bfe0ae48604a4389de016447c90370cf213bc58a807d086e0fbc33d83f30702106c1ba83f500b2017c06380df011a25146b590d7218125160ae8a430486251281bc05900be19ec33c8b1500fa10dc1f78b8907e634d41c090d70836031c653c0df21812c566b490d71ab523e6277816100e20c8447c815900f641cc12881d503be2c545c4c07b04a200cc21b83f2962b35ec6c18d271a2210ec06b8423051a08d430185750bd523e61908161085a13bc038805f0cf619e43f6807d086e0fbc1f983f500660dd41c0841b11f2290c56bc2511a79290e03880d7215523e614180c704a2037c69847ed99f634ec069807b20e6094469381df051a344436dc0b3046a00f434ac6c10247456403440ab9b2a126c66640818c6e18b41dc84c31a6a32ec6a08d4309361a04606405fa3fa017c05580c50246020466f8ffd242e439a14ac32102d5020604081230156017c8db90bf033a031452181bd03762d0447c82950db63ff434a87ed0db21f7435f80b30e0a40dc1908b4f16962e242f38d028fdb059c0b480ed0642330234ac0c500be048c0de8b41015646dc85f819d0d2a2b5c059429591f2290c0de808102461fb414a8ca71ffa40dc1908b4f1696179c58a4ca79b022c3c45ec42522910a563f688f9018a017c0918a43037a2d040dd8081052a02ac8db90bf033a02e405986bd0d7e1f6c3ee86a50db21c0c3a58ca7117a3ff481d80ed02d60c8467a8d69028e429c0038066a0773304662898d214d22f66b3832111791fb647c80c500be048c52181bd168206ec8db86950fd9290e02f91b7148623e4062812316821c9c1458295192b41846994a4391f2017c14a81231486020405591b7217e06740598c9520c206e439380ab00be46dc85f819d01661afc3ee874b010240ec8268ffd20be004407690a71989417e826903b19e63ff4055805f236e42fc0ce80b30d821f2c36786bf0fba1d2c0408cbf233a123482f90a71ab5417e06280c106ea0f2a826c1231ab140ee02f8d63a36e34ca64ac6c30f661e0c35f87dd0e961c0c36c90bf033a32540b481670022358c1908d671ae23ff48538d689ac71b0c3d987831a6a33bc6a08d430d02147c29b8d3c992b067405c80bd02f232546538d631ace33d47fe817b02fa35a46528c870b6601341f283f50135358e19088bd169e2d2c7fe8d078d024852653cd031ae24134190825302d6003c1224c959a6a33bc6a08d430d02147c0e188d093431b1c05947f5864216cc19b8248837f332c2778cc48103048c02f819d018a06fc0de81bb01022d044d08c950db63ff490b903706421c145c487f48e0b33342158cc48db706ec0de81230156017c8db90bf033a33e4661870501da051c36d4c95a36e34e490b869496832d04144828b1ace485c6b84b41a36e34d469c9217211d268604081bf037606f409180ab00be46dc85f819d018a02cc35f87dd0db21c0c3828ffd242e2b5c4d08165001e03b412590c3199926860df808115ae1b043e586cf0d7a1f6c37181bd0a0e06740b1832113412b5e36087cb0d9e1af43ed86e3037a017c8db8d35168233ba382ccc31a72359c07691ae810306fc0dd808111f21c143facad71a051c1602f91b702461a54058815b02ba05e414a80ab217e067406280c102f605f458a8425085645246628cab191a35ec4ad87f51a22094c01e81d9048a1c143e586910d9e00548ce8375091a0f2a58ad04715a7))))) (q (q (q (ReplayFast.packedGroup 6 0x354c11b834f0c0e36321a7c29101661af43ed870d06c60aba14cc07b0d7e1f7434686bd0fb61ac40448071239209341288c9104a6075401c815f92f2020c1eb815b82b60052044d1fd011200840af8971069e35c41459099035601c405986bd0d821b143ed87cb0f0a1d5c3a087b5207a1d3c6a382991ad617a62f48607168617c281ec021213201c40d5808902be25c41a78d71051602cc36087cb0e821af43ed8757063a32347fe867b22ee2d948608b4380fa33dc2e78b4299ef01f467b4c8d9ad62d7e8308d5c9687112c223850907ea0ef41ba83f0869f06ac0388321069e035c6c78681137a018c44d434f851208f484c80b30d7a1b0436187db0f961ecc3ab87410e5a2d0c6468681069e40f433c861316be353a81ecb651ffa01f484c86790c262da42e786071a9633de1df83c306ea142467b83f0991b426414480b30d861ecc39686c10f961d0435e87db0eae3ff433c8d811aaa363c2f48613069e2d7e5b482a513792d0e84c80b30d8a1e143da86c30f661cb402d8b430d020d4c1a782d506c22d7c02d86790be6181416080df207a09ec15e4b43a13202cc36187b30e5a1b043e587410d7a1f6c3ab805b1ffa36046c785e906a60d3c16a836116862d7e2ba822e968702cc36087cb0e821af43ed875700fa0efc64683750c0a0fcc05d82c092e347f4044802112e235c4145862d02be3ff431a859f213206ac03880b30d7a1b043ed87cb0eae446c87a8b431ae245ec2bc831d16bd45ee6909131a2fa347a5a1c6f50e8217a45a150f59ae2359c69290f51a95446e010909900e206ac04489711ae20a2c05986c10f961bd43a086bd0fb61d5c316815f1ffa18d42cf867b226245dc18e8b5f16ca173c88d90c199f2150486051779ffa017c2f4916b9ace0d6c1b48d58a2632d0c6be512780be25d6690897506b5448e16a835e96870a2c02f8d291ad6076c2bc835f05aa08924b8c0210c5a057c7fe86350b3e02240d5807106420a245a1868116be25c406b912692e31a0484c80b30d7a1b0c3ed87b30eae1cb44b88352a23f0e0406f841a92e31a043168ffd0c6a167c5af909912e215e488f8d2892e325c4692511f96ca173c88dc579230633b25a1cb4301ae363a5a1cd2f051218b47fe86350b3e426405986bd0d821b0c3ed87cb0f661d5c3a0872d1ffa360484c8b430bd2363a046c08d07e52d0e5af835312e308644de45e980fa145c28683bd088a0dd41fa83f08113057c7fe8021213206ac038805f0c5a18dc0448d7112e246dc0ac8d3506be0d6c4be82d505fa0d8465d84c319de03b424d908722a605745a185e9168925c688d8021011235c40af805f12fa25c44078285051e0d6c68d897586d2347a4b8c07d04a200cc1f883f503be0934129862d1ffa18d42cf9099035601c433c80b30d7a1f6c358875712f2447c20391c9012e184c4ba850d12e2448c22491279a5215e46be49718ba2175c892815d12e135c63938d70a23702240af8ffd004242640d580711a86346469a828f12fa446c367805f06be0b5447d8cbb21ae34ca4bac67b0cf2106c309809712ea05745b28b5f0b9e2da287ecd2f1aaa35e411b803f00d10226010897d01123f568db8d430d020c6c596497d81aa032c06b8d3d1a9e4724647408980420ce4407862d02be3ff431a859f00fa42640d580710cf202cc35e87db0d623f5434090fd049a0944129803303be0fc41fa808902ba2d945af85cf16d2184c8e4911f12f300e4043408987ea094c05986bd0fb61ac431686350b3e19e4044911f2392025c309897592fa25e42e78974a23f31fc6458c7d221315e411a9114a1fb1a04010862d02be3ff431a859f02b234642bc831b16bd3f5603e807100be350c126825104a600cc0ef83f11a2e0fd47ea803d010e324a825cd890c6a18b482550f5846e42d2825c59f22862d7a0afc4ef1b06035c0108d89213206ac038805f02be2bfc69d828b01661afc36086c30fba1f2c3d987030d9e1bd4396904b21ea35a41af82d505fa06fc8128cfaa1eb362419086811b0619ec2a08cfb218314dc5ab504b8516017c693904b1ad20d7c1ad82d51fe9412e69381db051606ac03883210d020914197834e95ff01ec83982511a4e009401981d503be0a3c68882350bd615d41e6914282bf13bc6c180d70042362484c81ab00e2017c21f83b902be34ec14580b30d821b0c3e587b30dea1cb457f829906be0d6c16a8ff51a4e0bb46ad4ff5a08608dc6ad83691a992bfe2778d8903560a2c2778aff19f5057e06180bf004213bc6c49099035601c402f907304a2349c01781d503be0a3c68880b3046a1b043e586f5043a0b5409b835f037e0b646b44021a096008403e8ffd086e0fbc1f98d7f07ea0dd46c681578842035c2ff86030c0a15d42238fd1077d00868258d871b1a107c0af80211a82055c476c19f1a0123a611b82af1fea410a0abc6030aea412c6c3805f11d235bc1af88ed02ae35de20f837b077d23a63018575083e035c038828901661afc36087dd0f961b643818741131a0efc0abc5891afd00862ff86052096363406b802100e2017c33c807b20e609341288d2d04a600940ef80c71a2a0adc11a8d5304fa0a0489f808b02ae23a20afd04b1b0e363405f80bb087635fc1bd90c11ade057c6a08d77162b2c5486d50e7a0861bc488988f98fb615d438688f90bf5) (q (ReplayFast.packedGroup 6 0x52c6c948178042017c312852b0a6214bc2468b7b051201c40d480b30d821f2c36786bf0fba1c0c35e87db0eae0c842838d2b03b6092c1ed82991036205c58885f90c0a3f6c825d137198d2c462ba85eb046e41a240dcd81220a333214cc1a900e20a6240bc62500be47148ed8d808c4b10e421e8d8082c72dec1448071035202cc36087cb0e821afc3ee83210042017c0b1852f091a0ef438186d900e2004400981650af70cdc122416396f60a2403881a901661afc3ee86d90e0615ec4e2881700b61b043e5874106421894122825302c6095c6a641638176016c03881a901661b0c3d9872d0d821f2c3a086bf0fba1b648818071002205940b18cfa902f15ec2e683b916f60a2403881a901661b043e586f50e821afc3ee87030db20c8402f86350c5a167c4e28d272096450c0ed85eb044a449440b881b048a08dc1a18b5d04a63534588901119f60efc0b1801102c927161908289035201c44e2457b804215ec8d78d890f5310f41ec457ba3ce2dec1448071035202cc36087cb0dea1afc3ee87030642008428391e31a4e35340ed82370496441c2a685b70af61ea43ef87e50d0626f28f3cb7b051201c40d480b30d7a1f6c3ab802100be479c8d78d89087a17fc29586051b0647a6298844aa35f016c5bd828900e206a405986c10f961d0435f87dd0e061b6435e87db0eae0c84010805f131a46bc6bb89a3077a15d41fa83db07f21234879881f049214bc12980bb087a027464951e78042478c1a78d88a3c72dec1448071035202cc36087cb0e821afc3ee87030db21af43ed8757064200844c691af00be268c1de83db091a092c29781db087a34ba8d7c05f19ca14bc24683c50aea180c6c74ce5887a363a4d1c3bd134611125bdc02116f60f548d791e11712339445ec8bd208d47861ea917923bb108469e51af886a01f41f9803304a2017c21a852b0a6201f41f9837507de0fd41ea917923ba1cf43ed8757088a34f25bdd1af16f610942158d8296f746bc14881a9004201c402f80b30d7a1b0436187db0f961ecc3ab87410d9e1cb45bd91b71a76475c69c9105087232ec29780ed091a128c094814b1a7d475e8db837b23ba475c69e8d310c0e112c4d183bca3bb017c8ee51d786f646dc02d8291017634f46bb83bd0aea12342928531045e112c16a86050bae0b041b0835096f746bc14881a90042463c0ad8b7b004206a4148807101661b043e586cf23ae34ae02f8d25220a10e465c852f01da12342518129029634aa8ebc29123ae02ca6a8d17f1aa232f48efc14b0259475e03d805f0cf60934128825303aa077c8eb86bd0fb61c3437782911a96343c11b803d03fa0cb41544b7b80f60a4403881a901661b043e586f507724134693914316f63532826c0710166057c8268d1aa3bb14bc24683bca09b01ec35e87db0d4a09440ef8d05007a08e4034415f80f602cc36087cb0e8215e46bb82511a9e0754826415b80f601c4059802100be46cc8e4824d04a2094c0ea815b23b6057c6bd51db8cf6475e21c852f0a5631f6251854482bf1afc3ee868d0d7a1f6c35880711a1e322c01e815e82b701c405986bf0fba1a3435e87db0d6231f401e91cd1a4e31fc1bd815aa39b15e411a85ea98fb1afc3ee868d0d7a1f6c35880711a2231f41bd803902b7056c041518f852201c40d480b30d821f2c3a0805f1a7634648e38d39220a10e48c78cbaa38f15e46bb8d3ca35f008458a8d8915a6350c03d90731a5e0ce440781a900e202cc35e87db0d4a45ec6aa910d846e44328c7c52f01da0b642469152a21b01ec0348039007a324c8868d16a2f71b043e586f51a8601ec8398d2f0672203c02f8d23046a075c128821d004a00bc16a82d9026e333258ac43d07b210f41a790b5162a45de81e90f4a2370b6456c50f5a18635ec20f8d7ca187109c2108d82a16b0a0c1468d1a962b0d3c21e81a900e202cc36087cb0e821bd458a90b52183451c68a50b5887a40f62c486029a2b349469c8d4b00f62dee128823703aa087a58ac05f087a14bc24687ed130b0dec1de434f887a471214cc0ed01130b648a940218042022414c8ffd1afe0d3c4c2897d1ade2c543facd950fea0a2c217807103b60d8c2bc8d150bd525f64c2807103520c844be4b698cf2181c3098b690bc22d824becffd1b2a35fc217828b01661af43ed86c10f961d0437a897d00b61b0c3d9872d0d7e1f7438187571b1a2dec1df8575045608bc0ea82d5049617841a94b7b851601f41ba801307e2092c1fa8b2d0ba2111a4becd95051635fc217805f0c6a18b4696859f03b615e4112881707860b5416c848d027a332a1a7c0210112365414c8ffd1afe10bc0388d4112fa0d3c6b781a916f5345611b8d5296f701f436d429981120a644c2c0d71b1925c62cf83d78af22d6a14cc021011236546c3842b053235bc1a78d410b660f5c3facd2d16f61d3a1ebc021011236541a78d4100e205541b18d53046e27bc85a8985136d0d8e02f90c306b50d3e038805f00f641cc696825106be0a3c0ea81df05aa345411a821d0df21e1436288ed01650a6601080891b2a10ac03881a9052202cc35f87dd0db21c0c14c91b71a8216cc19087f50496003c0b24299804202246ca842b00e206a414880b30d7e1f743818d2d053235042d9832103b6092a14cc0891a5a00846ca842b00e206a414880b30532) (ReplayFast.packedGroup 6 0x181c225875b0ec21f2c39887410d8e0f0c059816116d10fa621085df0042017c0ad852b0a6214bc24680a500e234dc6b886b513ca05840598c7b07d1279631683b90c6a167c5ae8d848bbf02944f285df19193f460aa819f131633d4640c2fd06bd21068db8d3c8bbf279402f802102b614ac38391b70a6214bc24680a500e2108469b8d710bbe35a469d835f051633ec16a82fd033e288c66245df814a056c010805f0a5e1234295853113ca34dc6b8842100e20dec1de873d0e821f6c3e587570d82112c22283f907b6177c0598161164d177e8db828b0bbe320442080df11c534de21085ff0c0618145b0c57516c127960ad80a5004201c48e28d71085e279469b89eb0e821f2c36080b3033e33f24f5c42f0772017c297848d13d60dd41bd8d8b22860f0a6c5c07d07e534de1478d2893d710bc02f852f091a34dc1e249e5814a056c8e28d71085e008402f852b0a6214bc246807113ca0fa44f585791b160a2c059819f19d927ae0ad802100be14bc246852b0a6202941dc91c51ae227941f4842f0c5a18d42cf807113d636126c5c3b9228615e403e83f31a3200cc1284d85885e44945b0c3c31fa2112a1f4c42f07721af436087db0f961d5c3a08445077a0f0c1fa837507d2450a4f2c0a50772056c8e28d71085e18b431a859f0042017c29585310a5e1234038837b077a1cf43a087db0f961d5c360844b088a0f6c4f289eb82c202cc147912693cb18145b285d7165d056e05280210c6a18b433c8439087a35c40ad8d6712e227946a586130e9e181c692859f046e279e4f389eb0bc227c24f2c05f014a008421c916b02b70294010843d1ae210e431a862d0cf2056c6b58b611a9e184c3a78d290b3e15e411b89e513ce17444f44b6180be02940ad8d6b12eb0d6c1b48d5c82b70294010843d1ae210d433c815b12ea184c6c2874f1ad2351c2d98607063a2d826c2c021087a19e44ba8613014a35c40ad828b086a10e420e807102aa18d4316859f192a16cc63d80b302c22cbc5b285d716c1325602f8d4d1a4e450c11b910a98f71b043e587410d7a1f6c3ab837b1aee0ef42bc848d1a36149430391e892eb0294010843512ea31ec6b490611ab531ee63d80a5004210f46b8815b0b662c9a63dc31d02b525d6052802102b610d402f8c7b12ea35a41ad83691ab525d6010843d0c5a10e431a859f014a35c402f85b316b615e44ba4c7b814a008421e8d7102b60a2c21a841d00e2017c0b080b30d821f2c3a086f5224e076c2bc8d77044a448c6b4415b804210f4052815b18f646dc3a78d3498f7008421e867902b6184c0528d71086a10e420e80bf02aa18d4316859f02c6093412989b702c22cbc5aec57916d2346a597d12516b926de35a8071209a353469382370c0e44fa35ac285051e346a0b1cd311a3208dc2bc911682b702940ad91b7192a34d20adc0a5004210f46b884350872107405f807100be18d4316859f02c61ad4359815b2392346414791c710c244720adc15b033e31ea359c67b0cf201fc1fc84170d651ad669d91431ad20934892835b056a2d72359cb31166617845974163814a008420e807100be05840ae86b302c6056c8e48d3506b60da4699415b814a008421e8d71086a1074640815b18fd1ace0528021087a35c421a841d1a76349c0adc28f02b5058e01c837b07f2021435a86b30f961f743a0875913450296010805f02c6032406a80cb01ae353c3808321191e01dc052897111c645244db4b7b85b227162d98acc936f25c419c85070c7218b46c19137209634a418582d9238a2b342d98d8e92e310e46be40a582c6032c06b8c8f00ee03546a787010642032402f86350c5a0ee405288e3238a363c2cf8d290af22c92471c05b018d0296010843501491c0664791c91a79029e6a191c9192502960b180d70196035405380a5019206a401080c3087a33946c18d4f191e0dec8e48d3d064216cc5b28701112a1f7439f8729077e15d42eb8b6121fe26dc15a806311c5225636c870313891c061dc86350c5a25c4694416380422dec144832102c60f5421a88951b0a1c048a488bd884a0f64823470180fa008421a83f307023ff46b980711a4a22f48e28d4b046e076c01f8700917b0f5445e4d85912a00840b1843516f610bc2108d8f07b235d603e843507e60e041ba8031004e4714144807100be34a46a78d7503b608dc01f80690d4a1f6c34486f1002a410c07682d5026e331a44ac02100be058c21a852b0a6214bc246807d07e60dd41f783f516f60a240d4807101661af436087db0f961d5c3a083bd088a4522383c07d07e60e0401383ef0cf2031c06f8fd882c72dec19081a9004201c402f8163083a14bc24690c3112a35ec88284a3198a3614076814b02521b443d987071b16485c6c484251b05362e662841d05120ce431c862d1a4e0c2c0ed82d904962b4456c85e7046e36248e28d4c912b00845bd816321860c8420f83dd00be1074297850700be35f425188952096052c6c5510386ce2c4a6c9c06b102f457c0e9416396f60a240d4802100e2017c05986bf0d821f743e586d90e061b3c0b18817138a35ec8828439198a14bc076848d094604a40a58d84902f058c5bd828900e206a405986c10f961b3c010805f0c4a14bc246881b07b234ac40b82991af64414662481b80be1894297848d1b02206c25180ed0252))) (q (ReplayFast.packedGroup 6 0x343c6bd8c970e8e0f82687c071035202cc36087cb0e821afc3ee86d90042017c687832102d62d24071801101da15e41de89451999343e03881a901661b043e5874122f6463c2bc91b3222a35dc11a8d108783008403883c11a1e442c6bc8d6f1a42359c0d58ffd1ad247144078d7101661af435f87db0fba1a9436c874b1ae6445a885c423083e26926bcc1a91a1e0f04010807100be471440780b30d861ecc3c188391af234b469786810a3e14dc6764d7980e206a40598ffd0d7e1f743a5802100e2442c6bc8321169e1fb485391269af33ff435f87dd0e960084038917b224a35e2885c6bf0fba1b6435e87db0eae1a940d4910a907318d43168d7f1b02167c3408c35169e30e441c85cf064230ec8918d38a26702cc35e87db0d4a01a400285eaa24701ec12682b7018d343e1e0802100e210746878d6f1ace06ac7fe843b1ad2203c6b880b30d7e1f7436c874b222e00440b5832b02cd445e85383e11a6a0fe48e48c869ae73ff46b4802100e219ec33c8375000e00441bc806902ce359411a81791a1a15c402b895b082e0ec2687c41d0782008403881a91ae6203c0598d0f222e448a893c6811b0d35e66c38d4107c247241fc8c90931b1afc3ee87030db206a4038904722f626346bc51239a5a34bc83dc68120f5445e7fe86bf0fba1d2c01091171af2448c892c6811775448e0d4841d017e008403891229af31afc3ee874b0db206a420e80bb017e0084038904722f60f8419083f507ee0fe40b48d79192605e4028809aa2471b6c6c390a71a81445e35f87dd0db21af43ed87570d4a06a420e910b804201c4003801100ce01a40b58167046a0c848bd867b0a8247fc0e18c2d184e17442254d0f804235fc6928d810d022d3c1908d392366343c11a89de9ae706a420e80bf00e210dc21d8d7b1a4a0a3405986bd0d7e1f6c3ee86b10db21c0c3a58c9707c2001c4c68d39239209346458253010d325e14680bb017e01c41fa83f707f235cc64591c900a234e464b809c8e8f06a40388007131a01a469c82352366343a1e0c02100e218d431683b908420f048e2880f0b3e1d1c6b78d211ae206ac2bc80b3186a30c435e86c10ba21f6c3e587570e82112c28785228e8f0f048e2880f084201c40d487470165023603e808ca187429c1fc904d9a32472463f4c9986422c7a5c0c68118691d1e21083b9238a1b043e587410a461afc3ee874b0db21af43ed87570d4a06a431686350b3e00843f6874700fa0fbc1f983f506ea111c89983be8e8f19ec2a08421077200840388747077e450c2bc83e71a5a33b42e791828fdb19ec2a080211b2a340c8bd853717011d1e0108071000e00441bd83bb00ce059c67d81c31849148e1dc83bd07860dd41bd8d8b228636221e0c4210772008403886350c5a0f046b78d210356148c6b8880f0b3e15e40598c3518621af436085d10fb61f2c3ab87410896143c1e145238842008403884371ad20dec2918c8d1aed148e39f87410fba1f2c3a586c107c202cc1fc8287190e472469a43c188420ee403881a90e8e203c21f80b30d7e1f7436c87ed091a148c061802100be0f02291c071035202cc36187b30f061afc3ee86d9017e00840aa852301561b6c8d98251093632dc0ea91cd19711fb636087cb0e821afc3ee86d90d7a1f6c3ab86a5035202fc210802100e20ef41e18375000e00441f8806702d6059c1fa8321088a45ec0e1857919d91d1e0d480c3017e1084038805f0e8e123464c80b305120a346968d190936094465c802f02711d1e21b81a9017e10840388d8501660a2414687ed1a320dec8e4824d077a31fc129874707f2462c4bc4d858d7e1b043ee87cb0db21d0405283bc993310dc21086bf0d821f743e586d90e8202941df8c8d8aea42ba1f4c0c3078304e40adc1a9017e01c401780e301e609440b5816706423262052c1a9004201c4008837b02d60c843f64021a3fa02941e0802100be056c295852f0cf631f46be40a5814a056c010805f0a5e14ac1e083e907b235c421291b7091a01c433d8c8d06be0b5417e8fd1144715142518d3919860a2c5114c8d814a056c1e083e907b235c42128b4119190fa61e0802100be056c295852f014a19ec1f48d71084a36146b68c7d13cd3f663ab844a93cf19e430986350c5a34946a5859f046e181c4f34d85901e32326b6c52b0a5e19ec31c862d06b60d7c2a28369094a0c1a646c3c10042017c0ad852f091a02940388b5d9ace44142518cc11ada03b40d3814b0bbf02cc875812887d30f040ad91c507d2180c2c49069050234921f4c0a502b647141e085d91ace0fa47fe841f1ad1176602f835b06be17fc301836105aa18142ba858920d2349411b85d887d30f04010805f02b614bc05280711a42359c6a38237220a128c6608d6d034e052c8c943c182b602942ef83e907820f643a78d6a93cb02cc35e86c10fb61f2c35287410e2f019c363c00707790f061f485df02b602940108071078235c421789eb0d6a1d043e586c10166058431683b90c6a167c33c8d290c2615e459743c182b6177c1f4802100be14bc24680a513ca017c2ff86030c0a15d46b58d291a9e1b1c1ad823707820d8438b49e59a520a046a747178e8e0abc39887168d8f0dd41bd8d8b1b050fa62ef802100be056c29585310a5e1234052807108420fa48db8d371ae21d3c69a8d470516) (q (ReplayFast.packedGroup 6 0x2d3c5a3850f167d25d621b83c103fa017c1af82fd06723f4436087cb0d9e25d467d8cc5028e03b44c6c49b025125d636087cb0e821afc3ee874b078207f402f835f05fa0d6c05d80bf00b60084038837b1aee0ef41f0857509360fd41fc85fb21e631dc15a809c92e318dc31683b9098619ec2a08cef197614dc24d8c04878325c41e081a911da10e46b343c192e207f48db83c1004225d435ccd351ace35c47fe86b91ad125d60fe91b7078205fc03880b312e200844c6907b12ea0c845a58b4f0b6617845a485911afe10d46bd49759a8210e469c4971878207f4010807100be25d40d481a711da35c466084351ad20dec88b874d0f961d044b8497583fa46dc1e0817f004201c405989750d7e1f743a58af91ade35c421a8d6906f6445a57cc1fd236e0f040bf807101661b0c3d9872d0d821f2c3a086bf0fba1c0c36c89750176016c0108af9064205ac008800f077e09142ba825321fd2be68db8d41086a27ae36187b30e5a1b043e587410d7a1f6c3ab91b722f6475c69d4975878207f4010807100be02cc36087cb0e8225d46b889eb12e325c46ab49eb8a0e0ee431686370986330424d89a398160f0c2f08c0c92eb008464c8fd503f925c602d82f3045208bc0178575027e12341e143c183fa46dc0108071087a10ec47683c11ace34e42bdc321051202cc35f87dd0db21c0c0b4816b001e15ea476c1a9035635ba1e0c07111da02cc1e089710512355a4b8c1fd236e0f0469948338cf614dc2a0883291db0f0421b843d03fa46dc35e80a50fb615d43ab85fb0c0a112c6b084371a66355c41dc0211b0a0c842878b4e878310dc21e81fd236e01c41e0883b016633d41448cee90770f040fe805b014a15d411782f319ea340465a849b1b090f060fe91b7004201c433d8541078202cc41985371ade0a246a04833968e30b46138243069234d21e0c1fd00b61af436087db0f961d5c36780a50aea17ec117860505aa0bcc8c18363a04a332a052c6c10f961d0435f87dd0db235dc1df80a51ad107f602f86390c5a07f41ad835f06d20c1c1b1841d078247143939099085e44da1e0c41d084235b4885436390760f040fe805f06b6008433d8d6d0a820d8c6768d2d0a6e30b46138831206e17fc61485d10e4d0d8e419833906c647146b843c1878220ee0fe805f12e90f0602f883b0782067c41991db19f10f0641d81fd07821c9c02f835b06d2347c02f835b06d20d8c8ed8d5886c725a433d854111da0d8a4b4c05f06b60da467948ed80e20a3c05986bd0fb61d5c0108537185a309c2e89182907707f402f835b06d220ec0cf8cf290770f040fe872700be0d6c1b48d1f00be07f41af82d506b60da41b08071051e15e405988390d7a08d43ed8cf31a161b8c65191b503990f0602f81fd06b60da41e08d5c907343a405943c183fa10f4419843b00be0d6c1b483c11ab120ce0d588ec878307f402f835b06d2347c21e81fd00be0d6c1b483c11ac11c161439042878307f421b805f06b60da403883c1050e32346ad837b1aee017c1ad8369004201c439f87dd0e960f841fc8d33239232121e0c05f06be0b5405986bd0d821f6c3e587570e821bd41e085dd877e004c11243c18b9a15d42fd920b0c0a460a0fec3c11ad60f04010805f0c7218b40fe841d0bba47144198d7d1ffa441418587051b1e455416c8afd0bce2be2419c42f1b1d177620e883321323654217842b0bba20e2419c41d238907f60d483c100e207f441991c5101e02cc36087cb0e821b3c6c789eb1a5607f41e08833035201c402f91c5101e02cc36087cb0e82363c4f5852f091a141c14c904a9067008431a862d017e10e421e843519ca25c46948d830b3e15e46188b49186a16cc19f85d1231e2ddc61986ef856a09320fec3c11a5206a403883c103fa471440780b300421bbc7fe8d8f10660c845a58d07169d20ce7fe83b9035201c46c6883315fe45e2419c05d0042017c340883b018e055433d80df0e0233f40cb817d12d11bbe407802100be18d4316859f10721bbc2bc883318622d2461a83210d0217446a0912318651bbe35f87dd0e061b640d4802100e235ca0fec1a90782008403880bf1346203c05986bd0fb61ac435286ef1b1a34a46c78681169e0c8469e87012366094412680391a26007401781d504a608d457d81fd010604240bc8117195935ce8bd832103b62d762bd8168934706a41e0802100e2017c21b843b1b0636346948d7d06f60a3405986bf0d821f743e586d90e82323488083c5198e1d1e24683e88783268c3a38d2107820084038805f1ae614bc29591c5091a14c44078d7116ba18d431683b90a4615e42cf873d186a30c43ed8d798ba23f626b9c02100e210e421e84351ace35c46b4857906f635dc88b873f1a231f743a547478e8e268e20e8421084a107c8e290468e8f0f0402f867b134614bc29591c5101e31f43a34d0f80f6031a3a3c05f0a5e12348e28071035202cc36087cb0e82148c35f87dd0e961c0c36c86bd0fb61d5c352852b0a6234946c0844507ea1d1c6bd8c9780fa0fba3a3c02100e21d1c1fc90a71916472469c49a383520f040108071087210f421a880f01661af435f86c10fb61f743e587570e961d0464b8d251a4e34bc1bd90c31345325e03881a901661afc3ee874b0e061b6435e87db0d4a18b421e86350872167c21a80c30042) (ReplayFast.packedGroup 6 0x8441d8d6906f61c1c1de4295886e10f40b191b703fa00840388d351a8234c4141883082c70ee40fe802102aa18d43168679052a184c2cf869502c606a40d58d710db6181c6a38d1b1aa61ad42bc8435186216cc64a46db987630dc2f08c328d6b346c68486db0af208d4889416383fa0a5434a807100be02cc0b186c10f961bd435a835f20720b548b691308d6b07f414a869502c608f403880b3077218b431a859f0cf2184c01086b5100221b46968d211a5e10d41908c7b22862cba400c3b90c5a18d42cf8d1b237235542bc8b488d6b08f40fe869500421ad44368d21100234ba436c07101661afc3ee86d90d7a1f6c352802102aa08dc89980690af2000c6b891d902d51ad66a388011aa91a5640786b52071058e33c81fd017e055414a8163049a09440ef827d04a600cc03880b30d7a1f6c35287570d2a21b44db910d1a5d21b61f883f5080e111c30390fc82c70ee431686350b3e19e430981631a851a5668d8d092212355214ac1fd00be10f414a80ad035623b46968d5306b60d7c11b836105aa0ac48738d40856302fc128824d03aa094c85d4295887a07f4038805f052a0d7c16a82b11a5a354c11b8281016645a447c42b183fa0ac411e86950d5323fc1438d1a8d2b0ac402f829506be0b541ad8361086e07f403880b30d821f2c3a086f50d2a0f9c7fa8d2687cf01c405986c10f961d0435f87dd0e961af43ed875700420dec6bb83e7077a15d424685fb10da1814120844b0a622be234acd4d06f60ef46a2849b21ae32f2158c05f052a0d6c1b08437017e07f4038869504a2093401781df04a623e44b882811a4e341401e823900d21a9435487db0f961cf43888d77056215d48334971818607f402f8d1b1a9a34241bd803d046a01a435287db0e7a0ef4246849b027232f247cc0bf00be0d6c1b08695049a094c21b80b30d821f2c3a086f50db621b482c8575046e35dc69346db80be0d7c16a80bf1a36342411a90f88d2b34c468c8281046e02cc89988f90d790a5621e80bf03fa008403882951a5a354c6b782370db635041f4c321135d0a5621b80bf03fa01c41f4829504a2077c41a8d211a8e34341408237007a1a5241ac1fd004201c485a883181661af40528d850fb615d43ab85fb0c0a112c383c50f17750fa621b80bb017e07f4038922501661af405287db0aea1d5c2fd86050896111c41d83f51a4235a46a383f907ee08dc89f8c872156359214ac43703fa0084038805f1a6234d414180b30d7e36143ee848d09361b641f48cba83fb017c0fe91b7052a10741b1883123d6426441a8d7108561c1a41ad0990042017c3f691db1af920c61b1841d084e10b4383cd8d1b061c1c2954363883a1084212841f2216411c29592170e0e35ea14ac1fd00be0d8c14a480186421a045a747f59b1e0f0621d8d7c852b0a540fe8b5f07811ae60598d110d7d15ee21e8d8c87830a540fe91b7004201c46b5857b1a790a560fe805f052a0d8e0d48fd0852b0f040fe91b700e2017c33d829506be0b5417e86b90fea0f6439383630a5e14ac2468a2286c701c46a08363051643ba3fac6b9052a07f402f835f05fa0b541ad906106720f048db80210cf6141c60285411ae2485c2ff8cf9206e14dc41846b9852a07f402f83c1004201c44e386b910021c9c3fa828b0a5602cc29886bd0fb62ed46bc8bba900341846428d608d730a544e383b903fa017c1af82fd05aa0d6c8308339078246dc010867b0c5a18dc2838c050a82130c6b88af90bfe40dc15a88350482200214ac3c103fa01c402f8295168202cc36087cb0d9e1ae41ec89711ade476c6b34971a36e008402f87ed0a5e14ac40d870710660c845a585b323b635ea419c48d1a7212d42518cbb1a7e03b40a581288fdb35fc6a08d951ffa0c844eb8d868d7301c41e081fd052a2d0405991b7004220cc3f686b890670f048e24295878207f48db802100e2017c419897102fe02cc35f87dd0e960a5469a8d711ade2ddc29587071ad10a5636087cb0e821afc3ee874b0db207f48db802100e2017c4be852f0a56123438383bd13d6004414a497d804201c46ca8d4112fa2ddc6c3497183fa46dc64289711add321602f8b878a5e14ac24685311a6d25c60108c991a8120ce1e081fd236e016c0108071106605fc05986bf0fba1d2c3f68d351ae22ddc6b4807d19111fb636187b30f06141c0fe91b700421fb43408b4f0a3e0c8429b8cee90670f040fe91b7004201c42ff860512e233d428388330d9125c60fe83c10c0615d42ff8605236e141c01080710cf615044b88c9919dd25c629b918310622e1a1e0c1fd236e017c1e0833906be41847e882d505fa25c44d18c050e4d0d8e1b18d00980b01c4699828b01661b043e586cf197e469c0a38cf2934710ec6ac4975a336074a4b8c3c103fa017c1af82fd05aa0d6c1b083391fa241848db802100e225d43938971134610d44e3828b01661af435f86c10fb61f743e586e30e961d043678aff091a14942988b7719f633140a381d296ef0dec8534aff877a00441bd812f1989271e0fe90611ac5268e3fa8d4092e30ee401080710c5a18dc283897109860a2c05986c10f961d044e389a292eb0f040fe9061087a358431b83c103fa017c1af82fd0c5a0ee421e84c30cf6150419c8fd1236e0084038897112ea02cc57c82431872309c2878c0a95f3)))) (q (q (ReplayFast.packedGroup 6 0x34c403d825106be34240ea82d5046a08720b1cffd1a9a00842d98bb481e307f433c80ab0c260294010807100be03c42fc8163236e05fc41a81a901661b043e586cf0532181c1f38b4d0fda0c84419852e853302ac0b191b702fe01c401080a503fa19e430980f1106a06a405986bf0fba1c0c36c86bd0fb61a940aa883082c717e407881fd0cf202ac30980a50042017c0b182990352069c29188ec853302ac40780f103fa19e430980a5004201c414c8d711a4220d43038813046e01ec2ba913f0bd6094c7e642998156203c03880b30d821f2c36786bd0fb61c3407881fd0cf2184c05280210532181c1f38c3b169a0cfc15782371a5634b214cc29900f602ac407807101661af43ed86a5014a03c48238d2f046e01a403880b30d7e1f743a586d9004200dc0038003000a00e41f081670442324c1fa817904a6028214cc0ab101e01c405986c10f961b3c35f87dd0e961c0c36c8021014a07f433c861301e2058c7fe85f900be0cec2978d2b1036463c25a848d053240ea2fcc0f103fa19e40558613014a00842fc91b702fe20d40d48800906b35c46b38d350c0e3ff441d480180e202cc35f87dd0e061b6435e87db0d4a46dc0fe86790156184c052802102aa200421c87ed20f620c66a191d9106120066c08d390c0e0c845a645f981e207f433c80ab0c2602940108163087223b401080a5015607f433c861301e2058c7fe880f017e01c42fc8d711a4235a43038237186e44fc2d98253049a34d22fcc021014a02ac0fe86790c26058c21c80bf0676094412681d504a6088469783e71a59088603880b30d821f2c37a8021046e4164110821c867707f433c80ab0c26029401081550fda0f9c8ec833a87cf181c3408c3a82c718d43168d810b3e204a078c1fd0cf202ac30980a5004201c46a38d4b1aaa20040d4829100f641cc0598d1b0d821f2c36780f107ce058c6a943e780be14bc25a848d094635420b1c021224903c60fe807b20e6346c11e829103520084038843904a234246a981d5046a1a042f58c390b9e30ea055c0a500be03c41af80ab07b20bb44d140ab83fa02ac0b185d9050240f4692416380be0d7c16a8071087a10ec6928d7f046e0a040d59175016645a469c40f1814a07f4010807102c603c48db83d900da10f421d88ed1ace34e405983210d7e1f7436c870302d6003c84940f1814a058c02f83e701e206a40d388ed1ace148e87b8cc081e302940b183e701e240f46b340f1814a058c2e681fd004201c414180b30d7e1f7436c852306422d2c5a7816b001e03c407785f916921534328857d0db71f143cf45f98b122c44692452383fa01c40528163050602cc36087cb0dea0f9c81e90c087cf07f40108071017e10f421d88ed1a4a359c146823701661af436087db0f961c3437a83e70aea17ec302913f055e094c118824d05aa410c69c43e79a4a441c68a416383fa02ae6a5843b207902960fe80210c6a18b433c83b9014a184c055874f2072167c40986db1a3615e45208c30815707f433c80a50c26058c010805f015646dc40083e7035223b46b8852f0a56181c409848d0a622d821f3c0a5015646dc0bf802103fa19e4309880102c601c405986bd0d7e1f6c3ee87570e960f9c6b88d350c0e2ddc41b844710fe35a21f3c0a5015646dc0bf807101661afc3ee87030db21af43ed87570d4a00840fe86790c2620040b1805f07ce0c8441843e79a86181c61d844b0d0214c42958d40815707f433c80a50c26058c1dc802100e218d4316880f0b3e02ac05981a91ae2204c6a340ab877218b431a859f101e19e4309805f0d7a1b043ed87cb0d4a1d0437a8523091a14bc1f38813015601642fc48138c0e1b6a2fcc48d00be34bc055823700d2001410e82d502790f9e1dc862d0c6a167c6a38d1b1aaa354c14ac6810af230d2052c1630042173405283390bfe180c2d28bbb1f7e2ee2052c16307b2017c0528b8711d902960b181fd00e20294912829506760c846908237228e44ca19dc021163d0a5603881fd244a02cc36087cb0e821afc3ee86d9047a008402f91b9102605ac071801101da0ef44a28cbc814b07f414a80a5216a0a0469040a5852a058c03880b306762e248a380a4867701c405986c10f961bd435f87dd0db21af43ed870d0d4a008468c8d35046e44cc0348575000600142fc816b043a181419d82ae852b07f46a38d3117122c5441a8d5282c707f4010867902c646dc14a874f0c2620041f381a911da35c469a84350c0e20ee6b485b3186d0f9e01081fd02c646dc14a874f0cf2184c400817f00e202cc35e86bf0d821f6c3ee87cb0d4a1b64381874107ce0c74418c02100e205ac5a68003001e01a414e8244900346e46aa8b4b169e1ad62e88b4c87cf19e43098d351a62350c3038c3b186e1a042f08d411aee10d469d429582c6017c21e829511da320486d4295886e10f40b191b7077207f4010805f0c5a18dc14a835b06be0d8416a82ed05fa130c35a83e704fe1c1c6058243167d0f9e0fe807101661b043e587410d9e2bfc3838d6107ce43c2383cd53093632f235ac3b91a8234ec65d837b11f6126c36a91cf07790a5621b843d02c602ec06180bf03fa00840388295244a02cc35e86bf014a1f6c3ee85750eae1b642fd90f30c0a112c22383f50d6a361c6b783f9064232440b4817901351ad636087cb0e82) (q (ReplayFast.packedGroup 6 0x302234bc02103fa0ee431686350b3e423c6ca8d411a5a332c65780730af2076c122c2d902861a5c5824089a11e035c010850b048a0f7c03980b30d7a1b043ed87cb0eae1d042228b430a1233340448d2e87bf350c2bc8d18848b0ee431686350b3e423c06b83df00e609121efcd431a3232ec34082d916090a7e010850b19d20a7c8db8cd5144a10d4673868106930c64596429f804233a414883b901ae107428586350c5a167c66985790692289421a8ce7053e2e021a4c021236647246688c79046a448214fc02119d2334c2bc83b90c5a18d42cf829101ae10740fe843f19ce1a0441e824581661af436087db0f961d5c3a08cf68157008402f867b23fa02ac66d8079212e05dc01180f5048a00848a88cdb00f2017c0bb80f5194a050c5c1841d086e10f421d8d691ade359c1bd88128157471405591fd0042017c3168637017e107421b843d087607f41ef829f19c615ec6c18c4b02ee01d466384c301c6126c6068b3f069220521efc021087a07f421d841d018602fc8fe805f04be337c0398289189605dc0598cc301c603d43608ca90f96050c367812707be0b64692429f804210f40fe843b086e107405f80ab23fa017c3168637053e08846708d8700e60a246258177198a130c071849b181a2cfc40ac34722a50a7e14f91b7004210f40fe841d018602fc8fe805f102a312c0bb802f01c603d411585751aee02943a182890f66350465d8c9f0da2126c8d64815853e46dc010843d03fa10748fe8cd50512205214fc021087a07f421b841d017e47f402f881b1a4e08846708d87051a01cc14f481b804210f40fe841d017e017c40d8177005e0944418828910670a3468c4831a3fa205240dc021087a07f420e91fd19a60a3440acc8d014902ae8fe802100be19ec0558cdb00f2425c0bb802301ea0914010915119b601e402f817701ea32940a18b830a16107421b843d087635a46b788151acd0f0603c909702ee008c07a82459062031a055d1fd238a008421e81fd087610dc20e80c3017e0914144807300be02cc36087cb0d9e0f041ef80ab19c615ec6258177198e038c07a86b5893646b465643df8042017c66f8c4b02ee330c01780e301ea32a40a19049024d02ae010805f015633846c38c4b02ee331407180f5093646b465543c1848a01cc1448021087a07f420e80b30d7e1f74346843b086e02fc1ef83630782360a1efc0730042142c02f8cdf1a4a35ec0bb81db07be038c07a8015007632a21b1c021087a07f421b841d017e017c0558ce11b0e349c14fcc4b02ee331407182d9053d0916010805f0cf61ad412291b71a7a33541b18079212e05dc07a881b11c620c606f819a9037008466a8c4b197601e402f817701ea327c0a1803b0a1610dc21e843b0442350412f881587be204e24d880180ce1fb61de8701a15a1a92378c02100be336c69a807921f509168e286b5004202fc21b843d0876091412f822103fa0a341e046b58196035c38043c180ea107401080b30d821f2c3a080ab19c615ec6468c4b2202331a12fc02100be337c87d8d38848b008402f8cd321f63462110c02100be338487d8d3a8157008428583db015507f60d681b11996312c67340ab80ea029405985750d7a17ec3ed860520bd029603a911d1aed008605280d501ae353c01080a501a625a2031cd211ae218d4316859f1ace15e46184021814a035c06580d50042353c6b58701064226bc052802100c6223a052c3c103fa0294055824504421074057802100e2353c1ec8d29046e097c4d7824113b508861108d4e848b09141e045f986ce2c32122c24501561074052802100be18e43168d6b07b20c8469485f91afa3ff46c18429209644dc16c830b158d17e6055841d07b20294213842d1b0635d46c6421184620842122c245078302ac05291711b1d0a6685e8d54848b02ac0b18d3523ba45e41ea8429162a35020b1c41d171245da055c1fd00420a6405583c10e4e1d3c34a824502c618d431689af13be276c2f082410b6617444ec8a3f0a473ff42cf42b1846e0ac21e0c0ab0532029402f835f048a09fc29182d500e234a417e83d9198e0f042bd80ed034e0a7a291c299048a09fc02f80ab06be0b541ad8361014a01c411b90430df21bc43c287db0d8a1c3405982af035618142bd85fe848b02ac14c80a50443017c1af82d506b60d8469e807b20e641c41288d2904a6075411b8281217502ae0528d6b0156088405281fd00420c845a78b4b0cf2184c35a8d8e815702ac8db80a51a790886052822100e20a640fe80ab236e01b405986bf0fba1c0c36c88411ad602940108071064220540b58169001e039c0bc824504a6096412a8cad191e344c1ec8053017602621f4d15b1a5d0cee1278253227d08860d48d6a8157088414c80a5004234a40558d6a84430a640528d291a7a35ac146807b04a209340d481d504a6088214cc0a503fa353a052c1fd0042017c31c862d014a10740588421084a107c8859047117a1764523833b1ffa44146b48d2705322c5219dc4250842107c82380211a4a359c6bd823717120fa48f0429986163314078c32105b22b1a055c23707d102960fe80210cf202ac30980f10e9e40e4052860713ba058e11b9130814b02940fe80ab01e21d3c81c89e70d2a01c40aa805f1a36058c05981ab212244146a9416380be1b043e586f502c6) (ReplayFast.packedGroup 6 0x5dc07a8c4b211e0ee458782d70e5634ea16bd08f00ea02cc35e87db0dc61a94010850b18960fa403c805f02ee03d484b817905ae16cc47a8d0306ce07321f4c3e9199908866a68d310b6635520abc0810156203c110815682bf094440d4157877218b431a859f161e008433c8ce904be335c6708cd30af2055c3098ce3165e181c1a58c4c82af01d40108cd701aa057a055c0ab07b2055c055808100be20ec03c8c4b02ee468c07a87f48e6b330c39a8ca88feb42d4301858920d234941e08cc30fea32a241dc021207a337a0abc0ab07b2055c110cc4b0c7218b41858220906f349c6628cab0feb08dc39ac2d902862b621e0c1ad034632d2110c05f0fe9055e055802119c20f64040802119ae334c11b837b0042142c671815707b62722055c0810042017c05f80c3083a10f421d91fd03fa02ac6258177005e038c07a825100da08846a58d7b198632a403a814301661af436087db0f961a943679145024e41246924221810202fc02f80ab02ee00bc061822106c7162c115406da44a01b469842d7a3fa327c65d803b2341088605f805f010202ac0bb802f04a203d40718c4b004210f40fe91fd083a42d4110807301661af43ed86a505ae47f46948cc7195a353c0a1914485af020485a8021087a07f48fe80bf00be02ac0bb802f04a2312c07180f5044201cc31c862d06160d8c1b882108157008421e81fd23fa10ec20e8cd719c2338c6738cdf050601d405280b30aea1af42fd87db0c0a1d5c8c18cce81030084285805f0156020466d91511ae201e40bb8b83006203d4652814305ae01cc14585b31ad20fcc20e843523fa35bc0d7905285af1bc4040c0ab00be19ec33c808105ae46dc14f825f00fa0fbc1f9911f11c50b5e040802100be0b5c1e0807d1ffa0fcc66f803102ed0f0616b80ab101e020402f829f07811b466668d431a5e36040d682d903b6205436887b30dee08942ba83cc887f01e402f817701ea038c62580210a1601d421585b31a32327c65d814305b2049c36887b30d8602cc0698cee87830084285805f19be33a46698ce104be017403a842b2366472489191db19a231e40fe8ce703ae08d406586810bd60b6e2e789f085af02ac40780810042017c1e0852f091a10fc1ea807d07de0fcc1fa803300620dd41c0903319ba33a4669913b007e10bc1e2873d0e7e1d143ed87dd0f0a1cd434686f907360e6412880210a16152c85f8cd503b6441c8b68015046a0b6c16b8455226910fe040805f078214bc24680ab101e18e4316843f18960c2c3fad195110e22d41a3888a887f0ee4587802119d2334c670825f0af20dec8d983c519a21d140eb82350f0a1be410f43c18c5a02ac31a83b90b3e203c040802100be07f41e083d500fa0fcc0188375206633a4673913b085e1a041df883d0e821f2c360920e8783020402f83c1053e10fa1e0c0ab004207f4407808100be0a7c06b83b9161e00846748cd319c215e4052429f8cf60f0212fc02121c1020605580210a16020414f81fd04be46dc84788370fea34f42d9916e906f030c8db843f189602fc02f8177005e038c14f841d04520b548fe8d8d198e34f424d807322a5189665d908719dd10fe0108ce284bf0084040829f03fa02fc055805f101e097c6718c4b02ee00bc07180f504a245248fe881a853f02fc010850b00be339421a8ce31b0605dc2d9802f15ad097e31680ab0c6a0ee42cf8081004218dc6c78ce31a5236342bc8c4b0d02331c261849b183d020620e80c3017e02ac010805f01ae020412f81fd0c4a46dc847829f189605dc01780e301ea08ac21f83d51ffa45e46618ca900e6050c41ac0b3106308a436082d5134d10fe2c8843e8c4b0084040825f03fa02ac407883084bf02fc010850b00be18948ed843504be16cc6bd483181ae107405f805f053e312c0bb802f01c603d4128881b07aa3ff48bc8d25198632a403982d90286439240dc41d0042142c110807301661b043e586cf102a16cc6938cc50d2e32aa40acccd19621a5c6974221883a02fc1108d19197601d416c80b321d6459214fc0d7083a02fc010850b19be33a47fe8a2519c246cc8e4824d00ea334463c8253016600f41fc9129010d020606180bf01560084285805f053e312c0bb802f01ea09448478089045615d404084351026035c20e80bf014a0884395ccc519560916039803b0286414a040c0ab053e312c04480c3017e017c0bb802f045608a416a857504a2423c06b841d004207f4122808100e602cc35e86c10fb61f2c3528741077e001c8ca8066848b0ee421f802103fa02fc02f829f02ee00bc128908f01ea038c62580d7083a091403980b30d7a1b043ed87cb0eae1d043678cf71996458c6574245817e017c14f8177005e094484780d7083a00840fe80a51896038c3958d40811302fc02f8177005e094407a80e31896008428586390c5a0c2c0448435048a204e0d68ccd198a0fa62d98cba848b423c06b841d0042142c12283df00e602cc36087cb0d9e0fa42bc8ccd19621a5e16c9162848b0ee431686350b3e035c20e80bf014a36246938221198a32ac0ed80730489022662586390c5a0c2c1dc86350b3e02fc02f8177005e094484780f501c600c406b841d0042142c31b81fd087e130c1f883f50d2e0224040807301661af43ed8757088e111429b88130b9e340a409cc350a1e))) (q (ReplayFast.packedGroup 6 0x9140abc0ab00fa017c044815702ee00c41f9841d086e1a541114157815602247fe8081004218d43168cd319be335c11b828102ae1c9c2cf842f0af242143fc9174815747f404080ab00be0d7c17e82ed06b646dc1e0837307ce01e402f817701c6425c0bc8081147a0d7c16a835b06c20084285867b053e4654312819b0516090c11f8727111e219c21e8097056a15044468897130e22421f3c08100be0d6c010850b04be335413f8243047e335c1f385ff206e0ad43ff43e799c6333c659867b0c5a18dc21e843b19ce130c2a0922319bd0f0604080ab00be0d7c176835b07820dcc1ecc07900be05dc071802f212e05e4040835f05fa0b541ad8361236e016c14f91950c4a02ec20e8073213a02cc4188cb487830204055805f048b0d7c176802119b102ae04086390c5a02ac1228c4b23460cee8c88ff706d20c1a122c0d30042333a055c08100be18e431680ab06b60d7c1b082d5048a01e4625909702ee0c1c0bc802f01c60da412886a90c490916040805f06b600846698281218a335a055c05f015601e40bb802f04a2091404480810042142c19d8727044210bc21591550bc6174c2f39179046e26f41208a3e8677091420e80ab00f2017c0bb80e3212e05e40408c4b0112180c1ad835f06c20b5431285d9084e411466242458156088e03c805f02ee038c017909702f2312c040835b06be09441b082d5232a189403980b30d7a1b043ed87cb0dc61b3c0e68127196902ae044802119ae338466980ab083e338a055c2370042338403a808100be02cc8ba86c119aa1f2c37a913d06bd0226040802100be18e4316835b06be0da487183068103008402f80810112336c6a3915100f2312c0bb91a3005e00c407180f5015635a47fe83f307e2359c20e8437086a0fd4378825102fe35c46b78073035e17a405940ab804202248a88cdb00f2017c0bb80f5194a050c0718023005e02048d1850b00ea02ac69091b71a6a01b42d98d71044620d40d787a91add088e20e8427242e359a055c0210112454405581a119e902ae04080891a8e00848a88cdb00f2017c0bb80f5194a050c8d191450d4a1f6c36586bd050201d407180b302521074214848d0a5e35ba044c0810042017c055807d1ffa022402d91b700da057c11180a3015e07f421a852f1b160fbc1e0848d06ea0fd46258cd719be33a41de8ce30e7a3f3c21f42239ffa01f41ea802100be18b433c86370446411c5238cdf22f20354625817700e600c41f983f1083a10d41fa80b31afa184c4d284c30d7a181c1f386810fb630843ab85090891088e7fe807d00be18b431b833b0446425c0bb91a30062038c07a83f307e2107421a83f509860f6412285e9016601cc65d882f1a8117a635e86c10fb61f2c3ab86cf087e331c35a8d8c887f181c22342459a8633341228cb087b305e4010850b1aa632f43838ca11a62355434086df0076050c0398241235628bc04b8c828447008402f8cd7196642fc67480d5085e02cc35e86c10d8a1f6c3e587850eae1d043da82231b160dd41de848d093614bc673433b8042017c6258cd7217e33a406a842f01661af436086c50fb61f2c3c287570e821ed41118d8b00620dd45214223804233a42178cd701aa19e421a8ce30c26339c2f483e682bf10dc1ec408981563ff4040802100be022405180af03fa10d42978d8b078212341ba83811896337466b8cdf19a600fc11b87ed00d1022604090b501563ff403e83d50042017c0448a4719be349406a8c4b02ee08dc07a87348113020405590b502ae3ff403e805f0c7218b431b815f189605dc185803107e6022421a8cc71a52363c6c684c305b21a0424d8af282bf42d40ab83d5004233a466b8cd3227610bc06a82372266444c005821e82af3ff4010805f086e2e246c58031070240cc66e8cd719be334c85f803f01aa08dc03486a50fb61af4059842119c502ae010850b0156057c8db825f1896204c055815f236e097c03c805f02ee03d4071802f0102468c625908f02ae088c6628cab1a76050c039833b0166107445e8d828677016c41842238156057c8db825f00f2017c0bb80f501c600c401780812346312c847815700ea088c11880b28447008428591b707d2016c36087cb0d9e088c2d9904922c9088e36087cb0d9e016c6588d81028604a42468591079d057e0ab80ab0102203c19d8c4b078202040558157101e0cec03c805f02ee03d48d18c4b02be20dc523415f8156203c0408157067601e462591a300be05dc01780e301ea057c31c862d061610fc111823188562b4a111d02b04a601d403c805f02ee03d4071909702f2468c62580b30d7a1b043ed87cb0d621a9436788150d2e088c9088cb9193a020c0a18c7f00ca09a4522422380ea02cc36087cb0dea1af43ed870d0d62094c010850b046e0aac82c85cf046217ac11183db000a075c16c8087196e09a463b4697997a328434b8d1a887f01e402f817701ea038c0188023189610fc368433b8042017c674825f19ae338466f8cd300ea10ac19d81ad03fa4414659433b846e035403d80210a1602cc35e86c10fb61f2c352870d0dea1cac65982d9107208742e781d506751cae11b80d500f60084395802f049e094c155860719c51cae02f805d026e0b5416bc21d000a01a20abc0ab010200842858157236e097c62591a30442204c12f807900be) (q (ReplayFast.packedGroup 6 0x22545848d530fba0c2c379910522da352a053c00f014e01ec126825103be094c85a81a900e200840b18c5f0042316c62b8159a19e45841b39058814f029c00786390c5a0dc40ac81bb06160224190802118b6317c62b8c5306ce0b6455f40a78042029c63441c98042317a0adc6c301650566007837101e3008462e8c5f18ae288419085f8814f003c85a81a900e2008462d8c6b18ba317c06e841f01661b0c3d9872d064206a4010867b18ae03c41b3843d0a5614bc8a7854505b21294629400f810e0084631802118d2003c407867b0c7218b4053830b02b246cc8e4819700e2008462d8c5318e2315c62c8c4f05b210ac021817d019a248c89583db1241056631c862d014e0c2c0e4800f93a6003a055c0a30165029e00781bb014e46cc8e480710042316c6278c6f18d6315c0518c59051a10a41fc823e814f003c0dd80a7077202ac0ab867b0a8234f467781591a8214dc57a8c2d068e2d1a0abc32101e319ec2a08021144231bc6358c570a6e2d1a055c00f037619ec2a08135004228846378c5d06422be2053c0810c5a003c06291c50c6a167c05e8639014e349c6c4914301560c2c66282d915962c045828321067e174469d8ad50dde2c0a055cd830cf606ec67d85411b0e14dc3408c42814f003c06291c5101e18b431a859f161e01c40ce863901560c2c053807f2392056c078820d02ae4132106c2d9041a0c8465d40f181e207f619089c48393008462e83210391056e6978ccd23b20b6456040a78c5a18d42cf8b0f0cf619e420b8197014e056c6948c7f19da0fe4359817d123a0d1c4a8415b8cf219ec20b822303fa056a053cd2f199a363c64980a705b20fe41908ac28157003c06291c5037602aa053c0711b1e029c6918d0307f2034411fc0432255003e007808780423152007c00f01030084631400f80e20204007807b049a094c8e491b303520084634802118e210ac04342238cf219ec20b82d9198e31dc66183f90d6615e41a38be682b7056c57b41fd8af235f464583f915de1784578415b96020f6c57640ab8c5a18d42cf802118b631c46338a21052a31ba040c02118aa003c055843b0042020463140ab80f6094401291230bfd02060388081001e01ec1268253239246cc87a802118d2021e0108c5b18d63164627828d00860fe40688063a382021a007c6350c5a003c040815b0352069c4768d691a4234d46b88cc1220a16cc2cf8d6700c615e40b08b5a8103020466d834f03f902061a788ec801f008400780ab02b6022411f8c630c7218b418580810642088c6938cc51b12076c07682d915a22b3434085e11b0e089421c852f0df212343c286d3025d088e19086390c5a088a11fc02118c618b405586350b3e02240ad8639001e0c2c190823f1a4e33146c4914305b22b2a11fc0890156056c19086390c5a003c111c30b0391083616c8cc3199a0fa41eb41579a52055c67641c98042316c6298b7b18e103c631a862d1a72167c1ef831b159502ae0108c55001e02241a786390c5a0c2c0108c5b18a6318c51080f0801f022400780ab02b74334106415781b6428c44a40ab804218d43168c5b18c631a463883210b662d2c51091050b3e0f5c633405f804231a2007c02118aa47140448081217e107421e843b00be02ac0ab800f1a02036c2bd41579b06036c67d400f864219ec2a084ef001e2d3c5a387dd0a1e1cfc44781c9130a33e2055cd6b01b633d2007c7030db213bc190800f16b9028e0108c5701b631aa044c02118b902060408289050e3482040c8331a69017e21e841d217e02cc35f86c10d861f743e587b30db21bd4396805f010202ec8e5400f801e076c0b58d2709de34b2040c43d0042020416a8c550042318c02c8021026e28840ad408186c202248a7808119a50226690808183b63234112405f8d861ecc3c186bf0fba1b6420e8d351a76335469e8d4119de13bc29b87470a39008602f8081015600841ad835f06c20b5417e80890146262c1118435053d028e0448021047e0202044c0810042017c1af82ed06b60dcc04480810042017c1af82fd05aa0d6c1b091b7053e0914111843d0e4d0226040802100be0d7c17e91b7015643743d4825e8043020402f815700fa00840bb803107e610d41ad835f06c20b54111402182ae01f404480ab014602b4040802100be334c66b824319aa0d6c1af825106c20b5401982b107e5090e044802119ae334c11b81571ffa337c1ea80ab015e028c056808104861c9c89d9113220d090e05580a3015a020402f843706b60d7c2ff836105aa1814474415780be055c03c8177005e09440ab8c4b0102090c39382458156008428588610b66218a121c081147a017c84b80890156028c056867b06b60d7c1b082d510c2066c82d8223087a14ac29785ff0bb214c424686051a6e23a4694422380f2017c0bb80e3212e05e462580ab0446421c0d78d00844732d40d28cca82af022405580a3015a0204010805f19a6335c11b815700f641c4128825306b60d7c0ea905082af08dc0108ce10156028c056808100be097c66a835b06be0d8416a88e920ba181437c85ff0bf61e1421d85750e8a338c6bb8cde8157020405591fd02ae088c11fc15f0e9d088e04080ab23fa055c02f835f05fa0b541ad8361236e01f4111909702ee0f6414f817901c610dc312828b0e4d088e02f808123fa) (ReplayFast.packedGroup 6 0x1cb60d090d482c70a240b1472b80e64692391c0d708891c1e21191828e070a4c5b446ff8506483237cc07516ed044607381108deb017481646f380a63fe2378c1a123391bbe21083be8dd301bc4bc46df850e44ba36ec02114411b6602982028daf1d3c8be424780e6091a0b3c07102cd05ae038816a810701bc04143e380ea0f8a0b4c07102d10f8603a83e087cb01d41f2408580de0212125c0730495092603982488da31f4c3e346cf8fa61e82365c7d30edd1b163e987228d871f4c3ca46c18fbe1d5200ac7cb00291afe3e587748d7b1f6c41144898fb6122235ac7db0f5d1ace3ed87488d531ccc37f46978f1e1e32348c78f0efd1a363c787708d131e3c3b446778f821eb2312c7c10f4518863e087968a171f8c28545f98fc61e9a2f4c7e30f39179e39887b68bc71cc43b045d98e621cea2eac7850f69174e3d987828af71ecc3bb45738f661ba2245c7dd091514763ee87368a2b1f24310450b8f86188200ac6910029122e346801489131a2400a423f81a608fa243c0ed211905960cf8164890b197c814448380a63ffa050c0770141027603b809c8453016c11443ed80fa0fb21f8c07d07e108b602d822c8457016c115422f80b608ba127c07b049d0fce3238484879b01741e6413780b204da09ec059027904fe02c813e813701dc04d409980ee026204fc077013d04ee02c813a8273016409c43ef8c8a15ca1f4c64709150f9e323848687bf191c24143dd8c8e12221ecc6430ced05c603c817082df01e40b7417580f205d21e7c05d079d0f4602e83d0879701741e5404787aa011a128c07b04a10f5e010914c87a70e1c7f343c180b63eea1b2c02118dd0d8e0108c6c869f0084635433b8042319a18dc02118c90ac60108c5a853f008462c42998042314a12fc02118a109360108c4e848b054c0e7423fa14a0192111c0592111059603880e702f60592110c5391b2508462e48276841b0a0c06c83670551058e03981a90642058c0b241bf8b9210420bfc571076105de28b851519fe0d4a0b9c04d022d05b602e83d282c7092c8cc86dc81571e143974047801e18e4316804718960cea023c00f008e461c0fe406d8e621d42023c1fd05aa003c03a836923ca0d6c4c581bd008e058c16a806d001e0da41ad81bd017247944c580750042316c6378c5d08520a1c0ed82bb04a6091c055870280db011c007836906b606f48f2898b00ea01b40b1d1b3239241c4129802118aa315c5108c59189e03b4021817d019a020c0b386b101671f6c36b406d801e0da41ad91e5131602f40108c5b18ba0a1c2d9816318e1011e007836906b606f406291e5131632e46598cb50baa332c0df842900da011c5bc8325169501b600791e506d20d6c0de8cb3037e32d433d91c9032e31dc0be8935064a24aa023c07519760fa41438603198e15d406d90650449003e0fe802118c60084634804702da46dc0368371001e01d4625802118be433c6298c57035a0d9c0b98c5101ca05040bb81b718de10a405986bd0d821f6c3e586e30d9e074c093812905aa142410841778042312c6298075212e05e40e686e70dd21f2c3d986cf0d8604a4059848d083a10a42978c6e82e7008462e8c5f0cf22c1c627827904b20c64505416d801e312c31c862d0616011c1b8830e808f02040078155008e05b40bf91b7004231a462e80f10b6631c2023c17f001e008463480f118e200848db8c5d0b6610ac1448c57034601d463580a301661afc3ee87030e96011c0b98253048e004c0ec83e318b20fe45498c4e808f1b0c3d9872d0d7e1f7434682890042315c0d1807505aa01e41b083510d0231bc0db91db02ee460463380e301ea31641bd8c5103b2011c00a41fd804231820bfc081001e312c31c862d061605fa0e3c1f91f8d05fe0aa816d189601e40108c5b18d2315c629828d00ea068c16c816318e210ac2d98c5d205646cc8e4825104a63164627802f019a010c031903307b606dc57e868118dd058e03a802118d6028c20f80b30d821f2c37a8c8d044a07540ed825118b9003e007808682af016c1b140f18b1642ba053d1b70111003e040802118d2003c0538371236e008462f80f10f520832053c08100be029c00791b7217e06a48db817f004231c462e842b112a02ae3ee86bf0155029e1a7802118c6003c8db802102ae3172007c0870102017c0b180bd001e0dc405386390c5a071c0dd830b03fa09341118269044233b46788cb519d60b64119899d04bd088612986390c5a0c2c10890b5035201c4110836701b2431c1ee823f21be174418d8b16847f34bc68b823320b1088631c862d0616346c8bf836504bd07f631c862d06160dc485a8221047e33b46778d03196a0b640fe423f842206a4038836701b2431c1ee83e901661b0c3d9872d047e16cc68c82d904bd08fe0d48d2f1a860b648a74221844246e46af41c7801e0dc4053823f19e20a646aa81c71aa5058e0108c69001e029c0b181c9048a0a560108c5684bf0c6c55f4245848606a4038836700f6008412682532191090e0108c70847f003c1b880a7004231c462b8a2118de0d9c3408b7c844701ec33c90b10499071e85a81a900e213bc3408b7d11a2072c0e3851f016645cc3c14163801e0dc40538163041b00846388c5d18ae16cc190910282c742d431c862d0442346c69891b91aaa2d9458986810686)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x31b611982351c0931ae7668ded028e3c0a634c23702a23a2a633cdc9028a36c2632ced3028e3c3a631c5491256196483a412f844a41fc09747eb88fa19fa3a0c7410fd51e1e3c3900c98c3098c15d4c5f846e08d479947878ed61e1a3b0c5c10ec1248e08689228e2f1aac3a1871698bb0a042f54c5ba226087a62cc63b0c7e07ba62bc10101ee065262ac1b3095204e2629c1d718a30a3c10f4c4f823a045c626c50107bd30e6222812382461d6a618c41f07ee0f841cc874d8e721d32616c43b079930862c88ad6981702ec3014c05880e2f9e1c083ec970f409c114416b89de05aa5c1c1a701da04ba5c0c1af22ad2c4e1c786408e170a1c11246df80aa0ec2153c18d02410a860d6812e853701d42d981db053617ac10f86df0df60a842f385ee85370a6c123870b225a179c85082a70bdd0a6e14e829b162617ba5bec3ab00a60fba547c641086e255e1c783ec909b2a3c5be884d021a255a5bec109021e22e2547c87b121a042c5474b7b80b204e401480c696f3016c115802b018d2dde22d86670c812da630e82d28d23152c2af461989fa150230ac6190c42158430a861d0cda407c16946198e361f5416986190cd9185e28686910c36185c5b2c5b720da1a0a5b0c5fb0e4d1a46286869109e52d7e33e8197032a013404e4b5d8ba222562a588950b6d13ce28684f296b7152c3c885f90b6d2d3e2e4809704f12d3602880a096973d347af85b31ecd1b0e36187bc8fbf1f7c034446d820e11b25a4cb491c960fdc7234b4987f20fec76e4b479f7a1a125a1c5bf0cfd2d062818416965f01dc03d827904ea171c57d4b178c421c6a57ec07700f60ad457e4b1589f213744334b138baa455a588ce7d02fa38b2587c07d00ee105a586c1f71613152c2b047f18e7a1fc2582c5c70411200e1ed85b68fe7135480a47f190061fc43f948038656200a581c65b20252c0622784cb08d91cf603b8029003201e439e819295ff19f40cb45818b02190257ec5c304f12bee00c802b04111a6e34d87e68fb30b8435087d88fe30c9c3f846e98072019c8d486e895f3197c1ec4af7830a05ec7284803866a200a57ad11d07792bce0f2822a95e341e40934aef80a202720f6c1eb03da1902576c07304fe455a56bc1dd04550e0e1c1845b075d2b562bc83c295a703b42ef4ad180ea10a435e4ac7851a06c488c4abf809a290a549c5330a41291e52385330a723c7a523cfa90a6e3c72522ca451f6a14dc7904a458a6614e47914a4381be099404e4a418ca21a123f0c7e10f9928fe7e2866c944b0fe41fb8e389447182c510c69d0fa90b96720814b1c4d0b7616e861905c9282e01c83f9010927c627783e093d7179c38549e780a604724efc5b30be1276607280ed1c51275e080903293a70dfc028840f013a171c1da49c980ae271e2b88208938b015c01a49b78aaa26be3328640934f0acc2e4808f04f126961f785c50b8e02824d1c27f03b20954123499d8c0e0aba4c3c1b301f604fa4bec4a312f310e41e848978866225a3bec1a121de04b21abc1b506ad1a4634887eb0efa19dc2e885b70c2a1a0a4b8c27112d3037c04e4951868e408a4a2c503012e066a49aca6306662852495c5490ac1248e22784c708d923ee22788fa9243152489a491d8d2e1faa47dc4c70d0e11b447cc7670fcd23d627c867e91db13e41ef412181ea05ba08dc1210036046a474c5d10d0922f6316867e912f0e1c1e648958abe0ede36187aa875b0eb400f83b691230144203888f87020eba446c7650f26157c30d846a910f191433f487f8cce130a436c45b07cd219e22d83f290c70e941f748618a3a1d62420c7cf0cdd20f608a83dc9077154c2a8803490330ad41b84807900e0c9c40c4839856a184a41bc1df049d0ffe03a806f08860ffa41ac01b040520ce1bf83ca8db71b6c2bf483180a2026a1a9c32106a520be02982088e030efc3808068869b0a0c1b3915701560d32411c03f077e1c04033481b836603ec0b748158b921062409c0bb0bfd203e0d981368fff06b416c81268b2f165c211842d1f55165e7d984211f59164e01880f701f205b42c985970c811fe62ac86408feb13fc323867e8fdb140433f438b87160e2432047e380e60a2485447dfa0ee087a3eec45b07bd1da606f87688fb7075c57d907704391f4e21186bc8f9700e41fe80670f9346a4042476992b609b4027809d0a061da23e3c1bb026d1f0e1b483568edf0a1c0ed80732232459c3b747c18c1e0afa3dbc28b22311ed60de8fde8f670ddc1de47af891a04e23d6c57507991ea621e86008f4f203422247a3a2be073a3d0c5690c81020e01c80cb01051e7630285aa8f2f0ff4042479589fe0fca3c7c3b1006608223c6c539039d1e167f482088f0700cc1d846c78d7a268435291cf0d8e01a23bfc6430cfd14d629a8491039e466c09447778d7a427a3bac02504051dc616a91528edf087416a83568ed319fc2e2820484e709cc33f476189fe19fa3aac43b0a511a361bb83be8a2b1a3428a423f833e05ec01d823e8ea30dfc1d9408381064624123474b870a0e0c3204749809e09cc207809c8e8f06ac35e448780ca41e424347418d2e14ea39ec11d0a02065a39dc147090d1cde33a85ae8613199c1814301860218cc184473580b620d2031c06f00c51cce066912a8e6301747f740a5884e0292397c28111d1) (ReplayFast.packedGroup 6 0x278262ec0d918b9364e02b805307b9332e2df8cca907316fc64b83f1086e20e46654d8f8b8620e251fca3f0d2136362f086510d0532661628c98945f0e544464a0983ee3f1a439ca09145e04944394885821622124c7c1f9131d362628786828bd317a43e64d878cca0c1a6c2c10d10952436196890c865f0cbc4fb4d838b9a184a589c38d1625332e019801f199536062a685e10b6d332e1c78381199535fe1d783ee9afb013c04d4d7b852609da6bcc395200935d66768d73866a470a539c32b120d245653989149adf03141ae4c078a1e301a585cb0b1a5120f627f83a710792c2e1968327161535b61938b269ad7031409b4d69805e09426b3c4d31789359616282d29ac7118401a469f821a1a7a6b0c5030efd357e32a83430d093576327866c9ab700c400f811c9ab30e3c6c54d578cbe12e22dec54d0ca216f26aac6890f311f463e887e69783134c5e04a73866a0cb449c4915922a0cc45394d178c96345c3d54d538f9e19c26a8d06b1a9b1eec3044d478ca2175c3414d458a9634525e5c5d10bc22f2a42bc10f021a215a5a8c4d516a12ace2e885e1156513ce22884f29a8714dc6584d4188c61902608c517182134fe231813310fd34f644687ce9a7703748404d398a96071a699c01f04112d8e21b86128fc30c9c5b145bd9a6616f2337c7e10cdd16f62a685e10b792446498891097932f245e74d378ba21a8a1d4c3a91a6b08041f747d18fa24612699c6d10f5529062eb8a40876f0edc2b04925924a2412698ca6b0656244a697c0b904a200bc0b74d2d89a6131c5d64b51898e229a424c3271091298e5a885e116ad242e485892d866a0c9c496490b94c60cac4854d2b9d0a3af429b8ebe957b2acc2f08abc92630cd44984925865a0cd4193892494d3192c3278a5a94bb2994195890c920b2414198832512052446534832b12212416482832b14b934a65378d27864a297a684c4d309aa220a676c9070656297a61cc0d71871254632a895082ff015c0bf4535834a14d23f1c1a90fc5088606b822099d3035c6794ce1886e362a2bec6510af91c5e06b871698630de4618499d81ba2672122c0d304892a4e2118a9299bf06f44eb435385120d4a2c9c43b0b25029606b80a48e5f035439746178ba2185a0b5c1ab02d52dde3238b7695ab10bc56a479781a21e5a3e5c0d10f9508fe0a6823e8e570a24395470781b61c1a381c5cd0e051bfe06c86fe8df3109c37c4cd5851645b2088c14d0221334e0f38d089983015c67643e1883e0f82477c1b711dd327e0db816e990301046604c558a063202416c0fb18a9203e0de835c900f03ec407477180423f92061c07100ea33847fe8cdf00e633548db8cd3171233a431a862d100d016e0ba8031212e03146c581b5001d009e01282510046030481990bf00b20a6404380ed00ba0cec01380c31b16017c2138c9f00b60ac4140882d06ca14bc24681a7001e433c3b8835e99eb06dc67a46278b0a189a692c1b702e1348e2bc8700900f15e42cf88069a4310e425188329a33110c29d4d178fa219b2580c10d160134560fc85609a2700bc00d820893cb2794000800d10013436079801b0062342e1d98c8b07613426174822c9a0f07741164d058d7a00341de4d03a0f2019a680c2550419316e21b85fc8e031c0462d4cff887a33f60de852a8e17076c3854cfb80a6047a67ccbc9179a173c5e84bc98bae17445e44cf78cce12d41834cf5820640ca679c539089533be0eb828d043933b61318ceb8ae2077c103406381a210940314c6f8aae00d21f0c37907ee0f8247ec58918591dd663782370ee923be21a852a91cf03ec51a48e591ca239c47881f911f9239e0fa81f71219239647288ef03f6239a673c2bb0b860b02672c0f305d604da362c5d70d0a1f9c36286cf05be18742bf46278c5e189c31a863b19c7409c1154cdd80a20262430c3fd008a0344210837710c21ecc39f910f0a3a1d6c1cc84d5088921861fe804501a2132c267839910c2111266dc4cb099e13445fd4cd9a21e0ef2628c57918a1334627f83dc98bb075c62e4ccf8cea16c2178c2f105ce1902666c1a101b2177a665c20307dd227e44f870915d9331e16a8356931b06bc4c64cc58cfe184415f4775846a3cd200bc0170ee933060c28cc0998701cc0ed848a99830334042430b8cce0c2a65fc67509d132ee31d83dc997313fc22d83dc996b0a0465a482d8a0e030c060805d00b2009c01186370c5a0a646c590330986126c36e882c996f28843044cb5850e37e2659c7d50ce132262068c8899631a642244caf83ae08722bec5d70af932b60fe867e99570a1c88347db846a1f6a654c7e1230932968b3821e98bb08cc62e4c9f993e0722651c0b705812e165c280889943170c2d84c9f8186016c0138d8b193b011c02f48219c360fec6d0480990120c9c4104c998cd6142c3e64c958e86443c7f89119001204a20b1c1db02c5324e31d862f097d32462d885af0a9e0fba399c0710e65323e146911a991b15e47b64c8b89fe219a644c40f0cfd321e8178126990b15b433f4c838c961a0a640c5c9012e106a569c1a715a531fe63f8dab1b2e05f46d44c7f98fe366c0c08dd098ff06140bd8d988e03004c002870098f70ad41b94811864e204263cc5c70cfd31de086847098c70b146314c7189263b22411c377104531be79582391ea9)) (q (ReplayFast.packedGroup 6 0x3bb40738f42855b16fc2d0836100ee18140bc86450cfe18d401381fd053e0fbc448800f06d2072414a90cf05e2065404391d3033e0a640768b630a62074437286eb216e1c540b386dd170a094c0458277055a1ed45798694970b41c45c24b638c5a18dc64d8363099240d425f42f19122003c84588092006025c1278b8480932c2c1b085bf0c0a191402791bf05e213f481b8571052a07f404485a1009201cc0c68087033e279c017820304a60ad40e4837104fe433c34590df083a180a387c5b3048d0bc62b885bf0c8a168417881910cfe18dc31684ed13ce0d8c01880f30992130637a84be85e3168458586450982012433d85030e1e0ad463d83710ad20bc418a470f8b7e2d8a024d1bf009e0d842df86050c8a19fc18d81fd0112097c0248bd70406094c04b82b510720724007805f04fe420c1bc82b1032a433c84582ad01c6330c3874bd7832a2026019802f2066422c06287f39b16003a260c5a1161616fc3148b63011631ec8df85bf0b422d8c15a837106720d8403b8605062a0b541aa908305de20245e28d8f02c7233c276860319fe10ec0b184bb17ae2a6433884c10fe540361c683ec901313b415a8361201a20245d180c71b1e3056302843d0876058c25d8c15177140367df85cd1b1d2d8e0278b629f170c1c18181b902713df631b867e913b22741968878946702e48064a31946617845184f2388720f3278fcf7f0d023df2569c49b15a52d8e04e872f81be27b20b1ce231efa3e2c3978f7081cf039c0b14ae99b063efa552cb63192d2a8e552850d0bc22a8a56ecadd15c2134c57447d98c961f6480d4de78cca41343204c5f8076019a5fecbfd1bce317c7944b359e463c7a546ca8d064e2cd282fc307156f03fc3204a6d81720d6a4f6cc0b0c2526ee53681f513da09044dd4a6d94da090455b4b438a062d0a826c2cb209941761758640a0b703141e650539432178450d5051895612843204e01864e2852513ca2717452ff65fe8e00a09b0b3401a504ba096229426c8b9aa097135c26988a885370a3c14d4d67862e07f2684c5010b7e191418b8cac974734245d14b5383720d6a531ca6316a52ff611c82331be12e66280845f006a044c1f949bd864e26f25b6cb2b064e2a1a467cbd71ace2ff2185ccff0a5614940dd830a918f231c19688c0918f2dd45b684d316e1231646288cf0a2e231a5a8cb51173123464688509119938067a98c5f1c01412602a811c9683025c5a0487f826a21fa823c4fd0efd411607b80f90c8120562818814a08740cc0c9503d81fa12fa81dc6751f212d9e1938b66a073392c5c647d18fa2320a81bc4fd0cfd289e51384d710d140b61998878a05712fc3e384b8a05308f48144cb18c0e32c2814c3d50b750d7605c835c9e8f3cbc7a385b31e9540961bf83cea047152c2db500b886e02326a6c5171a99288e2e88a232035353622b900a8edb1e4c6a644f589fa138429f446d889e196c09284f5093a05543b681950eca11b280fc5070c31404e6888758945b28b41998a88a01b02ec29750058a020fca6b5cfbb1ad53ffe331864118df15546374fc589a2236a659c39f07b928262a58a088cdf192c3374c0d981a1582368c2c50caa1b4264cc5c1083509762e8825c8d67463422246b18d661ac2606c62119651b2e365867097eb076c44fc27f113d2fc606e8607050a44fa5a3c64f19311b2e7e28b0889eb196c09286cb09e9248e5a387b88fe7248c28488cd0fe62fc2491cc0d17ea248c46846c382aa065212ec1f716121b0c12e4ff989be219a4cdd1391611263e4c783331335263e4c78a009b37140c6cd43b78a02386a12ec54b0c16095c12e83b715693fd60a18ed4918b143428788c4956b152c2dc4ab39566173c55a485b83ee216a7f7c54d0cb2173c7f3c2190afd1b2e365849c962710d42934a1f886e2c4c6c5446580661192197c32f143e29ba197c32d065d3f961c5816c9fb30e544cb8d550ac93f5625e84bf087214aa7e8c195032e3f3e026811c97332e6426788a49f9b2ea426588a89f8f0e341f84fc181fe04ea3c3c7870a753eee21a8c969f670a743054fad872632427d5c5d11c8d1dee1ea839308211d9e3bd8767132d2e862218ba09f5310d41f647f3821a1fca7d2c4511f813e8e2218f6d8ba218227aac01d00660eba4d7c6450a9e26ba684cd0911653cce7fe84b89a5b19543424d0989aa2f0a5fecbfd09b2230a66dc6630a5612b421e859e8d8b19543624bfb858a193c16f4bef985611445fd48c194fa342453b44c9899234b479188c119b62fba264cb9b178613245d44ab989b221e2554c44314e92a9655c850d15492a7e43c84cf14f12a6654c8aa90a122a7a54cc50f0a1a2a62795c4eb07bd3c8e26c84cd114d3c7e45484d117513c3e05d85269dbb3c6c7d185371f493b2605d82be9ad73ff464b8d6b09852d0e3228b429ca30e945f3461787b6185a725c443176d2f3e2218bce996f32dc80d4e479446461270dc45b09be0f7a704c43b07951a0e28b868289ef055427b4df98b8a3f226d4c38107e1355e22d8d568d971b2c3bd4da1809a02626cdc5c10efd301e2868c06931307ec0fc89889aaf137c6ab4d998cca155c3204c158a2e143460a409389fe024c1d3841a9b033d8411b8e08943f0ccc50f4c0f8a2e303a4cdc1f71335345e68b8d809b2b198c32049e183ea) (q (ReplayFast.packedGroup 6 0x408c1fb860897af117c1ef451b8a36056a3f4c6250fd12a8e23184be8cef152c310867715461582178c5d105e20dc41498e46970b35442db4b639fc63cca5aac7930eca1594168846e8d37195434d9016887f037421f4b43a04e08b217accd302da3f9401982f50459261621389849667051c766481181aa01a224ec6530d361a1a22cc0e508b212720e6c0d3039a457c033480590222012566ca210cd92ab63c9906b12562a8e55a81f1047a09da4cec5c719760fba431c1ed04a120562cd822a8e2f108438b46e5850a26721a9c1a906a505060a086e49003025c40a43a98b920ea237bc5c510c50d360d1834c882b08d46344413882a19f420946e583421b9210fc6f70d560194002821e8de3051c38b8ff10de20044001880094c70acc0634a5794ae2b3251cc055075d28561fb8f24918f3ac470581431dad226628690168bff03142ff441980ee01f420c4829826612fc79184bc820b18c431981048fdf0cfc52f4797905213643f740e79e861e5c7a5404981ce342402442c787e2003a024c5a101ce0c5c02481fd1685012607383170b7e19140248cac8107066c0cb80f513cd012607383171132094c02485bf02f213f450a81ff058e098c56b88c709da020a463c3f1192e00c44f388c6942b16fc50a48c7818a410a041c60f118e3ddc7cc8f631cd2382c7d0828703b616cc0414a31864e29ea513cc97001d28563b388358aa620d21c8c46107211d9e128827a89e71d9c27949bb864e098212cc1c904b2093249ac3271665233e1d1845d07b92266073832e91071a0479c48398cc6350241ac5bf13751e5e3408f488dd707240078b85053d0bc619c8fbe854706cc09c423f81760aea073c0490b7e039c27e8197033608fc51e881881cf01242df80e705460ad417885bc854716fc280823e84b341c4151825901111a8e022879686932e140e4423f8c8a19fc31a802706920fba073c0490b7e191411f80e70cfe0d2415a90b28693065c0cd88090db1039e11f80490b7e039c15a82f183fe0b1e128827881cf0bc411f825b13ce08fc12d85030092064c81981b5036e06cc1b884ed11fe0b1c07388b4858f2264193888281cf13b48d985a10c1e2f5c073425b805e20d211fc0490b7e19142de823f0cfe13b41b1824d053e289c12d90710111009e0138197033601e440480f5147a015400783810069098659084d3163509061f8855107020fba11fc5030b7e01242de85a104820dbc19c823f119e23041a48732847f28b4073c0e704c2311c5aa8a39047e2ab2130ca630d45039e073901b0d461f347de90210a1a2a8c1998a308483012413088cf118216fc2de85a10dd61cca11fcbef17ca31046158241058e08fa399c3331c011bae4608349926a039a130c04904c216fc2de8a2c84c316fc02485bd0b420d8418a82d509da098430783710672180c83882ed05de0d22130c31509da16fc02485bd0a0620e42d086eb14c63d2c7368261142a0c9c4fd46eb89da039c5b183390dd60dc460a90711ef6330c6fe8f7f1e26397c7bc841f1de200e414883f90e652d8e6548b631f7d30561b490711829330e2928cf5036e199c81980fb1fa9305676e8bd78dd63c7a515d14b0c0526ee00e80331afd23fe29a8e851b76051c73a46e581ca04a22dec2b504f914d61568dcf029a3b1a156c1410286378a11fc3db0b79012658585bf0c8a0124280867f0c6a08fc1f7886300a220e400782ad0a6a0a7c280836903922e140b18809032a11fc2a242ad961619142df80490a0219fc31a823f10c620e458586450b7e140433f800f0c6a0fbc0288863055a14d663d8ca701390ab658586450b7e140433f805f00ea003c31a83ef07460a7c2d083610c0a0da40e490cf170a094c13b816315e6202486b82b1055a262c37a828121ea437a11fcb0b0c8a16fc02485010cfe14d411f86e5194e26ea372cb0b0c8a16fc280867f052a14c48df808900e618dc1b0817906d2420c0e482b111fe433c0ed86e5031a474c18a898b05aa1a2c0e886e70dc6459c35e8225083a451a4ddd1bf011201cc0278605052a31ec1b98203013a00cc0ee880907ea0ac464e8087050e362c3b8819f069e028c20e8d428a6b2c2c32285bf0092140433f817903fa08fc1b481c9052a433c4dd8087032a0ab40cf91d306c61a2c14c8cc919fe03b429a8364937718dc280818d0dcb15c41ee42ad852a18b431b8501010e06540cf91d309d61a2c2d0860319fe10ec261423f8c8a16fc280867f237e022403986050102003c14483d510720f5c1a783f5012e108466587710362063e051908081cf28ac1948b2a80932c2c2df81790092168415684fd0a0606440c780e700a20ebc01981630b7e1cbc57740e78b7e16841b083ef0aa2154c0b180e70c4e13b41788eb11de63d8c7058f19047e3cfa0b1c2b504a209da073c3f10c5e18ec12780e706d2058c26284c90c2633fc61684b882c70da4127861306d20ce41b086050456180c062835f09da0b54177834902c62f121a4c5cd0d463052073c36106e2183c31380e705e323041998a2681cf13b407382f10dca0d2437589bb14552d8e49a8aa294c7298c193832913f51bae37589350632297a49ac3270666414c509850d0fa11bae18c89348dcb3bd47088f691e3608fc75a42f19de237f47a78f131d5608fe11a823e81cf3cbc7968f471d2a) (ReplayFast.packedGroup 6 0x940b68e3b0936390c3da852d01c105b621d816ca14b0a2c722827f1c66162c296413f837204fa851ccd31c61427621a8e4285fb108406b82fd213a00dc01e803f1c5a38e40ee89c685fb1a948ac90ad077e15d4579822b045e38c401782fd1c6e41b40ce81a9213f40cc714509d81ae108435a82a31c5201c484b85750b160efc722910f21320bf471b82910352446284cc229005e04ea84bcad7045e41a47165093883e0de41f1412f8012002c097507f844a41fc5c14d3b8c0e34ea848c7531c890a6e215829aa11f0bf471b4ab781fa2ada846ce3f083e108421184251c7a38ec7218e45070e12d4704452d9b2e38ac71f80c9211a38bc296908f045514b60648d971c7e38ac8468e2f0a5a38ec848822a8a5b38ac6cb8147034201cc71f80c9017602e4378849b1cea123472186a50d5e1af42f1828b1c8a1ea430291e90a59424601980bb0799423e63a8c73083e10842118e3d1c76390c80b8a40a11b01cc0a381a1050e08d43ed872d191e0b542118e351c6e390c407c369101d42260a381371c4d1ec6246849b0f61421e0d28e2a8d93108c36450859c6a420c716507b8aea183c300507782f205ba83ac1a305061af2839c16f1c5141b60398289223141a611a90679c6a0bcc71749c58e962712832ce3505e6389a830c1bb0271414e719823901ba0a143038af30556095471840138026112a4f5c03d0d6927a61b48e348f6304fc71346b581ae01a2288cf391c5e037435a87570f62443c217844b002615d456b417f85e638d2009c42f0dde35dc1e180131c7a14440bf8e42848f0a2c12389eb0bdd0e3615d826320a638bc716863b0c620e340628437086610d47228e3b0b3e390c2bc835b1c6e1a044f482351b2d415e21a838ca0ab0bb471a505385822bcc2d283171c69410e0399054a0770b5481ac3571c51408671f8f399b2e335606e828f046e348a477c4211c7d1f7e06e8e3e8ea7109471f45bb850217ac89f81d503b6094c1278e30887f000400587de86fb389c172911a864b31d4639867e82ff067430380dd084205fc1df910f0eb610fc22583f50a623ea447780311c5206a40d38e371c4e0bf409b417f86ea3f8a009c3771c7200341ba82850c0e037421089a122ae42042f3870907ea004c2f785750af238bc0bf8e2d1346095e5798e3080270dec1bb837d0026003406e842108021d4c2fc85bb04ae437c192889e8e2710bc2bc8073051e0efc3a2910f20de335416a87130b0e4462389c0d31c55161e4038e29033e38aa106c20d06ce068c38945818b0e16025afc5c116bd2e8e8258ba297ef116c79c44a789ae13645fb449f894e127c3205017895a12cc8134e6f829605440a98e6e941f034c8ae49f9864e283a461c857118523de33384bc90d721ac4fc88f7021a23c24fcc109021627e2435c86b1086043c4324eb9944a3ae275dd0171d760fec71f501787fa0fdc71e4123807e035c0918c2a9fcf051c0964fe5887620542cd803302d933ce2108cf28dd3032c3744fd5809a047a7d0c3f7185616cc3ac8d1107c53e6616a8cd49eff015408f4c2b87ee30aa7bdc0d70896203403349df95e62b5c13d49598516277a48bc011077922164278959021a243a42bc857110a245a7bcc10102dd23e647c8996880b1014665420b876600cc1054f7788b636527b4c0b500ee01ec16082788a7b110c29e4ee78b8a13fc1d284189cef17247e44b11962239da729ce531dce060473e4e55830239527a7c17d039d3d2e23f83b29e8f225c20b4f43806600c41674d358b861dfa65dc4ff074a32ec37b4b5d8836105c1c983d516b9221e2e38886946f171c1d58d3493f709ec4f0c0df013526562a981ff0ded21d643a88899112043c4234989932a2aac0fb89fa91b726244f08a3691a3035c19e48c5918a234446d46e581ba1b9279ccc2d0985266e4cd88e89af719647f3423d847a35ea3f6c6470fd93cce25183d2871b0e346c54f2f8c8e0c0c18381b920be2ddc09c488da0763e9a420c88d10810bde320859f204e0bda3c1c01d0f050bde17b82289e4b13fc1d283de9e3f141c6ab4f198cf209dc3754f13834e067c6e141d18a6e074277ac0d504fe056a779c4a1170d3bc60ee882e990714346414bd78a022f5a3a6c37907c61d341cd4eed8fe60e040074edd8c9628fa76bcb1509f2137476ac05507bd16e62e885b898b7183c62d4eb58a020f72727c18502f6393a691c42f1a453aae0d180db13413a167178acd9cf205f473f4a55959a1832503ce8514aa07d45034e8583f207dc4f9482b8b6620aa73ac03d00cd1c4e0e885730e2538167028153028e3b52702ce051b912cce73a8153166538160a48e049ceb37b40a48dc49cdb00bc08b4e69805a0ec272fc0ed0251391e7f4882e82cf03b40b34e0b83da093a700c5e3088937f60d081470399378e02a81169aff19a42d84d518ae2333a6a1c05b010d350601c806692eb006c4ba4a1d864e2872684c1bb02791b9614290570dc925d601883b08d7706844ba81268bb3176435d494192962504286893e8f1b036c3c64cd383ca08a2151c0fb05452906219838702d91efe22d84bc8baf175c52082a50f7d332e1c08fa8998710c4212853a995b170c13b4c6981e604ea623c1b9027931063b28b009857107c223420b80ae082a60ac63f0c6612f25f7c5d10eda2c225f2c5d1147e)))) (q (q (ReplayFast.packedGroup 6 0xac63a8575222a42c41e18e27091a04e409e82cd01fe41a44d78d131c59030615f82530b9a189c21083b918ea31cc21a80c11c7a35dc39f8745225a34442ea844d0b1e147c718828b0b661be405285f504920d2c0b08e371c5233d417b451f84c607941338766889b2bcc1158e3103aa06d6145870e818315d40608e2f045e0b0415f89df0b8e16a41868e34818315d42bc87a91c8900ae71f80c1083e38f42118e43184238ec0158f331c8100ae0158e2f1c7e03042118e43037a38dc0dd8e2705b238ac0db89d9184238ec20f8e3d025a14e40a487ff0d761b540da85e30c0a113410dc3f507d503060608d96836b02e41b08367058238ca0cec48d079503067158e3f025a00ac71780c100e200040048e29036606d47138e37028e340c3ff40c19c5638fc0968c211c7600ac71780c5043639142c485291c72030414682811c6e38cc0de859918b6390c19e8ebb0a6e1e9a060c0c5184238ec10d8e450b1214a471c8e3f025a03040158e2f033a44648999159046e0cf47198e352176183c39b421b9c7e04b40608c211c7600ac717819d018a147c14791192266456411a833d00ce38b471c803700060dfc2b883cb0ea20ec42468c8b0bbe085e2548e26825b035c6cb40c19b2e15d46108e3b1c7e067406280c1079a225c1ba837f1c7a38e403a8a25007e04b488c90810e7218141cd8e350ab6333a060c02b1c5e0a3410d82171c6e166464a80c0825b42ec0158e2f033a00fc19e812d0d4a086481786bd00e2002471481270366389a6a8d0d900cd30860158e2f1842389c0dc8e37051a06740d98e2900e238fc71580db0376390c6cb86c90c0a108488c910f20f235442bc90991c89354638083bf046a0ddc7168e351aa238e284cce3f1842389c71580db036638a4038819d005638bc0dc8e37051a06ec72186c90c0a03142ba8600a0f338fc6108e271c5606ec72185370a8622a485f8e40984338fc210802b1c5e067471580db1842126c72181bd036e38dc71489d9051a0b6403890e51de7051c6cb4c219c7e38ac21080db0f1b1bc46cb473ba1da1b9c3c6833103a51cb67228e3d070e23f22ccc1b91c56051c7134131850e3082096d0bb005638bc0ce90d300e238a40d981b506fa38da060c1b9036a38ac39d8e268057365c0158c7518e6030428f90bb1c8a38d4179822f2132166477940c1818200ac71580d30376390c0dc8e37025a067403291590262334c718906d0623108c71f413182fe00aa060c02b018202f463a8c73007a00fc7168e3903ba08ac114866505f604c44e2402b825a389c1888e4500561cb47154d01a0aa38da17ac591045500ae1888e451c4e04b40ce8d970a3e38ac069802b1c820bd48ef8c959fe21aac035431182ae38ac6cb8e27028e00ac6808e408057365c09680d3028e0c44722815703ba07947168e31007a019435286ad205e1c540158c951c6d00ae0ce81b50056276409443119b2e051c069812d033a42d439683110002000c01e90e51c5a0a141458c219c662bc68d98e308623051c096872d01a60674188806500122bc2188c51f025a0674069872d090e434c7148291036a38da17acd97091a04b472090bb0922124c7218e3b036e3f947148e2b1c8a034c610872d090e00f4716412d825a365c17a8e270a3e391471a90c105e640fa17acd97025a0a760a38e2a825b365c0968ad7045e38b48348e271c6a0bb417a412d9b2e067405c85750b1616442c78e451c7610bc0968e27037206cc0dd8e371c52390c71582910d0201c406988232142455c71c912d0baa17cc30283110452334c0ea8e310e56094c14e82bf1c650c4606080bd18ea31cc113906905f604c44e28e2c825b162c72285911c7610bc188812d1c8606f417a43119b2e02e411481dd1c5a08e47198e3520f20b042d28310a0f3365c71a82391c660da417ac2f51c5504b671d849b0aea067416a812d0daa473c8584d019b2e06740ee8e2d007a43046808e37037206d40de8e2b1c4e276472180d30922019483c81289a0338ac0f28e311b2e07748608e2d007a034c03286ad0e2a32566808c94a18338b411c8c95992a38ca85fce2b02a6365a28fc51f217739040a98e2a8a3f38ac63a8c73028e389c71a851f1c5e0bcc11790990452163c25090268a3f031485d81471c4e38d433a90bf1c76034c0ce81b91c6e0a440d98e2900e2056c2e99119221e06ec721868115aa12347218e29033a031427584e90a62147c2778e3d1b16325c1c0845d19a142fe2548833079613ac2748389217b13e41ee50bb886242d472181bb05c942d62178431085638ec7218f331c7942c624d83c28efb181c71f472d85aa334c718828b00e608a40ee8e2d045e365c396842f0b2238ea17acd9701a638dc0ce82f505aa40fc669822f1c5a38c42c8858b1c76391421783c5a0da456473a42f59b2e034c71b80c518ea31cc8588e2d047238cc71a8c951c8a0a441e28e3b0b2208ac57982f51c62123480b80731c8610c43be4c95818a183c2c585fc878b0674148842f078a126c72181b71c52276403890e4878b32543be8073001a38c41e2857515e542c66cb80d303ba308456b8e3b0aea162c722842f1046272471c473b8e7638a2857ccd300e638c2855c263057d42a616a8228a14f389c24d8e43044e14b60de835e8057162c0f28e3103ba38b424680330056) (q (ReplayFast.packedGroup 6 0x67410fc15b1c8600c403a8fe31c7904be09780051c7603fc71380e3005e1aec2ba83c30e863fc411482d505423402097c0ff1c4e04ac6cb80ff1c4e123471f869902ae038c017821f0e6a06b471b802f025d087e0ad8e43006200ac03a80011c7a019c21a83ed0d5e149c1fa85e30a6211120adc10502b638aa082c02f0209056e34c80ff1c4e06bc0028e3b0936055c0718ef30bbd041603985d28207040c0828e2f01fe389c0d38071000a38ec0ab80e30d32365c7158e3f028e108471a8ad321ca390c16a82d9101e38da081c0ff1c4e0414717810305b238dc16a802b06bd040e0028e3b11de38cc0818e370fbe087c72280ff1c4e069c03880051c76055c07180230052454c24d8e4301c21ed2081c7df005e056c08185d2843f1a640028e3b020a38bc10f90211c65087e07f8e27020a38bc1128e3505b238dc10f802b0f850d366bb8e3c844b001471d842f01fe389c0d3815700e226848e7915720de041471785790bb9087e0028e3b085e0414717857901fe389c0d3807102ae0b5434c819da2ae268483791cf0bb9041608286ba82b700143874105805e0414097d0550451041634c85850b16056c0028e3b1c8a10bc07f8155020a389c0d3807102ae038c018801b004600a40178c7518e6454c24684931c8208a41668de7060a117c65f410380e20c841a68e2a800b03fc713803118ea31cc00281af034e390c71484390205001607f8e27000a08947178e3505b238dc16a802b025e05ae3e18e32825f03fc7138d97025e15d40ab80e300621f7c11b819d087638ac0a3821f1fe205aa0cec1570fbe067409785751b2e08dc07f8e27000a0b6471b82d50b3a16ec2ca807106c240d22cec77d1c8916563ef85bb055e002c6528710844b1644097419d825e1624848416b833a04a2097c031079a03fc713815701c6107421c84331c8638f471f81af00ea04b4097812b0bbd04be018848d079d001600284391c8603fc713841d035e38fc09680e302ae10cc71e807521ca04ae14e8d96800b38fc01883cd0aea0f2c07f8157025a04bc72184a31b2e04ac17286d31fe205ac83786ab1c5e019c0028224825f04b401883cd0aea0f2c231848d01fe389c0ab80e318ea31cc0d7842322a601c40978e291c5e04042ca416b805e05ac2ce444d846e1134002821c825703fc71380e3091a128c172812a8b3b03fc713815701c600c40118029005631d463980c70192365c7158147034243940388e2902070404081873082d71d4c40a8e4482b700bc85440ff9c5603fc722875301f638a40cf86fb02d600a4011802b02b6031c064859d1c5e055c01787fe8df71bec71d815b00621eb237dc0ff1c8a05ac01480230056056c063859d1c5e055c37d47ffa086174a37dc0c91a46365a07fc15b01fe03f463a8c730b02180a0b6c2371b2d056e0ad816b8b3a38bc0b68e371b2e08dc71a91e51c65056e6b48e3101f638a40ad8e3b087210cc21d8e431c7a391427785b313b5056e71f859d1c5e1a646b48e31083a03ec714807102ae038c37d8e45087a10dc7218e3d0356056c865831d02d51bee0ed841d01f638a40ab8c510af21bec82191cf03561bbc721837b0f4f10d471e443185de161a0b6c43101fe03f463a8c730b0200c4218869901f638a4038815703521674717816d22ae1c24071802f04a238c40ed87e3066e1caa0b6c16d1c8610a46708e3c82db05b4387c8ef1c7505b625a816c886310c434cc12d1c7d174e1288e308863391407d8e2903521674717807102ae1a64218815b2232174c887870f091a1e9c56a8e3a8f4f123407d8e29035212d42548e431c821a045498e3e8e1f03ec714807102ae06a42ce8e2f0862455c83780310e1e15e41e78e3a8e1f1674717802f00560944718870b05aa04f2218c0fd01f610c4217842b1c8638ec71e900114811a6601586990cc6199409e46998aea391407d8e290352167471780ff01fa055c018801b005e31d463986410a9e094471881db06421a64395824b04a616cc71e87532086081c7168fe303ee390c3408b588d3301c40ab912d0ea642822cec17f0d3116562ca859d0c811aee017822a8d3300bc11441578d3200bc114869902ae39141488d0082af1a6401781568d3338bc1438d691c61033e01580ce893f06c42c382ef1c6d07a6015813883cf1aec63a8c73202e390c0f381e9093e39040f28033079a3914718828b00e604b42198e3d0b661466299842519f22f445da844b0a321a6235dc033079d166e0d286c88b3306b48ac812d20da38c435290ad0012004435e828d1c5e2bcc2ba859b0dde38ea12bc1ad025a051c2d485f50d4a4564856902f1fce049c2468009002216647228fe51c761084377906d0aea095a2fac12d00cd16a60d6812d0002001c001803d024e38b436a90ed15ae473c2ba86ef1c76166c7228599884a0a4488c451f9c6e06b471381a91c5203ec0159032889b08dc40842fd86ee10840968823077e051c8e78e351c4e129417e8d09054638bc1778e29051e38dc0388eaa869704b471e8ebb083e111217bc0d302a6019a124d087025a10bc145807302b61af44d08ff10d4a473c12482f70af238bc56b822f1c5a0b5401e8069212e389c24d891711e50bde039828b085e0924096915720de26848e7802b222a42c41e18e27091a425c7178f990279092609689a1239e) (ReplayFast.packedGroup 6 0x1abc85685e3002501660118e3b002e0a4c6cb802b15ae38b401e82390d6a1ab438a90530456083c5bc40238b22079c2c8802b08762de200bcd971c66005c0118e2f0b220ba2011c0231c66005c012c05d00561fc40634023804638c40ed82871c6a38fc0968e33002e02ac20e8439086610ec7218e3d1c8a009424f81af1c4d00962d980731342455c2f387090bde06d43028253057d008e6cb80231c6a08d47168e3f025a38cc00b805d0056343c8558c61087210cc21d860506d2390c71e8e451c5638dc03a828f03461b22011ce3f025a38cc00b805d015600ac71a80251a1e008c20e8439086610ec7168e431c7a39140eb807518a60a3c83780590bd5009671a8e3f025a38cc00b805d015600ac7188073050e32ac8378025018e107421c91571c86016624f8b811c4d0096718807d0ff638f42c48e450b661ff2011ce3f1c66005c02e8d970056343c8558cc10866181471c81231c79005e0118e3b0156365c0158e3f025a108400b8e3d1aee443c3ad80251c6201ec68788e31c5e01640d886050c1e111c7228a25051e0b6c66082351c59016602c8e271b2e0184052828d05e9009671d80ab1b2e38fc00b8e3d1aee1d14837802502b638bc143870b0182029416a85871c4d056e71d80ab1b2e38fc00b8e3d1aee1cfc68880230056056c4718e4500f20a2c2d986f91c5202940b0881e804b005c71e8e3b1c7e008c01580251c5e056c471882b1c8900960558d770e7e44b40ed91cb1c8a47cc0da40179c7e005c01282c0836300ac6518d0e804b008c015807d11c638bc71d80ab018e009402c8e270ba60306210812d1c6a0da471b851f05b241b48b3870a802f008c015807d11c638bc71f8e3b1b2e183c722828f05b608d471680c1056a005c80840c18c1e391471f861118ea31cc33f8d97051e0b6c11a8e2d18c238c41248e43084204b405584051c720ddc411871305ca0bf471540239c7602ac6cb8c7518e61074123867d047e03048e582c11c8a38fc30281b11c5e189c4ef82bb0b1e168410f8e3d086a390c1248e31071a008c320421f825a35dc887875b1856111c71c83f5075a11ec7208cf31c5506c6129841d1b2e0a3c16d82351c5a098c718824903b606c2060c23f083a02ac6cb80c11c5e38ac0698e3f043e391421e843705ae390c71e910f00ea2b1c17ac9e91c6d087e6cb828f05b608d47168e3504c60da4718851f0492029410f42db9b2e04b469142d7886e0d3471f40c1847e0ad433e89df0b1639140608e3e8577334c81f827a8183365c0608e43049238c46698257854238aa11fc0ab0f820afc7228d971c7e04b4302823f083a001401582d71c5e0aec7168e3506d238ac71b82570346334c84483c51c610b5e6cb841d051e38d41b48e2b1c6e068c0528e3d086a390c38386810ebe17542f942bb86262b5a123cc7518e6331420e8d97000a00ac129832519ce099c1378e311c5a01cc0ec8e3506d238ac0cd8e3701a6068c14491570e121cac83941b1848e390c2d987a6815738fc05591cb1c8a0b5c71785791c7615d444b8e3d085601d402e828f1b2e0014015812d0362343c15d843904c6390c716823503ae00f4843911921a6459c10e82d5042f422471541b1825a02ac8e58e4505ae38bc2bc8e3b0aea225c71e842b00ea0a3c6cb8e3103b616cc0d88e3906fe14a41e78f23047e390c12981b50a321c247208b81042d06c62d9842b007e3aec1bc874d1f42156c3ce40ab85ae38bc2ba80ab0c0a183c15a8e451c7e0a3c2bc8e3b025a00ac3a982f5112e10e471e8e4300ea27a471b8681036226842f3895920e238c2055c2d71c5e15d40558e3b0af217ec72240ab8aea0b5c7178e3f0056225c17a8439015610ec72240ab9c8638f420f8075025a0d8414789e91c6e1a040d8915701560d4410c82db13dd0bd602e80c7005a0f3216bc57505d2365a12ac2852231087e84e8e3c83d300140f4421388421a32081ce3b1c5e0a04096841d000a00ac79c8e45086e10f471e8e4300ea0dec08191570d7a446483786a5221e0ef43d882d50425040e002802b035e389c0818d97130a1d148e7906f0d5e087c16b420f9c8a10dc71e843d1c860dec03a81d5025a1074002802b041e07740f28e2d1c6209fc12a908722ae446444f8709221e268c1de83bf0b6a1ec424c849509361b6c713831f211d079e0f382f486af051c83242e9845e38ac71f82a19c6a095e16a82f305da389c12b8e36844b00f417b8e2a843f0b5409b419d846e0a043ef8575087e1af421285891c8905b671381ad06f905ae09c8137094212ac82e415b8b162de20abc37f11f904be2e482be8207001401587ae81ff0694568402385d238d2002c0051c7623bc71f8e2b0d32008c0028e3b01fe1e3471340238d3203fc713802300c306847154023843e03fc713812f1c5e008c71a812505aa018471b8157005644648ac815b020605b40b54103825e38bc0818e2902ae00bc82185eb1c62075c12783571c5a46cc129836120b238ca0adc219020b01ac6cb402380c238dc0ad8e43004600a40ce8e45020a10f43da822520f60382030c0051c7603fc713812f1c5e055c07182d9020a446485090e522b2459c11283bb00c2084e16b8d9680c304bc71780e30426122c0308d96844b055c88c9167221e04bc71780050bba38ea0cec12f1c5e001471d81570af2))) (q (ReplayFast.packedGroup 6 0x2e06c82548013036c3e94005800a0b540118e2f002e389c0048013207e38b485290a2800b004c07080231c5e002400b8e270026009471b80051c6242948424005804638bc00580171c4e365c715814700260324002802b03ca40cc7148487006e00f47168263040500960098e3f004638bc00580171c4e365c7158147001202c405680c9052216a472280650d4a166464340239c6a005c7138d971c56051c00980c9004638b401e8009051a38dc1408e3306d2002c002802b061e0b54243909e804700241408130801700246cb800b1c5e0a04147828d050e08d47198e451c6e38c47168e3506d2183c13182bc801738ac00480b11b2e002c71b8e3f05420162005c0090162008a004c00911de38ec71f8425083e1cb2004c00b001238bc011d055002e389c00980c91b2e08a411785911c7e38ac71d90a70de1002600b8e271b2e0a7400480171c4e004c0648d97004a38cc011836100ba1aac35685730e2a38ac15481a1066e283a02ec0090151008e004800b002e389c02e8061004502a600980c90209008e00480230025017600b8e27002603246cb8071015238a46638ad8804b002400580171c4e004c0648d971c56068456c8e3505aa0da401280712069009600b8e27002638ac0d080238192464c6cb40098016005c7138013019202ec6cb8237046a38cc7168e3506d238fc71581470342002435e91190d4a443c19e80231c72001c00190e50bbe086424686ef106638ea004c0171c4e38ac0d08d97028e01c481d80088047004c06480671b2d002e00b8e27002603246cb8e37035a002c7198e2b028e008c71782d90fb600947164023804638dc02ccd97207e38b401e8013002e389c71581471c7e06b40648cd31c6241b48ac85f48017008c6cb800b047208dc05b8e2d03ba38ba005c0130192365c00b8e271c6e06b4005911922ce1af435280591c5e0b6422640598046365c02c803d207e38b202cc023002e389c71b81ad1b2e004c064800b000a00ac10b90d28017008c71b80171c4e01cc000800b1c62016471681df016e017435290b9018240fc71740c185b2087205bcd97046e08a4717405d802603246cb80050056085c03240598046005c7138e371b2e08e402c8e2f05b21fda02cd0af0047008c7178e3f04ae365a011c2d5002e389c71b81ad002603246cb8023191e1f6c11b8e2d1c66009600486bd21ca1a9400180668013004c00b8e270192365c03980091c62049c6608ff11c721aac19e4023802e04ac7134017802603246cb8005005607a42468e2b002e42b484680232112054c1ab8e351c8238bc17784a91c6e38ec0d1828d1a09008e0118e2f00b2423400b8013004a38ac0648d9700ba08d47168e3505de38dc0d1828d0d7a01cc578405d80ba0d840118e2f002e42e402c82d50e0a38c40098025236638b46778a6d1c6d02ae29b852080bb008c71780172172016416a87051c6207a43338013004a38ac71f8d9718ea31cc42e82b3049e382c0ea84a1043a3904056822080b307a46cb805d1c5e0ba4331805880bb004c71581e900ba38ec25a8e43034a38fc21184a91c8214e42a180170192272c5708827042a1af202ec017215a009471f81e9091a108456a89850786391471e857518b5016600b90ad03d212346cb8c7518e60ba42ba8b87096238ec84683c2802f07a46cb8c7518e6005c71782e90cc6016472084a1204e08a400b906680b307a40098d97002e38bc17486630d4a38ac06480b7016a001463a8c7302a6089419e8e2d1c7240fc0ee82fb1389005e3b987570d4a004c0128e2b1c7e07a424680c91b2e005c11a8e2d1c6a016472081530a720bdc19e84db006e38e42338cc10ae238c43a882871c7610844f284310a3d01660098e2b1c7e07a406480bb000a00ac63a8c730952128425584a502d638ec7f48e430842272429b84451c720fd44ab834a802f004c7158e3f03d212340648d9700b2390425484a51c76390c21081a5002e0a3471a80cf1c6d01660a9806a804b03840094017802603246cb80171c7d008e002802b02fe04da00bc6c700021ad2009c0231c76004c00b8439210e390a00bc023004a38ea009c0591c6201ec0118e3b00ba00ac0638d97002e1f7c0098e2f0502008c71d84331c7a08dc21c8e4315a21c3471f843b1c8a181c1578361005602ac1ad8e368157005c0098e2f05021f7c6cb80231c7610cc71e82370872390c568870d1c7e10ec72286070dfe38aa02cce3f00b2008c71d8017002638bc1408d97046e1f7c015807303b6410c57691190aea1c242ea9159011a38e41bf8897185a38f472285b30c0e1b9412585f106c20cfc3b78e36811b00fc35a40599c7e0c447218017002638bc14087df1b2e08dc046805902da38dc0118e3b00ba109420f8e451c7a01f43da405980b2008c71d8d21094638e471f8d97007e02bc0118e3b002e004c7178237083e1ad471e86a5033a2902046c0231c7600140158139096a01661888e42804738fc0098e2f1b2e005c11b828108421f7c380857519aa39141dc81030c05004e71f80171b2e00ac0118e3b084201642ba858b1c8a0a143038013015608e47168e350a22420c81f82f30be638dc7138681035a390c0528e3d086a0232055c7df1b2e1ad401b8007007e00f43778e391c5a1d142b881dd0e2a081c12982aa8027181c21087df0d4a) (q (ReplayFast.packedGroup 6 0x292a4e2c80f124d17e63c885f9156926ce280819a935f2ccc4d08f0302963b0a4d1c1f503ee29fa4d0cb331ba526264c4814b0292377c6ee83f71bc126264c481471c2e387c1fb8e1c93133c7450a8f209043262441083f907ee398a410cf8f07fa399210ec21d10420fdc1fe8d9e9313399c7cb83fb1f21260e445895f864e21e2499c9331325257628083f307d211741d8805103352566845837092af0c9c42e493383f6260a413c827135124a61628923866a246a48cc10f1b09244e19a893a900b201419a8909866e27da402c6bb120d027e06f809e8e0b201438246d3900a1b4a219c80508650eee40283ba836320140d848f3900a31ba477c8051ffd238e4028de69077201441d48db900a2f5a463c80514c5230e4028b98917b201482647b5900a1ed2063c805018d00d6402803488bf201422f489f92920cd4543479f8f3e35ea087c10f021621e2442ca8111030cd44a1487d864e29f2438c1f9135104ae30d812a90bb0ccc50648578b921dfa429c335124d1fde26b87f6908307e463144f7812e20040cc83d509ed20ae40a8810904f0c9c4c9481f864e292a40ac329064e27da408ca0d0666297a407c32714e51ffe493833514bd1ff62e4809704f51fee5d08b9a88cb00bc23247f7945e354a3f3cb1b064e29da3efc32914511f6e591832714fd1f661d58b7d07b91a362b386408c571a3431547d3838e26a23e1c39f05e91f0607981388f632adc09c421d843a36723d7c6d10fcd1eb61bb83988f4f141c19e479d9e92388c11a8f708d8b0864362478d9d3636c411a8e8a8efb3fd4756476f9b8e08cc6e2476d82da38140a98149166608cc6e34761846a3b3a3afc09d03251d4e2e387ec8e9b04947634105812e04123a3c1a5039d1d1623f90488e8719741ec42dd8d420b7239ac2391be91cb658c844316511cae28083e88e530f6c68b471591b62622388c7111621060638a818102fa3a0a38ac00502f63962389c5b31f011c46729818502f63932364ca990d922a82387c32714211c361938a7881ff14dc07f470b885e0f0a384c5d117d51c1622f83dc86a70ddc2179110835306a41a983210e5242dc0b442179692085c72483fd1dbd1c06212860708951bfe67d8f7f07dd103620688308df7013c10446f988fe046a378cf131ba206846e046e5886e0fb2369c07b1fbd1ade038874681ff107c06d80ff0d6d1b26557851715351b1e6078c3e8d8714342848bae8b6f0fdc2db45e78bce3f7235dc33310e11ad60608853021e2202356c4251a751a660dc836f21291a4e039827f22311a362468b351786133c459462b966a2eb2313c41719ba1042311c43717cd1826792863b0ded17d643c8a7d09aa29da2f9c4430c19006600c8e688be315346bd45ef8292369a2f5c8571186257c0848a96823f00c400f811e8bcf3c8c64945df949224640878ac48bbb015c2b887508bb3116c4764275858209d22eac2eb097d174e5c784d511450a2614682891e9916f6319862b0c7218fc43145bb9a620c9c19a89328b6b03f409f45a98b52298419589088b530cd419389288b3b191c3b040cd833e0332189c65106251666280817e8b2b10b4858458f8ca636222c3c6471eed15fe0398ef48ac30fdc849434d89f20d322a0c4210f65149e27f8cb284b342cc12c45218196350228fc2b5195914662e185bc8a23116c76b446d899611b20b1c5c302c5127e166905e893b170c3b3430b887a0c2a24cc42517e1121e3298d4c8443054c11042ad828a0ab2226c2cb1b3110fe5d38bbb0a1e2ec221dc3d3082d10ce0299018819b03347a74431834e397a202c4fb0a890f160288381080e0ec21ddc115022631ba1d3c39509a621021c7cd3d0ce10e3626f828709090e162e187ec86fb04941ab42578b860ad412b85bc86af0d1c164849c86a3089c0f7434d89c60fca1a5c4fd0a890cfe08386c2837f0f4c0df433d89fa14fa192c3951af235542af431f89f615020f1c1e30ad220ba189c54d0bc215fa188c5d10eda1a42182c9230c110bf65a88fcd17350bd627f83de85d311fc10a42e580e61a4a16dc0551e950b662a78d9485af3d0c1c542bd897e03cc81542bb93ee0abe1938a0c8557086409282e28553338c18342a19e163b440a38df0853b15b42d5428788b6219c1ef8055076200c41c2838106fe12e425f81bb146a04dc672800f16ed098e3de86cf1af5011602283990bb2021212bc2050412170c8ea4255864e26ca125cb671575092659483271509091e21e8602847f108437842258342073a10fc58b045d040e21a8102843b38541fc8e12842f2d2476d421580aa356c1d9420f87160f2a101ca7f03d329d40f3c39514ed079644281e50216043c43e41e59176042454841dd885227c20d8c0f91ac50676026809a82ff252c19a8a8882db05b40bf8dd7046a3c220bfc239046637520b6cefb1ba608dc77c416b8b862d7a0adc4430c1104c61c783f0825b1e4c38c8b690ac104ae1ca855e82470e9c66841058b9209f2081c3811b15038627c8544819f00c400f811681830304085810d122503064ae8109152902de604850f184902c60db8b12815306dc8194065918e019473981511b9501960a581451b650186318863f0609017615a836c80b3171c1f7402b868e0b2409284d10fb100962808f2a8047188c45e40178b922d02009c4071b51) (ReplayFast.packedGroup 6 0x9b6027826c92732cdc59c8b3b0bd22b121d3c9ad13620e9c4d5444f889e254c22b89548bd335742f48fee8f3f152c556879e91af311c40c444f88a2113c4b048a19826134446b41b1806a06c407984bc904b265c5ed41cb8e5e02620e0c1c1104a072c4b748559b1a178455687e4904b22840e089388fbb1f740a981491b991f766ed814b1d891c263848be8838b071442a462b898a1f7431546018176180205bc0b7104923664fd82768383070c0e08b7e838b23640e288a09627465c6174b11824a3b92581d1b1229633f426140b7816e30d42848c1e904b02dc621438b871612fa410c07d00ee2084412458d8b1a2d2a579cf23079a2ad655a84bc95e3198c479859e95db067c0d0808718960a6256ccffd205600c45b14ad59ad600c41f84ad3836e12ea45cc8b918fd2b46635823518c92b3e3318ffb05792b1e10c884e8ff720e43fd803495773aec75c8eb695730f240634ab79b5a08cc6d74ab5818a088a557c3df0cfa0fba553cbd3172a110c5e14a99a2c20ac2458c5bf0aa60fba451c8b11146110c45448b98e2208d445c4a7180ae0ec24cac2f51dce117a438ca9913291df670b8da307fa387a39acf6302963b42389c71318da37b411b8f368e273d5c39a8f2c876701541d946c38d8608dc3be46c39d4e050c769420b8ae2082a2c6c58d046e29c22c6cf750e263e12107c58d041d10fe438843f0d862f12550cb5b16112a6667c8a989537034c0e943058ba20c1254ccbcb17a92a5e1138f2e952b1bf411d499597922f42131c26302b5233e41d88bd16ed1c1665d8ee7074a13fc2e288cf0836013c3828995013202ec6c590068ef71e4c83586910ef6408a549c9b711e6238a272c4e51ec52a4630d846e825704ac5aa460d8886056c29e8d190c1a330c14281a521352a2e03d807704f529262a58a3f14922c22539c54d0bc235ea538ce071c1e16cc6fd4015802a002a535c8d5088622da531caa914f9298608a811310750ade2e182b70b7a09da45fc32d1a4d1ad60fe838481831ad406088be9233043c48c8906949307c41c989369483261c63481948ebf04f44c38c6901721d7a469c54f11a50bee31982fa8e03037438040ab884602aa0e8c0db03a108fe069823e804f19ec01345b585f216d2293c45d0a4d28be0cf8cd70342312c65e4a038cf21d9a1c6c65f07191ab614286ac92d318ec66d40d981b241d2004c1a5001102ae0d280aa841b036410641d1834a074249bc7fd205220021dac05507692436320874b08f228e2484c00f1ffa040c261490380620f1c517426d84da25a2478d03d0c810ca648488f10652240a198c331121a24da363cc070d8d22e67428e4f1caa3ba205bc0b70a1a3042253c4a71171125e24b8a0306662922518c031145f11848154a1786e206f40dc84ba93fb285c532832913f928a61938b24938b271413b4a258cfe27fe18a81fc8feb17243fa49ef93de27fa50eca59064e2b3a4ffc9ff065229aa50cc5ff06bd00ae334802a942f0c9c1998a16942b03cc8304119a08a0462507c04f00a6066a466c3a3119928261998327143128165e08bf909b222fa4f8ca8b15060f6c55349ef866628724f4c0b9057d23362a783ab11992796414811684b3096400748298cce20a24e2cd7d04f1234e2a885e69173234c26988b8936700cc00f82069323006c04e498188b6130a363c6c7184525fe4bf8327066626024bfc991065225fa4afc0b91e1d257632386410cf60fca12ccc9d04b125464458034919b191c22f88e285f718fc17d84c291830dfc70448af8a0218ec1dd83f2915704240e08e808df709dc37d8278914f04cc08b488b9daa0fca3c5c64b0a1a1e2a43ec87d182e1364466487d899a3f12408c32716b10cc6198833514e10c1e0798306893f127c7c547ff86aa031a3fdc46111dd1f4e3fd8b8a8f4f02441d845d988862e42243c02b16d9098626e85d8805700ac4e2832b0ffe00ae58584870056098438684d9111613644af470d90fa2c82130d19f20361f347de82610e1a0d1c43e889914611c368cf8b23164e152c32587d284c30984560449786522812130cae120361f347de8adf19060ca42e68d8f140900ae585848704c227648cf8497005619be262834a892f193c19c834710322c8c3d38b268057406c3e6871f0c9e19bc283833d09ba204416482e1115600ac45788a710f2152c24b8b46805700ac38648ab915600ac5d5481191162c7458182c514bd0986585848713b2467c13084fd102213142a24811a03e2542130c26106722064408426184c2407c3374871887e143428b8ba88f4f283450489a88d37025c2818196890f121c5b644f7824a145c34d44879aea2764243832715122a141a384f7098a1e9c55c8a7c89ef0d1c4f244879056276427b8b2314be2cb424384c510e21dae4ae80971365121e8c287d70d2e1f343b58b1f090e21c608388710c29121e4608b21162a2c74243888a9183143429d89450e5913de5b684f7101e0c9c5448a8514960d1c46089e59a6e2a0a460c4c50f4e230227bc82b16462c6c5608a5f165a195419a82c5230a249c3e787cd163e1de4228850b16aa15741c98395025a2c6408384f684c313141308b2d0f4f1e9c65444f78a0613da0a3ced91c22051c78d49df91d60cd44c949db866628123e9c7d314bd276652589cb864e2b0248dc91b066a))))) (q (q (q (ReplayFast.packedGroup 6 0xcac487433f89da1c4a199c01514fd0cbe516832f067e25fc19991850f9e1e4c19381f91612286a19fc32f13ee25fc8c287cf0f262c34541432f802a27f2095c39502550ca61ca8ba483070a14658407f862a0db202cc6690b590056334801500fe02440c1854f00b2168413a8329146e0e8c45e86650a9e0c5c0fe8a9711990ca6048854f030601642e385a100fe3d543b38051067e236413b808b05810bee2c882fa856704cc154418380fe0cba048c183012107ce02689aa82b72ebc26888b48123249403fc07f098a00543348329056601241a581f30b8e32445d183ab0746056c03b8265118600bc04841f380fe1314159866900920d2c00a9071209614043cb8b350c56219c1d583a30226230c41d81f286df116c1d1882904830eac1d188ce8123024401a81f3866e16ba0adc15b0b5d01fe19482b300fe1404322882b0b8e19fc120800f06d207f203fc66905660124194829306de171c64883931eaa400c1cb876700fe07cc8cf42d1907e2a0a0f9d01b0f9e1b043b281f314460b421cbc5c70c8a13f481b80270026003c8458fd086df19a4159804906520a4c4f78a2d14460d463ec8a8285670ca400a83510a9e2014159805910620dbc0adc5c704f6153c02c86650c8a1d9c8db8241193a056c0f6436f900a171c1a8854f00b20ca41598831067e09ea1a8c3290cd2201415a85ae86531914194854f06a220ac2e3827700b20cfc8db8da90a0215d433f81c9053e017c14a82b1069e01d4576841f18b90d4600a83290b42153c40285c704ee09f402c8b2f1062014405d833f0746394445e91b71a5e199405d88130b3e0f2c2c380210392003c65390d70de21a2a19fcf5504a10cde16583508653060c334882b0b5e171c13e8163003a27b404d42e188b6219c44580cf13c9060e33480490b5d056e23b867e802b060c334801505c2171c28086451449005600a815b0cd22b7400a815b066e295c50e82e10b8e060c585836102f219a47d686710f9e1f543eb87650d3a1a5c1948327158a2b0c564880b0c190ca6526832914a5056e0c1864509fa1a7c17085c70cfe09040078339143235c41a581fd00be0a7c14a91870e6e01d42158aed0392056c36b42e1892e005600a882685a32a0c168832716610b463028403179e2efa0f9ca050f16100420181f307b640e461441f3979e31120adc57518b9005632781830d7600540ad81f305c2171c120866d0f9a1c7c16842e186661ccc26c886883e7056c0c180150d3e1aec327866b0f9a1c7c0f985c704820b463878752847b140402c8a61133907ce199883513dd056e0c18b0b002a1aec162864f0cd20c541b7834b0672131426e81fd0cd60ccc3a987cd0e3e18641708507195221ca00ac6bb0c9e060c322833f0b8e090400a866d0f9a1c7c38790371375005619f869f0d7608f402c854f002a0c9c49c40158c9e19ac3e786bb058a0cfc11e80590a8e1f142a786450b8e09040c187cd0e3e1c3c269903708a211ac00a8bdf0bd22f7200ac45508a6193c162866b0fae1a5c3ea869d0f9e1d9436087190cd20b441cb846905a607cc29e85f302b634641ff81a519860052235cc270bd23092168c47105a20c5479d423d89a6060c19f85c70c8a1aec120864f0cd61f3438f870f206e1a7c33587cf0d82171c11e8b8b0fa626c211ec3930cd61f3c83587650b8e11ac4cb861b0ef22f7c5f18a23047a16e23bcc3930cd61f3c3b289970d82171c4d88e4b1761134e0c1833f0b8e191435d82410c9e19ac3e6871f0e1e40dc34f864f0cd61f3c16284d3072601642a3854f0ef21f12269c64f0cd61f3c3b284d30f151de6327866b0faa189440e845118061de45ed481d987630dc5398c328f1720945f044d38c9e19ac3e7876509a61de44cb8bb68ef32fe45f98ba10f151c3e007833917f607f48b091870391134e61d8997180502462e38553107602443b3433f8d760cfc387832706661ccc50884d310691c3e34f89ee867f060c35d833309fa19bc327866b0f9e1d943bc881d0e1e27e419f8327142520d640e864f0cd627e43ea869d0e663e8c51647d98666207235dc69f16161aec541433f9f4a0cfc80a46bb950a0bc4544469f830619a40244337961620d40b1882a865329a452d866b14423e8a0c1c9250fb2060c41a83370652264c15a85a1045a19a44214337924a1f640c183350b4220d411686690d760ad442188ea8307246c0c183350fb224f40c1864f066a24fc34f884a8307060c4838337065619a464885c713e9060e43b864f120e0e4c53a866d0f9e2a0c3bc876514f611447d2818308dd21de3ec8a768c1b31dc306484590ee0cac42247d98cd2249440287d90a3e334c4ef82b510851f6647a892311ea244c327866d0f9e1b0440285c711ea1f644968335128e110c4d8c669136123d652587d913be249440286690c9e19b43e786c111ea29d42e38669150a298c4d8ca55052609f403f8fad080523d628f82b519a6210e18a8bfc8fb313e432288050b8e23d412086370c6a003c3ec805920822364418805f19a6011c13e428f851e0cd41998842851f219419b884480c70a3c03149ad8cce190425f82ef001d26ae12888d889af2e9426b88b493133a7c6da82351d1925867a88f31046a37fa4aac989042d09d603d8077016a09d24a9c7751be608cc70145f98bf22c223fccfe90ff1) (q (ReplayFast.packedGroup 6 0x15c420c801703fe08f44ad892506e20d5409f423d8ae219ec2e3841a802f005c2b88c548333169c0244017802e140c04b823d0b8e191433f86370c5a18d431c8a031012155401790490331005e03e80168bcb289c33f45b98ac61a24548459d91f222622c5c6530ba21a0a2aac64507de19e432040839a26283c04185b90411020e0418204821f1554483810f14ed155648c893d02122292291c571075913c62f78712893f143c3a0858e87870de41fd81dd0d620212191c01d1cd90c7603987b6853717941f1415d8f660f0c7ca85791eb504fe019815d045204fc50c85ff1026402c007413f856218d431680310066090c43885750b3e0ee41e3838707ae003c64e8251211604fc0e4808913160a6a0aec49f006200cc0ae84870b4a08b41588523063a2b8c4cf8ae715d62b942f086510486183c8de8251039240cc0448233010e0c8c4908aa109e22b7a18ec033045a0ac429180310aaa2f341a3808104a2422c044831d010d15562918219139e27442f083471ae228ac0404523958226a410c8b2482bb169c5dc8049129205746a1449f8cd227fa23ccd6d150511d6280838c88e3116c26f865f076e40141d18af3057910ce53c8327163910be2d38049085e214c193842e82b7056c13084d6885f169c0248cec880319b48c2864d179908063f78a6e83ff08040ff8034866f2e5c56d834716310cbe069806a860328a4540422780e60a2c1a94207850208cc657418f8c8215a4689412b81e61d2c21940bd895204ea049c02b0cca00b2030c05700a21d9a016c0610b8600b404985010c8e02f433887cf0f2604ac1c98f7d07b904ae2b2869103e22a0c095832d03f2270a05ec5c30a02191c26290050e56219c31b8393206e21f476e840080c3024c2ad8205065d00b601684790056156c0498b0b0226045432382070bee063a016c093005614042ad8669005a0f7c31b806102560e1410240618a020f7c22e845b0c6e044c08a8647062e127c11388c31fd602d405e8b7b00c100b6016855b01262c2c103c12b1b1e0812016c6470056045408984750126156c33485f7031e0c5c2fb8475040e155401680b914da0c0421787c08603162c180402d805a17dc32381fd066e00942aa842f878e325c1c84337818e40dc0b581b70c31081e23a88210226045432383bb117a00d447182270fe62d4c6c3418f82562bec102847708de095c3f9808b0ffd024e2388093107a156c01583370b3a063c0078017040e07f437582ed1939063e1ea83f50c0a148c8db858b01120d3c0fe83d7048601cc17682f3085e0a2c0408299035a063a291cffd0ab6167c5c485f70c1e362c5a789b3053e117e2cd8932866f00cc11383371b163ff42fb859e8127170428086470ab618dc31f8093161e00ac22f82270d8e287c29146c78b82024c2808b0f08be0cde00b9071040a0cda335c66b0d8e306a399c3d3204a104222ac4fb0b821154309466f8c8a19ba387c6c120260f82378c7831391084e1fe8fd304251b5e82289e68d83107c1fb8722893740bc856849b085a245c4c646bb807e019c46880d31e1911962328fe88cd71b1c58945ef8cd617bc35d823312a6124c6e346bb9bd2124c6e245ef8eea08e411b8c70882b054420a814b1ce10ab647f8e6f0bde0ab40a78dc28bdf39bc2f78daa8cd719ac2498ecb0ec237220a3c7dd028d1a7e3b687128d2f04ec7e0801b006214ba33bcac7108d0ca65e38329172d19be2e28fc28cd7254c79a464f96ea252445988ab150d0c1e0678117117a0c1a048ccbb0121127e318849e8c373d742168f6483030604775818115ee39ea30ac5c70ecd0ace33388bd056600d21d5c5c704020eac648460d8b8e154c0ff83ee8c0714343c49014847b0e9411e45e98a1e14ee29d891d1a8d16e64048fd086930d2414f44cd8cca1332279cc55002e0e4c1ea84f28b3707e40fb89f68a7b14941b241fb83f621640fc8864893f18ec31f849e8a5f1e541d883e689b32e441ca8b9c89a707b446c415d82ba2caa0fdc1fb10b513366c380f31f150d6e062860280c30d6c03044a79862408a23bc46f086511c62e0900888df00cc699408384e6020a235d1d311ce0652234c1f11ac911562e6877a88a70c5402e402b8ab600aa0f9c1f30ecd100e1ca846e87ff04ac49243a788aa21121cbc96b066a2aaa1c7c3a513290cde2ab8336867f11743e143339ffa003c21c8cfd0cf606f463e852e85a3036c2cd425588a62972095c333002a04ac12a8811137a07e419382d116ae152c60684d9113509560958333137a0cfc1998255025607e419382d11136152c30a8c0d020e2c542688b44867f11c412a812b066624d41938b3d072a19bc1c7425582560ccc00a881082570e5c238832f0b860ad40958385154a003c19c8ae882570954238832f06660ffc8c287cf0f26192c095846908d504ae8c287cf0c9604ac19383a71a722ce212ac32f066611c400a833f0806095219fc32f08e20ccc1ff851f056a005433484a704aa46dc19f44719ae60cca235c327074d11a619381f916122cc2095c7930255115619a884888a70c9c19a892e88573fdc57f4403856a147c201838486670ccc5444403a36e2a640e444019142133426c88ca86670ccc1cbc0151afd0cce1978333072e2a0a1ffc2b506e20ce480f8ca8872f46143ea85c3056a360c33b436d94ce) (ReplayFast.packedGroup 6 0x37c40588e5b1e16054c7b0853901be3d4c00482850e0233343ad8ed1221e12d41de8f5c81ab054c0d180d901a902be5198008815b00347b18df10162396c78581531ec214e406f8f53001202b435d86ab0d5e15cc2f186c11ebe0b940578a9b06c20d9c7ac835d19ee0f4a058c0b11e15082e20f8f5e82bb347468f867e816337c401c800d1ec600247b082f70d4e45040588f5b0416032405c8c8104220212058cdf1001a3d8c01c82f70d4e45047b080b907fa1a8c6408210801b02c40068f5d00123c2c052ce5b1be23d8421080c9014a057c055875b02ba3d6c0c4844504170fd41fc81ab99963d7a0c4c53112bd05760c487ca816300340048f610192037c6f880ab015a3d6c02880b1044e019c01d8e9d08fe148c047820a81633d84004800d1eba02ac0568f5b0842032435286af0bc602c4223844b07ea05720afc48d094a08fc768415d8a6242b405d8be71ebe257c078c48d130902c68568009001a02ac0568f5b01be3d4c7b08f5d1a3a347c30286071ece1ea42ba85811aee11cc4488f5e815b037c7a98df11ec23d7421080c9017600fc41180670aea1a9435791590bc602b430286070bfa3d9a056cf61215a15042468f0b01be3d4c21080c91a3a347c615844b1ebe14c40588eef00e2067c00586931ece06ac7a640ab9e16057c6f8400d801202ec68e8d1f0946083c4bc400980123d847b285371e1500267b280ad1eba003472d8f0b1be200247b08423019202943ad844507ea0fe41fe8f5f0c463d6a052c0391ec202e488791590a420bdc150814d1ec63a7407987c1091a1504046c7451eb500267b0842301923d9c7858df100123d7c1bd83f9088a03fc3ad8759011a344414d40099ece37c47858f610172002405287070eb61d5c8ac808d0f0214842f680ab0542053424680f0814b3c2c6f88f610846032405d85db04263d6c046875b088a0fd45f3408d8172443c8ac870b0b2a14842468ed1029a03c2004cdf100723c2c0d2806f1ec2108c06480b9001244643528757221e148417b8445029a3d8c1fa8e9d02ba015423f888e801b02b47ae8f651ec2037c7a98f0b001a3d7c03a808d1ece0a1430382d0811b3d7c1bd8f0b01be3d4c6f88f611eca1734052808d1eb50296211803f0d820fdc61c875b0eb203fc11c87391a2209fc1cd85f90ac102367af80751e16069406f8f531be23d8405d821b1e9a09fc052808d05a1086e0288f5f01be3d8410d8227047b09a467542279be22ff44f58f2884373d8421180c901761a9435790ad0bc635dc225808d8aea18142fe400d81be3d4c7b084230192003435286af215a178c04684450e020dd41fa86e51ecd00367b08423019202ec006844507ea325a046cf6101be3d4c3808f670846032422586050dde15d4300400d9e1637c47b0842301921d6c3ab910f011a002412686b7001a0a8477783bd091a0a8a046c0df1ea602ec13f8f4d011a0fb40198250811b037c7a9827f1e9a37c40468f60815b3d847b28423044e08f47af8387015a396c06f8df11ea60a1413f82e51ece3d343ad86e522b202360478407106e3d6c5fe808c815b3d941138df1015a0324785821b1d3a05340c287a30a41086e11e8f5f1ec2108c06483090d5e178c10d43099e1600e405c83530a4108f67b08423017208f43ad875922b21ce4688914106123d4c06f8e5b1e1637c41fc8c810072148474e835385ee0a847b184a90f810c26142827f1be23d9c7b081571eb600fc1fb808d06f215841cd82390bf108f67b080c9088a0fe41fb8e5b1eb6037c7a982850479089e7b08f650846089c72d80df1be23d4c184870105ca3d9c7af81570d823d6a184cdf11e163d8421180c90eae093435b815305423bbc4168f6285cb3d84064821b84361112126c75b0eae4564004800100cd089e1138f0a847b055c7b3423382ae3d6a118c3d31ebd089e7b281a500de3d8421180c90d7a1d5c22281dd87ea0fe40ee421182423a720eec3eb1ebd06ae2de90570b02302a0b0c1571eb904860bc817d02423bba0afc2a1029a129450a8e9c82bb37c478585210542053474e87c1091a12a40ae8f5c81e31f0474e40dd9e1637c4150814d04463a7206ac7570dc6035429c81d3054a33a2051c42101ae11143ad910f22b2354203dc09716b9018e3228df880b73d543064043917a0c22009c67b0b8e028c009857104d2106a009c0a3236e005c02d80c30c7218d4316863707ea171c12985550742350c14f82b1002609f41268c9d00862e243b8834f048606ac0314013a36e0ac403d83f504a6004c0478265001e017c1a781c9083e0374119828101e2090c47e87b506760d941bd81dd03561ae2078c5cd0c0e126430989dd02c226e2051c6350752005c2e3825302be09ec4d282110026003c64e808900be0a7c0518619067203c40ec82311ae216cc14582e482bf19ec2e385710836186400b895b0b8e08f4047825306a619ec2b8841107aa089c0af81c91a860224040834f01460f5c158832108422fd20afc15f0485089e4ad867b0ae210441ea81c90636350c0448081069e028c1eb83210e06089a1a9c67b0ae210447fe895b00b6030c80587270e9e1a542f78d4b1a9e33c45178d491a3615e406d83528bdf1c9c2f7861995da0a522f7c05b01860fd4356834e847b171c33d8571018a08f401883559b16104211ec5c70cf6))) (q (ReplayFast.packedGroup 6 0x261fe8044800737c40a6815305423a747b180f30006002425480bd0272133406283d08013000c0a98f630156053474e82a101e6034c7ae806f1dde010c004811b08ce11fc7ad8377022e013472d817d008a0ff47b04009837205e47b281a501e6034c3a28f5b00e604ec16a83030c9219842748eef0c363d9423e819708ce05e40dc8f591eba06940698433092a00dc0048377007e06e47ac80c500e2069406981df01160efc04686a700d22ff41328698811b077c79481d500660ddc7ac80710a3a122c3d6839d01de0fd42ae83ed157e1b6c7af8f5306d641f2045c73f221e147488c87ad05060fd455f8f5280e73d64777861b1a3a347c24684a10956218c039404380de054c7b180ab0006053474e82a101e6347468f8139094241440218e5b00ee0134477883b1f9e355c2d640439dde186c7ae817d01e604e4246804280df054c7b180ab0c36053474e82a101e606cc1538e5b20ee3d74151848d01e6010e3a28f5b0f661cfc8a086a31ec1000e0a98f6301563d940a68e9d054203cc06980031cb600e403782d505f20b2c3a28f5b01163d7430d804318963bba021cf65034a034c0be81551eb23d940218251006f3d341448036811712a41518eef02fa0f0c118406f8006396c0a98f6301563d940d2814d1d3a0a8407980d32362201c63480bd1dde12347ae861b02fa010e0468eef1eb200e40378f6507861ecc7af910f20da44647a6829117123d9a001c63d0c66054c7b180ab1eca06940a68e9d054203cc06980011a3a347c0268003037206cc777804318d202f4045809b0906046437b8d57090d022e30d8f5d091a01c47ac804d00ee05e403981eb006a0dd41de910f22320a0c7a98265049d01ce7ae8f4d0fc641b40088cd8808706cc777807103723d6402680771eca069407982d5059622f409a811706ea05e40048f4d05120c8401b8b3f09de3d7c1c38f5d0c362bd201bc32100e205dc190807102d206a4865851a80133d64127825304ca09a47a9836b17fa0d9c10689c10a1226fa001c04d00ee18f431980ab0542347468f80dd0f620be41658043091a12a47ac83751eba186c1de910f20da09447a64001816a02e400186331e1602b472d8df1001205e4000814d01ba3a740268306800302b472d8df101be3d4c0008f651e1606947b085370846000c06480b900e63d3401b826917fa0cbc35286ab0d5e15cc2f189d703a61c1c77782970d6d01ce0d28537084601cc13f857f0d260b442b9915903a60a941974037814a000a004c0ad1cb6037c7a98df100023d9478581a51ec2108c06480af0dce15cc8ac857f1e9a002435d8e7500ce3d6c79480370479002600180ad1cb637c406f8f531ec200047b284231e16069405785730afe3d340f5800901fa053474e804d049e022c08b40af815a396c00480df1ea600047b28f0b034a3d8429b8003019202e40e881cf06ce3d6417c80dc815b00047b28f0b1ec214dc21180c9015a11143ac9141015e021401c8df0815f02bc74e8f0b01720482056cf6107fa02b47ad40af9ec200047b28f0b0a6e108c0648041030a00347ad80ad0d660212056cf6101760fd41fc8be71ebd02960f5824e801b0ff435986a280133d840008f651e1614dc06f8f531be2032405d8ed10542089437386e30dda456424d85e30d763d743808f5b0a5216247b34001800603240008f0b007a00347ad8df100121aec3558573014a02bc72d8f0b01623bbc0bd8e9d009a000c07b80ad022d02c6056800301723de2057c0ad1e16000c05c817d1ef23bba056c179001a3d6c00180011e1600f40648df100121aec3558573014b06240e7400d801a37c201ec1a303423d642da8ed0801b3c2c0008f6101760034768803d1ec602944198f5c814b124c11f403d80063c2c6908f5d014a037c7a9800d1da206847b084210192014401e91590d2616f47a6403d80063d8411381e1138d0036000800301fa4182004c001000618f431980b91a3a347c3d882a08003000c7b0848d00123d6c0008df111a21a9435590ad205e15cc2a08f5d094612d47b18ed1015a10c47ac8eef035a04047858539048a05e464f400180123d6c0018f611be200347ae8421054203f425287c71ec60be44308f590002396a006c4a3096a1cd2004cf610012109421081611ecd002624680031ec202e40048f63094612947ae8ed1001a37c438b8ff1007900360018df102863a7407b8744801337c400481531e1500260048003015e003476840af9ec23c2c29c80c903421cec056c48d000610c466f8eee807b10c44eb8eee801b0be407e87c680133c2c7ac8df10346000472d806f091a3d840648039001a3d8c29c815300120bdc35286ab205e1af42b98341019a09148ef8eef02f2206c76840019ec2032406f8df11ea63c2c1b381a3001a3d8c110800900020352006c4a302be3d72004c53902a6205c17b40039ec200240588e5b015a3d6c05780031a3a347c2128421083e3d9c7ae8f5f095a12cc2038a8e800702bc0588e5b015a3d6c028800d1ec637c478581531ec214e406f8f530012032468e8d1f00060bdc7bd86af0c0a181c2f18f67088a1ea41fa83830b01000e057848d015a3d6c7858df100123d8405a8d1d1a3e00ec01e8e9d1e52000c7b380d91eba08fc76884b7095e04aa06cc0ad0465000e0018007000202bc246800d1ec6) (q (ReplayFast.packedGroup 6 0x131403a80011a3a347c0dd800b033e00f40d18eef1eb203ec4c387b505fe3d9c3a58577006a075424480e901d6145422c400b80ee00e47af842706f642b41df807500021af400580c71ea610f47b3831d0bb63d340398446810b01ac2928f5b00723d7c00185311ec201c60348df080d700547ae80391ebe001c74e848d094a26140428ed0802b001c2518d2108720f2c1c4806b217a0052035c06b12fa3d8403884a309d501c600185a5114501ae25184390796001c293806a80733c2c01c80411cb500e60388f0b000e3a7400180011ec2036c64b80c5086a3d9401c81a50a6e073c0bc817b01363bbc00d816e810b3fcc0a04039800600e40578f5a80e70fd45214039800e3a7403980391cb501ce0288001080e026c57783811a3e0ebc3a983c480e3102c204815c8073062c01c4041800e3a740c280399be201c40038e9d1ec20104001808507ea0fe47af83811f5200e2038cf6100063d6c3e58df080d7005427340399eca3c2c0038e9d030a14dc01c40159ec201ac1bf83d31ebe01c46f880d70a62000468e8d1f002a3f6c3ac9141011a01cc72d408d800e3a746408f0a802b01ac2ee8f6106fe0f4c7af80711c123d9c81280011a3a347c30286071ea601cc04683ad002a168c384408d89f604bc21d407386fe01444e98fc3075d01c61fa83f9075e014472d406f800e3a7400181bb036e3b447858eef02f60892035cf5b0a623d840018df1046201a6468880d0d81001e008808d0146001c7ad80691da203cc7b0807101c237c403580b080d33d846f8806f01ea3bbc0348f5d000e3d6c0018d1d1a3e02b446884250d4a3d9c8178593091a10c2037c0731dde37c478580071eb6028c7b1808d002214c4001806f0d5615cc06681731cb502c67ea8e5a80e701cc7b280a31ec612440038f5b011a004429880031e1637c403786ab0af6136c233811a80e7001c051808d00223494476811a80df00fc17b40699ec2001c7ad8421015a37c2003cf61000e3d740468003000201bc3ad915900d23d7c03980b11cb501ce203819c80df001c7ae806f00e6108400885311be2035c22283f5147101ce046811e80d3028c7b1910f00d22612037cf5d0146108404680110a6200040378381067e3d7c4188e5b01a20fe4222875b00e6443c078406f80de01ce7ae80a300e501be2338f5d01463d8c21080110a62000c24684db0ee61afc856875b130a3d7c2a184351f5230141fa8e5b01a21112003cdf11ec2001c72d806f03ba01ae00185210d5e178c3558573019602340088531088a108c7b28c9f1dde03347854007811a000c0008da1033a101c1fa8f611ebe107c6f880d7017a1d6c3ac91591a2239d4033806b1e52001c4ad826907c6055c2c6406f86fe028c7b1800301c603cc07a8ed11dde069c05a8e5b00de04a436a85e31be202f60468f6100020674008853101ae02aa05ac37f01e63b4407a8eef034e038c0518f63000601bc0948ff10d5602c62908df0814702340088d1d1a3e028c05880b51eb6015423f837f1efe1d4451c80f709f6171421d8f470a9e20e205acf61014637c40568423083e3d947998f5e81630044000808d033a13ec6d080a30162137423f81be8163023408d40a3802237c429880031a3e3d747b0842101ae02b47ad847f01620fd405184450aea1d6c8ac85211cea396c794840f09f615c43bf85ac816302b47ad80d7011a00442988003000220c451c8e5b070214847af86af07f23802056c08d002214c4001807111a22034391408d802214c40018179011a396c0c68f0b1dde067c0568f5b1ec2036c0e780af8dce45644688df0815b37c40468e5b1e160634777819f002214c400181791ec2036c0e786e722b2000468e8d1f1cea3ca43a4903681570fd4203820b0889023600881790a6202347ad8df11e163d8401cc0cb0006148401c86ab1eca15cc3a3408d82f2000c6f887cb1ec1022e1f584b8810b148406587c880d31234034403981b6000c01c85210d4e45040428a0b07ea06aa005c00100160a0c7b387b51eb101c600083f507fa067472d40119e1601c4008811a80e337c4046808b1eb6000c0bc8f6100e21f2c72d407182f2000468f818d03223bbc0528071033e092406d8003000237c401f88d1039a1a9435583610ae6073c22086bd052e0b047a940a582d61dfa046c08d002213b2046cf6300222e8c57c8f6300220bf2045c08b00224122045c08b1eba000c07980f51da23bbc046848d08623fc46f880030e2e3d82046c01101e63b440458f5d011a139c7b1408d892610ca045c0550022347468f875106fe0ebc1fa808d1dde022c7bf802f01ee03cc76880a50a9e20e4822865d09921392052c37f0006225c1e783cd1e461d547af848d083a3d9421884ef0d9a34441f282511695023600880550ea20dfc1d785c500f203d441d86ff0117004402a875106fe0ebc2e28d1d1a3e3f22037c48d09220f2c21c8f64802300447b18f6100de000c45440739ec601a4219406f8a723c2a034c48f09263d9450a8ed080233d84001801107ea01a445140119ec211fc7ad8467000622a46f8803f11a21a94353902f0a3a1eb41cc8f5d00220de47af83d31e6622d424684a91eca144c0948ed080d311fc7ad800300020ff472d804d013a31ec44e40458236045c07c83de80872bec23b400380063c2a01bc81b1ddd) (ReplayFast.packedGroup 6 0x143452840f186e20a4c80e834b01e1042678881531bed03c6065887914fa135454482490a9a182c3de87b90d9e3ef42be8a731a8e0ee478f8a4e819715d42e78abc80733dcc7c682371c49004680e822e8007209c3a1901d045e0044001901d0072292a05bc34714bd023668989e680cb3ebc6468fb88023048480e87430252000e3a18109177a407457c874300ca03c40088003179a0f64317863115ca10cc04683471649023634388fb0fca2e7438c8469155d000e078832700061d0c4da400381e21d0c80e8003021203c406580f1016e07e40328d650e3618845848743024e04ac26788e101e202dc0fc8065025a1f946b2871b0c422c24095810907b21a1c2c78339025e08147f0808c825f190c02e8fd682571d0c57c8c1c824f3cfc68980651d62014c00883d90c62313a05bc10907b21d0c57c8c3d1832312428780b71fc23e7a05bcc19187a133c46e4011802203c43a18a0880230f643168643024e004405b8d5b076a39dc08d40b7821201943a18af90255004680e8743045e04240328af90ae227340088525016e00da008c525016e0042093c743021201941ec862d15f2049c0978886802300447a082351c1904be240812b8a4a02dc75941278e8631ec2d54109869603c43a1888081e31d0c54040658e8601940958a8080cb019409583d90c5a1d0c32181e501e239dc50440f180ca04ac3a180f117b2043445b40f180ca04ac3a181e5069604bc57c80f1021222ec46f88d514d6131c7cd4109821a30045468443099e3e6a078c5a705fa0eb4456810d17fe13647c9406582560f6408386310e862be480e90050f2a0f9c07885a712ea04ec0328879066a213a078c12b0e86041c1ec8631200a0db408383d90c6204ac3a1834d15f202dc3ca9005025e049c07881090656224a078c96d129a25944b9884f0886115c078412f82560f6408386310e862be454e812f17da401419a8962825f2be43a1812b153a0434464412b824e1d0c80e8129845e000410c8826824f40745258121a03a272a08fd01d1495031e80e85a5056a031c389411986c6094c32183f5118a119471180350dd2013c735410b9306134421940fb8206105407d81450edd040e3c68ab7047208dc7444101842e052c10e40fb882a319a07cc45b057903de7818dd302a239f207acc8b0de221b2078c4cf0f0d03be5848a82808b0e94382860900a601141f440eb861a07f2074c2a51f55038e1a38d2c810b03f404240dd834e059a06dc461071503663158ba281af13f4270854481ab04fc16340d3861a1212066c571081a1462065c327164103262a68802818f341c1e0851e817b07e42b28b1705a502d675786751d79028e27f80a2816707e43c9892a81632acc30540ad8ba2127a024cc4706e1008e0cc89110332008c19a8cec8047169c0248023015a168449d894b127e1ca44a140af8bc229cc3f48d5e815b169c5b640ab862a0b9c8e8408585d604ea037c5a113d9008e2d38049063e13ec2df8645010a168433f80230c6e18d431c80130aaa040c037408589f616fc322867f00260212051c013110d02364418f408117191416c40858b8215c42d08c99009e072a03dcd8d0fd20c4a039c5a5045d01c64c789e3147607d4558400b83f6002a037c5c1082e1cbc313406b867e2542034c5030b9201ea033c10b0212293a020ca590432266201eca3f150500ee2e88cb68073086400040379d2e3aa411a8dbc802b4034045400b90de21ec0fa885e800f13ec27e83fe80070c9c56540019e16000c000800b034a3d8402080db0a6e396c00a8f5b000e0fd44188179039e00f4373400780163d8429b80db00723d7c21481a500ea001c74e8003006e061c3bb403780763b4401b803da2b23d8406d80071d3a000c62f8df0806f002c7b0853701b606940038e9d00061b9c0e7817902f600da01dc00b1ec214dc06d81a50006000401d8f5300ce18140348f67007a43b4373906303a500f60038e9d01ca00547ad800b000600f2034c0411cb600547ad80511a3a347c1458f4d1912290a033c0071d3a039400a8f5b00163d8429b80db00723d7c21481a5000611243ad875d21da15cc0a08127131a074c24682d51eba0d841a088331ade3d6201dc0071d3a039400a8f5b00163d8429b80db00723d7c21481a500ea000c0c18f67007611243ad90ed007b05044c6848d11823d7201dc0071d3a039400a8f5b00163d8429b80db034a000c14b81d302ae1b9c7ae90ed131900560058f610a6e00e47af800300e1002e01c8f5f0016107c7b0400b80ce3d9c00a8f590346002c7b18f6500723d7c03a80071d3a00046f8803b01a60bdc01e86ab051215cc369806f0a723d82033c0151eb20a440d1800b1ec600e47af8075000e3a746f8803b01a600f686882f6802b002c7b18f6500723d7c0038e9d000600047b0804101b614e472d80770f6a3d9c6f8803b00d20bdc7bd8f5b0d4a1abc30380510d1e178c7a980ab013a290c13682531e9a3ca40ec81b48017000c0038e9d1eca37c401d80d300ce1abc2f186a5016640bc8ac808500723d7c00a8f5d084e01d47b080411cb6014401e8ed101ca068409386bd001606dc0de8eef1eb20d140b2403d9eca02140208e5b00a201dc7b0806b086600547ae80391ebe109c1bd8003000e3a746f8803b01a6019c35290ad077e195c35785e322b2)))) (q (q (ReplayFast.packedGroup 6 0x1852071c003146a20642d588870826150c28240bf84be190c05f8137018a0b5c1e640bf84be190c017803104b603f41e681030c823b242d38558803f4074001801f0962197c32180e30132037c05f401f8036007c82d813681c7000c44b84b1096a097c032886d0cbe190c05f836912b60ad41388037131219fc14685fb0a8614141fa80e3046a21c474c40e39b6e36ac07f8db8817f097c08183711fd2013c51a820901fa1e82039c2ad002a010c80e8879066a19da032c65f203a190c294837f017e031421c806504be01cc065c137024d01ce23184bd01fa1a346864065864601540d840438866197c00a864300e60ac4032837f0086032c6f140658cbe407403240439b5e3a9c021898280e710cc32f8015203a01cc032c98300ca02d607c811a80e7225c4c18073079a3c8c06280b50236088c3df40b59d4236bc7538ea51d463aa40a585331ce21c3c40384ef1cf101ce06780659b5e3a9c021c1531cfd01064ae85670a5d00e60fc839505a61c6c38e86210b71005601c85a5002a0c0201cc015203a10cc0208039008601940398ff70d3501ce32180030cbe168c281836908d602d480e820506921dfc03980e3205633d425d40e38006168c281836908d608142c880d78d3e260a05ac50308c6344c62b8aa3020a0d247f640658cbe010c032895680e7140c7e88aff081e0eda021c65f0b4640743218475075a1cf40218073005e006c01884631546344c5b1858301c6035406b87fb18ae02c405a40e3806200bc001865f0c862a8c2c1846316c6168c689836904a23c64822812680e7010c32f85a308ea0eb480e80e30162039c078820500e6422c05a8fd081e3168c0718043000611d480e80f11f9e049a078c36901e2279c05240e788ea13f419e80a91fa1038e058901d01ae010c32f85a308ea0eb408480e300e602d2071c109203a197c2d1847500860dc406a80d701c61cf43bf85cb04e2066c08e801d0452039c15e84bb036e25a2073c2930b460f242c488c7036e039a084c5a308ea010c080c9e7024d038e06a85a3075a197c3218fd100e602c405a89e7021102d64c182ad18d6064407140b18b460402021c5a308ea000c80e8643016a047c06a837101620a4c02187c7043e40fc08080e6823f11ac51a867b0161010e001901d100e02d432f85a308ea190c149836901aa02c409b87c70bfe167c258810101ce010c084c769032504060fc87da81cf260c07387db0202053c0a9812d152904061d68eff1e0e3c0478286810651039e1d680e706523d1205ac65f0b464074321863b0a8e18d431e85830b0a2b3c815834b1a26260c3ed81f91a2a03dc3cd86a9064e0404149823b029a054c590872d01690406389814f020503ee6f78deb0c0e3792079cab90b3d038e08085d3171502c607e883880b703ec389403984920054219901d0b5611c401c804106962ef42ec88ad173a043426a8bcd0c062eca01cc5ab007218dc0314041950209242d187db0082016c1a585a308ea0eb42fa8a6303ce3e9a02dca7500830d2c5418643008217d41b18e77151209744fb40419506152c80e83b70726157c3c88fbd14962a2452f85d101c500562198041002a15d480e865f0b5611c402d82af03ea042401c80b11ab60af408f8f23044612f201cc0630a0600e2058c643203a15d432f80f3168616ac0948003203a201c0c9898301620dc451a825b020603dc0a78712816327a406f80b08253234c25f84bd0c823d0c7914109802a010402d857508c2047c32f85ab0c6e018c231863f0c764074238864302121b5c4868fcf07de40cc57f41098212049e1568982823f03144f483cd142d0426231901d096204dc4f48a1680b740742ba85ab08e2005c02d822d130617ec2ba901d139621c410c81091ee503ce31b867b007103c67fb8192814b10ac13e40739f8e2b62032d01d0c8639dc7e58ad9001d01062ba804108660194039809d105501ce03985750cbe029425f86371a6a20aa052c6430b4e197c001901d100e029450b813708c603f480780390c8102961b482b901aa0292039c07301e203cc15a882a81e7407427e867d0cbe285c09b846301e612e2078c07300ca169c23a83ad09763ea407884fd0cfa03ce1b88cff0c2503c6001901d06d2260c1568147066e06444aa40738aea01942d38475075a197c80e8f23079a225c04e8073017603148a5820520e202c42f384bd182a07bc2318feb13060ab40a380f1009a040419b40b1900e088c09b89910325027647e8d8e80cb197c80e8643027e0b5c51840418b82366c2818629086600e6001901d027e18b456c800f08d6130200ac575203a004401c80151b360104158401590f210cc01c834b14fa169c2ba80110cbe40743218475075a17d41b180b1013a356c1b888190c1e081406580f104461f1c0628015079a01945228a4707ee29d2078cad1134237d410c8a06819703cc2f39044813b21e42ba8433002200e42d38475069617d40588a7d075a21e42ba901d06e2206415682b90c1e201c0c9809d0036007c09b87c7018a0f340328203148d02c600183690e26344c4f38a35055900e601c8432808308645254039950615d4008800310f217ec065804106720da401c811f043217c478887a502920b72020c0cb0aea17ec008901d06e20a4c0788f730082086452d834b016229f43dc8fbd1a8e) (q (ReplayFast.packedGroup 6 0x81400a803f10f2209c80e89af140e01c40fb812506ae299204ec073002a00fc43c8a7d099e027400f82050a0640742468a41104e26bc50381250d923b8a04ec015007e21e453e8073104e123480e809d18d2046c19186d90c1202ca05cc2290e2502ce26789af11ca281c0e1874c813b005401f887914fa133c0398827091a4074156813b005e096c36482290f3901ce01f8879002a123480e840514fa133c039850309fe046c04e80b3130e34ac3648f271c46044477b40b382360ab443c409d80e6140c27f811b007e21e400a848d203a34241564073802a00fc43c840514fa133c24688570d9214946c8403f880a00fa032cd090a7d018e27d8015091a4074102825b0b46171409d87330cde01061b1829909260cea01fc04100e600fc0318827002a123417e809d00ca02cc0878e94816707d44358ead047236ea032c03f00e6010400a848d203a02cc2d289e9027a0192059c03f00820054246806305fa0274093901d045e00542468d090165027600a848d203a096c09d8126808300fc04e80410cf600542468003203a190c33980b90ad202f64c182ad1f82021432040b980c600fc0208015091a000c2378673203a344c09d8afb05fa14941568118816b260c08786c31b750106039803f00c60054246901d008234240934041802a123480e80410b460bf411780b3904e0054246809f887e1e72020c827002a123480e8041013e07e433582fd1d7d027e00a848d1d2e3a5446284cb099e2a32020c48d109a010442881f90cb60b142a58b09066a1e44227850a813b01cc01f8063104e0054246901d10ae1494009809d04be0a7c0fc884c813b1234689813b01330d941b18491053101ce01f89451306209c031809f203a005401f8503091a2904039810d151a133c29a4073840a123403982fd1d2900fe031811b013e02642818015091a209c17e821506c6215c04e803e813f005424682fd003d026608d89e704b6005c689406380c60264191809f071e014c304409f80c6026400a848d203a31a427f88270de6260c6648857135e02760fa82ba813313fc1f98015091a40747e0812680c713fc80e8015091a29040318983024a0a6442b895680c7005480e809900c6125a04cc983099e2b82039c1f913f900fe7a28015091a40746348ecd02f20d846f6803f1bfa3c0a033c12515a2373a031c3630fe9010e09d88d700361d7a00fc36300c50056413801519da007c021805b8b461f6a027c11706664112021d01d003e197402185a3002a013c02d8067021e005400f804300b619740fc804f025a1bf411d8293203a168c033811b1b5a344c039901d0cba168c027805b00ce046c0fc812d0dfa08ec2c48dbf0c0e36e2033c1f900ce041c07c86f3025a162437e823b052603ea033c45b1206322c436852f072625d402b8565205637ac3cd85890d5237bc303823a80b71694124404f804207e480e865d1206168c321898300b6013c22d8c8b10da03d44ba839320560f2439882c3017a053407b404f83f240740878929009d016e0fc8903020e046c07c845b07921cc4161804f85a61c6c3108d451261010e00a85a8800b001410280431d123a5474987111d1e3a444308676808723945038219159900de1a386c4803f0054219801f020e00dc02780430ae2015c10282570b55013e01b8107009e016c2b8846f1a15016e083804390da043a020c87500ce247c0868900806f0044083901d0086026401b829301be0ad4132804103ca030442885fb0b9e17ac4b086510c161ef43dc86cf1f7a3fbc47483190bbd01067fc840d10d900de02181070cbe407401b810f1ff221b420680b9026e03f402040378cbe0044083901d006e016c0f28879111208641628659013a1e9435082df06720dc204ec65f020e00dc0f2901d0022016c43c88890cb20b1410c837106720b7c39080b3109a169c0608fef10a102660218011020e0264389809f013a05b204fc86d19162d3204ec86b029e40b204cc107013e322c0874065855a0a3a021c8050a3216ac2e380430ece16ac80e802f0c1a1f1c09b80c50a52355c0874043820e0ab41d3404188c600c400d804110d900de22d903110d9007e80e822f0866197c00a901d0c86010c00f80b504be00dc04c809d205612fc07e8064813b256c2318073800601cc80e865f016a049a04cc037203a197c05a8103013240ac31d810304be027415a8804813b037c2d582bf110e171c20683ee8133037c80e865f016a006c231809909720ad43d4898310e23a1c6df81531d8100de80e865f016a097c5188643013a032c0738037005e156407140e7a03a197c05a825f013a032c07885c704f635a401bc0e7006e22e440d8ad2806f19dc15681bb006e150c4a040f18b4e407432f80b504be027406586431d9227a407384631546038c25c88070ace22e412f8d590a5619bc55d893a81cf40ac09b8171055a22e433b40cba03a1fc432f80b51462190c05f85a70ad2038c0ff89e90195038e23188f0817f081415a85aa813b407432f80b5020602fc25d84b90c7e027205fd01d0a5a0dc204ec6430cbe407400180b504be01942318073946a0dc2032c18f2055007e219865f002a407400f80cf02360f34791845b1569007e00a843300ca010c32f886d00e612c425a801f203a02fc44b825f0c86038c017803101fa027432085ab0ad2) (ReplayFast.packedGroup 6 0xb0c22d80410a023ad406c8107233e00ec5538a8705a61c6c34e824b1eda1f8201dc6710f9e1c641698a7d15060924554803a807f3eec64b8437007d010600f80190c7a00bc51b802904c20b3422d811702ea21b41ee84c5008601042cc404381560dca020c29313c2010433887d50d3a242c2dd82f10be6244c5414041954e06044bd894f12de25dc30b8966805f007c0178c7b05ce2062017c1991249007e00f802900320b34165845b09be0104627886c803f00a400f8639009100a600c82cd059600bc014401f8596007c0f8820900821314028889e805f13fc2e48419008632e401a8117070e2002014c019059a0b2c22d80431972045c017869a8033011416582cd003201dc01a837f0052011416582cd003201dc01a8639048211bc1cf85b1056e0e1404d4049870a16c200cc6670092116c02282cb059a006401a837f097e0bac0318065090a16c200cc06505960b34024804f0031019616585c70ae21d9a031c2cb093a15c4165849d008a0822027c45b09fe17240358ee715f61d9a024c6470c7211ec02284df08fe066c1658049009e19fa028c2550d962442027c2cb160901263b385c9003d0116165804300aa015c0288061008219f426f819b003d010e22d85c9012a048c02987668083116c445867d0a020184436848303e500fe16582cd006a0f1c17d8af0805f0b34054887f206500a6333845b09be1754242401f87fe227a00dc89f0fa2467a000c3ff062e006c0008f151dfa376478b8e57046a0fec4ea401b83820712008c1330062006c014802f0cce00441d9897505b62a8c0d883330c8e04cc3338aa309fe0b8423182cd1fd90046322801b026600c4014802f0cce1be455181b111a6013a006c551072100161158ad71161000e002865d0022161480e8003001a018c0048015091a0bf43218363017900464c18015091a407400285a30022344c09d800d05590046004882700c6005424682fd0a4a027a006c015091a018c004800505fa168c00f8827203a046c1b1808d001a06447e7804d0efe00bc4b880b8801b00440068982802300240028015091a018c17e83630cba40743218585208a047400e8228801b002400285a3011a0054246901d18d2007c03183ad05fa209c56880670efa2b6a002c00900c6007c4138015203a00140068011151a260c58087630e3e2b845de865b058a0aaa008c0050492004480e8015104e007c0318009000a003424682fd13060b1432d848d024a00fc10c82e30e421c9462086251fde2e7a01fc5d9173a3b840868c691d79004600a801f00c600240028121001b123417e8a7d1502092455485e91511002e0fc8bee800b169c004801f075a002400f8827002a123480e800b130e31a409d804311ae00bc00d8031110a0284087822d079e0012005c015091a018c00482fd104e407400588790022341c68980bf13ce1b0c0068dce802321e400a848d00c6002417e8827203a031c0228ecd001b0494525400b8012002c689810080170054246806300120bf4413901d018e123417e89830fb6166c766812513b50026008800b189a1174004901d002a12342808a4100c6007c413800d0b4a0fc401f8983016226ba01fc52514fa1b2454f8fb71f6a2aa44f8400d801200440058c4d0e56045439e88db203a08bc62c86370fda41c4133826b014a0dc2005c011203a005424685011482002c2d1856d204a01043f6400ba03a002c00f806480170044006801f0b46006445780030ce6002480e8015091a14045208063104e190c00587ed0a4a0262005c9750f060b3c33c803f121a1dac005400d8012004480e8015091a14045208827204a010427887ed0c220a72005ca070e2a002c2678066801300442808009001a15c41ef400d8012004431b856f0fd9002600885010c8608142378049189a1cac31b8ef10fda09cc137801f07e2018c00a848d001a149403883cb083a0022038c0090b2e107c2138fb0801b018c00a848d087d00260088467104e003403880091c423dbc11b8f88801305e400440719cba369411b8e60801b38647b582371f0d0026068800d00120de4522404988de007c53840118022007c02480570ae21e3a024c01100e600542468003203a190c33980490ad201c463491bb01324112038c015091a407403889828093407400a848d0022260c3798697055900464c18011002a123480e804900e30f9c7e082ac809301cc00a848d203a31a40248063104e26bc0fc805b00e2169c2fd843f10e22c444e54071802a123480e8c69104e01cc02489af00e207e4031866b0f3a133c1cb407186464074114404980c60054246901d14fa1b242678ee3024a24040e18f26802340740018015091a004409386730109004680e801f000600441b480d50c86033c2408c850dbd004600f901d009201c400840498092035c4134049802a123480e8048810b3f0463480850d2e159c4ae407380c60054246852480e3168c032c7830451018e070834b002a123480e80631a12150a031c11b024d00fe4d78982803f407400a848d003e13ec032807300c600fc43c8827199226bc3378045934627da00fc015091a407404e8d09007e21e4156801f0a0613fc08d401f802a00fc43c8a7d099e01c400f8045023501c601f8a7d002a123480e809d1a1201cc01f8879002a407403889f513e60df4500407180e6))) (q (ReplayFast.packedGroup 6 0x187430f85631aaa100a00cc675000500561938b1e80231a246bc400f821619c2006c0110a020654007800d070a00542e385b0802b1fb4007c0110002116c00a84dd08fe005431680191606003c62a8ad480330c6c0438179077212a42518ffd07ae0a6436e80dd0dc20d3c03683e0802b18b456c800f2362452c25e834b19f90036280800108b6123426f865f1ff2005415e800d06b23ff4007400d8a020032008c5010022063400c83b7004e003200cc011031a044c08a80790002116c323801f0032198c479802103fa161c16781e103da09ec2e3803b1615008600f83731615006600c85ae803f000418a40198022044c0008019061e1ad200cc2b512b100460008b0b002214047fc8ff700fd00462808ff90002191c01d831503fa31e2006c7f5110e0e32004d1d504f900060008019002207c40008009001a199c22d8647003e2ddc7f4802100ae014c6c9886d1d6a19f401485b1056a094437d4029898a151c48a8c0d0661008622d8647003e000433387850021007e00880010012199c22d86350cf6007c010803f00823bc41ee40218022116c33d800103fa008477882ed1dda0f72010c01108b619ec00f800d001200040148031006618d433c86670b3e4714128882f04f22c541ee83c506160082014c45b0c6a191c01a80411b1600a426e89ad03f9010631a866703fa00fc17682f3121100fe2cf85f70b6100d633d86350cce116c13083dd07be00a40fe8ef10b3e17dc66740298cce1fcc6c58cfd1a7e008601f8980803f008433d801105aa116c24683b9078e0f247fe87f3003e09841ee83df19fa28f425480c321ba0a641eb81fd06ca021c176842901da00d200fc45b002219ec6c9800107621fcc7fe83b900420b54246801f19fa00a417484a905320f5c12f81fd06ca039403a82ed035e10a401ac259056232741348cb50392433c8a9402988b6199c25e81330081007e26e84048023000400482d50022359c33c825306c200ec13b91b705620a7c0e4820705024584867904e802300040048ca1003e003422d8647136e00440008009006a09ec13b803b0fea00a43d38eb480770ad42d84035803e116c323844d04a1007e0008019801216b2008c0110b86000400485b080230064022804300760044024804d001a2ddc00085590792116c3238a8b006a044c333801f09fe0d52026c03b001a010c5bb80450c8e155c3f585e6809300ec333804308b6191c3f584be808b0034021803b0cce191c3f580da808700ec00882610002002416a845b091a19ec14f831b05320f7c025804300660dd43b38b070186021c5c180ed0d9a122c0eb81d9014e0ac2021c1fd08b6010c0228fe3001e0bb41238c9d0c2616c2022c29903fa199c22d84c317ee0d947fe81af001e1a2c1768c9d0391010e14c81fd0cce0b5424685750086130c7fe800f05da28f41588c9d010e075c0e4828120fd010e31a866709463f8c00782ed19fe167a008ca8b00020034333845b08fe12fc47b837f08723c8c1d880110fe6101467e401188b6191c5bb8a930776004201dca8b00020034333845b0c8e04cc01d847f00aa01043a583b1006a07b43fe802e808300fc1c08b62803f007c0f9403f83fa28d4007403b807604540048041007e0c5c15a8c90807f04cc01d811508b6313425484a5008228d41798a8b00020024006825304fa2c1c01f80c306760d94158808103920a5430c842d051a056201fc647007d01060998a8b00020024006845b0c8e07f401fca930b5900ee4538019803a0062014c3ff1229006602687668003006401485c7151600ec0998241000228d400483171032324201dc00d00322ddc469803b08f6221a01dc00d00322ddc01485c70002154c004831702c63242014c00d003215a45bb4001801a00645bb85510aa6116c04580090cce191c1548133005213e427f8501026200ec159824103fe0eac115803f009a31ec000403f801a00645bb855308b6022c00485510c8e199c1548133005213fc01d82b3075607fc280809118f6193a01dc5c7151615ac4104029910e006600c8009085e16ba00cc01909ba18d40098009001a199c22d848d0aea07f4014807d07e20e1c7dd8c9710fe130c05d843705e603ca014c1fd05aa003c02f82ef05da011c14c82b103920a040148c9b147a1834043825120fe076c044402983fa003c17682b100be011c0e4828105de0a6403a82d504be039430c90cf22a61a2c214830b06c9006633d86350026003422d864707be0e8c6d4800f003207f44d682ef079223dc2a28cfc8033116c32381fd001e18d401d4009801a116c32384df003200241d283a3005218d424285a31b52003c01dc9ad05de1bd2014c0090b8e006426f800d08b62ddc045856b15160dba004c0291ff2137c22d888b003200bc00484850076025c013403b8cce0a1a004c0291ff2006426f845b1116003401780090cce191c3a58d351c8e09d446181ed0ffa1b7a017c011022d00a600c84df001a199c22d86470cfa19ec27f850109022ddc3a58029089a018429740298ab21fe400fc01d09a5006626f800d08b6386c1db82f510da19f433d8b770646078c0f9400d8c7a0b3400c801f146e00341db84df022e21b2006c63d0032007c2e38a3700520b3431c802f0b5e00ec7b488cf078e00fc006403b803e006431e85c707de00bc0f8802904c2) (q (ReplayFast.packedGroup 6 0x1c0008b0b00061384219898309c6467c002864309fa40dc58d8b1f01d6145c2368ac080132a240038001001210cc27080031a5100260048a4b005e297c4c182c909ee29ea004c001000e001445f8a6f14be203c0759046800f003c000800701d62c2a003c007000a1fb46ba40078e1a467c3f38011002a004441580070fb6000400583271aea003400184c5164e209c2798008801b002c12480111056001c3ed832d001a0072005c00b0b4a0002008c82b1a4e002c00387db000229bc00185a5098a297c12480110656241c0348a82800f001c18085a3000100461d68010801f0004005805b1aea2c2c00080030026137c413800f03f2156c32180170cf6020c14f401780022c2c001800f0026137c002877f0a060004585882703f2000c262832716362c7c7ec8b1880270004585800f1306000c002843309ce004c3f6843f0a79004e48589cb066a04944a58357124d003e4c18b0b0002000c5448a7d1496003c26f843306fa297a008c1e900262232007c001161629f4525800f14ee2a2400184c5005e004453d859d03d213cc415401194fa260c483810f0236070c740400f80320002006c06916e5002e18080079aea002c003882b001a31ec585400d80020c34585400b800e15d4415919f000209242fd8871104e003c186800b065a001c00085751056467c2fd88710492003c18680050486411c5b9800d0039003e00080050486411c2d5801700363e72003c575001e17ec4388243000a00046b08001000a411c008800f0492467c003801d0fda007c5c98b8d171e29d45c5854d0a1a11443d78d46803f000400184c50aea21c4124919f003e2ed45df850d179e14ea00fc2490a9a007c5d88263104d007e2a68617019229f454687ab08a21b4200ecb7316de2dc430b8b6a800f001c8cf40118aea003c4388249233e00140008ae7001a2b6c008904715c2185c56f401196c20352007d19f0002004456f800f0a0e143428b8ae109ea10ca007c001000a20ac0088adf233e003c2f085750b4e1f6c2a4822f0ca22d9442a83db008e366c56d4011a33e003c2f080010aea20ac41385a70fb6001411782190f3e02bc158807b056a2dbc823850d16e1003e00085751056209c2d387db045e2b9c5da821905620e145cf845110822a0a006c249233e20ac00b80690fb5002e53782010bad001e1a186c5104d001658580010006001c00785c70b922a0c5c987db104e00142718b9f001a260a002c0010cf219f40078d350492171c3ed80070b92002c4138a8303f22e4c0018bbf088619d479e826f207e0012007c00706a10036086801e800f19f433c8001001a001c1248d351029001e006800b0cfa19e400080070fb6276444385a30fbe00344138037001d001e006800b103e181400680110b92209c1938a89005e195418280070025004640a800d8002003412485a50002000c005800d0492209c33e86791a6a169c1028675045e18445fe400f8cf219f44438a2c801b2cb452f800d0fb619e433e888710b900360058ac1104e152c2e88655001e003419c868513360c143f281f90f2641ac53a85b70d21003e2e885c90b362c243c987bb1f662832006c82700020034007854b0ba2000c44a8b8503d2138c531400f94ea0f6c53d400d8ba235143c987bb0c160a4c1b8400b904e20ac2e387db000219e433e8d350b92001c23c82490002000c2628009064e2a240098a7d062202b40f480d3086500261248a5f165a00a400540078002000c26284e109c610cc23c854b000e351419387991636004458c40078002000c2628a75064a29da000c001000e35d2000cb6d000200ac00787cf0f262a245e8802d1611001e004800116da00ac00787cf0f2611e4584869100960e4c32587d50d3a41ac4158a4914ea07a45f2800d000e09240128637070900260008b6d08f2152c32581c7104d000623c8d7516da002441587db002e2c2c0008249233e46143ea869d1eda006e01483270027008453e40098fb6004c5b68a83004609244138a8901d2002453740138fb60c9c593802304922c2c004cb6d05e2467a003c00f0f9e1e4c34883930f9a3ef43ea869d20d6119c13084330012001c12440098d2217447b6858b094d001e0038982800b36047c140018046171c3228afd056a00cc2d381990c260014004801b0ffe179428280010025006e2e382b500dd004e2e6843f003500262e382b50c2600244d3808f171214642b88412801300cc57e80050ffe2062002c5c7056a184c2e68033033216842d380230c8a02ec0048013014619fc0668005003a009c5d1881905de00c200ec05d06722db47df817e80132714128801d01360022019c5c7056a184c2d0835b0b4e0d7c2294031823602d4413400f801e00c4000882a8063461426b8670805f02dc54440298e5a2c82003c029005e001c0188a891506461432587cf007a0e4c22f803307fe024c0f44033a0d6152c22a8937056a2412003c029005e001c019802d08021f3c5448a7715062a043fb85e114ea17043bd403388021f347de87cf0f2600c45448a8315021a446c6839304c210cc28b8a7a806300a4016c1f9104d00a6014802d0f9e1002017c02f0ab60162017c1f1005b199401487cf230a19c408584d702b600b458a8511005d00a63c980ef161235b2013c4eb000213b2010caa91509007e1ca81f90072) (ReplayFast.packedGroup 0 0x483271aea)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok43201 : (runProg 6 (evenMask 217) (s43201,get4 s43201 0) p43201).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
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
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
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
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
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
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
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
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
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
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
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
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h3 h28 h30 h36 h64 h68 h76 h80 h84 h87 h90 h93 h100 h104 h109 h116 h117 h127 h128
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u94 := (R u30 Z1500 30)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have good : Claims4 f s43201 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4224 u109 109),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z909,(R (R Z5207 u90 90) u127 127),Z909,Z909⟩,⟨(R (R Z1949 u46 46) u54 54),Z5780,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R (R Z2876 u87 87) u127 127),(R (R Z6829 u28 28) u68 68),(R (R Z2876 u87 87) u127 127),(R (R Z2876 u87 87) u127 127)⟩⟩,⟨⟨Z267,(R (R Z4796 u76 76) u90 90),Z267,Z267⟩,⟨(R u7 Z1135 7),(R (R (R Z5358 u36 36) u90 90) u100 100),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2180,Z6056,Z2180,Z2180⟩,⟨Z3231,(R (R Z7072 u28 28) u80 80),Z3231,Z3231⟩⟩,⟨⟨(R u65 Z430 65),(R Z4937 u90 90),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1388,(R Z5499 u117 117),Z1388,Z1388⟩,⟨(R u126 Z2393 126),(R Z6340 u80 80),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3517,(R Z7403 u80 80),Z3517,Z3517⟩⟩,⟨⟨Z657,(R (R Z5059 u84 84) u93 93),Z657,Z657⟩,⟨(R u65 Z1692 65),(R Z5643 u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u116 Z2640 116),Z6652,(R u116 Z2640 116),(R u116 Z2640 116)⟩,⟨Z3750,(R Z7691 u28 28),Z3750,Z3750⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z4414 u93 93),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z941 u3 3),Z5238,(R Z941 u3 3),(R Z941 u3 3)⟩,⟨(R u7 Z1984 7),(R Z5815 u127 127),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z6875 u68 68) u104 104),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z298,(R Z4836 u76 76),Z298,Z298⟩,⟨Z1198,(R (R Z5390 u90 90) u109 109),Z1198,Z1198⟩,⟨Z2219,Z6128,Z2219,Z2219⟩,⟨Z3339,Z7099,Z3339,Z3339⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R Z4958 u109 109),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨Z1461,(R (R (R Z5525 u36 36) u93 93) u100 100),Z1461,Z1461⟩,⟨Z2426,Z6416,Z2426,Z2426⟩,⟨Z3574,(R Z7475 u80 80),Z3574,Z3574⟩⟩,⟨⟨(R u7 Z710 7),(R Z5091 u84 84),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1744,(R (R Z5669 u36 36) u100 100),Z1744,Z1744⟩,⟨(R u116 Z2693 116),(R (R Z6726 u68 68) u104 104),(R u116 Z2693 116),(R u116 Z2693 116)⟩,⟨Z3787,(R Z7765 u28 28),Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4720 u117 117) u127 127),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1032,(R Z5306 u127 127),Z1032,Z1032⟩,⟨Z2038,Z5845,Z2038,Z2038⟩,⟨(R u121 Z2964 121),Z6897,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4866 u76 76),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R Z1233 u84 84) u87 87),(R (R (R Z5419 u36 36) u93 93) u100 100),(R (R Z1233 u84 84) u87 87),(R (R Z1233 u84 84) u87 87)⟩,⟨Z2240,Z6200,Z2240,Z2240⟩,⟨Z3385,Z7169,Z3385,Z3385⟩⟩,⟨⟨Z547,(R (R Z4995 u36 36) u100 100),Z547,Z547⟩,⟨Z1558,(R Z5552 u93 93),Z1558,Z1558⟩,⟨(R (R (R Z2504 u80 80) u104 104) u128 128),Z6484,(R (R (R Z2504 u80 80) u104 104) u128 128),(R (R (R Z2504 u80 80) u104 104) u128 128)⟩,⟨Z3645,(R Z7528 u28 28),Z3645,Z3645⟩⟩,⟨⟨Z770,(R (R Z5119 u84 84) u109 109),Z770,Z770⟩,⟨(R (R Z1789 u3 3) u36 36),(R (R Z5690 u36 36) u100 100),(R (R Z1789 u3 3) u36 36),(R (R Z1789 u3 3) u36 36)⟩,⟨(R u126 Z2812 126),(R Z6748 u68 68),(R u126 Z2812 126),(R u126 Z2812 126)⟩,Z3830⟩⟩,⟨⟨⟨Z155,(R (R (R Z4764 u76 76) u84 84) u117 117),Z155,Z155⟩,⟨(R u30 Z1093 30),(R (R Z5331 u90 90) u93 93),(R u30 Z1093 30),(R u30 Z1093 30)⟩,⟨(R u121 Z2123 121),(R (R Z5992 u28 28) u68 68),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z3048 121),Z6989,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R (R (R Z386 u68 68) u80 80) u104 104),(R (R Z4897 u76 76) u127 127),(R (R (R Z386 u68 68) u80 80) u104 104),(R (R (R Z386 u68 68) u80 80) u104 104)⟩,⟨(R Z1364 u28 28),(R (R Z5447 u36 36) u100 100),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2274,Z6272,Z2274,Z2274⟩,⟨Z3449,(R Z7283 u104 104),Z3449,Z3449⟩⟩,⟨⟨Z615,(R Z5021 u109 109),Z615,Z615⟩,⟨Z1606,(R (R Z5581 u93 93) u117 117),Z1606,Z1606⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R Z6560 u28 28),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3696,(R (R Z7592 u28 28) u104 104),Z3696,Z3696⟩⟩,⟨⟨(R u65 Z845 65),(R Z5172 u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1893,(R Z5729 u109 109),Z1893,Z1893⟩,⟨Z2836,(R (R (R Z6788 u68 68) u80 80) u104 104),Z2836,Z2836⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4306 u90 90),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z5221 u127 127),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1959,(R Z5791 u109 109),Z1959,Z1959⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z6843 u28 28) u68 68) u104 104),(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z271,(R Z4803 u76 76),Z271,Z271⟩,⟨(R u7 Z1143 7),(R (R (R (R Z5362 u36 36) u90 90) u100 100) u127 127),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2187,Z6072,Z2187,Z2187⟩,⟨Z3317,Z7082,Z3317,Z3317⟩⟩,⟨⟨Z452,(R Z4943 u90 90),Z452,Z452⟩,⟨Z1392,(R (R Z5505 u117 117) u127 127),Z1392,Z1392⟩,⟨Z2402,Z6360,Z2402,Z2402⟩,⟨Z3524,(R Z7412 u80 80),Z3524,Z3524⟩⟩,⟨⟨(R u30 Z666 30),(R Z5066 u84 84),(R u30 Z666 30),(R u30 Z666 30)⟩,⟨(R u65 Z1700 65),(R Z5651 u127 127),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u116 Z2645 116),Z6672,(R u116 Z2645 116),(R u116 Z2645 116)⟩,⟨Z3759,(R Z7724 u104 104),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4488 u36 36) u100 100),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z964 u84 84) u87 87),(R (R Z5253 u36 36) u100 100),(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,⟨(R u7 Z1992 7),(R Z5820 u109 109),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2952 121),Z6885,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u7 Z308 7),(R (R (R Z4842 u36 36) u76 76) u100 100),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1203,(R (R (R Z5396 u90 90) u109 109) u127 127),Z1203,Z1203⟩,⟨Z2224,Z6144,Z2224,Z2224⟩,⟨Z3353,Z7104,Z3353,Z3353⟩⟩,⟨⟨(R Z515 u3 3),(R Z4970 u93 93),(R Z515 u3 3),(R Z515 u3 3)⟩,⟨(R u62 (R u30 Z1509 30) 62),(R (R (R Z5529 u36 36) u93 93) u100 100),(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨(R (R Z2450 u109 109) u127 127),(R Z6432 u104 104),(R (R Z2450 u109 109) u127 127),(R (R Z2450 u109 109) u127 127)⟩,⟨Z3608,(R Z7491 u28 28),Z3608,Z3608⟩⟩,⟨⟨(R u7 Z719 7),(R (R (R (R Z5103 u36 36) u84 84) u93 93) u100 100),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1757,(R (R Z5673 u36 36) u100 100),Z1757,Z1757⟩,⟨(R u116 (R Z2714 u84 84) 116),(R Z6732 u68 68),(R u116 (R Z2714 u84 84) 116),(R u116 (R Z2714 u84 84) 116)⟩,⟨Z3803,Z7812,Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4737 u76 76) u93 93),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1047,(R (R Z5313 u90 90) u93 93),Z1047,Z1047⟩,⟨Z2054,(R Z5856 u127 127),Z2054,Z2054⟩,⟨Z3018,Z6911,Z3018,Z3018⟩⟩,⟨⟨Z334,(R Z4871 u76 76),Z334,Z334⟩,⟨(R u57 Z1248 57),(R Z5424 u93 93),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2245,Z6220,Z2245,Z2245⟩,⟨Z3413,Z7202,Z3413,Z3413⟩⟩,⟨⟨Z553,(R (R Z5000 u36 36) u100 100),Z553,Z553⟩,⟨Z1568,(R (R Z5561 u93 93) u109 109),Z1568,Z1568⟩,⟨(R u57 Z2509 57),Z6504,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3661,Z7561,Z3661,Z3661⟩⟩,⟨⟨Z776,(R (R (R (R Z5130 u36 36) u84 84) u100 100) u109 109),Z776,Z776⟩,⟨Z1808,(R (R (R Z5698 u36 36) u100 100) u117 117),Z1808,Z1808⟩,⟨(R u126 Z2818 126),(R Z6753 u68 68),(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z3840⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u36 36),(R (R (R Z4772 u36 36) u76 76) u100 100),(R (R Z164 u3 3) u36 36),(R (R Z164 u3 3) u36 36)⟩,⟨Z1108,(R (R (R Z5336 u90 90) u93 93) u117 117),Z1108,Z1108⟩,⟨Z2145,(R Z6008 u68 68),Z2145,Z2145⟩,⟨Z3071,(R Z6997 u28 28),Z3071,Z3071⟩⟩,⟨⟨(R u1 Z395 1),(R (R Z4907 u84 84) u93 93),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1369,(R (R Z5452 u36 36) u100 100),Z1369,Z1369⟩,⟨(R (R Z2292 u76 76) u100 100),Z6292,(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,⟨Z3472,(R Z7294 u80 80),Z3472,Z3472⟩⟩,⟨⟨Z623,(R (R Z5035 u109 109) u127 127),Z623,Z623⟩,⟨Z1637,(R (R Z5585 u93 93) u127 127),Z1637,Z1637⟩,⟨(R u116 Z2590 116),Z6580,(R u116 Z2590 116),(R u116 Z2590 116)⟩,⟨Z3713,Z7601,Z3713,Z3713⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z5186 u84 84) u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R Z1918 u109 109) u117 117),(R Z5748 u117 117),(R (R Z1918 u109 109) u117 117),(R (R Z1918 u109 109) u117 117)⟩,⟨Z2840,(R Z6799 u68 68),Z2840,Z2840⟩,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z4374 u36 36) u93 93) u100 100),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z919,(R Z5225 u93 93),Z919,Z919⟩,⟨(R Z1971 u104 104),Z5797,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u116 Z2917 116),(R Z6852 u68 68),(R u116 Z2917 116),(R u116 Z2917 116)⟩⟩,⟨⟨Z290,(R (R Z4819 u76 76) u93 93),Z290,Z290⟩,⟨(R u7 Z1149 7),(R Z5377 u90 90),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2196,Z6092,Z2196,Z2196⟩,⟨Z3321,Z7088,Z3321,Z3321⟩⟩,⟨⟨Z461,(R (R Z4948 u90 90) u117 117),Z461,Z461⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5516 u93 93),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2408,Z6380,Z2408,Z2408⟩,⟨Z3547,(R Z7422 u80 80),Z3547,Z3547⟩⟩,⟨⟨Z696,(R (R (R Z5074 u84 84) u90 90) u93 93),Z696,Z696⟩,⟨Z1706,(R (R Z5658 u36 36) u100 100),Z1706,Z1706⟩,⟨(R u116 Z2649 116),Z6692,(R u116 Z2649 116),(R u116 Z2649 116)⟩,⟨Z3775,(R (R Z7743 u28 28) u104 104),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4624 u109 109),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z969 u87 87),(R Z5287 u109 109),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R u7 Z1997 7),(R (R Z5828 u109 109) u117 117),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2956 121),Z6889,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z316 7),(R (R (R Z4846 u36 36) u76 76) u100 100),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1208,(R (R Z5407 u90 90) u127 127),Z1208,Z1208⟩,⟨Z2230,Z6168,Z2230,Z2230⟩,⟨Z3372,(R Z7133 u28 28),Z3372,Z3372⟩⟩,⟨⟨Z531,(R (R Z4975 u93 93) u117 117),Z531,Z531⟩,⟨(R u62 (R u30 Z1516 30) 62),(R (R Z5538 u93 93) u117 117),(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨Z2454,Z6452,Z2454,Z2454⟩,⟨Z3613,Z7511,Z3613,Z3613⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z5108 u84 84) u93 93),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1761 u100 100),(R (R (R Z5680 u36 36) u100 100) u109 109),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u116 (R (R Z2718 u84 84) u100 100) 116),(R Z6737 u68 68),(R u116 (R (R Z2718 u84 84) u100 100) 116),(R u116 (R (R Z2718 u84 84) u100 100) 116)⟩,⟨Z3821,(R Z7824 u104 104),Z3821,Z3821⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4747 u76 76) u117 117),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R (R Z1075 u87 87) u93 93) u117 117),(R (R Z5319 u90 90) u109 109),(R (R (R Z1075 u87 87) u93 93) u117 117),(R (R (R Z1075 u87 87) u93 93) u117 117)⟩,⟨(R u57 Z2089 57),(R Z5960 u68 68),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3029 57),(R Z6927 u104 104),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u7 Z338 7),(R (R (R Z4882 u76 76) u109 109) u127 127),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u30 Z1305 30),(R (R Z5430 u93 93) u127 127),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨Z2252,Z6240,Z2252,Z2252⟩,⟨Z3427,(R Z7217 u28 28),Z3427,Z3427⟩⟩,⟨⟨Z561,(R Z5011 u127 127),Z561,Z561⟩,⟨Z1578,(R Z5567 u93 93),Z1578,Z1578⟩,⟨(R u121 Z2541 121),Z6520,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3670,Z7577,Z3670,Z3670⟩⟩,⟨⟨Z782,(R (R (R (R Z5137 u36 36) u84 84) u100 100) u127 127),Z782,Z782⟩,⟨(R Z1816 u100 100),(R (R (R (R Z5704 u36 36) u100 100) u117 117) u127 127),(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨Z2827,(R (R Z6764 u68 68) u80 80),Z2827,Z2827⟩,Z3860⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4782 u76 76),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1118,(R Z5346 u90 90),Z1118,Z1118⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z6028 u68 68),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),Z7040,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4921 u90 90),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1374,(R Z5463 u127 127),Z1374,Z1374⟩,⟨Z2313,(R Z6308 u80 80),Z2313,Z2313⟩,⟨Z3498,Z7339,Z3498,Z3498⟩⟩,⟨⟨(R Z647 u109 109),(R Z5047 u117 117),(R Z647 u109 109),(R Z647 u109 109)⟩,⟨(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R Z5591 u36 36) u100 100),(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R (R Z1656 u80 80) u94 94) u128 128)⟩,⟨(R u116 Z2602 116),Z6600,(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3722,Z7627,Z3722,Z3722⟩⟩,⟨⟨Z864,(R (R Z5191 u84 84) u127 127),Z864,Z864⟩,⟨(R (R Z1922 u109 109) u117 117),(R Z5760 u127 127),(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,⟨Z2849,(R (R Z6808 u28 28) u68 68),Z2849,Z2849⟩,(R Z4060 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4403 u93 93),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z926,(R Z5230 u93 93),Z926,Z926⟩,⟨Z1975,Z5802,Z1975,Z1975⟩,⟨(R u57 Z2941 57),(R Z6860 u68 68),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z294,(R (R Z4824 u76 76) u93 93),Z294,Z294⟩,⟨Z1193,(R (R Z5382 u90 90) u109 109),Z1193,Z1193⟩,⟨Z2206,(R Z6112 u80 80),Z2206,Z2206⟩,⟨Z3328,Z7094,Z3328,Z3328⟩⟩,⟨⟨(R Z488 u76 76),(R Z4952 u93 93),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u30 Z1449 30),(R (R (R Z5521 u36 36) u93 93) u100 100),(R u30 Z1449 30),(R u30 Z1449 30)⟩,⟨Z2417,Z6404,Z2417,Z2417⟩,⟨Z3564,(R (R Z7449 u28 28) u80 80),Z3564,Z3564⟩⟩,⟨⟨(R Z703 u94 94),(R (R Z5085 u84 84) u90 90),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R Z1734 u36 36),(R (R Z5663 u36 36) u100 100),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2657,(R Z6715 u68 68),Z2657,Z2657⟩,⟨Z3782,(R Z7755 u28 28),Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4646 u109 109) u127 127),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z982,Z5296,Z982,Z982⟩,⟨(R u71 Z2021 71),(R (R (R Z5834 u109 109) u117 117) u127 127),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z2960 121),Z6893,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4862 u76 76),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1228,(R (R (R Z5414 u90 90) u117 117) u127 127),Z1228,Z1228⟩,⟨Z2236,Z6184,Z2236,Z2236⟩,⟨Z3378,(R Z7147 u104 104),Z3378,Z3378⟩⟩,⟨⟨(R Z541 u76 76),Z4989,(R Z541 u76 76),(R Z541 u76 76)⟩,⟨Z1553,(R (R Z5547 u93 93) u117 117),Z1553,Z1553⟩,⟨Z2472,Z6468,Z2472,Z2472⟩,⟨Z3635,(R Z7522 u28 28),Z3635,Z3635⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z5112 u84 84) u93 93),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1765,(R (R (R Z5685 u36 36) u100 100) u109 109),Z1765,Z1765⟩,⟨(R (R Z2741 u54 54) u61 61),(R (R Z6743 u68 68) u104 104),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3826,(R Z7845 u104 104),Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4751 u76 76) u84 84),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1079,(R Z5324 u90 90),Z1079,Z1079⟩,⟨(R u57 Z2099 57),(R Z5976 u68 68),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u57 Z3033 57),(R (R Z6941 u80 80) u104 104),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4887 u76 76),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1358,(R Z5442 u127 127),Z1358,Z1358⟩,⟨Z2261,(R Z6256 u28 28),Z2261,Z2261⟩,⟨Z3443,Z7261,Z3443,Z3443⟩⟩,⟨⟨Z605,Z5016,Z605,Z605⟩,⟨(R (R (R Z1601 u87 87) u93 93) u127 127),(R (R Z5576 u93 93) u127 127),(R (R (R Z1601 u87 87) u93 93) u127 127),(R (R (R Z1601 u87 87) u93 93) u127 127)⟩,⟨(R Z2556 u117 117),(R Z6544 u28 28),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3690,(R Z7588 u28 28),Z3690,Z3690⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z5167 u84 84) u109 109),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1877,Z5712,Z1877,Z1877⟩,⟨Z2831,(R (R (R Z6783 u28 28) u68 68) u80 80),Z2831,Z2831⟩,Z3864⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R (R (R Z4787 u36 36) u76 76) u90 90) u100 100),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1126 u94 94),(R (R (R Z5354 u36 36) u90 90) u100 100),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2171,Z6040,Z2171,Z2171⟩,⟨(R u126 Z3197 126),Z7055,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u65 Z422 65),Z4928,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1379,(R (R Z5484 u109 109) u117 117),Z1379,Z1379⟩,⟨(R u126 Z2386 126),(R Z6324 u80 80),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3505,(R Z7398 u80 80),Z3505,Z3505⟩⟩,⟨⟨Z652,(R (R Z5053 u117 117) u127 127),Z652,Z652⟩,⟨(R u1 Z1666 1),(R (R Z5628 u109 109) u117 117),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2632,Z6628,Z2632,Z2632⟩,⟨Z3735,Z7674,Z3735,Z3735⟩⟩,⟨⟨Z879,(R Z5198 u90 90),Z879,Z879⟩,⟨Z1928,Z5771,Z1928,Z1928⟩,⟨(R (R Z2872 u117 117) u127 127),(R Z6818 u68 68),(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩,(R Z4171 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4260 u90 90) u93 93),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z5208 u93 93),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z5787 u127 127),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R (R (R Z2877 u87 87) u117 117) u127 127),(R Z6832 u68 68),(R (R (R Z2877 u87 87) u117 117) u127 127),(R (R (R Z2877 u87 87) u117 117) u127 127)⟩⟩,⟨⟨Z268,(R (R Z4797 u76 76) u90 90),Z268,Z268⟩,⟨(R u7 Z1137 7),(R (R (R (R Z5359 u36 36) u90 90) u100 100) u117 117),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2183,Z6060,Z2183,Z2183⟩,⟨(R (R Z3232 u61 61) u64 64),(R (R Z7077 u80 80) u104 104),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4938 u90 90) u93 93),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1389,Z5500,Z1389,Z1389⟩,⟨(R u126 Z2394 126),(R Z6348 u80 80),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3519,(R Z7407 u80 80),Z3519,Z3519⟩⟩,⟨⟨(R u30 Z658 30),(R (R (R Z5061 u36 36) u84 84) u100 100),(R u30 Z658 30),(R u30 Z658 30)⟩,⟨(R u65 Z1694 65),Z5644,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u116 Z2642 116),(R Z6656 u104 104),(R u116 Z2642 116),(R u116 Z2642 116)⟩,⟨Z3754,(R (R Z7692 u28 28) u104 104),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4467 u127 127),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z942 u3 3),(R Z5239 u109 109),(R Z942 u3 3),(R Z942 u3 3)⟩,⟨(R u7 Z1986 7),(R Z5817 u109 109),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2949 121),(R Z6878 u68 68),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u7 Z304 7),(R (R (R Z4838 u36 36) u76 76) u100 100),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1199,(R (R Z5392 u90 90) u109 109),Z1199,Z1199⟩,⟨Z2220,(R Z6132 u28 28),Z2220,Z2220⟩,⟨Z3341,Z7101,Z3341,Z3341⟩⟩,⟨⟨Z493,(R Z4962 u117 117),Z493,Z493⟩,⟨Z1464,(R (R (R Z5526 u36 36) u93 93) u100 100),Z1464,Z1464⟩,⟨Z2427,Z6420,Z2427,Z2427⟩,⟨Z3575,(R Z7476 u80 80),Z3575,Z3575⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z5094 u84 84) u109 109),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1746,(R (R Z5670 u36 36) u100 100),Z1746,Z1746⟩,⟨(R u116 Z2694 116),(R Z6727 u68 68),(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨Z3789,(R Z7787 u104 104),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4734 u76 76),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1038,(R Z5307 u117 117),Z1038,Z1038⟩,⟨Z2044,(R Z5846 u127 127),Z2044,Z2044⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6898,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4867 u76 76) u127 127),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1235,(R Z5420 u93 93),Z1235,Z1235⟩,⟨Z2241,Z6208,Z2241,Z2241⟩,⟨Z3386,(R Z7188 u80 80),Z3386,Z3386⟩⟩,⟨⟨Z548,(R (R Z4997 u36 36) u100 100),Z548,Z548⟩,⟨Z1560,(R (R Z5555 u93 93) u117 117),Z1560,Z1560⟩,⟨(R (R (R Z2505 u80 80) u104 104) u128 128),Z6492,(R (R (R Z2505 u80 80) u104 104) u128 128),(R (R (R Z2505 u80 80) u104 104) u128 128)⟩,⟨Z3647,Z7535,Z3647,Z3647⟩⟩,⟨⟨Z771,(R (R Z5123 u84 84) u117 117),Z771,Z771⟩,⟨(R (R Z1790 u3 3) u36 36),(R (R Z5691 u36 36) u100 100),(R (R Z1790 u3 3) u36 36),(R (R Z1790 u3 3) u36 36)⟩,⟨(R u126 Z2813 126),(R (R Z6749 u68 68) u80 80),(R u126 Z2813 126),(R u126 Z2813 126)⟩,Z3833⟩⟩,⟨⟨⟨Z158,(R (R (R Z4767 u76 76) u84 84) u127 127),Z158,Z158⟩,⟨Z1103,(R (R Z5333 u90 90) u93 93),Z1103,Z1103⟩,⟨(R u121 Z2125 121),(R Z5996 u68 68),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z3058 121),(R Z6993 u28 28),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z387,(R (R (R Z4900 u76 76) u117 117) u127 127),Z387,Z387⟩,⟨(R Z1365 u28 28),(R (R Z5448 u36 36) u100 100),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2280,(R Z6276 u104 104),Z2280,Z2280⟩,⟨Z3469,Z7287,Z3469,Z3469⟩⟩,⟨⟨Z618,Z5024,Z618,Z618⟩,⟨(R u30 Z1608 30),(R (R Z5582 u93 93) u117 117),(R u30 Z1608 30),(R u30 Z1608 30)⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z6568 u28 28),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3707,(R Z7593 u28 28),Z3707,Z3707⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z5182 u84 84) u127 127),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1894,(R (R Z5731 u109 109) u127 127),Z1894,Z1894⟩,⟨Z2837,(R (R Z6789 u68 68) u80 80),Z2837,Z2837⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4315 u93 93),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z915 u90 90),(R Z5222 u93 93),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1960,(R (R Z5792 u109 109) u117 117),Z1960,Z1960⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R Z6844 u28 28) u68 68),(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z287,(R (R (R (R Z4814 u36 36) u76 76) u93 93) u100 100),Z287,Z287⟩,⟨(R u7 Z1145 7),(R Z5370 u90 90),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2188,Z6076,Z2188,Z2188⟩,⟨Z3318,Z7084,Z3318,Z3318⟩⟩,⟨⟨Z453,(R Z4945 u90 90),Z453,Z453⟩,⟨Z1393,(R (R (R Z5509 u36 36) u93 93) u100 100),Z1393,Z1393⟩,⟨Z2403,(R Z6364 u28 28),Z2403,Z2403⟩,⟨Z3525,(R (R Z7413 u28 28) u80 80),Z3525,Z3525⟩⟩,⟨⟨(R u30 Z669 30),(R Z5068 u84 84),(R u30 Z669 30),(R u30 Z669 30)⟩,⟨(R u65 Z1701 65),(R (R Z5653 u36 36) u100 100),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u116 Z2646 116),(R Z6676 u104 104),(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z3760,Z7727,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R (R Z4500 u36 36) u100 100) u117 117),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z966 u84 84) u87 87),(R (R Z5256 u36 36) u100 100),(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨(R u7 Z1993 7),(R Z5821 u109 109),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2953 121),(R Z6886 u80 80),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u7 Z309 7),(R (R (R Z4843 u36 36) u76 76) u100 100),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1205,(R Z5397 u90 90),Z1205,Z1205⟩,⟨Z2225,Z6148,Z2225,Z2225⟩,⟨Z3355,Z7114,Z3355,Z3355⟩⟩,⟨⟨(R Z517 u3 3),(R (R Z4971 u93 93) u109 109),(R Z517 u3 3),(R Z517 u3 3)⟩,⟨(R u62 (R u30 Z1510 30) 62),(R (R (R Z5530 u36 36) u93 93) u100 100),(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,⟨(R (R Z2451 u109 109) u127 127),Z6436,(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,⟨Z3609,Z7494,Z3609,Z3609⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z5104 u84 84) u93 93),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1758,(R (R Z5674 u36 36) u100 100),Z1758,Z1758⟩,⟨(R u116 (R (R Z2715 u84 84) u100 100) 116),(R (R Z6733 u68 68) u80 80),(R u116 (R (R Z2715 u84 84) u100 100) 116),(R u116 (R (R Z2715 u84 84) u100 100) 116)⟩,⟨Z3805,(R Z7818 u104 104),Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z4739 u36 36) u76 76) u100 100),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1049,(R (R (R Z5315 u36 36) u90 90) u100 100),Z1049,Z1049⟩,⟨(R Z2055 u36 36),(R Z5863 u117 117),(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R u57 Z3019 57),(R Z6912 u104 104),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4872 u76 76) u117 117),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u121 Z1276 121),(R Z5426 u93 93),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2246,Z6224,Z2246,Z2246⟩,⟨Z3422,Z7204,Z3422,Z3422⟩⟩,⟨⟨Z555,(R (R (R Z5001 u36 36) u100 100) u127 127),Z555,Z555⟩,⟨Z1569,(R (R (R Z5562 u93 93) u109 109) u117 117),Z1569,Z1569⟩,⟨(R u57 Z2512 57),Z6508,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3663,Z7563,Z3663,Z3663⟩⟩,⟨⟨Z777,(R (R (R Z5131 u36 36) u84 84) u100 100),Z777,Z777⟩,⟨(R Z1813 u100 100),(R (R Z5699 u36 36) u100 100),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R Z2821 u117 117),(R (R Z6754 u28 28) u68 68),(R Z2821 u117 117),(R Z2821 u117 117)⟩,Z3854⟩⟩,⟨⟨⟨(R (R Z166 u3 3) u36 36),(R Z4774 u76 76),(R (R Z166 u3 3) u36 36),(R (R Z166 u3 3) u36 36)⟩,⟨Z1112,(R (R Z5337 u90 90) u93 93),Z1112,Z1112⟩,⟨(R (R Z2157 u46 46) u58 58),(R (R Z6012 u68 68) u104 104),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),Z7031,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u1 Z396 1),(R (R (R Z4909 u36 36) u84 84) u100 100),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1370,(R (R (R Z5453 u36 36) u100 100) u127 127),Z1370,Z1370⟩,⟨(R (R Z2293 u76 76) u100 100),(R Z6296 u80 80),(R (R Z2293 u76 76) u100 100),(R (R Z2293 u76 76) u100 100)⟩,⟨Z3473,(R (R Z7302 u80 80) u104 104),Z3473,Z3473⟩⟩,⟨⟨Z625,Z5036,Z625,Z625⟩,⟨(R (R Z1653 u80 80) u94 94),(R (R Z5587 u36 36) u100 100),(R (R Z1653 u80 80) u94 94),(R (R Z1653 u80 80) u94 94)⟩,⟨Z2596,(R Z6584 u104 104),Z2596,Z2596⟩,⟨Z3716,Z7609,Z3716,Z3716⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z5187 u84 84) u117 117),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1919 u109 109),(R Z5752 u127 127),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨Z2842,(R (R Z6801 u68 68) u104 104),Z2842,Z2842⟩,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4390 u93 93) u109 109),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z921,(R (R Z5227 u93 93) u109 109),Z921,Z921⟩,⟨(R Z1972 u104 104),(R Z5798 u117 117),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R (R Z2928 u104 104) u128 128),(R Z6857 u68 68),(R (R Z2928 u104 104) u128 128),(R (R Z2928 u104 104) u128 128)⟩⟩,⟨⟨Z291,(R (R Z4821 u76 76) u93 93),Z291,Z291⟩,⟨Z1182,(R (R Z5378 u90 90) u117 117),Z1182,Z1182⟩,⟨Z2198,Z6100,Z2198,Z2198⟩,⟨Z3322,(R Z7090 u104 104),Z3322,Z3322⟩⟩,⟨⟨Z473,(R Z4949 u90 90),Z473,Z473⟩,⟨(R (R Z1443 u76 76) u90 90),(R (R Z5517 u93 93) u117 117),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨Z2411,(R Z6384 u104 104),Z2411,Z2411⟩,⟨Z3548,(R Z7430 u80 80),Z3548,Z3548⟩⟩,⟨⟨(R (R Z699 u80 80) u94 94),(R (R (R (R Z5076 u36 36) u84 84) u90 90) u100 100),(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨Z1712,(R (R (R Z5659 u36 36) u100 100) u117 117),Z1712,Z1712⟩,⟨Z2651,Z6700,Z2651,Z2651⟩,⟨Z3776,(R Z7744 u28 28),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4630 u109 109),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z971,(R (R Z5288 u109 109) u117 117),Z971,Z971⟩,⟨(R u71 Z2016 71),(R Z5829 u109 109),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2957 121),Z6890,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 (R Z317 u3 3) 7),(R (R (R Z4847 u36 36) u76 76) u100 100),(R u7 (R Z317 u3 3) 7),(R u7 (R Z317 u3 3) 7)⟩,⟨Z1222,(R Z5409 u90 90),Z1222,Z1222⟩,⟨Z2232,Z6172,Z2232,Z2232⟩,⟨Z3373,(R Z7134 u28 28),Z3373,Z3373⟩⟩,⟨⟨Z535,(R Z4976 u93 93),Z535,Z535⟩,⟨(R u62 (R u30 Z1518 30) 62),(R (R Z5541 u93 93) u127 127),(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨Z2459,(R Z6456 u28 28),Z2459,Z2459⟩,⟨Z3620,(R Z7512 u28 28),Z3620,Z3620⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z5109 u84 84) u93 93),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1762 u100 100),(R (R (R Z5682 u36 36) u100 100) u109 109),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2735,(R (R Z6738 u28 28) u68 68),Z2735,Z2735⟩,⟨Z3823,(R Z7834 u104 104),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4748 u76 76),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1076,(R Z5320 u90 90),Z1076,Z1076⟩,⟨(R u57 Z2091 57),(R Z5964 u68 68),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u57 Z3030 57),(R Z6932 u80 80),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4883 u76 76),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5435 u109 109),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2254,Z6244,Z2254,Z2254⟩,⟨Z3428,Z7223,Z3428,Z3428⟩⟩,⟨⟨Z564,Z5012,Z564,Z564⟩,⟨Z1579,(R (R Z5568 u93 93) u117 117),Z1579,Z1579⟩,⟨(R u121 Z2542 121),Z6524,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3671,(R Z7578 u28 28),Z3671,Z3671⟩⟩,⟨⟨Z783,(R (R Z5140 u84 84) u109 109),Z783,Z783⟩,⟨Z1817,(R (R Z5705 u36 36) u100 100),Z1817,Z1817⟩,⟨Z2828,(R (R Z6779 u68 68) u80 80),Z2828,Z2828⟩,Z3861⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4783 u76 76) u127 127),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1121,(R Z5350 u90 90),Z1121,Z1121⟩,⟨Z2164,Z6030,Z2164,Z2164⟩,⟨(R u116 Z3106 116),(R Z7043 u28 28),(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨(R u65 Z415 65),Z4922,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1375,(R Z5480 u127 127),Z1375,Z1375⟩,⟨(R (R Z2316 u46 46) u61 61),(R (R Z6312 u28 28) u80 80),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3500,(R Z7358 u28 28),Z3500,Z3500⟩⟩,⟨⟨(R (R Z649 u93 93) u109 109),Z5048,(R (R Z649 u93 93) u109 109),(R (R Z649 u93 93) u109 109)⟩,⟨(R (R (R Z1658 u80 80) u94 94) u128 128),(R (R (R Z5594 u36 36) u100 100) u117 117),(R (R (R Z1658 u80 80) u94 94) u128 128),(R (R (R Z1658 u80 80) u94 94) u128 128)⟩,⟨Z2611,Z6604,Z2611,Z2611⟩,⟨Z3725,Z7629,Z3725,Z3725⟩⟩,⟨⟨Z866,(R Z5193 u90 90),Z866,Z866⟩,⟨(R (R Z1923 u109 109) u117 117),(R Z5765 u109 109),(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨Z2850,(R Z6811 u68 68),Z2850,Z2850⟩,(R Z4068 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4404 u93 93),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z935,(R (R Z5231 u93 93) u117 117),Z935,Z935⟩,⟨(R Z1976 u104 104),(R Z5806 u127 127),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u57 Z2945 57),(R (R Z6869 u68 68) u104 104),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z295,(R (R (R Z4825 u76 76) u93 93) u127 127),Z295,Z295⟩,⟨Z1194,(R Z5383 u90 90),Z1194,Z1194⟩,⟨Z2207,Z6116,Z2207,Z2207⟩,⟨Z3333,Z7096,Z3333,Z3333⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R (R Z4954 u36 36) u100 100),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨(R u30 Z1450 30),(R (R (R Z5522 u36 36) u93 93) u100 100),(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨Z2418,Z6408,Z2418,Z2418⟩,⟨Z3568,(R Z7457 u80 80),Z3568,Z3568⟩⟩,⟨⟨(R (R Z704 u80 80) u94 94),(R (R (R Z5087 u84 84) u90 90) u127 127),(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,⟨(R Z1735 u36 36),(R (R Z5665 u36 36) u100 100),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2658,(R (R Z6716 u68 68) u80 80),Z2658,Z2658⟩,⟨Z3783,(R (R Z7759 u28 28) u104 104),Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4648 u109 109) u127 127),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z996 u28 28) u52 52),(R Z5302 u127 127),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R u71 Z2022 71),(R (R Z5836 u109 109) u127 127),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2961 121),Z6894,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4863 u76 76),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R Z1229 u84 84) u87 87),(R Z5415 u90 90),(R (R Z1229 u84 84) u87 87),(R (R Z1229 u84 84) u87 87)⟩,⟨Z2237,Z6188,Z2237,Z2237⟩,⟨Z3380,(R Z7158 u104 104),Z3380,Z3380⟩⟩,⟨⟨(R Z543 u76 76),(R (R Z4991 u36 36) u100 100),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨Z1554,(R Z5548 u93 93),Z1554,Z1554⟩,⟨(R (R Z2475 u46 46) u64 64),Z6472,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3641,(R Z7523 u28 28),Z3641,Z3641⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z5113 u84 84) u93 93),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1779,(R (R (R (R Z5686 u36 36) u100 100) u109 109) u127 127),Z1779,Z1779⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z6744 u68 68),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z3827⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R Z4752 u76 76) u84 84) u90 90),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1082,(R (R Z5326 u90 90) u127 127),Z1082,Z1082⟩,⟨(R u121 Z2112 121),(R Z5980 u68 68),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z3034 57),(R Z6961 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4888 u76 76) u127 127),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1359,(R (R Z5443 u36 36) u100 100),Z1359,Z1359⟩,⟨(R Z2264 u36 36),Z6260,(R Z2264 u36 36),(R Z2264 u36 36)⟩,⟨Z3445,Z7266,Z3445,Z3445⟩⟩,⟨⟨Z606,(R Z5017 u117 117),Z606,Z606⟩,⟨(R (R (R Z1603 u87 87) u93 93) u127 127),(R (R Z5577 u93 93) u117 117),(R (R (R Z1603 u87 87) u93 93) u127 127),(R (R (R Z1603 u87 87) u93 93) u127 127)⟩,⟨Z2560,(R Z6548 u28 28),Z2560,Z2560⟩,⟨Z3691,(R Z7589 u28 28),Z3691,Z3691⟩⟩,⟨⟨(R u1 Z823 1),(R (R (R Z5168 u84 84) u109 109) u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1879,Z5714,Z1879,Z1879⟩,⟨Z2832,(R (R Z6784 u68 68) u80 80),Z2832,Z2832⟩,Z3866⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4793 u76 76) u90 90),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1127 u94 94),(R (R (R (R Z5355 u36 36) u90 90) u100 100) u109 109),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2173,(R Z6044 u80 80),Z2173,Z2173⟩,⟨(R u126 Z3198 126),(R Z7063 u104 104),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4929 u109 109),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1381,(R Z5485 u109 109),Z1381,Z1381⟩,⟨(R u126 Z2388 126),(R Z6328 u80 80),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3506,(R Z7400 u80 80),Z3506,Z3506⟩⟩,⟨⟨Z653,Z5054,Z653,Z653⟩,⟨(R u1 Z1672 1),(R Z5629 u109 109),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2633,Z6632,Z2633,Z2633⟩,⟨Z3737,(R Z7678 u104 104),Z3737,Z3737⟩⟩,⟨⟨Z882,(R Z5201 u90 90),Z882,Z882⟩,⟨Z1931,Z5772,Z1931,Z1931⟩,⟨(R (R (R Z2873 u87 87) u117 117) u127 127),(R (R Z6819 u28 28) u68 68),(R (R (R Z2873 u87 87) u117 117) u127 127),(R (R (R Z2873 u87 87) u117 117) u127 127)⟩,(R Z4172 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R (R Z4266 u36 36) u90 90) u100 100),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R Z5210 u36 36) u100 100),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1955,(R Z5789 u109 109),Z1955,Z1955⟩,⟨Z2878,(R Z6835 u68 68),Z2878,Z2878⟩⟩,⟨⟨Z269,(R (R (R Z4798 u76 76) u90 90) u127 127),Z269,Z269⟩,⟨(R u7 Z1139 7),(R (R (R Z5360 u36 36) u90 90) u100 100),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2185,(R Z6064 u28 28),Z2185,Z2185⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z7078 u80 80),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z436,(R Z4939 u90 90),Z436,Z436⟩,⟨Z1390,(R Z5502 u127 127),Z1390,Z1390⟩,⟨(R Z2396 u109 109),Z6352,(R Z2396 u109 109),(R Z2396 u109 109)⟩,⟨Z3521,(R Z7408 u80 80),Z3521,Z3521⟩⟩,⟨⟨Z663,(R Z5064 u84 84),Z663,Z663⟩,⟨(R u65 Z1695 65),(R Z5647 u117 117),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u116 Z2643 116),Z6660,(R u116 Z2643 116),(R u116 Z2643 116)⟩,⟨Z3756,(R Z7696 u28 28),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4472 u36 36) u100 100),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z943 u3 3),(R Z5246 u127 127),(R Z943 u3 3),(R Z943 u3 3)⟩,⟨(R u7 Z1987 7),(R Z5818 u109 109),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2950 121),(R Z6880 u68 68),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u7 Z305 7),(R (R (R Z4839 u36 36) u76 76) u100 100),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1200,(R (R (R Z5393 u90 90) u109 109) u117 117),Z1200,Z1200⟩,⟨Z2222,Z6136,Z2222,Z2222⟩,⟨Z3351,(R Z7102 u104 104),Z3351,Z3351⟩⟩,⟨⟨Z503,(R Z4966 u93 93),Z503,Z503⟩,⟨(R u62 (R u30 Z1504 30) 62),(R (R (R Z5527 u36 36) u93 93) u100 100),(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,⟨(R (R Z2448 u109 109) u127 127),Z6424,(R (R Z2448 u109 109) u127 127),(R (R Z2448 u109 109) u127 127)⟩,⟨Z3577,(R (R Z7479 u80 80) u104 104),Z3577,Z3577⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z5101 u84 84) u127 127),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1755,(R (R (R Z5671 u36 36) u100 100) u127 127),Z1755,Z1755⟩,⟨(R u116 Z2697 116),(R Z6728 u68 68),(R u116 Z2697 116),(R u116 Z2697 116)⟩,⟨Z3792,Z7791,Z3792,Z3792⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4735 u76 76) u90 90),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1044,(R (R Z5309 u117 117) u127 127),Z1044,Z1044⟩,⟨(R Z2052 u36 36),(R Z5847 u117 117),(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6900,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4868 u76 76) u109 109),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u57 Z1239 57),(R Z5421 u93 93),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2242,Z6212,Z2242,Z2242⟩,⟨Z3388,(R Z7193 u80 80),Z3388,Z3388⟩⟩,⟨⟨Z550,(R (R (R Z4998 u36 36) u100 100) u117 117),Z550,Z550⟩,⟨Z1564,(R (R Z5558 u93 93) u127 127),Z1564,Z1564⟩,⟨(R (R (R Z2506 u80 80) u104 104) u128 128),(R Z6496 u28 28),(R (R (R Z2506 u80 80) u104 104) u128 128),(R (R (R Z2506 u80 80) u104 104) u128 128)⟩,⟨Z3649,Z7542,Z3649,Z3649⟩⟩,⟨⟨Z774,(R Z5124 u84 84),Z774,Z774⟩,⟨(R Z1791 u3 3),(R (R (R Z5692 u36 36) u100 100) u127 127),(R Z1791 u3 3),(R Z1791 u3 3)⟩,⟨(R u126 Z2815 126),(R Z6750 u68 68),(R u126 Z2815 126),(R u126 Z2815 126)⟩,Z3835⟩⟩,⟨⟨⟨(R Z162 u3 3),(R (R Z4768 u76 76) u90 90),(R Z162 u3 3),(R Z162 u3 3)⟩,⟨Z1105,(R (R Z5334 u90 90) u93 93),Z1105,Z1105⟩,⟨(R Z2131 u109 109),(R Z6000 u68 68),(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨(R u121 Z3059 121),(R Z6995 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4904 u84 84),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1366 u28 28),(R (R Z5449 u36 36) u100 100),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R Z2289 u100 100),Z6280,(R Z2289 u100 100),(R Z2289 u100 100)⟩,⟨Z3470,Z7291,Z3470,Z3470⟩⟩,⟨⟨Z620,(R Z5031 u109 109),Z620,Z620⟩,⟨(R u30 Z1609 30),(R (R (R Z5583 u93 93) u117 117) u127 127),(R u30 Z1609 30),(R u30 Z1609 30)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z6572,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3708,(R Z7594 u28 28),Z3708,Z3708⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z5183 u84 84) u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1895,Z5736,Z1895,Z1895⟩,⟨Z2838,(R Z6795 u68 68),Z2838,Z2838⟩,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4319,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R (R Z5223 u36 36) u93 93) u100 100),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1968,(R (R Z5795 u109 109) u127 127),Z1968,Z1968⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R Z6845 u28 28) u68 68),(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z288,(R (R Z4815 u76 76) u93 93),Z288,Z288⟩,⟨(R u7 Z1146 7),(R Z5375 u90 90),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2189,Z6080,Z2189,Z2189⟩,⟨Z3319,Z7086,Z3319,Z3319⟩⟩,⟨⟨Z456,(R Z4946 u90 90),Z456,Z456⟩,⟨Z1427,(R (R Z5513 u93 93) u109 109),Z1427,Z1427⟩,⟨Z2404,Z6368,Z2404,Z2404⟩,⟨Z3545,(R (R Z7418 u80 80) u104 104),Z3545,Z3545⟩⟩,⟨⟨Z683,(R (R Z5069 u84 84) u117 117),Z683,Z683⟩,⟨(R u65 Z1703 65),(R (R (R Z5655 u36 36) u100 100) u109 109),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u116 Z2647 116),(R Z6680 u104 104),(R u116 Z2647 116),(R u116 Z2647 116)⟩,⟨Z3762,Z7729,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4590 u109 109),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z967 u84 84),(R (R (R Z5257 u36 36) u100 100) u127 127),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u7 Z1995 7),(R (R Z5822 u109 109) u127 127),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2954 121),Z6887,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u7 Z314 7),(R (R (R Z4844 u36 36) u76 76) u100 100),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1206,(R Z5401 u90 90),Z1206,Z1206⟩,⟨Z2226,(R Z6152 u104 104),Z2226,Z2226⟩,⟨Z3357,Z7124,Z3357,Z3357⟩⟩,⟨⟨(R Z518 u3 3),(R Z4972 u93 93),(R Z518 u3 3),(R Z518 u3 3)⟩,⟨(R u62 (R u30 Z1513 30) 62),(R (R (R (R Z5531 u36 36) u93 93) u100 100) u127 127),(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨(R Z2452 u127 127),Z6440,(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3610,Z7497,Z3610,Z3610⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z5105 u84 84) u93 93),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1759 u100 100),(R (R Z5678 u36 36) u100 100),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u116 (R (R Z2716 u84 84) u100 100) 116),(R Z6734 u68 68),(R u116 (R (R Z2716 u84 84) u100 100) 116),(R u116 (R (R Z2716 u84 84) u100 100) 116)⟩,⟨Z3806,Z7820,Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4745 u76 76),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R (R Z1073 u87 87) u93 93) u117 117),(R Z5316 u90 90),(R (R (R Z1073 u87 87) u93 93) u117 117),(R (R (R Z1073 u87 87) u93 93) u117 117)⟩,⟨(R Z2056 u36 36),(R Z5867 u127 127),(R Z2056 u36 36),(R Z2056 u36 36)⟩,⟨(R u57 Z3020 57),Z6918,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4875 u76 76) u127 127),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u121 Z1277 121),(R (R Z5427 u93 93) u117 117),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2248,Z6232,Z2248,Z2248⟩,⟨Z3424,Z7211,Z3424,Z3424⟩⟩,⟨⟨Z557,Z5007,Z557,Z557⟩,⟨Z1574,(R (R Z5563 u93 93) u109 109),Z1574,Z1574⟩,⟨(R u57 Z2518 57),Z6512,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3665,(R Z7568 u28 28),Z3665,Z3665⟩⟩,⟨⟨Z779,(R (R (R Z5133 u36 36) u84 84) u100 100),Z779,Z779⟩,⟨(R Z1814 u100 100),(R (R (R Z5701 u36 36) u100 100) u127 127),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2825,(R Z6755 u68 68),Z2825,Z2825⟩,Z3858⟩⟩,⟨⟨⟨Z194,(R (R Z4776 u76 76) u109 109),Z194,Z194⟩,⟨Z1114,(R (R Z5338 u90 90) u93 93),Z1114,Z1114⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z6016 u68 68),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z7033,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4910 u84 84),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1372,Z5459,Z1372,Z1372⟩,⟨(R (R Z2294 u76 76) u100 100),(R Z6300 u80 80),(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,⟨Z3475,Z7316,Z3475,Z3475⟩⟩,⟨⟨Z626,Z5037,Z626,Z626⟩,⟨(R (R Z1654 u94 94) u128 128),(R (R Z5588 u36 36) u100 100),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R u116 Z2598 116),Z6588,(R u116 Z2598 116),(R u116 Z2598 116)⟩,⟨Z3718,(R Z7623 u104 104),Z3718,Z3718⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z5188 u84 84) u117 117),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1920 u117 117),Z5756,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨Z2843,(R Z6802 u68 68),Z2843,Z2843⟩,(R (R Z3979 u76 76) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u3 3),(R (R Z4392 u93 93) u109 109),(R (R u1 Z18 1) u3 3),(R (R u1 Z18 1) u3 3)⟩,⟨Z922,(R Z5228 u93 93),Z922,Z922⟩,⟨(R Z1973 u104 104),Z5800,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u57 Z2939 57),(R (R Z6858 u68 68) u104 104),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z292,(R (R (R Z4822 u76 76) u93 93) u117 117),Z292,Z292⟩,⟨Z1187,(R Z5379 u90 90),Z1187,Z1187⟩,⟨Z2200,Z6104,Z2200,Z2200⟩,⟨Z3325,Z7091,Z3325,Z3325⟩⟩,⟨⟨Z484,(R Z4950 u90 90),Z484,Z484⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R Z5518 u93 93),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨Z2412,Z6392,Z2412,Z2412⟩,⟨Z3550,(R (R Z7445 u28 28) u80 80),Z3550,Z3550⟩⟩,⟨⟨(R (R Z701 u80 80) u94 94),(R (R Z5081 u84 84) u90 90),(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,⟨Z1729,(R (R Z5661 u36 36) u100 100),Z1729,Z1729⟩,⟨Z2655,Z6708,Z2655,Z2655⟩,⟨Z3778,(R Z7747 u28 28),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4636 u109 109) u117 117),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z973,(R (R Z5291 u109 109) u127 127),Z973,Z973⟩,⟨(R u71 Z2018 71),(R (R Z5831 u109 109) u127 127),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2958 121),(R Z6891 u28 28),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u71 Z318 71),(R (R (R (R Z4848 u36 36) u76 76) u100 100) u127 127),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1223,(R (R Z5411 u90 90) u127 127),Z1223,Z1223⟩,⟨Z2233,(R Z6176 u80 80),Z2233,Z2233⟩,⟨Z3375,Z7141,Z3375,Z3375⟩⟩,⟨⟨Z538,(R Z4983 u109 109),Z538,Z538⟩,⟨(R u62 (R u30 Z1519 30) 62),(R Z5544 u93 93),(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨Z2461,Z6460,Z2461,Z2461⟩,⟨Z3632,Z7515,Z3632,Z3632⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z5110 u84 84) u93 93),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1763,(R (R (R (R Z5683 u36 36) u100 100) u109 109) u117 117),Z1763,Z1763⟩,⟨Z2738,(R Z6739 u68 68),Z2738,Z2738⟩,⟨Z3824,Z7837,Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4749 u76 76),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1077,(R Z5321 u90 90),Z1077,Z1077⟩,⟨(R u57 Z2093 57),(R Z5968 u68 68),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u57 Z3031 57),(R Z6933 u80 80),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4884 u76 76),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1341,Z5438,Z1341,Z1341⟩,⟨Z2255,Z6248,Z2255,Z2255⟩,⟨Z3430,Z7244,Z3430,Z3430⟩⟩,⟨⟨Z599,(R Z5013 u109 109),Z599,Z599⟩,⟨Z1585,(R Z5570 u93 93),Z1585,Z1585⟩,⟨(R u121 Z2547 121),Z6532,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3672,Z7581,Z3672,Z3672⟩⟩,⟨⟨Z811,(R Z5146 u84 84),Z811,Z811⟩,⟨Z1871,(R (R (R Z5706 u36 36) u100 100) u127 127),Z1871,Z1871⟩,⟨Z2829,(R (R Z6780 u68 68) u80 80),Z2829,Z2829⟩,Z3862⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4784 u76 76) u90 90),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1123 u94 94),(R (R (R Z5352 u36 36) u90 90) u100 100),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2166,Z6032,Z2166,Z2166⟩,⟨(R u116 Z3117 116),Z7049,(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4923 u93 93),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1376,(R Z5481 u109 109),Z1376,Z1376⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z6316 u80 80),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3501,Z7366,Z3501,Z3501⟩⟩,⟨⟨(R (R Z650 u93 93) u109 109),(R Z5050 u127 127),(R (R Z650 u93 93) u109 109),(R (R Z650 u93 93) u109 109)⟩,⟨Z1659,(R (R Z5596 u36 36) u100 100),Z1659,Z1659⟩,⟨Z2613,(R Z6612 u104 104),Z2613,Z2613⟩,⟨Z3727,(R Z7633 u28 28),Z3727,Z3727⟩⟩,⟨⟨Z875,(R (R Z5194 u90 90) u93 93),Z875,Z875⟩,⟨Z1924,(R (R Z5767 u109 109) u127 127),Z1924,Z1924⟩,⟨Z2851,(R Z6814 u68 68),Z2851,Z2851⟩,(R Z4123 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4406 u93 93) u117 117),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z938 u3 3),(R Z5232 u93 93),(R Z938 u3 3),(R Z938 u3 3)⟩,⟨Z1977,(R Z5807 u117 117),Z1977,Z1977⟩,⟨(R u57 Z2946 57),(R Z6870 u68 68),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z296,(R (R (R Z4826 u36 36) u76 76) u100 100),Z296,Z296⟩,⟨Z1195,(R Z5385 u90 90),Z1195,Z1195⟩,⟨Z2212,Z6120,Z2212,Z2212⟩,⟨Z3335,(R Z7097 u28 28),Z3335,Z3335⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),Z4955,(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R u30 Z1455 30),(R (R (R Z5523 u36 36) u93 93) u100 100),(R u30 Z1455 30),(R u30 Z1455 30)⟩,⟨Z2423,(R Z6410 u28 28),Z2423,Z2423⟩,⟨Z3569,(R Z7464 u80 80),Z3569,Z3569⟩⟩,⟨⟨Z705,(R (R Z5088 u84 84) u93 93),Z705,Z705⟩,⟨(R Z1736 u36 36),(R (R Z5667 u36 36) u100 100),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2659,(R Z6723 u68 68),Z2659,Z2659⟩,⟨Z3784,(R (R Z7762 u28 28) u104 104),Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4707 u127 127),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1023,(R Z5303 u117 117),Z1023,Z1023⟩,⟨(R u71 Z2023 71),Z5838,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2962 121),Z6895,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4864 u76 76) u117 117),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R Z1230 u84 84) u87 87),(R (R Z5416 u90 90) u127 127),(R (R Z1230 u84 84) u87 87),(R (R Z1230 u84 84) u87 87)⟩,⟨Z2238,Z6192,Z2238,Z2238⟩,⟨Z3382,(R Z7163 u104 104),Z3382,Z3382⟩⟩,⟨⟨(R Z544 u76 76),(R (R Z4992 u36 36) u100 100),(R Z544 u76 76),(R Z544 u76 76)⟩,⟨Z1555,(R (R Z5550 u93 93) u127 127),Z1555,Z1555⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z6476 u104 104),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3642,(R (R Z7526 u28 28) u104 104),Z3642,Z3642⟩⟩,⟨⟨(R u71 Z751 71),(R (R (R Z5114 u84 84) u93 93) u127 127),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R (R Z1787 u3 3) u36 36),(R (R Z5688 u36 36) u100 100),(R (R Z1787 u3 3) u36 36),(R (R Z1787 u3 3) u36 36)⟩,⟨(R Z2745 u61 61),(R Z6745 u68 68),(R Z2745 u61 61),(R Z2745 u61 61)⟩,Z3828⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4755 u76 76) u84 84),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u30 Z1087 30),(R (R Z5327 u90 90) u93 93),(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨(R u121 Z2117 121),(R Z5984 u68 68),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z3046 121),Z6968,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4889 u76 76),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1362 u28 28),(R (R Z5444 u36 36) u100 100),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2269,Z6264,Z2269,Z2269⟩,⟨Z3446,(R Z7267 u104 104),Z3446,Z3446⟩⟩,⟨⟨Z609,Z5018,Z609,Z609⟩,⟨(R (R Z1604 u87 87) u127 127),(R Z5578 u93 93),(R (R Z1604 u87 87) u127 127),(R (R Z1604 u87 87) u127 127)⟩,⟨Z2570,(R (R Z6552 u28 28) u104 104),Z2570,Z2570⟩,⟨Z3692,(R Z7590 u28 28),Z3692,Z3692⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z5169 u84 84) u109 109),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1885,(R Z5727 u109 109),Z1885,Z1885⟩,⟨Z2833,(R (R Z6785 u68 68) u80 80),Z2833,Z2833⟩,Z3868⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4794 u76 76) u90 90),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1128 u94 94),(R (R (R Z5356 u36 36) u90 90) u100 100),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2175,Z6048,Z2175,Z2175⟩,⟨(R u126 Z3207 126),(R Z7068 u80 80),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u65 Z427 65),Z4931,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1384,(R (R Z5487 u109 109) u127 127),Z1384,Z1384⟩,⟨(R u126 Z2390 126),(R (R Z6332 u80 80) u104 104),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3509,(R (R Z7401 u28 28) u80 80),Z3509,Z3509⟩⟩,⟨⟨Z654,(R Z5055 u127 127),Z654,Z654⟩,⟨(R u1 Z1675 1),(R (R Z5631 u109 109) u127 127),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R Z2634 u52 52),(R Z6636 u104 104),(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3738,Z7682,Z3738,Z3738⟩⟩,⟨⟨Z885,(R Z5202 u90 90),Z885,Z885⟩,⟨Z1937,(R Z5773 u127 127),Z1937,Z1937⟩,⟨(R (R Z2874 u87 87) u117 117),(R Z6825 u68 68),(R (R Z2874 u87 87) u117 117),(R (R Z2874 u87 87) u117 117)⟩,(R (R Z4176 u84 84) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4295 u90 90),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z913 u84 84),Z5216,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1957,(R Z5790 u109 109),Z1957,Z1957⟩,⟨Z2888,(R (R Z6842 u28 28) u68 68),Z2888,Z2888⟩⟩,⟨⟨Z270,(R (R (R Z4801 u36 36) u76 76) u100 100),Z270,Z270⟩,⟨(R u7 Z1141 7),(R (R (R Z5361 u36 36) u90 90) u100 100),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2186,Z6068,Z2186,Z2186⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z7081 u80 80),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z440,(R (R (R Z4940 u36 36) u90 90) u100 100),Z440,Z440⟩,⟨Z1391,(R Z5503 u117 117),Z1391,Z1391⟩,⟨Z2401,Z6356,Z2401,Z2401⟩,⟨Z3522,(R Z7410 u80 80),Z3522,Z3522⟩⟩,⟨⟨(R u30 Z664 30),(R (R Z5065 u84 84) u109 109),(R u30 Z664 30),(R u30 Z664 30)⟩,⟨(R u65 Z1698 65),(R (R Z5649 u117 117) u127 127),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u116 Z2644 116),Z6664,(R u116 Z2644 116),(R u116 Z2644 116)⟩,⟨Z3758,Z7709,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4487 u36 36) u100 100),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z958,(R (R Z5248 u36 36) u100 100),Z958,Z958⟩,⟨(R u7 Z1990 7),(R (R Z5819 u109 109) u117 117),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2951 121),Z6884,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u7 Z306 7),(R (R (R Z4840 u36 36) u76 76) u100 100),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1201,(R (R Z5394 u90 90) u109 109),Z1201,Z1201⟩,⟨Z2223,Z6140,Z2223,Z2223⟩,⟨Z3352,Z7103,Z3352,Z3352⟩⟩,⟨⟨(R Z514 u3 3),(R (R (R Z4967 u36 36) u93 93) u100 100),(R Z514 u3 3),(R Z514 u3 3)⟩,⟨(R u62 (R u30 Z1507 30) 62),(R (R (R (R Z5528 u36 36) u93 93) u100 100) u117 117),(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨(R Z2449 u109 109),Z6428,(R Z2449 u109 109),(R Z2449 u109 109)⟩,⟨Z3579,(R Z7483 u80 80),Z3579,Z3579⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z5102 u84 84) u93 93),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1756,(R (R (R Z5672 u36 36) u100 100) u109 109),Z1756,Z1756⟩,⟨(R u116 Z2703 116),(R Z6731 u68 68),(R u116 Z2703 116),(R u116 Z2703 116)⟩,⟨Z3801,(R Z7808 u104 104),Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4736 u76 76),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1046,(R Z5311 u127 127),Z1046,Z1046⟩,⟨(R Z2053 u36 36),(R Z5848 u117 117),(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6909,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R (R u71 Z333 71) u87 87),(R Z4869 u76 76),(R (R u71 Z333 71) u87 87),(R (R u71 Z333 71) u87 87)⟩,⟨(R u57 Z1242 57),(R (R Z5423 u93 93) u109 109),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2243,(R Z6216 u104 104),Z2243,Z2243⟩,⟨Z3390,(R Z7198 u80 80),Z3390,Z3390⟩⟩,⟨⟨Z551,(R (R Z4999 u36 36) u100 100),Z551,Z551⟩,⟨Z1566,(R (R Z5559 u93 93) u109 109),Z1566,Z1566⟩,⟨Z2507,Z6500,Z2507,Z2507⟩,⟨Z3651,Z7553,Z3651,Z3651⟩⟩,⟨⟨Z775,(R (R Z5126 u84 84) u127 127),Z775,Z775⟩,⟨Z1805,(R (R (R Z5697 u36 36) u100 100) u127 127),Z1805,Z1805⟩,⟨(R u126 Z2816 126),(R Z6751 u68 68),(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z3837⟩⟩,⟨⟨⟨(R (R Z163 u3 3) u36 36),(R (R Z4770 u76 76) u93 93),(R (R Z163 u3 3) u36 36),(R (R Z163 u3 3) u36 36)⟩,⟨Z1106,(R (R Z5335 u90 90) u93 93),Z1106,Z1106⟩,⟨Z2136,(R Z6004 u68 68),Z2136,Z2136⟩,⟨(R u121 Z3060 121),(R (R Z6996 u28 28) u104 104),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4905 u84 84) u90 90),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1368,(R (R (R Z5450 u36 36) u100 100) u117 117),Z1368,Z1368⟩,⟨(R (R Z2290 u76 76) u100 100),Z6284,(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,⟨Z3471,(R Z7293 u80 80),Z3471,Z3471⟩⟩,⟨⟨Z621,(R Z5034 u109 109),Z621,Z621⟩,⟨Z1614,(R Z5584 u93 93),Z1614,Z1614⟩,⟨(R u116 Z2589 116),Z6576,(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3710,(R Z7596 u28 28),Z3710,Z3710⟩⟩,⟨⟨(R u65 Z851 65),(R Z5184 u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1897,(R Z5746 u127 127),Z1897,Z1897⟩,⟨Z2839,(R (R Z6796 u28 28) u68 68),Z2839,Z2839⟩,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4371 u93 93),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z917,(R Z5224 u93 93),Z917,Z917⟩,⟨Z1969,Z5796,Z1969,Z1969⟩,⟨(R u116 Z2911 116),(R (R Z6847 u28 28) u68 68),(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨Z289,(R (R (R Z4818 u76 76) u93 93) u109 109),Z289,Z289⟩,⟨(R u7 Z1148 7),(R Z5376 u90 90),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2194,(R Z6084 u104 104),Z2194,Z2194⟩,⟨Z3320,Z7087,Z3320,Z3320⟩⟩,⟨⟨Z459,(R Z4947 u90 90),Z459,Z459⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R Z5514 u93 93),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨Z2407,Z6376,Z2407,Z2407⟩,⟨Z3546,(R Z7419 u80 80),Z3546,Z3546⟩⟩,⟨⟨Z687,(R (R Z5072 u84 84) u127 127),Z687,Z687⟩,⟨(R u65 Z1704 65),(R (R Z5656 u36 36) u100 100),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u116 Z2648 116),(R Z6688 u104 104),(R u116 Z2648 116),(R u116 Z2648 116)⟩,⟨Z3763,(R Z7742 u28 28),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4595,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z968 u84 84) u87 87),(R Z5284 u127 127),(R (R Z968 u84 84) u87 87),(R (R Z968 u84 84) u87 87)⟩,⟨(R u7 Z1996 7),(R (R Z5827 u109 109) u127 127),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2955 121),Z6888,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z315 7),(R (R (R (R Z4845 u36 36) u76 76) u100 100) u117 117),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1207,(R (R Z5402 u90 90) u127 127),Z1207,Z1207⟩,⟨Z2228,Z6160,Z2228,Z2228⟩,⟨Z3359,(R (R Z7132 u28 28) u104 104),Z3359,Z3359⟩⟩,⟨⟨(R Z519 u3 3),(R Z4973 u93 93),(R Z519 u3 3),(R Z519 u3 3)⟩,⟨(R u62 (R u30 Z1515 30) 62),(R Z5537 u93 93),(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨(R (R Z2453 u109 109) u127 127),Z6448,(R (R Z2453 u109 109) u127 127),(R (R Z2453 u109 109) u127 127)⟩,⟨Z3611,Z7508,Z3611,Z3611⟩⟩,⟨⟨(R u7 Z723 7),(R (R (R Z5107 u84 84) u93 93) u109 109),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1760 u100 100),(R (R (R Z5679 u36 36) u100 100) u127 127),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u116 (R (R Z2717 u84 84) u100 100) 116),(R Z6735 u68 68),(R u116 (R (R Z2717 u84 84) u100 100) 116),(R u116 (R (R Z2717 u84 84) u100 100) 116)⟩,⟨Z3818,(R Z7823 u104 104),Z3818,Z3818⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4746 u76 76),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z1074 u93 93) u117 117),(R Z5317 u90 90),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u57 Z2086 57),(R Z5956 u68 68),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z3022 57),Z6919,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4876 u76 76) u109 109),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R Z1282 u90 90) u93 93),(R Z5428 u93 93),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨Z2249,(R Z6236 u80 80),Z2249,Z2249⟩,⟨Z3425,Z7216,Z3425,Z3425⟩⟩,⟨⟨Z559,Z5010,Z559,Z559⟩,⟨Z1577,(R (R (R Z5565 u93 93) u109 109) u127 127),Z1577,Z1577⟩,⟨(R u121 Z2535 121),(R Z6516 u104 104),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3666,Z7574,Z3666,Z3666⟩⟩,⟨⟨Z780,(R (R (R (R Z5134 u36 36) u84 84) u100 100) u117 117),Z780,Z780⟩,⟨(R Z1815 u100 100),(R (R (R Z5702 u36 36) u100 100) u117 117),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2826,(R Z6760 u68 68),Z2826,Z2826⟩,Z3859⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4778 u76 76),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1115,(R (R (R Z5340 u36 36) u90 90) u100 100),Z1115,Z1115⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z6020 u68 68),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z7038 u80 80),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u1 Z404 1),(R Z4915 u84 84),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1373,(R Z5460 u117 117),Z1373,Z1373⟩,⟨Z2310,(R Z6304 u80 80),Z2310,Z2310⟩,⟨Z3488,(R Z7322 u28 28),Z3488,Z3488⟩⟩,⟨⟨(R Z646 u93 93),Z5040,(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R (R (R Z1655 u80 80) u94 94) u128 128),(R (R (R Z5590 u36 36) u100 100) u109 109),(R (R (R Z1655 u80 80) u94 94) u128 128),(R (R (R Z1655 u80 80) u94 94) u128 128)⟩,⟨(R u116 Z2599 116),Z6592,(R u116 Z2599 116),(R u116 Z2599 116)⟩,⟨Z3719,(R Z7624 u104 104),Z3719,Z3719⟩⟩,⟨⟨Z859,(R (R (R Z5189 u84 84) u117 117) u127 127),Z859,Z859⟩,⟨(R (R Z1921 u109 109) u117 117),Z5759,(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,⟨Z2848,(R Z6805 u68 68),Z2848,Z2848⟩,(R (R (R Z4004 u36 36) u76 76) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4402 u93 93),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z924,(R Z5229 u93 93),Z924,Z924⟩,⟨(R Z1974 u104 104),(R Z5801 u127 127),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u57 Z2940 57),(R Z6859 u68 68),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z293,(R (R Z4823 u76 76) u93 93),Z293,Z293⟩,⟨Z1191,(R (R Z5381 u90 90) u127 127),Z1191,Z1191⟩,⟨Z2202,Z6108,Z2202,Z2202⟩,⟨Z3326,Z7092,Z3326,Z3326⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R (R Z4951 u90 90) u127 127),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R Z5520 u93 93) u127 127),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2413,Z6400,Z2413,Z2413⟩,⟨Z3551,(R (R Z7447 u28 28) u80 80),Z3551,Z3551⟩⟩,⟨⟨(R (R Z702 u80 80) u94 94),(R (R (R Z5084 u84 84) u90 90) u117 117),(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨Z1730,(R (R (R Z5662 u36 36) u100 100) u127 127),Z1730,Z1730⟩,⟨Z2656,(R Z6713 u68 68),Z2656,Z2656⟩,⟨Z3780,(R (R Z7754 u28 28) u104 104),Z3780,Z3780⟩⟩⟩,⟨⟨⟨Z35,(R Z4640 u109 109),Z35,Z35⟩,⟨Z976,Z5292,Z976,Z976⟩,⟨(R u71 Z2019 71),(R (R Z5832 u109 109) u117 117),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2959 121),Z6892,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4854 u76 76),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1224,(R (R Z5413 u90 90) u117 117),Z1224,Z1224⟩,⟨Z2234,Z6180,Z2234,Z2234⟩,⟨Z3376,Z7146,Z3376,Z3376⟩⟩,⟨⟨(R Z540 u76 76),Z4985,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u62 (R u30 Z1520 30) 62),(R Z5546 u93 93),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨Z2463,Z6464,Z2463,Z2463⟩,⟨Z3633,Z7518,Z3633,Z3633⟩⟩,⟨⟨(R u71 Z746 71),(R (R (R Z5111 u84 84) u93 93) u117 117),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1764 u100 100),(R (R (R Z5684 u36 36) u100 100) u109 109),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z6742 u68 68),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3825,(R Z7843 u104 104),Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4750 u76 76) u127 127),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u30 Z1078 30),(R (R Z5323 u90 90) u117 117),(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨(R u57 Z2095 57),(R (R Z5972 u68 68) u80 80),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z3032 57),(R (R Z6936 u28 28) u80 80),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4885 u76 76) u117 117),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1352,(R Z5439 u117 117),Z1352,Z1352⟩,⟨Z2258,Z6252,Z2258,Z2258⟩,⟨Z3441,(R Z7253 u28 28),Z3441,Z3441⟩⟩,⟨⟨Z603,Z5015,Z603,Z603⟩,⟨(R (R Z1600 u87 87) u93 93),(R (R Z5571 u93 93) u127 127),(R (R Z1600 u87 87) u93 93),(R (R Z1600 u87 87) u93 93)⟩,⟨(R u121 Z2548 121),(R Z6536 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3689,Z7584,Z3689,Z3689⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z5165 u84 84) u109 109),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1876,(R (R (R Z5707 u36 36) u100 100) u127 127),Z1876,Z1876⟩,⟨Z2830,(R (R Z6782 u68 68) u80 80),Z2830,Z2830⟩,Z3863⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R (R Z4785 u76 76) u90 90) u93 93),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1124 u94 94),(R (R (R Z5353 u36 36) u90 90) u100 100),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2167,Z6036,Z2167,Z2167⟩,⟨(R Z3120 u128 128),Z7054,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u65 Z421 65),Z4927,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1378,(R Z5483 u109 109),Z1378,Z1378⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z6320 u80 80),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3503,Z7392,Z3503,Z3503⟩⟩,⟨⟨(R (R Z651 u93 93) u109 109),(R Z5052 u117 117),(R (R Z651 u93 93) u109 109),(R (R Z651 u93 93) u109 109)⟩,⟨(R u1 Z1663 1),(R Z5627 u109 109),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2625,Z6620,Z2625,Z2625⟩,⟨Z3729,(R Z7648 u28 28),Z3729,Z3729⟩⟩,⟨⟨Z877,(R (R (R Z5196 u36 36) u90 90) u100 100),Z877,Z877⟩,⟨Z1925,Z5768,Z1925,Z1925⟩,⟨Z2857,(R Z6817 u68 68),Z2857,Z2857⟩,(R Z4131 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4408 u93 93) u117 117),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z940 u3 3),(R (R Z5235 u36 36) u100 100),(R Z940 u3 3),(R Z940 u3 3)⟩,⟨(R u7 Z1981 7),(R Z5810 u127 127),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z2947 57),(R (R Z6874 u68 68) u104 104),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z297,(R (R Z4834 u76 76) u117 117),Z297,Z297⟩,⟨Z1197,(R (R Z5389 u90 90) u127 127),Z1197,Z1197⟩,⟨Z2217,Z6124,Z2217,Z2217⟩,⟨Z3337,Z7098,Z3337,Z3337⟩⟩,⟨⟨(R Z491 u90 90),Z4956,(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1458,(R (R (R (R Z5524 u36 36) u93 93) u100 100) u109 109),Z1458,Z1458⟩,⟨Z2425,(R Z6412 u28 28),Z2425,Z2425⟩,⟨Z3572,(R Z7465 u80 80),Z3572,Z3572⟩⟩,⟨⟨(R u7 Z707 7),(R (R (R Z5090 u36 36) u84 84) u100 100),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1743,(R (R (R Z5668 u36 36) u100 100) u117 117),Z1743,Z1743⟩,⟨Z2665,(R Z6725 u68 68),Z2665,Z2665⟩,⟨Z3786,(R Z7763 u28 28),Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4719 u117 117) u127 127),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1027,Z5304,Z1027,Z1027⟩,⟨(R Z2024 u104 104),(R Z5842 u127 127),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u121 Z2963 121),(R Z6896 u104 104),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4865 u76 76),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R Z1231 u84 84) u87 87),(R Z5418 u93 93),(R (R Z1231 u84 84) u87 87),(R (R Z1231 u84 84) u87 87)⟩,⟨Z2239,(R Z6196 u28 28),Z2239,Z2239⟩,⟨Z3384,Z7167,Z3384,Z3384⟩⟩,⟨⟨Z545,(R (R (R Z4994 u36 36) u100 100) u109 109),Z545,Z545⟩,⟨Z1557,(R (R Z5551 u93 93) u109 109),Z1557,Z1557⟩,⟨(R (R Z2503 u80 80) u128 128),Z6480,(R (R Z2503 u80 80) u128 128),(R (R Z2503 u80 80) u128 128)⟩,⟨Z3644,(R Z7527 u28 28),Z3644,Z3644⟩⟩,⟨⟨(R Z754 u80 80),(R Z5118 u84 84),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨(R (R Z1788 u3 3) u36 36),(R (R (R Z5689 u36 36) u100 100) u117 117),(R (R Z1788 u3 3) u36 36),(R (R Z1788 u3 3) u36 36)⟩,⟨(R u126 Z2809 126),(R Z6747 u68 68),(R u126 Z2809 126),(R u126 Z2809 126)⟩,Z3829⟩⟩,⟨⟨⟨Z152,(R (R Z4762 u76 76) u84 84),Z152,Z152⟩,⟨Z1088,(R (R (R (R Z5328 u36 36) u90 90) u93 93) u100 100),Z1088,Z1088⟩,⟨(R u121 Z2119 121),(R Z5988 u68 68),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z3047 121),Z6978,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4895 u76 76),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1363 u28 28),(R (R (R Z5446 u36 36) u100 100) u109 109),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2271,Z6268,Z2271,Z2271⟩,⟨Z3447,(R Z7278 u104 104),Z3447,Z3447⟩⟩,⟨⟨Z612,(R Z5020 u127 127),Z612,Z612⟩,⟨(R (R (R Z1605 u87 87) u93 93) u127 127),(R (R Z5580 u93 93) u127 127),(R (R (R Z1605 u87 87) u93 93) u127 127),(R (R (R Z1605 u87 87) u93 93) u127 127)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R Z6556 u28 28),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3694,(R Z7591 u28 28),Z3694,Z3694⟩⟩,⟨⟨(R u65 Z843 65),(R (R (R Z5171 u84 84) u109 109) u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1888,(R (R Z5728 u109 109) u117 117),Z1888,Z1888⟩,⟨Z2834,(R (R Z6787 u68 68) u80 80),Z2834,Z2834⟩,Z3875⟩⟩,⟨⟨⟨Z247,(R (R (R Z4795 u76 76) u90 90) u117 117),Z247,Z247⟩,⟨(R u7 Z1132 7),(R (R (R Z5357 u36 36) u90 90) u100 100),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2177,Z6052,Z2177,Z2177⟩,⟨(R (R u126 (R Z3210 u94 94) 126) u128 128),(R Z7069 u80 80),(R (R u126 (R Z3210 u94 94) 126) u128 128),(R (R u126 (R Z3210 u94 94) 126) u128 128)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4936 u127 127),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1386,(R Z5493 u127 127),Z1386,Z1386⟩,⟨(R u126 Z2391 126),(R Z6336 u80 80),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3515,(R Z7402 u80 80),Z3515,Z3515⟩⟩,⟨⟨(R u30 Z655 30),(R (R Z5057 u84 84) u90 90),(R u30 Z655 30),(R u30 Z655 30)⟩,⟨(R u65 Z1689 65),Z5636,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2635 u52 52),Z6644,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3739,Z7684,Z3739,Z3739⟩⟩,⟨⟨Z897,(R Z5205 u90 90),Z897,Z897⟩,⟨(R (R Z1948 u46 46) u54 54),Z5774,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R (R (R Z2875 u87 87) u117 117) u127 127),(R Z6828 u68 68),(R (R (R Z2875 u87 87) u117 117) u127 127),(R (R (R Z2875 u87 87) u117 117) u127 127)⟩,(R Z4200 u93 93)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p43201 ok43201)
